/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeZetaEm
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
public import PaperLib.NumberTheory.RiemannZeta.HorizontalLineKernel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaApproxEq
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSmoothedShift

/-!
# Smoothed Approximate Functional Equation and Interval Positivity on Horizontal Lines

This module proves an explicit zeroth-order smoothed approximate functional equation for
`Re (riemannZeta (σ + i * t))` uniformly on horizontal intervals `[σ₁, σ₂] ⊆ [1 / 2, B]`,
together with a monotone-endpoint interval lower bound and a uniform-grid positivity reduction,
all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.RiemannZeta.horizApprox`: `N`-term zeroth-order rational-weight
  smoothed approximate functional equation sum for `Re (riemannZeta (σ + i * t))`.
* `PaperLib.NumberTheory.RiemannZeta.horizIntervalLB`: monotone-endpoint interval lower bound for
  `horizApprox` over `σ ∈ [a, b]`.
* `PaperLib.NumberTheory.RiemannZeta.horizErrorBound`: explicit uniform error envelope
  `E(t, A, B, N)` for `|Re (riemannZeta (σ + i * t)) - horizApprox t A N σ|`.

## Main results

* `PaperLib.NumberTheory.RiemannZeta.horizApprox_eq`,
  `PaperLib.NumberTheory.RiemannZeta.horizIntervalLB_eq`,
  `PaperLib.NumberTheory.RiemannZeta.horizErrorBound_eq`: defining identities.
* `PaperLib.NumberTheory.RiemannZeta.abs_re_riemannZeta_sub_horizApprox_le`: uniform
  horizontal-line smoothed approximate functional equation for `1 ≤ B`, `6 ≤ A`, `B + 2 ≤ A`,
  `8 * A ^ 2 ≤ t`, `1 ≤ N ≤ t / (2 * π)`, and `1 / 2 ≤ σ ≤ B`.
* `PaperLib.NumberTheory.RiemannZeta.horizIntervalLB_le_horizApprox`: termwise monotone-endpoint
  lower bound `horizIntervalLB t A N a b ≤ horizApprox t A N σ` for `a ≤ σ ≤ b`.
* `PaperLib.NumberTheory.RiemannZeta.re_riemannZeta_pos_of_uniform_grid` and
  `PaperLib.NumberTheory.RiemannZeta.re_riemannZeta_pos_of_horiz_grid`: uniform-grid positivity
  reductions ensuring `0 < Re (riemannZeta (σ + i * t))` on `[σ₁, σ₂]`.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford Univ. Press, 1986.
* R. J. Backlund, *Über die Nullstellen der Riemannschen Zetafunktion*,
  Acta Math. 41 (1916), 345-375.
* A. F. Lavrik, *Approximate functional equations for Dirichlet functions*,
  Math. USSR-Izv. 2 (1968), 129-179.
* W. Tucker, *Validated Numerics: A Short Introduction to Rigorous Computations*,
  Princeton Univ. Press, 2011.
* D. J. Platt, *Isolating some non-trivial zeros of zeta*,
  Math. Comp. 86 (2017), 2449-2467 (online 2016).
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace PaperLib.NumberTheory.RiemannZeta

public section

/-! ### 1. Smoothed AFE sum, interval lower bound, and uniform error envelope -/

/-- `N`-term zeroth-order rational-weight smoothed approximate functional equation sum for
`Re (riemannZeta (σ + i * t))`. -/
noncomputable def horizApprox (t A : ℝ) (N : ℕ) (σ : ℝ) : ℝ :=
  let X := Real.sqrt (t / (2 * π))
  ∑ n ∈ Finset.range N,
    let k : ℝ := (n : ℝ) + 1
    let w := ExplicitPrimeAbundancy.ratWeight0 A (Real.log (X / k))
    k ^ (-σ) * (w * Real.cos (t * Real.log k)) +
      X ^ (1 - 2 * σ) * k ^ (σ - 1) *
        (w * Real.cos (2 * ExplicitPrimeAbundancy.thetaMain t - t * Real.log k))

/-- Defining formula for `horizApprox`. -/
theorem horizApprox_eq (t A : ℝ) (N : ℕ) (σ : ℝ) :
    horizApprox t A N σ =
      let X := Real.sqrt (t / (2 * π))
      ∑ n ∈ Finset.range N,
        let k : ℝ := (n : ℝ) + 1
        let w := ExplicitPrimeAbundancy.ratWeight0 A (Real.log (X / k))
        k ^ (-σ) * (w * Real.cos (t * Real.log k)) +
          X ^ (1 - 2 * σ) * k ^ (σ - 1) *
            (w * Real.cos (2 * ExplicitPrimeAbundancy.thetaMain t - t * Real.log k)) := by
  rw [horizApprox]

@[simp]
private theorem horizApprox_zero (t A σ : ℝ) : horizApprox t A 0 σ = 0 := by
  simp [horizApprox]

/-- Monotone-endpoint interval lower bound for `horizApprox t A N σ` on `[a, b]`. -/
noncomputable def horizIntervalLB (t A : ℝ) (N : ℕ) (a b : ℝ) : ℝ :=
  let X := Real.sqrt (t / (2 * π))
  ∑ n ∈ Finset.range N,
    let k : ℝ := (n : ℝ) + 1
    let w := ExplicitPrimeAbundancy.ratWeight0 A (Real.log (X / k))
    let wc := w * Real.cos (t * Real.log k)
    let wd := w * Real.cos (2 * ExplicitPrimeAbundancy.thetaMain t - t * Real.log k)
    (if 0 ≤ wc then k ^ (-b) else k ^ (-a)) * wc +
      (if 0 ≤ wd then X ^ (1 - 2 * b) * k ^ (b - 1) else X ^ (1 - 2 * a) * k ^ (a - 1)) * wd

/-- Defining formula for `horizIntervalLB`. -/
theorem horizIntervalLB_eq (t A : ℝ) (N : ℕ) (a b : ℝ) :
    horizIntervalLB t A N a b =
      let X := Real.sqrt (t / (2 * π))
      ∑ n ∈ Finset.range N,
        let k : ℝ := (n : ℝ) + 1
        let w := ExplicitPrimeAbundancy.ratWeight0 A (Real.log (X / k))
        let wc := w * Real.cos (t * Real.log k)
        let wd := w * Real.cos (2 * ExplicitPrimeAbundancy.thetaMain t - t * Real.log k)
        (if 0 ≤ wc then k ^ (-b) else k ^ (-a)) * wc +
          (if 0 ≤ wd then X ^ (1 - 2 * b) * k ^ (b - 1)
            else X ^ (1 - 2 * a) * k ^ (a - 1)) * wd := by
  rw [horizIntervalLB]

@[simp]
private theorem horizIntervalLB_zero (t A a b : ℝ) : horizIntervalLB t A 0 a b = 0 := by
  simp [horizIntervalLB]

/-- Uniform horizontal-line error envelope for `|Re (riemannZeta (σ + i * t)) - horizApprox|`
on `1 / 2 ≤ σ ≤ B`. -/
noncomputable def horizErrorBound (t A B : ℝ) (N : ℕ) : ℝ :=
  let X := Real.sqrt (t / (2 * π))
  let M1 := horizMainErrBound t A B (B + 1) (B ^ 2 + B + 6)
  let M2 := horizMainErrBound t A B (5 / 4 : ℝ) ((1 / 2 : ℝ) * B ^ 2 + (1 / 2 : ℝ) * B + 20)
  let Ctail := horizTailConst t A B
  let Cchi := 36 + (5 / 2 : ℝ) * B ^ 2 + (3 / 2 : ℝ) * B
  let epsChi := Cchi / t + (3 / 2 : ℝ) * (Cchi / t) ^ 2
  let HN := 1 + Real.log (N : ℝ)
  let Tbase := Ctail * X ^ (A - 1) * (N : ℝ) ^ (-(A - 3 / 2 : ℝ))
  (M1 * Real.sqrt X * HN + Tbase / (A - 3 / 2 : ℝ)) +
    (1 + epsChi) * (M2 * Real.sqrt X * HN + Tbase / (A - 1 - B)) +
    2 * epsChi * Real.sqrt (N : ℝ) +
    (6 * π / A) * π ^ (B / 2) * Real.exp (2 * B + 1) * t ^ ((B + 1) / 2) *
      Real.exp (-(π / A) * t)

/-- Defining formula for `horizErrorBound`. -/
theorem horizErrorBound_eq (t A B : ℝ) (N : ℕ) :
    horizErrorBound t A B N =
      let X := Real.sqrt (t / (2 * π))
      let M1 := horizMainErrBound t A B (B + 1) (B ^ 2 + B + 6)
      let M2 := horizMainErrBound t A B (5 / 4 : ℝ) ((1 / 2 : ℝ) * B ^ 2 + (1 / 2 : ℝ) * B + 20)
      let Ctail := horizTailConst t A B
      let Cchi := 36 + (5 / 2 : ℝ) * B ^ 2 + (3 / 2 : ℝ) * B
      let epsChi := Cchi / t + (3 / 2 : ℝ) * (Cchi / t) ^ 2
      let HN := 1 + Real.log (N : ℝ)
      let Tbase := Ctail * X ^ (A - 1) * (N : ℝ) ^ (-(A - 3 / 2 : ℝ))
      (M1 * Real.sqrt X * HN + Tbase / (A - 3 / 2 : ℝ)) +
        (1 + epsChi) * (M2 * Real.sqrt X * HN + Tbase / (A - 1 - B)) +
        2 * epsChi * Real.sqrt (N : ℝ) +
        (6 * π / A) * π ^ (B / 2) * Real.exp (2 * B + 1) * t ^ ((B + 1) / 2) *
          Real.exp (-(π / A) * t) := by
  rw [horizErrorBound]

/-! ### 2. Elementary and contour-shift helper lemmas -/

private lemma sum_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos (by positivity : (0 : ℝ) < k + 1))
    rw [Real.log_div hk_pos.ne' (by positivity)] at hlog
    have hstep : ((k : ℝ) + 1)⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have hdiv : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(((k : ℝ) + 1)⁻¹) := by
        field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
      linarith [hlog, hdiv]
    push_cast
    linarith [ih, hstep]

private lemma ratWeight0_nonneg (A y : ℝ) :
    0 ≤ ExplicitPrimeAbundancy.ratWeight0 A y := by
  rw [ExplicitPrimeAbundancy.ratWeight0_eq]
  positivity

private lemma ratWeight0_le_one (A y : ℝ) :
    ExplicitPrimeAbundancy.ratWeight0 A y ≤ 1 := by
  rw [ExplicitPrimeAbundancy.ratWeight0_eq]
  exact (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (-A * y)])

private lemma horizMainErrBound_nonneg {t A B a1 a0 : ℝ}
    (ht : 0 < t) (hA : 0 < A) (ha1 : 0 ≤ a1) (ha0 : 0 ≤ a0) :
    0 ≤ horizMainErrBound t A B a1 a0 := by
  rw [horizMainErrBound_eq]
  positivity

private lemma horizTailConst_nonneg {t A B : ℝ} (_ht : 0 < t) (_hA : 0 < A) :
    0 ≤ horizTailConst t A B := by
  rw [horizTailConst_eq]
  positivity

private lemma differentiableOn_horizGammaRatio {t : ℝ} (ht : 0 < t) {x a b : ℝ}
    (hxa : 0 < x + a) :
    DifferentiableOn ℂ (fun w ↦ horizGammaRatio t ((x : ℂ) + (t : ℂ) * I) w)
      {w : ℂ | a ≤ w.re ∧ w.re ≤ b} := by
  set z : ℂ := (x : ℂ) + (t : ℂ) * I
  set X : ℝ := Real.sqrt (t / (2 * π))
  have hX_ne : (X : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hπ_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hfun : (fun w ↦ horizGammaRatio t z w) = fun w ↦
      ((π : ℂ) ^ (-(z + w) / 2) * Complex.Gamma ((z + w) / 2)) / Gammaℝ z *
        Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w) * (X : ℂ) ^ (-w) := by
    ext w
    rw [horizGammaRatio_eq, Gammaℝ_def]
  rw [hfun]
  intro w hw
  have hzw_re : 0 < ((z + w) / 2).re := by
    simp only [Complex.div_ofNat_re, Complex.add_re, z, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    linarith [hw.1]
  have hΓ : DifferentiableAt ℂ (fun u ↦ Complex.Gamma ((z + u) / 2)) w := by
    have hΓu : DifferentiableAt ℂ Complex.Gamma ((z + w) / 2) :=
      Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
    exact hΓu.comp w (((differentiableAt_const z).add differentiableAt_id).div_const 2)
  have hpow1 : DifferentiableAt ℂ (fun u ↦ (π : ℂ) ^ (-(z + u) / 2)) w := by
    have heq : (fun u : ℂ ↦ (π : ℂ) ^ (-(z + u) / 2)) =
        fun u : ℂ ↦ Complex.exp (Complex.log (π : ℂ) * (-(z + u) / 2)) := by
      ext u
      exact Complex.cpow_def_of_ne_zero hπ_ne _
    rw [heq]
    exact ((differentiableAt_const _).mul
      (((differentiableAt_const z).add differentiableAt_id).neg.div_const 2)).cexp
  have hpowX : DifferentiableAt ℂ (fun u ↦ (X : ℂ) ^ (-u)) w := by
    have heq : (fun u : ℂ ↦ (X : ℂ) ^ (-u)) =
        fun u : ℂ ↦ Complex.exp (Complex.log (X : ℂ) * (-u)) := by
      ext u
      exact Complex.cpow_def_of_ne_zero hX_ne _
    rw [heq]
    exact ((differentiableAt_const _).mul differentiableAt_id.neg).cexp
  have hexp : DifferentiableAt ℂ (fun u ↦ Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * u)) w :=
    ((differentiableAt_const _).mul differentiableAt_id).cexp
  exact ((((hpow1.mul hΓ).div_const _).mul hexp).mul hpowX).differentiableWithinAt

private lemma integrable_horiz_exp_ratKernel {F : ℂ → ℂ} {A σ y C B : ℝ} {m : ℕ}
    (hA : 0 < A) (hσ0 : 0 < σ) (hσA : σ < A) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hcont : Continuous (fun v : ℝ ↦ F ((σ : ℂ) + (v : ℂ) * I)))
    (hgrow : ∀ v : ℝ, ‖F ((σ : ℂ) + (v : ℂ) * I)‖ ≤ C * (|v| + B) ^ m) :
    Integrable (fun v : ℝ ↦ F ((σ : ℂ) + (v : ℂ) * I) *
      Complex.exp ((y : ℂ) * ((σ : ℂ) + (v : ℂ) * I)) *
      ExplicitPrimeAbundancy.ratKernel A ((σ : ℂ) + (v : ℂ) * I)) volume := by
  have hrat_fun : ExplicitPrimeAbundancy.ratKernel A = fun q : ℂ ↦
      ((π / A : ℝ) : ℂ) / Complex.sin (((π / A : ℝ) : ℂ) * q) :=
    funext fun q ↦ ExplicitPrimeAbundancy.ratKernel_eq A q
  have hmap : Continuous (fun v : ℝ ↦ (σ : ℂ) + (v : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hK_cont : Continuous
      (fun v : ℝ ↦ ExplicitPrimeAbundancy.ratKernel A ((σ : ℂ) + (v : ℂ) * I)) := by
    rw [hrat_fun]
    exact continuous_const.div (Complex.continuous_sin.comp (continuous_const.mul hmap))
      (fun v ↦ ExplicitPrimeAbundancy.ratKernel_sin_ne_zero hA
        (by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact hσ0)
        (by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact hσA))
  have hprod_cont : Continuous (fun v : ℝ ↦ F ((σ : ℂ) + (v : ℂ) * I) *
      Complex.exp ((y : ℂ) * ((σ : ℂ) + (v : ℂ) * I)) *
      ExplicitPrimeAbundancy.ratKernel A ((σ : ℂ) + (v : ℂ) * I)) :=
    (hcont.mul (Complex.continuous_exp.comp (continuous_const.mul hmap))).mul hK_cont
  set K₀ : ℝ := C * Real.exp (y * σ) * ((π / A) * (Real.exp 1 / Real.sin (π * σ / A) + 3))
  refine Integrable.mono'
    ((ExplicitPrimeAbundancy.integrable_add_abs_pow_mul_exp_neg
      (by positivity : 0 < π / A) hB m).const_mul K₀)
    hprod_cont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have hre : ((y : ℂ) * ((σ : ℂ) + (v : ℂ) * I)).re = y * σ := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, zero_mul, sub_zero]
  rw [hre]
  have h1 := hgrow v
  have h2 := ExplicitPrimeAbundancy.norm_ratKernel_le_decay hA hσ0 hσA v
  calc ‖F ((σ : ℂ) + (v : ℂ) * I)‖ * Real.exp (y * σ) *
          ‖ExplicitPrimeAbundancy.ratKernel A ((σ : ℂ) + (v : ℂ) * I)‖
      ≤ (C * (|v| + B) ^ m) * Real.exp (y * σ) *
          ((π / A) * (Real.exp 1 / Real.sin (π * σ / A) + 3) *
            Real.exp (-(π / A) * |v|)) := by gcongr
    _ = K₀ * ((|v| + B) ^ m * Real.exp (-(π / A) * |v|)) := by simp only [K₀]; ring

private lemma horizGammaRatio_mul_exp_log_eq {t A : ℝ} (ht : 0 < t) (z w : ℂ) (n : ℕ) :
    horizGammaRatio t z w *
        Complex.exp ((Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1)) : ℂ) * w) *
        ExplicitPrimeAbundancy.ratKernel A w =
      (Gammaℝ (z + w) / Gammaℝ z) * (((n : ℂ) + 1) ^ (-w)) *
        ExplicitPrimeAbundancy.expRatKernel A w := by
  set X : ℝ := Real.sqrt (t / (2 * π))
  have hX_pos : 0 < X := Real.sqrt_pos.mpr (by positivity)
  have hk_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  have hk_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hpow : (X : ℂ) ^ (-w) *
      Complex.exp ((Real.log (X / ((n : ℝ) + 1)) : ℂ) * w) =
      ((n : ℂ) + 1) ^ (-w) := by
    rw [Complex.cpow_def_of_ne_zero hX_ne, Complex.cpow_def_of_ne_zero hk_ne,
      ← Complex.exp_add, show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hX_pos.le, ← Complex.ofReal_log hk_pos.le,
      Real.log_div hX_pos.ne' hk_pos.ne']
    congr 1
    push_cast
    ring
  rw [horizGammaRatio_eq, ExplicitPrimeAbundancy.expRatKernel_eq]
  calc (Gammaℝ (z + w) / Gammaℝ z * Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w) * (X : ℂ) ^ (-w)) *
        Complex.exp ((Real.log (X / ((n : ℝ) + 1)) : ℂ) * w) *
        ExplicitPrimeAbundancy.ratKernel A w
      = (Gammaℝ (z + w) / Gammaℝ z) *
          ((X : ℂ) ^ (-w) * Complex.exp ((Real.log (X / ((n : ℝ) + 1)) : ℂ) * w)) *
          (ExplicitPrimeAbundancy.ratKernel A w *
            Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w)) := by ring
    _ = (Gammaℝ (z + w) / Gammaℝ z) * (((n : ℂ) + 1) ^ (-w)) *
          (ExplicitPrimeAbundancy.ratKernel A w *
            Complex.exp (-I * ((π / 4 : ℝ) : ℂ) * w)) := by rw [hpow]

private lemma horiz_side_approx_le {t A B x a a1 a0 : ℝ} {N : ℕ}
    (hB : 1 ≤ B) (hA : 6 ≤ A) (hBA : B + 2 ≤ A) (ht : 8 * A ^ 2 ≤ t) (hN : 1 ≤ N)
    (hx_lo : 1 - B ≤ x) (hx_hi : x ≤ B) (ha_lo : 1 / 2 ≤ a) (ha_hi : a ≤ B)
    (hxa_lo : 1 ≤ x + a) (hxa_hi : x + a ≤ B + 1 / 2) (ha1 : 0 ≤ a1) (ha0 : 0 ≤ a0)
    (hq : ((1 / 2 : ℝ) * (Real.sqrt t / 3) ^ 2 + a1 * (Real.sqrt t / 3) + a0) / (t / 2) ≤ 1)
    (hR : ∀ v : ℝ, |v| ≤ Real.sqrt t / 3 →
      ‖horizGammaLogRem t ((x : ℂ) + (t : ℂ) * I) ((a : ℂ) + (v : ℂ) * I)‖ ≤
        ((1 / 2 : ℝ) * |v| ^ 2 + a1 * |v| + a0) / (t / 2)) :
    let z : ℂ := (x : ℂ) + (t : ℂ) * I
    let X : ℝ := Real.sqrt (t / (2 * π))
    let σ₀ : ℝ := B + 1
    let I_side : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, (Gammaℝ (z + ((σ₀ : ℂ) + (v : ℂ) * I)) / Gammaℝ z) *
        riemannZeta (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
        ExplicitPrimeAbundancy.expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)
    let S_side : ℂ := ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-z) *
      (ExplicitPrimeAbundancy.ratWeight0 A (Real.log (X / ((n : ℝ) + 1))) : ℂ)
    ‖I_side - S_side‖ ≤
      horizMainErrBound t A B a1 a0 * X ^ a *
        (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(x + a))) +
      horizTailConst t A B * X ^ (A - 1) *
        ((N : ℝ) ^ (-(x + A - 2)) / (x + A - 2)) := by
  intro z X σ₀ I_side S_side
  have ht_pos : 0 < t := by nlinarith [hA]
  have hX_pos : 0 < X := Real.sqrt_pos.mpr (by positivity)
  have hσ₀_pos : 0 < σ₀ := by simp only [σ₀]; linarith
  have hσ₀_lt : σ₀ < A := by simp only [σ₀]; linarith
  have ha_lt_σ₀ : a ≤ σ₀ := by simp only [σ₀]; linarith
  have hσ₀_le_A1 : σ₀ ≤ A - 1 := by simp only [σ₀]; linarith
  have hΓz_ne : Gammaℝ z ≠ 0 := by
    have hge := norm_Gammaℝ_horiz_ge (B := B) (x := x) (t := t) hB (by linarith) hx_hi
      (by nlinarith [hA, hBA]) (by nlinarith [hA])
    have hpos : 0 < ‖Gammaℝ z‖ := lt_of_lt_of_le (by positivity) hge
    exact norm_pos_iff.mp hpos
  set term : ℕ → ℂ := fun n ↦
    ((n : ℂ) + 1) ^ (-z) *
      (((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, horizGammaRatio t z ((σ₀ : ℂ) + (v : ℂ) * I) *
          Complex.exp ((Real.log (X / ((n : ℝ) + 1)) : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I))
  have hI_eq : I_side = ∑' n : ℕ, term n := by
    have hre_gt : 1 < z.re + σ₀ := by
      simp only [z, σ₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      linarith
    have htsum := ExplicitPrimeAbundancy.integral_Gammaℝ_mul_zeta_mul_expRatKernel_eq_tsum
      (z := z) (A := A) (σ₀ := σ₀) (by linarith) hσ₀_pos hσ₀_lt hre_gt
    have hdiv : ∫ v : ℝ, (Gammaℝ (z + ((σ₀ : ℂ) + (v : ℂ) * I)) / Gammaℝ z) *
          riemannZeta (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I) =
        (Gammaℝ z)⁻¹ * ∫ v : ℝ, Gammaℝ (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
          riemannZeta (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I) := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext v; ring
    rw [show I_side = ((2 * π : ℝ) : ℂ)⁻¹ * ((Gammaℝ z)⁻¹ *
        ∑' n : ℕ, ∫ v : ℝ, Gammaℝ (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
          (((n : ℂ) + 1) ^ (-(z + ((σ₀ : ℂ) + (v : ℂ) * I)))) *
          ExplicitPrimeAbundancy.expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) by
      simp only [I_side, hdiv, htsum]]
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext n
    simp only [term]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    congr 1; ext v
    have hn_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hcpow : ((n : ℂ) + 1) ^ (-(z + ((σ₀ : ℂ) + (v : ℂ) * I))) =
        ((n : ℂ) + 1) ^ (-z) * ((n : ℂ) + 1) ^ (-((σ₀ : ℂ) + (v : ℂ) * I)) := by
      rw [neg_add, Complex.cpow_add _ _ hn_ne]
    rw [hcpow, horizGammaRatio_mul_exp_log_eq ht_pos z ((σ₀ : ℂ) + (v : ℂ) * I) n]
    ring
  have hnorm_n : ∀ n : ℕ, ‖((n : ℂ) + 1) ^ (-z)‖ = ((n : ℝ) + 1) ^ (-x) := fun n ↦ by
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 1
    simp only [Complex.neg_re, z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have htail_shift : ∀ n : ℕ,
      ∫ v : ℝ, horizGammaRatio t z ((σ₀ : ℂ) + (v : ℂ) * I) *
          Complex.exp ((Real.log (X / ((n : ℝ) + 1)) : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I) =
        ∫ v : ℝ, horizGammaRatio t z (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I) *
          Complex.exp ((Real.log (X / ((n : ℝ) + 1)) : ℂ) *
            (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I) := fun n ↦ by
    obtain ⟨C, m, hC, hgrow⟩ := exists_norm_horizGammaRatio_poly_le (t := t) (A := A) (B := B)
      (x := x) (a₀ := σ₀) (b₀ := A - 1) hB hA hBA ht hx_lo hx_hi hσ₀_pos.le hσ₀_le_A1
      (by simp only [σ₀]; linarith) (by linarith)
    exact ExplicitPrimeAbundancy.vertical_shift_ratKernel (by linarith) hσ₀_pos hσ₀_le_A1
      (by linarith) (differentiableOn_horizGammaRatio ht_pos (by simp only [σ₀]; linarith))
      hC (by positivity) (fun u v hu_lo hu_hi ↦ hgrow u v hu_lo hu_hi)
  have hCtail_nn : 0 ≤ horizTailConst t A B := horizTailConst_nonneg ht_pos (by linarith)
  have hterm_bd : ∀ n : ℕ, ‖term n‖ ≤
      (horizTailConst t A B * X ^ (A - 1)) * ((n : ℝ) + 1) ^ (-(x + A - 1)) := fun n ↦ by
    change ‖(((n : ℂ) + 1) ^ (-z)) * _‖ ≤ _
    rw [norm_mul, hnorm_n, htail_shift n]
    have htail := norm_horiz_tail_le (t := t) (A := A) (B := B) (x := x)
      (y := Real.log (X / ((n : ℝ) + 1))) hB hA hBA ht hx_lo hx_hi
    have hk_pos : 0 < (n : ℝ) + 1 := by positivity
    have hexp_eq : Real.exp ((A - 1) * Real.log (X / ((n : ℝ) + 1))) =
        (X / ((n : ℝ) + 1)) ^ (A - 1) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (div_pos hX_pos hk_pos)]
    have hrpow : ((n : ℝ) + 1) ^ (-x) * (X / ((n : ℝ) + 1)) ^ (A - 1) =
        X ^ (A - 1) * ((n : ℝ) + 1) ^ (-(x + A - 1)) := by
      rw [Real.div_rpow hX_pos.le hk_pos.le, div_eq_mul_inv (X ^ _), ← Real.rpow_neg hk_pos.le,
        mul_left_comm, ← Real.rpow_add hk_pos]
      congr 2; ring
    rw [hexp_eq] at htail
    calc ((n : ℝ) + 1) ^ (-x) * ‖((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, _‖
        ≤ ((n : ℝ) + 1) ^ (-x) * (horizTailConst t A B * (X / ((n : ℝ) + 1)) ^ (A - 1)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = horizTailConst t A B * (((n : ℝ) + 1) ^ (-x) * (X / ((n : ℝ) + 1)) ^ (A - 1)) := by
          ring
      _ = (horizTailConst t A B * X ^ (A - 1)) * ((n : ℝ) + 1) ^ (-(x + A - 1)) := by
          rw [hrpow]; ring
  have hxp_gt1 : 1 < x + A - 1 := by linarith
  have hsumm_dom : Summable (fun n : ℕ ↦
      (horizTailConst t A B * X ^ (A - 1)) * ((n : ℝ) + 1) ^ (-(x + A - 1))) := by
    have h1 := (Real.summable_nat_rpow_inv (p := x + A - 1)).mpr hxp_gt1
    have h2 := (h1.comp_injective Nat.succ_injective).mul_left
      (horizTailConst t A B * X ^ (A - 1))
    refine h2.congr fun n ↦ ?_
    simp only [Function.comp_def, Nat.cast_succ, Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1)]
  have hsumm_term : Summable term := Summable.of_norm_bounded hsumm_dom hterm_bd
  have hsplit_sum : I_side = (∑ n ∈ Finset.range N, term n) + ∑' k : ℕ, term (k + N) := by
    rw [hI_eq]; exact (hsumm_term.sum_add_tsum_nat_add N).symm
  have hmain_shift : ∀ n : ℕ,
      ∫ v : ℝ, horizGammaRatio t z ((σ₀ : ℂ) + (v : ℂ) * I) *
          Complex.exp ((Real.log (X / ((n : ℝ) + 1)) : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((σ₀ : ℂ) + (v : ℂ) * I) =
        ∫ v : ℝ, horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I) *
          Complex.exp ((Real.log (X / ((n : ℝ) + 1)) : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I) := fun n ↦ by
    obtain ⟨C, m, hC, hgrow⟩ := exists_norm_horizGammaRatio_poly_le (t := t) (A := A) (B := B)
      (x := x) (a₀ := a) (b₀ := σ₀) hB hA hBA ht hx_lo hx_hi (by linarith) ha_lt_σ₀
      hxa_lo (by simp only [σ₀]; linarith)
    exact (ExplicitPrimeAbundancy.vertical_shift_ratKernel (by linarith) (by linarith)
      ha_lt_σ₀ hσ₀_lt (differentiableOn_horizGammaRatio ht_pos (by linarith))
      hC (by positivity) (fun u v hu_lo hu_hi ↦ hgrow u v hu_lo hu_hi)).symm
  have hterm_decomp : ∀ n : ℕ,
      term n - ((n : ℂ) + 1) ^ (-z) *
        (ExplicitPrimeAbundancy.ratWeight0 A (Real.log (X / ((n : ℝ) + 1))) : ℂ) =
      ((n : ℂ) + 1) ^ (-z) * (((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, (horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I) - 1) *
          Complex.exp ((Real.log (X / ((n : ℝ) + 1)) : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)) := fun n ↦ by
    set y : ℝ := Real.log (X / ((n : ℝ) + 1))
    obtain ⟨C, m, hC, hgrow⟩ := exists_norm_horizGammaRatio_poly_le (t := t) (A := A) (B := B)
      (x := x) (a₀ := a) (b₀ := a) hB hA hBA ht hx_lo hx_hi (by linarith) le_rfl
      hxa_lo (by linarith)
    have hmap : Continuous (fun v : ℝ ↦ (a : ℂ) + (v : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont_r : Continuous (fun v : ℝ ↦ horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I)) :=
      (differentiableOn_horizGammaRatio (a := a) (b := a)
        ht_pos (by linarith)).continuousOn.comp_continuous
        hmap fun v ↦ ⟨by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]; rfl, by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]; rfl⟩
    have hi1 : Integrable (fun v : ℝ ↦
        (horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I) - 1) *
          Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)) volume :=
      integrable_horiz_exp_ratKernel
        (F := fun w ↦ horizGammaRatio t z w - 1) (A := A) (σ := a) (y := y)
        (C := C + 1) (B := t + 2) (m := m)
        (by linarith) (by linarith) (by linarith)
        (by positivity) (by positivity)
        (hcont_r.sub continuous_const) fun v ↦ by
          have h1 := (norm_sub_le (horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I)) (1 : ℂ)).trans
            (add_le_add (hgrow a v le_rfl le_rfl) norm_one.le)
          have hpow1 : (1 : ℝ) ≤ (|v| + (t + 2)) ^ m :=
            one_le_pow₀ (by linarith [abs_nonneg v])
          change ‖horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I) - 1‖ ≤ (C + 1) * (|v| + (t + 2)) ^ m
          linarith [h1, mul_le_mul_of_nonneg_left hpow1 hC]
    have hi0 : Integrable (fun v : ℝ ↦
        (1 : ℂ) * Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)) volume :=
      integrable_horiz_exp_ratKernel (F := fun _ ↦ 1) (m := 0)
        (by linarith) (by linarith) (by linarith)
        zero_le_one zero_le_one continuous_const fun v ↦ by
          simp only [norm_one, one_mul, pow_zero, le_rfl]
    have hi0' : Integrable (fun v : ℝ ↦
        Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)) volume := by
      simpa only [one_mul] using hi0
    have hsplit_int : ∫ v : ℝ, horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I) *
          Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I) =
        (∫ v : ℝ, (horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I) - 1) *
          Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)) +
        ∫ v : ℝ, Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I) := by
      have hfun : (fun v : ℝ ↦ horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I) *
            Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
            ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)) =
          fun v : ℝ ↦ ((horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I) - 1) *
            Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
            ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)) +
            Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
            ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I) := by
        ext v; ring
      rw [hfun, MeasureTheory.integral_add hi1 hi0']
    have hinv := ExplicitPrimeAbundancy.integral_ratKernel_exp
      (by linarith : 0 < A) (by linarith : 0 < a) (by linarith : a < A) y
    have hterm_eq : term n = ((n : ℂ) + 1) ^ (-z) * (((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, horizGammaRatio t z ((a : ℂ) + (v : ℂ) * I) *
          Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel A ((a : ℂ) + (v : ℂ) * I)) := by
      simp only [term, ← hmain_shift n, y]
    rw [hterm_eq, hsplit_int, mul_add, hinv, mul_add]
    ring
  have hmain_err : ‖(∑ n ∈ Finset.range N, term n) - S_side‖ ≤
      horizMainErrBound t A B a1 a0 * X ^ a *
        (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(x + a))) := by
    simp only [S_side]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.range N, ‖term n - _‖
        ≤ ∑ n ∈ Finset.range N,
            ((n : ℝ) + 1) ^ (-x) *
              (horizMainErrBound t A B a1 a0 * (X ^ a * ((n : ℝ) + 1) ^ (-a))) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [hterm_decomp n, norm_mul, hnorm_n]
          have hme := norm_horiz_main_err_le (t := t) (A := A) (B := B) (x := x) (a := a)
            (a1 := a1) (a0 := a0) (y := Real.log (X / ((n : ℝ) + 1)))
            hB hA hBA ht hx_lo hx_hi ha_lo ha_hi hxa_lo hxa_hi ha1 ha0 hq hR
          have hk_pos : 0 < (n : ℝ) + 1 := by positivity
          have hexp : Real.exp (Real.log (X / ((n : ℝ) + 1)) * a) =
              X ^ a * ((n : ℝ) + 1) ^ (-a) := by
            rw [← Real.rpow_def_of_pos (div_pos hX_pos hk_pos), Real.div_rpow hX_pos.le hk_pos.le,
              div_eq_mul_inv, Real.rpow_neg hk_pos.le]
          rw [hexp] at hme
          exact mul_le_mul_of_nonneg_left hme (by positivity)
      _ = horizMainErrBound t A B a1 a0 * X ^ a *
            ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(x + a)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hk_pos : 0 < (n : ℝ) + 1 := by positivity
          rw [show -(x + a) = -x + -a by ring, Real.rpow_add hk_pos]
          ring
  have htail_err : ‖∑' k : ℕ, term (k + N)‖ ≤
      horizTailConst t A B * X ^ (A - 1) * ((N : ℝ) ^ (-(x + A - 2)) / (x + A - 2)) := by
    have hsumm_shift : Summable (fun k : ℕ ↦ ‖term (k + N)‖) :=
      hsumm_term.norm.comp_injective (fun a b (hab : a + N = b + N) ↦ by omega)
    have hsumm_rhs : Summable (fun k : ℕ ↦ (horizTailConst t A B * X ^ (A - 1)) *
        (((N + k : ℕ) : ℝ) + 1) ^ (-(x + A - 1))) :=
      hsumm_dom.comp_injective (fun a b (hab : N + a = N + b) ↦ by omega)
    have h1 := norm_tsum_le_tsum_norm hsumm_shift
    have h2 : ∑' k : ℕ, ‖term (k + N)‖ ≤
        ∑' k : ℕ, (horizTailConst t A B * X ^ (A - 1)) *
          (((N + k : ℕ) : ℝ) + 1) ^ (-(x + A - 1)) :=
      hsumm_shift.tsum_le_tsum
        (fun k ↦ by simpa only [add_comm k N] using hterm_bd (k + N)) hsumm_rhs
    rw [tsum_mul_left] at h2
    have h3 := ExplicitPrimeAbundancy.tsum_tail_rpow_le (p := x + A - 1) hxp_gt1 hN
    have hexp_N : 1 - (x + A - 1) = -(x + A - 2) := by ring
    have hden : x + A - 1 - 1 = x + A - 2 := by ring
    rw [hexp_N, hden] at h3
    calc ‖∑' k : ℕ, term (k + N)‖
        ≤ (horizTailConst t A B * X ^ (A - 1)) *
            ((N : ℝ) ^ (-(x + A - 2)) / (x + A - 2)) :=
          h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      _ = horizTailConst t A B * X ^ (A - 1) * ((N : ℝ) ^ (-(x + A - 2)) / (x + A - 2)) := by
          ring
  calc ‖I_side - S_side‖
      = ‖((∑ n ∈ Finset.range N, term n) - S_side) + ∑' k : ℕ, term (k + N)‖ := by
        rw [hsplit_sum]; congr 1; ring
    _ ≤ ‖(∑ n ∈ Finset.range N, term n) - S_side‖ + ‖∑' k : ℕ, term (k + N)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hmain_err htail_err

private lemma sqrt_div_three_le_div_five {t : ℝ} (ht : 288 ≤ t) :
    Real.sqrt t / 3 ≤ t / 5 := by
  have ht_pos : 0 < t := by linarith
  have hsq : (5 * Real.sqrt t) ^ 2 ≤ (3 * t) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ht_pos.le]
    nlinarith
  have hle := le_of_pow_le_pow_left₀ two_ne_zero (by positivity : 0 ≤ 3 * t) hsq
  linarith

private lemma side1_hq {t A B : ℝ} (hB : 1 ≤ B) (hA : 6 ≤ A) (hBA : B + 2 ≤ A)
    (ht : 8 * A ^ 2 ≤ t) :
    ((1 / 2 : ℝ) * (Real.sqrt t / 3) ^ 2 + (B + 1) * (Real.sqrt t / 3) +
      (B ^ 2 + B + 6)) / (t / 2) ≤ 1 := by
  have ht_pos : 0 < t := by nlinarith [hA]
  have hR_sq : (Real.sqrt t / 3) ^ 2 = t / 9 := by
    rw [div_pow, Real.sq_sqrt ht_pos.le]; norm_num
  have hB1 : B + 1 ≤ A := by linarith
  have hB_quad : B ^ 2 + B + 6 ≤ A ^ 2 := by nlinarith [hB, hBA, hA]
  have hA_sq : A ^ 2 ≤ t / 8 := by linarith
  have hlin_sq : ((B + 1) * (Real.sqrt t / 3)) ^ 2 ≤ (t / 8) ^ 2 := by
    rw [mul_pow, hR_sq]
    have hB1_sq : (B + 1) ^ 2 ≤ A ^ 2 := by nlinarith [hB, hB1]
    nlinarith [hA_sq]
  have hlin : (B + 1) * (Real.sqrt t / 3) ≤ t / 8 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity : 0 ≤ t / 8) hlin_sq
  rw [div_le_one (half_pos ht_pos), hR_sq]
  linarith [hB_quad, hA_sq, hlin]

private lemma side1_hR {t A B σ v : ℝ} (hB : 1 ≤ B) (hA : 6 ≤ A) (hBA : B + 2 ≤ A)
    (ht : 8 * A ^ 2 ≤ t) (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ B) (hv : |v| ≤ Real.sqrt t / 3) :
    ‖horizGammaLogRem t ((σ : ℂ) + (t : ℂ) * I) (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
      ((1 / 2 : ℝ) * |v| ^ 2 + (B + 1) * |v| + (B ^ 2 + B + 6)) / (t / 2) := by
  have ht_pos : 0 < t := by nlinarith [hA]
  have ht288 : 288 ≤ t := by nlinarith [hA]
  have hRem := norm_horizGammaLogRem_le (t := t) (A := A) (B := B) (x := σ) (a := 1 / 2)
    (v := v) (C0 := 2) hB hA hBA ht (by linarith) hσ_hi (by linarith) (by linarith)
    (hv.trans (sqrt_div_three_le_div_five ht288)) (Or.inl ⟨by linarith, rfl⟩)
  refine hRem.trans (div_le_div_of_nonneg_right ?_ (half_pos ht_pos).le)
  set u : ℝ := (σ + 1 / 2) / 2
  have hu_nn : 0 ≤ u := by simp only [u]; linarith
  have hu_le : u ≤ (B + 1 / 2) / 2 := by simp only [u]; linarith
  have hu_sq : u ^ 2 ≤ ((B + 1 / 2) / 2) ^ 2 := by nlinarith
  have huv : u * |v| ≤ ((B + 1 / 2) / 2) * |v| :=
    mul_le_mul_of_nonneg_right hu_le (abs_nonneg v)
  nlinarith [hB, hu_sq, huv, abs_nonneg v, sq_nonneg |v|]

private lemma side2_hq {t A B : ℝ} (hB : 1 ≤ B) (hA : 6 ≤ A) (hBA : B + 2 ≤ A)
    (ht : 8 * A ^ 2 ≤ t) :
    ((1 / 2 : ℝ) * (Real.sqrt t / 3) ^ 2 + (5 / 4 : ℝ) * (Real.sqrt t / 3) +
      ((1 / 2 : ℝ) * B ^ 2 + (1 / 2 : ℝ) * B + 20)) / (t / 2) ≤ 1 := by
  have ht_pos : 0 < t := by nlinarith [hA]
  have ht288 : 288 ≤ t := by nlinarith [hA]
  have hR_sq : (Real.sqrt t / 3) ^ 2 = t / 9 := by
    rw [div_pow, Real.sq_sqrt ht_pos.le]; norm_num
  have hsqrt_le : Real.sqrt t ≤ t / 16 := by
    have hsq : (Real.sqrt t) ^ 2 ≤ (t / 16) ^ 2 := by
      rw [Real.sq_sqrt ht_pos.le]; nlinarith [ht288]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity : 0 ≤ t / 16) hsq
  have hB_quad : (1 / 2 : ℝ) * B ^ 2 + (1 / 2 : ℝ) * B + 20 ≤ 2 * A ^ 2 := by
    nlinarith [hB, hBA, hA]
  have hA_sq : 2 * A ^ 2 ≤ t / 4 := by linarith
  rw [div_le_one (half_pos ht_pos), hR_sq]
  linarith [hsqrt_le, hB_quad, hA_sq]

private lemma side2_hR {t A B σ v : ℝ} (hB : 1 ≤ B) (hA : 6 ≤ A) (hBA : B + 2 ≤ A)
    (ht : 8 * A ^ 2 ≤ t) (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ B) (hv : |v| ≤ Real.sqrt t / 3) :
    ‖horizGammaLogRem t (((1 - σ : ℝ) : ℂ) + (t : ℂ) * I) ((σ : ℂ) + (v : ℂ) * I)‖ ≤
      ((1 / 2 : ℝ) * |v| ^ 2 + (5 / 4 : ℝ) * |v| +
        ((1 / 2 : ℝ) * B ^ 2 + (1 / 2 : ℝ) * B + 20)) / (t / 2) := by
  have ht_pos : 0 < t := by nlinarith [hA]
  have ht288 : 288 ≤ t := by nlinarith [hA]
  have hRem := norm_horizGammaLogRem_le (t := t) (A := A) (B := B) (x := 1 - σ) (a := σ)
    (v := v) (C0 := 16) hB hA hBA ht (by linarith) (by linarith) (by linarith)
    (by linarith) (hv.trans (sqrt_div_three_le_div_five ht288)) (Or.inr rfl)
  refine hRem.trans (div_le_div_of_nonneg_right ?_ (half_pos ht_pos).le)
  have hadd : (1 - σ + σ) / 2 = 1 / 2 := by ring
  rw [hadd]
  nlinarith [hB, abs_nonneg v, sq_nonneg |v|]

private lemma main_sum_re_eq_horizApprox (t A : ℝ) (N : ℕ) (σ : ℝ) (ht : 0 < t) :
    let s : ℂ := (σ : ℂ) + (t : ℂ) * I
    let s' : ℂ := ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I
    let X : ℝ := Real.sqrt (t / (2 * π))
    let S₁ : ℂ := ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s) *
      (ExplicitPrimeAbundancy.ratWeight0 A (Real.log (X / ((n : ℝ) + 1))) : ℂ)
    let S₂ : ℂ := ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s') *
      (ExplicitPrimeAbundancy.ratWeight0 A (Real.log (X / ((n : ℝ) + 1))) : ℂ)
    let χ₀ : ℂ := ((X ^ (1 - 2 * σ) : ℝ) : ℂ) *
      Complex.exp (-I * ((2 * ExplicitPrimeAbundancy.thetaMain t : ℝ) : ℂ))
    (S₁ + χ₀ * conj S₂).re = horizApprox t A N σ := by
  intro s s' X S₁ S₂ χ₀
  have hX_pos : 0 < X := Real.sqrt_pos.mpr (by positivity)
  dsimp only [S₁, S₂]
  rw [horizApprox_eq]
  dsimp only
  rw [Complex.add_re, Complex.re_sum, map_sum, Finset.mul_sum, Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  set k : ℝ := (n : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
  set w : ℝ := ExplicitPrimeAbundancy.ratWeight0 A (Real.log (X / k))
  have h1 : (((k : ℂ) ^ (-s)) * (w : ℂ)).re = k ^ (-σ) * (w * Real.cos (t * Real.log k)) := by
    have hpow : (k : ℂ) ^ (-s) = ((k ^ (-σ) : ℝ) : ℂ) *
        Complex.exp (-(((t * Real.log k : ℝ) : ℂ) * I)) := by
      rw [Complex.cpow_def_of_ne_zero hk_ne, ← Complex.ofReal_log hk_pos.le,
        Real.rpow_def_of_pos hk_pos, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp only [s]; push_cast; ring
    have hre0 : (-(((t * Real.log k : ℝ) : ℂ) * I)).re = 0 := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero]
    have him0 : (-(((t * Real.log k : ℝ) : ℂ) * I)).im = -(t * Real.log k) := by
      simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    rw [hpow, mul_right_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_re,
      hre0, him0, Real.exp_zero, Real.cos_neg]
    ring
  have h2 : (χ₀ * conj (((k : ℂ) ^ (-s')) * (w : ℂ))).re =
      X ^ (1 - 2 * σ) * k ^ (σ - 1) *
        (w * Real.cos (2 * ExplicitPrimeAbundancy.thetaMain t - t * Real.log k)) := by
    have hpow' : conj ((k : ℂ) ^ (-s')) = ((k ^ (σ - 1) : ℝ) : ℂ) *
        Complex.exp (((t * Real.log k : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_def_of_ne_zero hk_ne, ← Complex.ofReal_log hk_pos.le, ← Complex.exp_conj,
        Real.rpow_def_of_pos hk_pos, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [s', map_mul, map_neg, map_add, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [map_mul, Complex.conj_ofReal, hpow']
    have hprod : χ₀ * (((k ^ (σ - 1) : ℝ) : ℂ) *
          Complex.exp (((t * Real.log k : ℝ) : ℂ) * I) * (w : ℂ)) =
        ((X ^ (1 - 2 * σ) * k ^ (σ - 1) * w : ℝ) : ℂ) *
          Complex.exp
            (-(((2 * ExplicitPrimeAbundancy.thetaMain t - t * Real.log k : ℝ) : ℂ) * I)) := by
      simp only [χ₀]
      have harg : -I * ((2 * ExplicitPrimeAbundancy.thetaMain t : ℝ) : ℂ) +
            ((t * Real.log k : ℝ) : ℂ) * I =
          -(((2 * ExplicitPrimeAbundancy.thetaMain t - t * Real.log k : ℝ) : ℂ) * I) := by
        push_cast; ring
      calc ((X ^ (1 - 2 * σ) : ℝ) : ℂ) *
            Complex.exp (-I * ((2 * ExplicitPrimeAbundancy.thetaMain t : ℝ) : ℂ)) *
            (((k ^ (σ - 1) : ℝ) : ℂ) *
              Complex.exp (((t * Real.log k : ℝ) : ℂ) * I) * (w : ℂ))
          = ((X ^ (1 - 2 * σ) * k ^ (σ - 1) * w : ℝ) : ℂ) *
              (Complex.exp (-I * ((2 * ExplicitPrimeAbundancy.thetaMain t : ℝ) : ℂ)) *
                Complex.exp (((t * Real.log k : ℝ) : ℂ) * I)) := by push_cast; ring
        _ = _ := by rw [← Complex.exp_add, harg]
    have hre0 :
        (-(((2 * ExplicitPrimeAbundancy.thetaMain t - t * Real.log k : ℝ) : ℂ) * I)).re = 0 := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero]
    have him0 :
        (-(((2 * ExplicitPrimeAbundancy.thetaMain t - t * Real.log k : ℝ) : ℂ) * I)).im =
          -(2 * ExplicitPrimeAbundancy.thetaMain t - t * Real.log k) := by
      simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    rw [hprod, Complex.re_ofReal_mul, Complex.exp_re, hre0, him0, Real.exp_zero, Real.cos_neg]
    ring
  have hcast : (n : ℂ) + 1 = (k : ℂ) := by simp only [k]; push_cast; rfl
  rw [hcast, h1, h2]

/-! ### 3. Uniform horizontal-line smoothed approximate functional equation -/

/-- Uniform horizontal-line smoothed approximate functional equation for
`Re (riemannZeta (σ + i * t))` on `1 / 2 ≤ σ ≤ B` whenever `1 ≤ B`, `6 ≤ A`, `B + 2 ≤ A`,
`8 * A ^ 2 ≤ t`, and `1 ≤ N ≤ t / (2 * π)`. -/
theorem abs_re_riemannZeta_sub_horizApprox_le {t A B σ : ℝ} {N : ℕ}
    (hB : 1 ≤ B) (hA : 6 ≤ A) (hBA : B + 2 ≤ A) (ht : 8 * A ^ 2 ≤ t)
    (hN : 1 ≤ N) (hNX : (N : ℝ) ≤ t / (2 * π)) (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ B) :
    |(riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re - horizApprox t A N σ| ≤
      horizErrorBound t A B N := by
  have ht_pos : 0 < t := by nlinarith [hA]
  have ht10 : 10 ≤ t := by nlinarith [hA]
  have ht32 : 32 ≤ t := by nlinarith [hA]
  have ht4B : 4 * B ≤ t := by nlinarith [hB, hBA, hA]
  have htAπ : A / π ≤ t := by
    have h1 : A / π ≤ A / 3 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) Real.pi_gt_three.le
    nlinarith [hA]
  have htCchi : 36 + (5 / 2 : ℝ) * B ^ 2 + (3 / 2 : ℝ) * B ≤ t := by
    nlinarith [hB, hBA, hA]
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set s' : ℂ := ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I
  set X : ℝ := Real.sqrt (t / (2 * π))
  have hX_pos : 0 < X := Real.sqrt_pos.mpr (by positivity)
  have hX_ge1 : 1 ≤ X := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp only [Real.sqrt_one]]
    exact Real.sqrt_le_sqrt (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hA, Real.pi_lt_four])
  have hX_sq : X ^ 2 = t / (2 * π) := Real.sq_sqrt (by positivity)
  set σ₀ : ℝ := B + 1
  have hs'_eq : 1 - conj s = s' := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, s, s', Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        mul_one, sub_self, add_zero]
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, s, s', Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re,
        mul_zero, add_zero, zero_add, zero_sub, neg_neg]
  have hs_ne : s ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at this
    linarith
  have hΓs_ne : Gammaℝ s ≠ 0 := by
    have hge := norm_Gammaℝ_horiz_ge hB (by linarith : -B ≤ σ) hσ_hi ht4B ht32
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hge)
  have hΓs'_ne : Gammaℝ s' ≠ 0 := by
    have hge := norm_Gammaℝ_horiz_ge hB (by linarith : -B ≤ 1 - σ) (by linarith : 1 - σ ≤ B)
      ht4B ht32
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hge)
  set I₁ : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ v : ℝ, (Gammaℝ (s + ((σ₀ : ℂ) + (v : ℂ) * I)) / Gammaℝ s) *
      riemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
      ExplicitPrimeAbundancy.expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)
  set I₂ : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ v : ℝ, (Gammaℝ (s' + ((σ₀ : ℂ) + (v : ℂ) * I)) / Gammaℝ s') *
      riemannZeta (s' + ((σ₀ : ℂ) + (v : ℂ) * I)) *
      ExplicitPrimeAbundancy.expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)
  set P : ℂ := (ExplicitPrimeAbundancy.expRatKernel A (-s) -
    ExplicitPrimeAbundancy.expRatKernel A (1 - s)) / Gammaℝ s
  set χ : ℂ := conj (Gammaℝ s') / Gammaℝ s
  have hζ_eq : riemannZeta s = I₁ + χ * conj I₂ + P := by
    have hs_re : s.re = σ := by
      simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have hs_im : s.im = t := by
      simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    have hs'_re : s'.re = 1 - σ := by
      simp only [s', Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have hsm := ExplicitPrimeAbundancy.completedRiemannZeta_eq_smoothed_integral
      (s := s) (A := A) (σ₀ := σ₀) (by rw [hs_re]; exact hσ_lo) (by rw [hs_im]; exact ht10)
      hA (by
        rw [max_lt_iff, hs_re]
        exact ⟨by simp only [σ₀]; linarith, by simp only [σ₀]; linarith⟩)
      (by simp only [σ₀]; linarith)
    rw [hs'_eq] at hsm
    have hraw : ∀ (z : ℂ) (_hz_re : 1 < z.re + σ₀) (hΓz_ne : Gammaℝ z ≠ 0),
        ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, completedRiemannZeta (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I) =
        Gammaℝ z * (((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
          (Gammaℝ (z + ((σ₀ : ℂ) + (v : ℂ) * I)) / Gammaℝ z) *
            riemannZeta (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
            ExplicitPrimeAbundancy.expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I)) :=
      fun z hz_re hΓz_ne ↦ by
        rw [mul_left_comm (Gammaℝ z)]
        refine congrArg (((2 * π : ℝ) : ℂ)⁻¹ * ·) ?_
        rw [← MeasureTheory.integral_const_mul]
        congr 1; ext v
        have hne0 : z + ((σ₀ : ℂ) + (v : ℂ) * I) ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at this
          linarith
        have hΓv_ne : Gammaℝ (z + ((σ₀ : ℂ) + (v : ℂ) * I)) ≠ 0 := by
          rw [Gammaℝ_def]
          exact mul_ne_zero
            (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
            (Complex.Gamma_ne_zero_of_re_pos (by
              simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
                add_zero]
              linarith))
        have hΛv : completedRiemannZeta (z + ((σ₀ : ℂ) + (v : ℂ) * I)) =
            Gammaℝ (z + ((σ₀ : ℂ) + (v : ℂ) * I)) *
              riemannZeta (z + ((σ₀ : ℂ) + (v : ℂ) * I)) := by
          rw [riemannZeta_def_of_ne_zero hne0, mul_div_cancel₀ _ hΓv_ne]
        rw [hΛv]
        field_simp [hΓz_ne]
    have hraw₁ : ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, completedRiemannZeta (s + ((σ₀ : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I) =
        Gammaℝ s * I₁ := hraw s (by rw [hs_re]; simp only [σ₀]; linarith) hΓs_ne
    have hraw₂ : ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, completedRiemannZeta (s' + ((σ₀ : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.expRatKernel A ((σ₀ : ℂ) + (v : ℂ) * I) =
        Gammaℝ s' * I₂ := hraw s' (by rw [hs'_re]; simp only [σ₀]; linarith) hΓs'_ne
    rw [riemannZeta_def_of_ne_zero hs_ne, hsm, hraw₁, hraw₂]
    simp only [χ, P, map_mul]
    field_simp [hΓs_ne]
    ring
  set S₁ : ℂ := ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s) *
    (ExplicitPrimeAbundancy.ratWeight0 A (Real.log (X / ((n : ℝ) + 1))) : ℂ)
  set S₂ : ℂ := ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s') *
    (ExplicitPrimeAbundancy.ratWeight0 A (Real.log (X / ((n : ℝ) + 1))) : ℂ)
  set χ₀ : ℂ := ((X ^ (1 - 2 * σ) : ℝ) : ℂ) *
    Complex.exp (-I * ((2 * ExplicitPrimeAbundancy.thetaMain t : ℝ) : ℂ))
  have hre_main := main_sum_re_eq_horizApprox t A N σ ht_pos
  dsimp only at hre_main
  change (S₁ + χ₀ * conj S₂).re = horizApprox t A N σ at hre_main
  have hdiff_re : |(riemannZeta s).re - horizApprox t A N σ| ≤
      ‖I₁ - S₁‖ + ‖χ‖ * ‖I₂ - S₂‖ + ‖χ - χ₀‖ * ‖S₂‖ + ‖P‖ := by
    rw [← hre_main, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    have halg : riemannZeta s - (S₁ + χ₀ * conj S₂) =
        (I₁ - S₁) + χ * conj (I₂ - S₂) + (χ - χ₀) * conj S₂ + P := by
      rw [hζ_eq, map_sub]; ring
    rw [halg]
    have ht1 := norm_add_le ((I₁ - S₁) + χ * conj (I₂ - S₂) + (χ - χ₀) * conj S₂) P
    have ht2 := norm_add_le ((I₁ - S₁) + χ * conj (I₂ - S₂)) ((χ - χ₀) * conj S₂)
    have ht3 := norm_add_le (I₁ - S₁) (χ * conj (I₂ - S₂))
    rw [norm_mul, Complex.norm_conj] at ht2 ht3
    linarith [ht1, ht2, ht3]
  set M1 : ℝ := horizMainErrBound t A B (B + 1) (B ^ 2 + B + 6)
  set M2 : ℝ := horizMainErrBound t A B (5 / 4 : ℝ) ((1 / 2 : ℝ) * B ^ 2 + (1 / 2 : ℝ) * B + 20)
  set Ctail : ℝ := horizTailConst t A B
  set Cchi : ℝ := 36 + (5 / 2 : ℝ) * B ^ 2 + (3 / 2 : ℝ) * B
  set epsChi : ℝ := Cchi / t + (3 / 2 : ℝ) * (Cchi / t) ^ 2
  set HN : ℝ := 1 + Real.log (N : ℝ)
  set Tbase : ℝ := Ctail * X ^ (A - 1) * (N : ℝ) ^ (-(A - 3 / 2 : ℝ))
  have hM1_nn : 0 ≤ M1 :=
    horizMainErrBound_nonneg ht_pos (by linarith) (by linarith) (by positivity)
  have hM2_nn : 0 ≤ M2 :=
    horizMainErrBound_nonneg ht_pos (by linarith) (by norm_num) (by positivity)
  have hCtail_nn : 0 ≤ Ctail := horizTailConst_nonneg ht_pos (by linarith)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hHN : ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ ≤ HN := sum_inv_le_one_add_log hN
  have hside1 : ‖I₁ - S₁‖ ≤ M1 * Real.sqrt X * HN + Tbase / (A - 3 / 2 : ℝ) := by
    have hbase := horiz_side_approx_le (t := t) (A := A) (B := B) (x := σ) (a := 1 / 2)
      (a1 := B + 1) (a0 := B ^ 2 + B + 6) (N := N) hB hA hBA ht hN
      (by linarith) hσ_hi le_rfl (by linarith) (by linarith) (by linarith)
      (by linarith) (by positivity) (side1_hq hB hA hBA ht)
      (fun v hv ↦ side1_hR hB hA hBA ht hσ_lo hσ_hi hv)
    have hsum1 : ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(σ + 1 / 2 : ℝ)) ≤ HN := by
      refine le_trans (Finset.sum_le_sum fun n _ ↦ ?_) hHN
      have hk_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
    have hmain1 : M1 * X ^ (1 / 2 : ℝ) *
        (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(σ + 1 / 2 : ℝ))) ≤
        M1 * Real.sqrt X * HN := by
      rw [Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left hsum1 (by positivity)
    have hN_pow1 : (N : ℝ) ^ (-(σ + A - 2)) ≤ (N : ℝ) ^ (-(A - 3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hden1 : (σ + A - 2)⁻¹ ≤ (A - 3 / 2 : ℝ)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    have htail1 : Ctail * X ^ (A - 1) * ((N : ℝ) ^ (-(σ + A - 2)) / (σ + A - 2)) ≤
        Tbase / (A - 3 / 2 : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv Tbase]
      have h1 : (N : ℝ) ^ (-(σ + A - 2)) * (σ + A - 2)⁻¹ ≤
          (N : ℝ) ^ (-(A - 3 / 2 : ℝ)) * (A - 3 / 2 : ℝ)⁻¹ :=
        mul_le_mul hN_pow1 hden1 (inv_nonneg.mpr (by linarith)) (by positivity)
      calc Ctail * X ^ (A - 1) * ((N : ℝ) ^ (-(σ + A - 2)) * (σ + A - 2)⁻¹)
          ≤ Ctail * X ^ (A - 1) * ((N : ℝ) ^ (-(A - 3 / 2 : ℝ)) * (A - 3 / 2 : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Tbase * (A - 3 / 2 : ℝ)⁻¹ := by simp only [Tbase]; ring
    exact hbase.trans (add_le_add hmain1 htail1)
  have hside2 : X ^ (1 - 2 * σ) * ‖I₂ - S₂‖ ≤
      M2 * Real.sqrt X * HN + Tbase / (A - 1 - B) := by
    have hbase := horiz_side_approx_le (t := t) (A := A) (B := B) (x := 1 - σ) (a := σ)
      (a1 := 5 / 4) (a0 := (1 / 2 : ℝ) * B ^ 2 + (1 / 2 : ℝ) * B + 20) (N := N)
      hB hA hBA ht hN (by linarith) (by linarith) hσ_lo hσ_hi (by linarith) (by linarith)
      (by norm_num) (by positivity) (side2_hq hB hA hBA ht)
      (fun v hv ↦ side2_hR hB hA hBA ht hσ_lo hσ_hi hv)
    have hsum2 : ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-((1 - σ) + σ)) ≤ HN := by
      refine le_trans (Finset.sum_le_sum fun n _ ↦ ?_) hHN
      rw [show -((1 - σ) + σ) = (-1 : ℝ) by ring, Real.rpow_neg_one]
    have hX_pow2 : X ^ (1 - 2 * σ) * X ^ σ ≤ Real.sqrt X := by
      rw [← Real.rpow_add hX_pos, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have hmain2 : X ^ (1 - 2 * σ) * (M2 * X ^ σ *
        (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-((1 - σ) + σ)))) ≤
        M2 * Real.sqrt X * HN := by
      have h1 : M2 * (X ^ (1 - 2 * σ) * X ^ σ) *
          (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-((1 - σ) + σ))) ≤
          M2 * Real.sqrt X * HN :=
        mul_le_mul (mul_le_mul_of_nonneg_left hX_pow2 hM2_nn) hsum2
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      calc X ^ (1 - 2 * σ) * (M2 * X ^ σ * _)
          = M2 * (X ^ (1 - 2 * σ) * X ^ σ) * _ := by ring
        _ ≤ M2 * Real.sqrt X * HN := h1
    have hNX_le1 : (N : ℝ) / X ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), hX_sq]; exact hNX
    have hNX_pow : X ^ (1 - 2 * σ) * (N : ℝ) ^ (-((1 - σ) + A - 2)) ≤
        (N : ℝ) ^ (-(A - 3 / 2 : ℝ)) := by
      have hid : X ^ (1 - 2 * σ) * (N : ℝ) ^ (-((1 - σ) + A - 2)) =
          ((N : ℝ) / X ^ 2) ^ (σ - 1 / 2 : ℝ) * (N : ℝ) ^ (-(A - 3 / 2 : ℝ)) := by
        rw [Real.div_rpow hN_pos.le (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity : 0 ≤ X ^ 2), ← Real.rpow_natCast X 2,
          ← Real.rpow_mul hX_pos.le, Nat.cast_ofNat, mul_right_comm, ← Real.rpow_add hN_pos,
          mul_comm]
        congr 1
        · congr 1; ring
        · congr 1; ring
      have hratio_le1 : ((N : ℝ) / X ^ 2) ^ (σ - 1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one (by positivity) hNX_le1 (by linarith)
      rw [hid]
      exact mul_le_of_le_one_left (by positivity) hratio_le1
    have hden2 : ((1 - σ) + A - 2)⁻¹ ≤ (A - 1 - B)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    have htail2 : X ^ (1 - 2 * σ) *
        (Ctail * X ^ (A - 1) * ((N : ℝ) ^ (-((1 - σ) + A - 2)) / ((1 - σ) + A - 2))) ≤
        Tbase / (A - 1 - B) := by
      rw [div_eq_mul_inv, div_eq_mul_inv Tbase]
      have h1 : Ctail * X ^ (A - 1) * (X ^ (1 - 2 * σ) * (N : ℝ) ^ (-((1 - σ) + A - 2))) *
            ((1 - σ) + A - 2)⁻¹ ≤
          Ctail * X ^ (A - 1) * (N : ℝ) ^ (-(A - 3 / 2 : ℝ)) * (A - 1 - B)⁻¹ :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hNX_pow (by positivity))
          hden2 (inv_nonneg.mpr (by linarith)) (by positivity)
      calc X ^ (1 - 2 * σ) *
            (Ctail * X ^ (A - 1) * ((N : ℝ) ^ (-((1 - σ) + A - 2)) * ((1 - σ) + A - 2)⁻¹))
          = Ctail * X ^ (A - 1) * (X ^ (1 - 2 * σ) * (N : ℝ) ^ (-((1 - σ) + A - 2))) *
              ((1 - σ) + A - 2)⁻¹ := by ring
        _ ≤ Ctail * X ^ (A - 1) * (N : ℝ) ^ (-(A - 3 / 2 : ℝ)) * (A - 1 - B)⁻¹ := h1
        _ = Tbase * (A - 1 - B)⁻¹ := by simp only [Tbase]
    calc X ^ (1 - 2 * σ) * ‖I₂ - S₂‖
        ≤ X ^ (1 - 2 * σ) * (M2 * X ^ σ * _ + Ctail * X ^ (A - 1) * _) :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = X ^ (1 - 2 * σ) * (M2 * X ^ σ * _) + X ^ (1 - 2 * σ) * (Ctail * X ^ (A - 1) * _) := by
          ring
      _ ≤ (M2 * Real.sqrt X * HN) + Tbase / (A - 1 - B) := add_le_add hmain2 htail2
  have hchi_diff : ‖χ - χ₀‖ ≤ epsChi * X ^ (1 - 2 * σ) := by
    have h := norm_chi_sub_main_le (B := B) (σ := σ) (t := t) hB (by linarith) hσ_hi ht4B htCchi
    dsimp only at h
    rw [hs'_eq] at h
    exact h
  have hchi0_norm : ‖χ₀‖ = X ^ (1 - 2 * σ) := by
    simp only [χ₀, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hX_pos _).le]
    rw [show ‖Complex.exp (-I * ((2 * ExplicitPrimeAbundancy.thetaMain t : ℝ) : ℂ))‖ = 1 by
      rw [Complex.norm_exp]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, neg_zero,
        Real.exp_zero],
      mul_one]
  have hchi_norm : ‖χ‖ ≤ (1 + epsChi) * X ^ (1 - 2 * σ) := by
    have htri : ‖χ‖ ≤ ‖χ₀‖ + ‖χ - χ₀‖ := by
      have h1 := norm_add_le χ₀ (χ - χ₀)
      simpa only [add_sub_cancel] using h1
    linarith [htri, hchi0_norm, hchi_diff]
  have hS2_norm : X ^ (1 - 2 * σ) * ‖S₂‖ ≤ 2 * Real.sqrt (N : ℝ) := by
    have hsum : ‖S₂‖ ≤ ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (σ - 1) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul, show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.norm_real, Real.norm_eq_abs]
      have hre : (-s').re = σ - 1 := by
        simp only [Complex.neg_re, s', Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        ring
      rw [hre, abs_of_nonneg (ratWeight0_nonneg A _)]
      exact mul_le_of_le_one_right (by positivity) (ratWeight0_le_one A _)
    have hmul : X ^ (1 - 2 * σ) * ‖S₂‖ ≤
        ∑ n ∈ Finset.range N, X ^ (1 - 2 * σ) * ((n : ℝ) + 1) ^ (σ - 1) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    have hterm : ∑ n ∈ Finset.range N, X ^ (1 - 2 * σ) * ((n : ℝ) + 1) ^ (σ - 1) ≤
        ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hk_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hk_le_N : (n : ℝ) + 1 ≤ (N : ℝ) := by
        have : n + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hn)
        exact_mod_cast this
      have hk_le_X2 : ((n : ℝ) + 1) / X ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity), hX_sq]
        exact hk_le_N.trans hNX
      have hid : X ^ (1 - 2 * σ) * ((n : ℝ) + 1) ^ (σ - 1) =
          (((n : ℝ) + 1) / X ^ 2) ^ (σ - 1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.div_rpow hk_pos.le (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity : 0 ≤ X ^ 2), ← Real.rpow_natCast X 2,
          ← Real.rpow_mul hX_pos.le, Nat.cast_ofNat, mul_right_comm, ← Real.rpow_add hk_pos,
          mul_comm]
        congr 1
        · congr 1; ring
        · congr 1; ring
      rw [hid]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one (by positivity) hk_le_X2 (by linarith))
    exact hmul.trans (hterm.trans (ExplicitPrimeAbundancy.sum_inv_sqrt_le_two_sqrt N))
  have hP_norm : ‖P‖ ≤ (6 * π / A) * π ^ (B / 2) * Real.exp (2 * B + 1) * t ^ ((B + 1) / 2) *
      Real.exp (-(π / A) * t) :=
    norm_horiz_polar_le (B := B) (A := A) (σ := σ) (t := t) hB (by linarith)
      (by linarith) hσ_hi ht4B ht32 htAπ
  have heps_nn : 0 ≤ epsChi := by simp only [epsChi, Cchi]; positivity
  have hterm2_bd : ‖χ‖ * ‖I₂ - S₂‖ ≤
      (1 + epsChi) * (M2 * Real.sqrt X * HN + Tbase / (A - 1 - B)) := by
    calc ‖χ‖ * ‖I₂ - S₂‖
        ≤ ((1 + epsChi) * X ^ (1 - 2 * σ)) * ‖I₂ - S₂‖ :=
          mul_le_mul_of_nonneg_right hchi_norm (norm_nonneg _)
      _ = (1 + epsChi) * (X ^ (1 - 2 * σ) * ‖I₂ - S₂‖) := by ring
      _ ≤ (1 + epsChi) * (M2 * Real.sqrt X * HN + Tbase / (A - 1 - B)) :=
          mul_le_mul_of_nonneg_left hside2 (by linarith)
  have hterm3_bd : ‖χ - χ₀‖ * ‖S₂‖ ≤ 2 * epsChi * Real.sqrt (N : ℝ) := by
    calc ‖χ - χ₀‖ * ‖S₂‖
        ≤ (epsChi * X ^ (1 - 2 * σ)) * ‖S₂‖ := mul_le_mul_of_nonneg_right hchi_diff (norm_nonneg _)
      _ = epsChi * (X ^ (1 - 2 * σ) * ‖S₂‖) := by ring
      _ ≤ epsChi * (2 * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left hS2_norm heps_nn
      _ = 2 * epsChi * Real.sqrt (N : ℝ) := by ring
  rw [horizErrorBound_eq]
  change |(riemannZeta s).re - horizApprox t A N σ| ≤
    (M1 * Real.sqrt X * HN + Tbase / (A - 3 / 2 : ℝ)) +
      (1 + epsChi) * (M2 * Real.sqrt X * HN + Tbase / (A - 1 - B)) +
      2 * epsChi * Real.sqrt (N : ℝ) +
      (6 * π / A) * π ^ (B / 2) * Real.exp (2 * B + 1) * t ^ ((B + 1) / 2) *
        Real.exp (-(π / A) * t)
  linarith [hdiff_re, hside1, hterm2_bd, hterm3_bd, hP_norm]

/-! ### 4. Monotone-endpoint interval lower bound and grid positivity reduction -/

/-- Monotone-endpoint interval lower bound `horizIntervalLB t A N a b ≤ horizApprox t A N σ`
whenever `0 < t`, `N ≤ t / (2 * π)`, and `a ≤ σ ≤ b`. -/
theorem horizIntervalLB_le_horizApprox {t A : ℝ} {N : ℕ} {a b σ : ℝ}
    (ht : 0 < t) (hNX : (N : ℝ) ≤ t / (2 * π)) (hσa : a ≤ σ) (hσb : σ ≤ b) :
    horizIntervalLB t A N a b ≤ horizApprox t A N σ := by
  rw [horizIntervalLB_eq, horizApprox_eq]
  dsimp only
  set X : ℝ := Real.sqrt (t / (2 * π))
  have hX_pos : 0 < X := Real.sqrt_pos.mpr (by positivity)
  have hX_sq : X ^ 2 = t / (2 * π) := Real.sq_sqrt (by positivity)
  refine Finset.sum_le_sum fun n hn ↦ ?_
  set k : ℝ := (n : ℝ) + 1
  have hk_ge1 : 1 ≤ k := by simp only [k]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk_pos : 0 < k := by linarith
  have hk_le_X2 : k ≤ X ^ 2 := by
    have hnN : (n : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hn)
    rw [hX_sq]
    exact hnN.trans hNX
  have hmono_k : ∀ {u₁ u₂ : ℝ}, u₁ ≤ u₂ → k ^ (-u₂) ≤ k ^ (-u₁) := fun hu ↦
    Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
  have hmono_X : ∀ {u₁ u₂ : ℝ}, u₁ ≤ u₂ →
      X ^ (1 - 2 * u₂) * k ^ (u₂ - 1) ≤ X ^ (1 - 2 * u₁) * k ^ (u₁ - 1) := fun {u₁ u₂} hu ↦ by
    have hpow : k ^ (u₂ - u₁) ≤ X ^ (2 * (u₂ - u₁)) := by
      have h1 := Real.rpow_le_rpow hk_pos.le hk_le_X2 (sub_nonneg.mpr hu)
      rwa [← Real.rpow_natCast X 2, ← Real.rpow_mul hX_pos.le, Nat.cast_ofNat] at h1
    have hmul : X ^ (1 - 2 * u₂) * k ^ (u₂ - u₁) * k ^ (u₁ - 1) ≤
        X ^ (1 - 2 * u₂) * X ^ (2 * (u₂ - u₁)) * k ^ (u₁ - 1) := by gcongr
    have hl : k ^ (u₂ - u₁) * k ^ (u₁ - 1) = k ^ (u₂ - 1) := by
      rw [← Real.rpow_add hk_pos]; congr 1; ring
    have hr : X ^ (1 - 2 * u₂) * X ^ (2 * (u₂ - u₁)) = X ^ (1 - 2 * u₁) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    rw [mul_assoc, hl] at hmul
    rw [hr] at hmul
    exact hmul
  set w : ℝ := ExplicitPrimeAbundancy.ratWeight0 A (Real.log (X / k))
  set wc : ℝ := w * Real.cos (t * Real.log k)
  set wd : ℝ := w * Real.cos (2 * ExplicitPrimeAbundancy.thetaMain t - t * Real.log k)
  have h1 : (if 0 ≤ wc then k ^ (-b) else k ^ (-a)) * wc ≤ k ^ (-σ) * wc := by
    split_ifs with hwc
    · exact mul_le_mul_of_nonneg_right (hmono_k hσb) hwc
    · exact mul_le_mul_of_nonpos_right (hmono_k hσa) (le_of_not_ge hwc)
  have h2 : (if 0 ≤ wd then X ^ (1 - 2 * b) * k ^ (b - 1)
      else X ^ (1 - 2 * a) * k ^ (a - 1)) * wd ≤ X ^ (1 - 2 * σ) * k ^ (σ - 1) * wd := by
    split_ifs with hwd
    · exact mul_le_mul_of_nonneg_right (hmono_X hσb) hwd
    · exact mul_le_mul_of_nonpos_right (hmono_X hσa) (le_of_not_ge hwd)
  exact add_le_add h1 h2

/-- Uniform-grid positivity reduction: if `|Re ζ(σ + i * t) - horizApprox t A N σ| ≤ E` on
`[σ₁, σ₂]` and `E < horizIntervalLB` holds on each of `K` equal subintervals, then
`0 < Re ζ(σ + i * t)` for all `σ ∈ [σ₁, σ₂]`. -/
theorem re_riemannZeta_pos_of_uniform_grid {t A E σ₁ σ₂ : ℝ} {N K : ℕ}
    (ht : 0 < t) (hNX : (N : ℝ) ≤ t / (2 * π)) (hK : 0 < K) (hσ₁₂ : σ₁ ≤ σ₂)
    (herr : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ →
      |(riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re - horizApprox t A N σ| ≤ E)
    (hgrid : ∀ j : Fin K,
      E < horizIntervalLB t A N
        (σ₁ + (j : ℝ) / (K : ℝ) * (σ₂ - σ₁))
        (σ₁ + ((j : ℝ) + 1) / (K : ℝ) * (σ₂ - σ₁))) :
    ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → 0 < (riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re := by
  intro σ hσ1 hσ2
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsub : ∃ j : Fin K,
      σ₁ + (j : ℝ) / (K : ℝ) * (σ₂ - σ₁) ≤ σ ∧
      σ ≤ σ₁ + ((j : ℝ) + 1) / (K : ℝ) * (σ₂ - σ₁) := by
    rcases eq_or_lt_of_le hσ2 with rfl | hσ_lt
    · refine ⟨⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩, ?_, ?_⟩
      · have hj : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          rw [Nat.cast_sub hK, Nat.cast_one]
        rw [hj]
        have hdiv : ((K : ℝ) - 1) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by linarith)
        nlinarith [hσ₁₂]
      · have hj : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
          rw [Nat.cast_sub hK, Nat.cast_one]; ring
        rw [hj, div_self hK_pos.ne', one_mul]
        linarith
    · have hwidth : 0 < σ₂ - σ₁ := by linarith
      set q : ℝ := (K : ℝ) * (σ - σ₁) / (σ₂ - σ₁)
      have hq_nn : 0 ≤ q := div_nonneg (mul_nonneg hK_pos.le (by linarith)) hwidth.le
      have hq_lt : q < (K : ℝ) := by
        simp only [q, mul_div_assoc]
        exact mul_lt_of_lt_one_right hK_pos ((div_lt_one hwidth).mpr (by linarith))
      set m : ℕ := Nat.floor q
      have hm_lt : m < K :=
        (Nat.cast_lt (α := ℝ)).mp (lt_of_le_of_lt (Nat.floor_le hq_nn) hq_lt)
      refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
      · have hm_le : (m : ℝ) ≤ q := Nat.floor_le hq_nn
        have h1 : (m : ℝ) / (K : ℝ) * (σ₂ - σ₁) ≤ q / (K : ℝ) * (σ₂ - σ₁) := by
          gcongr
        have hq_eq : q / (K : ℝ) * (σ₂ - σ₁) = σ - σ₁ := by
          simp only [q]; field_simp [hK_pos.ne', hwidth.ne']
        linarith [h1, hq_eq]
      · have hm_gt : q < (m : ℝ) + 1 := Nat.lt_floor_add_one q
        have h1 : q / (K : ℝ) * (σ₂ - σ₁) ≤ ((m : ℝ) + 1) / (K : ℝ) * (σ₂ - σ₁) := by
          gcongr
        have hq_eq : q / (K : ℝ) * (σ₂ - σ₁) = σ - σ₁ := by
          simp only [q]; field_simp [hK_pos.ne', hwidth.ne']
        linarith [h1, hq_eq]
  obtain ⟨j, ha, hb⟩ := hsub
  have hj := hgrid j
  have hmono := horizIntervalLB_le_horizApprox (A := A) (N := N) ht hNX ha hb
  have herr_σ := abs_le.mp (herr σ hσ1 hσ2)
  linarith [hj, hmono, herr_σ.1]

/-- Uniform-grid horizontal positivity reduction specialized to the explicit horizontal-line
error envelope `horizErrorBound t A B N`. -/
theorem re_riemannZeta_pos_of_horiz_grid {t A B E σ₁ σ₂ : ℝ} {N K : ℕ}
    (hB : 1 ≤ B) (hA : 6 ≤ A) (hBA : B + 2 ≤ A) (ht : 8 * A ^ 2 ≤ t)
    (hN : 1 ≤ N) (hNX : (N : ℝ) ≤ t / (2 * π)) (hK : 0 < K)
    (hσ_lo : 1 / 2 ≤ σ₁) (hσ₁₂ : σ₁ ≤ σ₂) (hσ_hi : σ₂ ≤ B)
    (hE : horizErrorBound t A B N ≤ E)
    (hgrid : ∀ j : Fin K,
      E < horizIntervalLB t A N
        (σ₁ + (j : ℝ) / (K : ℝ) * (σ₂ - σ₁))
        (σ₁ + ((j : ℝ) + 1) / (K : ℝ) * (σ₂ - σ₁))) :
    ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → 0 < (riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re :=
  re_riemannZeta_pos_of_uniform_grid (by nlinarith [hA]) hNX hK hσ₁₂
    (fun σ h1 h2 ↦ (abs_re_riemannZeta_sub_horizApprox_le hB hA hBA ht hN hNX
      (hσ_lo.trans h1) (h2.trans hσ_hi)).trans hE)
    hgrid

end

end PaperLib.NumberTheory.RiemannZeta
