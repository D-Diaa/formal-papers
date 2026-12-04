module

public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.Kernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.InverseGaussian.Basic

/-!
# Spatial and Gaussian-Weighted Laplace Transforms of Dufresne's Kernel

This module establishes nonnegativity, integrability, continuity, and closed-form Laplace
transforms of Dufresne's real hypergeometric moment kernel `realDufresneKernel μ r y` for
`r > -1` under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.realDufresneKernel_nonneg`: nonnegativity of
  `realDufresneKernel μ r y` for `r > -1` and `y > 0`, obtained via Euler's hypergeometric
  transformation when `μ + 2 r + 1 < 0`.
* `PaperLib.ProbabilityTheory.integrableOn_exp_neg_mul_realDufresneKernel`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_mul_realDufresneKernel`: integrability and
  closed-form spatial Laplace transform of `y ↦ realDufresneKernel μ r y` on `(0, ∞)` for
  `|μ| < γ` and `r < (γ - μ) / 2`.
* `PaperLib.ProbabilityTheory.integral_levyFirstPassage_laplace`: Laplace transform of the Lévy
  first-passage density on `(0, ∞)`, derived from the inverse Gaussian probability density.
* `PaperLib.ProbabilityTheory.continuousOn_dufresneGaussianIntegral`,
  `PaperLib.ProbabilityTheory.integrableOn_exp_mul_dufresneGaussianIntegral`,
  `PaperLib.ProbabilityTheory.laplace_dufresneGaussianIntegral`: continuity on `(0, ∞)`,
  integrability, and closed-form Laplace transform of the Gaussian-weighted Dufresne kernel
  integral via Tonelli's theorem.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Nat

namespace PaperLib.ProbabilityTheory

/-! ### Nonnegativity, Euler transformation, and continuity of `realDufresneKernel` -/

private lemma ascPochhammer_eval_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

private lemma ascPochhammer_eval_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma ascPochhammer_eval_eq_gamma_div {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = Real.Gamma (a + n) / Real.Gamma a := by
  induction n with
  | zero =>
    simp [div_self (Real.Gamma_pos_of_pos ha).ne']
  | succ k ih =>
    have hak : 0 < a + (k : ℝ) := by positivity
    rw [ascPochhammer_succ_eval, ih, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hak.ne']
    ring

private lemma ordinaryHypergeometricCoefficient_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (n : ℕ) :
    0 ≤ ordinaryHypergeometricCoefficient a b c n := by
  dsimp [ordinaryHypergeometricCoefficient]
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (ascPochhammer_eval_nonneg ha n))
      (ascPochhammer_eval_nonneg hb n))
    (inv_nonneg.mpr (ascPochhammer_eval_pos hc n).le)

private lemma ordinaryHypergeometric_nonneg {a b c z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ ordinaryHypergeometric a b c z := by
  have hz : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hz0]
  rw [← (hasSum_ordinaryHypergeometric a b c hz).tsum_eq]
  exact tsum_nonneg fun n ↦
    mul_nonneg (ordinaryHypergeometricCoefficient_nonneg ha hb hc n) (pow_nonneg hz0 n)

private lemma ordinaryHypergeometric_zero_left_real (b c z : ℝ) :
    ordinaryHypergeometric 0 b c z = 1 := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_single 0]
  · simp
  · rintro (_ | k) hn
    · exact (hn rfl).elim
    · have h0 : (ascPochhammer ℝ (k + 1)).eval (0 : ℝ) = 0 := by
        rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
      simp [h0]

private lemma one_sub_exp_neg_two_mul_mem_Ioo {y : ℝ} (hy : 0 < y) :
    1 - Real.exp (-2 * y) ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), by linarith [Real.exp_pos (-2 * y)]⟩

private lemma realDufresneKernel_euler_transform (μ : ℝ) {r : ℝ} (hr : -1 < r)
    {y : ℝ} (hy : 0 < y) :
    realDufresneKernel μ r y =
      (Real.Gamma (r + 1) / Real.Gamma (2 * r + 2)) * Real.exp ((μ + 2 * r) * y) *
        (1 - Real.exp (-2 * y)) ^ (1 + 2 * r) *
        ordinaryHypergeometric (1 - μ) (1 + r) (2 + 2 * r) (1 - Real.exp (-2 * y)) := by
  have hmem := one_sub_exp_neg_two_mul_mem_Ioo hy
  have hz_abs : |1 - Real.exp (-2 * y)| < 1 := by
    rw [abs_of_nonneg hmem.1.le]; exact hmem.2
  have hc : ∀ n : ℕ, 2 + 2 * r + (n : ℝ) ≠ 0 := fun n ↦ by
    have : 0 < 2 + 2 * r + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact this.ne'
  rw [realDufresneKernel_of_ne_neg_one μ (by linarith) hy.le,
    Real.ordinaryHypergeometric_euler_transform (μ + 2 * r + 1) (1 + r) hc hz_abs]
  have h1 : 1 - (1 - Real.exp (-2 * y)) = Real.exp (-2 * y) := by ring
  have h2 : 2 + 2 * r - (μ + 2 * r + 1) - (1 + r) = -μ - r := by ring
  have h3 : 2 + 2 * r - (μ + 2 * r + 1) = 1 - μ := by ring
  have h4 : 2 + 2 * r - (1 + r) = 1 + r := by ring
  rw [h1, h2, h3, h4, ← Real.exp_mul]
  have hexp : Real.exp (-(μ * y)) * Real.exp (-2 * y * (-μ - r)) = Real.exp ((μ + 2 * r) * y) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.Gamma (r + 1) / Real.Gamma (2 * r + 2) * Real.exp (-(μ * y)) *
        (1 - Real.exp (-2 * y)) ^ (1 + 2 * r) *
        (Real.exp (-2 * y * (-μ - r)) *
          ordinaryHypergeometric (1 - μ) (1 + r) (2 + 2 * r) (1 - Real.exp (-2 * y)))
        = Real.Gamma (r + 1) / Real.Gamma (2 * r + 2) *
            (Real.exp (-(μ * y)) * Real.exp (-2 * y * (-μ - r))) *
            (1 - Real.exp (-2 * y)) ^ (1 + 2 * r) *
            ordinaryHypergeometric (1 - μ) (1 + r) (2 + 2 * r) (1 - Real.exp (-2 * y)) := by ring
    _ = Real.Gamma (r + 1) / Real.Gamma (2 * r + 2) * Real.exp ((μ + 2 * r) * y) *
          (1 - Real.exp (-2 * y)) ^ (1 + 2 * r) *
          ordinaryHypergeometric (1 - μ) (1 + r) (2 + 2 * r) (1 - Real.exp (-2 * y)) := by
      rw [hexp]

/-- **Nonnegativity of Dufresne's real kernel**: for every drift `μ : ℝ`, moment order
`r > -1`, and `y > 0`, `0 ≤ realDufresneKernel μ r y`. -/
theorem realDufresneKernel_nonneg (μ : ℝ) {r : ℝ} (hr : -1 < r) {y : ℝ} (hy : 0 < y) :
    0 ≤ realDufresneKernel μ r y := by
  have hmem := one_sub_exp_neg_two_mul_mem_Ioo hy
  have hG1 : 0 < Real.Gamma (r + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 * r + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : 0 ≤ (1 - Real.exp (-2 * y)) ^ (1 + 2 * r) := Real.rpow_nonneg hmem.1.le _
  by_cases ha : 0 ≤ μ + 2 * r + 1
  · rw [realDufresneKernel_of_ne_neg_one μ (by linarith) hy.le]
    have hhg : 0 ≤ ordinaryHypergeometric (μ + 2 * r + 1) (1 + r) (2 + 2 * r)
        (1 - Real.exp (-2 * y)) :=
      ordinaryHypergeometric_nonneg ha (by linarith) (by linarith) hmem.1.le hmem.2
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hG1.le hG2.le)
      (Real.exp_pos _).le) hpow) hhg
  · rw [realDufresneKernel_euler_transform μ hr hy]
    have h1mu : 0 ≤ 1 - μ := by linarith
    have hhg : 0 ≤ ordinaryHypergeometric (1 - μ) (1 + r) (2 + 2 * r)
        (1 - Real.exp (-2 * y)) :=
      ordinaryHypergeometric_nonneg h1mu (by linarith) (by linarith) hmem.1.le hmem.2
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hG1.le hG2.le)
      (Real.exp_pos _).le) hpow) hhg

private lemma continuousOn_realDufresneKernel (μ : ℝ) {r : ℝ} (hr : -1 < r) :
    ContinuousOn (fun y : ℝ ↦ realDufresneKernel μ r y) (Ioi 0) := by
  have hc : ∀ n : ℕ, (2 + 2 * r : ℝ) + (n : ℝ) ≠ 0 := fun n ↦ by
    have : 0 < 2 + 2 * r + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact this.ne'
  refine ContinuousOn.congr (f := fun y : ℝ ↦
      (Real.Gamma (r + 1) / Real.Gamma (2 * r + 2)) * Real.exp (-(μ * y)) *
        (1 - Real.exp (-2 * y)) ^ (1 + 2 * r) *
        ordinaryHypergeometric (μ + 2 * r + 1) (1 + r) (2 + 2 * r) (1 - Real.exp (-2 * y))) ?_ ?_
  · intro y hy
    have hmem := one_sub_exp_neg_two_mul_mem_Ioo hy
    have hz_norm : ‖1 - Real.exp (-2 * y)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hmem.1.le]; exact hmem.2
    have hcont_z : ContinuousAt (fun y : ℝ ↦ 1 - Real.exp (-2 * y)) y := by fun_prop
    have hcont_pow : ContinuousAt (fun y : ℝ ↦ (1 - Real.exp (-2 * y)) ^ (1 + 2 * r)) y :=
      hcont_z.rpow continuousAt_const (Or.inl hmem.1.ne')
    have hcont_hg : ContinuousAt
        (fun y : ℝ ↦ ordinaryHypergeometric (μ + 2 * r + 1) (1 + r) (2 + 2 * r)
          (1 - Real.exp (-2 * y))) y :=
      ContinuousAt.comp (g := ordinaryHypergeometric (μ + 2 * r + 1) (1 + r) (2 + 2 * r))
        (f := fun y : ℝ ↦ 1 - Real.exp (-2 * y))
        (hasDerivAt_ordinaryHypergeometric (μ + 2 * r + 1) (1 + r) hc hz_norm).continuousAt
        hcont_z
    have hcont_exp : ContinuousAt (fun y : ℝ ↦ Real.exp (-(μ * y))) y := by fun_prop
    exact (((continuousAt_const.mul hcont_exp).mul hcont_pow).mul hcont_hg).continuousWithinAt
  · intro y hy
    exact realDufresneKernel_of_ne_neg_one μ (by linarith) hy.le

/-! ### Beta-hypergeometric integral on `(0, 1)` -/

private lemma lintegral_beta_ordinaryHypergeometric {a b c σ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hc : 0 < c) (hσ : 0 < σ) (habcσ : a + b < c + σ) :
    ∫⁻ z in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (z ^ (c - 1) * (1 - z) ^ (σ - 1) * ordinaryHypergeometric a b c z) =
      ENNReal.ofReal
        (Real.Gamma c * Real.Gamma σ * Real.Gamma (c + σ - a - b) /
          (Real.Gamma (c + σ - a) * Real.Gamma (c + σ - b))) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hcongr : ∀ z ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (z ^ (c - 1) * (1 - z) ^ (σ - 1) * ordinaryHypergeometric 0 b c z) =
          ENNReal.ofReal (z ^ (c - 1) * (1 - z) ^ (σ - 1)) := fun z _ ↦ by
      rw [ordinaryHypergeometric_zero_left_real, mul_one]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, Real.lintegral_beta_eq_gamma_div hc hσ]
    have hcsb : 0 < c + σ - b := by linarith
    have hG_ne : Real.Gamma (c + σ - b) ≠ 0 := (Real.Gamma_pos_of_pos hcsb).ne'
    congr 1
    have h1 : c + σ - 0 - b = c + σ - b := by ring
    have h2 : c + σ - 0 = c + σ := by ring
    rw [h1, h2]
    field_simp [hG_ne]
  · let g : ℕ → ℝ → ℝ≥0∞ := fun n z ↦
      ENNReal.ofReal (ordinaryHypergeometricCoefficient a b c n *
        (z ^ (c + (n : ℝ) - 1) * (1 - z) ^ (σ - 1)))
    have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦ by
      dsimp only [g]
      fun_prop
    have hpoint : ∀ z ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (z ^ (c - 1) * (1 - z) ^ (σ - 1) * ordinaryHypergeometric a b c z) =
          ∑' n : ℕ, g n z := by
      intro z hz
      have hz_norm : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hz.1.le]; exact hz.2
      have hsum := (hasSum_ordinaryHypergeometric a b c hz_norm).mul_left
        (z ^ (c - 1) * (1 - z) ^ (σ - 1))
      have hnn : ∀ n : ℕ,
          0 ≤ z ^ (c - 1) * (1 - z) ^ (σ - 1) *
            (ordinaryHypergeometricCoefficient a b c n * z ^ n) := fun n ↦
        mul_nonneg
          (mul_nonneg (Real.rpow_nonneg hz.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hz.2.le) _))
          (mul_nonneg (ordinaryHypergeometricCoefficient_nonneg ha_pos.le hb.le hc n)
            (pow_nonneg hz.1.le n))
      rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable]
      refine tsum_congr fun n ↦ ?_
      dsimp only [g]
      congr 1
      have hpow : z ^ (c - 1) * z ^ n = z ^ (c + (n : ℝ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hz.1]
        congr 1; ring
      calc
        z ^ (c - 1) * (1 - z) ^ (σ - 1) * (ordinaryHypergeometricCoefficient a b c n * z ^ n)
            = ordinaryHypergeometricCoefficient a b c n *
                ((z ^ (c - 1) * z ^ n) * (1 - z) ^ (σ - 1)) := by ring
        _ = ordinaryHypergeometricCoefficient a b c n *
              (z ^ (c + (n : ℝ) - 1) * (1 - z) ^ (σ - 1)) := by rw [hpow]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpoint,
      lintegral_tsum fun n ↦ (hg_meas n).aemeasurable]
    let C : ℝ := Real.Gamma c * Real.Gamma σ / (Real.Gamma a * Real.Gamma b)
    have hC_nn : 0 ≤ C := by
      dsimp only [C]
      exact div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hc).le (Real.Gamma_pos_of_pos hσ).le)
        (mul_nonneg (Real.Gamma_pos_of_pos ha_pos).le (Real.Gamma_pos_of_pos hb).le)
    have hterm : ∀ n : ℕ,
        ∫⁻ z in Ioo (0 : ℝ) 1, g n z =
          ENNReal.ofReal (C * ((Real.Gamma (a + n) * Real.Gamma (b + n)) /
            ((n ! : ℝ) * Real.Gamma ((c + σ) + n)))) := by
      intro n
      have hcn_pos : 0 < c + (n : ℝ) := by positivity
      have hcoef_nn : 0 ≤ ordinaryHypergeometricCoefficient a b c n :=
        ordinaryHypergeometricCoefficient_nonneg ha_pos.le hb.le hc n
      have hmul : ∀ z ∈ Ioo (0 : ℝ) 1,
          g n z = ENNReal.ofReal (ordinaryHypergeometricCoefficient a b c n) *
            ENNReal.ofReal (z ^ (c + (n : ℝ) - 1) * (1 - z) ^ (σ - 1)) := fun z _ ↦ by
        dsimp only [g]
        exact ENNReal.ofReal_mul hcoef_nn
      rw [setLIntegral_congr_fun measurableSet_Ioo hmul,
        lintegral_const_mul _ (by fun_prop),
        Real.lintegral_beta_eq_gamma_div hcn_pos hσ,
        ← ENNReal.ofReal_mul hcoef_nn]
      congr 1
      dsimp only [C, ordinaryHypergeometricCoefficient]
      rw [ascPochhammer_eval_eq_gamma_div ha_pos n,
        ascPochhammer_eval_eq_gamma_div hb n,
        ascPochhammer_eval_eq_gamma_div hc n]
      have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
      have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
      have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
      have hGcn : Real.Gamma (c + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hcn_pos).ne'
      have hcsn : c + (n : ℝ) + σ = c + σ + (n : ℝ) := by ring
      rw [hcsn]
      field_simp [hGa, hGb, hGc, hGcn]
    simp_rw [hterm]
    have hsumm : Summable (fun n : ℕ ↦
        C * ((Real.Gamma (a + n) * Real.Gamma (b + n)) /
          ((n ! : ℝ) * Real.Gamma ((c + σ) + n)))) :=
      (Real.summable_gaussHypergeom_one ha_pos hb habcσ).mul_left C
    have hnn_term : ∀ n : ℕ,
        0 ≤ C * ((Real.Gamma (a + n) * Real.Gamma (b + n)) /
          ((n ! : ℝ) * Real.Gamma ((c + σ) + n))) := fun n ↦
      mul_nonneg hC_nn (div_nonneg
        (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
          (Real.Gamma_pos_of_pos (by positivity)).le)
        (mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le))
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn_term hsumm, tsum_mul_left,
      Real.tsum_gaussHypergeom_one ha_pos hb habcσ]
    congr 1
    dsimp only [C]
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
    have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    field_simp [hGa, hGb]

/-! ### Spatial Laplace transform of `realDufresneKernel` -/

private lemma lintegral_exp_neg_mul_realDufresneKernel (μ : ℝ) {r : ℝ} (hr : -1 < r)
    {γ : ℝ} (hγ : |μ| < γ) (hγr : r < (γ - μ) / 2) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(γ * y)) * realDufresneKernel μ r y) =
      ENNReal.ofReal
        (Real.Gamma (1 + r) * Real.Gamma ((γ + μ) / 2) *
          Real.Gamma ((γ - μ) / 2 - r) /
          (2 * Real.Gamma (1 + (γ - μ) / 2) * Real.Gamma (1 + r + (γ + μ) / 2))) := by
  let ψ : ℝ → ℝ := fun z ↦ -Real.log (1 - z) / 2
  have himg : ψ '' Ioo (0 : ℝ) 1 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      dsimp only [ψ]
      have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
      have h1z_lt : 1 - z < 1 := by linarith [hz.1]
      have hlog : Real.log (1 - z) < 0 := Real.log_neg h1z_pos h1z_lt
      rw [mem_Ioi]
      linarith
    · intro hy
      refine ⟨1 - Real.exp (-2 * y), one_sub_exp_neg_two_mul_mem_Ioo hy, ?_⟩
      dsimp only [ψ]
      have hsub : 1 - (1 - Real.exp (-2 * y)) = Real.exp (-2 * y) := by ring
      rw [hsub, Real.log_exp]; ring
  have hinj : InjOn ψ (Ioo (0 : ℝ) 1) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    dsimp only [ψ] at hEq
    have hlog : Real.log (1 - z₁) = Real.log (1 - z₂) := by linarith
    have h1 : 1 - z₁ = 1 - z₂ :=
      Real.log_injOn_pos (sub_pos.mpr hz₁.2) (sub_pos.mpr hz₂.2) hlog
    linarith
  have hderiv : ∀ z ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt ψ (1 / (2 * (1 - z))) (Ioo (0 : ℝ) 1) z := by
    intro z hz
    have h1z : 1 - z ≠ 0 := (sub_pos.mpr hz.2).ne'
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) z := (hasDerivAt_id z).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - z)) z :=
      hd1.log h1z
    have hd3 : HasDerivAt ψ (1 / (2 * (1 - z))) z := by
      have h := (hd2.neg.div_const 2)
      convert h using 1
      field_simp [h1z]
    exact hd3.hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  have hG1 : 0 < Real.Gamma (r + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 * r + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hC_nn : 0 ≤ Real.Gamma (r + 1) / (2 * Real.Gamma (2 * r + 2)) := by positivity
  have hγ_plus : 0 < (γ + μ) / 2 := by linarith [neg_abs_le μ]
  have hγ_sub_r : 0 < (γ - μ) / 2 - r := by linarith
  have hphi_exp (α : ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
      Real.exp (α * ψ z) = (1 - z) ^ (-α / 2) := by
    dsimp only [ψ]
    rw [Real.rpow_def_of_pos (sub_pos.mpr hz.2)]
    congr 1; ring
  have hphi_z {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : 1 - Real.exp (-2 * ψ z) = z := by
    dsimp only [ψ]
    have harg : -2 * (-Real.log (1 - z) / 2) = Real.log (1 - z) := by ring
    rw [harg, Real.exp_log (sub_pos.mpr hz.2)]; ring
  have hphi_pos {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : 0 < ψ z := by
    have : ψ z ∈ ψ '' Ioo (0 : ℝ) 1 := mem_image_of_mem ψ hz
    rwa [himg] at this
  by_cases ha : 0 ≤ μ + 2 * r + 1
  · have hcongr : ∀ z ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal |1 / (2 * (1 - z))| *
            ENNReal.ofReal (Real.exp (-(γ * ψ z)) * realDufresneKernel μ r (ψ z)) =
          ENNReal.ofReal (Real.Gamma (r + 1) / (2 * Real.Gamma (2 * r + 2))) *
            ENNReal.ofReal (z ^ ((2 + 2 * r) - 1) * (1 - z) ^ ((γ + μ) / 2 - 1) *
              ordinaryHypergeometric (μ + 2 * r + 1) (1 + r) (2 + 2 * r) z) := by
      intro z hz
      have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
      have habs : |1 / (2 * (1 - z))| = 1 / (2 * (1 - z)) := abs_of_pos (by positivity)
      rw [habs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_nn]
      congr 1
      rw [realDufresneKernel_of_ne_neg_one μ (by linarith) (hphi_pos hz).le, hphi_z hz]
      have hexp : Real.exp (-(γ * ψ z)) * Real.exp (-(μ * ψ z)) = (1 - z) ^ ((γ + μ) / 2) := by
        rw [← Real.exp_add, show -(γ * ψ z) + -(μ * ψ z) = -(γ + μ) * ψ z by ring,
          hphi_exp _ hz]
        congr 1; ring
      have h1z_pow : (1 - z)⁻¹ * (1 - z) ^ ((γ + μ) / 2) = (1 - z) ^ ((γ + μ) / 2 - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add h1z_pos]
        congr 1; ring
      have hz_pow : (1 + 2 * r : ℝ) = (2 + 2 * r) - 1 := by ring
      rw [hz_pow]
      calc
        1 / (2 * (1 - z)) * (Real.exp (-(γ * ψ z)) *
            (Real.Gamma (r + 1) / Real.Gamma (2 * r + 2) * Real.exp (-(μ * ψ z)) *
              z ^ ((2 + 2 * r) - 1) *
              ordinaryHypergeometric (μ + 2 * r + 1) (1 + r) (2 + 2 * r) z))
            = Real.Gamma (r + 1) / (2 * Real.Gamma (2 * r + 2)) *
                (z ^ ((2 + 2 * r) - 1) *
                  ((1 - z)⁻¹ * (Real.exp (-(γ * ψ z)) * Real.exp (-(μ * ψ z)))) *
                  ordinaryHypergeometric (μ + 2 * r + 1) (1 + r) (2 + 2 * r) z) := by
              field_simp [h1z_pos.ne']
        _ = Real.Gamma (r + 1) / (2 * Real.Gamma (2 * r + 2)) *
              (z ^ ((2 + 2 * r) - 1) * (1 - z) ^ ((γ + μ) / 2 - 1) *
                ordinaryHypergeometric (μ + 2 * r + 1) (1 + r) (2 + 2 * r) z) := by
              rw [hexp, h1z_pow]
    have hmeas : AEMeasurable
        (fun z : ℝ ↦ ENNReal.ofReal (z ^ ((2 + 2 * r) - 1) * (1 - z) ^ ((γ + μ) / 2 - 1) *
          ordinaryHypergeometric (μ + 2 * r + 1) (1 + r) (2 + 2 * r) z))
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hcont : ContinuousOn
          (fun z : ℝ ↦ z ^ ((2 + 2 * r) - 1) * (1 - z) ^ ((γ + μ) / 2 - 1) *
            ordinaryHypergeometric (μ + 2 * r + 1) (1 + r) (2 + 2 * r) z) (Ioo 0 1) := by
        intro z hz
        have hc' : ∀ n : ℕ, (2 + 2 * r : ℝ) + (n : ℝ) ≠ 0 := fun n ↦ by
          have : 0 < 2 + 2 * r + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact this.ne'
        have hz_norm : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hz.1.le]; exact hz.2
        have h1 : ContinuousAt (fun x : ℝ ↦ x ^ ((2 + 2 * r) - 1)) z :=
          continuousAt_id.rpow continuousAt_const (Or.inl hz.1.ne')
        have h2 : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ ((γ + μ) / 2 - 1)) z :=
          (continuousAt_const.sub continuousAt_id).rpow continuousAt_const
            (Or.inl (sub_pos.mpr hz.2).ne')
        have h3 : ContinuousAt
            (ordinaryHypergeometric (μ + 2 * r + 1) (1 + r) (2 + 2 * r)) z :=
          (hasDerivAt_ordinaryHypergeometric (μ + 2 * r + 1) (1 + r) hc' hz_norm).continuousAt
        exact ((h1.mul h2).mul h3).continuousWithinAt
      exact (ENNReal.continuous_ofReal.comp_continuousOn hcont).aemeasurable measurableSet_Ioo
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_const_mul'' _ hmeas,
      lintegral_beta_ordinaryHypergeometric ha (by linarith) (by linarith) hγ_plus (by linarith),
      ← ENNReal.ofReal_mul hC_nn]
    congr 1
    have hp1 : r + 1 = 1 + r := by ring
    have hp2 : 2 * r + 2 = 2 + 2 * r := by ring
    have hp3 : 2 + 2 * r + (γ + μ) / 2 - (μ + 2 * r + 1) - (1 + r) = (γ - μ) / 2 - r := by ring
    have hp4 : 2 + 2 * r + (γ + μ) / 2 - (μ + 2 * r + 1) = 1 + (γ - μ) / 2 := by ring
    have hp5 : 2 + 2 * r + (γ + μ) / 2 - (1 + r) = 1 + r + (γ + μ) / 2 := by ring
    have hG2_ne : Real.Gamma (2 + 2 * r) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hp1, hp2, hp3, hp4, hp5]
    calc
      Real.Gamma (1 + r) / (2 * Real.Gamma (2 + 2 * r)) *
          (Real.Gamma (2 + 2 * r) * Real.Gamma ((γ + μ) / 2) * Real.Gamma ((γ - μ) / 2 - r) /
            (Real.Gamma (1 + (γ - μ) / 2) * Real.Gamma (1 + r + (γ + μ) / 2)))
          = (Real.Gamma (2 + 2 * r) / Real.Gamma (2 + 2 * r)) *
              (Real.Gamma (1 + r) * Real.Gamma ((γ + μ) / 2) * Real.Gamma ((γ - μ) / 2 - r) /
                (2 * Real.Gamma (1 + (γ - μ) / 2) * Real.Gamma (1 + r + (γ + μ) / 2))) := by ring
      _ = Real.Gamma (1 + r) * Real.Gamma ((γ + μ) / 2) * Real.Gamma ((γ - μ) / 2 - r) /
            (2 * Real.Gamma (1 + (γ - μ) / 2) * Real.Gamma (1 + r + (γ + μ) / 2)) := by
          rw [div_self hG2_ne, one_mul]
  · have h1mu : 0 ≤ 1 - μ := by linarith
    have hcongr : ∀ z ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal |1 / (2 * (1 - z))| *
            ENNReal.ofReal (Real.exp (-(γ * ψ z)) * realDufresneKernel μ r (ψ z)) =
          ENNReal.ofReal (Real.Gamma (r + 1) / (2 * Real.Gamma (2 * r + 2))) *
            ENNReal.ofReal (z ^ ((2 + 2 * r) - 1) * (1 - z) ^ (((γ - μ) / 2 - r) - 1) *
              ordinaryHypergeometric (1 - μ) (1 + r) (2 + 2 * r) z) := by
      intro z hz
      have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
      have habs : |1 / (2 * (1 - z))| = 1 / (2 * (1 - z)) := abs_of_pos (by positivity)
      rw [habs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_nn]
      congr 1
      rw [realDufresneKernel_euler_transform μ hr (hphi_pos hz), hphi_z hz]
      have hexp : Real.exp (-(γ * ψ z)) * Real.exp ((μ + 2 * r) * ψ z) =
          (1 - z) ^ ((γ - μ) / 2 - r) := by
        rw [← Real.exp_add, show -(γ * ψ z) + (μ + 2 * r) * ψ z = (μ + 2 * r - γ) * ψ z by ring,
          hphi_exp _ hz]
        congr 1; ring
      have h1z_pow : (1 - z)⁻¹ * (1 - z) ^ ((γ - μ) / 2 - r) =
          (1 - z) ^ (((γ - μ) / 2 - r) - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add h1z_pos]
        congr 1; ring
      have hz_pow : (1 + 2 * r : ℝ) = (2 + 2 * r) - 1 := by ring
      rw [hz_pow]
      calc
        1 / (2 * (1 - z)) * (Real.exp (-(γ * ψ z)) *
            (Real.Gamma (r + 1) / Real.Gamma (2 * r + 2) * Real.exp ((μ + 2 * r) * ψ z) *
              z ^ ((2 + 2 * r) - 1) *
              ordinaryHypergeometric (1 - μ) (1 + r) (2 + 2 * r) z))
            = Real.Gamma (r + 1) / (2 * Real.Gamma (2 * r + 2)) *
                (z ^ ((2 + 2 * r) - 1) *
                  ((1 - z)⁻¹ * (Real.exp (-(γ * ψ z)) * Real.exp ((μ + 2 * r) * ψ z))) *
                  ordinaryHypergeometric (1 - μ) (1 + r) (2 + 2 * r) z) := by
              field_simp [h1z_pos.ne']
        _ = Real.Gamma (r + 1) / (2 * Real.Gamma (2 * r + 2)) *
              (z ^ ((2 + 2 * r) - 1) * (1 - z) ^ (((γ - μ) / 2 - r) - 1) *
                ordinaryHypergeometric (1 - μ) (1 + r) (2 + 2 * r) z) := by
              rw [hexp, h1z_pow]
    have hmeas : AEMeasurable
        (fun z : ℝ ↦ ENNReal.ofReal (z ^ ((2 + 2 * r) - 1) *
          (1 - z) ^ (((γ - μ) / 2 - r) - 1) *
          ordinaryHypergeometric (1 - μ) (1 + r) (2 + 2 * r) z))
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hcont : ContinuousOn
          (fun z : ℝ ↦ z ^ ((2 + 2 * r) - 1) * (1 - z) ^ (((γ - μ) / 2 - r) - 1) *
            ordinaryHypergeometric (1 - μ) (1 + r) (2 + 2 * r) z) (Ioo 0 1) := by
        intro z hz
        have hc' : ∀ n : ℕ, (2 + 2 * r : ℝ) + (n : ℝ) ≠ 0 := fun n ↦ by
          have : 0 < 2 + 2 * r + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact this.ne'
        have hz_norm : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hz.1.le]; exact hz.2
        have h1 : ContinuousAt (fun x : ℝ ↦ x ^ ((2 + 2 * r) - 1)) z :=
          continuousAt_id.rpow continuousAt_const (Or.inl hz.1.ne')
        have h2 : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ (((γ - μ) / 2 - r) - 1)) z :=
          (continuousAt_const.sub continuousAt_id).rpow continuousAt_const
            (Or.inl (sub_pos.mpr hz.2).ne')
        have h3 : ContinuousAt
            (ordinaryHypergeometric (1 - μ) (1 + r) (2 + 2 * r)) z :=
          (hasDerivAt_ordinaryHypergeometric (1 - μ) (1 + r) hc' hz_norm).continuousAt
        exact ((h1.mul h2).mul h3).continuousWithinAt
      exact (ENNReal.continuous_ofReal.comp_continuousOn hcont).aemeasurable measurableSet_Ioo
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_const_mul'' _ hmeas,
      lintegral_beta_ordinaryHypergeometric h1mu (by linarith) (by linarith) hγ_sub_r
        (by linarith),
      ← ENNReal.ofReal_mul hC_nn]
    congr 1
    have hp1 : r + 1 = 1 + r := by ring
    have hp2 : 2 * r + 2 = 2 + 2 * r := by ring
    have hp3 : 2 + 2 * r + ((γ - μ) / 2 - r) - (1 - μ) - (1 + r) = (γ + μ) / 2 := by ring
    have hp4 : 2 + 2 * r + ((γ - μ) / 2 - r) - (1 - μ) = 1 + r + (γ + μ) / 2 := by ring
    have hp5 : 2 + 2 * r + ((γ - μ) / 2 - r) - (1 + r) = 1 + (γ - μ) / 2 := by ring
    have hG2_ne : Real.Gamma (2 + 2 * r) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hp1, hp2, hp3, hp4, hp5]
    calc
      Real.Gamma (1 + r) / (2 * Real.Gamma (2 + 2 * r)) *
          (Real.Gamma (2 + 2 * r) * Real.Gamma ((γ - μ) / 2 - r) * Real.Gamma ((γ + μ) / 2) /
            (Real.Gamma (1 + r + (γ + μ) / 2) * Real.Gamma (1 + (γ - μ) / 2)))
          = (Real.Gamma (2 + 2 * r) / Real.Gamma (2 + 2 * r)) *
              (Real.Gamma (1 + r) * Real.Gamma ((γ + μ) / 2) * Real.Gamma ((γ - μ) / 2 - r) /
                (2 * Real.Gamma (1 + (γ - μ) / 2) * Real.Gamma (1 + r + (γ + μ) / 2))) := by ring
      _ = Real.Gamma (1 + r) * Real.Gamma ((γ + μ) / 2) * Real.Gamma ((γ - μ) / 2 - r) /
            (2 * Real.Gamma (1 + (γ - μ) / 2) * Real.Gamma (1 + r + (γ + μ) / 2)) := by
          rw [div_self hG2_ne, one_mul]

/-- **Integrability of the exponentially weighted Dufresne kernel**: for `r > -1`, `|μ| < γ`,
and `r < (γ - μ) / 2`, `y ↦ exp (-(γ * y)) * realDufresneKernel μ r y` is integrable on
`(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_realDufresneKernel (μ : ℝ) {r : ℝ} (hr : -1 < r)
    {γ : ℝ} (hγ : |μ| < γ) (hγr : r < (γ - μ) / 2) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(γ * y)) * realDufresneKernel μ r y) (Ioi 0) volume := by
  have hcont : ContinuousOn (fun y : ℝ ↦ Real.exp (-(γ * y)) * realDufresneKernel μ r y)
      (Ioi 0) :=
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(γ * y))).continuousOn.mul
      (continuousOn_realDufresneKernel μ hr)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y : ℝ ↦ Real.exp (-(γ * y)) * realDufresneKernel μ r y :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
      mul_nonneg (Real.exp_pos _).le (realDufresneKernel_nonneg μ hr hy)
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_exp_neg_mul_realDufresneKernel μ hr hγ hγr]
  exact ENNReal.ofReal_lt_top

/-- **Spatial Laplace transform of Dufresne's real kernel**: for `r > -1`, `|μ| < γ`, and
`r < (γ - μ) / 2`,
`∫ y in (0, ∞), exp (-(γ * y)) * realDufresneKernel μ r y =
  Γ(1 + r) * Γ((γ + μ) / 2) * Γ((γ - μ) / 2 - r) /
    (2 * Γ(1 + (γ - μ) / 2) * Γ(1 + r + (γ + μ) / 2))`. -/
theorem integral_exp_neg_mul_realDufresneKernel (μ : ℝ) {r : ℝ} (hr : -1 < r)
    {γ : ℝ} (hγ : |μ| < γ) (hγr : r < (γ - μ) / 2) :
    (∫ y in Ioi (0 : ℝ), Real.exp (-(γ * y)) * realDufresneKernel μ r y) =
      Real.Gamma (1 + r) * Real.Gamma ((γ + μ) / 2) *
        Real.Gamma ((γ - μ) / 2 - r) /
        (2 * Real.Gamma (1 + (γ - μ) / 2) * Real.Gamma (1 + r + (γ + μ) / 2)) := by
  have hint := integrableOn_exp_neg_mul_realDufresneKernel μ hr hγ hγr
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y : ℝ ↦ Real.exp (-(γ * y)) * realDufresneKernel μ r y :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
      mul_nonneg (Real.exp_pos _).le (realDufresneKernel_nonneg μ hr hy)
  have hrhs_nn : 0 ≤ Real.Gamma (1 + r) * Real.Gamma ((γ + μ) / 2) *
      Real.Gamma ((γ - μ) / 2 - r) /
      (2 * Real.Gamma (1 + (γ - μ) / 2) * Real.Gamma (1 + r + (γ + μ) / 2)) := by
    have h1 : 0 < (γ + μ) / 2 := by linarith [neg_abs_le μ]
    have h2 : 0 < (γ - μ) / 2 - r := by linarith
    have h3 : 0 < 1 + (γ - μ) / 2 := by linarith [le_abs_self μ]
    have h4 : 0 < 1 + r + (γ + μ) / 2 := by linarith
    exact div_nonneg
      (mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos h1).le) (Real.Gamma_pos_of_pos h2).le)
      (mul_nonneg (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos h3).le)
        (Real.Gamma_pos_of_pos h4).le)
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [lintegral_exp_neg_mul_realDufresneKernel μ hr hγ hγr] at hofReal
  have hint_nn : 0 ≤ ∫ y in Ioi (0 : ℝ), Real.exp (-(γ * y)) * realDufresneKernel μ r y :=
    integral_nonneg_of_ae hnn
  exact (ENNReal.ofReal_eq_ofReal_iff hint_nn hrhs_nn).mp hofReal

/-! ### Lévy first-passage Laplace identity -/

private lemma inverseGaussianPDFReal_eq_exp_mul_levy {y γ t : ℝ} (hy : 0 < y) (hγ : 0 < γ)
    (ht : 0 < t) :
    TauCeti.Probability.inverseGaussianPDFReal (y / γ) (y ^ 2) t =
      Real.exp (γ * y) *
        (Real.exp (-(γ ^ 2 * t / 2)) *
          (y / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-y ^ 2 / (2 * t)))) := by
  have hμ : 0 < y / γ := div_pos hy hγ
  have hlam : 0 < y ^ 2 := sq_pos_of_pos hy
  rw [TauCeti.Probability.inverseGaussianPDFReal_of_pos hμ hlam ht,
    Real.sqrt_div (sq_nonneg y), Real.sqrt_sq hy.le]
  have hexp_arg : -(y ^ 2 * (t - y / γ) ^ 2) / (2 * (y / γ) ^ 2 * t) =
      γ * y + (-(γ ^ 2 * t / 2) + -y ^ 2 / (2 * t)) := by
    field_simp [hy.ne', hγ.ne', ht.ne']
    ring
  rw [hexp_arg, Real.exp_add, Real.exp_add]
  ring

/-- **Laplace transform of the Lévy first-passage density**: for `y > 0` and `γ > 0`,
`∫ t in (0, ∞), exp (-(γ^2 * t / 2)) * (y / √(2 * π * t^3) * exp (-y^2 / (2 * t))) =
  exp (-(γ * y))`. -/
theorem integral_levyFirstPassage_laplace {y γ : ℝ} (hy : 0 < y) (hγ : 0 < γ) :
    (∫ t in Ioi (0 : ℝ),
      Real.exp (-(γ ^ 2 * t / 2)) *
        (y / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-y ^ 2 / (2 * t)))) =
      Real.exp (-(γ * y)) := by
  have hμ : 0 < y / γ := div_pos hy hγ
  have hlam : 0 < y ^ 2 := sq_pos_of_pos hy
  have hIoi_eq :
      (∫ t in Ioi (0 : ℝ), TauCeti.Probability.inverseGaussianPDFReal (y / γ) (y ^ 2) t) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact TauCeti.Probability.integral_inverseGaussianPDFReal hμ hlam
    · intro t ht
      rw [mem_Ioi, not_lt] at ht
      exact TauCeti.Probability.inverseGaussianPDFReal_of_nonpos ht _ _
  have hcongr :
      (∫ t in Ioi (0 : ℝ), TauCeti.Probability.inverseGaussianPDFReal (y / γ) (y ^ 2) t) =
        Real.exp (γ * y) * ∫ t in Ioi (0 : ℝ),
          Real.exp (-(γ ^ 2 * t / 2)) *
            (y / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-y ^ 2 / (2 * t))) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      inverseGaussianPDFReal_eq_exp_mul_levy hy hγ ht
  rw [hcongr] at hIoi_eq
  rw [Real.exp_neg]
  exact eq_inv_of_mul_eq_one_right hIoi_eq

private lemma lintegral_levyFirstPassage_laplace {y γ : ℝ} (hy : 0 < y) (hγ : 0 < γ) :
    (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(γ ^ 2 * t / 2)) *
        (y / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-y ^ 2 / (2 * t))))) =
      ENNReal.ofReal (Real.exp (-(γ * y))) := by
  have hμ : 0 < y / γ := div_pos hy hγ
  have hlam : 0 < y ^ 2 := sq_pos_of_pos hy
  have hint_ig : IntegrableOn
      (fun t : ℝ ↦ TauCeti.Probability.inverseGaussianPDFReal (y / γ) (y ^ 2) t)
      (Ioi 0) volume :=
    (TauCeti.Probability.integrable_inverseGaussianPDFReal (y / γ) (y ^ 2)).integrableOn
  have hint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(γ ^ 2 * t / 2)) *
        (y / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-y ^ 2 / (2 * t))))
      (Ioi 0) volume := by
    refine IntegrableOn.congr_fun (hint_ig.const_mul (Real.exp (-(γ * y)))) (fun t ht ↦ ?_)
      measurableSet_Ioi
    rw [inverseGaussianPDFReal_eq_exp_mul_levy hy hγ ht, ← mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_mul]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ Real.exp (-(γ ^ 2 * t / 2)) *
        (y / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-y ^ 2 / (2 * t))) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      have ht' : 0 < t := ht
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_levyFirstPassage_laplace hy hγ]

/-! ### Continuity and Laplace transform of the Gaussian-weighted Dufresne integral -/

private lemma y_mul_exp_neg_sq_div_le (γ₀ : ℝ) {T : ℝ} (hT : 0 < T) (y : ℝ) :
    y * Real.exp (-y ^ 2 / (2 * T)) ≤
      Real.exp (T * (γ₀ + 1) ^ 2 / 2) * Real.exp (-(γ₀ * y)) := by
  have hy_exp : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hsq : -y ^ 2 / (2 * T) + y ≤ T * (γ₀ + 1) ^ 2 / 2 - γ₀ * y := by
    have hdiff : (T * (γ₀ + 1) ^ 2 / 2 - γ₀ * y) - (-y ^ 2 / (2 * T) + y) =
        (y - T * (γ₀ + 1)) ^ 2 / (2 * T) := by
      field_simp [hT.ne']
      ring
    have hnn : 0 ≤ (y - T * (γ₀ + 1)) ^ 2 / (2 * T) := by positivity
    linarith
  calc
    y * Real.exp (-y ^ 2 / (2 * T)) ≤ Real.exp y * Real.exp (-y ^ 2 / (2 * T)) :=
      mul_le_mul_of_nonneg_right hy_exp (Real.exp_pos _).le
    _ = Real.exp (-y ^ 2 / (2 * T) + y) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (T * (γ₀ + 1) ^ 2 / 2 - γ₀ * y) := Real.exp_le_exp.mpr hsq
    _ = Real.exp (T * (γ₀ + 1) ^ 2 / 2) * Real.exp (-(γ₀ * y)) := by
      rw [sub_eq_add_neg, Real.exp_add]

private lemma integrableOn_dufresneGaussianIntegrand (μ : ℝ) {r : ℝ} (hr : -1 < r)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y)
      (Ioi 0) volume := by
  let γ₀ : ℝ := |μ| + 2 * max r 0 + 2
  have hγ₀ : |μ| < γ₀ := by dsimp [γ₀]; linarith [le_max_right r (0 : ℝ)]
  have hγ₀r : r < (γ₀ - μ) / 2 := by
    dsimp [γ₀]; linarith [le_abs_self μ, le_max_left r (0 : ℝ)]
  have hdom := (integrableOn_exp_neg_mul_realDufresneKernel μ hr hγ₀ hγ₀r).const_mul
    (Real.exp (t * (γ₀ + 1) ^ 2 / 2))
  have hcont : ContinuousOn
      (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y) (Ioi 0) :=
    (by fun_prop : Continuous fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t))).continuousOn.mul
      (continuousOn_realDufresneKernel μ hr)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
  have hy' : 0 < y := hy
  have hK : 0 ≤ realDufresneKernel μ r y := realDufresneKernel_nonneg μ hr hy'
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hy'.le (Real.exp_pos _).le) hK), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (y_mul_exp_neg_sq_div_le γ₀ ht y) hK

/-- **Continuity of the Gaussian-weighted Dufresne integral**: for every drift `μ : ℝ` and
`r > -1`, the function
`t ↦ (1 / √(2 * π * t^3)) * ∫ y in (0, ∞), y * exp (-y^2 / (2 * t)) * realDufresneKernel μ r y`
is continuous on `(0, ∞)`. -/
theorem continuousOn_dufresneGaussianIntegral (μ : ℝ) {r : ℝ} (hr : -1 < r) :
    ContinuousOn (fun t : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * t ^ 3)) *
      ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y)
      (Ioi 0) := by
  have hpre : ContinuousOn (fun t : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * t ^ 3)) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have hpos : 0 < 2 * Real.pi * t ^ 3 := by positivity
    have hsqrt_ne : Real.sqrt (2 * Real.pi * t ^ 3) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hc : ContinuousAt (fun x : ℝ ↦ Real.sqrt (2 * Real.pi * x ^ 3)) t := by fun_prop
    exact (continuousAt_const.div hc hsqrt_ne).continuousWithinAt
  refine hpre.mul ?_
  intro t₀ ht₀
  have ht₀' : 0 < t₀ := ht₀
  apply ContinuousAt.continuousWithinAt
  let γ₀ : ℝ := |μ| + 2 * max r 0 + 2
  have hγ₀ : |μ| < γ₀ := by dsimp [γ₀]; linarith [le_max_right r (0 : ℝ)]
  have hγ₀r : r < (γ₀ - μ) / 2 := by
    dsimp [γ₀]; linarith [le_abs_self μ, le_max_left r (0 : ℝ)]
  let bound : ℝ → ℝ := fun y ↦
    Real.exp ((2 * t₀) * (γ₀ + 1) ^ 2 / 2) *
      (Real.exp (-(γ₀ * y)) * realDufresneKernel μ r y)
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_exp_neg_mul_realDufresneKernel μ hr hγ₀ hγ₀r).const_mul _
  have hnhds : Ioo (t₀ / 2) (2 * t₀) ∈ 𝓝 t₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · filter_upwards [hnhds] with t ht
    have hcont : ContinuousOn
        (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y) (Ioi 0) :=
      (by fun_prop : Continuous fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t))).continuousOn.mul
        (continuousOn_realDufresneKernel μ hr)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [hnhds] with t ht
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
    have hy' : 0 < y := hy
    have ht_pos : 0 < t := by linarith [ht.1]
    have hK : 0 ≤ realDufresneKernel μ r y := realDufresneKernel_nonneg μ hr hy'
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hy'.le (Real.exp_pos _).le) hK)]
    have hexp_mono : Real.exp (-y ^ 2 / (2 * t)) ≤ Real.exp (-y ^ 2 / (2 * (2 * t₀))) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : y ^ 2 / (2 * (2 * t₀)) ≤ y ^ 2 / (2 * t) :=
        div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith [ht.2])
      rw [neg_div, neg_div]
      linarith
    have hstep : y * Real.exp (-y ^ 2 / (2 * t)) ≤
        Real.exp ((2 * t₀) * (γ₀ + 1) ^ 2 / 2) * Real.exp (-(γ₀ * y)) :=
      (mul_le_mul_of_nonneg_left hexp_mono hy'.le).trans
        (y_mul_exp_neg_sq_div_le γ₀ (by linarith) y)
    dsimp only [bound]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hstep hK
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y _ ↦ ?_
    have h2t₀ : 2 * t₀ ≠ 0 := by linarith
    have hc_div : ContinuousAt (fun t : ℝ ↦ -y ^ 2 / (2 * t)) t₀ :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) h2t₀
    exact (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp hc_div)).mul
      continuousAt_const

private lemma lintegral_exp_mul_dufresneGaussianIntegral (μ : ℝ) {r : ℝ} (hr : -1 < r)
    {γ : ℝ} (hγ : |μ| < γ) (hγr : r < (γ - μ) / 2) :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(γ ^ 2 * t / 2)) *
          ((1 / Real.sqrt (2 * Real.pi * t ^ 3)) *
            ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y)) =
      ENNReal.ofReal
        (Real.Gamma (1 + r) * Real.Gamma ((γ + μ) / 2) *
          Real.Gamma ((γ - μ) / 2 - r) /
          (2 * Real.Gamma (1 + (γ - μ) / 2) * Real.Gamma (1 + r + (γ + μ) / 2))) := by
  have hγ_pos : 0 < γ := lt_of_le_of_lt (abs_nonneg μ) hγ
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Real.exp (-(γ ^ 2 * p.1 / 2)) *
      (p.2 / Real.sqrt (2 * Real.pi * p.1 ^ 3) * Real.exp (-p.2 ^ 2 / (2 * p.1))) *
      realDufresneKernel μ r p.2)
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(γ ^ 2 * t / 2)) *
        ((1 / Real.sqrt (2 * Real.pi * t ^ 3)) *
          ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y)) =
        ∫⁻ y in Ioi (0 : ℝ), K (t, y) := by
    intro t ht
    have ht' : 0 < t := ht
    have hint := ((integrableOn_dufresneGaussianIntegrand μ hr ht').const_mul
      (1 / Real.sqrt (2 * Real.pi * t ^ 3))).const_mul (Real.exp (-(γ ^ 2 * t / 2)))
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun y : ℝ ↦ Real.exp (-(γ ^ 2 * t / 2)) *
          ((1 / Real.sqrt (2 * Real.pi * t ^ 3)) *
            (y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y)) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ by
        have hy' : 0 < y := hy
        have hK := realDufresneKernel_nonneg μ hr hy'
        positivity
    rw [← integral_const_mul, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    dsimp only [K]
    congr 1; ring
  have hK_meas : AEMeasurable K
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ ↦ Real.exp (-(γ ^ 2 * p.1 / 2)) *
          (p.2 / Real.sqrt (2 * Real.pi * p.1 ^ 3) * Real.exp (-p.2 ^ 2 / (2 * p.1))) *
          realDufresneKernel μ r p.2) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
      intro p hp
      have hp1 : 0 < p.1 := hp.1
      have hp2 : 0 < p.2 := hp.2
      have hsqrt_ne : Real.sqrt (2 * Real.pi * p.1 ^ 3) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have h2p1_ne : 2 * p.1 ≠ 0 := by linarith
      have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ Real.exp (-(γ ^ 2 * q.1 / 2))) p := by fun_prop
      have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 / Real.sqrt (2 * Real.pi * q.1 ^ 3)) p :=
        continuousAt_snd.div
          (Real.continuous_sqrt.continuousAt.comp (by fun_prop : ContinuousAt
            (fun q : ℝ × ℝ ↦ 2 * Real.pi * q.1 ^ 3) p)) hsqrt_ne
      have hc3 : ContinuousAt (fun q : ℝ × ℝ ↦ Real.exp (-q.2 ^ 2 / (2 * q.1))) p :=
        Real.continuous_exp.continuousAt.comp
          ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ ↦ -q.2 ^ 2) p).div
            (by fun_prop : ContinuousAt (fun q : ℝ × ℝ ↦ 2 * q.1) p) h2p1_ne)
      have hc4 : ContinuousAt (fun q : ℝ × ℝ ↦ realDufresneKernel μ r q.2) p :=
        ((continuousOn_realDufresneKernel μ hr).continuousAt (Ioi_mem_nhds hp2)).comp
          continuousAt_snd
      exact ((hc1.mul (hc2.mul hc3)).mul hc4).continuousWithinAt
    exact (ENNReal.continuous_ofReal.comp_continuousOn hcont).aemeasurable
      (measurableSet_Ioi.prod measurableSet_Ioi)
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_lintegral_swap hK_meas]
  have houter : ∀ y ∈ Ioi (0 : ℝ),
      (∫⁻ t in Ioi (0 : ℝ), K (t, y)) =
        ENNReal.ofReal (Real.exp (-(γ * y)) * realDufresneKernel μ r y) := by
    intro y hy
    have hy' : 0 < y := hy
    have hsplit : ∀ t ∈ Ioi (0 : ℝ),
        K (t, y) = ENNReal.ofReal (Real.exp (-(γ ^ 2 * t / 2)) *
          (y / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-y ^ 2 / (2 * t)))) *
          ENNReal.ofReal (realDufresneKernel μ r y) := fun t ht ↦ by
      have ht' : 0 < t := ht
      dsimp only [K]
      rw [ENNReal.ofReal_mul (by positivity)]
    have ht_meas : AEMeasurable
        (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(γ ^ 2 * t / 2)) *
          (y / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-y ^ 2 / (2 * t)))))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hcont : ContinuousOn
          (fun t : ℝ ↦ Real.exp (-(γ ^ 2 * t / 2)) *
            (y / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-y ^ 2 / (2 * t)))) (Ioi 0) := by
        intro t ht
        have ht' : 0 < t := ht
        have hsqrt_ne : Real.sqrt (2 * Real.pi * t ^ 3) ≠ 0 :=
          (Real.sqrt_pos.mpr (by positivity)).ne'
        have h2t_ne : 2 * t ≠ 0 := by linarith
        have hc1 : ContinuousAt (fun x : ℝ ↦ Real.exp (-(γ ^ 2 * x / 2))) t := by fun_prop
        have hc2 : ContinuousAt (fun x : ℝ ↦ y / Real.sqrt (2 * Real.pi * x ^ 3)) t :=
          continuousAt_const.div (by fun_prop) hsqrt_ne
        have hc3 : ContinuousAt (fun x : ℝ ↦ Real.exp (-y ^ 2 / (2 * x))) t :=
          Real.continuous_exp.continuousAt.comp
            (continuousAt_const.div (by fun_prop) h2t_ne)
        exact (hc1.mul (hc2.mul hc3)).continuousWithinAt
      exact (ENNReal.continuous_ofReal.comp_continuousOn hcont).aemeasurable measurableSet_Ioi
    rw [setLIntegral_congr_fun measurableSet_Ioi hsplit,
      lintegral_mul_const'' _ ht_meas,
      lintegral_levyFirstPassage_laplace hy' hγ_pos,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [setLIntegral_congr_fun measurableSet_Ioi houter,
    lintegral_exp_neg_mul_realDufresneKernel μ hr hγ hγr]

/-- **Integrability of the Laplace-weighted Gaussian Dufresne integral**: for `r > -1`,
`|μ| < γ`, and `r < (γ - μ) / 2`, the product of `exp (-(γ^2 * t / 2))` with the
Gaussian-weighted Dufresne integral is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_mul_dufresneGaussianIntegral (μ : ℝ) {r : ℝ} (hr : -1 < r)
    {γ : ℝ} (hγ : |μ| < γ) (hγr : r < (γ - μ) / 2) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(γ ^ 2 * t / 2)) *
        ((1 / Real.sqrt (2 * Real.pi * t ^ 3)) *
          ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y))
      (Ioi 0) volume := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Real.exp (-(γ ^ 2 * t / 2)) *
        ((1 / Real.sqrt (2 * Real.pi * t ^ 3)) *
          ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y))
      (Ioi 0) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(γ ^ 2 * t / 2))).continuousOn.mul
      (continuousOn_dufresneGaussianIntegral μ hr)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ Real.exp (-(γ ^ 2 * t / 2)) *
        ((1 / Real.sqrt (2 * Real.pi * t ^ 3)) *
          ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have hint_nn : 0 ≤ ∫ y in Ioi (0 : ℝ),
        y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y :=
      integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        mul_nonneg (mul_nonneg hy.le (Real.exp_pos _).le) (realDufresneKernel_nonneg μ hr hy))
    positivity
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn,
    lintegral_exp_mul_dufresneGaussianIntegral μ hr hγ hγr]
  exact ENNReal.ofReal_lt_top

/-- **Laplace transform of the Gaussian-weighted Dufresne integral**: for `r > -1`, `|μ| < γ`,
and `r < (γ - μ) / 2`,
`∫ t in (0, ∞), exp (-(γ^2 * t / 2)) * ((1 / √(2 * π * t^3)) *
  ∫ y in (0, ∞), y * exp (-y^2 / (2 * t)) * realDufresneKernel μ r y) =
  Γ(1 + r) * Γ((γ + μ) / 2) * Γ((γ - μ) / 2 - r) /
    (2 * Γ(1 + (γ - μ) / 2) * Γ(1 + r + (γ + μ) / 2))`. -/
theorem laplace_dufresneGaussianIntegral (μ : ℝ) {r : ℝ} (hr : -1 < r)
    {γ : ℝ} (hγ : |μ| < γ) (hγr : r < (γ - μ) / 2) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(γ ^ 2 * t / 2)) *
        ((1 / Real.sqrt (2 * Real.pi * t ^ 3)) *
          ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y)) =
      Real.Gamma (1 + r) * Real.Gamma ((γ + μ) / 2) *
        Real.Gamma ((γ - μ) / 2 - r) /
        (2 * Real.Gamma (1 + (γ - μ) / 2) * Real.Gamma (1 + r + (γ + μ) / 2)) := by
  have hint := integrableOn_exp_mul_dufresneGaussianIntegral μ hr hγ hγr
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ Real.exp (-(γ ^ 2 * t / 2)) *
        ((1 / Real.sqrt (2 * Real.pi * t ^ 3)) *
          ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have hint_nn : 0 ≤ ∫ y in Ioi (0 : ℝ),
        y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y :=
      integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        mul_nonneg (mul_nonneg hy.le (Real.exp_pos _).le) (realDufresneKernel_nonneg μ hr hy))
    positivity
  have hrhs_nn : 0 ≤ Real.Gamma (1 + r) * Real.Gamma ((γ + μ) / 2) *
      Real.Gamma ((γ - μ) / 2 - r) /
      (2 * Real.Gamma (1 + (γ - μ) / 2) * Real.Gamma (1 + r + (γ + μ) / 2)) := by
    have h1 : 0 < (γ + μ) / 2 := by linarith [neg_abs_le μ]
    have h2 : 0 < (γ - μ) / 2 - r := by linarith
    have h3 : 0 < 1 + (γ - μ) / 2 := by linarith [le_abs_self μ]
    have h4 : 0 < 1 + r + (γ + μ) / 2 := by linarith
    exact div_nonneg
      (mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos h1).le) (Real.Gamma_pos_of_pos h2).le)
      (mul_nonneg (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos h3).le)
        (Real.Gamma_pos_of_pos h4).le)
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [lintegral_exp_mul_dufresneGaussianIntegral μ hr hγ hγr] at hofReal
  have hint_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(γ ^ 2 * t / 2)) *
      ((1 / Real.sqrt (2 * Real.pi * t ^ 3)) *
        ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ r y) :=
    integral_nonneg_of_ae hnn
  exact (ENNReal.ofReal_eq_ofReal_iff hint_nn hrhs_nn).mp hofReal

end PaperLib.ProbabilityTheory

end
