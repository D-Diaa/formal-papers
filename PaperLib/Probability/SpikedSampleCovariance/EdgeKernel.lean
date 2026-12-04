module

public import PaperLib.Probability.SpikedSampleCovariance.SecularReduction
public import PaperLib.Probability.SpikedSampleCovariance.StageZeroBias

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Difference-of-Poisson Edge Kernel and Outside-Support Count Estimates

This module provides the deterministic spectral-edge kernel and algebraic helpers shared by
Stage 1 (`EdgeStageOne`) and Stage 2 (`EdgeStageTwo`) of the spectral edge proof:

1. **Higher-order difference-of-Poisson kernel (`diffKernel`)**:
   - Exact positive rational identity `diffKernel_eq_factorial_div_prod`:
     `diffKernel m u v s = m! * v ^ (2 * m + 1) / ∏_{j=0}^m ((s - u)^2 + (j + 1) * v^2)`.
   - Pointwise positivity, window lower bound on `|s - u| ≤ v`, outside-support upper bound on
     `δ ≤ |s - u|`, weight `ℓ¹` bound `≤ 2 ^ m`, and Bochner integral identity
     `integral_diffKernel_eq_sum_im` relating `∫ diffKernel` to Stieltjes transforms at heights
     `√(j + 1) * v`.
2. **Deterministic eigenvalue count & elimination bounds**:
   - `card_eigenvalues_close_le_of_stieltjes_err`, `eigCountGt_le_of_grid_stieltjes_err`, and
     `nthEigenvalue_zero_le_of_grid_stieltjes_err`.
3. **Gram/companion count & norm transfers and `v`-uniform Silverstein lower bound**:
   - `eigCountGt_anisotropicSampleCovariance_eq_companion`,
     `l2_opNorm_anisotropicSampleCovariance_le_mul`,
     `l2_opNorm_companionSampleCovariance_eq_anisotropic`,
     `measurable_eigCountGt_companion_matrixOfCols`, and
     `norm_mbar_ge_of_residual_le_half`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Difference-of-Poisson kernel -/

section DiffPoissonKernel

/-- Signed weight `(-1)^j * C(m, j) / √(j + 1)` of the order-`m` difference-of-Poisson kernel. -/
def diffKernelWeight (m j : ℕ) : ℝ :=
  ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) / Real.sqrt ((j : ℝ) + 1)

theorem diffKernelWeight_def (m j : ℕ) :
    diffKernelWeight m j =
      ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) / Real.sqrt ((j : ℝ) + 1) := by
  rfl

/-- Order-`m` difference-of-Poisson kernel centered at `u` with base scale `v > 0`:
`K_m(u, v; s) = ∑_{j=0}^m w_{m,j} * Im((s - (u + i √(j + 1) v))⁻¹)`. -/
def diffKernel (m : ℕ) (u v s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    diffKernelWeight m j *
      (((s : ℂ) - ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I))⁻¹).im

theorem diffKernel_def (m : ℕ) (u v s : ℝ) :
    diffKernel m u v s =
      ∑ j ∈ Finset.range (m + 1),
        diffKernelWeight m j *
          (((s : ℂ) -
            ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I))⁻¹).im := by
  rfl

private lemma inv_sub_complex_im (u h s : ℝ) :
    (((s : ℂ) - ((u : ℂ) + (h : ℂ) * I))⁻¹).im = h / ((s - u) ^ 2 + h ^ 2) := by
  have hrew : (s : ℂ) - ((u : ℂ) + (h : ℂ) * I) =
      ((s - u : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hrew, Complex.inv_im]
  have hre : (((s - u : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * I).re = s - u := by simp
  have him : (((s - u : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * I).im = -h := by simp
  rw [Complex.normSq_apply, hre, him]
  ring

private lemma sum_alt_choose_inv_eq (m : ℕ) :
    ∀ (x a : ℝ), 0 < x → 0 < a →
      ∑ j ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) / (x + (j : ℝ) * a) =
        (Nat.factorial m : ℝ) * a ^ m / ∏ j ∈ Finset.range (m + 1), (x + (j : ℝ) * a) := by
  induction m with
  | zero =>
    intro x a _ _
    simp
  | succ m ih =>
    intro x a hx ha
    have hstep :
        ∑ j ∈ Finset.range (m + 2),
            ((-1 : ℝ) ^ j) * (Nat.choose (m + 1) j : ℝ) / (x + (j : ℝ) * a) =
          (∑ j ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) / (x + (j : ℝ) * a)) -
          (∑ j ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) / ((x + a) + (j : ℝ) * a)) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, zero_mul,
        add_zero]
      have hsplit :
          ∑ j ∈ Finset.range (m + 1),
              ((-1 : ℝ) ^ (j + 1)) * (Nat.choose (m + 1) (j + 1) : ℝ) /
                (x + ((j + 1 : ℕ) : ℝ) * a) =
            (∑ j ∈ Finset.range (m + 1),
              ((-1 : ℝ) ^ (j + 1)) * (Nat.choose m (j + 1) : ℝ) /
                (x + ((j + 1 : ℕ) : ℝ) * a)) -
            (∑ j ∈ Finset.range (m + 1),
              ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) / ((x + a) + (j : ℝ) * a)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        have hden : x + ((j + 1 : ℕ) : ℝ) * a = (x + a) + (j : ℝ) * a := by
          push_cast; ring
        rw [hden]; ring
      rw [hsplit]
      have hfirst :
          (∑ j ∈ Finset.range (m + 1),
              ((-1 : ℝ) ^ (j + 1)) * (Nat.choose m (j + 1) : ℝ) /
                (x + ((j + 1 : ℕ) : ℝ) * a)) + 1 / x =
            ∑ j ∈ Finset.range (m + 1),
              ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) / (x + (j : ℝ) * a) := by
        rw [Finset.sum_range_succ (fun j ↦ ((-1 : ℝ) ^ (j + 1)) * (Nat.choose m (j + 1) : ℝ) /
            (x + ((j + 1 : ℕ) : ℝ) * a)) m]
        have hzero : Nat.choose m (m + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)
        rw [hzero, Nat.cast_zero, mul_zero, zero_div, add_zero]
        rw [Finset.sum_range_succ' (fun j ↦ ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) /
            (x + (j : ℝ) * a)) m]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
          zero_mul, add_zero]
      linarith
    rw [hstep, ih x a hx ha, ih (x + a) a (by linarith) ha]
    set P0 := ∏ j ∈ Finset.range (m + 1), (x + (j : ℝ) * a)
    set P1 := ∏ j ∈ Finset.range (m + 1), ((x + a) + (j : ℝ) * a)
    set P2 := ∏ j ∈ Finset.range (m + 2), (x + (j : ℝ) * a)
    have hP0_pos : 0 < P0 := Finset.prod_pos fun j _ ↦ by positivity
    have hP1_pos : 0 < P1 := Finset.prod_pos fun j _ ↦ by positivity
    have hP2_eq0 : P2 = P0 * (x + ((m + 1 : ℕ) : ℝ) * a) := by
      dsimp only [P2, P0]; rw [Finset.prod_range_succ]
    have hP2_eq1 : P2 = x * P1 := by
      dsimp only [P2, P1]
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast; ring
    have hP2_pos : 0 < P2 := by rw [hP2_eq1]; exact mul_pos hx hP1_pos
    have hfac :
        (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, pow_succ]
    have hdiff :
        (Nat.factorial m : ℝ) * a ^ m / P0 - (Nat.factorial m : ℝ) * a ^ m / P1 =
          (Nat.factorial m : ℝ) * a ^ m * (x + ((m + 1 : ℕ) : ℝ) * a - x) / P2 := by
      field_simp [hP0_pos.ne', hP1_pos.ne', hP2_pos.ne']
      nlinarith [hP2_eq0, hP2_eq1]
    rw [hdiff]
    ring

/-- **Exact closed form** for the order-`m` difference-of-Poisson kernel. -/
theorem diffKernel_eq_factorial_div_prod (m : ℕ) (u : ℝ) {v : ℝ} (hv : 0 < v) (s : ℝ) :
    diffKernel m u v s =
      (Nat.factorial m : ℝ) * v ^ (2 * m + 1) /
        ∏ j ∈ Finset.range (m + 1), ((s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2) := by
  rw [diffKernel_def]
  have hterm (j : ℕ) :
      diffKernelWeight m j *
          (((s : ℂ) - ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I))⁻¹).im =
        v * (((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) /
          (((s - u) ^ 2 + v ^ 2) + (j : ℝ) * v ^ 2)) := by
    rw [diffKernelWeight_def, inv_sub_complex_im]
    have hj_pos : 0 < (j : ℝ) + 1 := by positivity
    have hsq : (Real.sqrt ((j : ℝ) + 1) * v) ^ 2 = ((j : ℝ) + 1) * v ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hj_pos.le]
    have hrt_ne : Real.sqrt ((j : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hj_pos).ne'
    have hden :
        (s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2 = ((s - u) ^ 2 + v ^ 2) + (j : ℝ) * v ^ 2 := by
      ring
    rw [hsq, hden]
    field_simp [hrt_ne]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_alt_choose_inv_eq m ((s - u) ^ 2 + v ^ 2) (v ^ 2) (by positivity) (by positivity)]
  have hprod :
      ∏ j ∈ Finset.range (m + 1), (((s - u) ^ 2 + v ^ 2) + (j : ℝ) * v ^ 2) =
        ∏ j ∈ Finset.range (m + 1), ((s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hprod, ← pow_mul, mul_div_assoc', show v ^ (2 * m + 1) = v * v ^ (2 * m) by
    rw [pow_succ, mul_comm]]
  ring

/-- The difference-of-Poisson kernel is strictly positive for `v > 0`. -/
theorem diffKernel_pos (m : ℕ) (u : ℝ) {v : ℝ} (hv : 0 < v) (s : ℝ) :
    0 < diffKernel m u v s := by
  rw [diffKernel_eq_factorial_div_prod m u hv s]
  exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos hv _))
    (Finset.prod_pos fun j _ ↦ by positivity)

/-- Window lower bound: on `|s - u| ≤ v`, `diffKernel m u v s ≥ ((m + 1)(m + 2) v)⁻¹`. -/
theorem diffKernel_ge_of_abs_sub_le (m : ℕ) {u v s : ℝ} (hv : 0 < v) (hsu : |s - u| ≤ v) :
    (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹ ≤ diffKernel m u v s := by
  rw [diffKernel_eq_factorial_div_prod m u hv s]
  have hsq : (s - u) ^ 2 ≤ v ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsu 2
  have hprod_le :
      ∏ j ∈ Finset.range (m + 1), ((s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2) ≤
        ((Nat.factorial (m + 2) : ℝ)) * v ^ (2 * m + 2) := by
    have h1 :
        ∏ j ∈ Finset.range (m + 1), ((s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2) ≤
          ∏ j ∈ Finset.range (m + 1), (((j : ℝ) + 2) * v ^ 2) := by
      gcongr with j _
      rw [show ((j : ℝ) + 2) * v ^ 2 = v ^ 2 + ((j : ℝ) + 1) * v ^ 2 by ring]
      linarith
    refine h1.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
    have hfac_prod : ∀ k : ℕ,
        ∏ j ∈ Finset.range k, ((j : ℝ) + 2) = (Nat.factorial (k + 1) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.prod_range_succ, ihk, show k + 1 + 1 = (k + 1) + 1 from rfl,
          Nat.factorial_succ (k + 1), Nat.cast_mul]
        push_cast; ring
    rw [hfac_prod (m + 1), show 2 * (m + 1) = 2 * m + 2 by ring]
  have hprod_pos :
      0 < ∏ j ∈ Finset.range (m + 1), ((s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2) :=
    Finset.prod_pos fun j _ ↦ by positivity
  have hfac2 : (Nat.factorial (m + 2) : ℝ) =
      (m + 2 : ℝ) * (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  calc (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹
      = (Nat.factorial m : ℝ) * v ^ (2 * m + 1) /
          ((Nat.factorial (m + 2) : ℝ) * v ^ (2 * m + 2)) := by
        rw [hfac2, show 2 * m + 2 = (2 * m + 1) + 1 from rfl, pow_succ]
        have hm0 : (Nat.factorial m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
        field_simp [hm0, hm1, hm2, hv.ne']
        ring
    _ ≤ (Nat.factorial m : ℝ) * v ^ (2 * m + 1) /
          ∏ j ∈ Finset.range (m + 1), ((s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hprod_pos hprod_le

/-- Outside-support upper bound: on `δ ≤ |s - u|`,
`diffKernel m u v s ≤ m! v^(2m+1) / δ^(2m+2)`. -/
theorem diffKernel_le_of_le_abs_sub (m : ℕ) {u v δ s : ℝ} (hv : 0 < v) (hδ : 0 < δ)
    (hsu : δ ≤ |s - u|) :
    diffKernel m u v s ≤ (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2) := by
  rw [diffKernel_eq_factorial_div_prod m u hv s]
  have hsq : δ ^ 2 ≤ (s - u) ^ 2 := by
    rw [← sq_abs (s - u)]; exact pow_le_pow_left₀ hδ.le hsu 2
  have hprod_ge :
      δ ^ (2 * m + 2) ≤
        ∏ j ∈ Finset.range (m + 1), ((s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2) := by
    calc δ ^ (2 * m + 2) = (δ ^ 2) ^ (m + 1) := by
          rw [← pow_mul, show 2 * (m + 1) = 2 * m + 2 by ring]
      _ = ∏ _j ∈ Finset.range (m + 1), δ ^ 2 := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range (m + 1), ((s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2) := by
          gcongr with j _
          have hnn : (0 : ℝ) ≤ ((j : ℝ) + 1) * v ^ 2 := by positivity
          linarith
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hδ _) hprod_ge

/-- Sum of absolute kernel weights is at most `2 ^ m`. -/
theorem sum_abs_diffKernelWeight_le (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), |diffKernelWeight m j| ≤ (2 : ℝ) ^ m := by
  calc ∑ j ∈ Finset.range (m + 1), |diffKernelWeight m j|
      ≤ ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [diffKernelWeight_def, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        exact div_le_self (Nat.cast_nonneg _)
          (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    _ = ((∑ j ∈ Finset.range (m + 1), Nat.choose m j : ℕ) : ℝ) := by rw [Nat.cast_sum]
    _ = (2 : ℝ) ^ m := by rw [Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- Integrating `diffKernel m u v` against any probability measure `μ` yields the weighted sum
of imaginary parts of `resolventTransform μ` at heights `√(j + 1) * v`. -/
theorem integral_diffKernel_eq_sum_im (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ)
    (u : ℝ) {v : ℝ} (hv : 0 < v) :
    ∫ s, diffKernel m u v s ∂μ =
      ∑ j ∈ Finset.range (m + 1),
        diffKernelWeight m j *
          (resolventTransform μ
            ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I)).im := by
  simp_rw [diffKernel_def]
  have hint_c (j : ℕ) :
      Integrable (fun s : ℝ ↦
        ((s : ℂ) - ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I))⁻¹) μ := by
    set h : ℝ := Real.sqrt ((j : ℝ) + 1) * v
    have hh : 0 < h := mul_pos (Real.sqrt_pos.mpr (by positivity)) hv
    have hcont : Continuous (fun s : ℝ ↦ ((s : ℂ) - ((u : ℂ) + (h : ℂ) * I))⁻¹) := by
      refine (Complex.continuous_ofReal.sub continuous_const).inv₀ fun s h0 ↦ ?_
      have h0' : (s : ℂ) - ((u : ℂ) + (h : ℂ) * I) = 0 := h0
      have him0 := congrArg Complex.im h0'
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
        zero_sub, Complex.zero_im, neg_eq_zero] at him0
      linarith
    refine Integrable.of_bound hcont.aestronglyMeasurable h⁻¹ (ae_of_all _ fun s ↦ ?_)
    rw [norm_inv]
    refine inv_anti₀ hh ?_
    have him := Complex.abs_im_le_norm ((s : ℂ) - ((u : ℂ) + (h : ℂ) * I))
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
      zero_sub, abs_neg, abs_of_pos hh] at him
    exact him
  have hint_term (j : ℕ) :
      Integrable (fun s : ℝ ↦ diffKernelWeight m j *
        (((s : ℂ) -
          ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I))⁻¹).im) μ :=
    (Complex.imCLM.integrable_comp (hint_c j)).const_mul (diffKernelWeight m j)
  rw [integral_finsetSum _ fun j _ ↦ hint_term j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  have him_eq := Complex.imCLM.integral_comp_comm (hint_c j)
  simpa [resolventTransform_apply, resolvent, Ring.inverse_eq_inv'] using him_eq

end DiffPoissonKernel

/-! ### Section 2: Deterministic eigenvalue count bounds from Stieltjes error -/

section DeterministicCountBounds

/-- If `ν` is supported on `(-∞, a₀]` and `a₀ + δ ≤ u`, then uniform Stieltjes
approximation error `err` at the `m + 1` heights `u + i √(j + 1) v` bounds the number of
eigenvalues of `A` in `[u - v, u + v]`. -/
theorem card_eigenvalues_close_le_of_stieltjes_err {n : ℕ} [Nonempty (Fin n)]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {a₀ δ u v err : ℝ} (m : ℕ)
    (hν_supp : ∀ᵐ s ∂ν, s ≤ a₀) (hδ : 0 < δ) (hv : 0 < v) (hu : a₀ + δ ≤ u)
    (herr : ∀ j ∈ Finset.range (m + 1),
      ‖resolventTransform (A.spectralMeasure hA : Measure ℝ)
          ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I) -
        resolventTransform ν
          ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I)‖ ≤ err) :
    ((Finset.univ.filter fun i : Fin n ↦ |hA.eigenvalues i - u| ≤ v).card : ℝ) ≤
      ((m + 1 : ℝ) * (m + 2 : ℝ)) * (n : ℝ) * v *
        ((2 : ℝ) ^ m * err + (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin n))
  set S := Finset.univ.filter fun i : Fin n ↦ |hA.eigenvalues i - u| ≤ v
  have hLHS_ge :
      (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹ * ((S.card : ℝ) / (n : ℝ)) ≤
        ∫ s, diffKernel m u v s ∂(A.spectralMeasure hA : Measure ℝ) := by
    rw [Matrix.integral_spectralMeasure A hA, Fintype.card_fin, smul_eq_mul]
    have hsum_ge :
        (S.card : ℝ) * (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹ ≤
          ∑ i : Fin n, diffKernel m u v (hA.eigenvalues i) := by
      calc (S.card : ℝ) * (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹
          = ∑ _i ∈ S, (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, diffKernel m u v (hA.eigenvalues i) :=
            Finset.sum_le_sum fun i hi ↦
              diffKernel_ge_of_abs_sub_le m hv (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin n, diffKernel m u v (hA.eigenvalues i) :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ (diffKernel_pos m u hv _).le
    calc (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹ * ((S.card : ℝ) / (n : ℝ))
        = (n : ℝ)⁻¹ * ((S.card : ℝ) * (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹) := by ring
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, diffKernel m u v (hA.eigenvalues i) :=
          mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hn_pos.le)
  have hν_le :
      ∫ s, diffKernel m u v s ∂ν ≤
        (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2) := by
    have hprod_cont : Continuous fun s : ℝ ↦
        ∏ j ∈ Finset.range (m + 1), ((s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2) := by
      induction m + 1 with
      | zero => simpa using continuous_const
      | succ k ihk =>
        simp_rw [Finset.prod_range_succ]
        exact ihk.mul (((continuous_id.sub continuous_const).pow 2).add continuous_const)
    have hcont : Continuous (diffKernel m u v) := by
      have hrew : diffKernel m u v = fun s ↦
          (Nat.factorial m : ℝ) * v ^ (2 * m + 1) /
            ∏ j ∈ Finset.range (m + 1), ((s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2) :=
        funext fun s ↦ diffKernel_eq_factorial_div_prod m u hv s
      rw [hrew]
      exact continuous_const.div hprod_cont fun s ↦
        (Finset.prod_pos fun j _ ↦ by positivity).ne'
    have htop_bd (s : ℝ) : diffKernel m u v s ≤
        (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / (v ^ 2) ^ (m + 1) := by
      rw [diffKernel_eq_factorial_div_prod m u hv s]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc (v ^ 2) ^ (m + 1) = ∏ _j ∈ Finset.range (m + 1), v ^ 2 := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ j ∈ Finset.range (m + 1), ((s - u) ^ 2 + ((j : ℝ) + 1) * v ^ 2) := by
            gcongr with j _
            have hnn : (0 : ℝ) ≤ (s - u) ^ 2 + (j : ℝ) * v ^ 2 := by positivity
            linarith
    have hint : Integrable (diffKernel m u v) ν :=
      Integrable.of_bound hcont.aestronglyMeasurable
        ((Nat.factorial m : ℝ) * v ^ (2 * m + 1) / (v ^ 2) ^ (m + 1))
        (ae_of_all _ fun s ↦ by
          rw [Real.norm_of_nonneg (diffKernel_pos m u hv s).le]; exact htop_bd s)
    refine (integral_mono_ae hint
      (integrable_const ((Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2)))
      (hν_supp.mono fun s hs ↦ ?_)).trans_eq (by simp)
    refine diffKernel_le_of_le_abs_sub m hv hδ ?_
    rw [abs_of_neg (by linarith)]; linarith
  have hdiff_le :
      ∫ s, diffKernel m u v s ∂(A.spectralMeasure hA : Measure ℝ) -
        ∫ s, diffKernel m u v s ∂ν ≤ (2 : ℝ) ^ m * err := by
    rw [integral_diffKernel_eq_sum_im _ m u hv, integral_diffKernel_eq_sum_im _ m u hv,
      ← Finset.sum_sub_distrib]
    calc ∑ j ∈ Finset.range (m + 1),
            (diffKernelWeight m j *
              (resolventTransform (A.spectralMeasure hA : Measure ℝ)
                ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I)).im -
            diffKernelWeight m j *
              (resolventTransform ν
                ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I)).im)
        ≤ ∑ j ∈ Finset.range (m + 1), |diffKernelWeight m j| * err := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [← mul_sub, ← Complex.sub_im]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            ((Complex.abs_im_le_norm _).trans (herr j hj)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range (m + 1), |diffKernelWeight m j|) * err :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ m * err := by
          have herr_nn : 0 ≤ err := (norm_nonneg _).trans (herr 0 (by simp))
          exact mul_le_mul_of_nonneg_right (sum_abs_diffKernelWeight_le m) herr_nn
  have hcomb : (((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹ * ((S.card : ℝ) / (n : ℝ)) ≤
      (2 : ℝ) ^ m * err + (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb
    (show (0 : ℝ) ≤ ((m + 1 : ℝ) * (m + 2 : ℝ)) * (n : ℝ) * v by positivity)
  have hscale :
      (((m + 1 : ℝ) * (m + 2 : ℝ)) * (n : ℝ) * v) *
          ((((m + 1 : ℝ) * (m + 2 : ℝ)) * v)⁻¹ * ((S.card : ℝ) / (n : ℝ))) =
        (S.card : ℝ) := by
    have hm12 : (m + 1 : ℝ) * (m + 2 : ℝ) ≠ 0 := by positivity
    field_simp [hm12, hn_pos.ne', hv.ne']
  rwa [hscale] at hmul

/-- Covering `(a, K]` by `M` grid intervals `[u_l - v, u_l + v]` with `u_l = a + (2l + 1) v`
bounds `eigCountGt hA a` whenever `‖A‖ ≤ K` (for `A.PosSemidef`). -/
theorem eigCountGt_le_of_grid_stieltjes_err {n : ℕ} [Nonempty (Fin n)]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {K : ℝ} (hK_op : ‖A‖ ≤ K)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {a₀ a δ v err : ℝ} (m M : ℕ)
    (hν_supp : ∀ᵐ s ∂ν, s ≤ a₀) (hδ : 0 < δ) (hv : 0 < v) (ha : a₀ + δ ≤ a)
    (hcover : K ≤ a + 2 * (M : ℝ) * v)
    (herr : ∀ l ∈ Finset.range M, ∀ j ∈ Finset.range (m + 1),
      let u := a + (2 * (l : ℝ) + 1) * v
      ‖resolventTransform (A.spectralMeasure hA.isHermitian : Measure ℝ)
          ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I) -
        resolventTransform ν
          ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I)‖ ≤ err) :
    (eigCountGt hA.isHermitian a : ℝ) ≤
      (M : ℝ) * (((m + 1 : ℝ) * (m + 2 : ℝ)) * (n : ℝ) * v *
        ((2 : ℝ) ^ m * err + (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2))) := by
  set u : ℕ → ℝ := fun l ↦ a + (2 * (l : ℝ) + 1) * v
  have hsub : (Finset.univ.filter fun i : Fin n ↦ a < hA.isHermitian.eigenvalues i) ⊆
      (Finset.range M).biUnion fun l ↦
        Finset.univ.filter fun i : Fin n ↦ |hA.isHermitian.eigenvalues i - u l| ≤ v := by
    intro i hi
    have hgt : a < hA.isHermitian.eigenvalues i := (Finset.mem_filter.mp hi).2
    have hle_K : hA.isHermitian.eigenvalues i ≤ K := by
      have hle_norm : hA.isHermitian.eigenvalues i ≤ ‖A‖ := by
        rw [hA.l2_opNorm_eq_nthEigenvalue_zero,
          hA.isHermitian.nthEigenvalue_of_lt Fintype.card_pos]
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
        have heq : hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues₀ (e.symm i) := by
          simpa [e] using hA.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm i)
        rw [heq]; exact hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
      exact hle_norm.trans hK_op
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      subst hM0; simp at hcover; linarith
    set q : ℝ := (hA.isHermitian.eigenvalues i - a) / (2 * v)
    have hq_pos : 0 < q := div_pos (by linarith) (by positivity)
    have hq_le : q ≤ (M : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    set l : ℕ := min (M - 1) (Nat.floor q)
    have hl_lt : l < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos Nat.one_pos)
    refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hl_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    rw [abs_le]
    have hfl_le : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq_pos.le
    have hq_lt : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
    by_cases hcase : Nat.floor q ≤ M - 1
    · have hl_eq : l = Nat.floor q := min_eq_right hcase
      have hlo : (l : ℝ) * (2 * v) ≤ hA.isHermitian.eigenvalues i - a := by
        rw [hl_eq]; exact (le_div_iff₀ (by positivity)).mp hfl_le
      have hhi : hA.isHermitian.eigenvalues i - a ≤ ((l : ℝ) + 1) * (2 * v) := by
        rw [hl_eq]; exact ((div_lt_iff₀ (by positivity)).mp hq_lt).le
      dsimp only [u]; constructor <;> linarith
    · have hM1_le : M - 1 ≤ Nat.floor q := by omega
      have hl_eq : l = M - 1 := min_eq_left hM1_le
      have hM_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub hM_pos, Nat.cast_one]
      have hlo : (l : ℝ) * (2 * v) ≤ hA.isHermitian.eigenvalues i - a := by
        rw [hl_eq]
        have : ((M - 1 : ℕ) : ℝ) ≤ q := (Nat.cast_le.mpr hM1_le).trans hfl_le
        exact (le_div_iff₀ (by positivity)).mp this
      have hhi : hA.isHermitian.eigenvalues i - a ≤ ((l : ℝ) + 1) * (2 * v) := by
        rw [hl_eq, hM_cast]; linarith
      dsimp only [u]; constructor <;> linarith
  have hcard : eigCountGt hA.isHermitian a ≤
      ∑ l ∈ Finset.range M,
        (Finset.univ.filter fun i : Fin n ↦ |hA.isHermitian.eigenvalues i - u l| ≤ v).card := by
    rw [eigCountGt_def]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (eigCountGt hA.isHermitian a : ℝ)
      ≤ ∑ l ∈ Finset.range M,
          ((Finset.univ.filter fun i : Fin n ↦
            |hA.isHermitian.eigenvalues i - u l| ≤ v).card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ ∑ _l ∈ Finset.range M,
          (((m + 1 : ℝ) * (m + 2 : ℝ)) * (n : ℝ) * v *
            ((2 : ℝ) ^ m * err +
              (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2))) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hu_ge : a₀ + δ ≤ u l := by
          dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) l]
        exact card_eigenvalues_close_le_of_stieltjes_err hA.isHermitian m hν_supp hδ hv hu_ge
          (herr l hl)
    _ = (M : ℝ) * (((m + 1 : ℝ) * (m + 2 : ℝ)) * (n : ℝ) * v *
          ((2 : ℝ) ^ m * err +
            (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Zero-eigenvalue elimination: if the per-interval count bound in
`card_eigenvalues_close_le_of_stieltjes_err` is strictly less than `1` at every grid center
covering `(a, K]`, then `hA.isHermitian.nthEigenvalue 0 ≤ a`. -/
theorem nthEigenvalue_zero_le_of_grid_stieltjes_err {n : ℕ} [Nonempty (Fin n)]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {K : ℝ} (hK_op : ‖A‖ ≤ K)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {a₀ a δ v err : ℝ} (m M : ℕ)
    (hν_supp : ∀ᵐ s ∂ν, s ≤ a₀) (hδ : 0 < δ) (hv : 0 < v) (ha : a₀ + δ ≤ a)
    (hcover : K ≤ a + 2 * (M : ℝ) * v)
    (herr : ∀ l ∈ Finset.range M, ∀ j ∈ Finset.range (m + 1),
      let u := a + (2 * (l : ℝ) + 1) * v
      ‖resolventTransform (A.spectralMeasure hA.isHermitian : Measure ℝ)
          ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I) -
        resolventTransform ν
          ((u : ℂ) + ((Real.sqrt ((j : ℝ) + 1) * v : ℝ) : ℂ) * I)‖ ≤ err)
    (hsmall : ((m + 1 : ℝ) * (m + 2 : ℝ)) * (n : ℝ) * v *
        ((2 : ℝ) ^ m * err + (Nat.factorial m : ℝ) * v ^ (2 * m + 1) / δ ^ (2 * m + 2)) < 1) :
    hA.isHermitian.nthEigenvalue 0 ≤ a := by
  set u : ℕ → ℝ := fun l ↦ a + (2 * (l : ℝ) + 1) * v
  have hzero (l : ℕ) (hl : l ∈ Finset.range M) :
      (Finset.univ.filter fun i : Fin n ↦
        |hA.isHermitian.eigenvalues i - u l| ≤ v).card = 0 := by
    have hu_ge : a₀ + δ ≤ u l := by dsimp only [u]; nlinarith [Nat.cast_nonneg (α := ℝ) l]
    have hlt : ((Finset.univ.filter fun i : Fin n ↦
        |hA.isHermitian.eigenvalues i - u l| ≤ v).card : ℝ) < 1 :=
      (card_eigenvalues_close_le_of_stieltjes_err hA.isHermitian m hν_supp hδ hv hu_ge
        (herr l hl)).trans_lt hsmall
    have hnat : (Finset.univ.filter fun i : Fin n ↦
        |hA.isHermitian.eigenvalues i - u l| ≤ v).card < 1 := by exact_mod_cast hlt
    omega
  by_contra hgt
  push Not at hgt
  rw [hA.isHermitian.nthEigenvalue_of_lt Fintype.card_pos] at hgt
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  set i0 : Fin n := e ⟨0, Fintype.card_pos⟩
  have hi0 : a < hA.isHermitian.eigenvalues i0 := by
    have heq : hA.isHermitian.eigenvalues i0 =
        hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hA.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩
    rwa [heq]
  have hle_K : hA.isHermitian.eigenvalues i0 ≤ K := by
    have : hA.isHermitian.eigenvalues i0 ≤ ‖A‖ := by
      rw [hA.l2_opNorm_eq_nthEigenvalue_zero, hA.isHermitian.nthEigenvalue_of_lt Fintype.card_pos]
      have heq : hA.isHermitian.eigenvalues i0 =
          hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
        hA.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩
      rw [heq]
    exact this.trans hK_op
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0; simp at hcover; linarith
  set q : ℝ := (hA.isHermitian.eigenvalues i0 - a) / (2 * v)
  have hq_pos : 0 < q := div_pos (by linarith) (by positivity)
  set l : ℕ := min (M - 1) (Nat.floor q)
  have hl_lt : l < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos Nat.one_pos)
  have hmem : i0 ∈ Finset.univ.filter fun i : Fin n ↦
      |hA.isHermitian.eigenvalues i - u l| ≤ v := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i0, abs_le.mpr ?_⟩
    have hfl_le : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq_pos.le
    have hq_lt : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
    by_cases hcase : Nat.floor q ≤ M - 1
    · have hl_eq : l = Nat.floor q := min_eq_right hcase
      have hlo : (l : ℝ) * (2 * v) ≤ hA.isHermitian.eigenvalues i0 - a := by
        rw [hl_eq]; exact (le_div_iff₀ (by positivity)).mp hfl_le
      have hhi : hA.isHermitian.eigenvalues i0 - a ≤ ((l : ℝ) + 1) * (2 * v) := by
        rw [hl_eq]; exact ((div_lt_iff₀ (by positivity)).mp hq_lt).le
      dsimp only [u]; constructor <;> linarith
    · have hM1_le : M - 1 ≤ Nat.floor q := by omega
      have hl_eq : l = M - 1 := min_eq_left hM1_le
      have hM_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub hM_pos, Nat.cast_one]
      have hlo : (l : ℝ) * (2 * v) ≤ hA.isHermitian.eigenvalues i0 - a := by
        rw [hl_eq]
        have : ((M - 1 : ℕ) : ℝ) ≤ q := (Nat.cast_le.mpr hM1_le).trans hfl_le
        exact (le_div_iff₀ (by positivity)).mp this
      have hhi : hA.isHermitian.eigenvalues i0 - a ≤ ((l : ℝ) + 1) * (2 * v) := by
        rw [hl_eq, hM_cast]; linarith
      dsimp only [u]; constructor <;> linarith
  have hpos := Finset.card_pos.mpr ⟨i0, hmem⟩
  have hz := hzero l (Finset.mem_range.mpr hl_lt)
  omega

end DeterministicCountBounds

/-! ### Section 3: Gram/companion transfers and `v`-uniform Silverstein lower bound -/

section EdgeTransfers

/-- For `0 < a`, `anisotropicSampleCovariance B Z` and `companionSampleCovariance B Z` have the
exact same number of eigenvalues strictly exceeding `a`. -/
theorem eigCountGt_anisotropicSampleCovariance_eq_companion {p n : ℕ}
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ)
    {a : ℝ} (ha : 0 < a) :
    eigCountGt (Matrix.isHermitian_anisotropicSampleCovariance B Z) a =
      eigCountGt (Matrix.isHermitian_companionSampleCovariance hB Z) a := by
  have hcard_eq {d : ℕ} (hd_le : d ≤ max p n)
      {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
      eigCountGt hM a = (Finset.univ.filter fun k : Fin (max p n) ↦
        a < hM.nthEigenvalue k.val).card := by
    rw [eigCountGt_def]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    have h1 : (Finset.univ.filter fun i : Fin d ↦ a < hM.eigenvalues i).card =
        (Finset.univ.filter fun k : Fin d ↦ a < hM.nthEigenvalue k.val).card := by
      refine Finset.card_bij (fun i _ ↦ (e.symm i).cast (Fintype.card_fin d))
        (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun k hk ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hM.nthEigenvalue_of_lt (by simpa using (e.symm i).isLt)]
        have heq : hM.eigenvalues i = hM.eigenvalues₀ (e.symm i) := by
          simpa [e] using hM.eigenvalues_apply_equivOfCardEq (e.symm i)
        have hfin : (⟨((e.symm i).cast (Fintype.card_fin d)).val,
            by simpa using (e.symm i).isLt⟩ : Fin (Fintype.card (Fin d))) = e.symm i :=
          Fin.ext rfl
        rw [hfin, ← heq]
        exact hi
      · have hcast : e.symm i₁ = e.symm i₂ := by
          ext; simpa using congrArg Fin.val h
        exact e.symm.injective hcast
      · refine ⟨e (k.cast (Fintype.card_fin d).symm), ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [hM.nthEigenvalue_of_lt (by simp [k.isLt])] at hk
        have heq := hM.eigenvalues_apply_equivOfCardEq (k.cast (Fintype.card_fin d).symm)
        have hfin : (k.cast (Fintype.card_fin d).symm : Fin (Fintype.card (Fin d))) =
            ⟨k.val, by simp [k.isLt]⟩ := Fin.ext rfl
        rw [heq, hfin]
        exact hk
    rw [h1]
    refine Finset.card_bij (fun k _ ↦ k.castLE hd_le)
      (fun k hk ↦ ?_)
      (fun k₁ _ k₂ _ h ↦ by ext; simpa using congrArg Fin.val h) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hk ⊢
      exact hk
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hk_lt : k.val < d := by
        by_contra hge
        push Not at hge
        have h0 : hM.nthEigenvalue k.val = 0 := hM.nthEigenvalue_of_le (by simpa using hge)
        linarith
      refine ⟨⟨k.val, hk_lt⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
  rw [hcard_eq (le_max_left p n), hcard_eq (le_max_right p n)]
  congr 1
  ext k
  simp [Matrix.nthEigenvalue_anisotropicSampleCovariance_eq_companion hB Z k.val]

/-- Operator-norm transfer:
`‖anisotropicSampleCovariance B Z‖ ≤ ‖B‖ * ‖n⁻¹ (Z Zᵀ)‖`. -/
theorem l2_opNorm_anisotropicSampleCovariance_le_mul {p n : ℕ}
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ) :
    ‖Matrix.anisotropicSampleCovariance B Z‖ ≤
      ‖B‖ * ‖((n : ℝ)⁻¹) • (Z * Zᵀ)‖ := by
  have hfac : Matrix.anisotropicSampleCovariance B Z =
      CFC.sqrt B * (((n : ℝ)⁻¹) • (Z * Zᵀ)) * CFC.sqrt B := by
    simp [Matrix.anisotropicSampleCovariance_def, Matrix.sampleCovariance_def,
      Fintype.card_fin, one_div, Matrix.mul_assoc,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hfac]
  calc ‖CFC.sqrt B * (((n : ℝ)⁻¹) • (Z * Zᵀ)) * CFC.sqrt B‖
      ≤ ‖CFC.sqrt B * (((n : ℝ)⁻¹) • (Z * Zᵀ))‖ * ‖CFC.sqrt B‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖CFC.sqrt B‖ * ‖((n : ℝ)⁻¹) • (Z * Zᵀ)‖) * ‖CFC.sqrt B‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = (‖CFC.sqrt B‖ * ‖CFC.sqrt B‖) * ‖((n : ℝ)⁻¹) • (Z * Zᵀ)‖ := by ring
    _ = ‖B‖ * ‖((n : ℝ)⁻¹) • (Z * Zᵀ)‖ := by
        rw [l2_opNorm_cfc_sqrt_eq hB, Real.mul_self_sqrt (norm_nonneg B)]

/-- Exact operator-norm equality between `companionSampleCovariance B Z` and
`anisotropicSampleCovariance B Z`. -/
theorem l2_opNorm_companionSampleCovariance_eq_anisotropic {p n : ℕ}
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ) :
    ‖Matrix.companionSampleCovariance B Z‖ = ‖Matrix.anisotropicSampleCovariance B Z‖ := by
  rw [(Matrix.posSemidef_companionSampleCovariance hB Z).l2_opNorm_eq_nthEigenvalue_zero,
    (Matrix.posSemidef_anisotropicSampleCovariance B Z).l2_opNorm_eq_nthEigenvalue_zero,
    Matrix.nthEigenvalue_anisotropicSampleCovariance_eq_companion hB Z 0]

/-- Expressing `eigCountGt` in terms of the real spectral CDF at `a`. -/
theorem eigCountGt_eq_card_mul_one_sub_spectralMeasure_real_Iic {n : ℕ} [Nonempty (Fin n)]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (a : ℝ) :
    (eigCountGt hA a : ℝ) =
      (n : ℝ) * (1 - (A.spectralMeasure hA : Measure ℝ).real (Set.Iic a)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin n))
  rw [hA.spectralMeasure_real_Iic a, eigCountGt_def]
  have hcard_le :
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦ hA.eigenvalues₀ i ≤ a).card =
        (Finset.univ.filter fun i : Fin n ↦ hA.eigenvalues i ≤ a).card := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_)
      (fun i₁ _ i₂ _ h ↦ e.injective h) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [hA.eigenvalues_apply_equivOfCardEq i]
    · refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have heq := hA.eigenvalues_apply_equivOfCardEq (e.symm j)
      have happ :
          Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) (e.symm j) = j :=
        e.apply_symm_apply j
      rw [happ] at heq
      rwa [← heq]
  rw [hcard_le, Fintype.card_fin]
  have hcomp :
      (Finset.univ.filter fun i : Fin n ↦ a < hA.eigenvalues i).card +
        (Finset.univ.filter fun i : Fin n ↦ hA.eigenvalues i ≤ a).card = n := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ a < hA.eigenvalues i)
        (Finset.univ.filter fun i : Fin n ↦ hA.eigenvalues i ≤ a) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h2 h1
    have hunion : (Finset.univ.filter fun i : Fin n ↦ a < hA.eigenvalues i) ∪
        (Finset.univ.filter fun i : Fin n ↦ hA.eigenvalues i ≤ a) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge a (hA.eigenvalues i)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hcompR :
      ((Finset.univ.filter fun i : Fin n ↦ a < hA.eigenvalues i).card : ℝ) +
        ((Finset.univ.filter fun i : Fin n ↦ hA.eigenvalues i ≤ a).card : ℝ) = (n : ℝ) := by
    exact_mod_cast hcomp
  field_simp [hn_pos.ne']
  linarith

/-- Measurability of the companion eigenvalue count `(eigCountGt ... a : ℝ)` on column space. -/
theorem measurable_eigCountGt_companion_matrixOfCols {p n : ℕ} [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) (a : ℝ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦
      (eigCountGt (Matrix.isHermitian_companionSampleCovariance hB (matrixOfCols Y)) a : ℝ)) := by
  have hrew : (fun Y : Fin n → Fin p → ℝ ↦
        (eigCountGt (Matrix.isHermitian_companionSampleCovariance hB (matrixOfCols Y)) a : ℝ)) =
      fun Y ↦ (n : ℝ) * (1 -
        ((Matrix.companionSampleCovariance B (matrixOfCols Y)).spectralMeasure
          (Matrix.isHermitian_companionSampleCovariance hB (matrixOfCols Y)) : Measure ℝ).real
          (Set.Iic a)) :=
    funext fun Y ↦ eigCountGt_eq_card_mul_one_sub_spectralMeasure_real_Iic _ a
  rw [hrew]
  exact measurable_const.mul (measurable_const.sub
    (measurable_spectralMeasure_companionSampleCovariance_Iic_matrixOfCols hB a))

/-- Support inclusion `μ.support ⊆ Icc 0 a₀` implies `∀ᵐ s ∂μ, s ≤ a₀`. -/
theorem ae_le_of_support_subset_Icc {μ : Measure ℝ} {a₀ : ℝ}
    (hsupp : μ.support ⊆ Icc 0 a₀) : ∀ᵐ s ∂μ, s ≤ a₀ :=
  ae_iff.mpr <| measure_mono_null
    (fun s (hs : ¬s ≤ a₀) ↦ show s ∈ μ.supportᶜ from fun hmem ↦ hs (hsupp hmem).2)
    Measure.measure_compl_support

/-- **`v`-uniform Silverstein lower bound**: if `H` is supported on `[0, U]` and
`1 + z * m - c * m * ∫ t / (1 + t * m) dH = Δ` with `‖Δ‖ ≤ 1 / 2`, then
`min (1 / (2 * (U + 1))) (1 / (2 * (‖z‖ + 2 * c * U))) ≤ ‖m‖`, independent of `z.im`. -/
theorem norm_mbar_ge_of_residual_le_half {c : ℝ} (hc : 0 ≤ c)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : upperSupportEdge H ≤ U) {z m Δ : ℂ}
    (heq : 1 + z * m - (c : ℂ) * m * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H = Δ)
    (hΔ : ‖Δ‖ ≤ 1 / 2) :
    min (1 / (2 * (U + 1))) (1 / (2 * (‖z‖ + 2 * c * U))) ≤ ‖m‖ := by
  by_cases hbig : 1 / (2 * (U + 1)) ≤ ‖m‖
  · exact (min_le_left _ _).trans hbig
  · push Not at hbig
    refine (min_le_right _ _).trans ?_
    have hden_ge (t : ℝ) (ht : t ∈ Icc 0 (upperSupportEdge H)) :
        (1 / 2 : ℝ) ≤ ‖1 + (t : ℂ) * m‖ := by
      have htm : ‖(t : ℂ) * m‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc t * ‖m‖ ≤ U * (1 / (2 * (U + 1))) :=
              mul_le_mul (ht.2.trans hU) hbig.le (norm_nonneg m) hU0
          _ ≤ 1 / 2 := by
              rw [mul_one_div, div_le_iff₀ (by positivity)]
              linarith
      have htri := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * m))
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri
      linarith
    have hint_bd : ‖∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H‖ ≤ 2 * U := by
      have : IsProbabilityMeasure H := hH.isProbabilityMeasure
      refine (norm_integral_le_integral_norm _).trans ?_
      have hae : ∀ᵐ (t : ℝ) ∂H, ‖(t : ℂ) / (1 + (t : ℂ) * m)‖ ≤ 2 * U :=
        hH.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.1]
          calc t / ‖1 + (t : ℂ) * m‖ ≤ U / (1 / 2) :=
                div_le_div₀ hU0 (ht.2.trans hU) (by positivity) (hden_ge t ht)
            _ = 2 * U := by ring
      by_cases hint : Integrable (fun t : ℝ ↦ ‖(t : ℂ) / (1 + (t : ℂ) * m)‖) H
      · exact (integral_mono_ae hint (integrable_const (2 * U)) hae).trans_eq (by simp)
      · rw [integral_undef hint]; positivity
    have h1_eq : (1 : ℂ) =
        Δ - z * m + (c : ℂ) * m * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H := by
      rw [← heq]; ring
    have h1_le : (1 : ℝ) ≤ 1 / 2 + (‖z‖ + 2 * c * U) * ‖m‖ := by
      have h := congrArg norm h1_eq
      rw [norm_one] at h
      set I_val : ℂ := ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H
      have htri : ‖Δ - z * m + (c : ℂ) * m * I_val‖ ≤
          ‖Δ‖ + ‖z * m‖ + ‖(c : ℂ) * m * I_val‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc] at htri
      have hterm : c * ‖m‖ * ‖I_val‖ ≤ c * ‖m‖ * (2 * U) :=
        mul_le_mul_of_nonneg_left hint_bd (mul_nonneg hc (norm_nonneg m))
      nlinarith
    have hpos : 0 < ‖z‖ + 2 * c * U := by
      by_contra hle
      push Not at hle
      have hnn : 0 ≤ ‖z‖ + 2 * c * U := by positivity
      have h0 : ‖z‖ + 2 * c * U = 0 := le_antisymm hle hnn
      rw [h0, zero_mul] at h1_le
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith

end EdgeTransfers

end ProbabilityTheory

