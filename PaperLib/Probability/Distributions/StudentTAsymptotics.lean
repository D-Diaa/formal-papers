module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.StudentT.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.StudentT.Cdf
import TauCeti.Probability.Distributions.StudentT.Quantile

/-!
# Student's t Asymptotic Expansions in Degrees of Freedom

First-order asymptotic expansions of Student's $t$ normalizing constant, cumulative distribution
function, and quantile function in inverse powers of the degrees of freedom $\nu \ge 1$, together
with the Abramowitz–Stegun Cornish–Fisher quantile expansion polynomials $g_1, g_2, g_3, g_4$:

1. **Abramowitz–Stegun polynomials** (`ProbabilityTheory.abramowitzStegunG1` through
   `ProbabilityTheory.abramowitzStegunG4`): odd degree-$3, 5, 7, 9$ polynomials governing the
   Cornish–Fisher expansion of Student's $t$ quantiles around standard normal quantiles.
2. **Kernel normalization asymptotic** (`ProbabilityTheory.studentT_kernel_norm_const`,
   `ProbabilityTheory.abs_integral_studentTKernel_sub_le`): expresses `studentTPDFReal ν` via the
   reciprocal integral of `(1 + t ^ 2 / ν) ^ (-((ν + 1) / 2))` and establishes
   `(∫ t, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2))) = √(2 * π) * (1 + 1 / (4 * ν)) + O(ν⁻²)` for `ν ≥ 1`.
3. **Uniform CDF asymptotic** (`ProbabilityTheory.abs_cdf_studentTMeasure_sub_le`): proves
   `|cdf (studentTMeasure ν) x - (cdf (gaussianReal 0 1) x - ((x ^ 3 + x) / (4 * ν)) *
   gaussianPDFReal 0 1 x)| ≤ C / ν ^ 2` uniformly over all `x : ℝ` and `ν ≥ 1`.
4. **Compactly uniform quantile asymptotic & reflection symmetry**
   (`ProbabilityTheory.quantile_studentTMeasure_one_sub`,
   `ProbabilityTheory.abs_quantile_studentTMeasure_sub_le`,
   `ProbabilityTheory.abs_quantile_studentTMeasure_sub_one_sub_le`): establishes
   `(studentTMeasure ν).quantile u = z_u + g_1(z_u) / ν + O(ν⁻²)` uniformly on compact
   subintervals `[a, b] ⊂ (0, 1)`, the `(n - 1)` degrees-of-freedom corollary, and quantile
   reflection symmetry at `1 - u`.

## Main declarations

* `ProbabilityTheory.abramowitzStegunG1`, `ProbabilityTheory.abramowitzStegunG2`,
  `ProbabilityTheory.abramowitzStegunG3`, `ProbabilityTheory.abramowitzStegunG4`
* `ProbabilityTheory.integrable_studentTKernel`, `ProbabilityTheory.integral_studentTKernel_pos`,
  `ProbabilityTheory.inv_integral_studentTKernel_eq`, `ProbabilityTheory.studentT_kernel_norm_const`
* `ProbabilityTheory.abs_integral_studentTKernel_sub_le`
* `ProbabilityTheory.hasDerivAt_abramowitzStegunG1_mul_gaussianPDFReal`
* `ProbabilityTheory.abs_cdf_studentTMeasure_sub_le`
* `ProbabilityTheory.quantile_studentTMeasure_one_sub`
* `ProbabilityTheory.abs_quantile_studentTMeasure_sub_le`
* `ProbabilityTheory.abs_quantile_studentTMeasure_sub_one_sub_le`
* `ProbabilityTheory.exists_nontrivial_studentTAsymptotics`
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal
namespace ProbabilityTheory
/-! ### 1. Abramowitz–Stegun Cornish–Fisher quantile expansion polynomials -/
section AbramowitzStegun

/-- First Abramowitz–Stegun Cornish–Fisher polynomial `g₁(x) = (x³ + x) / 4` appearing in the
`O(ν⁻¹)` term of the Student's `t` quantile expansion. -/
def abramowitzStegunG1 (x : ℝ) : ℝ := (x ^ 3 + x) / 4

/-- Second Abramowitz–Stegun Cornish–Fisher polynomial `g₂(x) = (5 x⁵ + 16 x³ + 3 x) / 96`
appearing in the `O(ν⁻²)` term of the Student's `t` quantile expansion. -/
def abramowitzStegunG2 (x : ℝ) : ℝ := (5 * x ^ 5 + 16 * x ^ 3 + 3 * x) / 96

/-- Third Abramowitz–Stegun Cornish–Fisher polynomial
`g₃(x) = (3 x⁷ + 19 x⁵ + 17 x³ - 15 x) / 384` appearing in the `O(ν⁻³)` term of the Student's `t`
quantile expansion. -/
def abramowitzStegunG3 (x : ℝ) : ℝ := (3 * x ^ 7 + 19 * x ^ 5 + 17 * x ^ 3 - 15 * x) / 384

/-- Fourth Abramowitz–Stegun Cornish–Fisher polynomial
`g₄(x) = (79 x⁹ + 776 x⁷ + 1482 x⁵ - 1920 x³ - 945 x) / 92160` appearing in the `O(ν⁻⁴)` term of
the Student's `t` quantile expansion. -/
def abramowitzStegunG4 (x : ℝ) : ℝ :=
  (79 * x ^ 9 + 776 * x ^ 7 + 1482 * x ^ 5 - 1920 * x ^ 3 - 945 * x) / 92160

/-- Definitional equation for `abramowitzStegunG1`. -/
theorem abramowitzStegunG1_def : abramowitzStegunG1 = fun x : ℝ ↦ (x ^ 3 + x) / 4 := rfl

/-- Definitional equation for `abramowitzStegunG2`. -/
theorem abramowitzStegunG2_def :
    abramowitzStegunG2 = fun x : ℝ ↦ (5 * x ^ 5 + 16 * x ^ 3 + 3 * x) / 96 := rfl

/-- Definitional equation for `abramowitzStegunG3`. -/
theorem abramowitzStegunG3_def :
    abramowitzStegunG3 = fun x : ℝ ↦ (3 * x ^ 7 + 19 * x ^ 5 + 17 * x ^ 3 - 15 * x) / 384 := rfl

/-- Definitional equation for `abramowitzStegunG4`. -/
theorem abramowitzStegunG4_def :
    abramowitzStegunG4 =
      fun x : ℝ ↦ (79 * x ^ 9 + 776 * x ^ 7 + 1482 * x ^ 5 - 1920 * x ^ 3 - 945 * x) / 92160 := rfl

/-- Pointwise formula for `abramowitzStegunG1`. -/
@[simp, grind =]
theorem abramowitzStegunG1_apply (x : ℝ) : abramowitzStegunG1 x = (x ^ 3 + x) / 4 := rfl

/-- Pointwise formula for `abramowitzStegunG2`. -/
@[simp, grind =]
theorem abramowitzStegunG2_apply (x : ℝ) :
    abramowitzStegunG2 x = (5 * x ^ 5 + 16 * x ^ 3 + 3 * x) / 96 := rfl

/-- Pointwise formula for `abramowitzStegunG3`. -/
@[simp, grind =]
theorem abramowitzStegunG3_apply (x : ℝ) :
    abramowitzStegunG3 x = (3 * x ^ 7 + 19 * x ^ 5 + 17 * x ^ 3 - 15 * x) / 384 := rfl

/-- Pointwise formula for `abramowitzStegunG4`. -/
@[simp, grind =]
theorem abramowitzStegunG4_apply (x : ℝ) :
    abramowitzStegunG4 x =
      (79 * x ^ 9 + 776 * x ^ 7 + 1482 * x ^ 5 - 1920 * x ^ 3 - 945 * x) / 92160 := rfl

/-- Odd symmetry of `abramowitzStegunG1`. -/
theorem abramowitzStegunG1_neg (x : ℝ) : abramowitzStegunG1 (-x) = -abramowitzStegunG1 x := by
  simp only [abramowitzStegunG1_apply]; ring

/-- Odd symmetry of `abramowitzStegunG2`. -/
theorem abramowitzStegunG2_neg (x : ℝ) : abramowitzStegunG2 (-x) = -abramowitzStegunG2 x := by
  simp only [abramowitzStegunG2_apply]; ring

/-- Odd symmetry of `abramowitzStegunG3`. -/
theorem abramowitzStegunG3_neg (x : ℝ) : abramowitzStegunG3 (-x) = -abramowitzStegunG3 x := by
  simp only [abramowitzStegunG3_apply]; ring

/-- Odd symmetry of `abramowitzStegunG4`. -/
theorem abramowitzStegunG4_neg (x : ℝ) : abramowitzStegunG4 (-x) = -abramowitzStegunG4 x := by
  simp only [abramowitzStegunG4_apply]; ring

private theorem abs_abramowitzStegunG1_le {M x : ℝ} (hx : |x| ≤ M) :
    |abramowitzStegunG1 x| ≤ (M ^ 3 + M) / 4 := by
  rw [abramowitzStegunG1_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h1 := abs_add_le (x ^ 3) x
  rw [abs_pow] at h1
  have h2 : |x| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx 3
  linarith

private theorem abs_abramowitzStegunG1_sub_le {M x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |abramowitzStegunG1 x - abramowitzStegunG1 y| ≤ ((3 * M ^ 2 + 1) / 4) * |x - y| := by
  rw [show abramowitzStegunG1 x - abramowitzStegunG1 y =
    ((x ^ 2 + x * y + y ^ 2 + 1) / 4) * (x - y) by simp only [abramowitzStegunG1_apply]; ring,
    abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hxy : |x * y| ≤ M ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hx2 : |x ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hy2 : |y ^ 2| ≤ M ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  linarith [abs_add_le (x ^ 2 + x * y + y ^ 2) (1 : ℝ),
    abs_add_le (x ^ 2 + x * y) (y ^ 2), abs_add_le (x ^ 2) (x * y), (abs_one : |(1 : ℝ)| = 1)]

end AbramowitzStegun

/-! ### 2. Elementary scalar Taylor and tail bounds -/

section ScalarBounds

private theorem log_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  have hd_log : ∀ s : ℝ, 0 < s → HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + s)⁻¹) s := by
    intro s hs; convert ((hasDerivAt_id s).const_add 1).log (by dsimp; linarith) using 1
    · funext y; simp
    · simp
  constructor
  · have hd : ∀ s : ℝ, 0 < s →
        HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - (x - x ^ 2 / 2)) (s ^ 2 / (1 + s)) s := by
      intro s hs
      have h2 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - s) s := by
        convert (hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2) using 1
        · funext x; simp
        · simp
      convert (hd_log s hs).sub h2 using 1; field_simp [(by linarith : 1 + s ≠ 0)]; ring
    have hmono : MonotoneOn (fun x : ℝ ↦ Real.log (1 + x) - (x - x ^ 2 / 2)) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s (hs : 0 ≤ s) ↦ ((Real.continuousAt_log (by dsimp; linarith)).comp
          (continuous_const.add continuous_id).continuousAt |>.sub
          (by fun_prop : ContinuousAt (fun x : ℝ ↦ x - x ^ 2 / 2) s)).continuousWithinAt)
        (fun s hs ↦
          (hd s (by simpa [interior_Ici] using hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      have hs' : 0 < s := by simpa [interior_Ici] using hs
      rw [(hd s hs').deriv]; positivity
    have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hu hu
    simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, sub_self] at h0; linarith
  · have hd : ∀ s : ℝ, 0 < s → HasDerivAt
        (fun x : ℝ ↦ (x - x ^ 2 / 2 + x ^ 3 / 3) - Real.log (1 + x)) (s ^ 3 / (1 + s)) s := by
      intro s hs
      have h2 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3) (1 - s + s ^ 2) s := by
        convert ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 3 s).div_const 3) using 1
        · funext x; simp
        · simp
      convert h2.sub (hd_log s hs) using 1; field_simp [(by linarith : 1 + s ≠ 0)]; ring
    have hmono : MonotoneOn
        (fun x : ℝ ↦ (x - x ^ 2 / 2 + x ^ 3 / 3) - Real.log (1 + x)) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s (hs : 0 ≤ s) ↦ ((by fun_prop :
          ContinuousAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3) s).sub
          ((Real.continuousAt_log (by dsimp; linarith)).comp
            (continuous_const.add continuous_id).continuousAt)).continuousWithinAt)
        (fun s hs ↦
          (hd s (by simpa [interior_Ici] using hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      have hs' : 0 < s := by simpa [interior_Ici] using hs
      rw [(hd s hs').deriv]; positivity
    have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hu hu
    simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, sub_self, add_zero] at h0; linarith

private theorem abs_exp_sub_one_sub_le {y : ℝ} (hy : |y| ≤ 2) :
    |Real.exp y - (1 + y)| ≤ 8 * y ^ 2 := by
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp y])]
  let g : ℝ → ℝ := fun s ↦ 8 * s ^ 2 + 1 + s - Real.exp s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (16 * s + 1 - Real.exp s) s := fun s ↦ by
    convert ((((hasDerivAt_pow 2 s).const_mul 8).add_const 1).add (hasDerivAt_id s)).sub
      (Real.hasDerivAt_exp s) using 1
    · funext x; simp [g]
    · simp; ring
  rcases le_or_gt 0 y with hy0 | hy0
  · have hg_mono : MonotoneOn g (Icc 0 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2) (by fun_prop : Continuous g).continuousOn
        (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs; rw [(hg_deriv s).deriv]
      rcases le_or_gt s 1 with hs1 | hs1
      · have h1 : 1 - s / 2 ≤ (Real.exp (s / 2))⁻¹ := by
          rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(s / 2))]
        have h2 : Real.exp (s / 2) * (1 - s / 2) ≤ 1 := by
          calc Real.exp (s / 2) * (1 - s / 2) ≤ Real.exp (s / 2) * (Real.exp (s / 2))⁻¹ :=
                mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
            _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
        have hq : Real.exp (s / 2) ≤ 1 + s := by nlinarith [hs.1, hs1, Real.exp_pos (s / 2)]
        have hse : Real.exp s ≤ (1 + s) ^ 2 := by
          calc Real.exp s = Real.exp ((2 : ℕ) * (s / 2)) := by norm_num; ring_nf
            _ = Real.exp (s / 2) ^ 2 := Real.exp_nat_mul (s / 2) 2
            _ ≤ (1 + s) ^ 2 := by gcongr
        nlinarith [hs.1, hs1]
      · have h1 : 1 - s / 4 ≤ (Real.exp (s / 4))⁻¹ := by
          rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(s / 4))]
        have h2 : Real.exp (s / 4) * (1 - s / 4) ≤ 1 := by
          calc Real.exp (s / 4) * (1 - s / 4) ≤ Real.exp (s / 4) * (Real.exp (s / 4))⁻¹ :=
                mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
            _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
        have hq : Real.exp (s / 4) ≤ 2 := by nlinarith [hs.1, hs.2, Real.exp_pos (s / 4)]
        have hse : Real.exp s ≤ 16 := by
          calc Real.exp s = Real.exp ((4 : ℕ) * (s / 4)) := by norm_num; ring_nf
            _ = Real.exp (s / 4) ^ 4 := Real.exp_nat_mul (s / 4) 4
            _ ≤ 2 ^ 4 := by gcongr
            _ = 16 := by norm_num
        linarith [hs1]
    have h0 := hg_mono (left_mem_Icc.mpr (by norm_num)) ⟨hy0, (abs_le.mp hy).2⟩ hy0
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, Real.exp_zero] at h0; linarith
  · have hg_anti : AntitoneOn g (Icc (-2) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-2) 0)
        (by fun_prop : Continuous g).continuousOn
        (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs; rw [(hg_deriv s).deriv]; linarith [Real.add_one_le_exp s, hs.2]
    have h0 := hg_anti ⟨(abs_le.mp hy).1, hy0.le⟩ (right_mem_Icc.mpr (by norm_num)) hy0.le
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, Real.exp_zero] at h0; linarith

private theorem nat_add_one_pow_five_le (k : ℕ) : (k + 1) ^ 5 ≤ 512 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases lt_or_ge k 7 with hk | hk
    · interval_cases k <;> norm_num
    · have hstep : (k + 2) ^ 5 ≤ 2 * (k + 1) ^ 5 := by
        have hk' : (7 : ℝ) ≤ k := Nat.cast_le.mpr hk
        have hdiff : 2 * ((k : ℝ) + 1) ^ 5 - ((k : ℝ) + 2) ^ 5 =
            ((k : ℝ) - 7) * ((k : ℝ) ^ 4 + 7 * (k : ℝ) ^ 3 + 29 * (k : ℝ) ^ 2 +
              143 * (k : ℝ) + 931) + 6487 := by ring
        have hpos : 0 ≤ 2 * ((k : ℝ) + 1) ^ 5 - ((k : ℝ) + 2) ^ 5 := by
          rw [hdiff]; have : 0 ≤ (k : ℝ) - 7 := by linarith
          positivity
        exact_mod_cast (by linarith : ((k : ℝ) + 2) ^ 5 ≤ 2 * ((k : ℝ) + 1) ^ 5)
      calc (k + 1 + 1) ^ 5 = (k + 2) ^ 5 := by ring
        _ ≤ 2 * (k + 1) ^ 5 := hstep
        _ ≤ 2 * (512 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 512 * 2 ^ (k + 1) := by rw [pow_succ']; ring

private theorem sqrt_mul_two_rpow_neg_le {ν : ℝ} (hν : 1 ≤ ν) :
    Real.pi * Real.sqrt ν * (2 : ℝ) ^ (-((ν - 1) / 2)) ≤ 32 * Real.pi / ν ^ 2 := by
  have hν_pos : 0 < ν := by linarith
  set k : ℕ := Nat.floor ν
  have hpow5 : ν ^ 5 ≤ 1024 * (2 : ℝ) ^ (ν - 1) := by
    have hnat : ((k + 1 : ℕ) : ℝ) ^ 5 ≤ (512 * 2 ^ k : ℕ) := by
      exact_mod_cast nat_add_one_pow_five_le k
    push_cast at hnat
    have h2k : (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ ν :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hν_pos.le)
    rw [Real.rpow_natCast] at h2k
    have h2sub : (2 : ℝ) ^ ν = 2 * (2 : ℝ) ^ (ν - 1) := by
      conv_lhs => rw [show ν = 1 + (ν - 1) by ring, Real.rpow_add two_pos, Real.rpow_one]
    have hν5 : ν ^ 5 ≤ ((k : ℝ) + 1) ^ 5 :=
      pow_le_pow_left₀ hν_pos.le (Nat.lt_floor_add_one ν).le 5
    linarith
  have hsq : (Real.sqrt ν * ν ^ 2) ^ 2 ≤ (32 * (2 : ℝ) ^ ((ν - 1) / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hν_pos.le, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((ν - 1) / 2)) 2,
      ← Real.rpow_mul two_pos.le]; norm_num; linarith
  have hmain : Real.sqrt ν * ν ^ 2 ≤ 32 * (2 : ℝ) ^ ((ν - 1) / 2) := by
    nlinarith [Real.sqrt_nonneg ν, sq_nonneg ν, Real.rpow_pos_of_pos two_pos ((ν - 1) / 2)]
  rw [Real.rpow_neg two_pos.le, le_div_iff₀ (sq_pos_of_pos hν_pos)]
  have h2pos : 0 < (2 : ℝ) ^ ((ν - 1) / 2) := Real.rpow_pos_of_pos two_pos _
  calc Real.pi * Real.sqrt ν * ((2 : ℝ) ^ ((ν - 1) / 2))⁻¹ * ν ^ 2 =
        Real.pi * ((Real.sqrt ν * ν ^ 2) * ((2 : ℝ) ^ ((ν - 1) / 2))⁻¹) := by ring
    _ ≤ Real.pi * (32 * (2 : ℝ) ^ ((ν - 1) / 2) * ((2 : ℝ) ^ ((ν - 1) / 2))⁻¹) := by gcongr
    _ = 32 * Real.pi := by rw [mul_assoc 32, mul_inv_cancel₀ h2pos.ne', mul_one]; ring

private theorem abs_studentTKernel_sub_approx_le {ν t : ℝ} (hν : 1 ≤ ν) (ht : t ^ 4 ≤ ν) :
    |(1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) -
      (1 + (t ^ 4 - 2 * t ^ 2) / (4 * ν)) * Real.exp (-(t ^ 2 / 2))| ≤
      17 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) * Real.exp (-(t ^ 2 / 2)) / ν ^ 2 := by
  have hν_pos : 0 < ν := by linarith
  set u : ℝ := t ^ 2 / ν
  have hlog := log_one_add_bounds (by positivity : 0 ≤ u)
  set A : ℝ := (t ^ 4 - 2 * t ^ 2) / (4 * ν)
  set E : ℝ := -((ν + 1) / 2) * Real.log (1 + u) - (-(t ^ 2 / 2) + A)
  set B : ℝ := A + E
  have hE_eq : E =
      t ^ 4 / (4 * ν ^ 2) - ((ν + 1) / 2) * (Real.log (1 + u) - (u - u ^ 2 / 2)) := by
    simp only [E, A, u]; field_simp [hν_pos.ne']; ring
  have hE_abs : |E| ≤ (t ^ 4 + t ^ 6) / (2 * ν ^ 2) := by
    rw [hE_eq]
    have hrem_nn : 0 ≤ Real.log (1 + u) - (u - u ^ 2 / 2) := by linarith [hlog.1]
    have hterm2 : ((ν + 1) / 2) * (Real.log (1 + u) - (u - u ^ 2 / 2)) ≤ t ^ 6 / (3 * ν ^ 2) := by
      have h1 : ((ν + 1) / 2) * (Real.log (1 + u) - (u - u ^ 2 / 2)) ≤ ν * (u ^ 3 / 3) := by
        nlinarith [hlog.2]
      have h2 : ν * (u ^ 3 / 3) = t ^ 6 / (3 * ν ^ 2) := by
        simp only [u]; field_simp [hν_pos.ne']
      linarith
    have hterm2_nn : 0 ≤ ((ν + 1) / 2) * (Real.log (1 + u) - (u - u ^ 2 / 2)) := by positivity
    rw [abs_le]
    have : t ^ 6 / (3 * ν ^ 2) ≤ t ^ 6 / (2 * ν ^ 2) := by gcongr; norm_num
    have : t ^ 4 / (4 * ν ^ 2) ≤ t ^ 4 / (2 * ν ^ 2) := by gcongr; norm_num
    have heq : (t ^ 4 + t ^ 6) / (2 * ν ^ 2) = t ^ 4 / (2 * ν ^ 2) + t ^ 6 / (2 * ν ^ 2) := by ring
    constructor <;> linarith [show 0 ≤ t ^ 4 / (4 * ν ^ 2) by positivity,
      show 0 ≤ t ^ 4 / (2 * ν ^ 2) by positivity, show 0 ≤ t ^ 6 / (2 * ν ^ 2) by positivity]
  have ht2_le : t ^ 2 ≤ ν := by nlinarith [sq_nonneg (t ^ 2), sq_nonneg t]
  have ht6_le : t ^ 6 ≤ ν ^ 2 := by
    have : t ^ 6 = t ^ 4 * t ^ 2 := by ring
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have hE_le_one : |E| ≤ 1 := by
    calc |E| ≤ (t ^ 4 + t ^ 6) / (2 * ν ^ 2) := hE_abs
      _ ≤ (2 * ν ^ 2) / (2 * ν ^ 2) := by gcongr; nlinarith
      _ = 1 := div_self (by positivity)
  have hA_le_one : |A| ≤ 1 := by
    simp only [A]; rw [abs_div, abs_of_pos (by positivity : 0 < 4 * ν), div_le_one (by positivity)]
    have hnum : |t ^ 4 - 2 * t ^ 2| ≤ t ^ 4 + 2 * t ^ 2 := by
      calc |t ^ 4 - 2 * t ^ 2| ≤ |t ^ 4| + |2 * t ^ 2| := abs_sub _ _
        _ = t ^ 4 + 2 * t ^ 2 := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    nlinarith
  have hexpB : |Real.exp B - (1 + A)| ≤ 17 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) / ν ^ 2 := by
    have h1 := abs_exp_sub_one_sub_le (by linarith [abs_add_le A E] : |B| ≤ 2)
    have hB2 : B ^ 2 ≤ 2 * A ^ 2 + 2 * E ^ 2 := by simp only [B]; nlinarith [sq_nonneg (A - E)]
    have hA2 : 16 * A ^ 2 ≤ (2 * t ^ 8 + 8 * t ^ 4) / ν ^ 2 := by
      rw [show 16 * A ^ 2 = (t ^ 4 - 2 * t ^ 2) ^ 2 / ν ^ 2 by
        simp only [A]; field_simp [hν_pos.ne']; ring]
      gcongr; nlinarith [sq_nonneg (t ^ 4 + 2 * t ^ 2)]
    have hE2 : 16 * E ^ 2 ≤ (8 * t ^ 4 + 8 * t ^ 6) / ν ^ 2 := by
      have hsq_le : E ^ 2 ≤ |E| := by
        calc E ^ 2 = |E| ^ 2 := (sq_abs E).symm
          _ = |E| * |E| := sq |E|
          _ ≤ 1 * |E| := mul_le_mul_of_nonneg_right hE_le_one (abs_nonneg E)
          _ = |E| := one_mul _
      linarith [show 16 * ((t ^ 4 + t ^ 6) / (2 * ν ^ 2)) = (8 * t ^ 4 + 8 * t ^ 6) / ν ^ 2 by ring]
    have htri : |Real.exp B - (1 + A)| ≤ |Real.exp B - (1 + B)| + |E| := by
      rw [show Real.exp B - (1 + A) = (Real.exp B - (1 + B)) + E by simp only [B]; ring]
      exact abs_add_le _ _
    have hmul : ((2 * t ^ 8 + 8 * t ^ 4) / ν ^ 2 + (8 * t ^ 4 + 8 * t ^ 6) / ν ^ 2 +
        (t ^ 4 + t ^ 6) / (2 * ν ^ 2)) * (2 * ν ^ 2) ≤
        (17 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) / ν ^ 2) * (2 * ν ^ 2) := by
      have hl : ((2 * t ^ 8 + 8 * t ^ 4) / ν ^ 2 + (8 * t ^ 4 + 8 * t ^ 6) / ν ^ 2 +
          (t ^ 4 + t ^ 6) / (2 * ν ^ 2)) * (2 * ν ^ 2) =
          33 * t ^ 4 + 17 * t ^ 6 + 4 * t ^ 8 := by field_simp [hν_pos.ne']; ring
      have hr : (17 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) / ν ^ 2) * (2 * ν ^ 2) =
          34 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) := by field_simp [hν_pos.ne']; ring
      rw [hl, hr]
      nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t ^ 3), sq_nonneg (t ^ 4)]
    have h17 := le_of_mul_le_mul_right hmul (by positivity : 0 < 2 * ν ^ 2)
    linarith
  have hk_eq : (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) = Real.exp B * Real.exp (-(t ^ 2 / 2)) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]; congr 1; simp only [B, E, u]; ring
  rw [hk_eq, ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |Real.exp B - (1 + (t ^ 4 - 2 * t ^ 2) / (4 * ν))| * Real.exp (-(t ^ 2 / 2)) ≤
        (17 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) / ν ^ 2) * Real.exp (-(t ^ 2 / 2)) := by gcongr
    _ = 17 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) * Real.exp (-(t ^ 2 / 2)) / ν ^ 2 := by ring

end ScalarBounds

/-! ### 3. Normalizing constant and kernel asymptotic -/

section KernelAsymptotic

/-- The unnormalized Student's `t` kernel `t ↦ (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2))` is Lebesgue
integrable on `ℝ` for every `0 < ν`. -/
theorem integrable_studentTKernel {ν : ℝ} (hν : 0 < ν) :
    Integrable (fun t : ℝ ↦ (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2))) :=
  TauCeti.integrable_one_add_sq_div_rpow hν (by linarith : (1 : ℝ) / 2 < (ν + 1) / 2)

/-- The integral of the unnormalized Student's `t` kernel is strictly positive for `0 < ν`. -/
theorem integral_studentTKernel_pos {ν : ℝ} (hν : 0 < ν) :
    0 < ∫ t : ℝ, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) := by
  have h1 : ∫ t : ℝ, studentTPDFReal ν t = 1 := integral_studentTPDFReal hν
  have h2 : ∫ t : ℝ, studentTPDFReal ν t =
      (Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2))) *
        ∫ t : ℝ, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) := by
    simp_rw [studentTPDFReal_of_pos hν]; exact integral_const_mul _ _
  have hc := studentT_const_pos hν; nlinarith

/-- The Student's `t` normalizing constant equals the reciprocal of the kernel integral. -/
theorem inv_integral_studentTKernel_eq {ν : ℝ} (hν : 0 < ν) :
    (∫ t : ℝ, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)))⁻¹ =
      Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2)) := by
  have h1 : ∫ t : ℝ, studentTPDFReal ν t = 1 := integral_studentTPDFReal hν
  have h2 : ∫ t : ℝ, studentTPDFReal ν t =
      (Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2))) *
        ∫ t : ℝ, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) := by
    simp_rw [studentTPDFReal_of_pos hν]; exact integral_const_mul _ _
  exact inv_eq_of_mul_eq_one_right (by linarith)

/-- Representation of the Student's `t` probability density function through the reciprocal
integral of its unnormalized kernel. -/
theorem studentT_kernel_norm_const {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    studentTPDFReal ν x =
      (∫ t : ℝ, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)))⁻¹ *
        (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) := by
  rw [studentTPDFReal_of_pos hν, inv_integral_studentTKernel_eq hν]

private theorem integrable_pow_mul_gaussianPDFReal (n : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ (2 * n) * gaussianPDFReal 0 1 t) := by
  have h := TauCeti.integrable_pow_gaussianReal 0 1 (2 * n)
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero] at h
  exact h.congr (ae_of_all _ fun t ↦ by simp only [smul_eq_mul]; ring)

private theorem integrable_sq_mul_gaussianPDFReal :
    Integrable (fun t : ℝ ↦ t ^ 2 * gaussianPDFReal 0 1 t) := by
  simpa using integrable_pow_mul_gaussianPDFReal 1

private theorem integrable_pow4_mul_gaussianPDFReal :
    Integrable (fun t : ℝ ↦ t ^ 4 * gaussianPDFReal 0 1 t) := by
  simpa [show 2 * 2 = 4 by norm_num] using integrable_pow_mul_gaussianPDFReal 2

private theorem integral_pow_mul_gaussianPDFReal (n : ℕ) :
    ∫ t : ℝ, t ^ (2 * n) * gaussianPDFReal 0 1 t = ((2 * n - 1).doubleFactorial : ℝ) := by
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 n
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
  simp only [toReal_gaussianPDF, smul_eq_mul, sub_zero, NNReal.coe_one, one_pow, one_mul] at h
  calc ∫ t : ℝ, t ^ (2 * n) * gaussianPDFReal 0 1 t =
        ∫ t : ℝ, gaussianPDFReal 0 1 t * t ^ (2 * n) := by congr 1; funext t; ring
    _ = ((2 * n - 1).doubleFactorial : ℝ) := h

private theorem integrable_pow_mul_exp_neg_half_sq (n : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ (2 * n) * Real.exp (-(t ^ 2 / 2))) := by
  have hsqrt : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ((integrable_pow_mul_gaussianPDFReal n).const_mul (Real.sqrt (2 * π))).congr
    (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [TauCeti.Probability.gaussianPDFReal_zero_one t]; field_simp [hsqrt]

private theorem integrable_exp_neg_half_sq :
    Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) := by
  simpa using integrable_pow_mul_exp_neg_half_sq 0

private theorem integrable_sq_mul_exp_neg_half_sq :
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-(t ^ 2 / 2))) := by
  simpa using integrable_pow_mul_exp_neg_half_sq 1

private theorem integrable_pow4_mul_exp_neg_half_sq :
    Integrable (fun t : ℝ ↦ t ^ 4 * Real.exp (-(t ^ 2 / 2))) := by
  simpa [show 2 * 2 = 4 by norm_num] using integrable_pow_mul_exp_neg_half_sq 2

private theorem integral_pow_mul_exp_neg_half_sq (n : ℕ) :
    ∫ t : ℝ, t ^ (2 * n) * Real.exp (-(t ^ 2 / 2)) =
      Real.sqrt (2 * π) * ((2 * n - 1).doubleFactorial : ℝ) := by
  have hsqrt : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have heq : (fun t : ℝ ↦ t ^ (2 * n) * Real.exp (-(t ^ 2 / 2))) =
      fun t : ℝ ↦ Real.sqrt (2 * π) * (t ^ (2 * n) * gaussianPDFReal 0 1 t) := by
    funext t; rw [TauCeti.Probability.gaussianPDFReal_zero_one t]; field_simp [hsqrt]
  rw [heq, integral_const_mul, integral_pow_mul_gaussianPDFReal]

private theorem integrable_pow_mul_exp_neg_quarter_sq (n : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ (2 * n) * Real.exp (-(t ^ 2 / 4))) := by
  have h0 : Integrable (fun y : ℝ ↦ (Real.sqrt 2 * y) ^ (2 * n) * Real.exp (-(y ^ 2 / 2))) :=
    ((integrable_pow_mul_exp_neg_half_sq n).const_mul ((Real.sqrt 2) ^ (2 * n))).congr
      (ae_of_all _ fun y ↦ by dsimp only; rw [mul_pow (Real.sqrt 2) y (2 * n)]; ring)
  have hs2 : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne'
  refine ((integrable_comp_mul_left_iff
    (fun y : ℝ ↦ (Real.sqrt 2 * y) ^ (2 * n) * Real.exp (-(y ^ 2 / 2))) hs2).mpr h0).congr
    (ae_of_all _ fun t ↦ ?_)
  have hmul : Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * t) = t := by
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', one_mul]
  have hsq : ((Real.sqrt 2)⁻¹ * t) ^ 2 / 2 = t ^ 2 / 4 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt two_pos.le]; ring
  simp only [hmul, hsq]

private theorem integrable_studentTApprox (ν : ℝ) :
    Integrable (fun t : ℝ ↦ (1 + (t ^ 4 - 2 * t ^ 2) / (4 * ν)) * Real.exp (-(t ^ 2 / 2))) :=
  (integrable_exp_neg_half_sq.add
    ((integrable_pow4_mul_exp_neg_half_sq.sub
      (integrable_sq_mul_exp_neg_half_sq.const_mul 2)).const_mul (1 / (4 * ν)))).congr
    (ae_of_all _ fun t ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)

private theorem integral_studentTApprox_eq (ν : ℝ) :
    ∫ t : ℝ, (1 + (t ^ 4 - 2 * t ^ 2) / (4 * ν)) * Real.exp (-(t ^ 2 / 2)) =
      Real.sqrt (2 * π) * (1 + 1 / (4 * ν)) := by
  have i0 : ∫ t : ℝ, Real.exp (-(t ^ 2 / 2)) = Real.sqrt (2 * π) := by
    simpa [Nat.doubleFactorial] using integral_pow_mul_exp_neg_half_sq 0
  have i1 : ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2 / 2)) = Real.sqrt (2 * π) := by
    simpa [Nat.doubleFactorial] using integral_pow_mul_exp_neg_half_sq 1
  have i2 : ∫ t : ℝ, t ^ 4 * Real.exp (-(t ^ 2 / 2)) = Real.sqrt (2 * π) * 3 := by
    have := integral_pow_mul_exp_neg_half_sq 2
    simp only [show 2 * 2 = 4 by norm_num] at this
    rw [this]; norm_num [Nat.doubleFactorial]
  calc ∫ t : ℝ, (1 + (t ^ 4 - 2 * t ^ 2) / (4 * ν)) * Real.exp (-(t ^ 2 / 2)) =
        ∫ t : ℝ, (Real.exp (-(t ^ 2 / 2)) +
          ((1 / (4 * ν)) * (t ^ 4 * Real.exp (-(t ^ 2 / 2))) -
            (2 / (4 * ν)) * (t ^ 2 * Real.exp (-(t ^ 2 / 2))))) := by
        congr 1; funext t; ring
    _ = (∫ t : ℝ, Real.exp (-(t ^ 2 / 2))) +
          ∫ t : ℝ, ((1 / (4 * ν)) * (t ^ 4 * Real.exp (-(t ^ 2 / 2))) -
            (2 / (4 * ν)) * (t ^ 2 * Real.exp (-(t ^ 2 / 2)))) :=
        integral_add integrable_exp_neg_half_sq
          ((integrable_pow4_mul_exp_neg_half_sq.const_mul (1 / (4 * ν))).sub
            (integrable_sq_mul_exp_neg_half_sq.const_mul (2 / (4 * ν))))
    _ = (∫ t : ℝ, Real.exp (-(t ^ 2 / 2))) +
          ((1 / (4 * ν)) * (∫ t : ℝ, t ^ 4 * Real.exp (-(t ^ 2 / 2))) -
            (2 / (4 * ν)) * (∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2 / 2)))) := by
        rw [integral_sub (integrable_pow4_mul_exp_neg_half_sq.const_mul _)
          (integrable_sq_mul_exp_neg_half_sq.const_mul _), integral_const_mul, integral_const_mul]
    _ = Real.sqrt (2 * π) * (1 + 1 / (4 * ν)) := by rw [i0, i1, i2]; ring

private theorem integral_abs_studentTKernel_sub_approx_le :
    ∃ C > 0, ∀ ν : ℝ, 1 ≤ ν →
      ∫ t : ℝ, |(1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) -
        (1 + (t ^ 4 - 2 * t ^ 2) / (4 * ν)) * Real.exp (-(t ^ 2 / 2))| ≤ C / ν ^ 2 := by
  let P : ℝ → ℝ := fun t ↦ 17 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) * Real.exp (-(t ^ 2 / 2))
  let Q : ℝ → ℝ := fun t ↦ t ^ 8 * Real.exp (-(t ^ 2 / 4))
  let G : ℝ → ℝ := fun t ↦ t ^ 8 * (1 + t ^ 4 + 2 * t ^ 2) * Real.exp (-(t ^ 2 / 2))
  have hP_int : Integrable P := by
    have h3 : Integrable (fun t : ℝ ↦ t ^ 6 * Real.exp (-(t ^ 2 / 2))) := by
      simpa [show 2 * 3 = 6 by norm_num] using integrable_pow_mul_exp_neg_half_sq 3
    have h4 : Integrable (fun t : ℝ ↦ t ^ 8 * Real.exp (-(t ^ 2 / 2))) := by
      simpa [show 2 * 4 = 8 by norm_num] using integrable_pow_mul_exp_neg_half_sq 4
    exact ((((integrable_exp_neg_half_sq.add integrable_sq_mul_exp_neg_half_sq).add
      integrable_pow4_mul_exp_neg_half_sq).add h3).add h4).const_mul 17 |>.congr
      (ae_of_all _ fun t ↦ by simp only [P, Pi.add_apply]; ring)
  have hQ_int : Integrable Q := by
    simpa only [Q, show 2 * 4 = 8 by norm_num] using integrable_pow_mul_exp_neg_quarter_sq 4
  have hG_int : Integrable G := by
    have h4 : Integrable (fun t : ℝ ↦ t ^ 8 * Real.exp (-(t ^ 2 / 2))) := by
      simpa [show 2 * 4 = 8 by norm_num] using integrable_pow_mul_exp_neg_half_sq 4
    have h5 : Integrable (fun t : ℝ ↦ t ^ 10 * Real.exp (-(t ^ 2 / 2))) := by
      simpa [show 2 * 5 = 10 by norm_num] using integrable_pow_mul_exp_neg_half_sq 5
    have h6 : Integrable (fun t : ℝ ↦ t ^ 12 * Real.exp (-(t ^ 2 / 2))) := by
      simpa [show 2 * 6 = 12 by norm_num] using integrable_pow_mul_exp_neg_half_sq 6
    exact ((h4.add h6).add (h5.const_mul 2)).congr
      (ae_of_all _ fun t ↦ by simp only [G, Pi.add_apply]; ring)
  refine ⟨(∫ t, P t) + (∫ t, Q t) + 32 * π + (∫ t, G t) + 1, by
    have : 0 ≤ ∫ t, P t := integral_nonneg fun t ↦ by simp only [P]; positivity
    have : 0 ≤ ∫ t, Q t := integral_nonneg fun t ↦ by simp only [Q]; positivity
    have : 0 ≤ ∫ t, G t := integral_nonneg fun t ↦ by simp only [G]; positivity
    positivity, fun ν hν ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith
  let D : ℝ → ℝ := fun t ↦ (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) -
    (1 + (t ^ 4 - 2 * t ^ 2) / (4 * ν)) * Real.exp (-(t ^ 2 / 2))
  have hD_int : Integrable (fun t ↦ |D t|) :=
    ((integrable_studentTKernel hν_pos).sub (integrable_studentTApprox ν)).norm
  let S1 : Set ℝ := {t : ℝ | t ^ 4 ≤ ν}
  let S2 : Set ℝ := {t : ℝ | ν < t ^ 4 ∧ t ^ 2 ≤ ν}
  let S3 : Set ℝ := {t : ℝ | ν < t ^ 2}
  have hS1_meas : MeasurableSet S1 := measurableSet_le (measurable_id.pow_const 4) measurable_const
  have hS2_meas : MeasurableSet S2 :=
    (measurableSet_lt measurable_const (measurable_id.pow_const 4)).inter
      (measurableSet_le (measurable_id.pow_const 2) measurable_const)
  have hS3_meas : MeasurableSet S3 := measurableSet_lt measurable_const (measurable_id.pow_const 2)
  have hunion : S1 ∪ (S2 ∪ S3) = univ := by
    ext t; simp only [S1, S2, S3, mem_union, mem_univ, iff_true]
    by_cases h1 : t ^ 4 ≤ ν
    · exact Or.inl h1
    · by_cases h2 : t ^ 2 ≤ ν
      · exact Or.inr (Or.inl ⟨not_le.mp h1, h2⟩)
      · exact Or.inr (Or.inr (not_le.mp h2))
  have hdisj1 : Disjoint S1 (S2 ∪ S3) := Set.disjoint_left.mpr fun t ht1 ht23 ↦ by
    rcases ht23 with ht2 | ht3
    · linarith [show t ^ 4 ≤ ν from ht1, show ν < t ^ 4 from ht2.1]
    · have : t ^ 4 ≤ ν := ht1
      have : ν < t ^ 2 := ht3
      nlinarith [sq_nonneg t]
  have hdisj2 : Disjoint S2 S3 := Set.disjoint_left.mpr fun t ht2 ht3 ↦ by
    linarith [show t ^ 2 ≤ ν from ht2.2, show ν < t ^ 2 from ht3]
  have hsplit : ∫ t, |D t| = (∫ t in S1, |D t|) + ((∫ t in S2, |D t|) + (∫ t in S3, |D t|)) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj1 (hS2_meas.union hS3_meas) hD_int.integrableOn hD_int.integrableOn,
      setIntegral_union hdisj2 hS3_meas hD_int.integrableOn hD_int.integrableOn]
  have hI1 : ∫ t in S1, |D t| ≤ (∫ t, P t) / ν ^ 2 := by
    rw [← integral_div]
    exact (setIntegral_mono_on hD_int.integrableOn (hP_int.div_const _).integrableOn hS1_meas
      fun t ht ↦ abs_studentTKernel_sub_approx_le hν ht).trans
      (setIntegral_le_integral (hP_int.div_const _)
        (ae_of_all _ fun t ↦ by simp only [P]; positivity))
  have hI2_K : ∫ t in S2, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) ≤ (∫ t, Q t) / ν ^ 2 := by
    rw [← integral_div]
    refine (setIntegral_mono_on (integrable_studentTKernel hν_pos).integrableOn
      (hQ_int.div_const _).integrableOn hS2_meas fun t ht ↦ ?_).trans
      (setIntegral_le_integral (hQ_int.div_const _)
        (ae_of_all _ fun t ↦ by simp only [Q]; positivity))
    have hlog := (log_one_add_bounds (by positivity : 0 ≤ t ^ 2 / ν)).1
    have hK_le : (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) ≤ Real.exp (-(t ^ 2 / 4)) := by
      rw [Real.rpow_def_of_pos (by positivity)]; apply Real.exp_le_exp.mpr
      have hle1 : t ^ 2 / ν ≤ 1 := (div_le_one hν_pos).mpr ht.2
      have h1 : (t ^ 2 / ν - (t ^ 2 / ν) ^ 2 / 2) * ((ν + 1) / 2) ≤
          Real.log (1 + t ^ 2 / ν) * ((ν + 1) / 2) := mul_le_mul_of_nonneg_right hlog (by linarith)
      have h2 : t ^ 2 / 4 ≤ (t ^ 2 / ν - (t ^ 2 / ν) ^ 2 / 2) * ((ν + 1) / 2) := by
        have hsq : (t ^ 2 / ν) ^ 2 ≤ t ^ 2 / ν := by nlinarith [show 0 ≤ t ^ 2 / ν by positivity]
        have hhalf : (t ^ 2 / ν) / 2 ≤ t ^ 2 / ν - (t ^ 2 / ν) ^ 2 / 2 := by linarith
        have hge1 : 1 ≤ (ν + 1) / ν := (one_le_div hν_pos).mpr (by linarith)
        calc t ^ 2 / 4 = (t ^ 2 / 2) * 1 / 2 := by ring
          _ ≤ (t ^ 2 / 2) * ((ν + 1) / ν) / 2 := by gcongr
          _ = ((t ^ 2 / ν) / 2) * ((ν + 1) / 2) := by ring
          _ ≤ (t ^ 2 / ν - (t ^ 2 / ν) ^ 2 / 2) * ((ν + 1) / 2) :=
              mul_le_mul_of_nonneg_right hhalf (by linarith)
      linarith
    have h1 : 1 ≤ t ^ 8 / ν ^ 2 := by
      rw [one_le_div (by positivity)]; have : ν < t ^ 4 := ht.1; nlinarith [sq_nonneg (t ^ 4)]
    calc (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) ≤ Real.exp (-(t ^ 2 / 4)) := hK_le
      _ ≤ (t ^ 8 / ν ^ 2) * Real.exp (-(t ^ 2 / 4)) := le_mul_of_one_le_left (Real.exp_pos _).le h1
      _ = Q t / ν ^ 2 := by simp only [Q]; ring
  have hI3_K : ∫ t in S3, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) ≤ 32 * π / ν ^ 2 := by
    have hcauchy_int :=
      TauCeti.integrable_one_add_sq_div_rpow hν_pos (by norm_num : (1 : ℝ) / 2 < 1)
    have hcauchy_val : ∫ t : ℝ, (1 + t ^ 2 / ν) ^ (-(1 : ℝ)) = Real.sqrt ν * π := by
      rw [TauCeti.integral_one_add_sq_div_rpow hν_pos (by norm_num), ProbabilityTheory.beta]
      norm_num; rw [Real.Gamma_one_half_eq]
      field_simp [(Real.sqrt_pos.mpr hν_pos).ne']
      exact Or.inl (Real.sq_sqrt Real.pi_pos.le)
    have hI3_mono : ∫ t in S3, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) ≤
        ∫ t in S3, (2 : ℝ) ^ (-((ν - 1) / 2)) * (1 + t ^ 2 / ν) ^ (-(1 : ℝ)) := by
      refine setIntegral_mono_on (integrable_studentTKernel hν_pos).integrableOn
        (hcauchy_int.const_mul _).integrableOn hS3_meas fun t ht ↦ ?_
      have hgt2 : 2 ≤ 1 + t ^ 2 / ν := by linarith [(one_lt_div hν_pos).mpr ht]
      have hbase_pos : 0 < 1 + t ^ 2 / ν := by positivity
      rw [show -((ν + 1) / 2) = -((ν - 1) / 2) + -(1 : ℝ) by ring, Real.rpow_add hbase_pos]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hbase_pos.le _)
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hbase_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _)
        (Real.rpow_le_rpow (by norm_num) hgt2 (by linarith))
    calc ∫ t in S3, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) ≤
          ∫ t in S3, (2 : ℝ) ^ (-((ν - 1) / 2)) * (1 + t ^ 2 / ν) ^ (-(1 : ℝ)) := hI3_mono
      _ ≤ ∫ t, (2 : ℝ) ^ (-((ν - 1) / 2)) * (1 + t ^ 2 / ν) ^ (-(1 : ℝ)) :=
        setIntegral_le_integral (hcauchy_int.const_mul _)
          (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Real.rpow_nonneg (by positivity) _))
      _ = Real.pi * Real.sqrt ν * (2 : ℝ) ^ (-((ν - 1) / 2)) := by
        rw [integral_const_mul, hcauchy_val]; ring
      _ ≤ 32 * π / ν ^ 2 := sqrt_mul_two_rpow_neg_le hν
  have hS23_G : ∫ t in S2 ∪ S3,
      |(1 + (t ^ 4 - 2 * t ^ 2) / (4 * ν)) * Real.exp (-(t ^ 2 / 2))| ≤ (∫ t, G t) / ν ^ 2 := by
    rw [← integral_div]
    refine (setIntegral_mono_on (integrable_studentTApprox ν).norm.integrableOn
      (hG_int.div_const _).integrableOn (hS2_meas.union hS3_meas) fun t ht ↦ ?_).trans
      (setIntegral_le_integral (hG_int.div_const _)
        (ae_of_all _ fun t ↦ by simp only [G]; positivity))
    have ht4 : ν < t ^ 4 := ht.elim (fun h ↦ h.1) fun h ↦ by
      have : ν < t ^ 2 := h
      nlinarith [sq_nonneg t]
    have h1 : 1 ≤ t ^ 8 / ν ^ 2 := by rw [one_le_div (by positivity)]; nlinarith [sq_nonneg (t ^ 4)]
    have hcoef : |1 + (t ^ 4 - 2 * t ^ 2) / (4 * ν)| ≤ 1 + t ^ 4 + 2 * t ^ 2 := by
      have : |(t ^ 4 - 2 * t ^ 2) / (4 * ν)| ≤ t ^ 4 + 2 * t ^ 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 4 * ν)]
        have : |t ^ 4 - 2 * t ^ 2| ≤ t ^ 4 + 2 * t ^ 2 := by
          calc |t ^ 4 - 2 * t ^ 2| ≤ |t ^ 4| + |2 * t ^ 2| := abs_sub _ _
            _ = t ^ 4 + 2 * t ^ 2 := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact (div_le_self (abs_nonneg _) (by linarith)).trans this
      linarith [abs_add_le (1 : ℝ) ((t ^ 4 - 2 * t ^ 2) / (4 * ν)), (abs_one : |(1 : ℝ)| = 1)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |1 + (t ^ 4 - 2 * t ^ 2) / (4 * ν)| * Real.exp (-(t ^ 2 / 2)) ≤
          (1 + t ^ 4 + 2 * t ^ 2) * Real.exp (-(t ^ 2 / 2)) := by gcongr
      _ ≤ (t ^ 8 / ν ^ 2) * ((1 + t ^ 4 + 2 * t ^ 2) * Real.exp (-(t ^ 2 / 2))) :=
        le_mul_of_one_le_left (by positivity) h1
      _ = G t / ν ^ 2 := by simp only [G]; ring
  have hI23 : (∫ t in S2, |D t|) + (∫ t in S3, |D t|) ≤
      ((∫ t, Q t) + 32 * π + (∫ t, G t)) / ν ^ 2 := by
    have hle_set (S : Set ℝ) (hS : MeasurableSet S) : ∫ t in S, |D t| ≤
        (∫ t in S, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2))) +
          (∫ t in S, |(1 + (t ^ 4 - 2 * t ^ 2) / (4 * ν)) * Real.exp (-(t ^ 2 / 2))|) := by
      have hadd := integral_add (μ := volume.restrict S)
        (integrable_studentTKernel hν_pos).integrableOn
        (integrable_studentTApprox ν).norm.integrableOn
      simp only [Real.norm_eq_abs] at hadd
      rw [← hadd]
      refine setIntegral_mono_on hD_int.integrableOn
        ((integrable_studentTKernel hν_pos).add (integrable_studentTApprox ν).norm).integrableOn hS
        fun t _ ↦ ?_
      have habs := abs_sub ((1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)))
        ((1 + (t ^ 4 - 2 * t ^ 2) / (4 * ν)) * Real.exp (-(t ^ 2 / 2)))
      rwa [abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + t ^ 2 / ν) _)] at habs
    have hG_split := (setIntegral_union hdisj2 hS3_meas
      (integrable_studentTApprox ν).norm.integrableOn
      (integrable_studentTApprox ν).norm.integrableOn).symm
    simp only [Real.norm_eq_abs] at hG_split
    have hS2_le := hle_set S2 hS2_meas; have hS3_le := hle_set S3 hS3_meas
    linarith [show ((∫ t, Q t) + 32 * π + (∫ t, G t)) / ν ^ 2 =
      (∫ t, Q t) / ν ^ 2 + 32 * π / ν ^ 2 + (∫ t, G t) / ν ^ 2 by ring]
  rw [hsplit]
  calc (∫ t in S1, |D t|) + ((∫ t in S2, |D t|) + (∫ t in S3, |D t|)) ≤
        (∫ t, P t) / ν ^ 2 + ((∫ t, Q t) + 32 * π + (∫ t, G t)) / ν ^ 2 := by linarith
    _ ≤ ((∫ t, P t) + (∫ t, Q t) + 32 * π + (∫ t, G t) + 1) / ν ^ 2 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg ν)

/-- **Asymptotic expansion of the Student's `t` normalizing integral**: for `ν ≥ 1`,
`(∫ t, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2))) = √(2 * π) * (1 + 1 / (4 * ν)) + O(ν⁻²)`. -/
theorem abs_integral_studentTKernel_sub_le :
    ∃ C > 0, ∀ ν : ℝ, 1 ≤ ν →
      |(∫ t : ℝ, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2))) -
        Real.sqrt (2 * Real.pi) * (1 + 1 / (4 * ν))| ≤ C / ν ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := integral_abs_studentTKernel_sub_approx_le
  refine ⟨C, hC, fun ν hν ↦ ?_⟩
  have hsub := integral_sub (integrable_studentTKernel (by linarith)) (integrable_studentTApprox ν)
  rw [← integral_studentTApprox_eq ν]
  exact (le_of_eq (congrArg abs hsub.symm)).trans (abs_integral_le_integral_abs.trans (hbound ν hν))

end KernelAsymptotic

/-! ### 4. Uniform cumulative distribution function asymptotic -/

section CdfAsymptotic

private theorem inv_integral_studentTKernel_bounds :
    ∃ cMin cMax cInv : ℝ, 0 < cMin ∧ 0 < cMax ∧ 0 < cInv ∧ ∀ ν : ℝ, 1 ≤ ν →
      cMin ≤ (∫ t : ℝ, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)))⁻¹ ∧
      (∫ t : ℝ, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)))⁻¹ ≤ cMax ∧
      |(∫ t : ℝ, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)))⁻¹ -
        (Real.sqrt (2 * π))⁻¹ * (1 - 1 / (4 * ν))| ≤ cInv / ν ^ 2 := by
  obtain ⟨C0, hC0, hI⟩ := abs_integral_studentTKernel_sub_le
  set s2pi : ℝ := Real.sqrt (2 * π)
  have hs2pi_pos : 0 < s2pi := Real.sqrt_pos.mpr (by positivity)
  set nu0 : ℝ := 1 + 2 * C0 / s2pi
  have hnu0_ge : 1 ≤ nu0 := by simp only [nu0]; linarith [show 0 < 2 * C0 / s2pi by positivity]
  set i0 : ℝ := ∫ t : ℝ, (1 + t ^ 2) ^ (-((nu0 + 1) / 2))
  have hi0_pos : 0 < i0 := by
    dsimp only [i0]; rw [TauCeti.integral_one_add_sq_rpow (s := (nu0 + 1) / 2) (by linarith)]
    exact ProbabilityTheory.beta_pos (by norm_num) (by linarith)
  set iMin : ℝ := min (s2pi / 2) i0
  have hiMin_pos : 0 < iMin := lt_min (by positivity) hi0_pos
  set iMax : ℝ := 5 / 4 * s2pi + C0
  set cInv : ℝ := (s2pi / 16 + C0) / (s2pi * iMin)
  refine ⟨iMax⁻¹, iMin⁻¹, cInv, inv_pos.mpr (by positivity), inv_pos.mpr hiMin_pos,
    by positivity, fun ν hν ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith
  set Iν : ℝ := ∫ t : ℝ, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2))
  have hI_pos : 0 < Iν := integral_studentTKernel_pos hν_pos
  have hdiff : |Iν - s2pi * (1 + 1 / (4 * ν))| ≤ C0 / ν ^ 2 := hI ν hν
  have hI_upper : Iν ≤ iMax := by
    have h2 : 1 / (4 * ν) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h3 : C0 / ν ^ 2 ≤ C0 := div_le_self hC0.le (by nlinarith)
    simp only [iMax]; nlinarith [(abs_le.mp hdiff).2]
  have hI_lower : iMin ≤ Iν := by
    rcases le_or_gt nu0 ν with hge | hlt
    · have hsmall : C0 / ν ^ 2 ≤ s2pi / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hnu0_prod : 2 * C0 ≤ s2pi * nu0 := by
          simp only [nu0]
          have : s2pi * (1 + 2 * C0 / s2pi) = s2pi + 2 * C0 := by field_simp [hs2pi_pos.ne']
          linarith
        have hnu0_sq : nu0 ≤ ν ^ 2 := by nlinarith
        nlinarith
      have : 0 ≤ 1 / (4 * ν) := by positivity
      calc iMin ≤ s2pi / 2 := min_le_left _ _
        _ ≤ s2pi * (1 + 1 / (4 * ν)) - C0 / ν ^ 2 := by nlinarith
        _ ≤ Iν := by linarith [(abs_le.mp hdiff).1]
    · refine (min_le_right _ _).trans (integral_mono
        (TauCeti.integrable_one_add_sq_rpow (by linarith : (1 : ℝ) / 2 < (nu0 + 1) / 2))
        (integrable_studentTKernel hν_pos) fun t ↦ ?_)
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
      calc (1 + t ^ 2 / ν) ^ ((ν + 1) / 2) ≤ (1 + t ^ 2) ^ ((ν + 1) / 2) :=
            Real.rpow_le_rpow (by positivity) (by linarith [div_le_self ht2 hν]) (by linarith)
        _ ≤ (1 + t ^ 2) ^ ((nu0 + 1) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + t ^ 2) (by linarith)
  refine ⟨inv_anti₀ hI_pos hI_upper, inv_anti₀ hiMin_pos hI_lower, ?_⟩
  set Δ : ℝ := Iν - s2pi * (1 + 1 / (4 * ν))
  have hnum_eq : s2pi - Iν * (1 - 1 / (4 * ν)) = s2pi / (16 * ν ^ 2) - Δ * (1 - 1 / (4 * ν)) := by
    rw [show Iν = s2pi * (1 + 1 / (4 * ν)) + Δ by simp only [Δ]; ring]
    field_simp [hν_pos.ne']; ring
  rw [show Iν⁻¹ - s2pi⁻¹ * (1 - 1 / (4 * ν)) = (s2pi - Iν * (1 - 1 / (4 * ν))) / (s2pi * Iν) by
    field_simp [hI_pos.ne', hs2pi_pos.ne'], abs_div, abs_of_pos (mul_pos hs2pi_pos hI_pos), hnum_eq]
  have h1sub : |1 - 1 / (4 * ν)| ≤ 1 := by
    rw [abs_le]; have : 0 < 1 / (4 * ν) := by positivity
    have : 1 / (4 * ν) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    constructor <;> linarith
  have hnum_le : |s2pi / (16 * ν ^ 2) - Δ * (1 - 1 / (4 * ν))| ≤ (s2pi / 16 + C0) / ν ^ 2 := by
    calc |s2pi / (16 * ν ^ 2) - Δ * (1 - 1 / (4 * ν))| ≤
          |s2pi / (16 * ν ^ 2)| + |Δ * (1 - 1 / (4 * ν))| := abs_sub _ _
      _ = s2pi / (16 * ν ^ 2) + |Δ| * |1 - 1 / (4 * ν)| := by
          rw [abs_of_pos (by positivity), abs_mul]
      _ ≤ s2pi / (16 * ν ^ 2) + (C0 / ν ^ 2) * 1 := by gcongr
      _ = (s2pi / 16 + C0) / ν ^ 2 := by ring
  calc |s2pi / (16 * ν ^ 2) - Δ * (1 - 1 / (4 * ν))| / (s2pi * Iν) ≤
        ((s2pi / 16 + C0) / ν ^ 2) / (s2pi * iMin) := by gcongr
    _ = cInv / ν ^ 2 := by simp only [cInv]; ring

private theorem integral_abs_studentTPDFReal_sub_approx_le :
    ∃ C > 0, ∀ ν : ℝ, 1 ≤ ν →
      ∫ t : ℝ, |studentTPDFReal ν t -
        (1 + (t ^ 4 - 2 * t ^ 2 - 1) / (4 * ν)) * gaussianPDFReal 0 1 t| ≤ C / ν ^ 2 := by
  obtain ⟨cMin, _, cInv, hcMin, _, _, hinv⟩ := inv_integral_studentTKernel_bounds
  obtain ⟨CK, _, hK⟩ := integral_abs_studentTKernel_sub_approx_le
  set s2pi : ℝ := Real.sqrt (2 * π)
  have hs2pi_pos : 0 < s2pi := Real.sqrt_pos.mpr (by positivity)
  refine ⟨cInv / cMin + s2pi⁻¹ * CK + 5 / 16 + 1, by positivity, fun ν hν ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith
  obtain ⟨hcMin_le, _, hinv_le⟩ := hinv ν hν
  set Iν : ℝ := ∫ t : ℝ, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2))
  have hI_le : Iν ≤ cMin⁻¹ := (le_inv_comm₀ hcMin (integral_studentTKernel_pos hν_pos)).mp hcMin_le
  let K : ℝ → ℝ := fun t ↦ (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2))
  let A : ℝ → ℝ := fun t ↦ (1 + (t ^ 4 - 2 * t ^ 2) / (4 * ν)) * Real.exp (-(t ^ 2 / 2))
  let Φ1 : ℝ → ℝ := fun t ↦ (1 + (t ^ 4 - 2 * t ^ 2 - 1) / (4 * ν)) * gaussianPDFReal 0 1 t
  let B : ℝ → ℝ := fun t ↦ (t ^ 4 + 2 * t ^ 2) * gaussianPDFReal 0 1 t
  have hg0 : Integrable (fun t : ℝ ↦ gaussianPDFReal 0 1 t) := integrable_gaussianPDFReal 0 1
  have hΦ1_int : Integrable Φ1 :=
    (hg0.add (((integrable_pow4_mul_gaussianPDFReal.sub
      (integrable_sq_mul_gaussianPDFReal.const_mul 2)).sub hg0).const_mul (1 / (4 * ν)))).congr
      (ae_of_all _ fun t ↦ by simp only [Φ1, Pi.add_apply, Pi.sub_apply]; ring)
  have hB_int : Integrable B :=
    (integrable_pow4_mul_gaussianPDFReal.add
      (integrable_sq_mul_gaussianPDFReal.const_mul 2)).congr
      (ae_of_all _ fun t ↦ by simp only [B, Pi.add_apply]; ring)
  have hB_val : ∫ t : ℝ, B t = 5 := by
    have i1 : ∫ t : ℝ, t ^ 2 * gaussianPDFReal 0 1 t = 1 := by
      have := integral_pow_mul_gaussianPDFReal 1
      norm_num [Nat.doubleFactorial] at this; exact this
    have i2 : ∫ t : ℝ, t ^ 4 * gaussianPDFReal 0 1 t = 3 := by
      have := integral_pow_mul_gaussianPDFReal 2
      simp only [show 2 * 2 = 4 by norm_num] at this
      rw [this]; norm_num [Nat.doubleFactorial]
    calc ∫ t : ℝ, B t = ∫ t : ℝ, (t ^ 4 * gaussianPDFReal 0 1 t +
          2 * (t ^ 2 * gaussianPDFReal 0 1 t)) := by congr 1; funext t; simp only [B]; ring
      _ = (∫ t : ℝ, t ^ 4 * gaussianPDFReal 0 1 t) +
            2 * (∫ t : ℝ, t ^ 2 * gaussianPDFReal 0 1 t) := by
          convert integral_add integrable_pow4_mul_gaussianPDFReal
            (integrable_sq_mul_gaussianPDFReal.const_mul 2) using 1
          rw [integral_const_mul]
      _ = 5 := by rw [i1, i2]; norm_num
  have h1sub : |1 - 1 / (4 * ν)| ≤ 1 := by
    rw [abs_le]; have : 0 < 1 / (4 * ν) := by positivity
    have : 1 / (4 * ν) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    constructor <;> linarith
  have hpt : ∀ t : ℝ, |studentTPDFReal ν t - Φ1 t| ≤
      (cInv / ν ^ 2) * K t + s2pi⁻¹ * |K t - A t| + (1 / (16 * ν ^ 2)) * B t := by
    intro t
    set E1 : ℝ := (Iν⁻¹ - s2pi⁻¹ * (1 - 1 / (4 * ν))) * K t
    set E2 : ℝ := (s2pi⁻¹ * (1 - 1 / (4 * ν))) * (K t - A t)
    set E3 : ℝ := ((t ^ 4 - 2 * t ^ 2) / (16 * ν ^ 2)) * gaussianPDFReal 0 1 t
    rw [show studentTPDFReal ν t - Φ1 t = E1 + E2 - E3 by
      rw [studentT_kernel_norm_const hν_pos t]
      simp only [E1, E2, E3, Φ1, A, s2pi, TauCeti.Probability.gaussianPDFReal_zero_one t]; ring]
    have hK_nn : 0 ≤ K t := Real.rpow_nonneg (by positivity) _
    have hphi_nn : 0 ≤ gaussianPDFReal 0 1 t := gaussianPDFReal_nonneg 0 1 t
    have htri : |E1 + E2 - E3| ≤ |E1| + |E2| + |E3| :=
      (abs_sub (E1 + E2) E3).trans (add_le_add_left (abs_add_le E1 E2) |E3|)
    have ht1 : |E1| ≤ (cInv / ν ^ 2) * K t := by
      rw [abs_mul, abs_of_nonneg hK_nn]; exact mul_le_mul_of_nonneg_right hinv_le hK_nn
    have ht2 : |E2| ≤ s2pi⁻¹ * |K t - A t| := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs2pi_pos)]
      exact mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left h1sub (inv_pos.mpr hs2pi_pos).le) (abs_nonneg _)
    have ht3 : |E3| ≤ (1 / (16 * ν ^ 2)) * B t := by
      rw [abs_mul, abs_of_nonneg hphi_nn, abs_div, abs_of_pos (by positivity : 0 < 16 * ν ^ 2)]
      have hnum : |t ^ 4 - 2 * t ^ 2| ≤ t ^ 4 + 2 * t ^ 2 := by
        calc |t ^ 4 - 2 * t ^ 2| ≤ |t ^ 4| + |2 * t ^ 2| := abs_sub _ _
          _ = t ^ 4 + 2 * t ^ 2 := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      calc |t ^ 4 - 2 * t ^ 2| / (16 * ν ^ 2) * gaussianPDFReal 0 1 t ≤
            (t ^ 4 + 2 * t ^ 2) / (16 * ν ^ 2) * gaussianPDFReal 0 1 t := by gcongr
        _ = (1 / (16 * ν ^ 2)) * B t := by simp only [B]; ring
    linarith
  have hi1 : Integrable (fun t : ℝ ↦ (cInv / ν ^ 2) * K t) :=
    (integrable_studentTKernel hν_pos).const_mul _
  have hi2 : Integrable (fun t : ℝ ↦ s2pi⁻¹ * |K t - A t|) :=
    ((integrable_studentTKernel hν_pos).sub (integrable_studentTApprox ν)).norm.const_mul _
  have hi3 : Integrable (fun t : ℝ ↦ (1 / (16 * ν ^ 2)) * B t) := hB_int.const_mul _
  have hint_mono : ∫ t : ℝ, |studentTPDFReal ν t - Φ1 t| ≤
      (cInv / ν ^ 2) * (∫ t, K t) + s2pi⁻¹ * (∫ t, |K t - A t|) +
        (1 / (16 * ν ^ 2)) * (∫ t, B t) := by
    calc ∫ t : ℝ, |studentTPDFReal ν t - Φ1 t| ≤
          ∫ t : ℝ, ((cInv / ν ^ 2) * K t + s2pi⁻¹ * |K t - A t| + (1 / (16 * ν ^ 2)) * B t) :=
        integral_mono ((integrable_studentTPDFReal ν).sub hΦ1_int).norm
          ((hi1.add hi2).add hi3) hpt
      _ = (∫ t, ((cInv / ν ^ 2) * K t + s2pi⁻¹ * |K t - A t|)) +
            (∫ t, (1 / (16 * ν ^ 2)) * B t) := integral_add (hi1.add hi2) hi3
      _ = (∫ t, (cInv / ν ^ 2) * K t) + (∫ t, s2pi⁻¹ * |K t - A t|) +
            (∫ t, (1 / (16 * ν ^ 2)) * B t) := by rw [integral_add hi1 hi2]
      _ = (cInv / ν ^ 2) * (∫ t, K t) + s2pi⁻¹ * (∫ t, |K t - A t|) +
          (1 / (16 * ν ^ 2)) * (∫ t, B t) := by
        rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hK_bound : (cInv / ν ^ 2) * (∫ t, K t) ≤ (cInv / cMin) / ν ^ 2 := by
    calc (cInv / ν ^ 2) * (∫ t, K t) ≤ (cInv / ν ^ 2) * cMin⁻¹ := by gcongr
      _ = (cInv / cMin) / ν ^ 2 := by ring
  have hKA_bound : s2pi⁻¹ * (∫ t, |K t - A t|) ≤ (s2pi⁻¹ * CK) / ν ^ 2 := by
    have := hK ν hν
    calc s2pi⁻¹ * (∫ t, |K t - A t|) ≤ s2pi⁻¹ * (CK / ν ^ 2) := by gcongr
      _ = (s2pi⁻¹ * CK) / ν ^ 2 := by ring
  have hB_bound : (1 / (16 * ν ^ 2)) * (∫ t, B t) = (5 / 16) / ν ^ 2 := by rw [hB_val]; ring
  calc ∫ t : ℝ, |studentTPDFReal ν t - Φ1 t| ≤
        (cInv / cMin) / ν ^ 2 + (s2pi⁻¹ * CK) / ν ^ 2 + (5 / 16) / ν ^ 2 := by linarith
    _ ≤ (cInv / cMin + s2pi⁻¹ * CK + 5 / 16 + 1) / ν ^ 2 := by
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg ν)

/-- Exact derivative identity for the first-order Student's `t` density correction:
`d/dt (-g₁(t) φ(t)) = (t⁴ / 4 - t² / 2 - 1 / 4) φ(t)` where `φ = gaussianPDFReal 0 1`. -/
theorem hasDerivAt_abramowitzStegunG1_mul_gaussianPDFReal (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -abramowitzStegunG1 s * gaussianPDFReal 0 1 s)
      ((t ^ 4 / 4 - t ^ 2 / 2 - 1 / 4) * gaussianPDFReal 0 1 t) t := by
  have hg : HasDerivAt (fun s : ℝ ↦ -abramowitzStegunG1 s) (-(3 * t ^ 2 + 1) / 4) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -((s ^ 3 + s) / 4)) (-(3 * t ^ 2 + 1) / 4) t := by
      convert (((hasDerivAt_pow 3 t).add (hasDerivAt_id t)).div_const 4).neg using 1
      · funext x; simp
      · simp; ring
    simpa only [abramowitzStegunG1_apply] using h1
  have hphi := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t
  simp only [sub_zero, NNReal.coe_one, div_one] at hphi
  convert hg.mul hphi using 1; simp only [abramowitzStegunG1_apply]; ring

private theorem tendsto_abramowitzStegunG1_mul_gaussianPDFReal_atBot :
    Tendsto (fun s : ℝ ↦ -abramowitzStegunG1 s * gaussianPDFReal 0 1 s) atBot (𝓝 0) := by
  have hdom : ∀ᶠ s : ℝ in atBot,
      |-abramowitzStegunG1 s * gaussianPDFReal 0 1 s| ≤ 4 * (Real.sqrt (2 * π))⁻¹ * (-s)⁻¹ := by
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with s hs
    have hs_pos : 0 < -s := by linarith
    have hs4_pos : 0 < s ^ 4 / 8 := by
      have : 0 < (-s) ^ 4 := pow_pos hs_pos 4; linarith [show s ^ 4 = (-s) ^ 4 by ring]
    have hexp_ge : s ^ 4 / 8 ≤ Real.exp (s ^ 2 / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      have h1 : 0 ≤ 1 + s ^ 2 / 2 := by positivity
      nlinarith
    have hg_le : |-abramowitzStegunG1 s| ≤ (-s) ^ 3 / 2 := by
      rw [abs_neg, abramowitzStegunG1_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h1 : |s ^ 3 + s| ≤ (-s) ^ 3 + (-s) := by
        calc |s ^ 3 + s| ≤ |s ^ 3| + |s| := abs_add_le _ _
          _ = |s| ^ 3 + |s| := by rw [abs_pow]
          _ = (-s) ^ 3 + (-s) := by rw [abs_of_neg (by linarith)]
      nlinarith [sq_nonneg (-s - 1)]
    rw [abs_mul, TauCeti.Probability.gaussianPDFReal_zero_one s,
      abs_of_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)),
      Real.exp_neg, ← div_eq_mul_inv]
    calc |-abramowitzStegunG1 s| * ((Real.sqrt (2 * π))⁻¹ / Real.exp (s ^ 2 / 2)) ≤
          ((-s) ^ 3 / 2) * ((Real.sqrt (2 * π))⁻¹ / (s ^ 4 / 8)) := by gcongr
      _ = 4 * (Real.sqrt (2 * π))⁻¹ * (-s)⁻¹ := by
          have : s ^ 4 = (-s) ^ 4 := by ring
          rw [this]; field_simp [hs_pos.ne']; ring
  have hlim : Tendsto (fun s : ℝ ↦ 4 * (Real.sqrt (2 * π))⁻¹ * (-s)⁻¹) atBot (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop).const_mul
      (4 * (Real.sqrt (2 * π))⁻¹)
  exact squeeze_zero_norm' hdom hlim

private theorem integral_Iic_studentT_corr_eq (ν x : ℝ) :
    ∫ t in Iic x, ((t ^ 4 - 2 * t ^ 2 - 1) / (4 * ν)) * gaussianPDFReal 0 1 t =
      -((x ^ 3 + x) / (4 * ν)) * gaussianPDFReal 0 1 x := by
  have hint : Integrable (fun t : ℝ ↦ (t ^ 4 / 4 - t ^ 2 / 2 - 1 / 4) * gaussianPDFReal 0 1 t) :=
    (((integrable_pow4_mul_gaussianPDFReal.div_const 4).sub
      (integrable_sq_mul_gaussianPDFReal.div_const 2)).sub
      ((integrable_gaussianPDFReal 0 1).div_const 4)).congr
      (ae_of_all _ fun t ↦ by simp only [Pi.sub_apply]; ring)
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (a := x)
    (fun s _ ↦ hasDerivAt_abramowitzStegunG1_mul_gaussianPDFReal s)
    hint.integrableOn tendsto_abramowitzStegunG1_mul_gaussianPDFReal_atBot
  rw [sub_zero] at hftc
  have heq : (fun t : ℝ ↦ ((t ^ 4 - 2 * t ^ 2 - 1) / (4 * ν)) * gaussianPDFReal 0 1 t) =
      fun t : ℝ ↦ ν⁻¹ * ((t ^ 4 / 4 - t ^ 2 / 2 - 1 / 4) * gaussianPDFReal 0 1 t) := by
    funext t; ring
  rw [heq, integral_const_mul, hftc]; simp only [abramowitzStegunG1_apply]; ring

/-- **Uniform cumulative distribution function asymptotic for Student's `t` laws**: for all
degrees of freedom `ν ≥ 1` and all real thresholds `x`, the Student's `t` cdf differs from
`Φ(x) - ((x³ + x) / (4 ν)) φ(x)` by at most `C / ν²` uniformly in `x`. -/
theorem abs_cdf_studentTMeasure_sub_le :
    ∃ C > 0, ∀ ν : ℝ, 1 ≤ ν → ∀ x : ℝ,
      |cdf (studentTMeasure ν) x -
        (cdf (gaussianReal 0 1) x - ((x ^ 3 + x) / (4 * ν)) * gaussianPDFReal 0 1 x)| ≤
        C / ν ^ 2 := by
  obtain ⟨C, hC, hL1⟩ := integral_abs_studentTPDFReal_sub_approx_le
  refine ⟨C, hC, fun ν hν x ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith
  let _ := isProbabilityMeasure_studentTMeasure hν_pos
  have hcdf_t : cdf (studentTMeasure ν) x = ∫ t in Iic x, studentTPDFReal ν t := by
    rw [cdf_eq_real, measureReal_studentTMeasure]
  have hcdf_g : cdf (gaussianReal 0 1) x = ∫ t in Iic x, gaussianPDFReal 0 1 t := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero,
      TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero]
  have hg0 := integrable_gaussianPDFReal 0 1
  let Φ1 : ℝ → ℝ := fun t ↦ (1 + (t ^ 4 - 2 * t ^ 2 - 1) / (4 * ν)) * gaussianPDFReal 0 1 t
  have hΦ1_int : Integrable Φ1 :=
    (hg0.add (((integrable_pow4_mul_gaussianPDFReal.sub
      (integrable_sq_mul_gaussianPDFReal.const_mul 2)).sub hg0).const_mul (1 / (4 * ν)))).congr
      (ae_of_all _ fun t ↦ by simp only [Φ1, Pi.add_apply, Pi.sub_apply]; ring)
  have hcorr_int : Integrable (fun t : ℝ ↦ ((t ^ 4 - 2 * t ^ 2 - 1) / (4 * ν)) *
      gaussianPDFReal 0 1 t) :=
    (((integrable_pow4_mul_gaussianPDFReal.sub
      (integrable_sq_mul_gaussianPDFReal.const_mul 2)).sub hg0).const_mul (1 / (4 * ν))).congr
      (ae_of_all _ fun t ↦ by simp only [Pi.sub_apply]; ring)
  have hΦ1_Iic : cdf (gaussianReal 0 1) x - ((x ^ 3 + x) / (4 * ν)) * gaussianPDFReal 0 1 x =
      ∫ t in Iic x, Φ1 t := by
    rw [hcdf_g, sub_eq_add_neg, ← neg_mul ((x ^ 3 + x) / (4 * ν)),
      ← integral_Iic_studentT_corr_eq ν x,
      ← integral_add hg0.integrableOn hcorr_int.integrableOn]
    refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_; simp only [Φ1]; ring
  rw [hcdf_t, hΦ1_Iic,
    ← integral_sub (integrable_studentTPDFReal ν).integrableOn hΦ1_int.integrableOn]
  exact abs_integral_le_integral_abs.trans
    ((setIntegral_le_integral ((integrable_studentTPDFReal ν).sub hΦ1_int).norm
      (ae_of_all _ fun _ ↦ abs_nonneg _)).trans (hL1 ν hν))

end CdfAsymptotic

/-! ### 5. Quantile symmetry and compactly uniform quantile asymptotic -/

section QuantileAsymptotic

/-- **Reflection symmetry of Student's `t` quantiles**: for `0 < ν` and `u ∈ (0, 1)`, the
`(1 - u)`-quantile is the negation of the `u`-quantile. -/
theorem quantile_studentTMeasure_one_sub {ν u : ℝ} (hν : 0 < ν) (hu : u ∈ Ioo 0 1) :
    (studentTMeasure ν).quantile (1 - u) = -(studentTMeasure ν).quantile u := by
  have hu1 : 1 - u ∈ Ioo 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [quantile_studentTMeasure hν hu1, quantile_studentTMeasure hν hu]
  rcases lt_trichotomy u (1 / 2) with hlt | rfl | hgt
  · simp only [show ¬(1 - u < 1 / 2) by linarith, show ¬(1 - u = 1 / 2) by linarith,
      show u < 1 / 2 from hlt, ↓reduceIte, show 1 - (1 - u) = u by ring, neg_neg]
  · norm_num
  · simp only [show 1 - u < 1 / 2 by linarith, show ¬(u < 1 / 2) by linarith,
      show ¬(u = 1 / 2) by linarith, ↓reduceIte]

private theorem cdf_studentTMeasure_neg {ν x : ℝ} (hν : 0 < ν) :
    cdf (studentTMeasure ν) (-x) = 1 - cdf (studentTMeasure ν) x := by
  rw [cdf_studentTMeasure_eq hν (-x), cdf_studentTMeasure_eq hν x, neg_sq]
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · simp only [show ¬(-x < 0) by linarith, show x < 0 from hlt, ↓reduceIte]
  · simp only [neg_zero, lt_self_iff_false, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, div_self hν.ne',
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le (by linarith : 0 ≤ ν / 2)
        one_half_pos le_rfl]; norm_num
  · simp only [show -x < 0 by linarith, show ¬(x < 0) by linarith, ↓reduceIte, sub_sub_self]

private theorem abs_quantile_gaussianReal_le {a b u : ℝ} (ha : 0 < a) (hb : b < 1)
    (hu : u ∈ Icc a b) :
    |(gaussianReal 0 1).quantile u| ≤
      max (|(gaussianReal 0 1).quantile a|) (|(gaussianReal 0 1).quantile b|) := by
  have ha_ioo : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, lt_of_le_of_lt (hu.1.trans hu.2) hb⟩
  have hb_ioo : b ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha (hu.1.trans hu.2), hb⟩
  have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha hu.1, lt_of_le_of_lt hu.2 hb⟩
  have hmono := Measure.monotoneOn_quantile (gaussianReal 0 1)
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp (le_max_left (|(gaussianReal 0 1).quantile a|)
    (|(gaussianReal 0 1).quantile b|))).1, hmono ha_ioo hu_ioo hu.1],
    by linarith [(abs_le.mp (le_max_right (|(gaussianReal 0 1).quantile a|)
      (|(gaussianReal 0 1).quantile b|))).2, hmono hu_ioo hb_ioo hu.2]⟩

private theorem exists_studentTQuantile_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ R > 0, ∀ ν : ℝ, 1 ≤ ν → ∀ u ∈ Icc a b, |(studentTMeasure ν).quantile u| ≤ R := by
  obtain ⟨C0, hC0, hcdf⟩ := abs_cdf_studentTMeasure_sub_le
  obtain ⟨_, cMax, _, _, hcMax, _, hinv⟩ := inv_integral_studentTKernel_bounds
  have hPhi_cont : Continuous (cdf (gaussianReal 0 1)) :=
    Differentiable.continuous fun s ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero s).differentiableAt
  set δ : ℝ := min (a / 2) ((1 - b) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ2 : δ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [min_le_left (a / 2) ((1 - b) / 2)]⟩
  set R0 : ℝ := |(gaussianReal 0 1).quantile (δ / 2)| + 1
  have hR0_pos : 0 < R0 := by
    simp only [R0]; linarith [abs_nonneg ((gaussianReal 0 1).quantile (δ / 2))]
  have hPhi_neg : cdf (gaussianReal 0 1) (-R0) ≤ δ / 2 := by
    have hle : -R0 ≤ (gaussianReal 0 1).quantile (δ / 2) := by
      have : |(gaussianReal 0 1).quantile (δ / 2)| ≤ R0 := by simp only [R0]; linarith
      linarith [(abs_le.mp this).1]
    calc cdf (gaussianReal 0 1) (-R0) ≤
          cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (δ / 2)) :=
        (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hle
      _ = δ / 2 := Measure.cdf_quantile (gaussianReal 0 1) hPhi_cont hδ2.1 hδ2.2
  set corrMax : ℝ := ((R0 ^ 3 + R0) / 4) * (Real.sqrt (2 * π))⁻¹
  set nu1 : ℝ := 1 + 4 * (C0 + corrMax) / δ
  have hnu1_ge : 1 ≤ nu1 := by
    simp only [nu1]; linarith [show 0 < 4 * (C0 + corrMax) / δ by positivity]
  have hnu1_pos : 0 < nu1 := by linarith
  set R1 : ℝ := max R0 (2 * cMax * nu1 / δ)
  have hR1_pos : 0 < R1 := lt_of_lt_of_le hR0_pos (le_max_left _ _)
  refine ⟨R1, hR1_pos, fun ν hν u hu ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith
  let _ := isProbabilityMeasure_studentTMeasure hν_pos
  have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha hu.1, lt_of_le_of_lt hu.2 hb⟩
  have htail : cdf (studentTMeasure ν) (-R1) < δ := by
    rcases le_or_gt nu1 ν with hge | hlt
    · have h1 : cdf (studentTMeasure ν) (-R0) < δ := by
        have hdiff := hcdf ν hν (-R0)
        have hphi_le : gaussianPDFReal 0 1 (-R0) ≤ (Real.sqrt (2 * π))⁻¹ := by
          rw [TauCeti.Probability.gaussianPDFReal_zero_one (-R0)]
          have : 0 ≤ (-R0) ^ 2 := sq_nonneg (-R0)
          exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
        have hcorr_le : |((-R0) ^ 3 + (-R0)) / (4 * ν) * gaussianPDFReal 0 1 (-R0)| ≤
            corrMax / ν := by
          rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 (-R0)),
            show ((-R0) ^ 3 + (-R0)) / (4 * ν) = -(((R0 ^ 3 + R0) / 4) / ν) by ring,
            abs_neg, abs_div, abs_of_pos (by positivity : 0 < (R0 ^ 3 + R0) / 4),
            abs_of_pos hν_pos, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hphi_le (by positivity)) hν_pos.le
        have hnu_prod : 4 * (C0 + corrMax) ≤ δ * ν := by
          have : 4 * (C0 + corrMax) ≤ δ * nu1 := by
            simp only [nu1]; have : δ * (1 + 4 * (C0 + corrMax) / δ) = δ + 4 * (C0 + corrMax) := by
              field_simp [hδ_pos.ne']
            linarith
          exact this.trans (mul_le_mul_of_nonneg_left hge hδ_pos.le)
        have hsmall : C0 / ν + corrMax / ν ≤ δ / 4 := by
          rw [← add_div, div_le_iff₀ hν_pos]; nlinarith
        have hC_le : C0 / ν ^ 2 ≤ C0 / ν :=
          div_le_div_of_nonneg_left hC0.le hν_pos (by nlinarith)
        have hdiff_le := (abs_le.mp hdiff).2; have hcorr_low := (abs_le.mp hcorr_le).1
        linarith
      exact ((TauCeti.Probability.strictMono_cdf_studentTMeasure hν_pos).monotone
        (neg_le_neg (le_max_left _ _))).trans_lt h1
    · rw [cdf_eq_real, measureReal_studentTMeasure]
      have hpow_int : IntegrableOn (fun z : ℝ ↦ z ^ (-2 : ℝ)) (Ioi R1) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) hR1_pos
      have hpow_val : ∫ z in Ioi R1, z ^ (-2 : ℝ) = R1⁻¹ := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) hR1_pos, show (-2 : ℝ) + 1 = -1 by norm_num,
          Real.rpow_neg_one]; norm_num
      have hcomp_neg :
          ∫ z in Iic (-R1), studentTPDFReal ν z = ∫ z in Ioi R1, studentTPDFReal ν z := by
        have hpre : (fun z : ℝ ↦ -z) ⁻¹' (Iic (-R1)) = Ici R1 := by ext z; simp
        have hset := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding (studentTPDFReal ν) (Iic (-R1))
        simp only [hpre, studentTPDFReal_neg] at hset
        rw [← hset, integral_Ici_eq_integral_Ioi]
      rw [hcomp_neg]
      have htail_mono : ∫ z in Ioi R1, studentTPDFReal ν z ≤
          ∫ z in Ioi R1, (cMax * nu1) * z ^ (-2 : ℝ) := by
        refine setIntegral_mono_on (integrable_studentTPDFReal ν).integrableOn
          (hpow_int.const_mul _) measurableSet_Ioi fun z (hz : R1 < z) ↦ ?_
        have hz_pos : 0 < z := lt_trans hR1_pos hz
        rw [studentT_kernel_norm_const hν_pos z]
        have hpow1 : (1 + z ^ 2 / ν) ^ (-((ν + 1) / 2)) ≤ (1 + z ^ 2 / ν) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le
            (by linarith [show 0 ≤ z ^ 2 / ν by positivity] : 1 ≤ 1 + z ^ 2 / ν) (by linarith)
        have hpow2 : (1 + z ^ 2 / ν) ^ (-(1 : ℝ)) ≤ nu1 * z ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_one,
            show z ^ (-2 : ℝ) = (z ^ 2)⁻¹ by rw [Real.rpow_neg hz_pos.le]; norm_num]
          have hle_den : z ^ 2 / nu1 ≤ 1 + z ^ 2 / ν := by
            have : z ^ 2 / nu1 ≤ z ^ 2 / ν :=
              div_le_div_of_nonneg_left (sq_nonneg z) hν_pos hlt.le
            linarith
          calc (1 + z ^ 2 / ν)⁻¹ ≤ (z ^ 2 / nu1)⁻¹ :=
                inv_anti₀ (div_pos (sq_pos_of_pos hz_pos) hnu1_pos) hle_den
            _ = nu1 * (z ^ 2)⁻¹ := by field_simp [hz_pos.ne', hnu1_pos.ne']
        calc (∫ t : ℝ, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)))⁻¹ *
              (1 + z ^ 2 / ν) ^ (-((ν + 1) / 2)) ≤ cMax * (nu1 * z ^ (-2 : ℝ)) :=
            mul_le_mul (hinv ν hν).2.1 (hpow1.trans hpow2)
              (Real.rpow_nonneg (by positivity) _) hcMax.le
          _ = (cMax * nu1) * z ^ (-2 : ℝ) := by ring
      calc ∫ z in Ioi R1, studentTPDFReal ν z ≤
            ∫ z in Ioi R1, (cMax * nu1) * z ^ (-2 : ℝ) := htail_mono
        _ = (cMax * nu1) * R1⁻¹ := by rw [integral_const_mul, hpow_val]
        _ ≤ δ / 2 := by
          have hpos_rhs : 0 < 2 * cMax * nu1 / δ := by positivity
          have hinv_le : R1⁻¹ ≤ (2 * cMax * nu1 / δ)⁻¹ := inv_anti₀ hpos_rhs (le_max_right _ _)
          calc (cMax * nu1) * R1⁻¹ ≤ (cMax * nu1) * (2 * cMax * nu1 / δ)⁻¹ := by gcongr
            _ = δ / 2 := by field_simp [hδ_pos.ne', hcMax.ne', hnu1_pos.ne']
        _ < δ := by linarith
  have hδ_a : δ < a := (min_le_left _ _).trans_lt (by linarith)
  have hδ_b : δ < 1 - b := (min_le_right _ _).trans_lt (by linarith)
  have hlow_lt : cdf (studentTMeasure ν) (-R1) < u := by linarith [hu.1]
  have hhigh_le : u ≤ cdf (studentTMeasure ν) R1 := by
    have : cdf (studentTMeasure ν) R1 = 1 - cdf (studentTMeasure ν) (-R1) := by
      rw [cdf_studentTMeasure_neg hν_pos]; ring
    linarith [hu.2]
  rw [abs_le]
  exact ⟨((Measure.lt_quantile_iff _ hu_ioo.1 hu_ioo.2).mpr hlow_lt).le,
    (Measure.quantile_le_iff _ hu_ioo.1 hu_ioo.2).mpr hhigh_le⟩

private theorem abs_sub_le_of_monotone_deriv_ge {f f' : ℝ → ℝ} {R δ0 x y : ℝ}
    (hδ0 : 0 < δ0) (hcont : Continuous f) (hd : ∀ z : ℝ, HasDerivAt f (f' z) z)
    (hlow : ∀ z ∈ Icc (-R) R, δ0 ≤ f' z) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    δ0 * |x - y| ≤ |f x - f y| := by
  suffices hord : ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → a ≤ b → δ0 * (b - a) ≤ |f b - f a| by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm (f x) (f y)]
      exact hord x y hx hy hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hord y x hy hx hyx
  intro a b ha hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope f f' hlt hcont.continuousOn (fun z _ ↦ hd z)
    have hξ_mem : ξ ∈ Icc (-R) R := ⟨(abs_le.mp ha).1.trans hξ.1.le, hξ.2.le.trans (abs_le.mp hb).2⟩
    have hdiff : f b - f a = f' ξ * (b - a) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    have hpos : 0 ≤ f' ξ * (b - a) :=
      mul_nonneg ((hδ0.le).trans (hlow ξ hξ_mem)) (sub_pos.mpr hlt).le
    rw [hdiff, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right (hlow ξ hξ_mem) (sub_pos.mpr hlt).le

/-- **Compactly uniform quantile asymptotic for Student's `t` laws**: on any compact subinterval
`[a, b] ⊂ (0, 1)`, the `u`-quantile of `studentTMeasure ν` satisfies
`|(studentTMeasure ν).quantile u - (z_u + g₁(z_u) / ν)| ≤ C / ν²` uniformly for `u ∈ [a, b]`
and `ν ≥ 1`, where `z_u = (gaussianReal 0 1).quantile u`. -/
theorem abs_quantile_studentTMeasure_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ C > 0, ∀ ν : ℝ, 1 ≤ ν → ∀ u ∈ Icc a b,
      |(studentTMeasure ν).quantile u -
        ((gaussianReal 0 1).quantile u + abramowitzStegunG1 ((gaussianReal 0 1).quantile u) / ν)| ≤
        C / ν ^ 2 := by
  obtain ⟨C0, hC0, hcdf⟩ := abs_cdf_studentTMeasure_sub_le
  obtain ⟨RQ, hRQ, hQ_bound⟩ := exists_studentTQuantile_bound ha hab hb
  obtain ⟨cMin, _, _, hcMin, _, _, hinv⟩ := inv_integral_studentTKernel_bounds
  set Mz : ℝ := max (|(gaussianReal 0 1).quantile a|) (|(gaussianReal 0 1).quantile b|)
  have hMz_nn : 0 ≤ Mz := le_trans (abs_nonneg _) (le_max_left _ _)
  set Mg : ℝ := (Mz ^ 3 + Mz) / 4
  have hMg_nn : 0 ≤ Mg := by positivity
  set R : ℝ := max RQ (Mz + Mg + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le hRQ (le_max_left _ _)
  set s2pi : ℝ := Real.sqrt (2 * π)
  have hs2pi_pos : 0 < s2pi := Real.sqrt_pos.mpr (by positivity)
  set Lphi : ℝ := R * s2pi⁻¹
  set Lg : ℝ := (3 * R ^ 2 + 1) / 4
  set δ0 : ℝ := cMin * Real.exp (-(R ^ 2))
  have hδ0_pos : 0 < δ0 := by positivity
  set Cnum : ℝ := C0 + Lphi * Mg ^ 2 + (Lg * s2pi⁻¹ + Mg * Lphi) * Mg
  refine ⟨Cnum / δ0, by positivity, fun ν hν u hu ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith
  have hu_ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha hu.1, lt_of_le_of_lt hu.2 hb⟩
  set zu : ℝ := (gaussianReal 0 1).quantile u
  set tu : ℝ := (studentTMeasure ν).quantile u
  set that : ℝ := zu + abramowitzStegunG1 zu / ν
  have hzu_le : |zu| ≤ Mz := abs_quantile_gaussianReal_le ha hb hu
  have hg_le : |abramowitzStegunG1 zu| ≤ Mg := abs_abramowitzStegunG1_le hzu_le
  have hzu_R : |zu| ≤ R := hzu_le.trans (by linarith [le_max_right RQ (Mz + Mg + 1)])
  have hdiv_nu : |abramowitzStegunG1 zu / ν| ≤ Mg / ν := by
    rw [abs_div, abs_of_pos hν_pos]; exact div_le_div_of_nonneg_right hg_le hν_pos.le
  have hthat_R : |that| ≤ R := by
    calc |that| ≤ |zu| + |abramowitzStegunG1 zu / ν| := abs_add_le _ _
      _ ≤ Mz + Mg := add_le_add hzu_le (hdiv_nu.trans (div_le_self hMg_nn hν))
      _ ≤ R := by linarith [le_max_right RQ (Mz + Mg + 1)]
  have htu_R : |tu| ≤ R := (hQ_bound ν hν u hu).trans (le_max_left _ _)
  have hphi_lip : ∀ x y : ℝ, |x| ≤ R → |y| ≤ R →
      |gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 y| ≤ Lphi * |x - y| := by
    intro x y hx hy
    have hbound : ∀ ξ : ℝ, |ξ| ≤ R →
        ‖-(ξ - 0) / (1 : ℝ≥0) * gaussianPDFReal 0 1 ξ‖ ≤ Lphi := by
      intro ξ hξ
      rw [sub_zero, NNReal.coe_one, div_one, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 ξ)]
      have hphi1 : gaussianPDFReal 0 1 ξ ≤ s2pi⁻¹ := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one ξ]
        have hξ2 : 0 ≤ ξ ^ 2 := sq_nonneg ξ
        exact mul_le_of_le_one_right (inv_pos.mpr hs2pi_pos).le
          (Real.exp_le_one_iff.mpr (by linarith))
      exact mul_le_mul hξ hphi1 (gaussianPDFReal_nonneg 0 1 ξ) (by positivity)
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ξ _ ↦ (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 ξ).hasDerivWithinAt)
      (fun ξ hξ ↦ hbound ξ (abs_le.mpr hξ)) (convex_Icc (-R) R) (abs_le.mp hy) (abs_le.mp hx)
  have hPhi_cont : Continuous (cdf (gaussianReal 0 1)) :=
    Differentiable.continuous fun s ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero s).differentiableAt
  have hthat_zu : |that - zu| ≤ Mg / ν := by
    simpa only [show that - zu = abramowitzStegunG1 zu / ν by simp only [that]; ring] using hdiv_nu
  have hPhi_mvt : |cdf (gaussianReal 0 1) that - (u + (abramowitzStegunG1 zu / ν) *
      gaussianPDFReal 0 1 zu)| ≤ (Lphi * Mg ^ 2) / ν ^ 2 := by
    have hFu : cdf (gaussianReal 0 1) zu = u :=
      Measure.cdf_quantile (gaussianReal 0 1) hPhi_cont hu_ioo.1 hu_ioo.2
    let ψ : ℝ → ℝ := fun s ↦ cdf (gaussianReal 0 1) s - gaussianPDFReal 0 1 zu * s
    have hψ_deriv : ∀ ξ : ℝ,
        HasDerivAt ψ (gaussianPDFReal 0 1 ξ - gaussianPDFReal 0 1 zu) ξ := by
      intro ξ
      convert (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero ξ).sub
        ((hasDerivAt_id ξ).const_mul (gaussianPDFReal 0 1 zu)) using 1
      · funext s; simp [ψ]
      · simp
    have hbound : ∀ ξ ∈ uIcc zu that,
        ‖gaussianPDFReal 0 1 ξ - gaussianPDFReal 0 1 zu‖ ≤ Lphi * (Mg / ν) := by
      intro ξ hξ
      have hξ_R : |ξ| ≤ R := by
        rw [abs_le]
        exact ⟨le_trans (le_min (abs_le.mp hzu_R).1 (abs_le.mp hthat_R).1) hξ.1,
          le_trans hξ.2 (max_le (abs_le.mp hzu_R).2 (abs_le.mp hthat_R).2)⟩
      have hξ_zu : |ξ - zu| ≤ |that - zu| := by
        rcases le_total zu that with hle | hle
        · rw [uIcc_of_le hle] at hξ
          rw [abs_of_nonneg (sub_nonneg.mpr hξ.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hξ.2]
        · rw [uIcc_of_ge hle] at hξ
          rw [abs_sub_comm ξ zu, abs_sub_comm that zu,
            abs_of_nonneg (sub_nonneg.mpr hξ.2), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hξ.1]
      rw [Real.norm_eq_abs]
      exact (hphi_lip ξ zu hξ_R hzu_R).trans
        (mul_le_mul_of_nonneg_left (hξ_zu.trans hthat_zu) (by positivity))
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ξ _ ↦ (hψ_deriv ξ).hasDerivWithinAt) hbound (convex_uIcc zu that)
      right_mem_uIcc left_mem_uIcc
    have hψ_eq : ψ that - ψ zu = cdf (gaussianReal 0 1) that -
        (u + (abramowitzStegunG1 zu / ν) * gaussianPDFReal 0 1 zu) := by
      simp only [ψ, hFu, that]; ring
    simp only [Real.norm_eq_abs] at hmv
    rw [abs_sub_comm zu that, abs_sub_comm (ψ zu) (ψ that), hψ_eq] at hmv
    calc |cdf (gaussianReal 0 1) that - (u + (abramowitzStegunG1 zu / ν) *
            gaussianPDFReal 0 1 zu)| ≤ (Lphi * (Mg / ν)) * |that - zu| := hmv
      _ ≤ (Lphi * (Mg / ν)) * (Mg / ν) := by gcongr
      _ = (Lphi * Mg ^ 2) / ν ^ 2 := by ring
  have hcorr_diff : |(abramowitzStegunG1 that / ν) * gaussianPDFReal 0 1 that -
      (abramowitzStegunG1 zu / ν) * gaussianPDFReal 0 1 zu| ≤
      ((Lg * s2pi⁻¹ + Mg * Lphi) * Mg) / ν ^ 2 := by
    have hphi_that : gaussianPDFReal 0 1 that ≤ s2pi⁻¹ := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one that]
      have ht2 : 0 ≤ that ^ 2 := sq_nonneg that
      exact mul_le_of_le_one_right (inv_pos.mpr hs2pi_pos).le
        (Real.exp_le_one_iff.mpr (by linarith))
    have hdecomp : (abramowitzStegunG1 that / ν) * gaussianPDFReal 0 1 that -
        (abramowitzStegunG1 zu / ν) * gaussianPDFReal 0 1 zu =
        ((abramowitzStegunG1 that - abramowitzStegunG1 zu) * gaussianPDFReal 0 1 that +
          abramowitzStegunG1 zu * (gaussianPDFReal 0 1 that - gaussianPDFReal 0 1 zu)) / ν := by
      ring
    rw [hdecomp, abs_div, abs_of_pos hν_pos, div_le_div_iff₀ hν_pos (by positivity)]
    have htermA : |(abramowitzStegunG1 that - abramowitzStegunG1 zu) * gaussianPDFReal 0 1 that| ≤
        Lg * |that - zu| * s2pi⁻¹ := by
      rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 that)]
      exact mul_le_mul (abs_abramowitzStegunG1_sub_le hthat_R hzu_R) hphi_that
        (gaussianPDFReal_nonneg 0 1 that) (by positivity)
    have htermB : |abramowitzStegunG1 zu * (gaussianPDFReal 0 1 that - gaussianPDFReal 0 1 zu)| ≤
        Mg * (Lphi * |that - zu|) := by
      rw [abs_mul]; exact mul_le_mul hg_le (hphi_lip that zu hthat_R hzu_R) (abs_nonneg _) hMg_nn
    have h1 := (abs_add_le _ _).trans (add_le_add htermA htermB)
    calc |(abramowitzStegunG1 that - abramowitzStegunG1 zu) * gaussianPDFReal 0 1 that +
          abramowitzStegunG1 zu * (gaussianPDFReal 0 1 that - gaussianPDFReal 0 1 zu)| * ν ^ 2 ≤
          (Lg * |that - zu| * s2pi⁻¹ + Mg * (Lphi * |that - zu|)) * ν ^ 2 := by gcongr
      _ ≤ (Lg * (Mg / ν) * s2pi⁻¹ + Mg * (Lphi * (Mg / ν))) * ν ^ 2 := by gcongr
      _ = ((Lg * s2pi⁻¹ + Mg * Lphi) * Mg) * ν := by field_simp [hν_pos.ne']
  have hF_that : |cdf (studentTMeasure ν) that - cdf (studentTMeasure ν) tu| ≤ Cnum / ν ^ 2 := by
    let _ := isProbabilityMeasure_studentTMeasure hν_pos
    have hFtu : cdf (studentTMeasure ν) tu = u :=
      Measure.cdf_quantile (studentTMeasure ν)
        (TauCeti.Probability.continuous_cdf_studentTMeasure hν_pos) hu_ioo.1 hu_ioo.2
    have hcdf_that := hcdf ν hν that
    set T1 : ℝ := cdf (studentTMeasure ν) that -
      (cdf (gaussianReal 0 1) that - ((that ^ 3 + that) / (4 * ν)) * gaussianPDFReal 0 1 that)
    set T2 : ℝ := cdf (gaussianReal 0 1) that -
      (u + (abramowitzStegunG1 zu / ν) * gaussianPDFReal 0 1 zu)
    set T3 : ℝ := (abramowitzStegunG1 that / ν) * gaussianPDFReal 0 1 that -
      (abramowitzStegunG1 zu / ν) * gaussianPDFReal 0 1 zu
    have hsplit : cdf (studentTMeasure ν) that - cdf (studentTMeasure ν) tu = T1 + T2 - T3 := by
      simp only [T1, T2, T3, hFtu, abramowitzStegunG1_apply]; ring
    rw [hsplit]
    have htri : |T1 + T2 - T3| ≤ |T1| + |T2| + |T3| :=
      (abs_sub (T1 + T2) T3).trans (add_le_add_left (abs_add_le T1 T2) |T3|)
    have hsum : C0 / ν ^ 2 + Lphi * Mg ^ 2 / ν ^ 2 +
        (Lg * s2pi⁻¹ + Mg * Lphi) * Mg / ν ^ 2 = Cnum / ν ^ 2 := by simp only [Cnum]; ring
    linarith
  have hpdf_lower : ∀ y ∈ Icc (-R) R, δ0 ≤ studentTPDFReal ν y := by
    intro y hy
    rw [studentT_kernel_norm_const hν_pos y]
    have hbase_pos : 0 < 1 + y ^ 2 / ν := by positivity
    have hy2 : y ^ 2 ≤ R ^ 2 := by nlinarith [hy.1, hy.2]
    have hlog_le : Real.log (1 + y ^ 2 / ν) ≤ R ^ 2 / ν := by
      calc Real.log (1 + y ^ 2 / ν) ≤ y ^ 2 / ν := by
            linarith [Real.log_le_sub_one_of_pos hbase_pos]
        _ ≤ R ^ 2 / ν := div_le_div_of_nonneg_right hy2 hν_pos.le
    have hprod_le : Real.log (1 + y ^ 2 / ν) * ((ν + 1) / 2) ≤ R ^ 2 := by
      calc Real.log (1 + y ^ 2 / ν) * ((ν + 1) / 2) ≤ (R ^ 2 / ν) * ((ν + 1) / 2) :=
          mul_le_mul_of_nonneg_right hlog_le (by linarith)
        _ = R ^ 2 * ((ν + 1) / (2 * ν)) := by ring
        _ ≤ R ^ 2 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) (sq_nonneg R)
        _ = R ^ 2 := mul_one _
    have hk_ge : Real.exp (-(R ^ 2)) ≤ (1 + y ^ 2 / ν) ^ (-((ν + 1) / 2)) := by
      rw [Real.rpow_def_of_pos hbase_pos]; exact Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul (hinv ν hν).1 hk_ge (Real.exp_pos _).le (hcMin.le.trans (hinv ν hν).1)
  have hF_deriv : ∀ y : ℝ, HasDerivAt (cdf (studentTMeasure ν)) (studentTPDFReal ν y) y := by
    intro y
    let _ := isProbabilityMeasure_studentTMeasure hν_pos
    refine TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity
      (by rw [studentTMeasure_def, funext (studentTPDF_eq_ofReal ν)])
      (measurable_studentTPDFReal ν).aemeasurable
      (ae_of_all _ fun z ↦ studentTPDFReal_nonneg ν z) ?_
    refine ContinuousAt.congr ?_ (EventuallyEq.of_eq (funext (studentTPDFReal_of_pos hν_pos)).symm)
    exact (continuous_const.mul ((continuous_const.add
      ((continuous_pow 2).div_const ν)).rpow_const fun x ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + x ^ 2 / ν).ne')).continuousAt
  have htu_that : δ0 * |tu - that| ≤ |cdf (studentTMeasure ν) tu - cdf (studentTMeasure ν) that| :=
    abs_sub_le_of_monotone_deriv_ge hδ0_pos
      (TauCeti.Probability.continuous_cdf_studentTMeasure hν_pos) hF_deriv hpdf_lower htu_R hthat_R
  rw [abs_sub_comm (cdf (studentTMeasure ν) tu), mul_comm, ← le_div_iff₀ hδ0_pos] at htu_that
  calc |tu - that| ≤ |cdf (studentTMeasure ν) that - cdf (studentTMeasure ν) tu| / δ0 := htu_that
    _ ≤ (Cnum / ν ^ 2) / δ0 := by gcongr
    _ = (Cnum / δ0) / ν ^ 2 := by ring

/-- **Sample-size `(n - 1)` quantile asymptotic corollary**: replacing `ν = n - 1` by `n` in the
first-order Student's `t` quantile expansion incurs an additional `O(n⁻²)` error uniformly for
`n ≥ 2` and `u ∈ [a, b] ⊂ (0, 1)`. -/
theorem abs_quantile_studentTMeasure_sub_one_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ u ∈ Icc a b,
      |(studentTMeasure ((n : ℝ) - 1)).quantile u -
        ((gaussianReal 0 1).quantile u +
          abramowitzStegunG1 ((gaussianReal 0 1).quantile u) / (n : ℝ))| ≤
        C / (n : ℝ) ^ 2 := by
  obtain ⟨C0, hC0, hq⟩ := abs_quantile_studentTMeasure_sub_le ha hab hb
  set Mz : ℝ := max (|(gaussianReal 0 1).quantile a|) (|(gaussianReal 0 1).quantile b|)
  set Mg : ℝ := (Mz ^ 3 + Mz) / 4
  refine ⟨4 * C0 + 2 * Mg + 1, by positivity, fun n hn u hu ↦ ?_⟩
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hν_ge : 1 ≤ (n : ℝ) - 1 := by linarith
  set zu : ℝ := (gaussianReal 0 1).quantile u
  have hg_le : |abramowitzStegunG1 zu| ≤ Mg :=
    abs_abramowitzStegunG1_le (abs_quantile_gaussianReal_le ha hb hu)
  have hstep1 := hq ((n : ℝ) - 1) hν_ge u hu
  have h1 : C0 / ((n : ℝ) - 1) ^ 2 ≤ 4 * C0 / (n : ℝ) ^ 2 := by
    have hsq : (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) - 1) ^ 2 := by nlinarith
    calc C0 / ((n : ℝ) - 1) ^ 2 ≤ C0 / ((n : ℝ) ^ 2 / 4) :=
          div_le_div_of_nonneg_left hC0.le (by positivity) (by linarith)
      _ = 4 * C0 / (n : ℝ) ^ 2 := by ring
  have h2 : |abramowitzStegunG1 zu / ((n : ℝ) - 1) - abramowitzStegunG1 zu / (n : ℝ)| ≤
      2 * Mg / (n : ℝ) ^ 2 := by
    have hprod : (n : ℝ) ^ 2 ≤ 2 * (((n : ℝ) - 1) * (n : ℝ)) := by nlinarith
    rw [show abramowitzStegunG1 zu / ((n : ℝ) - 1) - abramowitzStegunG1 zu / (n : ℝ) =
        abramowitzStegunG1 zu / (((n : ℝ) - 1) * (n : ℝ)) by
      field_simp [(by linarith : (n : ℝ) - 1 ≠ 0), (by linarith : (n : ℝ) ≠ 0)]; ring,
      abs_div, abs_of_pos (by positivity : 0 < ((n : ℝ) - 1) * (n : ℝ))]
    calc |abramowitzStegunG1 zu| / (((n : ℝ) - 1) * (n : ℝ)) ≤
          Mg / (((n : ℝ) - 1) * (n : ℝ)) := div_le_div_of_nonneg_right hg_le (by positivity)
      _ ≤ Mg / ((n : ℝ) ^ 2 / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _ |>.trans hg_le) (by positivity) (by linarith)
      _ = 2 * Mg / (n : ℝ) ^ 2 := by ring
  have htri :
      |(studentTMeasure ((n : ℝ) - 1)).quantile u - (zu + abramowitzStegunG1 zu / (n : ℝ))| ≤
      |(studentTMeasure ((n : ℝ) - 1)).quantile u -
          (zu + abramowitzStegunG1 zu / ((n : ℝ) - 1))| +
        |abramowitzStegunG1 zu / ((n : ℝ) - 1) - abramowitzStegunG1 zu / (n : ℝ)| := by
    have hsub := abs_sub_le ((studentTMeasure ((n : ℝ) - 1)).quantile u)
      (zu + abramowitzStegunG1 zu / ((n : ℝ) - 1)) (zu + abramowitzStegunG1 zu / (n : ℝ))
    rwa [add_sub_add_left_eq_sub] at hsub
  calc |(studentTMeasure ((n : ℝ) - 1)).quantile u - (zu + abramowitzStegunG1 zu / (n : ℝ))| ≤
        4 * C0 / (n : ℝ) ^ 2 + 2 * Mg / (n : ℝ) ^ 2 := by linarith
    _ ≤ (4 * C0 + 2 * Mg + 1) / (n : ℝ) ^ 2 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- **Intended-domain non-vacuity witness**: simultaneously realizes the uniform cdf expansion,
the compactly uniform quantile expansion on `[1/40, 39/40]`, and quantile reflection symmetry at
`ν = 10`, `u = 39/40`. -/
theorem exists_nontrivial_studentTAsymptotics :
    ∃ C > 0,
      (∀ ν : ℝ, 1 ≤ ν → ∀ x : ℝ,
        |cdf (studentTMeasure ν) x -
          (cdf (gaussianReal 0 1) x - ((x ^ 3 + x) / (4 * ν)) * gaussianPDFReal 0 1 x)| ≤
          C / ν ^ 2) ∧
      (∀ ν : ℝ, 1 ≤ ν → ∀ u ∈ Icc (1 / 40 : ℝ) (39 / 40 : ℝ),
        |(studentTMeasure ν).quantile u -
          ((gaussianReal 0 1).quantile u +
            abramowitzStegunG1 ((gaussianReal 0 1).quantile u) / ν)| ≤
          C / ν ^ 2) ∧
      (studentTMeasure 10).quantile (1 - 39 / 40) = -(studentTMeasure 10).quantile (39 / 40) := by
  obtain ⟨C1, hC1, hcdf⟩ := abs_cdf_studentTMeasure_sub_le
  obtain ⟨C2, hC2, hq⟩ := abs_quantile_studentTMeasure_sub_le (by norm_num : (0 : ℝ) < 1 / 40)
    (by norm_num) (by norm_num : (39 / 40 : ℝ) < 1)
  refine ⟨max C1 C2, lt_max_of_lt_left hC1,
    fun ν hν x ↦ (hcdf ν hν x).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    fun ν hν u hu ↦
      (hq ν hν u hu).trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),
    quantile_studentTMeasure_one_sub (by norm_num) (by norm_num : (39 / 40 : ℝ) ∈ Ioo 0 1)⟩
end QuantileAsymptotic
end ProbabilityTheory
