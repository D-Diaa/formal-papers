module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Discrete Probability Variance, Fréchet Derivatives, and Separable Perspective Cuts

Reusable finite-scenario expectation, variance, Fréchet differential calculus, and
separable perspective-cut foundations over `ℝ`:

1. **Discrete expectation and variance (`discreteMean`, `discreteVariance`)**: algebraic variance
   decomposition `∑ s, ρ s * (x s - discreteMean ρ x)^2`, nonnegativity, constant-shift
   invariance, quadratic scaling, and global convexity `convexOn_discreteVariance` under
   probability weights (`0 ≤ ρ s`, `∑ s, ρ s = 1`).
2. **Fréchet derivative and Euler homogeneity (`discreteVarianceGrad`, `discreteVarianceFDeriv`)**:
   exact Fréchet derivative `hasFDerivAt_discreteVariance` on `S → ℝ` and degree-2 Euler identity
   `∑ s, discreteVarianceGrad ρ x s * x s = 2 * discreteVariance ρ x`.
3. **Simplified variance perspective cuts (`variancePerspectiveCut`)**: the simplified perspective
   cut `∑ s, discreteVarianceGrad ρ xBar s * x s - discreteVariance ρ xBar * z`, exact equality
   with the general Fréchet perspective cut, and pointwise/continuous-cone validity.
4. **Multi-period average variance (`avgPeriodVariance`)**: convexity, exact coordinatewise partial
   derivatives `avgPeriodVariancePartialDeriv` (decoupled per period `t'`), Fréchet derivative
   `hasFDerivAt_avgPeriodVariance`, and global validity of separable per-period perspective cuts.
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses for positive variance,
   constant-vector zero variance, gradient evaluation, cut validity at `(0, 0)`, and a single-cut
   relaxation violation witness (verified as private theorems).

## Main declarations

- **Expectation and variance**: `PaperLib.Optimization.discreteMean`,
  `PaperLib.Optimization.discreteMean_def`, `PaperLib.Optimization.discreteMean_apply`,
  `PaperLib.Optimization.discreteMean_zero`, `PaperLib.Optimization.discreteMean_add`,
  `PaperLib.Optimization.discreteMean_sub`, `PaperLib.Optimization.discreteMean_smul`,
  `PaperLib.Optimization.discreteMean_const`, `PaperLib.Optimization.discreteMean_nonneg`,
  `PaperLib.Optimization.discreteVariance`, `PaperLib.Optimization.discreteVariance_def`,
  `PaperLib.Optimization.discreteVariance_apply`,
  `PaperLib.Optimization.discreteVariance_eq_sum_sq_sub_mean`,
  `PaperLib.Optimization.discreteVariance_nonneg`, `PaperLib.Optimization.discreteVariance_zero`,
  `PaperLib.Optimization.discreteVariance_const`,
  `PaperLib.Optimization.discreteVariance_add_const`,
  `PaperLib.Optimization.discreteVariance_smul`,
  `PaperLib.Optimization.discreteVariance_convex_combo_sub`,
  `PaperLib.Optimization.convexOn_discreteVariance`.
- **Differential calculus and Euler homogeneity**: `PaperLib.Optimization.discreteVarianceGrad`,
  `PaperLib.Optimization.discreteVarianceGrad_def`,
  `PaperLib.Optimization.discreteVarianceGrad_apply`,
  `PaperLib.Optimization.discreteVarianceFDeriv`,
  `PaperLib.Optimization.discreteVarianceFDeriv_apply`,
  `PaperLib.Optimization.hasFDerivAt_discreteVariance`,
  `PaperLib.Optimization.sum_discreteVarianceGrad_mul_self`.
- **Variance perspective cuts**: `PaperLib.Optimization.variancePerspectiveCut`,
  `PaperLib.Optimization.variancePerspectiveCut_def`,
  `PaperLib.Optimization.variancePerspectiveCut_apply`,
  `PaperLib.Optimization.variancePerspectiveCut_zero`,
  `PaperLib.Optimization.variancePerspectiveCut_self_one`,
  `PaperLib.Optimization.variancePerspectiveCut_eq_fderiv`,
  `PaperLib.Optimization.discreteVariance_sub_tangent_eq`,
  `PaperLib.Optimization.variancePerspectiveCut_le_discreteVariance`,
  `PaperLib.Optimization.variancePerspectiveCut_le_of_pos`.
- **Multi-period average variance**: `PaperLib.Optimization.avgPeriodVariance`,
  `PaperLib.Optimization.avgPeriodVariance_def`, `PaperLib.Optimization.avgPeriodVariance_apply`,
  `PaperLib.Optimization.avgPeriodVariance_nonneg`,
  `PaperLib.Optimization.avgPeriodVariance_zero`,
  `PaperLib.Optimization.convexOn_avgPeriodVariance`,
  `PaperLib.Optimization.avgPeriodVariancePartialDeriv`,
  `PaperLib.Optimization.avgPeriodVariancePartialDeriv_def`,
  `PaperLib.Optimization.avgPeriodVariancePartialDeriv_apply`,
  `PaperLib.Optimization.avgPeriodVarianceFDeriv`,
  `PaperLib.Optimization.avgPeriodVarianceFDeriv_apply`,
  `PaperLib.Optimization.hasFDerivAt_avgPeriodVariance`,
  `PaperLib.Optimization.avgPeriodVariance_sum_perspectiveCut_le`.

(Non-vacuity and sharpness witnesses are verified as private theorems.)
-/

public section

open Optimization (IsBinary isBinary_one)

namespace PaperLib.Optimization

/-! ### 1. Discrete expectation and variance -/

section DiscreteMeanAndVariance

variable {S : Type*} [Fintype S]

/-- Probability-weighted discrete expectation `∑ s, ρ s * x s`. -/
@[expose]
def discreteMean (ρ x : S → ℝ) : ℝ := ∑ s : S, ρ s * x s

lemma discreteMean_def (ρ x : S → ℝ) : discreteMean ρ x = ∑ s : S, ρ s * x s := rfl

lemma discreteMean_apply (ρ x : S → ℝ) : discreteMean ρ x = ∑ s : S, ρ s * x s := rfl

/-- Discrete expectation of the zero vector vanishes. -/
lemma discreteMean_zero (ρ : S → ℝ) : discreteMean ρ 0 = 0 := by simp [discreteMean_apply]

/-- Additivity of `discreteMean` in the outcome vector. -/
lemma discreteMean_add (ρ x y : S → ℝ) :
    discreteMean ρ (x + y) = discreteMean ρ x + discreteMean ρ y := by
  simp only [discreteMean_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `discreteMean` in the outcome vector. -/
lemma discreteMean_sub (ρ x y : S → ℝ) :
    discreteMean ρ (x - y) = discreteMean ρ x - discreteMean ρ y := by
  simp only [discreteMean_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `discreteMean` in the outcome vector. -/
lemma discreteMean_smul (ρ : S → ℝ) (c : ℝ) (x : S → ℝ) :
    discreteMean ρ (c • x) = c * discreteMean ρ x := by
  simp only [discreteMean_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Discrete expectation of a constant vector `fun _ ↦ c` equals `c` when `∑ s, ρ s = 1`. -/
theorem discreteMean_const {ρ : S → ℝ} (hsum : ∑ s : S, ρ s = 1) (c : ℝ) :
    discreteMean ρ (fun _ ↦ c) = c := by
  rw [discreteMean_apply, ← Finset.sum_mul, hsum, one_mul]

/-- Discrete expectation is nonnegative when `0 ≤ ρ s` and `0 ≤ x s` for all `s`. -/
theorem discreteMean_nonneg {ρ x : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s) (hx : ∀ s, 0 ≤ x s) :
    0 ≤ discreteMean ρ x :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (hρ s) (hx s)

/-- Probability-weighted discrete variance `∑ s, ρ s * (x s)^2 - (discreteMean ρ x)^2`. -/
@[expose]
def discreteVariance (ρ x : S → ℝ) : ℝ :=
  ∑ s : S, ρ s * (x s) ^ 2 - (discreteMean ρ x) ^ 2

lemma discreteVariance_def (ρ x : S → ℝ) :
    discreteVariance ρ x = ∑ s : S, ρ s * (x s) ^ 2 - (discreteMean ρ x) ^ 2 := rfl

lemma discreteVariance_apply (ρ x : S → ℝ) :
    discreteVariance ρ x = ∑ s : S, ρ s * (x s) ^ 2 - (discreteMean ρ x) ^ 2 := rfl

/-- Discrete variance of the zero vector vanishes. -/
lemma discreteVariance_zero (ρ : S → ℝ) : discreteVariance ρ 0 = 0 := by
  simp [discreteVariance_apply, discreteMean_zero]

/-- Quadratic scaling of `discreteVariance`:
`discreteVariance ρ (c • x) = c ^ 2 * discreteVariance ρ x`. -/
theorem discreteVariance_smul (ρ : S → ℝ) (c : ℝ) (x : S → ℝ) :
    discreteVariance ρ (c • x) = c ^ 2 * discreteVariance ρ x := by
  rw [discreteVariance_apply, discreteMean_smul, discreteVariance_apply]
  have hsum : ∑ s : S, ρ s * (c * x s) ^ 2 = c ^ 2 * ∑ s : S, ρ s * (x s) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  simp only [Pi.smul_apply, smul_eq_mul] at hsum ⊢
  rw [hsum]
  ring

/-- Central-moment identity: whenever `∑ s, ρ s = 1`,
`discreteVariance ρ x = ∑ s, ρ s * (x s - discreteMean ρ x)^2`. -/
theorem discreteVariance_eq_sum_sq_sub_mean {ρ : S → ℝ} (hsum : ∑ s : S, ρ s = 1) (x : S → ℝ) :
    discreteVariance ρ x = ∑ s : S, ρ s * (x s - discreteMean ρ x) ^ 2 := by
  rw [discreteVariance_apply]
  set μ := discreteMean ρ x
  have hexp : ∑ s : S, ρ s * (x s - μ) ^ 2 =
      ∑ s : S, ρ s * (x s) ^ 2 - 2 * μ * ∑ s : S, ρ s * x s + μ ^ 2 * ∑ s : S, ρ s := by
    calc ∑ s : S, ρ s * (x s - μ) ^ 2
        = ∑ s : S, (ρ s * (x s) ^ 2 - 2 * μ * (ρ s * x s) + μ ^ 2 * ρ s) := by
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ s : S, ρ s * (x s) ^ 2 - ∑ s : S, 2 * μ * (ρ s * x s) + ∑ s : S, μ ^ 2 * ρ s := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ s : S, ρ s * (x s) ^ 2 - 2 * μ * ∑ s : S, ρ s * x s + μ ^ 2 * ∑ s : S, ρ s := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexp, hsum, mul_one, ← discreteMean_apply ρ x]
  change _ = ∑ s : S, ρ s * (x s) ^ 2 - 2 * μ * μ + μ ^ 2
  ring

/-- Nonnegativity of `discreteVariance` for probability weights (`0 ≤ ρ s`, `∑ s, ρ s = 1`). -/
theorem discreteVariance_nonneg {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s) (hsum : ∑ s : S, ρ s = 1)
    (x : S → ℝ) : 0 ≤ discreteVariance ρ x := by
  rw [discreteVariance_eq_sum_sq_sub_mean hsum]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hρ s) (sq_nonneg _)

/-- Variance of a constant vector vanishes whenever `∑ s, ρ s = 1`. -/
theorem discreteVariance_const {ρ : S → ℝ} (hsum : ∑ s : S, ρ s = 1) (c : ℝ) :
    discreteVariance ρ (fun _ ↦ c) = 0 := by
  rw [discreteVariance_eq_sum_sq_sub_mean hsum, discreteMean_const hsum]
  simp

/-- Shift invariance of `discreteVariance`: adding a constant `c` preserves variance whenever
`∑ s, ρ s = 1`. -/
theorem discreteVariance_add_const {ρ : S → ℝ} (hsum : ∑ s : S, ρ s = 1)
    (x : S → ℝ) (c : ℝ) :
    discreteVariance ρ (fun s ↦ x s + c) = discreteVariance ρ x := by
  rw [discreteVariance_eq_sum_sq_sub_mean hsum, discreteVariance_eq_sum_sq_sub_mean hsum]
  have hm : discreteMean ρ (fun s ↦ x s + c) = discreteMean ρ x + c := by
    calc discreteMean ρ (fun s ↦ x s + c)
        = discreteMean ρ (x + fun _ ↦ c) := rfl
      _ = discreteMean ρ x + discreteMean ρ (fun _ ↦ c) := discreteMean_add ρ x (fun _ ↦ c)
      _ = discreteMean ρ x + c := by rw [discreteMean_const hsum]
  rw [hm]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Exact quadratic-form combination identity for `discreteVariance`: whenever `a + b = 1`,
`a * discreteVariance ρ x + b * discreteVariance ρ y - discreteVariance ρ (a • x + b • y) =
a * b * discreteVariance ρ (x - y)`. -/
theorem discreteVariance_convex_combo_sub (ρ x y : S → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * discreteVariance ρ x + b * discreteVariance ρ y - discreteVariance ρ (a • x + b • y) =
      a * b * discreteVariance ρ (x - y) := by
  simp only [discreteVariance_apply]
  have hm1 : discreteMean ρ (a • x + b • y) = a * discreteMean ρ x + b * discreteMean ρ y := by
    rw [discreteMean_add, discreteMean_smul, discreteMean_smul]
  have hm2 : discreteMean ρ (x - y) = discreteMean ρ x - discreteMean ρ y := discreteMean_sub ρ x y
  rw [hm1, hm2]
  have hsq : ∑ s : S, ρ s * (a * x s + b * y s) ^ 2 =
      a ^ 2 * ∑ s : S, ρ s * (x s) ^ 2 + 2 * a * b * ∑ s : S, ρ s * x s * y s +
        b ^ 2 * ∑ s : S, ρ s * (y s) ^ 2 := by
    calc ∑ s : S, ρ s * (a * x s + b * y s) ^ 2
        = ∑ s : S, (a ^ 2 * (ρ s * (x s) ^ 2) + 2 * a * b * (ρ s * x s * y s) +
            b ^ 2 * (ρ s * (y s) ^ 2)) := by
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ s : S, a ^ 2 * (ρ s * (x s) ^ 2) + ∑ s : S, 2 * a * b * (ρ s * x s * y s) +
            ∑ s : S, b ^ 2 * (ρ s * (y s) ^ 2) := by
          simp only [Finset.sum_add_distrib]
      _ = a ^ 2 * ∑ s : S, ρ s * (x s) ^ 2 + 2 * a * b * ∑ s : S, ρ s * x s * y s +
            b ^ 2 * ∑ s : S, ρ s * (y s) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsub : ∑ s : S, ρ s * (x s - y s) ^ 2 =
      ∑ s : S, ρ s * (x s) ^ 2 - 2 * ∑ s : S, ρ s * x s * y s + ∑ s : S, ρ s * (y s) ^ 2 := by
    calc ∑ s : S, ρ s * (x s - y s) ^ 2
        = ∑ s : S, (ρ s * (x s) ^ 2 - 2 * (ρ s * x s * y s) + ρ s * (y s) ^ 2) := by
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ s : S, ρ s * (x s) ^ 2 - ∑ s : S, 2 * (ρ s * x s * y s) +
            ∑ s : S, ρ s * (y s) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ s : S, ρ s * (x s) ^ 2 - 2 * ∑ s : S, ρ s * x s * y s +
            ∑ s : S, ρ s * (y s) ^ 2 := by
          rw [← Finset.mul_sum]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsq hsub ⊢
  rw [hsq, hsub]
  have ha : a - a ^ 2 = a * b := by
    calc a - a ^ 2 = a * (a + b) - a ^ 2 := by rw [hab, mul_one]
      _ = a * b := by ring
  have hb : b - b ^ 2 = a * b := by
    calc b - b ^ 2 = b * (a + b) - b ^ 2 := by rw [hab, mul_one]
      _ = a * b := by ring
  have hS : (a - a ^ 2) * ∑ s : S, ρ s * (x s) ^ 2 +
        (b - b ^ 2) * ∑ s : S, ρ s * (y s) ^ 2 =
      a * b * (∑ s : S, ρ s * (x s) ^ 2 + ∑ s : S, ρ s * (y s) ^ 2) := by
    rw [ha, hb]; ring
  calc a * (∑ s : S, ρ s * (x s) ^ 2 - discreteMean ρ x ^ 2) +
        b * (∑ s : S, ρ s * (y s) ^ 2 - discreteMean ρ y ^ 2) -
        (a ^ 2 * ∑ s : S, ρ s * (x s) ^ 2 + 2 * a * b * ∑ s : S, ρ s * x s * y s +
          b ^ 2 * ∑ s : S, ρ s * (y s) ^ 2 - (a * discreteMean ρ x + b * discreteMean ρ y) ^ 2)
      = ((a - a ^ 2) * ∑ s : S, ρ s * (x s) ^ 2 +
          (b - b ^ 2) * ∑ s : S, ρ s * (y s) ^ 2) -
          2 * a * b * ∑ s : S, ρ s * x s * y s -
          (a - a ^ 2) * discreteMean ρ x ^ 2 - (b - b ^ 2) * discreteMean ρ y ^ 2 +
          2 * a * b * discreteMean ρ x * discreteMean ρ y := by ring
    _ = a * b * (∑ s : S, ρ s * (x s) ^ 2 - 2 * ∑ s : S, ρ s * x s * y s +
          ∑ s : S, ρ s * (y s) ^ 2 - (discreteMean ρ x - discreteMean ρ y) ^ 2) := by
          rw [hS, ha, hb]; ring

/-- Global convexity of `discreteVariance ρ` on `S → ℝ` whenever `0 ≤ ρ s` and `∑ s, ρ s = 1`. -/
theorem convexOn_discreteVariance {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s) (hsum : ∑ s : S, ρ s = 1) :
    ConvexOn ℝ Set.univ (discreteVariance ρ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hdiff := discreteVariance_convex_combo_sub ρ x y hab
  have hnn : 0 ≤ a * b * discreteVariance ρ (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (discreteVariance_nonneg hρ hsum (x - y))
  simp only [smul_eq_mul]
  linarith

end DiscreteMeanAndVariance

/-! ### 2. Fréchet derivative, coordinate gradient, and Euler homogeneity -/

section VarianceCalculus

variable {S : Type*} [Fintype S]

/-- Coordinate partial derivative `2 * ρ s * (x s - discreteMean ρ x)` of `discreteVariance ρ`
at `x` along coordinate `s`. -/
@[expose]
def discreteVarianceGrad (ρ x : S → ℝ) (s : S) : ℝ :=
  2 * ρ s * (x s - discreteMean ρ x)

lemma discreteVarianceGrad_def (ρ x : S → ℝ) (s : S) :
    discreteVarianceGrad ρ x s = 2 * ρ s * (x s - discreteMean ρ x) := rfl

lemma discreteVarianceGrad_apply (ρ x : S → ℝ) (s : S) :
    discreteVarianceGrad ρ x s = 2 * ρ s * (x s - discreteMean ρ x) := rfl

/-- Total Fréchet derivative of `discreteVariance ρ` at `x : S → ℝ` as a continuous linear
functional `(S → ℝ) →L[ℝ] ℝ`. -/
@[expose]
def discreteVarianceFDeriv (ρ x : S → ℝ) : (S → ℝ) →L[ℝ] ℝ :=
  ∑ s : S, (discreteVarianceGrad ρ x s) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s

@[simp, grind =]
theorem discreteVarianceFDeriv_apply (ρ x dx : S → ℝ) :
    discreteVarianceFDeriv ρ x dx = ∑ s : S, discreteVarianceGrad ρ x s * dx s := by
  simp [discreteVarianceFDeriv, mul_comm]

/-- Exact Fréchet differentiability of `discreteVariance ρ` on `S → ℝ` for arbitrary weights
`ρ : S → ℝ`. -/
theorem hasFDerivAt_discreteVariance (ρ x : S → ℝ) :
    HasFDerivAt (discreteVariance ρ) (discreteVarianceFDeriv ρ x) x := by
  let projS : S → (S → ℝ) →L[ℝ] ℝ :=
    fun s ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s
  have hcoord : ∀ s : S, HasFDerivAt (fun y : S → ℝ ↦ ρ s * (y s) ^ 2)
      ((2 * ρ s * x s) • projS s) x := fun s ↦ by
    have hp : HasFDerivAt (fun y : S → ℝ ↦ (y s) ^ 2) ((2 • (x s) ^ (2 - 1)) • projS s) x :=
      (projS s).hasFDerivAt.pow 2
    have hsm := hp.const_smul (ρ s)
    refine hsm.congr_fderiv ?_
    ext dx
    simp [projS]
    ring
  have hsum2 : HasFDerivAt (fun y : S → ℝ ↦ ∑ s : S, ρ s * (y s) ^ 2)
      (∑ s : S, (2 * ρ s * x s) • projS s) x :=
    HasFDerivAt.fun_sum fun s _ ↦ hcoord s
  have hmean : HasFDerivAt (discreteMean ρ) (∑ s : S, (ρ s) • projS s) x := by
    change HasFDerivAt (fun y : S → ℝ ↦ ∑ s : S, ρ s * y s) (∑ s : S, (ρ s) • projS s) x
    exact HasFDerivAt.fun_sum fun s _ ↦ ((projS s).hasFDerivAt.const_smul (ρ s)).congr_fderiv
      (by ext dx; simp [projS])
  have hmean2 : HasFDerivAt (fun y : S → ℝ ↦ (discreteMean ρ y) ^ 2)
      ((2 • (discreteMean ρ x) ^ (2 - 1)) • ∑ s : S, (ρ s) • projS s) x :=
    hmean.pow 2
  have hdiff := hsum2.fun_sub hmean2
  refine hdiff.congr_fderiv ?_
  ext dx
  dsimp [projS]
  simp only [FunLike.coe_sub, Pi.sub_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, pow_one, discreteVarianceFDeriv_apply, discreteVarianceGrad_apply,
    discreteMean_apply]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Degree-2 Euler homogeneity identity:
`∑ s, discreteVarianceGrad ρ x s * x s = 2 * discreteVariance ρ x`. -/
theorem sum_discreteVarianceGrad_mul_self (ρ x : S → ℝ) :
    ∑ s : S, discreteVarianceGrad ρ x s * x s = 2 * discreteVariance ρ x := by
  calc ∑ s : S, discreteVarianceGrad ρ x s * x s
      = ∑ s : S, (2 * ρ s * (x s) ^ 2 - 2 * discreteMean ρ x * (ρ s * x s)) := by
        refine Finset.sum_congr rfl fun s _ ↦ by
          rw [discreteVarianceGrad_apply]; ring
    _ = (∑ s : S, 2 * ρ s * (x s) ^ 2) - ∑ s : S, 2 * discreteMean ρ x * (ρ s * x s) := by
        rw [Finset.sum_sub_distrib]
    _ = 2 * ∑ s : S, ρ s * (x s) ^ 2 - 2 * discreteMean ρ x * ∑ s : S, ρ s * x s := by
        have h1 : ∑ s : S, 2 * ρ s * (x s) ^ 2 = 2 * ∑ s : S, ρ s * (x s) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
        have h2 : ∑ s : S, 2 * discreteMean ρ x * (ρ s * x s) =
            2 * discreteMean ρ x * ∑ s : S, ρ s * x s :=
          (Finset.mul_sum _ _ _).symm
        rw [h1, h2]
    _ = 2 * discreteVariance ρ x := by
        rw [discreteVariance_apply, ← discreteMean_apply ρ x]
        ring

end VarianceCalculus

/-! ### 3. Simplified variance perspective cuts -/

section VariancePerspectiveCut

variable {S : Type*} [Fintype S]

/-- Simplified perspective cut of discrete variance at reference point `xBar`, evaluated at
`(x, z)`: `∑ s, discreteVarianceGrad ρ xBar s * x s - discreteVariance ρ xBar * z`. -/
@[expose]
def variancePerspectiveCut (ρ xBar x : S → ℝ) (z : ℝ) : ℝ :=
  ∑ s : S, discreteVarianceGrad ρ xBar s * x s - discreteVariance ρ xBar * z

lemma variancePerspectiveCut_def (ρ xBar x : S → ℝ) (z : ℝ) :
    variancePerspectiveCut ρ xBar x z =
      ∑ s : S, discreteVarianceGrad ρ xBar s * x s - discreteVariance ρ xBar * z := rfl

lemma variancePerspectiveCut_apply (ρ xBar x : S → ℝ) (z : ℝ) :
    variancePerspectiveCut ρ xBar x z =
      ∑ s : S, discreteVarianceGrad ρ xBar s * x s - discreteVariance ρ xBar * z := rfl

/-- At the inactive point `(0, 0)`, every variance perspective cut evaluates to `0`. -/
@[grind =]
lemma variancePerspectiveCut_zero (ρ xBar : S → ℝ) :
    variancePerspectiveCut ρ xBar 0 0 = 0 := by
  simp [variancePerspectiveCut_apply]

/-- At `(x, 1)`, `variancePerspectiveCut` recovers `discreteVariance ρ x`. -/
@[grind =]
theorem variancePerspectiveCut_self_one (ρ x : S → ℝ) :
    variancePerspectiveCut ρ x x 1 = discreteVariance ρ x := by
  rw [variancePerspectiveCut_apply, mul_one, sum_discreteVarianceGrad_mul_self]
  ring

/-- Equivalence between `variancePerspectiveCut` and the general Fréchet perspective cut
`discreteVarianceFDeriv ρ xBar x +
  (discreteVariance ρ xBar - discreteVarianceFDeriv ρ xBar xBar) * z`. -/
theorem variancePerspectiveCut_eq_fderiv (ρ xBar x : S → ℝ) (z : ℝ) :
    variancePerspectiveCut ρ xBar x z =
      discreteVarianceFDeriv ρ xBar x +
        (discreteVariance ρ xBar - discreteVarianceFDeriv ρ xBar xBar) * z := by
  rw [variancePerspectiveCut_apply, discreteVarianceFDeriv_apply, discreteVarianceFDeriv_apply,
    sum_discreteVarianceGrad_mul_self]
  ring

/-- Exact quadratic Bregman remainder identity for `discreteVariance`:
`discreteVariance ρ y - discreteVariance ρ xBar - discreteVarianceFDeriv ρ xBar (y - xBar) =
discreteVariance ρ (y - xBar)`. -/
theorem discreteVariance_sub_tangent_eq (ρ xBar y : S → ℝ) :
    discreteVariance ρ y - discreteVariance ρ xBar - discreteVarianceFDeriv ρ xBar (y - xBar) =
      discreteVariance ρ (y - xBar) := by
  rw [discreteVariance_apply, discreteVariance_apply, discreteVarianceFDeriv_apply,
    discreteVariance_apply, discreteMean_sub]
  have h1 : ∑ s : S, ρ s * (y s - xBar s) ^ 2 =
      ∑ s : S, ρ s * (y s) ^ 2 - 2 * ∑ s : S, ρ s * xBar s * y s +
        ∑ s : S, ρ s * (xBar s) ^ 2 := by
    calc ∑ s : S, ρ s * (y s - xBar s) ^ 2
        = ∑ s : S, (ρ s * (y s) ^ 2 - 2 * (ρ s * xBar s * y s) + ρ s * (xBar s) ^ 2) :=
          Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ s : S, ρ s * (y s) ^ 2 - ∑ s : S, 2 * (ρ s * xBar s * y s) +
            ∑ s : S, ρ s * (xBar s) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ s : S, ρ s * (y s) ^ 2 - 2 * ∑ s : S, ρ s * xBar s * y s +
            ∑ s : S, ρ s * (xBar s) ^ 2 := by rw [← Finset.mul_sum]
  have h2 : ∑ s : S, discreteVarianceGrad ρ xBar s * (y - xBar) s =
      2 * ∑ s : S, ρ s * xBar s * y s - 2 * discreteMean ρ xBar * discreteMean ρ y -
        2 * ∑ s : S, ρ s * (xBar s) ^ 2 + 2 * (discreteMean ρ xBar) ^ 2 := by
    calc ∑ s : S, discreteVarianceGrad ρ xBar s * (y - xBar) s
        = ∑ s : S, (2 * (ρ s * xBar s * y s) - 2 * discreteMean ρ xBar * (ρ s * y s) -
            2 * (ρ s * (xBar s) ^ 2) + 2 * discreteMean ρ xBar * (ρ s * xBar s)) :=
          Finset.sum_congr rfl fun s _ ↦ by
            simp only [discreteVarianceGrad_apply, Pi.sub_apply]; ring
      _ = ∑ s : S, 2 * (ρ s * xBar s * y s) - ∑ s : S, 2 * discreteMean ρ xBar * (ρ s * y s) -
            ∑ s : S, 2 * (ρ s * (xBar s) ^ 2) +
              ∑ s : S, 2 * discreteMean ρ xBar * (ρ s * xBar s) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 2 * ∑ s : S, ρ s * xBar s * y s - 2 * discreteMean ρ xBar * discreteMean ρ y -
            2 * ∑ s : S, ρ s * (xBar s) ^ 2 + 2 * (discreteMean ρ xBar) ^ 2 := by
          simp only [← Finset.mul_sum, discreteMean_apply]; ring
  simp only [Pi.sub_apply] at h1 h2 ⊢
  rw [h1, h2]
  ring

/-- Perspective-cone validity: for `0 < z` and probability weights `ρ`, `variancePerspectiveCut`
underestimates `z * discreteVariance ρ (z⁻¹ • x)`. -/
theorem variancePerspectiveCut_le_of_pos {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (hsum : ∑ s : S, ρ s = 1) (xBar x : S → ℝ) {z : ℝ} (hz : 0 < z) :
    variancePerspectiveCut ρ xBar x z ≤ z * discreteVariance ρ (z⁻¹ • x) := by
  have hrem := discreteVariance_sub_tangent_eq ρ xBar (z⁻¹ • x)
  have hnn : 0 ≤ discreteVariance ρ (z⁻¹ • x - xBar) := discreteVariance_nonneg hρ hsum _
  have htan : discreteVariance ρ xBar +
      discreteVarianceFDeriv ρ xBar (z⁻¹ • x - xBar) ≤ discreteVariance ρ (z⁻¹ • x) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left htan hz.le
  refine le_trans ?_ hmul
  rw [variancePerspectiveCut_eq_fderiv, map_sub, map_smul, smul_eq_mul]
  have hne : z ≠ 0 := hz.ne'
  field_simp [hne]
  linarith

/-- Semicontinuous validity of `variancePerspectiveCut`: whenever `ρ` is a probability weight
vector, `IsBinary z`, and `z = 0 → x = 0`,
`variancePerspectiveCut ρ xBar x z ≤ discreteVariance ρ x`. -/
theorem variancePerspectiveCut_le_discreteVariance {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (hsum : ∑ s : S, ρ s = 1) (xBar x : S → ℝ) {z : ℝ} (hz : IsBinary z)
    (hx0 : z = 0 → x = 0) :
    variancePerspectiveCut ρ xBar x z ≤ discreteVariance ρ x := by
  rcases hz with rfl | rfl
  · rw [hx0 rfl, variancePerspectiveCut_zero]
    exact discreteVariance_nonneg hρ hsum 0
  · simpa using variancePerspectiveCut_le_of_pos hρ hsum xBar x zero_lt_one

end VariancePerspectiveCut

/-! ### 4. Multi-period average variance and separable perspective cuts -/

section AvgPeriodVariance

variable {T' S : Type*} [Fintype T'] [Fintype S]

/-- Multi-period average scenario variance
`(Fintype.card T' : ℝ)⁻¹ * ∑ t', discreteVariance ρ (L t')`. -/
@[expose]
noncomputable def avgPeriodVariance (ρ : S → ℝ) (L : T' → S → ℝ) : ℝ :=
  (Fintype.card T' : ℝ)⁻¹ * ∑ t' : T', discreteVariance ρ (L t')

lemma avgPeriodVariance_def (ρ : S → ℝ) (L : T' → S → ℝ) :
    avgPeriodVariance ρ L = (Fintype.card T' : ℝ)⁻¹ * ∑ t' : T', discreteVariance ρ (L t') := rfl

lemma avgPeriodVariance_apply (ρ : S → ℝ) (L : T' → S → ℝ) :
    avgPeriodVariance ρ L = (Fintype.card T' : ℝ)⁻¹ * ∑ t' : T', discreteVariance ρ (L t') := rfl

/-- Multi-period average scenario variance of the zero array vanishes. -/
lemma avgPeriodVariance_zero (ρ : S → ℝ) : avgPeriodVariance ρ (0 : T' → S → ℝ) = 0 := by
  simp [avgPeriodVariance_apply, discreteVariance_zero]

/-- Nonnegativity of `avgPeriodVariance` under probability weights (`0 ≤ ρ s`, `∑ s, ρ s = 1`). -/
theorem avgPeriodVariance_nonneg {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s) (hsum : ∑ s : S, ρ s = 1)
    (L : T' → S → ℝ) : 0 ≤ avgPeriodVariance ρ L := by
  rw [avgPeriodVariance_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun t' _ ↦ discreteVariance_nonneg hρ hsum (L t'))

/-- Global convexity of `avgPeriodVariance ρ` on `T' → S → ℝ`. -/
theorem convexOn_avgPeriodVariance {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s) (hsum : ∑ s : S, ρ s = 1) :
    ConvexOn ℝ Set.univ (avgPeriodVariance ρ (T' := T')) := by
  refine ⟨convex_univ, fun L₁ _ L₂ _ a b ha hb hab ↦ ?_⟩
  simp only [avgPeriodVariance_apply, smul_eq_mul]
  have hinv : (0 : ℝ) ≤ (Fintype.card T' : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hsumLe : ∑ t' : T', discreteVariance ρ ((a • L₁ + b • L₂) t') ≤
      ∑ t' : T', (a * discreteVariance ρ (L₁ t') + b * discreteVariance ρ (L₂ t')) := by
    refine Finset.sum_le_sum fun t' _ ↦ ?_
    have hpt := (convexOn_discreteVariance hρ hsum).2 (Set.mem_univ (L₁ t'))
      (Set.mem_univ (L₂ t')) ha hb hab
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpt
  calc (Fintype.card T' : ℝ)⁻¹ * ∑ t' : T', discreteVariance ρ ((a • L₁ + b • L₂) t')
      ≤ (Fintype.card T' : ℝ)⁻¹ *
          ∑ t' : T', (a * discreteVariance ρ (L₁ t') + b * discreteVariance ρ (L₂ t')) :=
        mul_le_mul_of_nonneg_left hsumLe hinv
    _ = a * ((Fintype.card T' : ℝ)⁻¹ * ∑ t' : T', discreteVariance ρ (L₁ t')) +
          b * ((Fintype.card T' : ℝ)⁻¹ * ∑ t' : T', discreteVariance ρ (L₂ t')) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

/-- Coordinate partial derivative of `avgPeriodVariance ρ` wrt `(t', s)`:
`(Fintype.card T' : ℝ)⁻¹ * discreteVarianceGrad ρ (L t') s`, depending solely on period `t'`. -/
@[expose]
noncomputable def avgPeriodVariancePartialDeriv (ρ : S → ℝ) (L : T' → S → ℝ) (t' : T') (s : S) :
    ℝ :=
  (Fintype.card T' : ℝ)⁻¹ * discreteVarianceGrad ρ (L t') s

lemma avgPeriodVariancePartialDeriv_def (ρ : S → ℝ) (L : T' → S → ℝ) (t' : T') (s : S) :
    avgPeriodVariancePartialDeriv ρ L t' s =
      (Fintype.card T' : ℝ)⁻¹ * discreteVarianceGrad ρ (L t') s := rfl

lemma avgPeriodVariancePartialDeriv_apply (ρ : S → ℝ) (L : T' → S → ℝ) (t' : T') (s : S) :
    avgPeriodVariancePartialDeriv ρ L t' s =
      (Fintype.card T' : ℝ)⁻¹ * discreteVarianceGrad ρ (L t') s := rfl

/-- Total Fréchet derivative of `avgPeriodVariance ρ` at `L : T' → S → ℝ`. -/
@[expose]
noncomputable def avgPeriodVarianceFDeriv (ρ : S → ℝ) (L : T' → S → ℝ) :
    (T' → S → ℝ) →L[ℝ] ℝ :=
  (Fintype.card T' : ℝ)⁻¹ • ∑ t' : T',
    (discreteVarianceFDeriv ρ (L t')).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T' ↦ (S → ℝ)) t')

@[simp, grind =]
theorem avgPeriodVarianceFDeriv_apply (ρ : S → ℝ) (L dL : T' → S → ℝ) :
    avgPeriodVarianceFDeriv ρ L dL =
      ∑ t' : T', ∑ s : S, avgPeriodVariancePartialDeriv ρ L t' s * dL t' s := by
  simp only [avgPeriodVarianceFDeriv, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    discreteVarianceFDeriv_apply, smul_eq_mul,
    avgPeriodVariancePartialDeriv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- Exact Fréchet differentiability of `avgPeriodVariance ρ` on `T' → S → ℝ`. -/
theorem hasFDerivAt_avgPeriodVariance (ρ : S → ℝ) (L : T' → S → ℝ) :
    HasFDerivAt (avgPeriodVariance ρ) (avgPeriodVarianceFDeriv ρ L) L := by
  have hterm : ∀ t' : T', HasFDerivAt (fun M : T' → S → ℝ ↦ discreteVariance ρ (M t'))
      ((discreteVarianceFDeriv ρ (L t')).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T' ↦ (S → ℝ)) t')) L := fun t' ↦ by
    simpa [Function.comp_def] using (hasFDerivAt_discreteVariance ρ (L t')).comp L
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T' ↦ (S → ℝ)) t').hasFDerivAt
  have hsum : HasFDerivAt (fun M : T' → S → ℝ ↦ ∑ t' : T', discreteVariance ρ (M t'))
      (∑ t' : T', (discreteVarianceFDeriv ρ (L t')).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T' ↦ (S → ℝ)) t')) L :=
    HasFDerivAt.fun_sum fun t' _ ↦ hterm t'
  exact hsum.const_smul (Fintype.card T' : ℝ)⁻¹

/-- Global separable perspective-cut inequality for `avgPeriodVariance`: summing the per-period
perspective cuts over `t' : T'` underestimates `avgPeriodVariance ρ L` whenever each `δ t'` is
binary and `δ t' = 0 → L t' = 0`. -/
theorem avgPeriodVariance_sum_perspectiveCut_le {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (hsum : ∑ s : S, ρ s = 1) (LStar L : T' → S → ℝ) {δ : T' → ℝ}
    (hbin : ∀ t', IsBinary (δ t')) (hzero : ∀ t', δ t' = 0 → L t' = 0) :
    (Fintype.card T' : ℝ)⁻¹ * ∑ t' : T', variancePerspectiveCut ρ (LStar t') (L t') (δ t') ≤
      avgPeriodVariance ρ L := by
  rw [avgPeriodVariance_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t' _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact variancePerspectiveCut_le_discreteVariance hρ hsum (LStar t') (L t') (hbin t') (hzero t')

end AvgPeriodVariance

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2` with uniform probability `ρ = ![1/2, 1/2]`: `![0, 2]` has
variance `1`, constant `![3, 3]` has variance `0`, and `discreteVarianceGrad` at `![0, 2]` equals
`![-1, 1]`. -/
private theorem discreteVariance_fin_two_witness :
    let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ s, 0 ≤ ρ s) ∧
      (∑ s, ρ s = 1) ∧
      discreteVariance ρ ![0, 2] = 1 ∧
      discreteVariance ρ ![3, 3] = 0 ∧
      discreteVarianceGrad ρ ![0, 2] 0 = -1 ∧
      discreteVarianceGrad ρ ![0, 2] 1 = 1 := by
  intro ρ
  refine ⟨fun s ↦ by fin_cases s <;> norm_num [ρ], by simp [ρ]; norm_num, ?_, ?_, ?_, ?_⟩
  · simp [discreteVariance_apply, discreteMean_apply, ρ]; norm_num
  · simp [discreteVariance_apply, discreteMean_apply, ρ]; norm_num
  · simp [discreteVarianceGrad_apply, discreteMean_apply, ρ]
  · simp [discreteVarianceGrad_apply, discreteMean_apply, ρ]; norm_num

/-- Cut validity witness on `Fin 2`: `variancePerspectiveCut` vanishes at `(0, 0)`, matches
variance at `(xBar, 1)`, and provides a valid lower bound on active binary points. -/
private theorem variancePerspectiveCut_fin_two_witness :
    let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    variancePerspectiveCut ρ ![1, 0] 0 0 = 0 ∧
      variancePerspectiveCut ρ ![1, 0] ![1, 0] 1 = 1 / 4 ∧
      variancePerspectiveCut ρ ![1, 0] ![0, 2] 1 ≤ discreteVariance ρ ![0, 2] := by
  intro ρ
  refine ⟨variancePerspectiveCut_zero ρ ![1, 0], ?_, ?_⟩
  · rw [variancePerspectiveCut_self_one]
    simp [discreteVariance_apply, discreteMean_apply, ρ]; norm_num
  · exact variancePerspectiveCut_le_discreteVariance
      (fun s ↦ by fin_cases s <;> norm_num [ρ]) (by simp [ρ]; norm_num) ![1, 0] ![0, 2]
      isBinary_one (fun h ↦ absurd h one_ne_zero)

/-- Single-cut relaxation gap witness on `Fin 2`: the perspective cut at `x̄ = ![1, 0]` for
`Var ≤ 1 / 4` admits `(x, z) = (![0, 2], 1)` (`variancePerspectiveCut = -5/4 ≤ 1/4`), even though
`discreteVariance ρ ![0, 2] = 1 > 1/4`. -/
private theorem variancePerspectiveCut_single_cut_gap_witness :
    let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    discreteVariance ρ ![1, 0] = 1 / 4 ∧
      variancePerspectiveCut ρ ![1, 0] ![0, 2] 1 = -5 / 4 ∧
      variancePerspectiveCut ρ ![1, 0] ![0, 2] 1 ≤ 1 / 4 ∧
      discreteVariance ρ ![0, 2] = 1 ∧
      (1 / 4 : ℝ) < discreteVariance ρ ![0, 2] := by
  intro ρ
  have h1 : discreteVariance ρ ![1, 0] = 1 / 4 := by
    simp [discreteVariance_apply, discreteMean_apply, ρ]; norm_num
  have h2 : variancePerspectiveCut ρ ![1, 0] ![0, 2] 1 = -5 / 4 := by
    simp [variancePerspectiveCut_apply, discreteVarianceGrad_apply, discreteVariance_apply,
      discreteMean_apply, ρ]
    norm_num
  have h3 : discreteVariance ρ ![0, 2] = 1 := by
    simp [discreteVariance_apply, discreteMean_apply, ρ]; norm_num
  exact ⟨h1, h2, by linarith, h3, by linarith⟩

end Witnesses

end PaperLib.Optimization
