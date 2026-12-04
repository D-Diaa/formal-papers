/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Binary Logarithmic Free-Energy Divided Differences and Odd-Order Taylor Series

Reusable analysis of the binary logarithmic free-energy function
$f(z) = z \log z + (1 - z) \log(1 - z)$, its exact first-order divided difference
$$Q(y_1, y_2) = \begin{cases}
  \log y_1 - \log(1 - y_1), & y_1 = y_2, \\
  \dfrac{f(y_1) - f(y_2)}{y_1 - y_2}, & y_1 \ne y_2,
\end{cases}$$
its odd-order symmetric Taylor-difference approximants around the midpoint $y = (y_1 + y_2) / 2$,
the exact convergent power series expansion on $(0, 1)^2$, and uniform geometric and open-square
truncation error bounds.

## Main definitions

- `NumericalAnalysis.DiscreteVariational.logFreeEnergy`: binary logarithmic free-energy
  function $z \log z + (1 - z) \log(1 - z)$, equal to `-Real.binEntropy z`.
- `NumericalAnalysis.DiscreteVariational.logFreeEnergyQuotient`: exact first-order
  divided difference $Q(y_1, y_2)$ of `logFreeEnergy`.
- `NumericalAnalysis.DiscreteVariational.logFreeEnergyTaylorPoly`: even-degree Taylor
  polynomial of degree `2 * S` of `logFreeEnergy`.
- `NumericalAnalysis.DiscreteVariational.logFreeEnergyTaylorQuotient`: odd-order
  symmetric Taylor-difference approximant $Q_S(y_1, y_2)$ around the midpoint $(y_1 + y_2) / 2$.

## Main results

- `NumericalAnalysis.DiscreteVariational.logFreeEnergy_eq_neg_binEntropy`,
  `NumericalAnalysis.DiscreteVariational.strictConvexOn_logFreeEnergy`,
  `NumericalAnalysis.DiscreteVariational.hasDerivAt_logFreeEnergy`,
  `NumericalAnalysis.DiscreteVariational.iteratedDeriv_logFreeEnergy`, and
  `NumericalAnalysis.DiscreteVariational.iteratedDeriv_logFreeEnergy_odd`: analytic,
  convexity, and higher-derivative formulas for `logFreeEnergy` on `(0, 1)`.
- `NumericalAnalysis.DiscreteVariational.logFreeEnergyQuotient_comm`,
  `NumericalAnalysis.DiscreteVariational.logFreeEnergyQuotient_one_sub`, and
  `NumericalAnalysis.DiscreteVariational.sub_mul_logFreeEnergyQuotient`: symmetry,
  reflection antisymmetry, and exact telescoping identity for `logFreeEnergyQuotient`.
- `NumericalAnalysis.DiscreteVariational.logFreeEnergyTaylorQuotient_eq_symmetric_diff`:
  exact reduction of the symmetric Taylor polynomial difference quotient to
  `logFreeEnergyTaylorQuotient`.
- `NumericalAnalysis.DiscreteVariational.hasSum_logFreeEnergyQuotient`,
  `abs_logFreeEnergyQuotient_sub_taylor_le`, `abs_logFreeEnergyQuotient_sub_taylor_le_inv`,
  `abs_logFreeEnergyQuotient_sub_taylor_le_of_mem_Ioo`, and `tendsto_logFreeEnergyTaylorQuotient`:
  exact convergent midpoint odd power series on $(0, 1)^2$, uniform geometric and global $1/S$
  error bounds, anchored open-interval Lipschitz bound, and pointwise convergence as $S \to \infty$.
- `NumericalAnalysis.DiscreteVariational.logFreeEnergyQuotient_quarter_three_quarters`,
  `logFreeEnergyQuotient_half_quarter`, `tendsto_logFreeEnergyQuotient_zero_nhdsGT`, and
  `tendsto_logFreeEnergyTaylor_coeff_nhdsGT_zero`: exact benchmark evaluations and boundary
  divergence asymptotics showing sharpness of $\delta_0 > 0$.

## References

* D. Furihata and T. Matsuo, *Discrete variational derivative method—A structure-preserving
  numerical method for partial differential equations*, Sugaku Expositions **31** (2018),
  193–215, `doi:10.1090/suga/435`.
* E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration*, Springer Series in
  Computational Mathematics **31**, Springer-Verlag, Berlin, 2002,
  `doi:10.1007/978-3-662-05018-7`, ISBN `978-3-540-43003-2`.
* M. J. D. Powell, *Approximation Theory and Methods*, Cambridge University Press, 1981,
  `doi:10.1017/cbo9781139171502`, ISBN `978-0-521-29514-7`.

## Tags

binary entropy, logarithmic free energy, divided difference, Taylor approximation
-/

public section

open Filter Set
open scoped BigOperators Nat Topology

namespace NumericalAnalysis.DiscreteVariational

/-! ### 1. Binary Logarithmic Free-Energy Function -/

section LogFreeEnergy

/-- Binary logarithmic free-energy function $f(z) = z \log z + (1 - z) \log(1 - z)$, equal to the
negative of `Real.binEntropy z`. -/
@[expose] noncomputable def logFreeEnergy (z : ℝ) : ℝ :=
  z * Real.log z + (1 - z) * Real.log (1 - z)

/-- Definitional expansion of `logFreeEnergy`. -/
theorem logFreeEnergy_def (z : ℝ) :
    logFreeEnergy z = z * Real.log z + (1 - z) * Real.log (1 - z) :=
  rfl

/-- `logFreeEnergy` is the negative of Mathlib's `Real.binEntropy`. -/
theorem logFreeEnergy_eq_neg_binEntropy (z : ℝ) :
    logFreeEnergy z = -Real.binEntropy z := by
  rw [logFreeEnergy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  ring

/-- Functional equality `logFreeEnergy = fun z ↦ -Real.binEntropy z`. -/
theorem logFreeEnergy_eq_neg_binEntropy' :
    logFreeEnergy = fun z ↦ -Real.binEntropy z :=
  funext logFreeEnergy_eq_neg_binEntropy

@[simp]
theorem logFreeEnergy_zero : logFreeEnergy 0 = 0 := by
  simp [logFreeEnergy_def]

@[simp]
theorem logFreeEnergy_one : logFreeEnergy 1 = 0 := by
  simp [logFreeEnergy_def]

@[simp]
theorem logFreeEnergy_two_inv : logFreeEnergy (2⁻¹ : ℝ) = -Real.log 2 := by
  simp [logFreeEnergy_eq_neg_binEntropy]

/-- Reflection symmetry `logFreeEnergy (1 - z) = logFreeEnergy z`. -/
@[simp]
theorem logFreeEnergy_one_sub (z : ℝ) : logFreeEnergy (1 - z) = logFreeEnergy z := by
  simp [logFreeEnergy_eq_neg_binEntropy]

/-- Nonpositivity of `logFreeEnergy` on `[0, 1]`. -/
theorem logFreeEnergy_nonpos {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    logFreeEnergy z ≤ 0 := by
  rw [logFreeEnergy_eq_neg_binEntropy, neg_nonpos]
  exact Real.binEntropy_nonneg hz₀ hz₁

/-- Strict negativity of `logFreeEnergy` on `(0, 1)`. -/
theorem logFreeEnergy_neg {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) :
    logFreeEnergy z < 0 := by
  rw [logFreeEnergy_eq_neg_binEntropy, neg_lt_zero]
  exact Real.binEntropy_pos hz₀ hz₁

/-- Global lower bound `logFreeEnergy z ≥ -Real.log 2`. -/
theorem logFreeEnergy_ge_neg_log_two (z : ℝ) : -Real.log 2 ≤ logFreeEnergy z := by
  rw [logFreeEnergy_eq_neg_binEntropy]
  exact neg_le_neg Real.binEntropy_le_log_two

/-- `logFreeEnergy` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_logFreeEnergy : Continuous logFreeEnergy := by
  rw [logFreeEnergy_eq_neg_binEntropy']
  exact Real.binEntropy_continuous.neg

/-- `logFreeEnergy` is strictly convex on `[0, 1]`. -/
theorem strictConvexOn_logFreeEnergy : StrictConvexOn ℝ (Icc 0 1) logFreeEnergy := by
  rw [logFreeEnergy_eq_neg_binEntropy']
  exact Real.strictConcave_binEntropy.neg

/-- `logFreeEnergy` is convex on `[0, 1]`. -/
theorem convexOn_logFreeEnergy : ConvexOn ℝ (Icc 0 1) logFreeEnergy :=
  strictConvexOn_logFreeEnergy.convexOn

/-- First derivative of `logFreeEnergy` at interior points `z ∈ (0, 1)`. -/
theorem hasDerivAt_logFreeEnergy {z : ℝ} (hz : z ∈ Ioo 0 1) :
    HasDerivAt logFreeEnergy (Real.log z - Real.log (1 - z)) z := by
  rw [logFreeEnergy_eq_neg_binEntropy']
  convert (Real.hasDerivAt_binEntropy hz.1.ne' hz.2.ne).fun_neg using 1
  ring

/-- First derivative of `logFreeEnergy` everywhere using Mathlib's `deriv` conventions. -/
theorem deriv_logFreeEnergy (z : ℝ) :
    deriv logFreeEnergy z = Real.log z - Real.log (1 - z) := by
  rw [logFreeEnergy_eq_neg_binEntropy', deriv.fun_neg, Real.deriv_binEntropy]
  ring

private theorem deriv_logFreeEnergy_fun :
    deriv logFreeEnergy = fun z ↦ Real.log z - Real.log (1 - z) :=
  funext deriv_logFreeEnergy

private theorem hasDerivAt_log_sub_log_one_sub {z : ℝ} (hz : z ∈ Ioo 0 1) :
    HasDerivAt (fun w ↦ Real.log w - Real.log (1 - w)) (z⁻¹ + (1 - z)⁻¹) z := by
  have hz0 : z ≠ 0 := hz.1.ne'
  have hz1 : 1 - z ≠ 0 := (sub_pos.mpr hz.2).ne'
  have h1 : HasDerivAt (fun w ↦ Real.log w) z⁻¹ z := Real.hasDerivAt_log hz0
  have h2 : HasDerivAt (fun w ↦ Real.log (1 - w)) ((1 - z)⁻¹ * (-1)) z := by
    have hsub : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
    exact (Real.hasDerivAt_log hz1).comp z hsub
  convert h1.sub h2 using 1
  ring

private theorem eventuallyEq_deriv_log_sub_log_one_sub {z : ℝ} (hz : z ∈ Ioo 0 1) :
    deriv (fun w ↦ Real.log w - Real.log (1 - w)) =ᶠ[𝓝 z] fun w ↦ w⁻¹ + (1 - w)⁻¹ := by
  filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
  exact (hasDerivAt_log_sub_log_one_sub hw).deriv

/-- Higher derivatives of `logFreeEnergy` on `(0, 1)` of order `n + 2`. -/
theorem iteratedDeriv_logFreeEnergy (n : ℕ) {z : ℝ} (hz : z ∈ Ioo 0 1) :
    iteratedDeriv (n + 2) logFreeEnergy z =
      (n ! : ℝ) * ((-1) ^ n * z⁻¹ ^ (n + 1) + (1 - z)⁻¹ ^ (n + 1)) := by
  rw [show n + 2 = (n + 1) + 1 by ring, iteratedDeriv_succ', deriv_logFreeEnergy_fun]
  rw [iteratedDeriv_succ']
  rw [(eventuallyEq_deriv_log_sub_log_one_sub hz).iteratedDeriv_eq n]
  have hz0 : z ≠ 0 := hz.1.ne'
  have hz1 : 1 - z ≠ 0 := (sub_pos.mpr hz.2).ne'
  have hcd1 : ContDiffAt ℝ n (fun w : ℝ ↦ w⁻¹) z :=
    (contDiffAt_id.inv hz0).of_le (by exact_mod_cast le_top)
  have hcd2 : ContDiffAt ℝ n (fun w : ℝ ↦ (1 - w)⁻¹) z :=
    ((contDiffAt_const.sub contDiffAt_id).inv hz1).of_le (by exact_mod_cast le_top)
  change iteratedDeriv n ((fun w : ℝ ↦ w⁻¹) + (fun w : ℝ ↦ (1 - w)⁻¹)) z = _
  rw [iteratedDeriv_add hcd1 hcd2]
  have h1 : iteratedDeriv n (fun w : ℝ ↦ w⁻¹) z = (-1) ^ n * (n ! : ℝ) * z⁻¹ ^ (n + 1) := by
    rw [iteratedDeriv_eq_iterate, iter_deriv_inv]
    rw [show (-1 - n : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_pow]
  have h2 : iteratedDeriv n (fun w : ℝ ↦ (1 - w)⁻¹) z = (n ! : ℝ) * (1 - z)⁻¹ ^ (n + 1) := by
    have hcomp := congrFun (iteratedDeriv_comp_const_sub n (fun w : ℝ ↦ w⁻¹) 1) z
    rw [hcomp, iteratedDeriv_eq_iterate, iter_deriv_inv]
    rw [show (-1 - n : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      ← inv_pow]
    simp only [smul_eq_mul]
    calc
      (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (n ! : ℝ) * (1 - z)⁻¹ ^ (n + 1))
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (n ! : ℝ) * (1 - z)⁻¹ ^ (n + 1) := by ring
      _ = (n ! : ℝ) * (1 - z)⁻¹ ^ (n + 1) := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [h1, h2]
  ring

/-- Odd-order derivatives of `logFreeEnergy` on `(0, 1)` for order `2 * k + 1` with `k ≥ 1`. -/
theorem iteratedDeriv_logFreeEnergy_odd {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : z ∈ Ioo 0 1) :
    iteratedDeriv (2 * k + 1) logFreeEnergy z =
      ((2 * k - 1)! : ℝ) * ((1 - z)⁻¹ ^ (2 * k) - z⁻¹ ^ (2 * k)) := by
  have hk_eq : 2 * k + 1 = (2 * k - 1) + 2 := by omega
  have hpow : 2 * k - 1 + 1 = 2 * k := by omega
  have hodd : Odd (2 * k - 1) := by
    refine ⟨k - 1, ?_⟩
    omega
  rw [hk_eq, iteratedDeriv_logFreeEnergy (2 * k - 1) hz, hpow, hodd.neg_one_pow]
  ring

end LogFreeEnergy

/-! ### 2. Exact First-Order Divided Difference -/

section DividedDifference

/-- Exact first-order divided difference of `logFreeEnergy`:
$$Q(y_1, y_2) = \begin{cases}
  \log y_1 - \log(1 - y_1), & y_1 = y_2, \\
  \dfrac{f(y_1) - f(y_2)}{y_1 - y_2}, & y_1 \ne y_2.
\end{cases}$$ -/
@[expose] noncomputable def logFreeEnergyQuotient (y₁ y₂ : ℝ) : ℝ :=
  if y₁ = y₂ then Real.log y₁ - Real.log (1 - y₁)
  else (logFreeEnergy y₁ - logFreeEnergy y₂) / (y₁ - y₂)

/-- Definitional expansion of `logFreeEnergyQuotient`. -/
theorem logFreeEnergyQuotient_def (y₁ y₂ : ℝ) :
    logFreeEnergyQuotient y₁ y₂ =
      if y₁ = y₂ then Real.log y₁ - Real.log (1 - y₁)
      else (logFreeEnergy y₁ - logFreeEnergy y₂) / (y₁ - y₂) :=
  rfl

/-- Diagonal specialization of `logFreeEnergyQuotient`. -/
@[simp]
theorem logFreeEnergyQuotient_self (y : ℝ) :
    logFreeEnergyQuotient y y = Real.log y - Real.log (1 - y) := by
  simp [logFreeEnergyQuotient_def]

/-- Off-diagonal formula for `logFreeEnergyQuotient`. -/
theorem logFreeEnergyQuotient_of_ne {y₁ y₂ : ℝ} (h : y₁ ≠ y₂) :
    logFreeEnergyQuotient y₁ y₂ = (logFreeEnergy y₁ - logFreeEnergy y₂) / (y₁ - y₂) := by
  simp [logFreeEnergyQuotient_def, h]

/-- Symmetry of the divided difference
`logFreeEnergyQuotient y₁ y₂ = logFreeEnergyQuotient y₂ y₁`. -/
theorem logFreeEnergyQuotient_comm (y₁ y₂ : ℝ) :
    logFreeEnergyQuotient y₁ y₂ = logFreeEnergyQuotient y₂ y₁ := by
  by_cases h : y₁ = y₂
  · subst h
    rfl
  · rw [logFreeEnergyQuotient_of_ne h, logFreeEnergyQuotient_of_ne (Ne.symm h)]
    rw [← neg_div_neg_eq, neg_sub, neg_sub]

/-- Reflection antisymmetry
`logFreeEnergyQuotient (1 - y₁) (1 - y₂) = -logFreeEnergyQuotient y₁ y₂`. -/
@[simp]
theorem logFreeEnergyQuotient_one_sub (y₁ y₂ : ℝ) :
    logFreeEnergyQuotient (1 - y₁) (1 - y₂) = -logFreeEnergyQuotient y₁ y₂ := by
  by_cases h : y₁ = y₂
  · subst h
    simp [logFreeEnergyQuotient_self, sub_sub_cancel]
  · have h' : 1 - y₁ ≠ 1 - y₂ := fun heq ↦ h (by linarith)
    rw [logFreeEnergyQuotient_of_ne h', logFreeEnergyQuotient_of_ne h]
    rw [logFreeEnergy_one_sub, logFreeEnergy_one_sub]
    have hsub : (1 - y₁) - (1 - y₂) = -(y₁ - y₂) := by ring
    rw [hsub, div_neg]

/-- Exact telescoping identity `(y₁ - y₂) * logFreeEnergyQuotient y₁ y₂ = logFreeEnergy y₁ -
logFreeEnergy y₂` for all `y₁, y₂ : ℝ`. -/
theorem sub_mul_logFreeEnergyQuotient (y₁ y₂ : ℝ) :
    (y₁ - y₂) * logFreeEnergyQuotient y₁ y₂ = logFreeEnergy y₁ - logFreeEnergy y₂ := by
  by_cases h : y₁ = y₂
  · subst h
    simp
  · rw [logFreeEnergyQuotient_of_ne h]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr h)

end DividedDifference

/-! ### 3. Odd-Order Taylor Approximation of the Divided Difference -/

section TaylorApproximation

/-- Taylor polynomial of degree `2 * S` of `logFreeEnergy` centered at `y` with increment `δ`:
$$P_S(y, \delta) = f(y) + \sum_{s=1}^{2S} \frac{\delta^s}{s!} f^{(s)}(y).$$ -/
@[expose] noncomputable def logFreeEnergyTaylorPoly (S : ℕ) (y δ : ℝ) : ℝ :=
  logFreeEnergy y +
    ∑ s ∈ Finset.Icc 1 (2 * S), (δ ^ s / (s ! : ℝ)) * iteratedDeriv s logFreeEnergy y

/-- Definitional expansion of `logFreeEnergyTaylorPoly`. -/
theorem logFreeEnergyTaylorPoly_def (S : ℕ) (y δ : ℝ) :
    logFreeEnergyTaylorPoly S y δ =
      logFreeEnergy y +
        ∑ s ∈ Finset.Icc 1 (2 * S), (δ ^ s / (s ! : ℝ)) * iteratedDeriv s logFreeEnergy y :=
  rfl

/-- Odd-order Taylor approximation `Q_S(y₁, y₂)` of `logFreeEnergyQuotient y₁ y₂` around the
midpoint `y = (y₁ + y₂) / 2` with half-difference `d = (y₂ - y₁) / 2`:
$$Q_S(y_1, y_2) = \log y - \log(1 - y)
  + \sum_{k=1}^{S-1} \frac{1}{2k(2k+1)}
    \left(\left(\frac{d}{1 - y}\right)^{2k} - \left(\frac{d}{y}\right)^{2k}\right).$$ -/
@[expose] noncomputable def logFreeEnergyTaylorQuotient (S : ℕ) (y₁ y₂ : ℝ) : ℝ :=
  (Real.log ((y₁ + y₂) / 2) - Real.log (1 - (y₁ + y₂) / 2)) +
    ∑ k ∈ Finset.Ico 1 S,
      (1 / ((2 * k : ℝ) * (2 * k + 1))) *
        ((((y₂ - y₁) / 2) / (1 - (y₁ + y₂) / 2)) ^ (2 * k) -
          (((y₂ - y₁) / 2) / ((y₁ + y₂) / 2)) ^ (2 * k))

/-- Definitional expansion of `logFreeEnergyTaylorQuotient`. -/
theorem logFreeEnergyTaylorQuotient_def (S : ℕ) (y₁ y₂ : ℝ) :
    logFreeEnergyTaylorQuotient S y₁ y₂ =
      (Real.log ((y₁ + y₂) / 2) - Real.log (1 - (y₁ + y₂) / 2)) +
        ∑ k ∈ Finset.Ico 1 S,
          (1 / ((2 * k : ℝ) * (2 * k + 1))) *
            ((((y₂ - y₁) / 2) / (1 - (y₁ + y₂) / 2)) ^ (2 * k) -
              (((y₂ - y₁) / 2) / ((y₁ + y₂) / 2)) ^ (2 * k)) :=
  rfl

/-- Diagonal specialization of `logFreeEnergyTaylorQuotient`: for all `S : ℕ` and `y : ℝ`,
`logFreeEnergyTaylorQuotient S y y = Real.log y - Real.log (1 - y)`. -/
@[simp]
theorem logFreeEnergyTaylorQuotient_self (S : ℕ) (y : ℝ) :
    logFreeEnergyTaylorQuotient S y y = Real.log y - Real.log (1 - y) := by
  rw [logFreeEnergyTaylorQuotient_def]
  have hmid : (y + y) / 2 = y := by ring
  have hdiff : (y - y) / 2 = 0 := by ring
  rw [hmid, hdiff]
  have hsum : ∑ k ∈ Finset.Ico 1 S,
      (1 / ((2 * k : ℝ) * (2 * k + 1))) *
        ((0 / (1 - y)) ^ (2 * k) - (0 / y) ^ (2 * k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk2 : 2 * k ≠ 0 := by omega
    simp [zero_div, zero_pow hk2]
  rw [hsum, add_zero]

/-- Symmetry `logFreeEnergyTaylorQuotient S y₁ y₂ = logFreeEnergyTaylorQuotient S y₂ y₁`. -/
theorem logFreeEnergyTaylorQuotient_comm (S : ℕ) (y₁ y₂ : ℝ) :
    logFreeEnergyTaylorQuotient S y₁ y₂ = logFreeEnergyTaylorQuotient S y₂ y₁ := by
  rw [logFreeEnergyTaylorQuotient_def, logFreeEnergyTaylorQuotient_def, add_comm y₁ y₂]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heven : Even (2 * k) := ⟨k, two_mul k⟩
  have h1 : (((y₂ - y₁) / 2) / (1 - (y₂ + y₁) / 2)) ^ (2 * k) =
      (((y₁ - y₂) / 2) / (1 - (y₂ + y₁) / 2)) ^ (2 * k) := by
    rw [show (y₂ - y₁) / 2 / (1 - (y₂ + y₁) / 2) =
      -((y₁ - y₂) / 2 / (1 - (y₂ + y₁) / 2)) by ring, heven.neg_pow]
  have h2 : (((y₂ - y₁) / 2) / ((y₂ + y₁) / 2)) ^ (2 * k) =
      (((y₁ - y₂) / 2) / ((y₂ + y₁) / 2)) ^ (2 * k) := by
    rw [show (y₂ - y₁) / 2 / ((y₂ + y₁) / 2) =
      -((y₁ - y₂) / 2 / ((y₂ + y₁) / 2)) by ring, heven.neg_pow]
  rw [h1, h2]

/-- Reflection antisymmetry
`logFreeEnergyTaylorQuotient S (1 - y₁) (1 - y₂) = -logFreeEnergyTaylorQuotient S y₁ y₂`. -/
@[simp]
theorem logFreeEnergyTaylorQuotient_one_sub (S : ℕ) (y₁ y₂ : ℝ) :
    logFreeEnergyTaylorQuotient S (1 - y₁) (1 - y₂) = -logFreeEnergyTaylorQuotient S y₁ y₂ := by
  rw [logFreeEnergyTaylorQuotient_def, logFreeEnergyTaylorQuotient_def]
  have hmid : ((1 - y₁) + (1 - y₂)) / 2 = 1 - (y₁ + y₂) / 2 := by ring
  have hsubmid : 1 - (1 - (y₁ + y₂) / 2) = (y₁ + y₂) / 2 := by ring
  have hdiff : ((1 - y₂) - (1 - y₁)) / 2 = -((y₂ - y₁) / 2) := by ring
  rw [hmid, hsubmid, hdiff, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heven : Even (2 * k) := ⟨k, two_mul k⟩
    rw [neg_div, heven.neg_pow, neg_div, heven.neg_pow]
    ring

private theorem sum_Icc_even_odd_diff (S : ℕ) (δ : ℝ) (A : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 (2 * S), (δ ^ s - (-δ) ^ s) * A s =
      ∑ k ∈ Finset.range S, 2 * δ ^ (2 * k + 1) * A (2 * k + 1) := by
  induction S with
  | zero => simp
  | succ S ih =>
    have hsplit : Finset.Icc 1 (2 * (S + 1)) =
        insert (2 * S + 2) (insert (2 * S + 1) (Finset.Icc 1 (2 * S))) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (2 * S + 1) ∉ Finset.Icc 1 (2 * S) := by
      simp [Finset.mem_Icc]
    have hnot2 : (2 * S + 2) ∉ insert (2 * S + 1) (Finset.Icc 1 (2 * S)) := by
      simp [Finset.mem_insert, Finset.mem_Icc]
    rw [hsplit, Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih]
    have heven : (-δ) ^ (2 * S + 2) = δ ^ (2 * S + 2) :=
      Even.neg_pow ⟨S + 1, two_mul (S + 1)⟩ δ
    have hodd : (-δ) ^ (2 * S + 1) = -(δ ^ (2 * S + 1)) :=
      Odd.neg_pow ⟨S, rfl⟩ δ
    rw [heven, hodd, sub_self, zero_mul, zero_add, Finset.sum_range_succ]
    ring

private theorem taylor_term_algebra {k : ℕ} (hk : 1 ≤ k) {y δ : ℝ} (hδ : δ ≠ 0) (hy0 : y ≠ 0)
    (hy1 : 1 - y ≠ 0) :
    (2 * δ ^ (2 * k + 1) *
      ((((2 * k - 1)! : ℝ) * ((1 - y)⁻¹ ^ (2 * k) - y⁻¹ ^ (2 * k))) / ((2 * k + 1)! : ℝ))) *
      (2 * δ)⁻¹ =
      (1 / ((2 * k : ℝ) * (2 * k + 1))) * ((δ / (1 - y)) ^ (2 * k) - (δ / y) ^ (2 * k)) := by
  have hfact : ((2 * k + 1)! : ℝ) = (2 * k + 1 : ℝ) * (2 * k : ℝ) * ((2 * k - 1)! : ℝ) := by
    have hsucc : 2 * k = (2 * k - 1) + 1 := by omega
    rw [Nat.factorial_succ]
    conv_lhs => rhs; rw [hsucc, Nat.factorial_succ]
    push_cast
    have hk_eq : (↑(2 * k - 1) : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast hsucc.symm
    rw [hk_eq]
    ring
  have hfact_ne : ((2 * k - 1)! : ℝ) ≠ 0 := by positivity
  have h2k_ne : (2 * k : ℝ) ≠ 0 := by positivity
  have h2k1_ne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
  rw [← div_eq_mul_inv, hfact, pow_succ, inv_pow, inv_pow, div_pow, div_pow]
  field_simp [hδ, hfact_ne, h2k_ne, h2k1_ne, hy0, hy1]

/-- Symmetric difference of the degree-`2S` Taylor polynomials around `y = (y₁ + y₂) / 2` with
step `δ = (y₂ - y₁) / 2` equals the odd-order Taylor quotient `logFreeEnergyTaylorQuotient S y₁ y₂`.
-/
theorem logFreeEnergyTaylorQuotient_eq_symmetric_diff {S : ℕ} (hS : 1 ≤ S)
    {y₁ y₂ : ℝ} (hy_ne : y₁ ≠ y₂) (hy_mid : (y₁ + y₂) / 2 ∈ Ioo 0 1) :
    (logFreeEnergyTaylorPoly S ((y₁ + y₂) / 2) ((y₂ - y₁) / 2) -
      logFreeEnergyTaylorPoly S ((y₁ + y₂) / 2) (-((y₂ - y₁) / 2))) /
        (2 * ((y₂ - y₁) / 2)) =
      logFreeEnergyTaylorQuotient S y₁ y₂ := by
  set y := (y₁ + y₂) / 2
  set δ := (y₂ - y₁) / 2
  have hδ : δ ≠ 0 := by
    dsimp [δ]
    intro h0
    apply hy_ne
    linarith
  have hnum : logFreeEnergyTaylorPoly S y δ - logFreeEnergyTaylorPoly S y (-δ) =
      ∑ k ∈ Finset.range S,
        2 * δ ^ (2 * k + 1) * (iteratedDeriv (2 * k + 1) logFreeEnergy y / ((2 * k + 1)! : ℝ)) := by
    rw [logFreeEnergyTaylorPoly_def, logFreeEnergyTaylorPoly_def]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hterm : ∑ s ∈ Finset.Icc 1 (2 * S),
        ((δ ^ s / (s ! : ℝ)) * iteratedDeriv s logFreeEnergy y -
          ((-δ) ^ s / (s ! : ℝ)) * iteratedDeriv s logFreeEnergy y) =
        ∑ s ∈ Finset.Icc 1 (2 * S),
          (δ ^ s - (-δ) ^ s) * (iteratedDeriv s logFreeEnergy y / (s ! : ℝ)) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hterm]
    exact sum_Icc_even_odd_diff S δ (fun s ↦ iteratedDeriv s logFreeEnergy y / (s ! : ℝ))
  rw [hnum, div_eq_mul_inv, Finset.sum_mul]
  have hsplit : Finset.range S = insert 0 (Finset.Ico 1 S) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot0 : (0 : ℕ) ∉ Finset.Ico 1 S := by simp
  rw [hsplit, Finset.sum_insert hnot0]
  have h0 : (2 * δ ^ (2 * 0 + 1) *
      (iteratedDeriv (2 * 0 + 1) logFreeEnergy y / ((2 * 0 + 1)! : ℝ))) * (2 * δ)⁻¹ =
      Real.log y - Real.log (1 - y) := by
    simp only [mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      iteratedDeriv_one, deriv_logFreeEnergy]
    field_simp [hδ]
  rw [h0, logFreeEnergyTaylorQuotient_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  rw [iteratedDeriv_logFreeEnergy_odd hk1 hy_mid]
  exact taylor_term_algebra hk1 hδ hy_mid.1.ne' (sub_pos.mpr hy_mid.2).ne'

end TaylorApproximation

/-! ### 4. Exact Infinite Series and Uniform Geometric Error Bound -/

section SeriesAndErrorBound

private theorem hasSum_mul_log_symmetric {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦
      if k = 0 then (2 : ℝ) * t else -(2 : ℝ) * t ^ (2 * k + 1) / ((2 * k : ℝ) * (2 * k + 1)))
      ((1 + t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t)) := by
  have h1 : HasSum (fun k : ℕ ↦ (2 : ℝ) * (1 / (2 * k + 1)) * t ^ (2 * k + 1))
      (Real.log (1 + t) - Real.log (1 - t)) := Real.hasSum_log_sub_log_of_abs_lt_one ht
  have hlog_add : HasSum (fun n : ℕ ↦ (-t) ^ (n + 1) / (n + 1) + t ^ (n + 1) / (n + 1))
      (-Real.log (1 + t) - Real.log (1 - t)) := by
    have ha := Real.hasSum_pow_div_log_of_abs_lt_one (x := -t) (by rwa [abs_neg])
    have hb := Real.hasSum_pow_div_log_of_abs_lt_one ht
    convert ha.add hb using 1
    ring_nf
  have hlog_even : HasSum (fun k : ℕ ↦ (2 : ℝ) * t ^ (2 * k + 2) / (2 * k + 2))
      (-(Real.log (1 + t) + Real.log (1 - t))) := by
    set term := fun n : ℕ ↦ (-t) ^ (n + 1) / ((n : ℝ) + 1) + t ^ (n + 1) / ((n : ℝ) + 1)
    have hcomp : term ∘ (fun k ↦ 2 * k + 1) =
        fun k : ℕ ↦ (2 : ℝ) * t ^ (2 * k + 2) / (2 * k + 2) := by
      ext k
      dsimp [term]
      have heven : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      rw [heven.neg_pow]
      push_cast
      ring
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := by
      intro a b hab
      dsimp at hab
      omega
    rw [← hcomp, hinj.hasSum_iff]
    · convert hlog_add using 1
      ring
    · intro m hm
      have hevenm : Even m := by
        by_contra hodd
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
        exact hm ⟨k, hk.symm⟩
      have hoddm : Odd (m + 1) := hevenm.add_one
      dsimp [term]
      rw [hoddm.neg_pow]
      ring
  have htlog_even : HasSum (fun k : ℕ ↦ (2 : ℝ) * t ^ (2 * k + 3) / (2 * k + 2))
      (-(t * (Real.log (1 + t) + Real.log (1 - t)))) := by
    convert hlog_even.mul_left t using 1
    · ext k
      ring
    · ring
  have hshift := (hasSum_nat_add_iff' 1).mpr h1
  have h1_shift : HasSum (fun k : ℕ ↦ (2 : ℝ) * t ^ (2 * k + 3) / (2 * k + 3))
      (Real.log (1 + t) - Real.log (1 - t) - 2 * t) := by
    convert hshift using 1
    · ext k
      push_cast
      ring
    · simp
  have hcomb := h1_shift.sub htlog_even
  have hcomb_simp : HasSum (fun k : ℕ ↦
      -(2 : ℝ) * t ^ (2 * (k + 1) + 1) / ((2 * (k + 1) : ℝ) * (2 * (k + 1) + 1)))
      (((1 + t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t)) - 2 * t) := by
    convert hcomb using 1
    · ext k
      have hnz1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have hnz2 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hnz1, hnz2]
      ring
    · ring
  set g : ℕ → ℝ := fun m ↦
    if m = 0 then (2 : ℝ) * t else -(2 : ℝ) * t ^ (2 * m + 1) / ((2 * m : ℝ) * (2 * m + 1))
  have hcomb_g : HasSum (fun k : ℕ ↦ g (k + 1))
      (((1 + t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t)) - 2 * t) := by
    convert hcomb_simp using 1
    ext k
    simp [g]
  rw [hasSum_nat_add_iff 1] at hcomb_g
  convert hcomb_g using 1
  simp [g]

private theorem hasSum_mul_log_symmetric_div {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) :
    HasSum (fun k : ℕ ↦
      if k = 0 then (1 : ℝ) else -(t ^ (2 * k)) / ((2 * k : ℝ) * (2 * k + 1)))
      (((1 + t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t)) / (2 * t)) := by
  have hs := (hasSum_mul_log_symmetric ht).mul_left (2 * t)⁻¹
  convert hs using 1
  · ext k
    rcases k with _ | k
    · simp only [↓reduceIte]
      field_simp [ht0]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht0
      have hpow : t ^ (2 * (k + 1) + 1) = t * t ^ (2 * (k + 1)) := by
        rw [pow_succ']
      rw [hpow]
      field_simp [h2t]
  · rw [div_eq_inv_mul]

/-- Exact convergent infinite series representation of `logFreeEnergyQuotient y₁ y₂` for all
interior points `y₁, y₂ ∈ (0, 1)`. -/
theorem hasSum_logFreeEnergyQuotient {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Ioo 0 1) (hy₂ : y₂ ∈ Ioo 0 1) :
    HasSum
      (fun k : ℕ ↦
        if k = 0 then Real.log ((y₁ + y₂) / 2) - Real.log (1 - (y₁ + y₂) / 2)
        else (1 / ((2 * k : ℝ) * (2 * k + 1))) *
          ((((y₂ - y₁) / 2) / (1 - (y₁ + y₂) / 2)) ^ (2 * k) -
            (((y₂ - y₁) / 2) / ((y₁ + y₂) / 2)) ^ (2 * k)))
      (logFreeEnergyQuotient y₁ y₂) := by
  set y := (y₁ + y₂) / 2
  set d := (y₂ - y₁) / 2
  by_cases h : y₁ = y₂
  · subst h
    have hy : y = y₁ := by dsimp [y]; ring
    have hd : d = 0 := by dsimp [d]; ring
    rw [hy, hd, logFreeEnergyQuotient_self]
    have hzero : (fun k : ℕ ↦
        if k = 0 then Real.log y₁ - Real.log (1 - y₁)
        else (1 / ((2 * k : ℝ) * (2 * k + 1))) *
          ((0 / (1 - y₁)) ^ (2 * k) - (0 / y₁) ^ (2 * k))) =
        fun k : ℕ ↦ if k = 0 then Real.log y₁ - Real.log (1 - y₁) else 0 := by
      ext k
      rcases k with _ | k
      · simp
      · have hne : 2 * (k + 1) ≠ 0 := by omega
        simp [zero_div, zero_pow hne]
    rw [hzero]
    exact hasSum_ite_eq 0 (Real.log y₁ - Real.log (1 - y₁))
  · have hy0 : 0 < y := by dsimp [y]; linarith [hy₁.1, hy₂.1]
    have hy1 : 0 < 1 - y := by dsimp [y]; linarith [hy₁.2, hy₂.2]
    have hd0 : d ≠ 0 := by
      dsimp [d]
      intro h0
      apply h
      linarith
    set u := d / y
    set v := d / (1 - y)
    have hu_lt : |u| < 1 := by
      rw [abs_div, abs_of_pos hy0, div_lt_one hy0]
      dsimp [y, d]
      rw [abs_lt]
      constructor <;> linarith [hy₁.1, hy₂.1]
    have hv_lt : |v| < 1 := by
      rw [abs_div, abs_of_pos hy1, div_lt_one hy1]
      dsimp [y, d]
      rw [abs_lt]
      constructor <;> linarith [hy₁.2, hy₂.2]
    have hu0 : u ≠ 0 := div_ne_zero hd0 hy0.ne'
    have hv0 : v ≠ 0 := div_ne_zero hd0 hy1.ne'
    have hsu_div := hasSum_mul_log_symmetric_div hu_lt hu0
    have hsv_div := hasSum_mul_log_symmetric_div hv_lt hv0
    have hcomb := (hsv_div.neg).add hsu_div
    have hlog_series : HasSum (fun k : ℕ ↦
        if k = 0 then Real.log y - Real.log (1 - y) else 0) (Real.log y - Real.log (1 - y)) :=
      hasSum_ite_eq 0 (Real.log y - Real.log (1 - y))
    have htotal := hlog_series.add hcomb
    have hy2_eq : y₂ = y + d := by dsimp [y, d]; ring
    have hy1_eq : y₁ = y - d := by dsimp [y, d]; ring
    have h1u : 1 + u = y₂ / y := by
      rw [hy2_eq]
      dsimp [u]
      field_simp [hy0.ne']
    have h1mu : 1 - u = y₁ / y := by
      rw [hy1_eq]
      dsimp [u]
      field_simp [hy0.ne']
    have h1v : 1 + v = (1 - y₁) / (1 - y) := by
      rw [hy1_eq]
      dsimp [v]
      field_simp [hy1.ne']
      ring
    have h1mv : 1 - v = (1 - y₂) / (1 - y) := by
      rw [hy2_eq]
      dsimp [v]
      field_simp [hy1.ne']
      ring
    have hval_u : ((1 + u) * Real.log (1 + u) - (1 - u) * Real.log (1 - u)) / (2 * u) =
        (y₂ * Real.log y₂ - y₁ * Real.log y₁) / (2 * d) - Real.log y := by
      rw [h1u, h1mu, Real.log_div hy₂.1.ne' hy0.ne', Real.log_div hy₁.1.ne' hy0.ne']
      dsimp [u]
      field_simp [hy0.ne', hd0]
      ring
    have hval_v : ((1 + v) * Real.log (1 + v) - (1 - v) * Real.log (1 - v)) / (2 * v) =
        ((1 - y₁) * Real.log (1 - y₁) - (1 - y₂) * Real.log (1 - y₂)) / (2 * d) -
          Real.log (1 - y) := by
      rw [h1v, h1mv, Real.log_div (sub_pos.mpr hy₁.2).ne' hy1.ne',
        Real.log_div (sub_pos.mpr hy₂.2).ne' hy1.ne']
      dsimp [v]
      field_simp [hy1.ne', hd0]
      ring
    have hsum_val : (Real.log y - Real.log (1 - y)) +
        (-(((1 + v) * Real.log (1 + v) - (1 - v) * Real.log (1 - v)) / (2 * v)) +
          ((1 + u) * Real.log (1 + u) - (1 - u) * Real.log (1 - u)) / (2 * u)) =
        logFreeEnergyQuotient y₁ y₂ := by
      rw [hval_u, hval_v, logFreeEnergyQuotient_of_ne h, logFreeEnergy_def, logFreeEnergy_def]
      have hsub : y₁ - y₂ = -(2 * d) := by dsimp [d]; ring
      rw [hsub]
      field_simp [hd0]
      ring
    rw [← hsum_val]
    convert htotal using 1
    ext k
    rcases k with _ | k
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
      dsimp [u, v]
      ring

private lemma hasSum_logFreeEnergyQuotient_tail {S : ℕ} (hS : 1 ≤ S) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Ioo 0 1) (hy₂ : y₂ ∈ Ioo 0 1) :
    HasSum
      (fun n : ℕ ↦
        (1 / ((2 * ((n + S : ℕ) : ℝ)) * (2 * ((n + S : ℕ) : ℝ) + 1))) *
          ((((y₂ - y₁) / 2) / (1 - (y₁ + y₂) / 2)) ^ (2 * (n + S)) -
            (((y₂ - y₁) / 2) / ((y₁ + y₂) / 2)) ^ (2 * (n + S))))
      (logFreeEnergyQuotient y₁ y₂ - logFreeEnergyTaylorQuotient S y₁ y₂) := by
  set y := (y₁ + y₂) / 2
  set d := (y₂ - y₁) / 2
  set f : ℕ → ℝ := fun k ↦
    if k = 0 then Real.log y - Real.log (1 - y)
    else (1 / ((2 * k : ℝ) * (2 * k + 1))) *
      ((d / (1 - y)) ^ (2 * k) - (d / y) ^ (2 * k))
  have hfull : HasSum f (logFreeEnergyQuotient y₁ y₂) := hasSum_logFreeEnergyQuotient hy₁ hy₂
  have hshift : HasSum (fun n : ℕ ↦ f (n + S))
      (logFreeEnergyQuotient y₁ y₂ - ∑ k ∈ Finset.range S, f k) :=
    (hasSum_nat_add_iff' S).mpr hfull
  have hpartial : ∑ k ∈ Finset.range S, f k = logFreeEnergyTaylorQuotient S y₁ y₂ := by
    have hsplit : Finset.range S = insert 0 (Finset.Ico 1 S) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnot0 : (0 : ℕ) ∉ Finset.Ico 1 S := by simp
    rw [hsplit, Finset.sum_insert hnot0, logFreeEnergyTaylorQuotient_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      omega
    dsimp only [f]
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk0]
  rw [hpartial] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  have hkne : n + S ≠ 0 := by omega
  dsimp only [f]
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hkne]

/-- Uniform geometric error bound for `logFreeEnergyTaylorQuotient S y₁ y₂` on `[δ₀, 1 - δ₀]`:
for `0 < δ₀ ≤ 1 / 2`, `S ≥ 1`, and `y₁, y₂ ∈ [δ₀, 1 - δ₀]`,
$$|Q(y_1, y_2) - Q_S(y_1, y_2)| \le \frac{(1 - \delta_0)^{2S - 1}}{6 \delta_0^2} |y_1 - y_2|.$$ -/
theorem abs_logFreeEnergyQuotient_sub_taylor_le {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1 / 2)
    {S : ℕ} (hS : 1 ≤ S) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc δ₀ (1 - δ₀))
    (hy₂ : y₂ ∈ Icc δ₀ (1 - δ₀)) :
    |logFreeEnergyQuotient y₁ y₂ - logFreeEnergyTaylorQuotient S y₁ y₂| ≤
      ((1 - δ₀) ^ (2 * S - 1) / (6 * δ₀ ^ 2)) * |y₁ - y₂| := by
  by_cases h : y₁ = y₂
  · subst h
    simp
  · -- Step 1: Identify the remainder as the shifted infinite tail series.
    have hIoo₁ : y₁ ∈ Ioo 0 1 := ⟨lt_of_lt_of_le hδ₀ hy₁.1, lt_of_le_of_lt hy₁.2 (by linarith)⟩
    have hIoo₂ : y₂ ∈ Ioo 0 1 := ⟨lt_of_lt_of_le hδ₀ hy₂.1, lt_of_le_of_lt hy₂.2 (by linarith)⟩
    have hshift := hasSum_logFreeEnergyQuotient_tail hS hIoo₁ hIoo₂
    rw [← hshift.tsum_eq]
    -- Step 2: Bound the normalized midpoint ratios `d / y` and `d / (1 - y)` on `[δ₀, 1 - δ₀]`.
    set y := (y₁ + y₂) / 2
    set d := (y₂ - y₁) / 2
    set r := 1 - δ₀
    have hr0 : 0 ≤ r := by dsimp [r]; linarith
    have hy_lo : δ₀ ≤ y := by dsimp [y]; linarith [hy₁.1, hy₂.1]
    have hy_hi : y ≤ 1 - δ₀ := by dsimp [y]; linarith [hy₁.2, hy₂.2]
    have h1my_lo : δ₀ ≤ 1 - y := by dsimp [y]; linarith [hy₁.2, hy₂.2]
    have h1my_hi : 1 - y ≤ 1 - δ₀ := by dsimp [y]; linarith [hy₁.1, hy₂.1]
    have hd_le_y : |d| ≤ y - δ₀ := by
      dsimp [y, d]
      rw [abs_le]
      constructor <;> linarith [hy₁.1, hy₂.1]
    have hd_le_1my : |d| ≤ (1 - y) - δ₀ := by
      dsimp [y, d]
      rw [abs_le]
      constructor <;> linarith [hy₁.2, hy₂.2]
    have hu_le : |d / y| ≤ r := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le hδ₀ hy_lo), div_le_iff₀ (lt_of_lt_of_le hδ₀ hy_lo)]
      calc
        |d| ≤ y - δ₀ := hd_le_y
        _ ≤ y - δ₀ * y := by
          gcongr
          exact mul_le_of_le_one_right hδ₀.le (hy_hi.trans (by linarith))
        _ = (1 - δ₀) * y := by ring
    have hv_le : |d / (1 - y)| ≤ r := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le hδ₀ h1my_lo),
        div_le_iff₀ (lt_of_lt_of_le hδ₀ h1my_lo)]
      calc
        |d| ≤ (1 - y) - δ₀ := hd_le_1my
        _ ≤ (1 - y) - δ₀ * (1 - y) := by
          gcongr
          exact mul_le_of_le_one_right hδ₀.le (h1my_hi.trans (by linarith))
        _ = (1 - δ₀) * (1 - y) := by ring
    have hu_le_d : |d / y| ≤ |d| / δ₀ := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le hδ₀ hy_lo)]
      gcongr
    have hv_le_d : |d / (1 - y)| ≤ |d| / δ₀ := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le hδ₀ h1my_lo)]
      gcongr
    have h2d : 2 * |d| = |y₁ - y₂| := by
      dsimp [d]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_sub_comm]
      ring
    -- Step 3: Majorize the tail series termwise by a geometric series with ratio `r^2 < 1`.
    set C : ℝ := (1 / 6) * (|y₁ - y₂| / δ₀) * r ^ (2 * S - 1)
    have hC0 : 0 ≤ C := by positivity
    have hgeom : HasSum (fun n : ℕ ↦ C * (r ^ 2) ^ n) (C * (1 - r ^ 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left C
    have hterm_bound : ∀ n : ℕ,
        ‖(1 / ((2 * ((n + S : ℕ) : ℝ)) * (2 * ((n + S : ℕ) : ℝ) + 1))) *
            ((d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S)))‖ ≤
          C * (r ^ 2) ^ n := by
      intro n
      have hk1 : 1 ≤ n + S := by omega
      rw [Real.norm_eq_abs, abs_mul]
      have hcoeff : |1 / ((2 * ↑(n + S) : ℝ) * (2 * ↑(n + S) + 1))| ≤ 1 / 6 := by
        have hk_real : (1 : ℝ) ≤ (↑(n + S) : ℝ) := by exact_mod_cast hk1
        have hpos : 0 < (2 * (↑(n + S) : ℝ)) * (2 * (↑(n + S) : ℝ) + 1) := by positivity
        rw [abs_of_pos (one_div_pos.mpr hpos), one_div_le hpos (by positivity)]
        nlinarith
      have hpow_exp : 2 * (n + S) = 1 + ((2 * S - 1) + 2 * n) := by omega
      have huv_diff : |(d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S))| ≤
          2 * (|d| / δ₀) * r ^ ((2 * S - 1) + 2 * n) := by
        have hv_pow : |(d / (1 - y)) ^ (2 * (n + S))| ≤ (|d| / δ₀) * r ^ ((2 * S - 1) + 2 * n) := by
          rw [abs_pow, hpow_exp, pow_add, pow_one]
          exact mul_le_mul hv_le_d (pow_le_pow_left₀ (abs_nonneg _) hv_le _) (by positivity)
            (by positivity)
        have hu_pow : |(d / y) ^ (2 * (n + S))| ≤ (|d| / δ₀) * r ^ ((2 * S - 1) + 2 * n) := by
          rw [abs_pow, hpow_exp, pow_add, pow_one]
          exact mul_le_mul hu_le_d (pow_le_pow_left₀ (abs_nonneg _) hu_le _) (by positivity)
            (by positivity)
        calc
          |(d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S))|
              ≤ |(d / (1 - y)) ^ (2 * (n + S))| + |(d / y) ^ (2 * (n + S))| := abs_sub _ _
          _ ≤ (|d| / δ₀) * r ^ ((2 * S - 1) + 2 * n) +
                (|d| / δ₀) * r ^ ((2 * S - 1) + 2 * n) := add_le_add hv_pow hu_pow
          _ = 2 * (|d| / δ₀) * r ^ ((2 * S - 1) + 2 * n) := by ring
      calc
        |1 / ((2 * ↑(n + S) : ℝ) * (2 * ↑(n + S) + 1))| *
            |(d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S))|
            ≤ (1 / 6) * (2 * (|d| / δ₀) * r ^ ((2 * S - 1) + 2 * n)) :=
              mul_le_mul hcoeff huv_diff (abs_nonneg _) (by positivity)
        _ = C * (r ^ 2) ^ n := by
          dsimp [C]
          rw [← h2d, pow_add, pow_mul]
          ring
    have hnorm_sum : Summable (fun n : ℕ ↦
        ‖(1 / ((2 * ((n + S : ℕ) : ℝ)) * (2 * ((n + S : ℕ) : ℝ) + 1))) *
            ((d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S)))‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bound hgeom.summable
    have hnorm_le :
        |∑' n : ℕ, (1 / ((2 * ((n + S : ℕ) : ℝ)) * (2 * ((n + S : ℕ) : ℝ) + 1))) *
            ((d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S)))| ≤
          C * (1 - r ^ 2)⁻¹ := by
      rw [← Real.norm_eq_abs]
      calc
        ‖∑' n : ℕ, (1 / ((2 * ((n + S : ℕ) : ℝ)) * (2 * ((n + S : ℕ) : ℝ) + 1))) *
            ((d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S)))‖
            ≤ ∑' n : ℕ, ‖(1 / ((2 * ((n + S : ℕ) : ℝ)) * (2 * ((n + S : ℕ) : ℝ) + 1))) *
                ((d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S)))‖ :=
              norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' n : ℕ, C * (r ^ 2) ^ n :=
          hnorm_sum.tsum_le_tsum hterm_bound hgeom.summable
        _ = C * (1 - r ^ 2)⁻¹ := hgeom.tsum_eq
    have hinv_le : (1 - r ^ 2)⁻¹ ≤ δ₀⁻¹ := by
      have hfac : 1 - r ^ 2 = δ₀ * (2 - δ₀) := by
        dsimp [r]
        ring
      have hge : δ₀ ≤ 1 - r ^ 2 := by
        rw [hfac]
        nlinarith
      exact inv_anti₀ hδ₀ hge
    calc
      |∑' n : ℕ, (1 / ((2 * ((n + S : ℕ) : ℝ)) * (2 * ((n + S : ℕ) : ℝ) + 1))) *
          ((d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S)))|
          ≤ C * (1 - r ^ 2)⁻¹ := hnorm_le
      _ ≤ C * δ₀⁻¹ := mul_le_mul_of_nonneg_left hinv_le hC0
      _ = ((1 - δ₀) ^ (2 * S - 1) / (6 * δ₀ ^ 2)) * |y₁ - y₂| := by
        dsimp [C, r]
        ring

/-- The uniform truncation error coefficient `(1 - δ₀) ^ (2 * S - 1) / (6 * δ₀ ^ 2)` converges
exponentially to `0` as `S → ∞` for `0 < δ₀ ≤ 1 / 2`. -/
theorem tendsto_logFreeEnergyTaylor_coeff {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1 / 2) :
    Tendsto (fun S : ℕ ↦ (1 - δ₀) ^ (2 * S - 1) / (6 * δ₀ ^ 2)) atTop (𝓝 0) := by
  have hr0 : 0 ≤ 1 - δ₀ := by linarith
  have hr1 : 1 - δ₀ < 1 := by linarith
  have hpow : Tendsto (fun n : ℕ ↦ (1 - δ₀) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hsub : Tendsto (fun S : ℕ ↦ (1 - δ₀) ^ (2 * S - 1)) atTop (𝓝 0) :=
    hpow.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun S hS ↦ by omega⟩)
  simpa using hsub.div_const (6 * δ₀ ^ 2)

private lemma hasSum_telescope_inv_nat {S : ℕ} (hS : 1 ≤ S) :
    HasSum (fun n : ℕ ↦ 1 / ((n + S : ℕ) : ℝ) - 1 / ((n + 1 + S : ℕ) : ℝ))
      (1 / (S : ℝ)) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) (1 / (S : ℝ))).mpr ?_
  · have hpos : (0 : ℝ) < ((n + S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + S)
    have hle : ((n + S : ℕ) : ℝ) ≤ ((n + 1 + S : ℕ) : ℝ) := by exact_mod_cast (by omega)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hpos hle)
  · have hsum : ∀ M : ℕ, ∑ n ∈ Finset.range M,
        (1 / ((n + S : ℕ) : ℝ) - 1 / ((n + 1 + S : ℕ) : ℝ)) =
        1 / (S : ℝ) - 1 / ((M + S : ℕ) : ℝ) := fun M ↦ by
      simpa [zero_add] using Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((n + S : ℕ) : ℝ)) M
    simp_rw [hsum]
    have ht : Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M + S : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def, Nat.cast_add] using tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat S))
    simpa using tendsto_const_nhds.sub ht

/-- Global `1 / S` truncation error bound on the full open square `(0, 1)²`: for every `S ≥ 1`
and all `y₁, y₂ ∈ (0, 1)`, `|Q(y₁, y₂) - Q_S(y₁, y₂)| ≤ 1 / S`. -/
theorem abs_logFreeEnergyQuotient_sub_taylor_le_inv {S : ℕ} (hS : 1 ≤ S) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Ioo 0 1) (hy₂ : y₂ ∈ Ioo 0 1) :
    |logFreeEnergyQuotient y₁ y₂ - logFreeEnergyTaylorQuotient S y₁ y₂| ≤ 1 / (S : ℝ) := by
  by_cases h : y₁ = y₂
  · subst h
    simp
  · have hshift := hasSum_logFreeEnergyQuotient_tail hS hy₁ hy₂
    rw [← hshift.tsum_eq]
    set y := (y₁ + y₂) / 2
    set d := (y₂ - y₁) / 2
    have hy_pos : 0 < y := by dsimp [y]; linarith [hy₁.1, hy₂.1]
    have h1my_pos : 0 < 1 - y := by dsimp [y]; linarith [hy₁.2, hy₂.2]
    have hdu : |d / y| ≤ 1 := by
      rw [abs_div, abs_of_pos hy_pos, div_le_one hy_pos, abs_le]
      dsimp [y, d]; constructor <;> linarith [hy₁.1, hy₂.1]
    have hdv : |d / (1 - y)| ≤ 1 := by
      rw [abs_div, abs_of_pos h1my_pos, div_le_one h1my_pos, abs_le]
      dsimp [y, d]; constructor <;> linarith [hy₁.2, hy₂.2]
    have htel := hasSum_telescope_inv_nat hS
    have hterm : ∀ n : ℕ,
        ‖(1 / ((2 * ((n + S : ℕ) : ℝ)) * (2 * ((n + S : ℕ) : ℝ) + 1))) *
            ((d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S)))‖ ≤
          1 / ((n + S : ℕ) : ℝ) - 1 / ((n + 1 + S : ℕ) : ℝ) := fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hk_pos : (0 : ℝ) < ((n + S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + S)
      have h1 : (1 : ℝ) ≤ ((n + S : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + S)
      have hcast1 : ((n + 1 + S : ℕ) : ℝ) = ((n + S : ℕ) : ℝ) + 1 := by push_cast; ring
      have hcoeff : |1 / ((2 * ↑(n + S) : ℝ) * (2 * ↑(n + S) + 1))| ≤
          1 / ((n + S : ℕ) : ℝ) - 1 / ((n + 1 + S : ℕ) : ℝ) := by
        have hden : 0 < (2 * ((n + S : ℕ) : ℝ)) * (2 * ((n + S : ℕ) : ℝ) + 1) := by positivity
        rw [abs_of_pos (one_div_pos.mpr hden), hcast1,
          div_sub_div _ _ hk_pos.ne' (by linarith), one_mul, mul_one, add_sub_cancel_left,
          one_div_le_one_div hden (mul_pos hk_pos (by linarith))]
        nlinarith
      have hpow_le : |(d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S))| ≤ 1 := by
        rw [pow_mul, pow_mul]
        have ha0 : 0 ≤ ((d / (1 - y)) ^ 2) ^ (n + S) := pow_nonneg (sq_nonneg _) _
        have hb0 : 0 ≤ ((d / y) ^ 2) ^ (n + S) := pow_nonneg (sq_nonneg _) _
        have ha1 : ((d / (1 - y)) ^ 2) ^ (n + S) ≤ 1 :=
          pow_le_one₀ (sq_nonneg _) (by nlinarith [sq_abs (d / (1 - y)), abs_nonneg (d / (1 - y))])
        have hb1 : ((d / y) ^ 2) ^ (n + S) ≤ 1 :=
          pow_le_one₀ (sq_nonneg _) (by nlinarith [sq_abs (d / y), abs_nonneg (d / y)])
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc
        |1 / ((2 * ↑(n + S) : ℝ) * (2 * ↑(n + S) + 1))| *
            |(d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S))|
            ≤ (1 / ((n + S : ℕ) : ℝ) - 1 / ((n + 1 + S : ℕ) : ℝ)) * 1 :=
              mul_le_mul hcoeff hpow_le (abs_nonneg _) ((abs_nonneg _).trans hcoeff)
        _ = 1 / ((n + S : ℕ) : ℝ) - 1 / ((n + 1 + S : ℕ) : ℝ) := mul_one _
    have hnorm_sum : Summable (fun n : ℕ ↦
        ‖(1 / ((2 * ((n + S : ℕ) : ℝ)) * (2 * ((n + S : ℕ) : ℝ) + 1))) *
            ((d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S)))‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm htel.summable
    rw [← Real.norm_eq_abs]
    calc
      ‖∑' n : ℕ, (1 / ((2 * ((n + S : ℕ) : ℝ)) * (2 * ((n + S : ℕ) : ℝ) + 1))) *
          ((d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S)))‖
          ≤ ∑' n : ℕ, ‖(1 / ((2 * ((n + S : ℕ) : ℝ)) * (2 * ((n + S : ℕ) : ℝ) + 1))) *
              ((d / (1 - y)) ^ (2 * (n + S)) - (d / y) ^ (2 * (n + S)))‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, (1 / ((n + S : ℕ) : ℝ) - 1 / ((n + 1 + S : ℕ) : ℝ)) :=
          hnorm_sum.tsum_le_tsum hterm htel.summable
      _ = 1 / (S : ℝ) := htel.tsum_eq

/-- Anchored open-interval Lipschitz bound: when `y₂ ∈ [2δ₀, 1 - 2δ₀]` (`0 < δ₀ ≤ 1 / 4`),
`|Q(y₁, y₂) - Q_S(y₁, y₂)| ≤ max ((1 - δ₀)^(2S - 1) / (6δ₀²)) (1 / (S δ₀)) * |y₁ - y₂|` holds
uniformly across **all** `y₁ ∈ (0, 1)` without requiring `y₁` to stay away from `0` or `1`. -/
theorem abs_logFreeEnergyQuotient_sub_taylor_le_of_mem_Ioo {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hδ₁ : δ₀ ≤ 1 / 4) {S : ℕ} (hS : 1 ≤ S) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Ioo 0 1)
    (hy₂ : y₂ ∈ Icc (2 * δ₀) (1 - 2 * δ₀)) :
    |logFreeEnergyQuotient y₁ y₂ - logFreeEnergyTaylorQuotient S y₁ y₂| ≤
      max ((1 - δ₀) ^ (2 * S - 1) / (6 * δ₀ ^ 2)) (1 / ((S : ℝ) * δ₀)) * |y₁ - y₂| := by
  by_cases hdist : |y₁ - y₂| ≤ δ₀
  · have hy₁_Icc : y₁ ∈ Icc δ₀ (1 - δ₀) := by
      rw [abs_le] at hdist
      exact ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩
    have hy₂_Icc : y₂ ∈ Icc δ₀ (1 - δ₀) := ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩
    exact (abs_logFreeEnergyQuotient_sub_taylor_le hδ₀ (by linarith) hS hy₁_Icc hy₂_Icc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · have hgt : δ₀ < |y₁ - y₂| := lt_of_not_ge hdist
    have hy₂_Ioo : y₂ ∈ Ioo 0 1 := ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩
    have hinv := abs_logFreeEnergyQuotient_sub_taylor_le_inv hS hy₁ hy₂_Ioo
    have h1le : 1 ≤ |y₁ - y₂| / δ₀ := (one_le_div hδ₀).mpr hgt.le
    calc
      |logFreeEnergyQuotient y₁ y₂ - logFreeEnergyTaylorQuotient S y₁ y₂|
          ≤ 1 / (S : ℝ) := hinv
      _ ≤ (1 / (S : ℝ)) * (|y₁ - y₂| / δ₀) :=
          le_mul_of_one_le_right (by positivity) h1le
      _ = (1 / ((S : ℝ) * δ₀)) * |y₁ - y₂| := by ring
      _ ≤ max ((1 - δ₀) ^ (2 * S - 1) / (6 * δ₀ ^ 2)) (1 / ((S : ℝ) * δ₀)) * |y₁ - y₂| :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- The anchored open-interval Lipschitz coefficient converges to `0` as `S → ∞`. -/
theorem tendsto_logFreeEnergyTaylor_open_coeff {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1 / 4) :
    Tendsto (fun S : ℕ ↦ max ((1 - δ₀) ^ (2 * S - 1) / (6 * δ₀ ^ 2)) (1 / ((S : ℝ) * δ₀)))
      atTop (𝓝 0) := by
  have h1 := tendsto_logFreeEnergyTaylor_coeff hδ₀ (by linarith)
  have h2 : Tendsto (fun S : ℕ ↦ 1 / ((S : ℝ) * δ₀)) atTop (𝓝 0) := by
    have ht : Tendsto (fun S : ℕ ↦ (1 / δ₀) * (S : ℝ)⁻¹) atTop (𝓝 ((1 / δ₀) * 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (1 / δ₀)
    have ht' : Tendsto (fun S : ℕ ↦ (1 / δ₀) * (S : ℝ)⁻¹) atTop (𝓝 0) := by simpa using ht
    exact ht'.congr fun S ↦ by ring
  simpa using h1.max h2

/-- Pointwise convergence of the odd-order Taylor quotient `logFreeEnergyTaylorQuotient S y₁ y₂` to
`logFreeEnergyQuotient y₁ y₂` for all interior points `y₁, y₂ ∈ (0, 1)`. -/
theorem tendsto_logFreeEnergyTaylorQuotient {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Ioo 0 1)
    (hy₂ : y₂ ∈ Ioo 0 1) :
    Tendsto (fun S : ℕ ↦ logFreeEnergyTaylorQuotient S y₁ y₂) atTop
      (𝓝 (logFreeEnergyQuotient y₁ y₂)) := by
  set m := min (min y₁ (1 - y₁)) (min y₂ (1 - y₂))
  set δ₀ := m / 2
  have hm_pos : 0 < m :=
    lt_min (lt_min hy₁.1 (sub_pos.mpr hy₁.2)) (lt_min hy₂.1 (sub_pos.mpr hy₂.2))
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
  have hδ₀_le : δ₀ ≤ 1 / 2 := by
    dsimp [δ₀, m]
    have h1 : min y₁ (1 - y₁) ≤ 1 / 2 := by
      rcases le_total y₁ (1 / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    linarith [min_le_left (min y₁ (1 - y₁)) (min y₂ (1 - y₂))]
  have hy₁_Icc : y₁ ∈ Icc δ₀ (1 - δ₀) := by
    have hmin1 : m ≤ y₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hmin2 : m ≤ 1 - y₁ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [δ₀]
    constructor <;> linarith
  have hy₂_Icc : y₂ ∈ Icc δ₀ (1 - δ₀) := by
    have hmin1 : m ≤ y₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hmin2 : m ≤ 1 - y₂ := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [δ₀]
    constructor <;> linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ S in atTop,
      ‖logFreeEnergyTaylorQuotient S y₁ y₂ - logFreeEnergyQuotient y₁ y₂‖ ≤
        ((1 - δ₀) ^ (2 * S - 1) / (6 * δ₀ ^ 2)) * |y₁ - y₂| := by
    filter_upwards [eventually_ge_atTop 1] with S hS
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_logFreeEnergyQuotient_sub_taylor_le hδ₀_pos hδ₀_le hS hy₁_Icc hy₂_Icc
  have htend : Tendsto (fun S : ℕ ↦ ((1 - δ₀) ^ (2 * S - 1) / (6 * δ₀ ^ 2)) * |y₁ - y₂|)
      atTop (𝓝 0) := by
    simpa using (tendsto_logFreeEnergyTaylor_coeff hδ₀_pos hδ₀_le).mul_const |y₁ - y₂|
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound htend

end SeriesAndErrorBound

/-! ### 5. Benchmark Evaluations and Boundary Asymptotics -/

section Witnesses

/-- At `(1 / 4, 3 / 4)`, the exact divided difference vanishes by symmetry. -/
theorem logFreeEnergyQuotient_quarter_three_quarters :
    logFreeEnergyQuotient (1 / 4 : ℝ) (3 / 4) = 0 := by
  have hne : (1 / 4 : ℝ) ≠ 3 / 4 := by norm_num
  rw [logFreeEnergyQuotient_of_ne hne]
  have hsym : logFreeEnergy (3 / 4 : ℝ) = logFreeEnergy (1 / 4) := by
    rw [← logFreeEnergy_one_sub]
    norm_num
  rw [hsym, sub_self, zero_div]

/-- At `(1 / 4, 3 / 4)`, every odd-order Taylor quotient vanishes by symmetry. -/
theorem logFreeEnergyTaylorQuotient_quarter_three_quarters (S : ℕ) :
    logFreeEnergyTaylorQuotient S (1 / 4 : ℝ) (3 / 4) = 0 := by
  rw [logFreeEnergyTaylorQuotient_def]
  have hmid : ((1 / 4 : ℝ) + 3 / 4) / 2 = 1 / 2 := by norm_num
  have h1mid : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hmid, h1mid, sub_self, zero_add]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp

/-- Exact evaluation `logFreeEnergyQuotient (1 / 2) (1 / 4) = Real.log (16 / 27)`. -/
theorem logFreeEnergyQuotient_half_quarter :
    logFreeEnergyQuotient (1 / 2 : ℝ) (1 / 4) = Real.log (16 / 27) := by
  have hne : (1 / 2 : ℝ) ≠ 1 / 4 := by norm_num
  rw [logFreeEnergyQuotient_of_ne hne, logFreeEnergy_def, logFreeEnergy_def]
  have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have h2 : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
  have hdiv : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
  rw [h1, h2, hdiv]
  have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by simp
  have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog1627 : Real.log (16 / 27 : ℝ) = 4 * Real.log 2 - 3 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num,
      show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num,
      Real.log_pow, Real.log_pow]
    norm_num
  rw [hlog2, hlog4, hlog34, hlog1627]
  ring

/-- Exact evaluation at order `S = 1`:
`logFreeEnergyTaylorQuotient 1 (1 / 2) (1 / 4) = Real.log (3 / 5)`. -/
theorem logFreeEnergyTaylorQuotient_one_half_quarter :
    logFreeEnergyTaylorQuotient 1 (1 / 2 : ℝ) (1 / 4) = Real.log (3 / 5) := by
  rw [logFreeEnergyTaylorQuotient_def]
  have hIco : Finset.Ico 1 1 = ∅ := by simp
  rw [hIco, Finset.sum_empty, add_zero]
  have hmid : ((1 / 2 : ℝ) + 1 / 4) / 2 = 3 / 8 := by norm_num
  have h1mid : 1 - (3 / 8 : ℝ) = 5 / 8 := by norm_num
  rw [hmid, h1mid, ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

/-- Exact evaluation at order `S = 2`:
`logFreeEnergyTaylorQuotient 2 (1 / 2) (1 / 4) = Real.log (3 / 5) - 8 / 675`. -/
theorem logFreeEnergyTaylorQuotient_two_half_quarter :
    logFreeEnergyTaylorQuotient 2 (1 / 2 : ℝ) (1 / 4) = Real.log (3 / 5) - 8 / 675 := by
  rw [logFreeEnergyTaylorQuotient_def]
  have hIco : Finset.Ico 1 2 = {1} := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hIco, Finset.sum_singleton]
  have hmid : ((1 / 2 : ℝ) + 1 / 4) / 2 = 3 / 8 := by norm_num
  have h1mid : 1 - (3 / 8 : ℝ) = 5 / 8 := by norm_num
  rw [hmid, h1mid]
  rw [show Real.log (3 / 8 : ℝ) - Real.log (5 / 8 : ℝ) = Real.log (3 / 5) by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num]
  norm_num
  ring

/-- Explicit error-bound verification at `δ₀ = 1 / 4`, `S = 1`, `(y₁, y₂) = (1 / 2, 1 / 4)`. -/
theorem abs_logFreeEnergyQuotient_sub_taylor_half_quarter :
    |logFreeEnergyQuotient (1 / 2 : ℝ) (1 / 4) - logFreeEnergyTaylorQuotient 1 (1 / 2) (1 / 4)| ≤
      ((1 - (1 / 4 : ℝ)) ^ (2 * 1 - 1) / (6 * (1 / 4) ^ 2)) * |(1 / 2 : ℝ) - 1 / 4| :=
  abs_logFreeEnergyQuotient_sub_taylor_le (δ₀ := 1 / 4) (by norm_num) (by norm_num)
    (S := 1) (le_rfl) (by norm_num) (by norm_num)

/-- Boundary divergence witness: fixing `y₂ = 0`, `logFreeEnergyQuotient y₁ 0 = Real.log y₁ +
((1 - y₁) / y₁) * Real.log (1 - y₁)` diverges to `-∞` as `y₁ → 0⁺`. -/
theorem tendsto_logFreeEnergyQuotient_zero_nhdsGT :
    Tendsto (fun y₁ : ℝ ↦ logFreeEnergyQuotient y₁ 0) (𝓝[>] 0) atBot := by
  have heq : (fun y₁ : ℝ ↦ logFreeEnergyQuotient y₁ 0) =ᶠ[𝓝[>] 0]
      (fun y₁ : ℝ ↦ Real.log y₁ + ((1 - y₁) / y₁) * Real.log (1 - y₁)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    have hy_ne : y ≠ 0 := hy.1.ne'
    rw [logFreeEnergyQuotient_of_ne hy_ne, logFreeEnergy_def, logFreeEnergy_zero, sub_zero,
      sub_zero]
    field_simp [hy_ne]
  rw [tendsto_congr' heq]
  have h1m : Tendsto (fun y₁ : ℝ ↦ ((1 - y₁) / y₁) * Real.log (1 - y₁)) (𝓝[>] 0) (𝓝 (-1)) := by
    have hlog1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := (hasDerivAt_id 0).const_sub 1
      simpa using hsub.log (by norm_num : (1 - 0 : ℝ) ≠ 0)
    have hslope : Tendsto (fun y₁ : ℝ ↦ Real.log (1 - y₁) / y₁) (𝓝[>] 0) (𝓝 (-1)) := by
      have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
        nhdsWithin_mono 0 (fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
      have ht := (hasDerivAt_iff_tendsto_slope.mp hlog1).mono_left hmono
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y _
      simp [slope, div_eq_inv_mul]
    have h1y : Tendsto (fun y₁ : ℝ ↦ 1 - y₁) (𝓝[>] 0) (𝓝 1) :=
      ((continuous_const.sub continuous_id).continuousWithinAt).tendsto.trans (by norm_num)
    have hprod : Tendsto (fun y₁ : ℝ ↦ (1 - y₁) * (Real.log (1 - y₁) / y₁)) (𝓝[>] 0) (𝓝 (-1)) := by
      simpa using h1y.mul hslope
    refine hprod.congr' ?_
    filter_upwards with y
    ring
  simpa using Real.tendsto_log_nhdsGT_zero.atBot_add h1m

/-- Diagonal boundary divergence witness: `logFreeEnergyQuotient y₁ y₁` diverges to `-∞` as
`y₁ → 0⁺`. -/
theorem tendsto_logFreeEnergyQuotient_self_nhdsGT :
    Tendsto (fun y₁ : ℝ ↦ logFreeEnergyQuotient y₁ y₁) (𝓝[>] 0) atBot := by
  simp_rw [logFreeEnergyQuotient_self]
  have h1y : Tendsto (fun y₁ : ℝ ↦ -Real.log (1 - y₁)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun y₁ : ℝ ↦ -Real.log (1 - y₁)) 0 :=
      ((Real.continuousAt_log (by norm_num : (1 - 0 : ℝ) ≠ 0)).comp
        ((continuous_const.sub continuous_id).continuousAt)).neg
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa [sub_eq_add_neg] using Real.tendsto_log_nhdsGT_zero.atBot_add h1y

/-- Sharpness of the interior restriction `δ₀ > 0`: for every `S : ℕ`, the uniform error
coefficient `(1 - δ₀) ^ (2 * S - 1) / (6 * δ₀ ^ 2)` diverges to `+∞` as `δ₀ → 0⁺`. -/
theorem tendsto_logFreeEnergyTaylor_coeff_nhdsGT_zero (S : ℕ) :
    Tendsto (fun δ₀ : ℝ ↦ (1 - δ₀) ^ (2 * S - 1) / (6 * δ₀ ^ 2)) (𝓝[>] 0) atTop := by
  have hnum : Tendsto (fun δ₀ : ℝ ↦ (1 - δ₀) ^ (2 * S - 1)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun δ₀ : ℝ ↦ (1 - δ₀) ^ (2 * S - 1)) 0 :=
      ((continuousAt_const.sub continuousAt_id).pow _)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun δ₀ : ℝ ↦ 6 * δ₀ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun δ₀ : ℝ ↦ 6 * δ₀ ^ 2) 0 :=
        continuousAt_const.mul (continuousAt_id.pow 2)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ₀ hδ₀
      have hpos : 0 < δ₀ := Set.mem_Ioi.mp hδ₀
      exact Set.mem_Ioi.mpr (by positivity)
  have hinv : Tendsto (fun δ₀ : ℝ ↦ (6 * δ₀ ^ 2)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  simpa [div_eq_mul_inv] using hnum.pos_mul_atTop (by norm_num) hinv

end Witnesses

end NumericalAnalysis.DiscreteVariational
