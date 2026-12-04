module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Macdonald Zonal Spherical Functions and Spherical Hecke Eigenvalues on Split and $BC_1$ Groups

Division-free Hall-Littlewood and Macdonald zonal spherical functions on split
$\mathrm{GL}_2(F_v) / \mathrm{GL}_2(\mathcal{O}_v)$ and rank-one $BC_1$ Bruhat-Tits groups
(including quasi-split $\mathrm{U}(1,1)(F_v)$ and $\mathrm{U}(2,1)(F_v)$ at unramified inert
places), together with Cartan double-coset volumes, complete homogeneous symmetric polynomial
generating functions, and exact spherical Hecke $T_1$ eigenvalue identities.

## Main declarations

1. **Weyl Poincare polynomials, Cartan volumes, and symmetric polynomials**:
   `weylPoincarePoly`, `cartanDoubleCosetVolGL2`, `completeHomogSym2`,
   `completeHomogSym2_two_step_recurrence`, `hasSum_completeHomogSym2_mul_pow`.
2. **Split $\mathrm{GL}_2$ Macdonald zonal spherical functions and Hecke $T_1$ operator**:
   `macdonaldZonalGL2`, `macdonaldZonalGL2_eq_cFunction_sum`, `macdonaldZonalGL2_shift`,
   `macdonaldZonalGL2_neg`, `heckeT1GL2`, `heckeT1_macdonaldZonal`.
3. **Rank-one $BC_1$ Macdonald zonal spherical functions and Hecke $T_1$ operator**:
   `macdonaldZonalBC1`, `macdonaldZonalBC1_eq_macdonaldZonalGL2`, `heckeT1BC1`,
   `heckeT1BC1_macdonaldZonalBC1`, `macdonaldZonalU11Inert`, `macdonaldZonalU21Inert`,
   `cartanDoubleCosetVolU11Inert`.
-/

@[expose] public section

open Complex Finset

namespace UnitaryShimura.MacdonaldBesselIntegral.SphericalCartan

/-! ### 1. Weyl Poincare Polynomials, Cartan Volumes, and Complete Homogeneous Polynomials -/

/-- Division-free Weyl Poincare polynomial $W_m(t) = \prod_{r=1}^m \sum_{j=0}^{r-1} t^j$ of the
symmetric group $S_m$. For $t \neq 1$ this equals $\prod_{r=1}^m (1 - t^r) / (1 - t)$. -/
noncomputable def weylPoincarePoly (m : ℕ) (t : ℂ) : ℂ :=
  ∏ r ∈ Finset.range m, ∑ j ∈ Finset.range (r + 1), t ^ j

/-- At rank $0$, $W_0(t) = 1$. -/
@[simp] theorem weylPoincarePoly_zero (t : ℂ) : weylPoincarePoly 0 t = 1 := by
  simp [weylPoincarePoly]

/-- Step recursion $W_{m+1}(t) = W_m(t) \sum_{j=0}^m t^j$. -/
theorem weylPoincarePoly_succ (m : ℕ) (t : ℂ) :
    weylPoincarePoly (m + 1) t = weylPoincarePoly m t * ∑ j ∈ Finset.range (m + 1), t ^ j := by
  rw [weylPoincarePoly, Finset.prod_range_succ, ← weylPoincarePoly]

/-- At rank $1$, $W_1(t) = 1$. -/
@[simp] theorem weylPoincarePoly_one (t : ℂ) : weylPoincarePoly 1 t = 1 := by
  rw [weylPoincarePoly_succ, weylPoincarePoly_zero]
  simp

/-- At rank $2$, $W_2(t) = 1 + t$. -/
@[simp] theorem weylPoincarePoly_two (t : ℂ) : weylPoincarePoly 2 t = 1 + t := by
  rw [weylPoincarePoly_succ, weylPoincarePoly_one, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- At rank $3$, $W_3(t) = (1 + t)(1 + t + t^2)$. -/
theorem weylPoincarePoly_three (t : ℂ) : weylPoincarePoly 3 t = (1 + t) * (1 + t + t ^ 2) := by
  rw [weylPoincarePoly_succ, weylPoincarePoly_two]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- At $t = 1$, $W_m(1) = m!$ equals the order of the symmetric group $S_m$. -/
@[simp] theorem weylPoincarePoly_eval_one (m : ℕ) : weylPoincarePoly m 1 = (m.factorial : ℂ) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [weylPoincarePoly_succ, ih, Nat.factorial_succ]
    simp [mul_comm]

/-- Rational quotient form $W_m(t) = \prod_{r=1}^m \frac{1 - t^r}{1 - t}$ for $t \neq 1$. -/
theorem weylPoincarePoly_eq_prod_div (m : ℕ) {t : ℂ} (ht : t ≠ 1) :
    weylPoincarePoly m t = ∏ r ∈ Finset.range m, (1 - t ^ (r + 1)) / (1 - t) := by
  have hsub : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [weylPoincarePoly]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [eq_div_iff hsub]
  simpa [mul_comm] using geom_sum_mul_neg t (r + 1)

/-- Concrete evaluation $W_2(1/4) = 5/4$. -/
theorem weylPoincarePoly_two_quarter : weylPoincarePoly 2 (4 : ℂ)⁻¹ = 5 / 4 := by
  rw [weylPoincarePoly_two]
  norm_num

/-- Concrete evaluation $W_3(1/2) = 21/8$. -/
theorem weylPoincarePoly_three_half : weylPoincarePoly 3 (2 : ℂ)⁻¹ = 21 / 8 := by
  rw [weylPoincarePoly_three]
  norm_num

/-- Relative Cartan double-coset volume
$\mathrm{vol}(K \mathrm{diag}(\varpi^{m_1}, \varpi^{m_2}) K) / \mathrm{vol}(K)$ on
$\mathrm{GL}_2(F_v) / \mathrm{GL}_2(\mathcal{O}_v)$. -/
noncomputable def cartanDoubleCosetVolGL2 (q : ℝ) (m₁ m₂ : ℤ) : ℂ :=
  if m₁ = m₂ then 1 else (q : ℂ) ^ (m₁ - m₂).natAbs * weylPoincarePoly 2 (q : ℂ)⁻¹

/-- Scalar Cartan double cosets $\varpi^m K$ have relative volume $1$. -/
@[simp] theorem cartanDoubleCosetVolGL2_diag (q : ℝ) (m : ℤ) :
    cartanDoubleCosetVolGL2 q m m = 1 := by
  simp [cartanDoubleCosetVolGL2]

/-- Weyl coordinate symmetry of `cartanDoubleCosetVolGL2`. -/
theorem cartanDoubleCosetVolGL2_symm (q : ℝ) (m₁ m₂ : ℤ) :
    cartanDoubleCosetVolGL2 q m₂ m₁ = cartanDoubleCosetVolGL2 q m₁ m₂ := by
  by_cases h : m₁ = m₂
  · subst h
    rfl
  · have habs : (m₂ - m₁).natAbs = (m₁ - m₂).natAbs := by rw [← Int.natAbs_neg, neg_sub]
    simp [cartanDoubleCosetVolGL2, h, Ne.symm h, habs]

/-- Central translation invariance of `cartanDoubleCosetVolGL2`. -/
@[simp] theorem cartanDoubleCosetVolGL2_shift (q : ℝ) (m₁ m₂ c : ℤ) :
    cartanDoubleCosetVolGL2 q (m₁ + c) (m₂ + c) = cartanDoubleCosetVolGL2 q m₁ m₂ := by
  simp [cartanDoubleCosetVolGL2, add_sub_add_right_eq_sub]

/-- Explicit formula for `cartanDoubleCosetVolGL2` when $m_1 \neq m_2$. -/
theorem cartanDoubleCosetVolGL2_of_ne (q : ℝ) {m₁ m₂ : ℤ} (h : m₁ ≠ m₂) :
    cartanDoubleCosetVolGL2 q m₁ m₂ = (q : ℂ) ^ (m₁ - m₂).natAbs * (1 + (q : ℂ)⁻¹) := by
  simp [cartanDoubleCosetVolGL2, h]

/-- The fundamental Hecke double coset $K \mathrm{diag}(\varpi, 1) K$ has degree $q + 1$. -/
theorem cartanDoubleCosetVolGL2_one_zero {q : ℝ} (hq : q ≠ 0) :
    cartanDoubleCosetVolGL2 q 1 0 = (q : ℂ) + 1 := by
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  rw [cartanDoubleCosetVolGL2_of_ne q one_ne_zero]
  simp only [sub_zero, Int.natAbs_one, pow_one, inv_eq_one_div]
  field_simp [hqc]

/-- Concrete Cartan double-coset volume at $q = 4$, $(m_1, m_2) = (1, 0)$ equals $5$. -/
theorem cartanDoubleCosetVolGL2_four_one_zero : cartanDoubleCosetVolGL2 4 1 0 = 5 := by
  rw [cartanDoubleCosetVolGL2_one_zero (by norm_num)]
  norm_num

/-- Concrete Cartan double-coset volume at $q = 3$, $(m_1, m_2) = (2, 0)$ equals $12$. -/
theorem cartanDoubleCosetVolGL2_three_two_zero : cartanDoubleCosetVolGL2 3 2 0 = 12 := by
  rw [cartanDoubleCosetVolGL2_of_ne 3 (by decide)]
  norm_num

/-- Complete homogeneous symmetric polynomial in two variables
$h_k(\alpha_1, \alpha_2) = \sum_{j=0}^k \alpha_1^j \alpha_2^{k-j}$ for $k \ge 0$, extended by
$0$ for $k < 0$ so Hall-Littlewood recurrences hold uniformly across integer indices. -/
noncomputable def completeHomogSym2 (k : ℤ) (α₁ α₂ : ℂ) : ℂ :=
  if k < 0 then 0 else ∑ j ∈ Finset.range (k.toNat + 1), α₁ ^ j * α₂ ^ (k.toNat - j)

/-- Vanishing of `completeHomogSym2` for negative degree $k < 0$. -/
@[simp] theorem completeHomogSym2_of_neg {k : ℤ} (hk : k < 0) (α₁ α₂ : ℂ) :
    completeHomogSym2 k α₁ α₂ = 0 := by
  simp [completeHomogSym2, hk]

/-- Vanishing at $k = -1$. -/
theorem completeHomogSym2_neg_one (α₁ α₂ : ℂ) : completeHomogSym2 (-1) α₁ α₂ = 0 := by
  simp [completeHomogSym2]

/-- Vanishing at $k = -2$. -/
theorem completeHomogSym2_neg_two (α₁ α₂ : ℂ) : completeHomogSym2 (-2) α₁ α₂ = 0 := by
  simp [completeHomogSym2]

/-- Evaluation of `completeHomogSym2` on a natural degree $k : \mathbb{N}$. -/
theorem completeHomogSym2_natCast (k : ℕ) (α₁ α₂ : ℂ) :
    completeHomogSym2 (k : ℤ) α₁ α₂ = ∑ j ∈ Finset.range (k + 1), α₁ ^ j * α₂ ^ (k - j) := by
  simp [completeHomogSym2]

/-- At degree $0$, $h_0(\alpha_1, \alpha_2) = 1$. -/
@[simp] theorem completeHomogSym2_zero (α₁ α₂ : ℂ) : completeHomogSym2 0 α₁ α₂ = 1 := by
  simp [completeHomogSym2]

/-- At degree $1$, $h_1(\alpha_1, \alpha_2) = \alpha_1 + \alpha_2$. -/
@[simp] theorem completeHomogSym2_one (α₁ α₂ : ℂ) : completeHomogSym2 1 α₁ α₂ = α₁ + α₂ := by
  change completeHomogSym2 ((1 : ℕ) : ℤ) α₁ α₂ = α₁ + α₂
  rw [completeHomogSym2_natCast, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- At degree $2$, $h_2(\alpha_1, \alpha_2) = \alpha_1^2 + \alpha_1 \alpha_2 + \alpha_2^2$. -/
theorem completeHomogSym2_two (α₁ α₂ : ℂ) :
    completeHomogSym2 2 α₁ α₂ = α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2 := by
  change completeHomogSym2 ((2 : ℕ) : ℤ) α₁ α₂ = α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2
  rw [completeHomogSym2_natCast, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Concrete evaluation $h_2(2, 3) = 19$. -/
theorem completeHomogSym2_two_two_three : completeHomogSym2 2 2 3 = 19 := by
  rw [completeHomogSym2_two]
  norm_num

/-- Concrete evaluation $h_1(4, 5) = 9$. -/
theorem completeHomogSym2_one_four_five : completeHomogSym2 1 4 5 = 9 := by
  rw [completeHomogSym2_one]
  norm_num

/-- Symmetry $h_k(\alpha_1, \alpha_2) = h_k(\alpha_2, \alpha_1)$ for all $k \in \mathbb{Z}$. -/
theorem completeHomogSym2_symm (k : ℤ) (α₁ α₂ : ℂ) :
    completeHomogSym2 k α₁ α₂ = completeHomogSym2 k α₂ α₁ := by
  by_cases hk : k < 0
  · simp [hk]
  · simp only [completeHomogSym2, hk, ↓reduceIte]
    set n := k.toNat
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega, mul_comm]

/-- Coalescing parameters: $h_k(\alpha, \alpha) = (k + 1) \alpha^k$ for $k \in \mathbb{N}$. -/
@[simp] theorem completeHomogSym2_self (k : ℕ) (α : ℂ) :
    completeHomogSym2 (k : ℤ) α α = (k + 1 : ℂ) * α ^ k := by
  rw [completeHomogSym2_natCast]
  have hterm : ∀ j ∈ Finset.range (k + 1), α ^ j * α ^ (k - j) = α ^ k := fun j hj ↦ by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rfl

/-- Weyl denominator telescoping $(\alpha_1 - \alpha_2) h_k(\alpha_1, \alpha_2) =
\alpha_1^{k+1} - \alpha_2^{k+1}$ for all $k \in \mathbb{N}$. -/
theorem mul_sub_completeHomogSym2 (k : ℕ) (α₁ α₂ : ℂ) :
    (α₁ - α₂) * completeHomogSym2 (k : ℤ) α₁ α₂ = α₁ ^ (k + 1) - α₂ ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hstep : completeHomogSym2 ((n + 1 : ℕ) : ℤ) α₁ α₂ =
        α₂ * completeHomogSym2 (n : ℤ) α₁ α₂ + α₁ ^ (n + 1) := by
      rw [completeHomogSym2_natCast, completeHomogSym2_natCast]
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
      ring
    rw [hstep, mul_add, ← mul_assoc, mul_comm (α₁ - α₂) α₂, mul_assoc, ih]
    ring

/-- One-step right recurrence $h_k(\alpha_1, \alpha_2) - \alpha_2 h_{k-1}(\alpha_1, \alpha_2) =
\alpha_1^k$ for all $k \in \mathbb{N}$. -/
theorem completeHomogSym2_sub_mul_right (k : ℕ) (α₁ α₂ : ℂ) :
    completeHomogSym2 (k : ℤ) α₁ α₂ - α₂ * completeHomogSym2 ((k : ℤ) - 1) α₁ α₂ = α₁ ^ k := by
  cases k with
  | zero => simp
  | succ n =>
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega]
    rw [completeHomogSym2_natCast, completeHomogSym2_natCast]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    have hsum : ∑ j ∈ Finset.range (n + 1), α₁ ^ j * α₂ ^ (n + 1 - j) =
        ∑ j ∈ Finset.range (n + 1), α₂ * (α₁ ^ j * α₂ ^ (n - j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
      ring
    rw [hsum]
    ring

/-- One-step left recurrence $h_k(\alpha_1, \alpha_2) - \alpha_1 h_{k-1}(\alpha_1, \alpha_2) =
\alpha_2^k$ for all $k \in \mathbb{N}$. -/
theorem completeHomogSym2_sub_mul_left (k : ℕ) (α₁ α₂ : ℂ) :
    completeHomogSym2 (k : ℤ) α₁ α₂ - α₁ * completeHomogSym2 ((k : ℤ) - 1) α₁ α₂ = α₂ ^ k := by
  rw [completeHomogSym2_symm (k : ℤ) α₁ α₂, completeHomogSym2_symm ((k : ℤ) - 1) α₁ α₂]
  exact completeHomogSym2_sub_mul_right k α₂ α₁

/-- Two-step Newton-Chebyshev recurrence
$h_{k+1}(\alpha_1, \alpha_2) = (\alpha_1 + \alpha_2) h_k(\alpha_1, \alpha_2) -
\alpha_1 \alpha_2 h_{k-1}(\alpha_1, \alpha_2)$ valid for all $k \in \mathbb{N}$. -/
theorem completeHomogSym2_two_step_recurrence (k : ℕ) (α₁ α₂ : ℂ) :
    completeHomogSym2 ((k : ℤ) + 1) α₁ α₂ =
      (α₁ + α₂) * completeHomogSym2 (k : ℤ) α₁ α₂ -
        α₁ * α₂ * completeHomogSym2 ((k : ℤ) - 1) α₁ α₂ := by
  have h1 := completeHomogSym2_sub_mul_right (k + 1) α₁ α₂
  rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, pow_succ' α₁ k] at h1
  have h2 := completeHomogSym2_sub_mul_right k α₁ α₂
  rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega]
  linear_combination h1 - α₁ * h2

/-- Inversion identity $h_k(\alpha_1^{-1}, \alpha_2^{-1}) = (\alpha_1 \alpha_2)^{-k}
h_k(\alpha_1, \alpha_2)$ for all $k \in \mathbb{Z}$ and $\alpha_1, \alpha_2 \neq 0$. -/
theorem completeHomogSym2_inv (k : ℤ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    completeHomogSym2 k α₁⁻¹ α₂⁻¹ = (α₁ * α₂) ^ (-k) * completeHomogSym2 k α₁ α₂ := by
  by_cases hk : k < 0
  · simp [hk]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
    rw [completeHomogSym2_natCast, completeHomogSym2_symm (n : ℤ) α₁ α₂, completeHomogSym2_natCast]
    rw [zpow_neg, zpow_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : (α₁ * α₂) ^ n = α₁ ^ j * α₁ ^ (n - j) * (α₂ ^ j * α₂ ^ (n - j)) := by
      rw [mul_pow, ← pow_add α₁, ← pow_add α₂, Nat.add_sub_of_le hjn]
    rw [hmul, inv_pow, inv_pow]
    have hp1 : α₁ ^ j ≠ 0 := pow_ne_zero j hα₁
    have hp2 : α₂ ^ (n - j) ≠ 0 := pow_ne_zero (n - j) hα₂
    field_simp [hp1, hp2]

/-- Triangle-inequality bound $\|h_k(\alpha_1, \alpha_2)\| \le (k + 1) \max(\|\alpha_1\|,
\|\alpha_2\|)^k$ for all $k \in \mathbb{N}$. -/
theorem norm_completeHomogSym2_le (k : ℕ) (α₁ α₂ : ℂ) :
    ‖completeHomogSym2 (k : ℤ) α₁ α₂‖ ≤ (k + 1 : ℝ) * max ‖α₁‖ ‖α₂‖ ^ k := by
  rw [completeHomogSym2_natCast]
  calc
    ‖∑ j ∈ Finset.range (k + 1), α₁ ^ j * α₂ ^ (k - j)‖
      ≤ ∑ j ∈ Finset.range (k + 1), ‖α₁ ^ j * α₂ ^ (k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1), max ‖α₁‖ ‖α₂‖ ^ k := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul, norm_pow, norm_pow]
      conv_rhs => rw [← Nat.add_sub_of_le hjk, pow_add]
      have hnonneg : 0 ≤ max ‖α₁‖ ‖α₂‖ := le_trans (norm_nonneg α₁) (le_max_left _ _)
      refine mul_le_mul ?_ ?_ (pow_nonneg (norm_nonneg α₂) (k - j)) (pow_nonneg hnonneg j)
      · exact pow_le_pow_left₀ (norm_nonneg α₁) (le_max_left _ _) j
      · exact pow_le_pow_left₀ (norm_nonneg α₂) (le_max_right _ _) (k - j)
    _ = (k + 1 : ℝ) * max ‖α₁‖ ‖α₂‖ ^ k := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rfl

/-- Summability of $(k + 1) r^k$ for $0 \le r < 1$. -/
theorem summable_linear_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ k) := by
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 1 * r ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])
  have h0 : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0 hr1
  convert h1.add h0 using 1
  ext k
  ring

/-- One-step difference telescoping $(1 - r) \sum_{k=0}^\infty f(k) = f(0) +
\sum_{k=0}^\infty (f(k + 1) - r f(k))$ for any summable series $f : \mathbb{N} \to \mathbb{C}$. -/
theorem one_sub_mul_tsum {f : ℕ → ℂ} (hf : Summable f) (r : ℂ) :
    (1 - r) * ∑' k : ℕ, f k = f 0 + ∑' k : ℕ, (f (k + 1) - r * f k) := by
  have hf_shift : Summable (fun k : ℕ ↦ f (k + 1)) := (summable_nat_add_iff 1).mpr hf
  have hf_mul : Summable (fun k : ℕ ↦ r * f k) := hf.mul_left r
  rw [hf_shift.tsum_sub hf_mul, tsum_mul_left, hf.tsum_eq_zero_add]
  ring

/-- Summability of $\sum_{k=0}^\infty h_k(\alpha_1, \alpha_2) t^k$ for $\|\alpha_1 t\| < 1$ and
$\|\alpha_2 t\| < 1$. -/
theorem summable_completeHomogSym2_mul_pow {α₁ α₂ t : ℂ}
    (h₁ : ‖α₁ * t‖ < 1) (h₂ : ‖α₂ * t‖ < 1) :
    Summable (fun k : ℕ ↦ completeHomogSym2 (k : ℤ) α₁ α₂ * t ^ k) := by
  set r : ℝ := max ‖α₁ * t‖ ‖α₂ * t‖
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) (le_max_left _ _)
  refine Summable.of_norm_bounded (summable_linear_mul_pow hr0 (max_lt h₁ h₂)) fun k ↦ ?_
  rw [norm_mul, norm_pow]
  calc
    ‖completeHomogSym2 (k : ℤ) α₁ α₂‖ * ‖t‖ ^ k
      ≤ ((k : ℝ) + 1) * max ‖α₁‖ ‖α₂‖ ^ k * ‖t‖ ^ k :=
        mul_le_mul_of_nonneg_right
          (norm_completeHomogSym2_le k α₁ α₂) (pow_nonneg (norm_nonneg t) k)
    _ = ((k : ℝ) + 1) * r ^ k := by
        rw [mul_assoc, ← mul_pow, max_mul_of_nonneg _ _ (norm_nonneg t), ← norm_mul, ← norm_mul]

/-- Two-variable Cauchy generating function
$\sum_{k=0}^\infty h_k(\alpha_1, \alpha_2) t^k = (1 - \alpha_1 t)^{-1} (1 - \alpha_2 t)^{-1}$
valid for all $\alpha_1, \alpha_2, t \in \mathbb{C}$ with $\|\alpha_1 t\| < 1$ and
$\|\alpha_2 t\| < 1$, including $\alpha_1 = \alpha_2$. -/
theorem hasSum_completeHomogSym2_mul_pow {α₁ α₂ t : ℂ}
    (h₁ : ‖α₁ * t‖ < 1) (h₂ : ‖α₂ * t‖ < 1) :
    HasSum (fun k : ℕ ↦ completeHomogSym2 (k : ℤ) α₁ α₂ * t ^ k)
      ((1 - α₁ * t)⁻¹ * (1 - α₂ * t)⁻¹) := by
  have hsum := summable_completeHomogSym2_mul_pow h₁ h₂
  suffices htsum : ∑' k : ℕ, completeHomogSym2 (k : ℤ) α₁ α₂ * t ^ k =
      (1 - α₁ * t)⁻¹ * (1 - α₂ * t)⁻¹ from htsum ▸ hsum.hasSum
  have hsub1 : 1 - α₁ * t ≠ 0 := fun h0 ↦ by
    rw [(sub_eq_zero.mp h0).symm, norm_one] at h₁
    exact lt_irrefl 1 h₁
  have hsub2 : 1 - α₂ * t ≠ 0 := fun h0 ↦ by
    rw [(sub_eq_zero.mp h0).symm, norm_one] at h₂
    exact lt_irrefl 1 h₂
  have hrel := one_sub_mul_tsum hsum (α₂ * t)
  have hstep : (fun k : ℕ ↦
      completeHomogSym2 ((k + 1 : ℕ) : ℤ) α₁ α₂ * t ^ (k + 1) -
        α₂ * t * (completeHomogSym2 (k : ℤ) α₁ α₂ * t ^ k)) =
      fun k : ℕ ↦ α₁ * t * (α₁ * t) ^ k := by
    ext k
    have hrec := completeHomogSym2_sub_mul_right (k + 1) α₁ α₂
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega] at hrec
    calc
      completeHomogSym2 ((k + 1 : ℕ) : ℤ) α₁ α₂ * t ^ (k + 1) -
          α₂ * t * (completeHomogSym2 (k : ℤ) α₁ α₂ * t ^ k)
        = (completeHomogSym2 ((k + 1 : ℕ) : ℤ) α₁ α₂ -
            α₂ * completeHomogSym2 (k : ℤ) α₁ α₂) * t ^ (k + 1) := by ring
      _ = α₁ * t * (α₁ * t) ^ k := by rw [hrec, ← mul_pow, pow_succ']
  rw [hstep, (summable_geometric_of_norm_lt_one h₁).tsum_mul_left,
    tsum_geometric_of_norm_lt_one h₁] at hrel
  simp only [Nat.cast_zero, completeHomogSym2_zero, pow_zero, mul_one] at hrel
  have h1 : 1 + α₁ * t * (1 - α₁ * t)⁻¹ = (1 - α₁ * t)⁻¹ := by
    field_simp [hsub1]
    ring
  rw [h1] at hrel
  calc
    ∑' k : ℕ, completeHomogSym2 (k : ℤ) α₁ α₂ * t ^ k
      = (1 - α₂ * t)⁻¹ * ((1 - α₂ * t) *
          ∑' k : ℕ, completeHomogSym2 (k : ℤ) α₁ α₂ * t ^ k) := by field_simp [hsub2]
    _ = (1 - α₁ * t)⁻¹ * (1 - α₂ * t)⁻¹ := by rw [hrel, mul_comm]

/-! ### 2. Macdonald Zonal Spherical Function and Hecke $T_1$ Eigenvalue on Split $\mathrm{GL}_2$ -/

/-- Macdonald's explicit zonal spherical function $\Omega_{\alpha_1, \alpha_2}$ on Cartan
representatives $\mathrm{diag}(\varpi^{m_1}, \varpi^{m_2}) \in \mathrm{GL}_2(F_v)$ in its
division-free Hall-Littlewood polynomial form, valid for all $\alpha_1, \alpha_2 \in \mathbb{C}$. -/
noncomputable def macdonaldZonalGL2 (q : ℝ) (α₁ α₂ : ℂ) (m₁ m₂ : ℤ) : ℂ :=
  let lo := min m₁ m₂
  let k := (m₁ - m₂).natAbs
  if k = 0 then (α₁ * α₂) ^ lo
  else
    (α₁ * α₂) ^ lo * ((Real.sqrt q : ℂ)⁻¹ ^ k / (1 + (q : ℂ)⁻¹)) *
      (completeHomogSym2 (k : ℤ) α₁ α₂ -
        (q : ℂ)⁻¹ * α₁ * α₂ * completeHomogSym2 ((k : ℤ) - 2) α₁ α₂)

/-- Identity normalization $\Omega_{\alpha_1, \alpha_2}(0, 0) = 1$. -/
theorem macdonaldZonalGL2_zero_zero (q : ℝ) (α₁ α₂ : ℂ) :
    macdonaldZonalGL2 q α₁ α₂ 0 0 = 1 := by
  simp [macdonaldZonalGL2]

/-- Scalar diagonal evaluation $\Omega_{\alpha_1, \alpha_2}(m, m) = (\alpha_1 \alpha_2)^m$. -/
@[simp] theorem macdonaldZonalGL2_diag (q : ℝ) (α₁ α₂ : ℂ) (m : ℤ) :
    macdonaldZonalGL2 q α₁ α₂ m m = (α₁ * α₂) ^ m := by
  simp [macdonaldZonalGL2]

/-- Explicit Hall-Littlewood evaluation on dominant $(m_1, m_2)$ with $m_1 > m_2$. -/
theorem macdonaldZonalGL2_of_gt (q : ℝ) (α₁ α₂ : ℂ) {m₁ m₂ : ℤ} (h : m₂ < m₁) :
    macdonaldZonalGL2 q α₁ α₂ m₁ m₂ =
      (α₁ * α₂) ^ m₂ * ((Real.sqrt q : ℂ)⁻¹ ^ (m₁ - m₂).natAbs / (1 + (q : ℂ)⁻¹)) *
        (completeHomogSym2 ((m₁ - m₂).natAbs : ℤ) α₁ α₂ -
          (q : ℂ)⁻¹ * α₁ * α₂ * completeHomogSym2 (((m₁ - m₂).natAbs : ℤ) - 2) α₁ α₂) := by
  have hk : (m₁ - m₂).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr h.ne')
  simp [macdonaldZonalGL2, hk, min_eq_right h.le]

/-- Evaluation of $\Omega_{\alpha_1, \alpha_2}(k, 0)$ for $k \ge 1$. -/
theorem macdonaldZonalGL2_nat_zero (q : ℝ) (α₁ α₂ : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    macdonaldZonalGL2 q α₁ α₂ (k : ℤ) 0 =
      ((Real.sqrt q : ℂ)⁻¹ ^ k / (1 + (q : ℂ)⁻¹)) *
        (completeHomogSym2 (k : ℤ) α₁ α₂ -
          (q : ℂ)⁻¹ * α₁ * α₂ * completeHomogSym2 ((k : ℤ) - 2) α₁ α₂) := by
  have hpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  rw [macdonaldZonalGL2_of_gt q α₁ α₂ hpos]
  simp

/-- Fundamental coweight evaluation
$\Omega_{\alpha_1, \alpha_2}(1, 0) = \frac{q^{-1/2}}{1 + q^{-1}}(\alpha_1 + \alpha_2)$. -/
theorem macdonaldZonalGL2_one_zero (q : ℝ) (α₁ α₂ : ℂ) :
    macdonaldZonalGL2 q α₁ α₂ 1 0 = (Real.sqrt q : ℂ)⁻¹ / (1 + (q : ℂ)⁻¹) * (α₁ + α₂) := by
  simpa using macdonaldZonalGL2_nat_zero q α₁ α₂ (le_refl 1)

/-- Concrete evaluation $\Omega_{1, 1}(1, 0) = 4/5$ at $q = 4$. -/
theorem macdonaldZonalGL2_four_one_one_one_zero : macdonaldZonalGL2 4 1 1 1 0 = 4 / 5 := by
  rw [macdonaldZonalGL2_one_zero]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete evaluation $\Omega_{2, 1/2}(2, 0) = 1$ at $q = 4$. -/
theorem macdonaldZonalGL2_four_two_half_two_zero :
    macdonaldZonalGL2 4 2 (2 : ℂ)⁻¹ 2 0 = 1 := by
  change macdonaldZonalGL2 4 2 (2 : ℂ)⁻¹ ((2 : ℕ) : ℤ) 0 = 1
  rw [macdonaldZonalGL2_nat_zero 4 2 (2 : ℂ)⁻¹ (by omega : 1 ≤ 2)]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Nat.cast_ofNat, sub_self, completeHomogSym2_zero, completeHomogSym2_two]
  norm_num

/-- Coalescing Satake parameter formula: when $\alpha_1 = \alpha_2 = \alpha$ and $k \ge 1$,
$\Omega_{\alpha, \alpha}(k, 0)$ simplifies to a linear polynomial in $k$. -/
theorem macdonaldZonalGL2_coalesce_nat_zero (q : ℝ) (α : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    macdonaldZonalGL2 q α α (k : ℤ) 0 =
      ((Real.sqrt q : ℂ)⁻¹ ^ k / (1 + (q : ℂ)⁻¹)) * α ^ k *
        ((k + 1 : ℂ) - (k - 1 : ℂ) * (q : ℂ)⁻¹) := by
  rw [macdonaldZonalGL2_nat_zero q α α hk, completeHomogSym2_self]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    rw [show (((m + 2 : ℕ) : ℤ) - 2) = (m : ℤ) by omega, completeHomogSym2_self]
    push_cast
    ring

/-- Equivalence with Macdonald's classical $c$-function formula for $\alpha_1 \neq \alpha_2$ on
dominant coweights $m_1 \ge m_2$. -/
theorem macdonaldZonalGL2_eq_cFunction_sum {q : ℝ} (hq : 0 < q)
    {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hne : α₁ ≠ α₂)
    {m₁ m₂ : ℤ} (hm : m₂ ≤ m₁) :
    macdonaldZonalGL2 q α₁ α₂ m₁ m₂ =
      (α₁ * α₂) ^ m₂ * (Real.sqrt q : ℂ)⁻¹ ^ (m₁ - m₂).natAbs /
        ((1 + (q : ℂ)⁻¹) * (α₁ - α₂)) *
        (α₁ ^ ((m₁ - m₂).natAbs + 1) * (1 - (q : ℂ)⁻¹ * α₂ * α₁⁻¹) -
          α₂ ^ ((m₁ - m₂).natAbs + 1) * (1 - (q : ℂ)⁻¹ * α₁ * α₂⁻¹)) := by
  have hsub : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
  have h1q : (1 : ℂ) + (q : ℂ)⁻¹ ≠ 0 := by
    have hpos : 0 < 1 + q⁻¹ := by positivity
    exact_mod_cast hpos.ne'
  rcases eq_or_lt_of_le hm with rfl | hlt
  · simp only [macdonaldZonalGL2_diag, sub_self, Int.natAbs_zero, pow_zero, zero_add, pow_one,
      mul_one]
    field_simp [hα₁, hα₂, hsub, h1q]
    ring
  · rw [macdonaldZonalGL2_of_gt q α₁ α₂ hlt]
    set k := (m₁ - m₂).natAbs
    have hk1 : 1 ≤ k := by
      have hne0 : k ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hlt.ne')
      omega
    have hpoly : (α₁ - α₂) * (completeHomogSym2 (k : ℤ) α₁ α₂ -
          (q : ℂ)⁻¹ * α₁ * α₂ * completeHomogSym2 ((k : ℤ) - 2) α₁ α₂) =
        α₁ ^ (k + 1) * (1 - (q : ℂ)⁻¹ * α₂ * α₁⁻¹) -
          α₂ ^ (k + 1) * (1 - (q : ℂ)⁻¹ * α₁ * α₂⁻¹) := by
      rcases eq_or_lt_of_le hk1 with hkeq | hk2
      · rw [← hkeq]
        simp only [Nat.cast_one, completeHomogSym2_one, (by norm_num : (1 : ℤ) - 2 = -1),
          completeHomogSym2_neg_one, mul_zero, sub_zero]
        field_simp [hα₁, hα₂]
        ring
      · obtain ⟨n, hkn⟩ : ∃ n : ℕ, k = n + 2 := ⟨k - 2, by omega⟩
        rw [hkn, show (((n + 2 : ℕ) : ℤ) - 2) = (n : ℤ) by omega, mul_sub]
        have ht1 := mul_sub_completeHomogSym2 (n + 2) α₁ α₂
        have ht2 := mul_sub_completeHomogSym2 n α₁ α₂
        have hmul2 : (α₁ - α₂) * ((q : ℂ)⁻¹ * α₁ * α₂ * completeHomogSym2 (n : ℤ) α₁ α₂) =
            (q : ℂ)⁻¹ * α₁ * α₂ * (α₁ ^ (n + 1) - α₂ ^ (n + 1)) := by
          linear_combination (q : ℂ)⁻¹ * α₁ * α₂ * ht2
        rw [ht1, hmul2]
        field_simp [hα₁, hα₂]
        ring
    rw [← hpoly, div_mul_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    have hcancel : (α₁ - α₂) * (α₁ - α₂)⁻¹ = 1 := mul_inv_cancel₀ hsub
    linear_combination
      -(α₁ * α₂) ^ m₂ * (Real.sqrt q : ℂ)⁻¹ ^ k * (1 + (q : ℂ)⁻¹)⁻¹ *
        (completeHomogSym2 (k : ℤ) α₁ α₂ -
          (q : ℂ)⁻¹ * α₁ * α₂ * completeHomogSym2 ((k : ℤ) - 2) α₁ α₂) * hcancel

/-- Weyl group symmetry $\Omega_{\alpha_1, \alpha_2}(m_1, m_2) =
\Omega_{\alpha_2, \alpha_1}(m_1, m_2)$ in the Satake parameters. -/
theorem macdonaldZonalGL2_symm_params (q : ℝ) (α₁ α₂ : ℂ) (m₁ m₂ : ℤ) :
    macdonaldZonalGL2 q α₁ α₂ m₁ m₂ = macdonaldZonalGL2 q α₂ α₁ m₁ m₂ := by
  simp only [macdonaldZonalGL2, mul_comm α₁ α₂, completeHomogSym2_symm _ α₁ α₂]
  congr 2
  ring

/-- Cartan coordinate symmetry $\Omega_{\alpha_1, \alpha_2}(m_2, m_1) =
\Omega_{\alpha_1, \alpha_2}(m_1, m_2)$. -/
theorem macdonaldZonalGL2_symm_args (q : ℝ) (α₁ α₂ : ℂ) (m₁ m₂ : ℤ) :
    macdonaldZonalGL2 q α₁ α₂ m₂ m₁ = macdonaldZonalGL2 q α₁ α₂ m₁ m₂ := by
  have habs : (m₂ - m₁).natAbs = (m₁ - m₂).natAbs := by rw [← Int.natAbs_neg, neg_sub]
  simp only [macdonaldZonalGL2, min_comm m₂ m₁, habs]

/-- Central character equivariance
$\Omega_{\alpha_1, \alpha_2}(m_1 + c, m_2 + c) =
(\alpha_1 \alpha_2)^c \Omega_{\alpha_1, \alpha_2}(m_1, m_2)$. -/
theorem macdonaldZonalGL2_shift (q : ℝ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (m₁ m₂ c : ℤ) :
    macdonaldZonalGL2 q α₁ α₂ (m₁ + c) (m₂ + c) =
      (α₁ * α₂) ^ c * macdonaldZonalGL2 q α₁ α₂ m₁ m₂ := by
  have hprod : α₁ * α₂ ≠ 0 := mul_ne_zero hα₁ hα₂
  simp only [macdonaldZonalGL2, min_add_add_right, add_sub_add_right_eq_sub]
  split_ifs
  · rw [zpow_add₀ hprod, mul_comm]
  · rw [zpow_add₀ hprod]
    ring

/-- Contragredient inversion $\Omega_{\alpha_1, \alpha_2}(-m_1, -m_2) =
\Omega_{\alpha_1^{-1}, \alpha_2^{-1}}(m_1, m_2)$. -/
theorem macdonaldZonalGL2_neg (q : ℝ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (m₁ m₂ : ℤ) :
    macdonaldZonalGL2 q α₁ α₂ (-m₁) (-m₂) = macdonaldZonalGL2 q α₁⁻¹ α₂⁻¹ m₁ m₂ := by
  wlog hm : m₂ ≤ m₁ generalizing m₁ m₂
  · rw [macdonaldZonalGL2_symm_args q α₁ α₂ (-m₂) (-m₁)]
    rw [this m₂ m₁ (le_of_not_ge hm), macdonaldZonalGL2_symm_args]
  have hprod : α₁ * α₂ ≠ 0 := mul_ne_zero hα₁ hα₂
  have hinv_prod : α₁⁻¹ * α₂⁻¹ = (α₁ * α₂)⁻¹ := (mul_inv α₁ α₂).symm
  rcases eq_or_lt_of_le hm with rfl | hlt
  · simp only [macdonaldZonalGL2_diag, zpow_neg]
    rw [← inv_zpow, mul_inv]
  · have hmin_neg : min (-m₁) (-m₂) = -m₁ := min_eq_left (neg_le_neg hlt.le)
    have hmin_pos : min m₁ m₂ = m₂ := min_eq_right hlt.le
    have habs : (-m₁ - -m₂).natAbs = (m₁ - m₂).natAbs := by
      rw [show -m₁ - -m₂ = -(m₁ - m₂) by ring, Int.natAbs_neg]
    have hk_ne : (m₁ - m₂).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hlt.ne')
    simp only [macdonaldZonalGL2, hmin_neg, hmin_pos, habs, hk_ne, ↓reduceIte]
    set k := (m₁ - m₂).natAbs
    have hk_cast : (k : ℤ) = m₁ - m₂ := Int.natAbs_of_nonneg (sub_nonneg.mpr hlt.le)
    rw [completeHomogSym2_inv (k : ℤ) hα₁ hα₂, completeHomogSym2_inv ((k : ℤ) - 2) hα₁ hα₂]
    have hz1 : (α₁⁻¹ * α₂⁻¹) ^ m₂ * (α₁ * α₂) ^ (-(k : ℤ)) = (α₁ * α₂) ^ (-m₁) := by
      rw [hinv_prod, inv_zpow, ← zpow_neg, ← zpow_add₀ hprod, hk_cast]
      congr 1
      ring
    have hz2 : (α₁⁻¹ * α₂⁻¹) ^ m₂ * (α₁⁻¹ * α₂⁻¹ * (α₁ * α₂) ^ (-((k : ℤ) - 2))) =
        (α₁ * α₂) ^ (-m₁) * (α₁ * α₂) := by
      rw [hinv_prod, inv_zpow, ← zpow_neg, ← zpow_neg_one (α₁ * α₂)]
      rw [← zpow_add₀ hprod, ← zpow_add₀ hprod, hk_cast]
      rw [show -m₂ + (-1 + -(m₁ - m₂ - 2)) = -m₁ + 1 by ring, zpow_add_one₀ hprod]
    set S := (Real.sqrt q : ℂ)⁻¹ ^ k / (1 + (q : ℂ)⁻¹)
    set H0 := completeHomogSym2 (k : ℤ) α₁ α₂
    set H2 := completeHomogSym2 ((k : ℤ) - 2) α₁ α₂
    calc
      (α₁ * α₂) ^ (-m₁) * S * (H0 - (q : ℂ)⁻¹ * α₁ * α₂ * H2)
        = (α₁ * α₂) ^ (-m₁) * S * H0 -
            (q : ℂ)⁻¹ * ((α₁ * α₂) ^ (-m₁) * (α₁ * α₂)) * S * H2 := by ring
      _ = (α₁⁻¹ * α₂⁻¹) ^ m₂ * S *
            ((α₁ * α₂) ^ (-(k : ℤ)) * H0 -
              (q : ℂ)⁻¹ * α₁⁻¹ * α₂⁻¹ * ((α₁ * α₂) ^ (-((k : ℤ) - 2)) * H2)) := by
            rw [← hz2, ← hz1]
            ring

/-- Contragredient inversion on $\mathrm{diag}(\varpi^{-k}, 1)$. -/
theorem macdonaldZonalGL2_neg_nat_zero (q : ℝ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (k : ℕ) :
    macdonaldZonalGL2 q α₁ α₂ (-(k : ℤ)) 0 = macdonaldZonalGL2 q α₁⁻¹ α₂⁻¹ (k : ℤ) 0 := by
  simpa using macdonaldZonalGL2_neg q hα₁ hα₂ (k : ℤ) 0

/-- Right-coordinate reduction $\Omega_{\alpha_1, \alpha_2}(m_1, m_2) =
(\alpha_1 \alpha_2)^{m_2} \Omega_{\alpha_1, \alpha_2}(m_1 - m_2, 0)$. -/
theorem macdonaldZonalGL2_sub_right (q : ℝ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (m₁ m₂ : ℤ) :
    macdonaldZonalGL2 q α₁ α₂ m₁ m₂ =
      (α₁ * α₂) ^ m₂ * macdonaldZonalGL2 q α₁ α₂ (m₁ - m₂) 0 := by
  have hshift := macdonaldZonalGL2_shift q hα₁ hα₂ (m₁ - m₂) 0 m₂
  rwa [sub_add_cancel, zero_add] at hshift

/-- Action of the spherical Hecke operator $T_1 = \mathbf{1}_{K \mathrm{diag}(\varpi, 1) K}$
on a $K$-bi-invariant function $f : \mathbb{Z} \to \mathbb{Z} \to \mathbb{C}$ on Cartan
representatives $\mathrm{diag}(\varpi^{m_1}, \varpi^{m_2})$. -/
noncomputable def heckeT1GL2 (q : ℝ) (f : ℤ → ℤ → ℂ) (m₁ m₂ : ℤ) : ℂ :=
  if m₁ = m₂ then ((q : ℂ) + 1) * f (m₁ + 1) m₂
  else if m₂ < m₁ then (q : ℂ) * f (m₁ + 1) m₂ + f m₁ (m₂ + 1)
  else f (m₁ + 1) m₂ + (q : ℂ) * f m₁ (m₂ + 1)

/-- On scalar Cartan points $(m, m)$, $(T_1 f)(m, m) = (q + 1) f(m + 1, m)$. -/
@[simp] theorem heckeT1GL2_diag (q : ℝ) (f : ℤ → ℤ → ℂ) (m : ℤ) :
    heckeT1GL2 q f m m = ((q : ℂ) + 1) * f (m + 1) m := by
  simp [heckeT1GL2]

/-- On constant functions, $T_1$ multiplies by the double-coset degree $q + 1$. -/
@[simp] theorem heckeT1GL2_const (q : ℝ) (c : ℂ) (m₁ m₂ : ℤ) :
    heckeT1GL2 q (fun _ _ ↦ c) m₁ m₂ = ((q : ℂ) + 1) * c := by
  simp only [heckeT1GL2]
  split_ifs
  · rfl
  · ring
  · ring

/-- Concrete evaluation $(T_1 \mathbf{1})(2, 0) = 5$ at $q = 4$. -/
theorem heckeT1GL2_four_const_one : heckeT1GL2 4 (fun _ _ ↦ 1) 2 0 = 5 := by
  rw [heckeT1GL2_const]
  norm_num

/-- **Spherical Hecke Eigenvalue Identity on $\mathrm{GL}_2(F_v)$**:
Macdonald's zonal spherical function $\Omega_{\alpha_1, \alpha_2}$ is a joint eigenfunction of
$T_1$ across all Cartan representatives $(m_1, m_2) \in \mathbb{Z}^2$ with Satake eigenvalue
$q^{1/2}(\alpha_1 + \alpha_2)$. -/
theorem heckeT1_macdonaldZonal {q : ℝ} (hq : 0 < q)
    {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (m₁ m₂ : ℤ) :
    heckeT1GL2 q (macdonaldZonalGL2 q α₁ α₂) m₁ m₂ =
      (Real.sqrt q : ℂ) * (α₁ + α₂) * macdonaldZonalGL2 q α₁ α₂ m₁ m₂ := by
  wlog hm : m₂ ≤ m₁ generalizing m₁ m₂
  · have hlt : m₁ < m₂ := not_le.mp hm
    have hswap : heckeT1GL2 q (macdonaldZonalGL2 q α₁ α₂) m₁ m₂ =
        heckeT1GL2 q (macdonaldZonalGL2 q α₁ α₂) m₂ m₁ := by
      simp only [heckeT1GL2, hlt.ne, hlt.ne', not_lt.mpr hlt.le, hlt, ↓reduceIte]
      rw [macdonaldZonalGL2_symm_args q α₁ α₂ m₂ (m₁ + 1)]
      rw [macdonaldZonalGL2_symm_args q α₁ α₂ (m₂ + 1) m₁, add_comm]
    rw [hswap, this m₂ m₁ hlt.le, macdonaldZonalGL2_symm_args]
  have hsqc : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  have hsq2 : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by exact_mod_cast Real.sq_sqrt hq.le
  have h1q : (1 : ℂ) + (q : ℂ)⁻¹ ≠ 0 := by
    have hpos : 0 < 1 + q⁻¹ := by positivity
    exact_mod_cast hpos.ne'
  have hq_inv_pow (m : ℕ) :
      (q : ℂ) * (Real.sqrt q : ℂ)⁻¹ ^ (m + 1) = (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ)⁻¹ ^ m := by
    rw [← hsq2, sq, pow_succ', mul_assoc (Real.sqrt q : ℂ)]
    rw [← mul_assoc (Real.sqrt q : ℂ) (Real.sqrt q : ℂ)⁻¹, mul_inv_cancel₀ hsqc, one_mul]
  rcases eq_or_lt_of_le hm with rfl | hgt
  · rw [heckeT1GL2_diag, macdonaldZonalGL2_diag]
    rw [macdonaldZonalGL2_sub_right q hα₁ hα₂ (m₂ + 1) m₂, add_sub_cancel_left]
    rw [macdonaldZonalGL2_one_zero]
    have hscalar : ((q : ℂ) + 1) * ((Real.sqrt q : ℂ)⁻¹ / (1 + (q : ℂ)⁻¹)) = (Real.sqrt q : ℂ) := by
      rw [← mul_div_assoc, div_eq_iff h1q, ← hsq2, ← inv_pow]
      have hsq1 : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsqc
      linear_combination ((Real.sqrt q : ℂ) - (Real.sqrt q : ℂ)⁻¹) * hsq1
    linear_combination (α₁ * α₂) ^ m₂ * (α₁ + α₂) * hscalar
  · simp only [heckeT1GL2, hgt.ne', hgt, ↓reduceIte]
    set k := (m₁ - m₂).natAbs
    have hk : 1 ≤ k := by
      have hne0 : k ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hgt.ne')
      omega
    have hkc : (k : ℤ) = m₁ - m₂ := Int.natAbs_of_nonneg (sub_nonneg.mpr hgt.le)
    have h1 : macdonaldZonalGL2 q α₁ α₂ (m₁ + 1) m₂ =
        (α₁ * α₂) ^ m₂ * macdonaldZonalGL2 q α₁ α₂ ((k + 1 : ℕ) : ℤ) 0 := by
      rw [macdonaldZonalGL2_sub_right q hα₁ hα₂ (m₁ + 1) m₂]
      rw [show m₁ + 1 - m₂ = ((k + 1 : ℕ) : ℤ) by omega]
    have h2 : macdonaldZonalGL2 q α₁ α₂ m₁ (m₂ + 1) =
        (α₁ * α₂) ^ m₂ * ((α₁ * α₂) * macdonaldZonalGL2 q α₁ α₂ ((k : ℤ) - 1) 0) := by
      rw [macdonaldZonalGL2_sub_right q hα₁ hα₂ m₁ (m₂ + 1)]
      rw [zpow_add_one₀ (mul_ne_zero hα₁ hα₂), show m₁ - (m₂ + 1) = (k : ℤ) - 1 by omega]
      ring
    have h3 : macdonaldZonalGL2 q α₁ α₂ m₁ m₂ =
        (α₁ * α₂) ^ m₂ * macdonaldZonalGL2 q α₁ α₂ (k : ℤ) 0 := by
      rw [macdonaldZonalGL2_sub_right q hα₁ hα₂ m₁ m₂, hkc]
    rw [h1, h2, h3]
    suffices hdom :
        (q : ℂ) * macdonaldZonalGL2 q α₁ α₂ ((k + 1 : ℕ) : ℤ) 0 +
            (α₁ * α₂) * macdonaldZonalGL2 q α₁ α₂ ((k : ℤ) - 1) 0 =
          (Real.sqrt q : ℂ) * (α₁ + α₂) * macdonaldZonalGL2 q α₁ α₂ (k : ℤ) 0 by
      linear_combination (α₁ * α₂) ^ m₂ * hdom
    rw [macdonaldZonalGL2_nat_zero q α₁ α₂ (by omega : 1 ≤ k + 1)]
    rw [macdonaldZonalGL2_nat_zero q α₁ α₂ hk]
    rcases eq_or_lt_of_le hk with hkeq | hk2
    · rw [← hkeq]
      simp only [Nat.cast_one, sub_self, macdonaldZonalGL2_zero_zero, mul_one,
        Nat.reduceAdd, Nat.cast_ofNat, completeHomogSym2_one, completeHomogSym2_two,
        completeHomogSym2_zero, (by norm_num : (1 : ℤ) - 2 = -1),
        completeHomogSym2_neg_one, mul_zero, sub_zero]
      have hq1 : (q : ℂ) * (Real.sqrt q : ℂ)⁻¹ ^ 2 = 1 := by
        rw [← hsq2, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hsqc)]
      have hsq1 : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsqc
      have h1q_inv : (1 + (q : ℂ)⁻¹) * (1 + (q : ℂ)⁻¹)⁻¹ = 1 := mul_inv_cancel₀ h1q
      simp only [div_eq_mul_inv]
      linear_combination
        (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2 - (q : ℂ)⁻¹ * α₁ * α₂) * (1 + (q : ℂ)⁻¹)⁻¹ * hq1 -
          α₁ * α₂ * h1q_inv - (α₁ + α₂) ^ 2 * (1 + (q : ℂ)⁻¹)⁻¹ * hsq1
    · obtain ⟨n, hkn⟩ : ∃ n : ℕ, k = n + 2 := ⟨k - 2, by omega⟩
      rw [hkn, show (((n + 2 : ℕ) : ℤ) - 1) = ((n + 1 : ℕ) : ℤ) by omega]
      rw [macdonaldZonalGL2_nat_zero q α₁ α₂ (by omega : 1 ≤ n + 1)]
      have hrec_hi := completeHomogSym2_two_step_recurrence (n + 2) α₁ α₂
      have hrec_lo := completeHomogSym2_two_step_recurrence n α₁ α₂
      rw [show (((n + 2 + 1 : ℕ) : ℤ) - 2) = (n : ℤ) + 1 by omega]
      rw [show ((n + 2 + 1 : ℕ) : ℤ) = ((n + 2 : ℕ) : ℤ) + 1 by omega]
      rw [show (((n + 2 : ℕ) : ℤ) - 2) = (n : ℤ) by omega]
      rw [show (((n + 1 : ℕ) : ℤ) - 2) = (n : ℤ) - 1 by omega]
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
      rw [hrec_hi, show (((n + 2 : ℕ) : ℤ) - 1) = (n : ℤ) + 1 by omega, hrec_lo]
      set Hn2 := completeHomogSym2 ((n + 2 : ℕ) : ℤ) α₁ α₂
      set Hn := completeHomogSym2 (n : ℤ) α₁ α₂
      set Hnm1 := completeHomogSym2 ((n : ℤ) - 1) α₁ α₂
      have hqn1 : (q : ℂ) * (Real.sqrt q : ℂ)⁻¹ ^ (n + 2 + 1) = (Real.sqrt q : ℂ)⁻¹ ^ (n + 1) := by
        rw [hq_inv_pow (n + 2), pow_succ' _ (n + 1), ← mul_assoc, mul_inv_cancel₀ hsqc, one_mul]
      have hsq_step : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ)⁻¹ ^ (n + 2) =
          (Real.sqrt q : ℂ)⁻¹ ^ (n + 1) := by
        rw [pow_succ' _ (n + 1), ← mul_assoc, mul_inv_cancel₀ hsqc, one_mul]
      simp only [div_eq_mul_inv]
      linear_combination
        ((α₁ + α₂) * Hn2 - α₁ * α₂ * ((α₁ + α₂) * Hn - α₁ * α₂ * Hnm1) -
          (q : ℂ)⁻¹ * α₁ * α₂ * ((α₁ + α₂) * Hn - α₁ * α₂ * Hnm1)) *
          (1 + (q : ℂ)⁻¹)⁻¹ * hqn1 -
        (α₁ + α₂) * (Hn2 - (q : ℂ)⁻¹ * α₁ * α₂ * Hn) * (1 + (q : ℂ)⁻¹)⁻¹ * hsq_step

/-- Concrete evaluation $(T_1 \Omega_{1, 1})(0, 0) = 4$ at $q = 4$. -/
theorem heckeT1GL2_four_macdonald_zero_zero :
    heckeT1GL2 4 (macdonaldZonalGL2 4 1 1) 0 0 = 4 := by
  rw [heckeT1_macdonaldZonal (by norm_num) one_ne_zero one_ne_zero 0 0, macdonaldZonalGL2_zero_zero]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-! ### 3. Rank-One $BC_1$ Macdonald Zonal Spherical Functions and Hecke $T_1$ Eigenvalue -/

/-- Division-free rank-one $BC_1$ Macdonald zonal spherical function with half-root parameters
$(A, B) = ((q_0 q_1)^{-1/2}, q_0^{-1/2} q_1^{1/2})$, valid for all $\alpha \in \mathbb{C}$
(including the Weyl fixed points $\alpha = \pm 1$). -/
noncomputable def macdonaldZonalBC1 (A B α : ℂ) (m : ℤ) : ℂ :=
  let k := m.natAbs
  if k = 0 then 1
  else
    (A ^ k / (1 + A * B)) *
      (completeHomogSym2 (k : ℤ) α α⁻¹ +
        (B - A) * completeHomogSym2 ((k : ℤ) - 1) α α⁻¹ -
        A * B * completeHomogSym2 ((k : ℤ) - 2) α α⁻¹)

/-- Identity normalization $\Omega_\alpha^{(A, B)}(0) = 1$. -/
@[simp] theorem macdonaldZonalBC1_zero (A B α : ℂ) : macdonaldZonalBC1 A B α 0 = 1 := by
  simp [macdonaldZonalBC1]

/-- Cartan Weyl parity $\Omega_\alpha^{(A, B)}(-m) = \Omega_\alpha^{(A, B)}(m)$. -/
@[simp] theorem macdonaldZonalBC1_neg (A B α : ℂ) (m : ℤ) :
    macdonaldZonalBC1 A B α (-m) = macdonaldZonalBC1 A B α m := by
  simp [macdonaldZonalBC1, Int.natAbs_neg]

/-- Reduction of `macdonaldZonalBC1` from $m \in \mathbb{Z}$ to $m.\mathrm{natAbs}$. -/
theorem macdonaldZonalBC1_natAbs (A B α : ℂ) (m : ℤ) :
    macdonaldZonalBC1 A B α m = macdonaldZonalBC1 A B α (m.natAbs : ℤ) := by
  simp only [macdonaldZonalBC1, Int.natAbs_natCast]

/-- Satake Weyl reflection invariance $\Omega_{\alpha^{-1}}^{(A, B)}(m) =
\Omega_\alpha^{(A, B)}(m)$. -/
theorem macdonaldZonalBC1_inv (A B α : ℂ) (m : ℤ) :
    macdonaldZonalBC1 A B α⁻¹ m = macdonaldZonalBC1 A B α m := by
  simp only [macdonaldZonalBC1, inv_inv, completeHomogSym2_symm _ α⁻¹ α]

/-- Evaluation of `macdonaldZonalBC1` at $k \ge 1$. -/
theorem macdonaldZonalBC1_nat_pos (A B α : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    macdonaldZonalBC1 A B α (k : ℤ) =
      (A ^ k / (1 + A * B)) *
        (completeHomogSym2 (k : ℤ) α α⁻¹ +
          (B - A) * completeHomogSym2 ((k : ℤ) - 1) α α⁻¹ -
          A * B * completeHomogSym2 ((k : ℤ) - 2) α α⁻¹) := by
  have hk0 : k ≠ 0 := by omega
  simp [macdonaldZonalBC1, hk0]

/-- Fundamental coweight evaluation $\Omega_\alpha^{(A, B)}(1) =
\frac{A}{1 + A B}(\alpha + \alpha^{-1} + B - A)$. -/
theorem macdonaldZonalBC1_one (A B α : ℂ) :
    macdonaldZonalBC1 A B α 1 = (A / (1 + A * B)) * (α + α⁻¹ + B - A) := by
  have h := macdonaldZonalBC1_nat_pos A B α (le_refl 1)
  simp only [Nat.cast_one, pow_one, completeHomogSym2_one, sub_self, completeHomogSym2_zero,
    (by norm_num : (1 : ℤ) - 2 = -1), completeHomogSym2_neg_one, mul_zero, sub_zero] at h
  rw [h]
  ring

/-- Concrete witnesses for `macdonaldZonalBC1`. -/
theorem macdonaldZonalBC1_concrete_vals :
    macdonaldZonalBC1 (3 : ℂ)⁻¹ 1 1 1 = 2 / 3 ∧
      macdonaldZonalBC1 (9 : ℂ)⁻¹ (3 : ℂ)⁻¹ 1 1 = 5 / 21 := by
  rw [macdonaldZonalBC1_one, macdonaldZonalBC1_one]
  norm_num

/-- Equal-parameter specialization $(A, B) = (q^{-1/2}, q^{-1/2})$ recovers split
$\mathrm{PGL}_2(F_v) \subset \mathrm{GL}_2(F_v)$ Macdonald spherical values. -/
theorem macdonaldZonalBC1_eq_macdonaldZonalGL2 {q : ℝ} (hq : 0 ≤ q) {α : ℂ} (hα : α ≠ 0) (k : ℕ) :
    macdonaldZonalBC1 (Real.sqrt q : ℂ)⁻¹ (Real.sqrt q : ℂ)⁻¹ α (k : ℤ) =
      macdonaldZonalGL2 q α α⁻¹ (k : ℤ) 0 := by
  have hsq2 : (Real.sqrt q : ℂ)⁻¹ * (Real.sqrt q : ℂ)⁻¹ = (q : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq]
    congr 1
    exact_mod_cast Real.sq_sqrt hq
  cases k with
  | zero => simp
  | succ n =>
    rw [macdonaldZonalBC1_nat_pos _ _ _ (by omega : 1 ≤ n + 1)]
    rw [macdonaldZonalGL2_nat_zero q α α⁻¹ (by omega : 1 ≤ n + 1)]
    rw [hsq2, mul_inv_cancel_right₀ hα]
    ring

/-- Rank-one $BC_1$ spherical Hecke operator $T_1 = \mathbf{1}_{K a_1 K}$ for alcove-wall indices
$(q_0, q_1)$: coset weights $(q_0 q_1 + q_1)$ at $m = 0$ and $(q_0 q_1, q_1 - 1, 1)$ for
$|m| \ge 1$. -/
noncomputable def heckeT1BC1 (q₀ q₁ : ℂ) (f : ℤ → ℂ) (m : ℤ) : ℂ :=
  if m.natAbs = 0 then (q₀ * q₁ + q₁) * f 1
  else
    q₀ * q₁ * f ((m.natAbs + 1 : ℕ) : ℤ) + (q₁ - 1) * f (m.natAbs : ℤ) +
      f ((m.natAbs - 1 : ℕ) : ℤ)

/-- At $m = 0$, $(T_1 f)(0) = (q_0 q_1 + q_1) f(1)$. -/
@[simp] theorem heckeT1BC1_zero (q₀ q₁ : ℂ) (f : ℤ → ℂ) :
    heckeT1BC1 q₀ q₁ f 0 = (q₀ * q₁ + q₁) * f 1 := by
  simp [heckeT1BC1]

/-- On constant functions, `heckeT1BC1` multiplies by the double-coset degree $q_0 q_1 + q_1$. -/
@[simp] theorem heckeT1BC1_const (q₀ q₁ c : ℂ) (m : ℤ) :
    heckeT1BC1 q₀ q₁ (fun _ ↦ c) m = (q₀ * q₁ + q₁) * c := by
  simp only [heckeT1BC1]
  split_ifs
  · rfl
  · ring

/-- Concrete evaluation of `heckeT1BC1` on $\mathbf{1}$ for $\mathrm{U}(1,1)$ at $q = 3$. -/
theorem heckeT1BC1_three_three_const_one : heckeT1BC1 3 3 (fun _ ↦ 1) 2 = 12 := by
  rw [heckeT1BC1_const]
  norm_num

/-- **Rank-One $BC_1$ Spherical Hecke Eigenvalue Identity**:
For $A, B, \alpha \in \mathbb{C}^\times$ with $1 + A B \neq 0$, setting $q_0 = (A B)^{-1}$ and
$q_1 = B A^{-1}$, $\Omega_\alpha^{(A, B)}$ is an eigenfunction of `heckeT1BC1` across all
$m \in \mathbb{Z}$ with Satake eigenvalue $A^{-1}(\alpha + \alpha^{-1} + B - A)$. -/
theorem heckeT1BC1_macdonaldZonalBC1 {A B α : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : 1 + A * B ≠ 0) (hα : α ≠ 0) (m : ℤ) :
    heckeT1BC1 ((A * B)⁻¹) (B * A⁻¹) (macdonaldZonalBC1 A B α) m =
      A⁻¹ * (α + α⁻¹ + B - A) * macdonaldZonalBC1 A B α m := by
  have hq01 : (A * B)⁻¹ * (B * A⁻¹) = (A ^ 2)⁻¹ := by
    simp only [inv_eq_one_div]
    field_simp [hA, hB]
  rcases Nat.eq_zero_or_pos m.natAbs with h0 | hkpos
  · simp only [heckeT1BC1, h0, ↓reduceIte, macdonaldZonalBC1_one]
    rw [Int.natAbs_eq_zero.mp h0, macdonaldZonalBC1_zero]
    simp only [inv_eq_one_div] at hAB ⊢
    field_simp [hA, hB, hAB]
  · rw [macdonaldZonalBC1_natAbs A B α m]
    simp only [heckeT1BC1, hkpos.ne', ↓reduceIte]
    set k := m.natAbs
    rw [hq01, macdonaldZonalBC1_nat_pos A B α (by omega : 1 ≤ k + 1)]
    rw [macdonaldZonalBC1_nat_pos A B α hkpos]
    have hα_prod : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkpos) with hkeq | hk2
    · have hk1 : k = 1 := hkeq.symm
      rw [hk1]
      simp only [Nat.sub_self, Nat.cast_zero, macdonaldZonalBC1_zero, Nat.cast_one,
        (by norm_num : ((1 + 1 : ℕ) : ℤ) = 2), (by norm_num : (2 : ℤ) - 1 = 1),
        (by norm_num : (2 : ℤ) - 2 = 0), sub_self, (by norm_num : (1 : ℤ) - 2 = -1),
        completeHomogSym2_two, completeHomogSym2_one, completeHomogSym2_zero,
        completeHomogSym2_neg_one, mul_one, mul_zero, sub_zero]
      simp only [inv_eq_one_div] at hAB ⊢
      field_simp [hA, hAB, hα]
      ring
    · obtain ⟨n, hkn⟩ : ∃ n : ℕ, k = n + 2 := ⟨k - 2, by omega⟩
      rw [hkn, show n + 2 - 1 = n + 1 by omega]
      rw [macdonaldZonalBC1_nat_pos A B α (by omega : 1 ≤ n + 1)]
      have hr_hi := completeHomogSym2_two_step_recurrence (n + 2) α α⁻¹
      have hr_mid := completeHomogSym2_two_step_recurrence (n + 1) α α⁻¹
      have hr_lo := completeHomogSym2_two_step_recurrence n α α⁻¹
      rw [hα_prod, one_mul] at hr_hi hr_mid hr_lo
      rw [show ((n + 2 + 1 : ℕ) : ℤ) - 1 = ((n + 2 : ℕ) : ℤ) by omega]
      rw [show ((n + 2 + 1 : ℕ) : ℤ) - 2 = (n : ℤ) + 1 by omega]
      rw [show ((n + 2 + 1 : ℕ) : ℤ) = ((n + 2 : ℕ) : ℤ) + 1 by omega]
      rw [show (((n + 2 : ℕ) : ℤ) - 1) = ((n + 1 : ℕ) : ℤ) by omega] at hr_hi ⊢
      rw [show (((n + 2 : ℕ) : ℤ) - 2) = (n : ℤ) by omega]
      rw [show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by omega] at hr_mid ⊢
      rw [show (((n + 1 : ℕ) : ℤ) - 2) = (n : ℤ) - 1 by omega]
      rw [hr_hi]
      rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega] at hr_mid
      rw [hr_mid]
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
      rw [hr_lo]
      set Hn := completeHomogSym2 (n : ℤ) α α⁻¹
      set Hnm1 := completeHomogSym2 ((n : ℤ) - 1) α α⁻¹
      simp only [inv_eq_one_div] at hAB ⊢
      field_simp [hA, hAB]
      ring

/-- Second concrete witness for `heckeT1BC1`: eigenvalue $8$ on $\Omega_1^{(1/3, 1)}$ at $m = 0$. -/
theorem heckeT1BC1_three_three_macdonald_zero :
    heckeT1BC1 3 3 (macdonaldZonalBC1 (3 : ℂ)⁻¹ 1 1) 0 = 8 := by
  have heq : heckeT1BC1 (((3 : ℂ)⁻¹ * 1)⁻¹) (1 * ((3 : ℂ)⁻¹)⁻¹)
      (macdonaldZonalBC1 (3 : ℂ)⁻¹ 1 1) 0 =
      ((3 : ℂ)⁻¹)⁻¹ * (1 + 1⁻¹ + 1 - (3 : ℂ)⁻¹) * macdonaldZonalBC1 (3 : ℂ)⁻¹ 1 1 0 :=
    heckeT1BC1_macdonaldZonalBC1 (by norm_num) one_ne_zero (by norm_num) one_ne_zero 0
  rw [macdonaldZonalBC1_zero] at heq
  norm_num at heq ⊢
  exact heq

/-- Inert $\mathrm{U}(1,1)(F_v)$ Macdonald zonal spherical function ($q_0 = q_1 = q$, so
$A = q^{-1}$, $B = 1$). -/
noncomputable def macdonaldZonalU11Inert (q : ℝ) (β : ℂ) (m : ℤ) : ℂ :=
  macdonaldZonalBC1 (q : ℂ)⁻¹ 1 β m

/-- Definitional expansion of `macdonaldZonalU11Inert`. -/
theorem macdonaldZonalU11Inert_def (q : ℝ) (β : ℂ) (m : ℤ) :
    macdonaldZonalU11Inert q β m = macdonaldZonalBC1 (q : ℂ)⁻¹ 1 β m :=
  rfl

/-- Inert $\mathrm{U}(2,1)(F_v)$ Macdonald zonal spherical function ($q_0 = q^3$, $q_1 = q$, so
$A = q^{-2}$, $B = q^{-1}$). -/
noncomputable def macdonaldZonalU21Inert (q : ℝ) (α : ℂ) (m : ℤ) : ℂ :=
  macdonaldZonalBC1 (((q : ℂ)⁻¹) ^ 2) (q : ℂ)⁻¹ α m

/-- Definitional expansion of `macdonaldZonalU21Inert`. -/
theorem macdonaldZonalU21Inert_def (q : ℝ) (α : ℂ) (m : ℤ) :
    macdonaldZonalU21Inert q α m = macdonaldZonalBC1 (((q : ℂ)⁻¹) ^ 2) (q : ℂ)⁻¹ α m :=
  rfl

/-- Identity normalization of `macdonaldZonalU11Inert`. -/
@[simp] theorem macdonaldZonalU11Inert_zero (q : ℝ) (β : ℂ) :
    macdonaldZonalU11Inert q β 0 = 1 :=
  macdonaldZonalBC1_zero _ _ _

/-- Identity normalization of `macdonaldZonalU21Inert`. -/
@[simp] theorem macdonaldZonalU21Inert_zero (q : ℝ) (α : ℂ) :
    macdonaldZonalU21Inert q α 0 = 1 :=
  macdonaldZonalBC1_zero _ _ _

/-- Two concrete evaluations each for `macdonaldZonalU11Inert` and `macdonaldZonalU21Inert` at
$q = 3$. -/
theorem macdonaldZonalInert_three_vals :
    macdonaldZonalU11Inert 3 1 1 = 2 / 3 ∧
      macdonaldZonalU11Inert 3 (-1) 1 = -1 / 3 ∧
      macdonaldZonalU21Inert 3 1 1 = 5 / 21 ∧
      macdonaldZonalU21Inert 3 (-1) 1 = -4 / 21 := by
  simp only [macdonaldZonalU11Inert, macdonaldZonalU21Inert, macdonaldZonalBC1_one]
  norm_num

/-- Relative Cartan double-coset volume $\mathrm{vol}(K_H a_m K_H) / \mathrm{vol}(K_H)$ on
$\mathrm{U}(1,1)(F_v)$ ($q_0 = q_1 = q$): $1$ at $m = 0$ and $q^{2m}(1 + q^{-1})$ for $m \ge 1$. -/
noncomputable def cartanDoubleCosetVolU11Inert (q : ℝ) (m : ℕ) : ℂ :=
  if m = 0 then 1 else ((q : ℂ) ^ (2 * m)) * (1 + (q : ℂ)⁻¹)

/-- Definitional expansion of `cartanDoubleCosetVolU11Inert`. -/
theorem cartanDoubleCosetVolU11Inert_def (q : ℝ) (m : ℕ) :
    cartanDoubleCosetVolU11Inert q m =
      if m = 0 then 1 else ((q : ℂ) ^ (2 * m)) * (1 + (q : ℂ)⁻¹) :=
  rfl

/-- At $m = 0$, `cartanDoubleCosetVolU11Inert` equals $1$. -/
@[simp] theorem cartanDoubleCosetVolU11Inert_zero (q : ℝ) :
    cartanDoubleCosetVolU11Inert q 0 = 1 := by
  simp [cartanDoubleCosetVolU11Inert]

/-- Concrete double-coset volumes on $\mathrm{U}(1,1)(F_v)$ at $q = 3$: $V_1 = 12$ and
$V_2 = 108$. -/
theorem cartanDoubleCosetVolU11Inert_three_vals :
    cartanDoubleCosetVolU11Inert 3 1 = 12 ∧ cartanDoubleCosetVolU11Inert 3 2 = 108 := by
  simp only [cartanDoubleCosetVolU11Inert, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
  norm_num

end UnitaryShimura.MacdonaldBesselIntegral.SphericalCartan
