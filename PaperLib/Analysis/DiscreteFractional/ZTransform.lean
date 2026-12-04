module

public import PaperLib.Analysis.DiscreteFractional.FactorialPower
public import PaperLib.NumericalAnalysis.TimeIntegration.WSGD
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Unilateral Z-Transforms, Discrete Causal Convolutions, and Binomial Kernels

This module develops the unilateral Z-transform $Z[y](z) = \sum_{k=0}^\infty y(k) z^{-k}$ for
complex sequences $y : \mathbb{N} \to \mathbb{C}$, together with the discrete causal convolution
$(\phi * x)(n) = \sum_{s=0}^n \phi(n - s) x(s)$ and exact algebraic/analytic formulas for
iterated forward differences and generalized binomial kernels:

1. **Unilateral Z-transform (`Complex.zTransform`, `Complex.HasAbsZTransform`)**:
   linearity, scaling, forward-shift identity $Z[y(\cdot + 1)](z) = z (Z[y](z) - y(0))$, and
   existence under boundedness assumptions for $|z| > 1$.
2. **Discrete causal convolution (`Complex.discreteConv`)**:
   commutativity $(\phi * x)(n) = (x * \phi)(n)$, zero laws, and the Cauchy-product convolution
   theorem `Complex.zTransform_discreteConv` under absolute convergence.
3. **Iterated forward differences (`fwdDiff 1`)**:
   binomial expansion `(fwdDiff (1 : ℕ))^[k] x n`, preservation of absolute Z-transform
   summability, and the exact Z-transform identity `Complex.zTransform_fwdDiff_iter`:
   $$Z[\Delta^k x](z) = (z - 1)^k Z[x](z) - z \sum_{j=0}^{k-1} (z - 1)^{k - j - 1} \Delta^j x(0).$$
4. **Generalized binomial kernels (`Complex.discreteBinomKernel`)**:
   the binomial kernel $\tilde{\phi}_\mu(n) = \bigl(\!\binom{\mu}{n}\!\bigr)$, its Gamma-ratio
   evaluation $\Gamma(n + \mu) / (\Gamma(\mu) \Gamma(n + 1))$, absolute summability for $|z| > 1$,
   and exact Z-transform $Z[\tilde{\phi}_\mu](z) = (z / (z - 1))^\mu$.
5. **Non-vacuity and sharpness witnesses**:
   geometric sequence Z-transform witness and absolute-summability failure at $z = 1$.

## Main declarations

- `Complex.zTransform`, `Complex.HasAbsZTransform`, `Complex.zTransform_def`,
  `Complex.hasAbsZTransform_def`, `Complex.zTransform_zero`, `Complex.zTransform_add`,
  `Complex.zTransform_const_mul`, `Complex.zTransform_sub`, `Complex.zTransform_shift`,
  `Complex.hasAbsZTransform_of_norm_le_const`.
- `Complex.discreteConv`, `Complex.discreteConv_def`, `Complex.discreteConv_comm`,
  `Complex.discreteConv_zero_left`, `Complex.discreteConv_zero_right`,
  `Complex.hasAbsZTransform_discreteConv`, `Complex.zTransform_discreteConv`.
- `Complex.fwdDiff_nat_eq_sum_choose`, `Complex.hasAbsZTransform_fwdDiff_iter`,
  `Complex.zTransform_fwdDiff_one`, `Complex.zTransform_fwdDiff_iter`.
- `Complex.discreteBinomKernel`, `Complex.discreteBinomKernel_def`,
  `Complex.discreteBinomKernel_zero`, `Complex.discreteBinomKernel_eq_gamma_div`,
  `Complex.hasAbsZTransform_discreteBinomKernel`, `Complex.zTransform_discreteBinomKernel`.
- `Complex.zTransform_geom_witness`, `Complex.not_hasAbsZTransform_const_one_at_one`.
-/

@[expose] public section

open scoped BigOperators Topology

namespace Complex

/-! ### Unilateral Z-Transform -/

section ZTransformBasic

/-- Unilateral Z-transform of a complex sequence `y : ℕ → ℂ` at `z : ℂ`:
`Z[y](z) = ∑' k : ℕ, y k * z ^ (-(k : ℤ))`. -/
noncomputable def zTransform (y : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, y k * z ^ (-(k : ℤ))

/-- Absolute summability predicate for the unilateral Z-transform of `y` at `z`. -/
def HasAbsZTransform (y : ℕ → ℂ) (z : ℂ) : Prop :=
  Summable (fun k : ℕ ↦ ‖y k * z ^ (-(k : ℤ))‖)

/-- Unfolding identity for `Complex.zTransform`. -/
theorem zTransform_def (y : ℕ → ℂ) (z : ℂ) :
    zTransform y z = ∑' k : ℕ, y k * z ^ (-(k : ℤ)) :=
  rfl

/-- Unfolding identity for `Complex.HasAbsZTransform`. -/
theorem hasAbsZTransform_def (y : ℕ → ℂ) (z : ℂ) :
    HasAbsZTransform y z ↔ Summable (fun k : ℕ ↦ ‖y k * z ^ (-(k : ℤ))‖) :=
  Iff.rfl

/-- Absolute Z-transform summability implies ordinary summability of the Z-transform series. -/
theorem HasAbsZTransform.summable {y : ℕ → ℂ} {z : ℂ} (h : HasAbsZTransform y z) :
    Summable (fun k : ℕ ↦ y k * z ^ (-(k : ℤ))) :=
  h.of_norm

/-- The Z-transform term `z ^ (-(k : ℤ))` equals `(z⁻¹) ^ k`. -/
private lemma zpow_neg_natCast_eq_inv_pow (z : ℂ) (k : ℕ) :
    z ^ (-(k : ℤ)) = (z⁻¹) ^ k := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- Zero sequence has absolute Z-transform at every `z`. -/
@[simp]
theorem hasAbsZTransform_zero (z : ℂ) : HasAbsZTransform (0 : ℕ → ℂ) z := by
  simp [hasAbsZTransform_def]

/-- Zero sequence has Z-transform `0`. -/
@[simp, grind =]
theorem zTransform_zero (z : ℂ) : zTransform (0 : ℕ → ℂ) z = 0 := by
  simp [zTransform_def]

/-- Absolute Z-transform summability is preserved by pointwise addition. -/
theorem HasAbsZTransform.add {y₁ y₂ : ℕ → ℂ} {z : ℂ}
    (h₁ : HasAbsZTransform y₁ z) (h₂ : HasAbsZTransform y₂ z) :
    HasAbsZTransform (y₁ + y₂) z := by
  rw [hasAbsZTransform_def] at h₁ h₂ ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (h₁.add h₂)
  simpa [add_mul] using norm_add_le (y₁ k * z ^ (-(k : ℤ))) (y₂ k * z ^ (-(k : ℤ)))

/-- Linearity (additivity) of `zTransform` under absolute summability. -/
theorem zTransform_add {y₁ y₂ : ℕ → ℂ} {z : ℂ}
    (h₁ : HasAbsZTransform y₁ z) (h₂ : HasAbsZTransform y₂ z) :
    zTransform (y₁ + y₂) z = zTransform y₁ z + zTransform y₂ z := by
  simpa only [zTransform_def, Pi.add_apply, add_mul] using
    h₁.summable.tsum_add h₂.summable

/-- Absolute Z-transform summability is preserved by scalar multiplication. -/
theorem HasAbsZTransform.const_mul {y : ℕ → ℂ} {z : ℂ} (c : ℂ)
    (h : HasAbsZTransform y z) :
    HasAbsZTransform (fun k ↦ c * y k) z := by
  rw [hasAbsZTransform_def] at h ⊢
  simpa only [mul_assoc, norm_mul] using h.mul_left ‖c‖

/-- Scalar homogeneity of `zTransform`. -/
theorem zTransform_const_mul (c : ℂ) (y : ℕ → ℂ) (z : ℂ) :
    zTransform (fun k ↦ c * y k) z = c * zTransform y z := by
  simp only [zTransform_def, mul_assoc, tsum_mul_left]

/-- Absolute Z-transform summability is preserved by pointwise subtraction. -/
theorem HasAbsZTransform.sub {y₁ y₂ : ℕ → ℂ} {z : ℂ}
    (h₁ : HasAbsZTransform y₁ z) (h₂ : HasAbsZTransform y₂ z) :
    HasAbsZTransform (y₁ - y₂) z := by
  rw [sub_eq_add_neg]
  have hneg : HasAbsZTransform (-y₂) z := by
    rw [hasAbsZTransform_def] at h₂ ⊢
    refine h₂.congr fun k ↦ ?_
    simp only [Pi.neg_apply, neg_mul, norm_neg]
  exact h₁.add hneg

/-- Subtractivity of `zTransform` under absolute summability. -/
theorem zTransform_sub {y₁ y₂ : ℕ → ℂ} {z : ℂ}
    (h₁ : HasAbsZTransform y₁ z) (h₂ : HasAbsZTransform y₂ z) :
    zTransform (y₁ - y₂) z = zTransform y₁ z - zTransform y₂ z := by
  simpa only [zTransform_def, Pi.sub_apply, sub_mul] using
    h₁.summable.tsum_sub h₂.summable

/-- Any bounded sequence has absolute Z-transform at every `z` with `1 < ‖z‖`. -/
theorem hasAbsZTransform_of_norm_le_const {y : ℕ → ℂ} {C : ℝ}
    (hC : ∀ k : ℕ, ‖y k‖ ≤ C) {z : ℂ} (hz : 1 < ‖z‖) :
    HasAbsZTransform y z := by
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans hz
  have hinv : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  have hgeom : Summable (fun k : ℕ ↦ max C 0 * (‖z‖⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hinv).mul_left (max C 0)
  rw [hasAbsZTransform_def]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  rw [zpow_neg_natCast_eq_inv_pow, norm_mul, norm_pow, norm_inv]
  exact mul_le_mul_of_nonneg_right ((hC k).trans (le_max_left C 0)) (by positivity)

/-- Forward unit-shift preserves absolute Z-transform summability for `z ≠ 0`. -/
theorem HasAbsZTransform.shift {y : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (h : HasAbsZTransform y z) :
    HasAbsZTransform (fun k ↦ y (k + 1)) z := by
  rw [hasAbsZTransform_def] at h ⊢
  have hshift : Summable (fun k : ℕ ↦ ‖y (k + 1) * z ^ (-((k + 1 : ℕ) : ℤ))‖) :=
    (summable_nat_add_iff 1).mpr h
  have hmul := hshift.mul_left ‖z‖
  refine hmul.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ le_of_eq ?_)
  rw [zpow_neg_natCast_eq_inv_pow, zpow_neg_natCast_eq_inv_pow, pow_succ', norm_mul, norm_mul,
    norm_mul, norm_inv]
  have hzz : ‖z‖ * ‖z‖⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz)
  calc
    ‖y (k + 1)‖ * ‖z⁻¹ ^ k‖
        = ‖y (k + 1)‖ * (1 * ‖z⁻¹ ^ k‖) := by rw [one_mul]
    _ = ‖y (k + 1)‖ * (‖z‖ * ‖z‖⁻¹ * ‖z⁻¹ ^ k‖) := by rw [hzz]
    _ = ‖z‖ * (‖y (k + 1)‖ * (‖z‖⁻¹ * ‖z⁻¹ ^ k‖)) := by ring

/-- Forward unit-shift Z-transform formula:
`Z[k ↦ y (k + 1)](z) = z * (Z[y](z) - y 0)` for `z ≠ 0`. -/
theorem zTransform_shift {y : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) (h : HasAbsZTransform y z) :
    zTransform (fun k ↦ y (k + 1)) z = z * (zTransform y z - y 0) := by
  have hs := h.summable
  have hsplit := hs.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hsplit
  have hsub : zTransform y z - y 0 = ∑' k : ℕ, y (k + 1) * z ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [zTransform_def, ← hsplit]
    ring
  rw [hsub, zTransform_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [zpow_neg_natCast_eq_inv_pow, zpow_neg_natCast_eq_inv_pow, pow_succ']
  field_simp [hz]

end ZTransformBasic

/-! ### Discrete Causal Convolution -/

section DiscreteConvolution

/-- Discrete causal convolution `(φ * x)(n) = ∑ s ∈ Finset.range (n + 1), φ (n - s) * x s`. -/
def discreteConv (φ x : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ s ∈ Finset.range (n + 1), φ (n - s) * x s

/-- Unfolding identity for `Complex.discreteConv`. -/
theorem discreteConv_def (φ x : ℕ → ℂ) (n : ℕ) :
    discreteConv φ x n = ∑ s ∈ Finset.range (n + 1), φ (n - s) * x s :=
  rfl

/-- Symmetry (commutativity) of discrete causal convolution. -/
theorem discreteConv_comm (φ x : ℕ → ℂ) (n : ℕ) :
    discreteConv φ x n = discreteConv x φ n := by
  rw [discreteConv_def, discreteConv_def]
  have hrev := Finset.sum_range_reflect (fun s ↦ φ (n - s) * x s) (n + 1)
  rw [← hrev]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h1 : n + 1 - 1 - s = n - s := by omega
  have h2 : n - (n - s) = s := Nat.sub_sub_self hsn
  rw [h1, h2, mul_comm]

/-- Alternative index order for `discreteConv`: `∑ s ≤ n, φ s * x (n - s)`. -/
theorem discreteConv_eq_sum_swap (φ x : ℕ → ℂ) (n : ℕ) :
    discreteConv φ x n = ∑ s ∈ Finset.range (n + 1), φ s * x (n - s) := by
  rw [discreteConv_comm, discreteConv_def]
  refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

@[simp]
theorem discreteConv_zero_left (x : ℕ → ℂ) (n : ℕ) :
    discreteConv 0 x n = 0 := by
  simp [discreteConv_def]

@[simp]
theorem discreteConv_zero_right (φ : ℕ → ℂ) (n : ℕ) :
    discreteConv φ 0 n = 0 := by
  simp [discreteConv_def]

/-- Absolute Z-transform summability of a discrete causal convolution. -/
theorem hasAbsZTransform_discreteConv {φ x : ℕ → ℂ} {z : ℂ}
    (hφ : HasAbsZTransform φ z) (hx : HasAbsZTransform x z) :
    HasAbsZTransform (discreteConv φ x) z := by
  rw [hasAbsZTransform_def] at hφ hx ⊢
  have hmul := Summable.mul_of_nonneg
    (f := fun k : ℕ ↦ ‖φ k * z ^ (-(k : ℤ))‖)
    (g := fun k : ℕ ↦ ‖x k * z ^ (-(k : ℤ))‖)
    hφ hx (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hprod := summable_sum_mul_antidiagonal_of_summable_mul
    (f := fun k : ℕ ↦ ‖φ k * z ^ (-(k : ℤ))‖)
    (g := fun k : ℕ ↦ ‖x k * z ^ (-(k : ℤ))‖) hmul
  have hle : ∀ n : ℕ, ‖discreteConv φ x n * z ^ (-(n : ℤ))‖ ≤
      ∑ p ∈ Finset.antidiagonal n,
        ‖φ p.1 * z ^ (-(p.1 : ℤ))‖ * ‖x p.2 * z ^ (-(p.2 : ℤ))‖ := by
    intro n
    rw [discreteConv_eq_sum_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ ‖φ i * z ^ (-(i : ℤ))‖ * ‖x j * z ^ (-(j : ℤ))‖) n]
    calc
      ‖(∑ s ∈ Finset.range (n + 1), φ s * x (n - s)) * z ^ (-(n : ℤ))‖
          = ‖∑ s ∈ Finset.range (n + 1), φ s * x (n - s) * z ^ (-(n : ℤ))‖ := by
            rw [Finset.sum_mul]
      _ ≤ ∑ s ∈ Finset.range (n + 1), ‖φ s * x (n - s) * z ^ (-(n : ℤ))‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.range (n + 1),
            ‖φ s * z ^ (-(s : ℤ))‖ * ‖x (n - s) * z ^ (-((n - s : ℕ) : ℤ))‖ := by
          apply Finset.sum_le_sum
          intro s hs
          have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hpow : (z⁻¹) ^ n = (z⁻¹) ^ s * (z⁻¹) ^ (n - s) := by
            rw [← pow_add, Nat.add_sub_of_le hsn]
          rw [zpow_neg_natCast_eq_inv_pow, zpow_neg_natCast_eq_inv_pow,
            zpow_neg_natCast_eq_inv_pow, hpow, mul_assoc (φ s), mul_left_comm (x (n - s)),
            ← mul_assoc, norm_mul]
  exact hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle

/-- **Convolution theorem for the unilateral Z-transform**: under absolute summability of `φ` and
`x` at `z`, `Z[φ * x](z) = Z[φ](z) * Z[x](z)`. -/
theorem zTransform_discreteConv {φ x : ℕ → ℂ} {z : ℂ}
    (hφ : HasAbsZTransform φ z) (hx : HasAbsZTransform x z) :
    zTransform (discreteConv φ x) z = zTransform φ z * zTransform x z := by
  rw [zTransform_def, zTransform_def, zTransform_def]
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hφ hx
  rw [hcauchy]
  refine tsum_congr fun n ↦ ?_
  rw [discreteConv_eq_sum_swap, Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (φ i * z ^ (-(i : ℤ))) * (x j * z ^ (-(j : ℤ)))) n]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [zpow_neg_natCast_eq_inv_pow, zpow_neg_natCast_eq_inv_pow, zpow_neg_natCast_eq_inv_pow]
  have hpow : (z⁻¹) ^ n = (z⁻¹) ^ s * (z⁻¹) ^ (n - s) := by
    rw [← pow_add, Nat.add_sub_of_le hsn]
  rw [hpow]
  ring

end DiscreteConvolution

/-! ### Iterated Forward Differences and Z-Transform -/

section ForwardDifferenceZTransform

/-- Binomial expansion of the `k`-th iterated unit-step forward difference on `ℕ → ℂ`:
`(fwdDiff (1 : ℕ))^[k] x n = ∑ j ∈ Finset.range (k + 1), C(k, j) * (-1)^(k - j) * x (n + j)`. -/
theorem fwdDiff_nat_eq_sum_choose (k : ℕ) (x : ℕ → ℂ) (n : ℕ) :
    (fwdDiff (1 : ℕ))^[k] x n =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (-1 : ℂ) ^ (k - j) * x (n + j) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [zsmul_eq_mul, smul_eq_mul]
  push_cast
  ring_nf

/-- Iterated unit-step forward differences preserve absolute Z-transform summability for
`z ≠ 0`. -/
theorem hasAbsZTransform_fwdDiff_iter {x : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (h : HasAbsZTransform x z) (k : ℕ) :
    HasAbsZTransform ((fwdDiff (1 : ℕ))^[k] x) z := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : (fwdDiff (1 : ℕ)) ((fwdDiff (1 : ℕ))^[k] x) =
        (fun n ↦ (fwdDiff (1 : ℕ))^[k] x (n + 1)) - (fwdDiff (1 : ℕ))^[k] x := by
      ext n
      rfl
    rw [h1]
    exact (ih.shift hz).sub ih

/-- First-order forward difference Z-transform formula for `z ≠ 0`:
`Z[fwdDiff 1 x](z) = (z - 1) * Z[x](z) - z * x 0`. -/
theorem zTransform_fwdDiff_one {x : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) (h : HasAbsZTransform x z) :
    zTransform (fwdDiff (1 : ℕ) x) z = (z - 1) * zTransform x z - z * x 0 := by
  have h1 : fwdDiff (1 : ℕ) x = (fun n ↦ x (n + 1)) - x := by
    ext n
    rfl
  rw [h1, zTransform_sub (h.shift hz) h, zTransform_shift hz h]
  ring

/-- **Z-transform of iterated forward differences**: for `z ≠ 0` and `HasAbsZTransform x z`,
`Z[Δ^k x](z) = (z - 1)^k Z[x](z) - z * ∑ j ∈ Finset.range k, (z - 1)^(k - j - 1) * Δ^j x(0)`. -/
theorem zTransform_fwdDiff_iter (k : ℕ) {x : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (h : HasAbsZTransform x z) :
    zTransform ((fwdDiff (1 : ℕ))^[k] x) z =
      (z - 1) ^ k * zTransform x z -
        z * ∑ j ∈ Finset.range k, (z - 1) ^ (k - j - 1) * (fwdDiff (1 : ℕ))^[j] x 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      zTransform_fwdDiff_one hz (hasAbsZTransform_fwdDiff_iter hz h k), ih,
      Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_zero, one_mul, pow_succ']
    have hsum : ∑ j ∈ Finset.range k, (z - 1) ^ (k + 1 - j - 1) * (fwdDiff (1 : ℕ))^[j] x 0 =
        (z - 1) * ∑ j ∈ Finset.range k, (z - 1) ^ (k - j - 1) * (fwdDiff (1 : ℕ))^[j] x 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      have hexp : k + 1 - j - 1 = (k - j - 1) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hsum]
    ring

end ForwardDifferenceZTransform

/-! ### Generalized Binomial Kernels and Z-Transform -/

section BinomialKernel

/-- Generalized binomial kernel `\tilde{\phi}_\mu(n) = multichoose μ n`, matching
`Γ(n + μ) / (Γ(μ) Γ(n + 1))` whenever `Γ(μ) ≠ 0`. -/
noncomputable def discreteBinomKernel (μ : ℝ) (n : ℕ) : ℝ :=
  Ring.multichoose μ n

/-- Unfolding identity for `Complex.discreteBinomKernel`. -/
theorem discreteBinomKernel_def (μ : ℝ) (n : ℕ) :
    discreteBinomKernel μ n = Ring.multichoose μ n :=
  rfl

@[simp, grind =]
theorem discreteBinomKernel_zero (μ : ℝ) : discreteBinomKernel μ 0 = 1 := by
  simp [discreteBinomKernel_def]

@[simp, grind =]
theorem discreteBinomKernel_one (μ : ℝ) : discreteBinomKernel μ 1 = μ := by
  simp [discreteBinomKernel_def]

/-- Relation between `discreteBinomKernel μ n` and Grünwald–Letnikov coefficients `g_n^(-μ)`:
`discreteBinomKernel μ n = NumericalAnalysis.grunwaldCoeff (-μ) n`. -/
theorem discreteBinomKernel_eq_grunwaldCoeff (μ : ℝ) (n : ℕ) :
    discreteBinomKernel μ n = NumericalAnalysis.grunwaldCoeff (-μ) n := by
  rw [discreteBinomKernel_def, NumericalAnalysis.grunwaldCoeff_def,
    ← neg_neg μ, Ring.choose_neg', neg_neg, Units.smul_def, zsmul_eq_mul,
    Int.cast_negOnePow, zpow_natCast, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Gamma-ratio representation of the binomial kernel `discreteBinomKernel μ n`:
`discreteBinomKernel μ n = Γ(n + μ) / (Γ(μ) * Γ(n + 1))` whenever `Γ(μ) ≠ 0`. -/
theorem discreteBinomKernel_eq_gamma_div {μ : ℝ} (hμ : Real.Gamma μ ≠ 0) (n : ℕ) :
    discreteBinomKernel μ n =
      Real.Gamma ((n : ℝ) + μ) / (Real.Gamma μ * Real.Gamma ((n : ℝ) + 1)) := by
  rw [discreteBinomKernel_def, ← Real.risingPow_natCast_sub_one_div_Gamma hμ n,
    Real.risingPow_def, show (n : ℝ) + 1 + (μ - 1) = (n : ℝ) + μ by ring,
    Real.Gamma_nat_eq_factorial, div_div, mul_comm (n.factorial : ℝ),
    ← Real.Gamma_nat_eq_factorial]

/-- For `1 < ‖z‖`, the binomial kernel `n ↦ (discreteBinomKernel μ n : ℂ)` has an absolutely
convergent unilateral Z-transform. -/
theorem hasAbsZTransform_discreteBinomKernel (μ : ℝ) {z : ℂ} (hz : 1 < ‖z‖) :
    HasAbsZTransform (fun n ↦ (discreteBinomKernel μ n : ℂ)) z := by
  have hinv : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hs := NumericalAnalysis.summable_norm_grunwaldCoeff_mul_pow (-μ) hinv
  rw [hasAbsZTransform_def]
  refine hs.congr fun n ↦ ?_
  rw [discreteBinomKernel_eq_grunwaldCoeff, zpow_neg_natCast_eq_inv_pow]

/-- **Z-transform of the generalized binomial kernel**: for `μ : ℝ` and `1 < ‖z‖`,
`Z[\tilde{\phi}_\mu](z) = (z / (z - 1)) ^ (μ : ℂ)`. -/
theorem zTransform_discreteBinomKernel (μ : ℝ) {z : ℂ} (hz : 1 < ‖z‖) :
    zTransform (fun n ↦ (discreteBinomKernel μ n : ℂ)) z = (z / (z - 1)) ^ (μ : ℂ) := by
  have hinv : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hs := NumericalAnalysis.hasSum_grunwaldCoeff (-μ) hinv
  have hsum : zTransform (fun n ↦ (discreteBinomKernel μ n : ℂ)) z =
      (1 - z⁻¹) ^ ((-μ : ℝ) : ℂ) := by
    rw [zTransform_def]
    refine (hs.tsum_eq.symm.trans ?_).symm
    exact tsum_congr fun n ↦ by
      rw [discreteBinomKernel_eq_grunwaldCoeff, zpow_neg_natCast_eq_inv_pow]
  rw [hsum, Complex.ofReal_neg]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hz).ne'
  have h1z : 0 < (1 - z⁻¹).re := by
    have hre : (z⁻¹).re ≤ ‖z⁻¹‖ := Complex.re_le_norm _
    simp only [sub_re, one_re]
    linarith
  have hinv_eq : (1 - z⁻¹)⁻¹ = z / (z - 1) := by
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [h] at hz)
    field_simp [hz0, hz1]
  have harg : (1 - z⁻¹).arg ≠ Real.pi := by
    intro harg
    rw [Complex.arg_eq_pi_iff] at harg
    linarith
  rw [Complex.cpow_neg, ← Complex.inv_cpow (1 - z⁻¹) (μ : ℂ) harg, hinv_eq]

end BinomialKernel

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive evaluation witness: at `z = 2`, `Z[n ↦ (1/2)^n](2) = 4 / 3`. -/
theorem zTransform_geom_witness :
    HasAbsZTransform (fun n ↦ ((1 / 2 : ℂ) ^ n)) 2 ∧
      zTransform (fun n ↦ ((1 / 2 : ℂ) ^ n)) 2 = 4 / 3 := by
  refine ⟨hasAbsZTransform_of_norm_le_const (C := 1) (fun n ↦ ?_) (by norm_num), ?_⟩
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by norm_num)
  · have heq : (fun n : ℕ ↦ ((1 / 2 : ℂ) ^ n) * (2 : ℂ) ^ (-(n : ℤ))) =
        (fun n : ℕ ↦ (1 / 4 : ℂ) ^ n) := by
      ext n
      rw [zpow_neg_natCast_eq_inv_pow, ← mul_pow]
      norm_num
    rw [zTransform_def, heq, tsum_geometric_of_norm_lt_one (by norm_num)]
    norm_num

/-- Radius-of-convergence sharpness witness: the constant sequence `1` does not have an
absolutely convergent Z-transform at `z = 1`. -/
theorem not_hasAbsZTransform_const_one_at_one :
    ¬ HasAbsZTransform (fun _ : ℕ ↦ (1 : ℂ)) 1 := by
  rw [hasAbsZTransform_def]
  simp only [one_mul, zpow_neg_natCast_eq_inv_pow, inv_one, one_pow, norm_one]
  simpa only [summable_const_iff] using (one_ne_zero : (1 : ℝ) ≠ 0)

end Witnesses

end Complex
