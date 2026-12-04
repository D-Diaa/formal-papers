/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.ExponentialKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Finite-Mode Kernel Truncations, Nascent-Delta Limits, and Harmonic Filtering

Matrix-analytic theory under standard Lean axioms of finite-mode truncations, high-frequency
tail kernels, residual steady-state tensors, unsteady forcing tensors, nascent-delta convergence of
scaled exponentials, and harmonic threshold filtering bounds for exponential-sum tensor memory
kernels.

## Main definitions

- `Matrix.expTruncKernel`: finite `m`-mode truncated exponential-sum memory kernel.
- `Matrix.expTailKernel`: high-frequency tail memory kernel (`m`-shifted series).
- `Matrix.expResidualTensor`: residual steady-state tensor (`m`-shifted integrated kernel).
- `Matrix.expUnsteadyForcingTensor`: finite-mode unsteady forcing tensor.
- `Matrix.expFilteredKernel`: finite-subset `F`-filtered exponential-sum memory kernel.
- `Matrix.expFilteredResidualTensor`: `F`-filtered residual steady-state tensor.

## Main results

- **Symmetry, Hermitian, and cone properties**: `Matrix.isSymm_expTruncKernel`,
  `Matrix.isHermitian_expTruncKernel`, `Matrix.posSemidef_expTruncKernel`,
  `Matrix.isSymm_expTailKernel`, `Matrix.isHermitian_expTailKernel`,
  `Matrix.posSemidef_expTailKernel`, `Matrix.isSymm_expResidualTensor`,
  `Matrix.isHermitian_expResidualTensor`, `Matrix.posSemidef_expResidualTensor`,
  `Matrix.isSymm_expUnsteadyForcingTensor`, `Matrix.isHermitian_expUnsteadyForcingTensor`,
  `Matrix.posSemidef_expUnsteadyForcingTensor`.
- **Decompositions, shifts, and convolution-forcing identity**:
  `Matrix.expTailKernel_eq_expMemoryKernel_shift`,
  `Matrix.expResidualTensor_eq_expSteadyTensor_shift`,
  `Matrix.expMemoryKernel_eq_trunc_add_tail`,
  `Matrix.expResidualTensor_eq_steady_sub_sum`,
  `Matrix.residual_add_intervalIntegral_trunc_eq`.
- **Nascent-delta convergence**: `Matrix.setIntegral_Ioi_mul_exp_neg_mul`,
  `Matrix.tendsto_setIntegral_Ioi_mul_exp_neg_mul`.
- **Harmonic threshold filtering**:
  `Matrix.expFilteredResidualTensor_sub_expResidualTensor`,
  `Matrix.posSemidef_expFilteredResidualTensor_sub_expResidualTensor`,
  `Matrix.posDef_expFilteredResidualTensor_of_posDef_expResidualTensor`,
  `Matrix.abs_expFilteredResidualTensor_sub_expResidualTensor_apply_le`,
  `Matrix.setIntegral_Ioi_abs_expTruncKernel_sub_expFilteredKernel_le`,
  `Matrix.setIntegral_Ioi_abs_expTruncKernel_sub_expFilteredKernel_le_mul`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), Cambridge University Press, Chapter 7,
  ISBN 978-0-521-54823-6.
* W. Rudin, *Real and Complex Analysis* (1987), McGraw-Hill Book Company, Chapter 1,
  ISBN 0-07-100276-6.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Matrix

/-! ### 1. Finite-Mode Truncations, Tail, Residual, Forcing, and Filtered Kernels -/

section KernelTruncationDefs
variable {ι : Type*}

/-- Finite `m`-mode truncated exponential-sum memory kernel
`K^m(t) = ∑ k ∈ range m, exp (-lam k * t) • rankOneOuter (a k)`. -/
@[expose] def expTruncKernel (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) : Matrix ι ι ℝ :=
  ∑ k ∈ Finset.range m, Real.exp (-lam k * t) • rankOneOuter (a k)

/-- Definitional formula for `Matrix.expTruncKernel`. -/
theorem expTruncKernel_def (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    expTruncKernel a lam m t =
      ∑ k ∈ Finset.range m, Real.exp (-lam k * t) • rankOneOuter (a k) := rfl

@[simp, grind =] theorem expTruncKernel_apply (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ)
    (i j : ι) : expTruncKernel a lam m t i j =
      ∑ k ∈ Finset.range m, a k i * a k j * Real.exp (-lam k * t) := by
  rw [expTruncKernel_def, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Matrix.smul_apply, rankOneOuter_apply, smul_eq_mul, mul_comm]

/-- High-frequency tail memory kernel
`δK^m_{ij}(t) = ∑' k, a (m + k) i * a (m + k) j * exp (-lam (m + k) * t)`. -/
@[expose] def expTailKernel (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∑' k, a (m + k) i * a (m + k) j * Real.exp (-lam (m + k) * t)

/-- Definitional formula for `Matrix.expTailKernel`. -/
theorem expTailKernel_def (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    expTailKernel a lam m t =
      Matrix.of fun i j ↦
        ∑' k, a (m + k) i * a (m + k) j * Real.exp (-lam (m + k) * t) := rfl

@[simp, grind =] theorem expTailKernel_apply (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ)
    (i j : ι) : expTailKernel a lam m t i j =
      ∑' k, a (m + k) i * a (m + k) j * Real.exp (-lam (m + k) * t) := rfl

/-- `Matrix.expTailKernel` is `Matrix.expMemoryKernel` applied to `m`-shifted modal
sequences. -/
theorem expTailKernel_eq_expMemoryKernel_shift (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    expTailKernel a lam m t =
      expMemoryKernel (fun k ↦ a (m + k)) (fun k ↦ lam (m + k)) t := by
  ext i j; rw [expTailKernel_apply, expMemoryKernel_apply]

/-- Residual steady-state tensor `K̃^m_{ij} = ∑' k, a (m + k) i * a (m + k) j / lam (m + k)`. -/
@[expose] def expResidualTensor (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∑' k, a (m + k) i * a (m + k) j / lam (m + k)

/-- Definitional formula for `Matrix.expResidualTensor`. -/
theorem expResidualTensor_def (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) :
    expResidualTensor a lam m =
      Matrix.of fun i j ↦ ∑' k, a (m + k) i * a (m + k) j / lam (m + k) := rfl

@[simp, grind =] theorem expResidualTensor_apply (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (i j : ι) :
    expResidualTensor a lam m i j = ∑' k, a (m + k) i * a (m + k) j / lam (m + k) := rfl

/-- `Matrix.expResidualTensor` is `Matrix.expSteadyTensor` applied to `m`-shifted
sequences. -/
theorem expResidualTensor_eq_expSteadyTensor_shift (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) :
    expResidualTensor a lam m =
      expSteadyTensor (fun k ↦ a (m + k)) (fun k ↦ lam (m + k)) := by
  ext i j; rw [expResidualTensor_apply, expSteadyTensor_apply]

/-- Unsteady forcing tensor
`Φ^m(t) = ∑ k ∈ range m, (exp (-lam k * t) / lam k) • rankOneOuter (a k)`. -/
@[expose] def expUnsteadyForcingTensor (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    Matrix ι ι ℝ :=
  ∑ k ∈ Finset.range m, (Real.exp (-lam k * t) / lam k) • rankOneOuter (a k)

/-- Definitional formula for `Matrix.expUnsteadyForcingTensor`. -/
theorem expUnsteadyForcingTensor_def (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    expUnsteadyForcingTensor a lam m t =
      ∑ k ∈ Finset.range m, (Real.exp (-lam k * t) / lam k) • rankOneOuter (a k) := rfl

@[simp, grind =] theorem expUnsteadyForcingTensor_apply (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ)
    (t : ℝ) (i j : ι) : expUnsteadyForcingTensor a lam m t i j =
      ∑ k ∈ Finset.range m, a k i * a k j * Real.exp (-lam k * t) / lam k := by
  rw [expUnsteadyForcingTensor_def, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Matrix.smul_apply, rankOneOuter_apply, smul_eq_mul]; ring

/-- Filtered exponential-sum memory kernel retaining a finite mode set `F : Finset ℕ`. -/
@[expose] def expFilteredKernel (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (F : Finset ℕ) (t : ℝ) :
    Matrix ι ι ℝ :=
  ∑ k ∈ F, Real.exp (-lam k * t) • rankOneOuter (a k)

/-- Definitional formula for `Matrix.expFilteredKernel`. -/
theorem expFilteredKernel_def (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (F : Finset ℕ) (t : ℝ) :
    expFilteredKernel a lam F t = ∑ k ∈ F, Real.exp (-lam k * t) • rankOneOuter (a k) := rfl

@[simp, grind =] theorem expFilteredKernel_apply (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (F : Finset ℕ)
    (t : ℝ) (i j : ι) :
    expFilteredKernel a lam F t i j = ∑ k ∈ F, a k i * a k j * Real.exp (-lam k * t) := by
  rw [expFilteredKernel_def, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Matrix.smul_apply, rankOneOuter_apply, smul_eq_mul, mul_comm]

/-- Filtered residual steady-state tensor `K̃^{(F)} = K̄ - ∑ k ∈ F, (1 / lam k) • rankOneOuter`. -/
@[expose] def expFilteredResidualTensor (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (F : Finset ℕ) :
    Matrix ι ι ℝ :=
  expSteadyTensor a lam - ∑ k ∈ F, (1 / lam k) • rankOneOuter (a k)

/-- Definitional formula for `Matrix.expFilteredResidualTensor`. -/
theorem expFilteredResidualTensor_def (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (F : Finset ℕ) :
    expFilteredResidualTensor a lam F =
      expSteadyTensor a lam - ∑ k ∈ F, (1 / lam k) • rankOneOuter (a k) := rfl

@[simp, grind =] theorem expFilteredResidualTensor_apply (a : ℕ → ι → ℝ) (lam : ℕ → ℝ)
    (F : Finset ℕ) (i j : ι) : expFilteredResidualTensor a lam F i j =
      expSteadyTensor a lam i j - ∑ k ∈ F, a k i * a k j / lam k := by
  rw [expFilteredResidualTensor_def, Matrix.sub_apply, Matrix.sum_apply]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Matrix.smul_apply, rankOneOuter_apply, smul_eq_mul]; ring

end KernelTruncationDefs

/-! ### 2. Finite-Mode Decompositions, Nascent-Delta Limit, and Harmonic Filtering -/

section TruncationAndFiltering
variable {ι : Type*}

/-- `Matrix.expTruncKernel a lam m t` is symmetric for all `m : ℕ` and `t : ℝ`. -/
theorem isSymm_expTruncKernel (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    (expTruncKernel a lam m t).IsSymm := by ext i j; simp [mul_comm (a _ j)]

/-- Over `ℝ`, `Matrix.expTruncKernel a lam m t` is Hermitian for all `m : ℕ` and
`t : ℝ`. -/
theorem isHermitian_expTruncKernel (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    (expTruncKernel a lam m t).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_expTruncKernel a lam m t)

/-- `Matrix.expTruncKernel a lam m t` is positive semidefinite for all `m : ℕ` and
`t : ℝ`. -/
theorem posSemidef_expTruncKernel (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    (expTruncKernel a lam m t).PosSemidef :=
  posSemidef_sum (Finset.range m) fun k _ ↦
    posSemidef_smul_rankOneOuter (a k) (Real.exp_pos _).le

/-- `Matrix.expTailKernel a lam m t` is symmetric for all `m : ℕ` and `t : ℝ`. -/
theorem isSymm_expTailKernel (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    (expTailKernel a lam m t).IsSymm := by
  rw [expTailKernel_eq_expMemoryKernel_shift]
  exact isSymm_expMemoryKernel _ _ _

/-- Over `ℝ`, `Matrix.expTailKernel a lam m t` is Hermitian for all `m : ℕ` and `t : ℝ`. -/
theorem isHermitian_expTailKernel (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    (expTailKernel a lam m t).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_expTailKernel a lam m t)

/-- `Matrix.expTailKernel a lam m t` is positive semidefinite for `0 ≤ t` under
square-summable modal amplitudes and a lower spectral bound. -/
theorem posSemidef_expTailKernel {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hlam : ∀ k, c ≤ lam k)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : (expTailKernel a lam m t).PosSemidef := by
  rw [expTailKernel_eq_expMemoryKernel_shift]
  refine posSemidef_expMemoryKernel (fun i ↦ ?_) (fun k ↦ hlam (m + k)) ht
  simpa only [Nat.add_comm m] using (summable_nat_add_iff m).mpr (ha i)

/-- `Matrix.expResidualTensor a lam m` is symmetric for all `m : ℕ`. -/
theorem isSymm_expResidualTensor (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) :
    (expResidualTensor a lam m).IsSymm := by
  rw [expResidualTensor_eq_expSteadyTensor_shift]
  exact isSymm_expSteadyTensor _ _

/-- Over `ℝ`, `Matrix.expResidualTensor a lam m` is Hermitian for all `m : ℕ`. -/
theorem isHermitian_expResidualTensor (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) :
    (expResidualTensor a lam m).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_expResidualTensor a lam m)

/-- `Matrix.expResidualTensor a lam m` is positive semidefinite under square-summable
modal amplitudes and a positive spectral floor. -/
theorem posSemidef_expResidualTensor {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k)
    (m : ℕ) : (expResidualTensor a lam m).PosSemidef := by
  rw [expResidualTensor_eq_expSteadyTensor_shift]
  refine posSemidef_expSteadyTensor (fun i ↦ ?_) hc (fun k ↦ hlam (m + k))
  simpa only [Nat.add_comm m] using (summable_nat_add_iff m).mpr (ha i)

/-- `Matrix.expUnsteadyForcingTensor a lam m t` is symmetric for all `m : ℕ` and
`t : ℝ`. -/
theorem isSymm_expUnsteadyForcingTensor (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    (expUnsteadyForcingTensor a lam m t).IsSymm := by ext i j; simp [mul_comm (a _ j)]

/-- Over `ℝ`, `Matrix.expUnsteadyForcingTensor a lam m t` is Hermitian for all `m : ℕ` and
`t : ℝ`. -/
theorem isHermitian_expUnsteadyForcingTensor (a : ℕ → ι → ℝ) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    (expUnsteadyForcingTensor a lam m t).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_expUnsteadyForcingTensor a lam m t)

/-- `Matrix.expUnsteadyForcingTensor a lam m t` is positive semidefinite when `0 < lam k`
on `Finset.range m`. -/
theorem posSemidef_expUnsteadyForcingTensor (a : ℕ → ι → ℝ) {lam : ℕ → ℝ} {m : ℕ}
    (hlam : ∀ k ∈ Finset.range m, 0 < lam k) (t : ℝ) :
    (expUnsteadyForcingTensor a lam m t).PosSemidef :=
  posSemidef_sum (Finset.range m) fun k hk ↦
    posSemidef_smul_rankOneOuter (a k) (div_nonneg (Real.exp_pos _).le (hlam k hk).le)

/-- Exact decomposition `K(t) = K^m(t) + δK^m(t)` for `0 ≤ t`. -/
theorem expMemoryKernel_eq_trunc_add_tail {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hlam : ∀ k, c ≤ lam k)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    expMemoryKernel a lam t = expTruncKernel a lam m t + expTailKernel a lam m t := by
  ext i j
  rw [expMemoryKernel_apply, Matrix.add_apply, expTruncKernel_apply, expTailKernel_apply]
  simpa only [Nat.add_comm] using
    ((summable_expMemoryKernel_term ha hlam ht i j).sum_add_tsum_nat_add m).symm

/-- Exact residual steady-state identity `K̃^m = K̄ - ∑ k ∈ range m, (1 / lam k) • rankOneOuter`. -/
theorem expResidualTensor_eq_steady_sub_sum {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k)
    (m : ℕ) : expResidualTensor a lam m =
      expSteadyTensor a lam - ∑ k ∈ Finset.range m, (1 / lam k) • rankOneOuter (a k) := by
  ext i j
  rw [expResidualTensor_apply, Matrix.sub_apply, expSteadyTensor_apply,
    Matrix.sum_apply]
  have hsum := (summable_expSteadyTensor_term ha hc hlam i j).sum_add_tsum_nat_add m
  have hshift : (∑' k, a (m + k) i * a (m + k) j / lam (m + k)) =
      ∑' k, a (k + m) i * a (k + m) j / lam (k + m) := tsum_congr fun k ↦ by rw [Nat.add_comm]
  have hfin : (∑ k ∈ Finset.range m, ((1 / lam k) • rankOneOuter (a k)) i j) =
      ∑ k ∈ Finset.range m, a k i * a k j / lam k := Finset.sum_congr rfl fun k _ ↦ by
    simp only [Matrix.smul_apply, rankOneOuter_apply, smul_eq_mul]; ring
  rw [hshift, hfin, ← hsum]; ring

private lemma intervalIntegral_exp_neg_mul_sub {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-r * (t - s)) = (1 - Real.exp (-r * t)) / r := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s ↦ Real.exp (-r * (t - s)) / r) (Real.exp (-r * (t - s))) s := by
    intro s _
    have hlin : HasDerivAt (fun s ↦ -r * (t - s)) r s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul (-r)
    have hexp := ((Real.hasDerivAt_exp _).comp s hlin).div_const r
    rwa [mul_div_cancel_right₀ _ hr] at hexp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]; ring

private lemma setIntegral_Ioi_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) = r⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hr) 0]
  simp only [mul_zero, Real.exp_zero]; ring

/-- Exact convolution-forcing identity `K̃^m + ∫₀ᵗ K^m(t - s) ds = K̄ - Φ^m(t)` for all `t : ℝ`. -/
theorem residual_add_intervalIntegral_trunc_eq {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k)
    (m : ℕ) (t : ℝ) :
    expResidualTensor a lam m +
        Matrix.of (fun i j ↦ ∫ s in (0 : ℝ)..t, expTruncKernel a lam m (t - s) i j) =
      expSteadyTensor a lam - expUnsteadyForcingTensor a lam m t := by
  ext i j
  rw [Matrix.add_apply, of_apply, Matrix.sub_apply, expUnsteadyForcingTensor_apply]
  have hres := congr_arg (fun M : Matrix ι ι ℝ ↦ M i j)
    (expResidualTensor_eq_steady_sub_sum ha hc hlam m)
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    rankOneOuter_apply, smul_eq_mul] at hres
  have hint_sum : ∫ s in (0 : ℝ)..t, expTruncKernel a lam m (t - s) i j =
      ∑ k ∈ Finset.range m,
        (a k i * a k j / lam k - a k i * a k j * Real.exp (-lam k * t) / lam k) := by
    simp_rw [expTruncKernel_apply]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 t]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_exp_neg_mul_sub (lt_of_lt_of_le hc (hlam k)).ne' t]; ring
  have hfin : (∑ x ∈ Finset.range m, 1 / lam x * (a x i * a x j)) =
      ∑ x ∈ Finset.range m, a x i * a x j / lam x := Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hres, hint_sum, Finset.sum_sub_distrib, hfin]; ring

/-- Unit-mass normalization `∫ t in Ioi 0, lam * exp (-lam * t) = 1` for `0 < lam`. -/
theorem setIntegral_Ioi_mul_exp_neg_mul {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t) = 1 := by
  rw [integral_const_mul, setIntegral_Ioi_exp_neg_mul hlam, mul_inv_cancel₀ hlam.ne']

/-- Nascent-delta convergence of scaled exponentials on `(0, ∞)`: if `φ : ℝ → ℝ` is continuous and
bounded on `(0, ∞)` (`∀ t > 0, |φ t| ≤ M`), then `∫₀^∞ lam * exp (-lam * t) * φ t dt → φ 0` as
`lam → +∞`. -/
theorem tendsto_setIntegral_Ioi_mul_exp_neg_mul {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {M : ℝ} (hφ_bdd : ∀ t, 0 < t → |φ t| ≤ M) :
    Tendsto (fun lam ↦ ∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t) * φ t)
      atTop (𝓝 (φ 0)) := by
  let F : ℝ → ℝ → ℝ := fun lam u ↦ Real.exp (-u) * φ (u / lam)
  -- Step 1: Change variables `u = lam * t` on `(0, ∞)` for `lam > 0`.
  have hchange : (fun lam ↦ ∫ u in Ioi (0 : ℝ), F lam u) =ᶠ[atTop]
      fun lam ↦ ∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t) * φ t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hcomp := integral_comp_mul_left_Ioi' (F lam) 0 hlam
    rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hcomp; rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [F, mul_div_cancel_left₀ t hlam.ne']; ring_nf
  -- Step 2: Pass to the limit under the integral via dominated convergence with `M * exp (-u)`.
  have hlim_int : Tendsto (fun lam ↦ ∫ u in Ioi (0 : ℝ), F lam u)
      atTop (𝓝 (∫ u in Ioi (0 : ℝ), Real.exp (-u) * φ 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ M * Real.exp (-u)) ?_ ?_ ((integrableOn_exp_neg_Ioi 0).const_mul M) ?_
    · exact Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hφ_bdd (u / lam) (div_pos hu hlam)) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      exact tendsto_const_nhds.mul
        ((hφ_cont.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id))
  have heval : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * φ 0 = φ 0 := by
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  rw [heval] at hlim_int; exact hlim_int.congr' hchange

/-- Exact difference between `expFilteredResidualTensor a lam F` and `expResidualTensor a lam m`
when `F ⊆ Finset.range m`. -/
theorem expFilteredResidualTensor_sub_expResidualTensor {a : ℕ → ι → ℝ} {lam : ℕ → ℝ}
    (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2) {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k)
    {m : ℕ} {F : Finset ℕ} (hF : F ⊆ Finset.range m) :
    expFilteredResidualTensor a lam F - expResidualTensor a lam m =
      ∑ k ∈ Finset.range m \ F, (1 / lam k) • rankOneOuter (a k) := by
  rw [expFilteredResidualTensor_def, expResidualTensor_eq_steady_sub_sum ha hc hlam m,
    sub_sub_sub_cancel_left, ← Finset.sum_sdiff hF]; abel

/-- Loewner monotonicity of harmonic filtering: `K̃^{(F)} - K̃^m` is positive semidefinite. -/
theorem posSemidef_expFilteredResidualTensor_sub_expResidualTensor
    {a : ℕ → ι → ℝ} {lam : ℕ → ℝ} (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2)
    {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k) {m : ℕ} {F : Finset ℕ}
    (hF : F ⊆ Finset.range m) :
    (expFilteredResidualTensor a lam F - expResidualTensor a lam m).PosSemidef := by
  rw [expFilteredResidualTensor_sub_expResidualTensor ha hc hlam hF]
  exact posSemidef_sum _ fun k _ ↦
    posSemidef_smul_rankOneOuter (a k) (one_div_nonneg.mpr (lt_of_lt_of_le hc (hlam k)).le)

/-- Strict positive-definiteness preservation under harmonic threshold filtering. -/
theorem posDef_expFilteredResidualTensor_of_posDef_expResidualTensor
    {a : ℕ → ι → ℝ} {lam : ℕ → ℝ} (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2)
    {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k) {m : ℕ} {F : Finset ℕ}
    (hF : F ⊆ Finset.range m) (hres : (expResidualTensor a lam m).PosDef) :
    (expFilteredResidualTensor a lam F).PosDef := by
  have heq : expFilteredResidualTensor a lam F = expResidualTensor a lam m +
      (expFilteredResidualTensor a lam F - expResidualTensor a lam m) := by abel
  exact heq ▸ hres.add_posSemidef
    (posSemidef_expFilteredResidualTensor_sub_expResidualTensor ha hc hlam hF)

/-- Entrywise steady-state harmonic threshold filtering bound. -/
theorem abs_expFilteredResidualTensor_sub_expResidualTensor_apply_le
    {a : ℕ → ι → ℝ} {lam : ℕ → ℝ} (ha : ∀ i, Summable fun k ↦ (a k i) ^ 2)
    {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k) {m : ℕ} {F : Finset ℕ}
    (hF : F ⊆ Finset.range m) {i j : ι} {ε : ℝ}
    (hε : ∀ k ∈ Finset.range m \ F, |a k i * a k j| / lam k ≤ ε) :
    |expFilteredResidualTensor a lam F i j - expResidualTensor a lam m i j| ≤
      ((Finset.range m \ F).card : ℝ) * ε := by
  have hdiff := congr_arg (fun M : Matrix ι ι ℝ ↦ M i j)
    (expFilteredResidualTensor_sub_expResidualTensor ha hc hlam hF)
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    rankOneOuter_apply, smul_eq_mul] at hdiff; rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_congr rfl fun k _ ↦ ?_).le.trans
    ((Finset.sum_le_sum hε).trans_eq (by simp)))
  rw [one_div_mul_eq_div, abs_div, abs_of_pos (lt_of_lt_of_le hc (hlam k))]

/-- Dynamic `L¹(0, ∞)` harmonic threshold filtering bound. -/
theorem setIntegral_Ioi_abs_expTruncKernel_sub_expFilteredKernel_le
    {a : ℕ → ι → ℝ} {lam : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k)
    {m : ℕ} {F : Finset ℕ} (hF : F ⊆ Finset.range m) {i j : ι} {ε : ℝ}
    (hε : ∀ k ∈ Finset.range m \ F, |a k i * a k j| / lam k ≤ ε) :
    ∫ t in Ioi (0 : ℝ), |expTruncKernel a lam m t i j - expFilteredKernel a lam F t i j| ≤
      ((Finset.range m \ F).card : ℝ) * ε := by
  have hsub : ∀ t, expTruncKernel a lam m t i j - expFilteredKernel a lam F t i j =
      ∑ k ∈ Finset.range m \ F, a k i * a k j * Real.exp (-lam k * t) := fun t ↦ by
    rw [expTruncKernel_apply, expFilteredKernel_apply, ← Finset.sum_sdiff hF]; ring
  have hint_abs : IntegrableOn
      (fun t ↦ |∑ k ∈ Finset.range m \ F, a k i * a k j * Real.exp (-lam k * t)|) (Ioi (0 : ℝ)) :=
    (integrable_finsetSum _ fun k _ ↦
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (lt_of_lt_of_le hc (hlam k))) 0).const_mul _).abs
  have hint_dom : IntegrableOn
      (fun t ↦ ∑ k ∈ Finset.range m \ F, |a k i * a k j| * Real.exp (-lam k * t)) (Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun k _ ↦
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (lt_of_lt_of_le hc (hlam k))) 0).const_mul _
  simp_rw [hsub]
  calc
    ∫ t in Ioi (0 : ℝ), |∑ k ∈ Finset.range m \ F, a k i * a k j * Real.exp (-lam k * t)|
      ≤ ∫ t in Ioi (0 : ℝ), ∑ k ∈ Finset.range m \ F, |a k i * a k j| * Real.exp (-lam k * t) := by
        refine setIntegral_mono_on hint_abs hint_dom measurableSet_Ioi fun t _ ↦ ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ = ∑ k ∈ Finset.range m \ F, ∫ t in Ioi (0 : ℝ), |a k i * a k j| * Real.exp (-lam k * t) :=
        integral_finsetSum _ fun k _ ↦
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (lt_of_lt_of_le hc (hlam k))) 0).const_mul _
    _ = ∑ k ∈ Finset.range m \ F, |a k i * a k j| / lam k := Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_const_mul, setIntegral_Ioi_exp_neg_mul (lt_of_lt_of_le hc (hlam k)),
          div_eq_mul_inv]
    _ ≤ ((Finset.range m \ F).card : ℝ) * ε := (Finset.sum_le_sum hε).trans_eq (by simp)

/-- Coarse `m * ε` harmonic threshold filtering bound when `0 ≤ ε`. -/
theorem setIntegral_Ioi_abs_expTruncKernel_sub_expFilteredKernel_le_mul
    {a : ℕ → ι → ℝ} {lam : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hlam : ∀ k, c ≤ lam k)
    {m : ℕ} {F : Finset ℕ} (hF : F ⊆ Finset.range m) {i j : ι} {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε : ∀ k ∈ Finset.range m \ F, |a k i * a k j| / lam k ≤ ε) :
    ∫ t in Ioi (0 : ℝ), |expTruncKernel a lam m t i j - expFilteredKernel a lam F t i j| ≤
      (m : ℝ) * ε := by
  refine (setIntegral_Ioi_abs_expTruncKernel_sub_expFilteredKernel_le hc hlam hF hε).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hε₀
  exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range m)

end TruncationAndFiltering

end Matrix
