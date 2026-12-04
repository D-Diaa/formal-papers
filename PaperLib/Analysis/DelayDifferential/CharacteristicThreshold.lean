/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Threshold and Hopf Crossing for Mean-Field Linear Delay Systems

Spectral uncoupling of the $N$-particle mean-field centering matrix
$P_N = I_N - \frac{1}{N} \mathbf{1}\mathbf{1}^\top$, determinant factorization of the
characteristic quasipolynomial for $u'(t) = C P_N u(t - \Delta) - \theta u(t)$, and sharp
delay-dependent stability and Hopf bifurcation analysis across the critical delay threshold
$\Delta_{\mathrm{cr}} = \arccos(\theta / C) / \sqrt{C^2 - \theta^2}$ for $0 < \theta < -C$.

## Main declarations

* Mean-field centering matrix & eigenbasis: `ODE.meanFieldCenterMatrix`,
  `ODE.meanFieldCenterMatrix_def`, `ODE.meanFieldCenterMatrix_apply`,
  `ODE.meanFieldCenterMatrix_mul_self`, `ODE.meanFieldCenterMatrix_mulVec_const`,
  `ODE.meanFieldCenterMatrix_mulVec_of_sum_eq_zero`, `ODE.meanFieldEigenMatrix`,
  `ODE.meanFieldEigenMatrix_def`, `ODE.meanFieldEigenMatrix_apply`,
  `ODE.meanFieldEigenMatrix_col_zero`, `ODE.meanFieldEigenMatrix_col_ne_zero`,
  `ODE.meanFieldEigenInvMatrix`, `ODE.meanFieldEigenInvMatrix_def`,
  `ODE.meanFieldEigenInvMatrix_apply`, `ODE.meanFieldEigenMatrix_mul_inv`,
  `ODE.meanFieldEigenInvMatrix_mul`, `ODE.isUnit_det_meanFieldEigenMatrix`.
* Diagonalization, determinant factorization, and DDE uncoupling:
  `ODE.meanFieldCenterMatrix_mul_eigenMatrix`,
  `ODE.meanFieldEigenInvMatrix_mul_center_mul_eigenMatrix`,
  `ODE.det_meanFieldCharMatrix_eq`, `ODE.uncouple_meanFieldLinearDelay_iff`.
* Scalar delayed characteristic function & critical threshold:
  `ODE.delayCharFun`, `ODE.delayCharFun_def`, `ODE.delayCharFun_apply`,
  `ODE.delayCriticalThreshold`, `ODE.delayCriticalThreshold_def`,
  `ODE.delayCriticalThreshold_pos`.
* Subcritical stability, critical eigenvalues, Hopf transversality, and supercritical instability:
  `ODE.re_lt_zero_of_delayCharFun_eq_zero_of_lt`,
  `ODE.delayCharFun_at_critical_eq_zero`, `ODE.delayCharFun_at_critical_conj_eq_zero`,
  `ODE.re_le_zero_and_eq_zero_iff_at_critical`,
  `ODE.exists_hopfEigenBranch_at_critical`,
  `ODE.exists_pos_re_delayCharFun_eq_zero_of_gt`,
  `ODE.exists_growing_oscillatory_meanFieldLinearDelay_of_gt`.
* Sharpness witnesses: `ODE.re_lt_zero_of_abs_lt`,
  `ODE.delayCharFun_ne_zero_at_threshold_of_pos`.
-/

open Filter Matrix Set Topology

namespace ODE

/-! ### 1. Mean-Field Centering Matrix and Spectral Uncoupling -/

section MeanFieldMatrix

/-- The $N \times N$ **mean-field centering matrix** $I_N - \frac{1}{N} \mathbf{1}\mathbf{1}^\top$
projecting $\mathbb{R}^N$ onto the zero-sum subspace along the constant diagonal. -/
@[expose] public noncomputable def meanFieldCenterMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - (1 / (N : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- Definitional unfolding of `ODE.meanFieldCenterMatrix`. -/
public theorem meanFieldCenterMatrix_def (N : ℕ) :
    meanFieldCenterMatrix N = 1 - (1 / (N : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := rfl

/-- Entrywise formula for `ODE.meanFieldCenterMatrix`. -/
@[simp, grind =]
public theorem meanFieldCenterMatrix_apply (N : ℕ) (i j : Fin N) :
    meanFieldCenterMatrix N i j = (if i = j then 1 else 0) - (N : ℝ)⁻¹ := by
  simp [meanFieldCenterMatrix, Matrix.one_apply]

private lemma meanFieldCenterMatrix_mulVec_apply (N : ℕ) (v : Fin N → ℝ) (i : Fin N) :
    (meanFieldCenterMatrix N).mulVec v i = v i - (N : ℝ)⁻¹ * ∑ j : Fin N, v j := by
  simp only [Matrix.mulVec, dotProduct, meanFieldCenterMatrix_apply, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Finset.sum_ite_eq]

/-- Idempotence of the mean-field centering matrix: $P_N^2 = P_N$ for all $N \in \mathbb{N}$. -/
theorem meanFieldCenterMatrix_mul_self (N : ℕ) :
    meanFieldCenterMatrix N * meanFieldCenterMatrix N = meanFieldCenterMatrix N := by
  rcases eq_or_ne N 0 with rfl | hN
  · ext i; exact Fin.elim0 i
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    ext i j
    simp only [Matrix.mul_apply, meanFieldCenterMatrix_apply]
    have hsum : ∀ k : Fin N, ((if i = k then (1 : ℝ) else 0) - (N : ℝ)⁻¹) *
        ((if k = j then (1 : ℝ) else 0) - (N : ℝ)⁻¹) =
        (if i = k then if k = j then 1 else 0 else 0) - (N : ℝ)⁻¹ * (if k = j then 1 else 0) -
          (if i = k then (N : ℝ)⁻¹ else 0) + (N : ℝ)⁻¹ * (N : ℝ)⁻¹ := fun k ↦ by
      split_ifs <;> ring
    simp_rw [hsum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hN', one_mul]
    split_ifs <;> ring

/-- Every constant vector lies in the kernel of `ODE.meanFieldCenterMatrix N`. -/
theorem meanFieldCenterMatrix_mulVec_const (N : ℕ) (c : ℝ) :
    (meanFieldCenterMatrix N).mulVec (fun _ ↦ c) = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · ext i; exact Fin.elim0 i
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    ext i
    rw [meanFieldCenterMatrix_mulVec_apply, Pi.zero_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN', one_mul, sub_self]

/-- Every zero-sum vector $v \in \mathbb{R}^N$ ($\sum_j v_j = 0$) is fixed by
`ODE.meanFieldCenterMatrix N`. -/
theorem meanFieldCenterMatrix_mulVec_of_sum_eq_zero (N : ℕ) {v : Fin N → ℝ}
    (hv : ∑ j, v j = 0) :
    (meanFieldCenterMatrix N).mulVec v = v := by
  ext i; rw [meanFieldCenterMatrix_mulVec_apply, hv, mul_zero, sub_zero]

/-- Explicit eigenbasis matrix for `ODE.meanFieldCenterMatrix N`: column $0$ is the all-ones
vector $\mathbf{1}$, and each column $j \neq 0$ is $e_0 - e_j$. -/
def meanFieldEigenMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    if (j : ℕ) = 0 then 1 else if (i : ℕ) = 0 then 1 else if i = j then -1 else 0

/-- Definitional unfolding of `ODE.meanFieldEigenMatrix`. -/
theorem meanFieldEigenMatrix_def (N : ℕ) :
    meanFieldEigenMatrix N = Matrix.of fun (i j : Fin N) ↦
      if (j : ℕ) = 0 then 1 else if (i : ℕ) = 0 then 1 else if i = j then -1 else 0 := rfl

/-- Entrywise evaluation of `ODE.meanFieldEigenMatrix`. -/
@[simp, grind =]
theorem meanFieldEigenMatrix_apply (N : ℕ) (i j : Fin N) :
    meanFieldEigenMatrix N i j =
      if (j : ℕ) = 0 then 1 else if (i : ℕ) = 0 then 1 else if i = j then -1 else 0 := rfl

/-- Column $0$ of `ODE.meanFieldEigenMatrix N` is the all-ones vector. -/
theorem meanFieldEigenMatrix_col_zero (N : ℕ) [NeZero N] :
    (fun i ↦ meanFieldEigenMatrix N i 0) = fun _ ↦ 1 := by ext i; simp

/-- Column $j \neq 0$ of `ODE.meanFieldEigenMatrix N` equals `Pi.single 0 1 - Pi.single j 1`. -/
theorem meanFieldEigenMatrix_col_ne_zero (N : ℕ) [NeZero N] {j : Fin N} (hj : j ≠ 0) :
    (fun i ↦ meanFieldEigenMatrix N i j) = Pi.single 0 1 - Pi.single j 1 := by
  ext i
  have hj0 : (j : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hj
  simp only [meanFieldEigenMatrix_apply, hj0, ↓reduceIte, Pi.sub_apply, Pi.single_apply]
  by_cases hi0 : i = 0
  · subst hi0; simp [hj.symm]
  · simp only [Fin.val_ne_zero_iff.mpr hi0, ↓reduceIte, hi0]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

/-- Explicit inverse of `ODE.meanFieldEigenMatrix N` for $N \ge 1$: row $0$ has entries $1/N$,
and row $i \neq 0$ has $1/N - \delta_{i, j}$. -/
noncomputable def meanFieldEigenInvMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    if (i : ℕ) = 0 then (N : ℝ)⁻¹ else if i = j then (N : ℝ)⁻¹ - 1 else (N : ℝ)⁻¹

/-- Definitional unfolding of `ODE.meanFieldEigenInvMatrix`. -/
theorem meanFieldEigenInvMatrix_def (N : ℕ) :
    meanFieldEigenInvMatrix N = Matrix.of fun (i j : Fin N) ↦
      if (i : ℕ) = 0 then (N : ℝ)⁻¹ else if i = j then (N : ℝ)⁻¹ - 1 else (N : ℝ)⁻¹ := rfl

/-- Entrywise evaluation of `ODE.meanFieldEigenInvMatrix`. -/
@[simp, grind =]
theorem meanFieldEigenInvMatrix_apply (N : ℕ) (i j : Fin N) :
    meanFieldEigenInvMatrix N i j =
      if (i : ℕ) = 0 then (N : ℝ)⁻¹ else if i = j then (N : ℝ)⁻¹ - 1 else (N : ℝ)⁻¹ := rfl

private lemma meanFieldEigenInvMatrix_apply_sub (N : ℕ) [NeZero N] (i j : Fin N) :
    meanFieldEigenInvMatrix N i j = (N : ℝ)⁻¹ - if i ≠ 0 ∧ i = j then 1 else 0 := by
  by_cases hi0 : i = 0
  · subst hi0; simp
  · simp only [meanFieldEigenInvMatrix_apply, Fin.val_ne_zero_iff.mpr hi0, ↓reduceIte, hi0,
      ne_eq, not_false_eq_true, true_and]
    split_ifs <;> ring

private lemma sum_meanFieldEigenMatrix_col (N : ℕ) [NeZero N] (j : Fin N) :
    ∑ k : Fin N, meanFieldEigenMatrix N k j = if j = 0 then (N : ℝ) else 0 := by
  by_cases hj0 : j = 0
  · subst hj0; simp [Finset.sum_const, Fintype.card_fin]
  · simpa [hj0] using congrArg Finset.univ.sum (meanFieldEigenMatrix_col_ne_zero N hj0)

/-- Right-inverse identity `meanFieldEigenMatrix N * meanFieldEigenInvMatrix N = 1` for $N \ge 1$.
-/
theorem meanFieldEigenMatrix_mul_inv (N : ℕ) [NeZero N] :
    meanFieldEigenMatrix N * meanFieldEigenInvMatrix N = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi0 : i = 0
  · subst hi0
    have hrow : ∀ k : Fin N, meanFieldEigenMatrix N 0 k * meanFieldEigenInvMatrix N k j =
        (N : ℝ)⁻¹ - if k ≠ 0 ∧ k = j then 1 else 0 := fun k ↦ by
      have h0k : meanFieldEigenMatrix N 0 k = 1 := by
        by_cases hk : (k : ℕ) = 0 <;> simp [hk]
      rw [h0k, one_mul, meanFieldEigenInvMatrix_apply_sub]
    simp_rw [hrow]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hN]
    have hsum_ite : ∑ k : Fin N, (if k ≠ 0 ∧ k = j then (1 : ℝ) else 0) =
        if j ≠ 0 then 1 else 0 := by
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [Finset.sum_eq_single j]
        · simp [hj0]
        · intro k _ hkj; simp [hkj]
        · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
    rw [hsum_ite]
    by_cases hj0 : j = 0 <;> simp [hj0, eq_comm]
  · have hi0' : (i : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hi0
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
    have h0 : meanFieldEigenMatrix N i 0 * meanFieldEigenInvMatrix N 0 j = (N : ℝ)⁻¹ := by simp
    have hterm : ∀ k ∈ Finset.univ.erase (0 : Fin N),
        meanFieldEigenMatrix N i k * meanFieldEigenInvMatrix N k j =
          if k = i then -meanFieldEigenInvMatrix N i j else 0 := fun k hk ↦ by
      have hk0 : (k : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr (Finset.ne_of_mem_erase hk)
      by_cases hki : k = i
      · subst hki; simp [hk0]; split_ifs <;> ring
      · simp [hk0, hi0', Ne.symm hki, hki]
    rw [h0, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_erase, hi0, not_false_eq_true, Finset.mem_univ, and_self, ↓reduceIte,
      meanFieldEigenInvMatrix_apply_sub, ne_eq, true_and]
    split_ifs <;> ring

/-- Left-inverse identity `meanFieldEigenInvMatrix N * meanFieldEigenMatrix N = 1` for $N \ge 1$.
-/
theorem meanFieldEigenInvMatrix_mul (N : ℕ) [NeZero N] :
    meanFieldEigenInvMatrix N * meanFieldEigenMatrix N = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin N, meanFieldEigenInvMatrix N i k * meanFieldEigenMatrix N k j =
      (N : ℝ)⁻¹ * meanFieldEigenMatrix N k j -
        (if i ≠ 0 ∧ i = k then meanFieldEigenMatrix N k j else 0) := fun k ↦ by
    rw [meanFieldEigenInvMatrix_apply_sub]; split_ifs <;> ring
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_meanFieldEigenMatrix_col]
  have hsum2 : ∑ k : Fin N, (if i ≠ 0 ∧ i = k then meanFieldEigenMatrix N k j else 0) =
      if i ≠ 0 then meanFieldEigenMatrix N i j else 0 := by
    by_cases hi0 : i = 0
    · subst hi0; simp
    · rw [Finset.sum_eq_single i]
      · simp [hi0]
      · intro k _ hki; simp [hki.symm]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
  rw [hsum2]
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
  · subst hi0 hj0; simp [inv_mul_cancel₀ hN]
  · subst hi0; simp [hj0, eq_comm]
  · subst hj0; simp [hi0, inv_mul_cancel₀ hN]
  · simp only [hj0, ↓reduceIte, mul_zero, hi0, ne_eq, not_false_eq_true, zero_sub,
      meanFieldEigenMatrix_apply, Fin.val_ne_zero_iff.mpr hj0, Fin.val_ne_zero_iff.mpr hi0]
    split_ifs <;> ring

/-- For every $N \ge 1$, the eigenbasis matrix `ODE.meanFieldEigenMatrix N` has unit determinant. -/
theorem isUnit_det_meanFieldEigenMatrix (N : ℕ) [NeZero N] :
    IsUnit (meanFieldEigenMatrix N).det := by
  refine isUnit_iff_exists_inv.mpr ⟨(meanFieldEigenInvMatrix N).det, ?_⟩
  rw [← Matrix.det_mul, meanFieldEigenMatrix_mul_inv, Matrix.det_one]

/-- Right-diagonalization of `ODE.meanFieldCenterMatrix N` by `ODE.meanFieldEigenMatrix N`:
$P_N E_N = E_N \mathrm{diag}(0, 1, \dots, 1)$. -/
theorem meanFieldCenterMatrix_mul_eigenMatrix (N : ℕ) :
    meanFieldCenterMatrix N * meanFieldEigenMatrix N =
      meanFieldEigenMatrix N *
        Matrix.diagonal (fun j : Fin N ↦ if (j : ℕ) = 0 then (0 : ℝ) else 1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · ext i; exact Fin.elim0 i
  · let _ : NeZero N := ⟨hN⟩
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    change (meanFieldCenterMatrix N).mulVec (fun k ↦ meanFieldEigenMatrix N k j) i = _
    by_cases hj0 : j = 0
    · subst hj0; rw [meanFieldEigenMatrix_col_zero, meanFieldCenterMatrix_mulVec_const]; simp
    · have hsum : ∑ k : Fin N, meanFieldEigenMatrix N k j = 0 := by
        simpa [hj0] using sum_meanFieldEigenMatrix_col N j
      rw [meanFieldCenterMatrix_mulVec_of_sum_eq_zero N hsum]
      simp [Fin.val_ne_zero_iff.mpr hj0]

/-- Similarity diagonalization of `ODE.meanFieldCenterMatrix N` for $N \ge 1$:
$E_N^{-1} P_N E_N = \mathrm{diag}(0, 1, \dots, 1)$. -/
theorem meanFieldEigenInvMatrix_mul_center_mul_eigenMatrix (N : ℕ) [NeZero N] :
    meanFieldEigenInvMatrix N * meanFieldCenterMatrix N * meanFieldEigenMatrix N =
      Matrix.diagonal (fun j : Fin N ↦ if (j : ℕ) = 0 then (0 : ℝ) else 1) := by
  rw [Matrix.mul_assoc, meanFieldCenterMatrix_mul_eigenMatrix, ← Matrix.mul_assoc,
    meanFieldEigenInvMatrix_mul, Matrix.one_mul]

/-- Determinant factorization of the characteristic matrix of the $N$-particle mean-field delay
system for $N \ge 1$:
$$\det\bigl(r I_N - C e^{-r\Delta} P_N + \theta I_N\bigr) =
  (r + \theta)\bigl(r - C e^{-r\Delta} + \theta\bigr)^{N - 1}.$$ -/
theorem det_meanFieldCharMatrix_eq (N : ℕ) [NeZero N] (C θ Δ r : ℂ) :
    (r • 1 - (C * Complex.exp (-r * Δ)) • (meanFieldCenterMatrix N).map Complex.ofReal +
      θ • 1).det = (r + θ) * (r - C * Complex.exp (-r * Δ) + θ) ^ (N - 1) := by
  let E : Matrix (Fin N) (Fin N) ℂ := (meanFieldEigenMatrix N).map (algebraMap ℝ ℂ)
  let Einv : Matrix (Fin N) (Fin N) ℂ := (meanFieldEigenInvMatrix N).map (algebraMap ℝ ℂ)
  let α : ℂ := C * Complex.exp (-r * Δ)
  let M : Matrix (Fin N) (Fin N) ℂ :=
    r • 1 - α • (meanFieldCenterMatrix N).map (algebraMap ℝ ℂ) + θ • 1
  change M.det = (r + θ) * (r - α + θ) ^ (N - 1)
  have hE_mul : Einv * E = 1 := by
    rw [← Matrix.map_mul, meanFieldEigenInvMatrix_mul, Matrix.map_one] <;> simp
  have hE_diag : Einv * (meanFieldCenterMatrix N).map (algebraMap ℝ ℂ) * E =
      Matrix.diagonal (fun j : Fin N ↦ if (j : ℕ) = 0 then (0 : ℂ) else 1) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, meanFieldEigenInvMatrix_mul_center_mul_eigenMatrix]
    ext i j; simp only [Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  have hconj : Einv * M * E = Matrix.diagonal
      (fun j : Fin N ↦ if (j : ℕ) = 0 then r + θ else r - α + θ) := by
    have hM : Einv * M * E =
        r • (Einv * E) - α • (Einv * (meanFieldCenterMatrix N).map (algebraMap ℝ ℂ) * E) +
          θ • (Einv * E) := by
      simp only [M, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hM, hE_mul, hE_diag]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = 0
      · subst hi0; simp
      · simp [hi0]
    · simp [hij]
  have hdet_conj : M.det = (Einv * M * E).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hE_mul, Matrix.det_one,
      one_mul]
  rw [hdet_conj, hconj, Matrix.det_diagonal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
  have h0 : (if ((0 : Fin N) : ℕ) = 0 then r + θ else r - α + θ) = r + θ := by simp
  have hrest : ∀ j ∈ Finset.univ.erase (0 : Fin N),
      (if (j : ℕ) = 0 then r + θ else r - α + θ) = r - α + θ := fun j hj ↦ by
    simp [Fin.val_ne_zero_iff.mpr (Finset.ne_of_mem_erase hj)]
  rw [h0, Finset.prod_congr rfl hrest, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin N)), Finset.card_univ, Fintype.card_fin]

private lemma hasDerivAt_pi_iff {N : ℕ} {f : ℝ → Fin N → ℝ} {f' : Fin N → ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin N, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  simp only [hasDerivAt_iff_tendsto_slope_zero]
  exact tendsto_pi_nhds

/-- Modal uncoupling equivalence for the $N$-particle mean-field linear delay system
$u'(t) = C P_N u(t - \Delta) - \theta u(t)$ ($N \ge 1$): writing $w(t) = E_N^{-1} u(t)$, the
system holds everywhere on $\mathbb{R}$ if and only if $w_0$ satisfies the undelayed ODE
$w_0'(t) = -\theta w_0(t)$ and each difference mode $w_j$ ($j \neq 0$) satisfies the scalar delay
equation $w_j'(t) = C w_j(t - \Delta) - \theta w_j(t)$. -/
theorem uncouple_meanFieldLinearDelay_iff (N : ℕ) [NeZero N] (C θ Δ : ℝ)
    (u : ℝ → Fin N → ℝ) :
    (∀ t : ℝ, HasDerivAt u ((C • meanFieldCenterMatrix N).mulVec (u (t - Δ)) - θ • u t) t) ↔
      (∀ t : ℝ, HasDerivAt (fun s ↦ ((meanFieldEigenInvMatrix N).mulVec (u s)) 0)
        (-θ * ((meanFieldEigenInvMatrix N).mulVec (u t)) 0) t) ∧
      (∀ j : Fin N, j ≠ 0 →
        ∀ t : ℝ, HasDerivAt (fun s ↦ ((meanFieldEigenInvMatrix N).mulVec (u s)) j)
          (C * ((meanFieldEigenInvMatrix N).mulVec (u (t - Δ))) j -
            θ * ((meanFieldEigenInvMatrix N).mulVec (u t)) j) t) := by
  let E := meanFieldEigenMatrix N
  let Einv := meanFieldEigenInvMatrix N
  let w : ℝ → Fin N → ℝ := fun s ↦ Einv.mulVec (u s)
  have hu_eq : ∀ s : ℝ, u s = E.mulVec (w s) := fun s ↦ by
    simp only [w, Matrix.mulVec_mulVec, E, Einv, meanFieldEigenMatrix_mul_inv, Matrix.one_mulVec]
  have hrhs : ∀ t : ℝ,
      Einv.mulVec ((C • meanFieldCenterMatrix N).mulVec (u (t - Δ)) - θ • u t) =
        fun j : Fin N ↦ if j = 0 then -θ * w t 0 else C * w (t - Δ) j - θ * w t j := by
    intro t
    have h1 : Einv.mulVec ((C • meanFieldCenterMatrix N).mulVec (u (t - Δ)) - θ • u t) =
        C • (Einv * meanFieldCenterMatrix N * E).mulVec (w (t - Δ)) - θ • w t := by
      rw [hu_eq (t - Δ), Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, meanFieldEigenInvMatrix_mul_center_mul_eigenMatrix]
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp [hj0, Fin.val_ne_zero_iff.mpr hj0]
  constructor
  · intro hu
    have hw : ∀ j : Fin N, ∀ t : ℝ, HasDerivAt (fun s ↦ w s j)
        (if j = 0 then -θ * w t 0 else C * w (t - Δ) j - θ * w t j) t := fun j t ↦ by
      have hpi := hasDerivAt_pi_iff.mp (hu t)
      have hsum : HasDerivAt (fun s ↦ ∑ k : Fin N, Einv j k * u s k)
          (∑ k : Fin N, Einv j k *
            ((C • meanFieldCenterMatrix N).mulVec (u (t - Δ)) - θ • u t) k) t :=
        HasDerivAt.fun_sum fun k _ ↦ (hpi k).const_mul (Einv j k)
      exact (congrFun (hrhs t) j) ▸ hsum
    exact ⟨fun t ↦ by simpa using hw 0 t, fun j hj t ↦ by simpa [hj] using hw j t⟩
  · rintro ⟨hw0, hwj⟩ t
    have hw : ∀ j : Fin N, HasDerivAt (fun s ↦ w s j)
        (Einv.mulVec ((C • meanFieldCenterMatrix N).mulVec (u (t - Δ)) - θ • u t) j) t :=
      fun j ↦ by
        rw [congrFun (hrhs t) j]
        by_cases hj0 : j = 0
        · subst hj0; simpa using hw0 t
        · simpa [hj0] using hwj j hj0 t
    refine hasDerivAt_pi_iff.mpr fun i ↦ ?_
    have hsum : HasDerivAt (fun s ↦ ∑ j : Fin N, E i j * w s j)
        (∑ j : Fin N, E i j *
          Einv.mulVec ((C • meanFieldCenterMatrix N).mulVec (u (t - Δ)) - θ • u t) j) t :=
      HasDerivAt.fun_sum fun j _ ↦ (hw j).const_mul (E i j)
    have hfn : (fun s ↦ ∑ j : Fin N, E i j * w s j) = fun s ↦ u s i := by
      ext s; exact (congrFun (hu_eq s) i).symm
    have hval : (∑ j : Fin N, E i j *
        Einv.mulVec ((C • meanFieldCenterMatrix N).mulVec (u (t - Δ)) - θ • u t) j) =
        ((C • meanFieldCenterMatrix N).mulVec (u (t - Δ)) - θ • u t) i := by
      change (E.mulVec (Einv.mulVec ((C • meanFieldCenterMatrix N).mulVec (u (t - Δ)) - θ • u t)))
        i = _
      rw [Matrix.mulVec_mulVec, meanFieldEigenMatrix_mul_inv, Matrix.one_mulVec]
    rwa [hfn, hval] at hsum

end MeanFieldMatrix

/-! ### 2. Scalar Delayed Characteristic Equation and Critical Delay Threshold -/

section CharacteristicThreshold

/-- The scalar **delayed characteristic function**
$\chi(C, \theta, \Delta; r) = r - C e^{-r\Delta} + \theta$. -/
noncomputable def delayCharFun (C θ Δ r : ℂ) : ℂ :=
  r - C * Complex.exp (-r * Δ) + θ

/-- Definitional unfolding of `ODE.delayCharFun`. -/
theorem delayCharFun_def (C θ Δ r : ℂ) :
    delayCharFun C θ Δ r = r - C * Complex.exp (-r * Δ) + θ := rfl

/-- Evaluation lemma for `ODE.delayCharFun`. -/
@[simp, grind =]
theorem delayCharFun_apply (C θ Δ r : ℂ) :
    delayCharFun C θ Δ r = r - C * Complex.exp (-r * Δ) + θ := rfl

/-- The **critical delay threshold**
$\Delta_{\mathrm{cr}}(\theta, C) = \frac{\arccos(\theta / C)}{\sqrt{C^2 - \theta^2}}$
at which the delayed characteristic equation undergoes a Hopf stability switch for
$0 < \theta < -C$. -/
noncomputable def delayCriticalThreshold (θ C : ℝ) : ℝ :=
  Real.arccos (θ / C) / Real.sqrt (C ^ 2 - θ ^ 2)

/-- Definitional unfolding of `ODE.delayCriticalThreshold`. -/
theorem delayCriticalThreshold_def (θ C : ℝ) :
    delayCriticalThreshold θ C = Real.arccos (θ / C) / Real.sqrt (C ^ 2 - θ ^ 2) := rfl

private lemma delayCharFun_eq_zero_iff_re_im (C θ Δ : ℝ) (r : ℂ) :
    delayCharFun C θ Δ r = 0 ↔
      r.re + θ = C * Real.exp (-r.re * Δ) * Real.cos (r.im * Δ) ∧
      r.im = -C * Real.exp (-r.re * Δ) * Real.sin (r.im * Δ) := by
  rw [delayCharFun_apply, Complex.ext_iff]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero, zero_add, Complex.exp_re, Complex.neg_re,
    Complex.neg_im, neg_mul, Real.cos_neg, Complex.zero_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.exp_im, Real.sin_neg, Complex.zero_im]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma delayCharFun_normSq_eq {C θ Δ : ℝ} {r : ℂ} (hr : delayCharFun C θ Δ r = 0) :
    (r.re + θ) ^ 2 + r.im ^ 2 = C ^ 2 * Real.exp (-2 * r.re * Δ) := by
  obtain ⟨hre, him⟩ := (delayCharFun_eq_zero_iff_re_im C θ Δ r).mp hr
  have h1 : (r.re + θ) ^ 2 = (C * Real.exp (-r.re * Δ) * Real.cos (r.im * Δ)) ^ 2 := by rw [hre]
  have h2 : r.im ^ 2 = (-C * Real.exp (-r.re * Δ) * Real.sin (r.im * Δ)) ^ 2 :=
    congrArg (· ^ 2) him
  calc
    (r.re + θ) ^ 2 + r.im ^ 2
      = (C * Real.exp (-r.re * Δ)) ^ 2 *
          (Real.cos (r.im * Δ) ^ 2 + Real.sin (r.im * Δ) ^ 2) := by rw [h1, h2]; ring
    _ = C ^ 2 * (Real.exp (-r.re * Δ)) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one, mul_pow]
    _ = C ^ 2 * Real.exp (-2 * r.re * Δ) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma sin_arccos_div {a d y : ℝ} (hd : d ≠ 0) (hy : 0 ≤ y) (hy_sq : y ^ 2 = d ^ 2 - a ^ 2) :
    Real.sin (Real.arccos (a / d)) = y / |d| := by
  rw [Real.sin_arccos]
  have h1 : 1 - (a / d) ^ 2 = (y / |d|) ^ 2 := by
    rw [div_pow, div_pow, ← sq_abs d, hy_sq]; field_simp [hd]; rw [sq_abs d]
  rw [h1, Real.sqrt_sq (div_nonneg hy (abs_nonneg d))]

/-- Positivity of the critical delay threshold $\Delta_{\mathrm{cr}}(\theta, C) > 0$ when
$0 < \theta$ and $C < -\theta$. -/
theorem delayCriticalThreshold_pos {θ C : ℝ} (hθ : 0 < θ) (hC : C < -θ) :
    0 < delayCriticalThreshold θ C := by
  have hC_neg : C < 0 := by linarith
  exact div_pos (Real.arccos_pos.mpr ((div_lt_one_of_neg hC_neg).mpr (by linarith)))
    (Real.sqrt_pos.mpr (by nlinarith))

private lemma critical_threshold_le_of_re_nonneg {θ C Δ : ℝ} (hθ : 0 < θ) (hC : C < -θ)
    (hΔ : 0 ≤ Δ) {r : ℂ} (hr : delayCharFun C θ Δ r = 0) (hre_nonneg : 0 ≤ r.re) :
    delayCriticalThreshold θ C ≤ Δ ∧ (0 < r.re → delayCriticalThreshold θ C < Δ) := by
  obtain ⟨hre, _⟩ := (delayCharFun_eq_zero_iff_re_im C θ Δ r).mp hr
  have hnsq := delayCharFun_normSq_eq hr
  have hC_neg : C < 0 := by linarith
  have hω_sq_pos : 0 < C ^ 2 - θ ^ 2 := by nlinarith
  let ω₀ : ℝ := Real.sqrt (C ^ 2 - θ ^ 2)
  have hω_pos : 0 < ω₀ := Real.sqrt_pos.mpr hω_sq_pos
  have hω_sq : ω₀ ^ 2 = C ^ 2 - θ ^ 2 := Real.sq_sqrt hω_sq_pos.le
  have hexp_pos : 0 < Real.exp (-r.re * Δ) := Real.exp_pos _
  have hexp_le_one : Real.exp (-r.re * Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp2_le_one : Real.exp (-2 * r.re * Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hnsq_le : (r.re + θ) ^ 2 + r.im ^ 2 ≤ C ^ 2 :=
    hnsq.trans_le (by simpa using mul_le_mul_of_nonneg_left hexp2_le_one (sq_nonneg C))
  have him_le : |r.im| ≤ ω₀ := abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) hω_pos.le)
  have him_lt_of_pos : 0 < r.re → |r.im| < ω₀ := fun hpos ↦ by
    have h1 : θ ^ 2 < (r.re + θ) ^ 2 := by nlinarith
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' (by linarith) hω_pos.le)
  have hcos_eq : Real.cos (|r.im| * Δ) = (r.re + θ) / (C * Real.exp (-r.re * Δ)) := by
    have hcos_abs : Real.cos (|r.im| * Δ) = Real.cos (r.im * Δ) := by
      rcases abs_cases r.im with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    rw [hcos_abs, eq_div_iff (mul_ne_zero hC_neg.ne hexp_pos.ne')]; linarith
  have hneg_den_pos : 0 < -C * Real.exp (-r.re * Δ) := mul_pos (neg_pos.mpr hC_neg) hexp_pos
  have hcos_diff : θ / C - Real.cos (|r.im| * Δ) =
      (r.re + θ * (1 - Real.exp (-r.re * Δ))) / (-C * Real.exp (-r.re * Δ)) := by
    rw [hcos_eq]; field_simp [hC_neg.ne, hexp_pos.ne']; ring
  have hcos_le : Real.cos (|r.im| * Δ) ≤ θ / C := by
    linarith [div_nonneg (by nlinarith : 0 ≤ r.re + θ * (1 - Real.exp (-r.re * Δ)))
      hneg_den_pos.le]
  have hcos_lt_of_pos : 0 < r.re → Real.cos (|r.im| * Δ) < θ / C := fun hpos ↦ by
    linarith [div_pos (by nlinarith : 0 < r.re + θ * (1 - Real.exp (-r.re * Δ))) hneg_den_pos]
  have hdiv_gt_neg_one : -1 < θ / C := (lt_div_iff_of_neg hC_neg).mpr (by linarith)
  have hdiv_mem : θ / C ∈ Icc (-1 : ℝ) 1 :=
    ⟨hdiv_gt_neg_one.le, (div_le_one_of_neg hC_neg).mpr (by linarith)⟩
  have hcos_mem : Real.cos (|r.im| * Δ) ∈ Icc (-1 : ℝ) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have harccos_lt_pi : Real.arccos (θ / C) < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ hdiv_mem hdiv_gt_neg_one
  have harccos_le : Real.arccos (θ / C) ≤ |r.im| * Δ := by
    rcases le_or_gt (|r.im| * Δ) Real.pi with hpi | hpi
    · rw [← Real.arccos_cos (mul_nonneg (abs_nonneg _) hΔ) hpi]
      exact Real.strictAntiOn_arccos.antitoneOn hcos_mem hdiv_mem hcos_le
    · exact (harccos_lt_pi.trans hpi).le
  have harccos_lt_of_pos : 0 < r.re → Real.arccos (θ / C) < |r.im| * Δ := fun hpos ↦ by
    rcases le_or_gt (|r.im| * Δ) Real.pi with hpi | hpi
    · rw [← Real.arccos_cos (mul_nonneg (abs_nonneg _) hΔ) hpi]
      exact Real.strictAntiOn_arccos hcos_mem hdiv_mem (hcos_lt_of_pos hpos)
    · exact harccos_lt_pi.trans hpi
  refine ⟨?_, fun hpos ↦ ?_⟩
  · have hmul : Real.arccos (θ / C) ≤ ω₀ * Δ :=
      harccos_le.trans (mul_le_mul_of_nonneg_right him_le hΔ)
    exact (div_le_iff₀ hω_pos).mpr (by simpa [mul_comm] using hmul)
  · have hmul : Real.arccos (θ / C) < ω₀ * Δ :=
      (harccos_lt_of_pos hpos).trans_le (mul_le_mul_of_nonneg_right (him_lt_of_pos hpos).le hΔ)
    exact (div_lt_iff₀ hω_pos).mpr (by simpa [mul_comm] using hmul)

/-- **Subcritical left-half-plane stability**: for $0 < \theta$, $C < -\theta$, and
$0 \le \Delta < \Delta_{\mathrm{cr}}(\theta, C)$, every characteristic root $r \in \mathbb{C}$
of `delayCharFun C θ Δ r = 0` has strictly negative real part $\mathrm{Re}(r) < 0$. -/
theorem re_lt_zero_of_delayCharFun_eq_zero_of_lt {θ C Δ : ℝ} (hθ : 0 < θ) (hC : C < -θ)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ < delayCriticalThreshold θ C) {r : ℂ}
    (hr : delayCharFun C θ Δ r = 0) :
    r.re < 0 := by
  by_contra! hre_nonneg
  exact absurd (critical_threshold_le_of_re_nonneg hθ hC hΔ0 hr hre_nonneg).1 (not_le.mpr hΔ)

/-- At the critical delay $\Delta = \Delta_{\mathrm{cr}}(\theta, C)$, the upper imaginary point
$i \sqrt{C^2 - \theta^2}$ is an exact root of `delayCharFun C θ Δ`. -/
theorem delayCharFun_at_critical_eq_zero {θ C : ℝ} (hθ : 0 < θ) (hC : C < -θ) :
    delayCharFun C θ (delayCriticalThreshold θ C)
      (Complex.I * Real.sqrt (C ^ 2 - θ ^ 2)) = 0 := by
  rw [delayCharFun_eq_zero_iff_re_im]
  have hC_neg : C < 0 := by linarith
  have hω_sq_pos : 0 < C ^ 2 - θ ^ 2 := by nlinarith
  let ω₀ : ℝ := Real.sqrt (C ^ 2 - θ ^ 2)
  have hω_pos : 0 < ω₀ := Real.sqrt_pos.mpr hω_sq_pos
  have hang : ω₀ * delayCriticalThreshold θ C = Real.arccos (θ / C) := by
    rw [delayCriticalThreshold_def]; exact mul_div_cancel₀ _ hω_pos.ne'
  have hre_val : (Complex.I * (ω₀ : ℂ)).re = 0 := by simp
  have him_val : (Complex.I * (ω₀ : ℂ)).im = ω₀ := by simp
  rw [hre_val, him_val, zero_add, neg_zero, zero_mul, Real.exp_zero, mul_one, hang]
  have hcos : Real.cos (Real.arccos (θ / C)) = θ / C :=
    Real.cos_arccos ((le_div_iff_of_neg hC_neg).mpr (by linarith))
      ((div_le_one_of_neg hC_neg).mpr (by linarith))
  have hsin : Real.sin (Real.arccos (θ / C)) = ω₀ / (-C) := by
    rw [sin_arccos_div hC_neg.ne hω_pos.le (Real.sq_sqrt hω_sq_pos.le), abs_of_neg hC_neg]
  refine ⟨?_, ?_⟩
  · rw [hcos]; exact (mul_div_cancel₀ θ hC_neg.ne).symm
  · rw [hsin]; field_simp [hC_neg.ne]

/-- At the critical delay $\Delta = \Delta_{\mathrm{cr}}(\theta, C)$, the conjugate imaginary
point $-i \sqrt{C^2 - \theta^2}$ is also an exact root of `delayCharFun C θ Δ`. -/
theorem delayCharFun_at_critical_conj_eq_zero {θ C : ℝ} (hθ : 0 < θ) (hC : C < -θ) :
    delayCharFun C θ (delayCriticalThreshold θ C)
      (-Complex.I * Real.sqrt (C ^ 2 - θ ^ 2)) = 0 := by
  have hpos := delayCharFun_at_critical_eq_zero hθ hC
  have hconj : starRingEnd ℂ (Complex.I * (Real.sqrt (C ^ 2 - θ ^ 2) : ℂ)) =
      -Complex.I * (Real.sqrt (C ^ 2 - θ ^ 2) : ℂ) := by simp
  rw [← hconj]
  have hmap : delayCharFun C θ (delayCriticalThreshold θ C)
      (starRingEnd ℂ (Complex.I * (Real.sqrt (C ^ 2 - θ ^ 2) : ℂ))) =
      starRingEnd ℂ (delayCharFun C θ (delayCriticalThreshold θ C)
        (Complex.I * (Real.sqrt (C ^ 2 - θ ^ 2) : ℂ))) := by
    simp only [delayCharFun_apply, map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal,
      ← Complex.exp_conj]
  rw [hmap, hpos, map_zero]

/-- **Critical spectral localization**: at $\Delta = \Delta_{\mathrm{cr}}(\theta, C)$, every
characteristic root $r$ satisfies $\mathrm{Re}(r) \le 0$, and $\mathrm{Re}(r) = 0$ if and only
if $r = \pm i \sqrt{C^2 - \theta^2}$. -/
theorem re_le_zero_and_eq_zero_iff_at_critical {θ C : ℝ} (hθ : 0 < θ) (hC : C < -θ) :
    (∀ r : ℂ, delayCharFun C θ (delayCriticalThreshold θ C) r = 0 → r.re ≤ 0) ∧
    (∀ r : ℂ, delayCharFun C θ (delayCriticalThreshold θ C) r = 0 →
      (r.re = 0 ↔ r = Complex.I * Real.sqrt (C ^ 2 - θ ^ 2) ∨
        r = -Complex.I * Real.sqrt (C ^ 2 - θ ^ 2))) := by
  have hΔ_pos := delayCriticalThreshold_pos hθ hC
  have hle : ∀ r : ℂ, delayCharFun C θ (delayCriticalThreshold θ C) r = 0 → r.re ≤ 0 := by
    intro r hr; by_contra! hpos
    exact absurd ((critical_threshold_le_of_re_nonneg hθ hC hΔ_pos.le hr hpos.le).2 hpos)
      (lt_irrefl _)
  refine ⟨hle, fun r hr ↦ ⟨fun hre0 ↦ ?_, fun hpm ↦ ?_⟩⟩
  · have hnsq := delayCharFun_normSq_eq hr
    rw [hre0] at hnsq; simp at hnsq
    have him_sq : r.im ^ 2 = (Real.sqrt (C ^ 2 - θ ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith)]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · left; apply Complex.ext <;> simp [hre0, him]
    · right; apply Complex.ext <;> simp [hre0, him]
  · rcases hpm with rfl | rfl <;> simp

/-- **Hopf transversality via the Implicit Function Theorem**: for $0 < \theta$ and $C < -\theta$,
there exists a $C^1$ eigenvalue branch $r \colon \mathbb{R} \to \mathbb{C}$ near
$\Delta_{\mathrm{cr}} = \Delta_{\mathrm{cr}}(\theta, C)$ passing through
$r(\Delta_{\mathrm{cr}}) = i \sqrt{C^2 - \theta^2}$, solving
`delayCharFun C θ (Complex.ofReal Δ) (r Δ) = 0` near $\Delta_{\mathrm{cr}}$, and crossing
the imaginary axis with positive derivative
$(C^2 - \theta^2) / ((1 + \Delta_{\mathrm{cr}} \theta)^2 +
  \Delta_{\mathrm{cr}}^2 (C^2 - \theta^2)) > 0$. -/
theorem exists_hopfEigenBranch_at_critical {θ C : ℝ} (hθ : 0 < θ) (hC : C < -θ) :
    let Δ_cr := delayCriticalThreshold θ C
    let ω_cr := Real.sqrt (C ^ 2 - θ ^ 2)
    ∃ r : ℝ → ℂ,
      r Δ_cr = Complex.I * ω_cr ∧
      ContDiffAt ℝ 1 r Δ_cr ∧
      (∀ᶠ Δ in 𝓝 Δ_cr, delayCharFun C θ (Complex.ofReal Δ) (r Δ) = 0) ∧
      deriv (fun Δ ↦ (r Δ).re) Δ_cr =
        (C ^ 2 - θ ^ 2) / ((1 + Δ_cr * θ) ^ 2 + Δ_cr ^ 2 * (C ^ 2 - θ ^ 2)) ∧
      0 < deriv (fun Δ ↦ (r Δ).re) Δ_cr := by
  intro Δ_cr ω_cr
  let r₀ : ℂ := Complex.I * (ω_cr : ℂ)
  let F : ℝ × ℂ → ℂ := fun p ↦ delayCharFun C θ p.1 p.2
  have hF_zero : F (Δ_cr, r₀) = 0 := delayCharFun_at_critical_eq_zero hθ hC
  have hF_cd : ContDiffAt ℝ 1 F (Δ_cr, r₀) := by
    have hexp : ContDiff ℝ 1 (fun p : ℝ × ℂ ↦ Complex.exp (-p.2 * (p.1 : ℂ))) :=
      ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
        (contDiff_snd.neg.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))
    exact ((contDiff_snd.sub (contDiff_const.mul hexp)).add contDiff_const).contDiffAt
  let e₀ : ℂ := Complex.exp (-r₀ * (Δ_cr : ℂ))
  let dΔ : ℂ := (C : ℂ) * r₀ * e₀
  let dz : ℂ := 1 + (C : ℂ) * (Δ_cr : ℂ) * e₀
  let df : ℝ × ℂ →L[ℝ] ℂ :=
    dΔ • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
      dz • (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hF_fderiv : HasFDerivAt F df (Δ_cr, r₀) := by
    have h_fst : HasFDerivAt (fun p : ℝ × ℂ ↦ (p.1 : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) (Δ_cr, r₀) :=
      Complex.ofRealCLM.hasFDerivAt.comp (Δ_cr, r₀) hasFDerivAt_fst
    have h_arg : HasFDerivAt (fun p : ℝ × ℂ ↦ -p.2 * (p.1 : ℂ))
        ((-r₀) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
          (Δ_cr : ℂ) • (-ContinuousLinearMap.snd ℝ ℝ ℂ)) (Δ_cr, r₀) :=
      hasFDerivAt_snd.neg.mul h_fst
    have h_exp : HasFDerivAt (fun p : ℝ × ℂ ↦ Complex.exp (-p.2 * (p.1 : ℂ)))
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e₀).restrictScalars ℝ).comp
          ((-r₀) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
            (Δ_cr : ℂ) • (-ContinuousLinearMap.snd ℝ ℝ ℂ))) (Δ_cr, r₀) :=
      (Complex.hasDerivAt_exp (-r₀ * (Δ_cr : ℂ))).hasFDerivAt.restrictScalars ℝ |>.comp
        (Δ_cr, r₀) h_arg
    have h_all : HasFDerivAt F
        (ContinuousLinearMap.snd ℝ ℝ ℂ - (C : ℂ) •
          (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e₀).restrictScalars ℝ).comp
            ((-r₀) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
              (Δ_cr : ℂ) • (-ContinuousLinearMap.snd ℝ ℝ ℂ)))) (Δ_cr, r₀) :=
      (hasFDerivAt_snd.sub (h_exp.const_mul (C : ℂ))).add_const (θ : ℂ)
    have hdf_eq : df = ContinuousLinearMap.snd ℝ ℝ ℂ - (C : ℂ) •
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e₀).restrictScalars ℝ).comp
          ((-r₀) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
            (Δ_cr : ℂ) • (-ContinuousLinearMap.snd ℝ ℝ ℂ))) := by
      apply ContinuousLinearMap.ext; rintro ⟨δΔ, δr⟩
      simp [df, dΔ, dz, Complex.ofRealCLM_apply]; ring
    exact hdf_eq ▸ h_all
  have hCe₀ : (C : ℂ) * e₀ = (θ : ℂ) + Complex.I * (ω_cr : ℂ) := by
    have h0 : r₀ - (C : ℂ) * e₀ + (θ : ℂ) = 0 := hF_zero
    linear_combination -h0
  have hdz_val : dz = ((1 + Δ_cr * θ : ℝ) : ℂ) + Complex.I * ((Δ_cr * ω_cr : ℝ) : ℂ) := by
    have hdz_eq : dz = 1 + (Δ_cr : ℂ) * ((C : ℂ) * e₀) := by dsimp [dz]; ring
    rw [hdz_eq, hCe₀]; push_cast; ring
  have hdΔ_val : dΔ = ((-(ω_cr ^ 2) : ℝ) : ℂ) + Complex.I * ((θ * ω_cr : ℝ) : ℂ) := by
    have hdΔ_eq : dΔ = r₀ * ((C : ℂ) * e₀) := by dsimp [dΔ]; ring
    rw [hdΔ_eq, hCe₀]
    dsimp [r₀]
    rw [show Complex.I * (ω_cr : ℂ) * ((θ : ℂ) + Complex.I * (ω_cr : ℂ)) =
        Complex.I ^ 2 * ((ω_cr : ℂ) ^ 2) + Complex.I * ((θ : ℂ) * (ω_cr : ℂ)) by ring,
      Complex.I_sq]
    push_cast; ring
  have hΔ_pos : 0 < Δ_cr := delayCriticalThreshold_pos hθ hC
  have hdz_ne : dz ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; rw [hdz_val] at hre; simp at hre; nlinarith
  let equivDz : ℂ ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ) (Units.mk0 dz hdz_ne)
  have hfd_inr :
      fderiv ℝ F (Δ_cr, r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ = (equivDz : ℂ →L[ℝ] ℂ) := by
    rw [hF_fderiv.fderiv]; ext w; simp [df, equivDz]
  have hinv : (fderiv ℝ F (Δ_cr, r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible :=
    ⟨equivDz, hfd_inr.symm⟩
  let r : ℝ → ℂ := hF_cd.implicitFunction one_ne_zero hinv
  have hr_self : r Δ_cr = r₀ := hF_cd.implicitFunction_apply_self one_ne_zero hinv
  have hr_cd : ContDiffAt ℝ 1 r Δ_cr := hF_cd.contDiffAt_implicitFunction one_ne_zero hinv
  have hr_ev : ∀ᶠ Δ in 𝓝 Δ_cr, delayCharFun C θ (Complex.ofReal Δ) (r Δ) = 0 := by
    have h1 := hF_cd.eventually_apply_implicitFunction one_ne_zero hinv
    rw [hF_zero] at h1; exact h1
  have hr_deriv : HasDerivAt r (-dΔ / dz) Δ_cr := by
    have hstrict := hF_cd.hasStrictFDerivAt_implicitFunction one_ne_zero hinv
    have hinv_eq : (fderiv ℝ F (Δ_cr, r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).inverse =
        (equivDz.symm : ℂ →L[ℝ] ℂ) := by
      rw [hfd_inr]; exact ContinuousLinearMap.inverse_equiv equivDz
    have hinl_eq : (fderiv ℝ F (Δ_cr, r₀) ∘L ContinuousLinearMap.inl ℝ ℝ ℂ) (1 : ℝ) = dΔ := by
      rw [hF_fderiv.fderiv]; simp [df]
    have hderiv1 : HasDerivAt r
        ((-(fderiv ℝ F (Δ_cr, r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).inverse ∘L
          (fderiv ℝ F (Δ_cr, r₀) ∘L ContinuousLinearMap.inl ℝ ℝ ℂ)) (1 : ℝ)) Δ_cr :=
      hstrict.hasFDerivAt.hasDerivAt
    have hval_eq : (-(fderiv ℝ F (Δ_cr, r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).inverse ∘L
        (fderiv ℝ F (Δ_cr, r₀) ∘L ContinuousLinearMap.inl ℝ ℝ ℂ)) (1 : ℝ) = -dΔ / dz := by
      simp only [ContinuousLinearMap.comp_apply, neg_apply, hinv_eq, hinl_eq]
      change -(dz⁻¹ * dΔ) = -dΔ / dz; ring
    rwa [hval_eq] at hderiv1
  have hre_deriv : HasDerivAt (fun Δ ↦ (r Δ).re) (-dΔ / dz).re Δ_cr :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt Δ_cr hr_deriv
  have hω_sq_pos : 0 < C ^ 2 - θ ^ 2 := by nlinarith
  have hω_sq : ω_cr ^ 2 = C ^ 2 - θ ^ 2 := Real.sq_sqrt hω_sq_pos.le
  have hderiv_re_eq : deriv (fun Δ ↦ (r Δ).re) Δ_cr =
      (C ^ 2 - θ ^ 2) / ((1 + Δ_cr * θ) ^ 2 + Δ_cr ^ 2 * (C ^ 2 - θ ^ 2)) := by
    rw [hre_deriv.deriv, Complex.div_re, hdΔ_val, hdz_val]
    have hnsq_dz : Complex.normSq
        (((1 + Δ_cr * θ : ℝ) : ℂ) + Complex.I * ((Δ_cr * ω_cr : ℝ) : ℂ)) =
        (1 + Δ_cr * θ) ^ 2 + Δ_cr ^ 2 * (C ^ 2 - θ ^ 2) := by
      rw [Complex.normSq_apply]; simp; nlinarith [hω_sq]
    rw [hnsq_dz, ← add_div]
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.neg_im,
      Complex.add_im, Complex.mul_im, one_mul, zero_add]
    have hnum : -(-(ω_cr ^ 2)) * (1 + Δ_cr * θ) + -(θ * ω_cr) * (Δ_cr * ω_cr) =
        C ^ 2 - θ ^ 2 := by nlinarith [hω_sq]
    rw [hnum]
  refine ⟨r, hr_self, hr_cd, hr_ev, hderiv_re_eq, ?_⟩
  rw [hderiv_re_eq]
  exact div_pos hω_sq_pos (by positivity)

private lemma exists_pos_re_pos_im_delayCharFun_eq_zero_of_gt {θ C Δ : ℝ} (hθ : 0 < θ)
    (hC : C < -θ) (hΔ : delayCriticalThreshold θ C < Δ) :
    ∃ r : ℂ, 0 < r.re ∧ 0 < r.im ∧ delayCharFun C θ Δ r = 0 := by
  have hC_neg : C < 0 := by linarith
  have hΔ_pos : 0 < Δ := (delayCriticalThreshold_pos hθ hC).trans hΔ
  have hω_sq_pos : 0 < C ^ 2 - θ ^ 2 := by nlinarith
  let ω_cr : ℝ := Real.sqrt (C ^ 2 - θ ^ 2)
  have hω_cr_pos : 0 < ω_cr := Real.sqrt_pos.mpr hω_sq_pos
  let h : ℝ → ℝ := fun x ↦ -C * Real.exp (-x * Δ) - (x + θ)
  have hh0 : 0 < h 0 := by
    dsimp [h]; rw [neg_zero, zero_mul, Real.exp_zero, mul_one]; linarith
  have hh_negC : h (-C) < 0 := by
    dsimp [h]; have hexp_lt : Real.exp (-(-C) * Δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    nlinarith
  obtain ⟨x_star, hx_star_mem, hx_star_zero⟩ :=
    intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ -C) (by fun_prop : Continuous h).continuousOn
      ⟨hh_negC.le, hh0.le⟩
  have hx_star_eq : x_star + θ = -C * Real.exp (-x_star * Δ) := by
    dsimp [h] at hx_star_zero; linarith
  let g : ℝ → ℝ := fun x ↦
    Real.sqrt (C ^ 2 * Real.exp (-2 * x * Δ) - (x + θ) ^ 2) * Δ -
      Real.arccos ((x + θ) / (C * Real.exp (-x * Δ)))
  have hg_cont : Continuous g :=
    Continuous.sub (by fun_prop) (Real.continuous_arccos.comp (Continuous.div (by fun_prop)
      (by fun_prop) fun x ↦ mul_ne_zero hC_neg.ne (Real.exp_ne_zero _)))
  have hg0 : 0 < g 0 := by
    dsimp [g]; simp only [neg_zero, zero_mul, mul_zero, Real.exp_zero, mul_one, zero_add]
    have hlt : Real.arccos (θ / C) < ω_cr * Δ := by
      simpa [mul_comm] using (div_lt_iff₀ hω_cr_pos).mp hΔ
    linarith
  have hg_star : g x_star < 0 := by
    dsimp [g]
    have hexp_star_pos : 0 < Real.exp (-x_star * Δ) := Real.exp_pos _
    have hsq_zero : C ^ 2 * Real.exp (-2 * x_star * Δ) - (x_star + θ) ^ 2 = 0 := by
      rw [hx_star_eq, mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hdiv_neg_one : (x_star + θ) / (C * Real.exp (-x_star * Δ)) = -1 := by
      rw [hx_star_eq]; field_simp [hC_neg.ne, hexp_star_pos.ne']
    rw [hsq_zero, Real.sqrt_zero, zero_mul, hdiv_neg_one, Real.arccos_neg_one, zero_sub]
    exact neg_lt_zero.mpr Real.pi_pos
  obtain ⟨x, hx_mem, hx_zero⟩ :=
    intermediate_value_Icc' hx_star_mem.1 hg_cont.continuousOn ⟨hg_star.le, hg0.le⟩
  have hx_pos : 0 < x := lt_of_le_of_ne hx_mem.1 fun hx0 ↦ by rw [← hx0] at hx_zero; linarith
  have hx_le_exp : x + θ ≤ -C * Real.exp (-x * Δ) := by
    have hexp_mono : Real.exp (-x_star * Δ) ≤ Real.exp (-x * Δ) :=
      Real.exp_le_exp.mpr (by nlinarith [hx_mem.2])
    linarith [hx_mem.2, hx_star_eq, mul_le_mul_of_nonneg_left hexp_mono (by linarith : 0 ≤ -C)]
  have hexp_pos : 0 < Real.exp (-x * Δ) := Real.exp_pos _
  have hden_neg : C * Real.exp (-x * Δ) < 0 := mul_neg_of_neg_of_pos hC_neg hexp_pos
  have hrad_nonneg : 0 ≤ C ^ 2 * Real.exp (-2 * x * Δ) - (x + θ) ^ 2 := by
    have h1 : (x + θ) ^ 2 ≤ (-C * Real.exp (-x * Δ)) ^ 2 := sq_le_sq' (by linarith) hx_le_exp
    have h2 : (-C * Real.exp (-x * Δ)) ^ 2 = C ^ 2 * Real.exp (-2 * x * Δ) := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    linarith
  let y : ℝ := Real.sqrt (C ^ 2 * Real.exp (-2 * x * Δ) - (x + θ) ^ 2)
  have hy_nonneg : 0 ≤ y := Real.sqrt_nonneg _
  have hy_sq : y ^ 2 = C ^ 2 * Real.exp (-2 * x * Δ) - (x + θ) ^ 2 := Real.sq_sqrt hrad_nonneg
  have hang_eq : y * Δ = Real.arccos ((x + θ) / (C * Real.exp (-x * Δ))) := by
    change y * Δ - Real.arccos ((x + θ) / (C * Real.exp (-x * Δ))) = 0 at hx_zero; linarith
  have hratio_ge : -1 ≤ (x + θ) / (C * Real.exp (-x * Δ)) :=
    (le_div_iff_of_neg hden_neg).mpr (by linarith)
  have hratio_lt : (x + θ) / (C * Real.exp (-x * Δ)) < 0 :=
    div_neg_of_pos_of_neg (by linarith) hden_neg
  have hy_pos : 0 < y := lt_of_le_of_ne hy_nonneg fun hy0 ↦ by
    rw [← hy0, zero_mul] at hang_eq
    have hcos0 := congrArg Real.cos hang_eq.symm
    rw [Real.cos_arccos hratio_ge (hratio_lt.le.trans zero_le_one), Real.cos_zero] at hcos0
    linarith
  refine ⟨(x : ℂ) + Complex.I * (y : ℂ), by simp [hx_pos], by simp [hy_pos], ?_⟩
  rw [delayCharFun_eq_zero_iff_re_im]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add]
  have hcos : Real.cos (y * Δ) = (x + θ) / (C * Real.exp (-x * Δ)) := by
    rw [hang_eq]; exact Real.cos_arccos hratio_ge (hratio_lt.le.trans zero_le_one)
  have hsin : Real.sin (y * Δ) = y / (-C * Real.exp (-x * Δ)) := by
    have hsq_eq : y ^ 2 = (C * Real.exp (-x * Δ)) ^ 2 - (x + θ) ^ 2 := by
      rw [hy_sq, mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [hang_eq, sin_arccos_div hden_neg.ne hy_nonneg hsq_eq, abs_of_neg hden_neg]; ring
  refine ⟨?_, ?_⟩
  · rw [hcos]; exact (mul_div_cancel₀ (x + θ) hden_neg.ne).symm
  · rw [hsin]; field_simp [hC_neg.ne, hexp_pos.ne']

/-- **Supercritical global instability for all $\Delta > \Delta_{\mathrm{cr}}(\theta, C)$**:
whenever $0 < \theta$, $C < -\theta$, and $\Delta > \Delta_{\mathrm{cr}}(\theta, C)$, the
characteristic equation `delayCharFun C θ Δ r = 0` admits an unstable root $r \in \mathbb{C}$
with $\mathrm{Re}(r) > 0$. -/
theorem exists_pos_re_delayCharFun_eq_zero_of_gt {θ C Δ : ℝ} (hθ : 0 < θ) (hC : C < -θ)
    (hΔ : delayCriticalThreshold θ C < Δ) :
    ∃ r : ℂ, 0 < r.re ∧ delayCharFun C θ Δ r = 0 := by
  obtain ⟨r, hr_re, _, hr_eq⟩ := exists_pos_re_pos_im_delayCharFun_eq_zero_of_gt hθ hC hΔ
  exact ⟨r, hr_re, hr_eq⟩

/-- **Supercritical growing oscillatory trajectory**: for every $N \ge 2$, $0 < \theta$,
$C < -\theta$, and $\Delta > \Delta_{\mathrm{cr}}(\theta, C)$, the $N$-particle mean-field
linear delay system $u'(t) = (C P_N) u(t - \Delta) - \theta u(t)$ admits a global smooth real
solution $u \colon \mathbb{R} \to \mathrm{Fin}\,N \to \mathbb{R}$ and rate $\sigma > 0$ such
that $\|u(t)\| \le e^{\sigma t}$ everywhere, $\|u(t)\| \ge e^{\sigma t}$ at arbitrarily large
times, and $u(t) = 0$ at arbitrarily large times. -/
theorem exists_growing_oscillatory_meanFieldLinearDelay_of_gt {N : ℕ} (hN : 2 ≤ N)
    {θ C Δ : ℝ} (hθ : 0 < θ) (hC : C < -θ) (hΔ : delayCriticalThreshold θ C < Δ) :
    ∃ u : ℝ → Fin N → ℝ, ∃ σ > 0,
      (∀ t : ℝ, HasDerivAt u ((C • meanFieldCenterMatrix N).mulVec (u (t - Δ)) - θ • u t) t) ∧
      (∀ t : ℝ, ‖u t‖ ≤ Real.exp (σ * t)) ∧
      (∀ M : ℝ, ∃ t ≥ M, Real.exp (σ * t) ≤ ‖u t‖) ∧
      (∀ T : ℝ, ∃ t ≥ T, u t = 0) := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨r, hx_pos, hω_pos, hr_eq⟩ := exists_pos_re_pos_im_delayCharFun_eq_zero_of_gt hθ hC hΔ
  obtain ⟨hre, him⟩ := (delayCharFun_eq_zero_iff_re_im C θ Δ r).mp hr_eq
  let x : ℝ := r.re
  let ω₀ : ℝ := r.im
  let j₁ : Fin N := ⟨1, by omega⟩
  have hj₁0 : (0 : Fin N) ≠ j₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [j₁] at hv
  let w₀ : Fin N → ℝ := Pi.single 0 1 - Pi.single j₁ 1
  have hw₀_proj : (meanFieldCenterMatrix N).mulVec w₀ = w₀ :=
    meanFieldCenterMatrix_mulVec_of_sum_eq_zero N (by simp [w₀])
  have hw₀_norm : ‖w₀‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
      (by simpa [w₀, hj₁0] using norm_le_pi_norm w₀ 0)
    rw [Real.norm_eq_abs]
    simp only [w₀, Pi.sub_apply, Pi.single_apply]
    by_cases hi0 : i = 0
    · subst hi0; simp [hj₁0]
    · by_cases hij₁ : i = j₁
      · subst hij₁; simp [hi0]
      · simp [hi0, hij₁]
  let v : ℝ → ℝ := fun t ↦ Real.exp (x * t) * Real.cos (ω₀ * t)
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (C * v (t - Δ) - θ * v t) t := fun t ↦ by
    have h_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (x * s)) (Real.exp (x * t) * x) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (x * t)).comp t
        ((hasDerivAt_id t).const_mul x)
    have h_cos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω₀ * s)) (-Real.sin (ω₀ * t) * ω₀) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (ω₀ * t)).comp t
        ((hasDerivAt_id t).const_mul ω₀)
    have hv' := h_exp.mul h_cos
    have hval : Real.exp (x * t) * x * Real.cos (ω₀ * t) +
        Real.exp (x * t) * (-Real.sin (ω₀ * t) * ω₀) = C * v (t - Δ) - θ * v t := by
      dsimp [v]
      have h_sub_exp : Real.exp (x * (t - Δ)) = Real.exp (x * t) * Real.exp (-x * Δ) := by
        rw [← Real.exp_add]; ring_nf
      have h_sub_cos : Real.cos (ω₀ * (t - Δ)) =
          Real.cos (ω₀ * t) * Real.cos (ω₀ * Δ) + Real.sin (ω₀ * t) * Real.sin (ω₀ * Δ) := by
        rw [mul_sub, Real.cos_sub]
      rw [h_sub_exp, h_sub_cos]
      have hc1 : C * Real.exp (-x * Δ) * Real.cos (ω₀ * Δ) - θ = x := by linarith
      have hc2 : C * Real.exp (-x * Δ) * Real.sin (ω₀ * Δ) = -ω₀ := by linarith
      calc
        Real.exp (x * t) * x * Real.cos (ω₀ * t) + Real.exp (x * t) * (-Real.sin (ω₀ * t) * ω₀)
          = Real.exp (x * t) * (x * Real.cos (ω₀ * t) + (-ω₀) * Real.sin (ω₀ * t)) := by ring
        _ = Real.exp (x * t) *
              ((C * Real.exp (-x * Δ) * Real.cos (ω₀ * Δ) - θ) * Real.cos (ω₀ * t) +
                (C * Real.exp (-x * Δ) * Real.sin (ω₀ * Δ)) * Real.sin (ω₀ * t)) := by
            rw [hc1, hc2]
        _ = C * (Real.exp (x * t) * Real.exp (-x * Δ) *
              (Real.cos (ω₀ * t) * Real.cos (ω₀ * Δ) + Real.sin (ω₀ * t) * Real.sin (ω₀ * Δ))) -
              θ * (Real.exp (x * t) * Real.cos (ω₀ * t)) := by ring
    rwa [hval] at hv'
  let u : ℝ → Fin N → ℝ := fun t ↦ v t • w₀
  refine ⟨u, x, hx_pos, ?_, ?_, ?_, ?_⟩
  · intro t
    have hsm := (hv_deriv t).smul_const w₀
    have hrhs : (C * v (t - Δ) - θ * v t) • w₀ =
        (C • meanFieldCenterMatrix N).mulVec (u (t - Δ)) - θ • u t := by
      simp only [u, Matrix.smul_mulVec, Matrix.mulVec_smul, hw₀_proj, smul_smul, sub_smul,
        mul_comm C (v (t - Δ))]
    rwa [hrhs] at hsm
  · intro t
    rw [norm_smul, hw₀_norm, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos (x * t))]
    exact mul_le_of_le_one_right (Real.exp_pos (x * t)).le (Real.abs_cos_le_one _)
  · intro M
    obtain ⟨k, hk⟩ := exists_nat_gt (M * ω₀ / (2 * Real.pi))
    let t : ℝ := (2 * Real.pi * (k : ℝ)) / ω₀
    have ht_ge : M ≤ t := by
      have hmul : M * ω₀ < (k : ℝ) * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp hk
      dsimp [t]; rw [le_div_iff₀ hω_pos]; linarith
    have hcos_one : Real.cos (ω₀ * t) = 1 := by
      have hang : ω₀ * t = (k : ℝ) * (2 * Real.pi) := by
        dsimp [t]; rw [mul_div_assoc', mul_div_cancel_left₀ _ hω_pos.ne', mul_comm]
      rw [hang, Real.cos_nat_mul_two_pi]
    refine ⟨t, ht_ge, ?_⟩
    rw [norm_smul, hw₀_norm, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos (x * t)), hcos_one, abs_one, mul_one]
  · intro T
    obtain ⟨k, hk⟩ := exists_nat_gt (T * ω₀ / Real.pi)
    let t : ℝ := ((k : ℝ) * Real.pi + Real.pi / 2) / ω₀
    have ht_ge : T ≤ t := by
      have hmul : T * ω₀ < (k : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hk
      dsimp [t]; rw [le_div_iff₀ hω_pos]; linarith [Real.pi_pos]
    have hcos_zero : Real.cos (ω₀ * t) = 0 := by
      have hang : ω₀ * t = (k : ℝ) * Real.pi + Real.pi / 2 := by
        dsimp [t]; rw [mul_div_assoc', mul_div_cancel_left₀ _ hω_pos.ne']
      rw [hang, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
    refine ⟨t, ht_ge, ?_⟩
    simp [u, v, hcos_zero]

/-! ### 3. Sharpness Witnesses -/

/-- **Delay-independent stability sharpness witness**: when $|C| < \theta$ and $\Delta \ge 0$,
every root $r \in \mathbb{C}$ of `delayCharFun C θ Δ r = 0` satisfies $\mathrm{Re}(r) < 0$, so
no Hopf stability switch occurs. -/
theorem re_lt_zero_of_abs_lt {θ C Δ : ℝ} (hC : |C| < θ) (hΔ : 0 ≤ Δ) {r : ℂ}
    (hr : delayCharFun C θ Δ r = 0) :
    r.re < 0 := by
  by_contra! hre_nonneg
  have hnsq := delayCharFun_normSq_eq hr
  have hexp_le : Real.exp (-2 * r.re * Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hle : (r.re + θ) ^ 2 + r.im ^ 2 ≤ C ^ 2 :=
    hnsq.trans_le (by simpa using mul_le_mul_of_nonneg_left hexp_le (sq_nonneg C))
  have hlt : C ^ 2 < (r.re + θ) ^ 2 + r.im ^ 2 := by
    have hsq : C ^ 2 < (r.re + θ) ^ 2 := by
      rw [← sq_abs C]
      exact sq_lt_sq' (by linarith [abs_nonneg C]) (by linarith)
    linarith [sq_nonneg r.im]
  linarith

/-- **Positive-feedback sign sharpness witness**: when $0 < \theta < C$, evaluating
`delayCharFun C θ` at $\Delta_{\mathrm{cr}}(\theta, C)$ and $i \sqrt{C^2 - \theta^2}$ does not
yield a root (its imaginary part equals $2\sqrt{C^2 - \theta^2} > 0$). -/
theorem delayCharFun_ne_zero_at_threshold_of_pos {θ C : ℝ} (hθ : 0 < θ) (hC : θ < C) :
    delayCharFun C θ (delayCriticalThreshold θ C)
      (Complex.I * Real.sqrt (C ^ 2 - θ ^ 2)) ≠ 0 := by
  intro hzero
  have hC_pos : 0 < C := hθ.trans hC
  have hω_sq_pos : 0 < C ^ 2 - θ ^ 2 := by nlinarith
  let ω₀ : ℝ := Real.sqrt (C ^ 2 - θ ^ 2)
  have hω_pos : 0 < ω₀ := Real.sqrt_pos.mpr hω_sq_pos
  have him : (Complex.I * (ω₀ : ℂ)).im =
      -C * Real.exp (-(Complex.I * (ω₀ : ℂ)).re * delayCriticalThreshold θ C) *
        Real.sin ((Complex.I * (ω₀ : ℂ)).im * delayCriticalThreshold θ C) :=
    ((delayCharFun_eq_zero_iff_re_im C θ (delayCriticalThreshold θ C)
      (Complex.I * (ω₀ : ℂ))).mp hzero).2
  have hang : ω₀ * delayCriticalThreshold θ C = Real.arccos (θ / C) := by
    rw [delayCriticalThreshold_def]; exact mul_div_cancel₀ _ hω_pos.ne'
  have hsin : Real.sin (Real.arccos (θ / C)) = ω₀ / C := by
    rw [sin_arccos_div hC_pos.ne' hω_pos.le (Real.sq_sqrt hω_sq_pos.le), abs_of_pos hC_pos]
  have hre_val : (Complex.I * (ω₀ : ℂ)).re = 0 := by simp
  have him_val : (Complex.I * (ω₀ : ℂ)).im = ω₀ := by simp
  rw [hre_val, him_val, neg_zero, zero_mul, Real.exp_zero, mul_one, hang, hsin] at him
  have him_eq : -C * (ω₀ / C) = -ω₀ := by field_simp [hC_pos.ne']
  linarith

end CharacteristicThreshold

end ODE
