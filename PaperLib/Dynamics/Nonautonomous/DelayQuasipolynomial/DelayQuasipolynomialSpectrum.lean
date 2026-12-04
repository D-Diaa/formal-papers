/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Multi-Delay Characteristic Quasipolynomials and Ruan–Wei Spectral Continuation

Spectral bounds, right-half-plane zero counting, and Ruan–Wei stability continuation for
multi-delay characteristic quasipolynomials and entire parameter families, proved under standard
Lean axioms.

For a linear autonomous multi-delay system $x'(t) = A_0 x(t) + \sum_{k=1}^m A_k x(t - \tau_k)$
with $A_0, A_k \in \mathbb{R}^{d \times d}$ and delays $\tau_k \ge 0$, the characteristic
quasipolynomial is
$$\Delta(z) = \det\Bigl(z I - A_0 - \sum_{k=1}^m e^{-z \tau_k} A_k\Bigr).$$
In every closed right half-plane $\Re z \ge -\sigma_0$, Gershgorin strict diagonal dominance bounds
all roots within a disk $\{|z| < R\}$, yielding finiteness of right-half-plane roots, a uniform
spectral gap $\Re z < -\alpha$ for Hurwitz systems, and uniform exponential decay of eigenmodes.
For general entire parameter families $F(t, z)$, integrating the logarithmic derivative along the
counterclockwise rectangle boundary $[0, R] \times [-R, R]$ via
`TauCeti.Contour.argumentPrinciple_starConvex` proves invariance of the open right-half-plane zero
multiplicity `rhpZeroCount` along continuous paths without imaginary-axis zeros.

## Main declarations

* Multi-delay characteristic quasipolynomials:
  `Analysis.DelayKrasovskiiLienard.delayCharacteristicQuasipolynomial`,
  `Analysis.DelayKrasovskiiLienard.delayCharacteristicQuasipolynomial_def`,
  `Analysis.DelayKrasovskiiLienard.delayCharacteristicQuasipolynomial_apply`,
  `Analysis.DelayKrasovskiiLienard.delayCharacteristicQuasipolynomial_zero_delay`,
  `Analysis.DelayKrasovskiiLienard.delayCharacteristicQuasipolynomial_conj`,
  `Analysis.DelayKrasovskiiLienard.differentiable_delayCharacteristicQuasipolynomial`,
  `Analysis.DelayKrasovskiiLienard.delayCharacteristicQuasipolynomial_scalar`,
  `Analysis.DelayKrasovskiiLienard.exists_norm_lt_of_delayCharacteristicQuasipolynomial_eq_zero`,
  `Analysis.DelayKrasovskiiLienard.finite_roots_re_ge`,
  `Analysis.DelayKrasovskiiLienard.exists_spectralGap_of_hurwitz`,
  `Analysis.DelayKrasovskiiLienard.eigenmode_exponentialDecay`.
* Open right-half-plane zero count and Ruan–Wei continuation:
  `Analysis.DelayKrasovskiiLienard.rhpZeroCount`,
  `Analysis.DelayKrasovskiiLienard.rhpZeroCount_def`,
  `Analysis.DelayKrasovskiiLienard.rhpZeroCount_eq_zero_iff`,
  `Analysis.DelayKrasovskiiLienard.rhpZeroCount_eq_of_no_imag_zeros`,
  `Analysis.DelayKrasovskiiLienard.forall_re_neg_of_no_imag_zeros`.
* Non-vacuity witnesses:
  `Analysis.DelayKrasovskiiLienard.delayCharacteristicQuasipolynomial_hurwitz_witness`,
  `Analysis.DelayKrasovskiiLienard.delayCharacteristicQuasipolynomial_zeroDelay_witness`.
-/

open Filter Set Topology
open scoped ComplexConjugate

namespace Analysis.DelayKrasovskiiLienard

public section

/-! ### Part 1: Linear Autonomous Multi-Delay Characteristic Quasipolynomial -/

/-- The characteristic quasipolynomial
$\Delta(z) = \det\bigl(z I - A_0 - \sum_{k=1}^m e^{-z \tau_k} A_k\bigr)$
of the linear autonomous multi-delay differential system
$x'(t) = A_0 x(t) + \sum_{k=1}^m A_k x(t - \tau_k)$. -/
noncomputable def delayCharacteristicQuasipolynomial {d m : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (τ : Fin m → ℝ) (z : ℂ) : ℂ :=
  (z • (1 : Matrix (Fin d) (Fin d) ℂ) - A₀.map Complex.ofReal -
    ∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) • (A k).map Complex.ofReal).det

/-- Unfolding identity for `delayCharacteristicQuasipolynomial`. -/
theorem delayCharacteristicQuasipolynomial_def {d m : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (τ : Fin m → ℝ) :
    delayCharacteristicQuasipolynomial A₀ A τ = fun z ↦
      (z • (1 : Matrix (Fin d) (Fin d) ℂ) - A₀.map Complex.ofReal -
        ∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) • (A k).map Complex.ofReal).det := by
  rfl

/-- Pointwise evaluation identity for `delayCharacteristicQuasipolynomial`. -/
theorem delayCharacteristicQuasipolynomial_apply {d m : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (τ : Fin m → ℝ) (z : ℂ) :
    delayCharacteristicQuasipolynomial A₀ A τ z =
      (z • (1 : Matrix (Fin d) (Fin d) ℂ) - A₀.map Complex.ofReal -
        ∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) • (A k).map Complex.ofReal).det := by
  rfl

/-- At zero delays `τ = 0`, `delayCharacteristicQuasipolynomial` reduces to the ordinary
characteristic polynomial of `A₀ + ∑ k, A k`. -/
@[simp, grind =]
theorem delayCharacteristicQuasipolynomial_zero_delay {d m : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (z : ℂ) :
    delayCharacteristicQuasipolynomial A₀ A 0 z =
      (z • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (A₀ + ∑ k : Fin m, A k).map Complex.ofReal).det := by
  rw [delayCharacteristicQuasipolynomial_apply]
  congr 1
  ext i j
  simp [Matrix.sum_apply, sub_sub]

/-- Conjugate symmetry of `delayCharacteristicQuasipolynomial` for real coefficient matrices. -/
@[grind =]
theorem delayCharacteristicQuasipolynomial_conj {d m : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (τ : Fin m → ℝ) (z : ℂ) :
    delayCharacteristicQuasipolynomial A₀ A τ (star z) =
      star (delayCharacteristicQuasipolynomial A₀ A τ z) := by
  rw [delayCharacteristicQuasipolynomial_apply, delayCharacteristicQuasipolynomial_apply]
  change _ = starRingEnd ℂ _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.sum_apply, Matrix.one_apply, map_sum, ← Complex.exp_conj]
  split_ifs <;> simp

private lemma delayCharacteristicQuasipolynomial_eq_sum {d m : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (τ : Fin m → ℝ) (z : ℂ) :
    delayCharacteristicQuasipolynomial A₀ A τ z =
      ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin d,
            ((if σ i = i then z else 0) - (A₀ (σ i) i : ℂ) -
              ∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) * (A k (σ i) i : ℂ)) := by
  rw [delayCharacteristicQuasipolynomial_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Matrix.sum_apply, Matrix.one_apply]

/-- Every multi-delay characteristic quasipolynomial is an entire function on `ℂ`. -/
theorem differentiable_delayCharacteristicQuasipolynomial {d m : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (τ : Fin m → ℝ) :
    Differentiable ℂ (delayCharacteristicQuasipolynomial A₀ A τ) := by
  have heq : delayCharacteristicQuasipolynomial A₀ A τ = fun z ↦
      ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin d,
            ((if σ i = i then z else 0) - (A₀ (σ i) i : ℂ) -
              ∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) * (A k (σ i) i : ℂ)) :=
    funext (delayCharacteristicQuasipolynomial_eq_sum A₀ A τ)
  rw [heq]
  refine Differentiable.fun_sum fun σ _ ↦ (differentiable_const _).mul ?_
  refine Differentiable.fun_finsetProd fun i _ ↦ ?_
  have h1 : Differentiable ℂ (fun z : ℂ ↦ if σ i = i then z else 0) := by
    split_ifs
    · exact differentiable_id
    · exact differentiable_const 0
  have h2 : Differentiable ℂ (fun z : ℂ ↦
      ∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) * (A k (σ i) i : ℂ)) :=
    Differentiable.fun_sum fun k _ ↦
      (Complex.differentiable_exp.comp (differentiable_id.neg.mul_const (τ k : ℂ))).mul_const _
  exact (h1.sub (differentiable_const _)).sub h2

/-- Scalar `1 × 1` single-delay reduction of `delayCharacteristicQuasipolynomial`. -/
@[simp]
theorem delayCharacteristicQuasipolynomial_scalar (a b τ : ℝ) (z : ℂ) :
    delayCharacteristicQuasipolynomial !![a] ![!![b]] ![τ] z =
      z - (a : ℂ) - (b : ℂ) * Complex.exp (-z * (τ : ℂ)) := by
  rw [delayCharacteristicQuasipolynomial_apply, Matrix.det_fin_one]
  simp [mul_comm]

/-- **Vertical-strip root boundedness for multi-delay characteristic quasipolynomials.**
For any `σ₀ ≥ 0` and nonnegative delays `τ k ≥ 0`, there exists `R > 0` such that every root
`z` in the closed right half-plane `-σ₀ ≤ z.re` satisfies `‖z‖ < R`. -/
theorem exists_norm_lt_of_delayCharacteristicQuasipolynomial_eq_zero {d m : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ)
    {τ : Fin m → ℝ} (hτ : ∀ k, 0 ≤ τ k) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) :
    ∃ R > 0, ∀ z : ℂ, -σ₀ ≤ z.re →
      delayCharacteristicQuasipolynomial A₀ A τ z = 0 → ‖z‖ < R := by
  let T : ℝ := ∑ k : Fin m, τ k
  have hτ_le : ∀ k, τ k ≤ T := fun k ↦
    Finset.single_le_sum (fun j _ ↦ hτ j) (Finset.mem_univ k)
  let M : ℝ := ∑ i : Fin d, ∑ j : Fin d,
    (‖A₀ i j‖ + ∑ k : Fin m, ‖A k i j‖ * Real.exp (σ₀ * T))
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨M + 1, by linarith, fun z hzre hzero ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  apply absurd hzero
  rw [delayCharacteristicQuasipolynomial_apply]
  set B : Matrix (Fin d) (Fin d) ℂ :=
    z • (1 : Matrix (Fin d) (Fin d) ℂ) - A₀.map Complex.ofReal -
      ∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) • (A k).map Complex.ofReal
  have hexp_le : ∀ k : Fin m, ‖Complex.exp (-z * (τ k : ℂ))‖ ≤ Real.exp (σ₀ * T) := by
    intro k
    rw [Complex.norm_exp]
    have hre : (-z * (τ k : ℂ)).re = -z.re * τ k := by simp
    rw [hre]
    refine Real.exp_le_exp.mpr ?_
    calc -z.re * τ k ≤ σ₀ * τ k := mul_le_mul_of_nonneg_right (by linarith) (hτ k)
      _ ≤ σ₀ * T := mul_le_mul_of_nonneg_left (hτ_le k) hσ₀
  have hrow_entry : ∀ i j : Fin d,
      ‖(A₀ i j : ℂ) + ∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) * (A k i j : ℂ)‖ ≤
        ‖A₀ i j‖ + ∑ k : Fin m, ‖A k i j‖ * Real.exp (σ₀ * T) := by
    intro i j
    calc ‖(A₀ i j : ℂ) + ∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) * (A k i j : ℂ)‖
        ≤ ‖(A₀ i j : ℂ)‖ + ‖∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) * (A k i j : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ ‖A₀ i j‖ + ∑ k : Fin m, ‖Complex.exp (-z * (τ k : ℂ)) * (A k i j : ℂ)‖ := by
          gcongr
          · simp
          · exact norm_sum_le _ _
      _ = ‖A₀ i j‖ + ∑ k : Fin m, ‖Complex.exp (-z * (τ k : ℂ))‖ * ‖A k i j‖ := by
          simp
      _ ≤ ‖A₀ i j‖ + ∑ k : Fin m, Real.exp (σ₀ * T) * ‖A k i j‖ := by
          gcongr with k
          exact hexp_le k
      _ = ‖A₀ i j‖ + ∑ k : Fin m, ‖A k i j‖ * Real.exp (σ₀ * T) := by
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  refine det_ne_zero_of_sum_row_lt_diag fun i ↦ ?_
  have hdiag : ‖z‖ - (‖A₀ i i‖ + ∑ k : Fin m, ‖A k i i‖ * Real.exp (σ₀ * T)) ≤ ‖B i i‖ := by
    have hBii : B i i = z - ((A₀ i i : ℂ) +
        ∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) * (A k i i : ℂ)) := by
      simp [B, Matrix.sum_apply, sub_sub]
    rw [hBii]
    have htri := norm_sub_norm_le z
      ((A₀ i i : ℂ) + ∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) * (A k i i : ℂ))
    linarith [hrow_entry i i]
  have hoff : ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ≤
      ∑ j ∈ Finset.univ.erase i, (‖A₀ i j‖ + ∑ k : Fin m, ‖A k i j‖ * Real.exp (σ₀ * T)) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hBij : B i j = -((A₀ i j : ℂ) +
        ∑ k : Fin m, Complex.exp (-z * (τ k : ℂ)) * (A k i j : ℂ)) := by
      simp [B, Matrix.sum_apply, Matrix.one_apply_ne hne]; ring
    rw [hBij, norm_neg]
    exact hrow_entry i j
  have hsum_i :
      (∑ j ∈ Finset.univ.erase i, (‖A₀ i j‖ + ∑ k : Fin m, ‖A k i j‖ * Real.exp (σ₀ * T))) +
        (‖A₀ i i‖ + ∑ k : Fin m, ‖A k i i‖ * Real.exp (σ₀ * T)) ≤ M := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact Finset.single_le_sum
      (f := fun r ↦ ∑ j : Fin d, (‖A₀ r j‖ + ∑ k : Fin m, ‖A k r j‖ * Real.exp (σ₀ * T)))
      (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦
        add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
      (Finset.mem_univ i)
  linarith

/-- **Finiteness of spectrum in every closed right half-plane.**
For nonnegative delays `τ k ≥ 0` and any real threshold `σ₀`, the characteristic
quasipolynomial has only finitely many roots with `-σ₀ ≤ z.re`. -/
theorem finite_roots_re_ge {d m : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ)
    {τ : Fin m → ℝ} (hτ : ∀ k, 0 ≤ τ k) (σ₀ : ℝ) :
    {z : ℂ | -σ₀ ≤ z.re ∧ delayCharacteristicQuasipolynomial A₀ A τ z = 0}.Finite := by
  let σ₁ : ℝ := max 0 σ₀
  obtain ⟨R, hR, hbound⟩ :=
    exists_norm_lt_of_delayCharacteristicQuasipolynomial_eq_zero A₀ A hτ (le_max_left 0 σ₀)
  have hne : delayCharacteristicQuasipolynomial A₀ A τ (R : ℂ) ≠ 0 := by
    intro h0
    have hlt := hbound (R : ℂ) (by simp; linarith [le_max_left 0 σ₀]) h0
    simp [abs_of_pos hR] at hlt
  have hana : AnalyticOnNhd ℂ (delayCharacteristicQuasipolynomial A₀ A τ) Set.univ :=
    fun z _ ↦ (differentiable_delayCharacteristicQuasipolynomial A₀ A τ).analyticAt z
  have hfin := AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact hana isPreconnected_univ
    (Set.mem_univ (R : ℂ)) hne (isCompact_closedBall (0 : ℂ) R) (Set.subset_univ _)
  refine hfin.subset fun z hz ↦ ?_
  have hge : -σ₁ ≤ z.re := by linarith [le_max_right 0 σ₀, hz.1]
  have hlt : ‖z‖ < R := hbound z hge hz.2
  exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le, hz.2⟩

/-- **Uniform spectral gap in the left half-plane for Hurwitz multi-delay systems.**
If every root of `delayCharacteristicQuasipolynomial A₀ A τ` has strictly negative real part
and `τ k ≥ 0`, then there exists `α > 0` such that every root satisfies `z.re < -α`. -/
theorem exists_spectralGap_of_hurwitz {d m : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ)
    {τ : Fin m → ℝ} (hτ : ∀ k, 0 ≤ τ k)
    (hhurwitz : ∀ z : ℂ, delayCharacteristicQuasipolynomial A₀ A τ z = 0 → z.re < 0) :
    ∃ α > 0, ∀ z : ℂ, delayCharacteristicQuasipolynomial A₀ A τ z = 0 → z.re < -α := by
  have hfin := finite_roots_re_ge A₀ A hτ 1
  set S : Finset ℂ := hfin.toFinset
  by_cases hS : S.Nonempty
  · obtain ⟨z₀, hz₀S, hz₀max⟩ := S.exists_max_image Complex.re hS
    have hz₀_mem : -1 ≤ z₀.re ∧ delayCharacteristicQuasipolynomial A₀ A τ z₀ = 0 :=
      (Set.Finite.mem_toFinset hfin).mp hz₀S
    have hz₀_neg : z₀.re < 0 := hhurwitz z₀ hz₀_mem.2
    refine ⟨min (1 / 2) (-z₀.re / 2), lt_min (by norm_num) (by linarith), fun z hz ↦ ?_⟩
    by_cases hge : -1 ≤ z.re
    · have hzS : z ∈ S := (Set.Finite.mem_toFinset hfin).mpr ⟨hge, hz⟩
      have hle : z.re ≤ z₀.re := hz₀max z hzS
      linarith [min_le_right (1 / 2 : ℝ) (-z₀.re / 2)]
    · linarith [min_le_left (1 / 2 : ℝ) (-z₀.re / 2)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1 / 2, by norm_num, fun z hz ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have hzS : z ∈ S := (Set.Finite.mem_toFinset hfin).mpr ⟨by linarith, hz⟩
    rw [hS] at hzS
    exact Finset.notMem_empty z hzS

/-- **Uniform exponential decay of eigenmodes for Hurwitz multi-delay systems.**
Every exponential eigenmode `t ↦ Complex.exp (z * t) • v` associated to a characteristic root
`z` decays uniformly at rate `exp (-α * t)` for a spectral gap `α > 0`. -/
theorem eigenmode_exponentialDecay {d m : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ)
    {τ : Fin m → ℝ} (hτ : ∀ k, 0 ≤ τ k)
    (hhurwitz : ∀ z : ℂ, delayCharacteristicQuasipolynomial A₀ A τ z = 0 → z.re < 0) :
    ∃ α > 0, ∀ z : ℂ, delayCharacteristicQuasipolynomial A₀ A τ z = 0 →
      ∀ (v : Fin d → ℂ) (t : ℝ), 0 ≤ t →
        ‖Complex.exp (z * (t : ℂ)) • v‖ ≤ Real.exp (-α * t) * ‖v‖ := by
  obtain ⟨α, hα, hgap⟩ := exists_spectralGap_of_hurwitz A₀ A hτ hhurwitz
  refine ⟨α, hα, fun z hz v t ht ↦ ?_⟩
  rw [norm_smul, Complex.norm_exp]
  have hre : (z * (t : ℂ)).re = z.re * t := by simp
  rw [hre]
  gcongr
  exact (hgap z hz).le

/-! ### Part 2: Open Right-Half-Plane Zero Count and Ruan–Wei Continuation -/

/-- The total multiplicity of zeros of `f : ℂ → ℂ` in the open right half-plane `{z | 0 < z.re}`,
defined as `∑' z : {z : ℂ // 0 < z.re ∧ f z = 0}, analyticOrderNatAt f z.1`. -/
noncomputable def rhpZeroCount (f : ℂ → ℂ) : ℕ :=
  ∑' z : {z : ℂ // 0 < z.re ∧ f z = 0}, analyticOrderNatAt f z.1

/-- Unfolding identity for `rhpZeroCount`. -/
theorem rhpZeroCount_def (f : ℂ → ℂ) :
    rhpZeroCount f = ∑' z : {z : ℂ // 0 < z.re ∧ f z = 0}, analyticOrderNatAt f z.1 := by
  rfl

private lemma finite_rhpZeros_of_bound {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : Differentiable ℂ f) (hbound : ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → f z ≠ 0) :
    {z : ℂ | 0 < z.re ∧ f z = 0}.Finite := by
  have han : AnalyticOnNhd ℂ f Set.univ := (Complex.analyticOnNhd_univ_iff_differentiable).mpr hf
  have hne : f (R : ℂ) ≠ 0 := hbound (R : ℂ) (by simp [hR.le]) (by simp [abs_of_pos hR])
  have hK : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hfin := han.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ _) hne
    hK (subset_univ _)
  refine hfin.subset fun z hz ↦ ?_
  refine ⟨?_, hz.2⟩
  rw [mem_closedBall_zero_iff]
  by_contra hgt
  push Not at hgt
  exact hbound z hz.1.le hgt.le hz.2

private lemma rhpZeroCount_eq_finset_sum {f : ℂ → ℂ} {S : Finset ℂ}
    (hS : ∀ z : ℂ, z ∈ S ↔ 0 < z.re ∧ f z = 0) :
    rhpZeroCount f = ∑ z ∈ S, analyticOrderNatAt f z := by
  rw [rhpZeroCount_def]
  have hfin : Finite {z : ℂ // 0 < z.re ∧ f z = 0} := by
    have hset : Set.Finite {z : ℂ | 0 < z.re ∧ f z = 0} :=
      S.finite_toSet.subset fun z hz ↦ (hS z).mpr hz
    exact hset.to_subtype
  have : Fintype {z : ℂ // 0 < z.re ∧ f z = 0} := Fintype.ofFinite _
  rw [tsum_fintype]
  refine Finset.sum_nbij (fun z ↦ z.1) (fun z _ ↦ (hS z.1).mpr z.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
  intro z hz
  exact ⟨⟨z, (hS z).mp hz⟩, Finset.mem_univ _, rfl⟩

/-- If `f` is entire with a right-half-plane root radius bound `R > 0`, then `rhpZeroCount f = 0`
if and only if `f` has no zeros with `0 < z.re`. -/
theorem rhpZeroCount_eq_zero_iff {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : Differentiable ℂ f) (hbound : ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → f z ≠ 0) :
    rhpZeroCount f = 0 ↔ ∀ z : ℂ, 0 < z.re → f z ≠ 0 := by
  classical
  have hfin := finite_rhpZeros_of_bound hR hf hbound
  set S : Finset ℂ := hfin.toFinset
  have hS : ∀ z : ℂ, z ∈ S ↔ 0 < z.re ∧ f z = 0 := fun z ↦ by simp [S]
  rw [rhpZeroCount_eq_finset_sum hS, Finset.sum_eq_zero_iff]
  constructor
  · intro h z hzre hfz
    have hmem : z ∈ S := (hS z).mpr ⟨hzre, hfz⟩
    have hord0 : analyticOrderNatAt f z = 0 := h z hmem
    have han : AnalyticOnNhd ℂ f Set.univ :=
      (Complex.analyticOnNhd_univ_iff_differentiable).mpr hf
    have hne : f (R : ℂ) ≠ 0 := hbound (R : ℂ) (by simp [hR.le]) (by simp [abs_of_pos hR])
    have hnot_top : analyticOrderAt f z ≠ ⊤ := by
      intro htop
      have hzero_all := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ z) (analyticOrderAt_eq_top.mp htop)
      exact hne (hzero_all (mem_univ _))
    have hord_ne : analyticOrderAt f z ≠ 0 := (han z (mem_univ _)).analyticOrderAt_ne_zero.mpr hfz
    rw [← Nat.cast_analyticOrderNatAt hnot_top, hord0] at hord_ne
    exact hord_ne rfl
  · intro h z hz
    exfalso
    exact h z ((hS z).mp hz).1 ((hS z).mp hz).2

private lemma ne_zero_on_frontier_rhpRect {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hbound : ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → f z ≠ 0)
    (himag : ∀ ω : ℝ, f (Complex.I * (ω : ℂ)) ≠ 0) :
    ∀ w ∈ frontier (Complex.Rectangle ⟨0, -R⟩ ⟨R, R⟩), f w ≠ 0 := by
  let z₁ : ℂ := ⟨0, -R⟩
  let z₂ : ℂ := ⟨R, R⟩
  have hre : z₁.re ≤ z₂.re := by simp [z₁, z₂, hR.le]
  have him : z₁.im ≤ z₂.im := by simp [z₁, z₂]; linarith
  intro w hw
  rw [Complex.frontier_rectangle, uIcc_of_le hre, uIcc_of_le him] at hw
  rcases hw with ⟨hwre, hwim | hwim⟩ | ⟨hwre | hwre, _⟩
  · exact hbound w hwre.1 (by
      have := Complex.abs_im_le_norm w
      rwa [hwim, show z₁.im = -R from rfl, abs_neg, abs_of_pos hR] at this)
  · exact hbound w hwre.1 (by
      have := Complex.abs_im_le_norm w
      rwa [hwim, show z₂.im = R from rfl, abs_of_pos hR] at this)
  · have hw_eq : w = Complex.I * (w.im : ℂ) := by apply Complex.ext <;> simp [hwre]
    rw [hw_eq]; exact himag w.im
  · have hwre_eq : w.re = R := hwre
    exact hbound w (by linarith) (by
      have := Complex.abs_re_le_norm w; rwa [hwre_eq, abs_of_pos hR] at this)

private lemma rhpZeroCount_eq_rectBoundary_integral {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : Differentiable ℂ f) (hbound : ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → f z ≠ 0)
    (himag : ∀ ω : ℝ, f (Complex.I * (ω : ℂ)) ≠ 0) :
    (rhpZeroCount f : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ s in (0 : ℝ)..4,
          deriv (Complex.rectBoundary ⟨0, -R⟩ ⟨R, R⟩) s •
            logDeriv f (Complex.rectBoundary ⟨0, -R⟩ ⟨R, R⟩ s) := by
  classical
  let z₁ : ℂ := ⟨0, -R⟩
  let z₂ : ℂ := ⟨R, R⟩
  have hre : z₁.re ≤ z₂.re := by simp [z₁, z₂, hR.le]
  have him : z₁.im ≤ z₂.im := by simp [z₁, z₂]; linarith
  have han_univ : AnalyticOnNhd ℂ f Set.univ :=
    (Complex.analyticOnNhd_univ_iff_differentiable).mpr hf
  have hneR : f (R : ℂ) ≠ 0 := hbound (R : ℂ) (by simp [hR.le]) (by simp [abs_of_pos hR])
  let U : Set ℂ := Metric.ball 0 (2 * R + 1)
  have hU : IsOpen U := Metric.isOpen_ball
  have hRU : Complex.Rectangle z₁ z₂ ⊆ U := by
    intro w hw
    rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le hre, uIcc_of_le him] at hw
    have hwre : |w.re| ≤ R := abs_le.mpr ⟨by linarith [hw.1.1], hw.1.2⟩
    have hwim : |w.im| ≤ R := abs_le.mpr ⟨by linarith [hw.2.1], hw.2.2⟩
    have hnorm : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hfinU : {z ∈ Metric.closedBall (0 : ℂ) (2 * R + 1) | f z = 0}.Finite :=
    han_univ.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ _) hneR
      (isCompact_closedBall 0 (2 * R + 1)) (subset_univ _)
  set S : Finset ℂ := hfinU.toFinset
  have hS_iff : ∀ z : ℂ, z ∈ S ↔ z ∈ Metric.closedBall (0 : ℂ) (2 * R + 1) ∧ f z = 0 := by
    intro z; simp [S]
  have hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0 := by
    intro z hzU hzS
    refine ⟨han_univ z (mem_univ _), fun hfz ↦ hzS ?_⟩
    exact (hS_iff z).mpr ⟨Metric.ball_subset_closedBall hzU, hfz⟩
  have hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s :=
    fun s _ _ ↦ (han_univ s (mem_univ _)).meromorphicAt
  have hord : ∀ s ∈ S, s ∈ U →
      meromorphicOrderAt f s = ((analyticOrderNatAt f s : ℤ) : WithTop ℤ) := by
    intro s _ _
    have hnot_top : analyticOrderAt f s ≠ ⊤ := by
      intro htop
      have hzero_all := han_univ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ s) (analyticOrderAt_eq_top.mp htop)
      exact hneR (hzero_all (mem_univ _))
    rw [(han_univ s (mem_univ _)).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hnot_top]
    simp
  have hfr_ne := ne_zero_on_frontier_rhpRect hR hbound himag
  have hS_fr : ∀ s ∈ S, s ∉ frontier (Complex.Rectangle z₁ z₂) :=
    fun s hs hfr ↦ hfr_ne s hfr ((hS_iff s).mp hs).2
  have hstar : StarConvex ℝ (0 : ℂ) U :=
    (convex_ball (0 : ℂ) (2 * R + 1)).starConvex (Metric.mem_ball_self (by linarith))
  have hγ : TauCeti.IsPiecewiseC1On (Complex.rectBoundary z₁ z₂) 0 4 :=
    Complex.isPiecewiseC1On_rectBoundary z₁ z₂
  have hγΩ : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z₁ z₂ t ∈ U :=
    fun t _ ↦ hRU (Complex.rectBoundary_mem_rectangle t)
  have hclosed : Complex.rectBoundary z₁ z₂ 0 = Complex.rectBoundary z₁ z₂ 4 := by
    rw [Complex.rectBoundary_zero, Complex.rectBoundary_four]
  have hγoff : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z₁ z₂ t ∉ (↑S : Set ℂ) := by
    intro t _ htS
    exact hS_fr _ (Finset.mem_coe.mp htS) (Complex.rectBoundary_mem_frontier t)
  have harg := TauCeti.Contour.argumentPrinciple_starConvex
    (f := f) (S := S) (ord := fun s ↦ (analyticOrderNatAt f s : ℤ))
    hstar hU hoff hmero hord hγ hγΩ hclosed hγoff
  have hsum : (∑ z ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₁ z₂) 0 4 z *
        ((analyticOrderNatAt f z : ℤ) : ℂ)) =
      ∑ z ∈ S.filter (· ∈ Complex.Rectangle z₁ z₂), (analyticOrderNatAt f z : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ Complex.Rectangle z₁ z₂)]
    have hzero : (∑ z ∈ S.filter (· ∉ Complex.Rectangle z₁ z₂),
        TauCeti.Contour.windingNumber (Complex.rectBoundary z₁ z₂) 0 4 z *
          ((analyticOrderNatAt f z : ℤ) : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hnot : z ∉ Complex.Rectangle z₁ z₂ := (Finset.mem_filter.mp hz).2
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnot, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨hzS, hzR⟩ := Finset.mem_filter.mp hz
    have hint : z ∈ Ioo z₁.re z₂.re ×ℂ Ioo z₁.im z₂.im :=
      Complex.mem_Ioo_reProdIm_of_mem_rectangle hre him hzR (hS_fr z hzS)
    rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one hint, one_mul, Int.cast_natCast]
  rw [hsum] at harg
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hfilter : ∀ z : ℂ, z ∈ S.filter (· ∈ Complex.Rectangle z₁ z₂) ↔ 0 < z.re ∧ f z = 0 := by
    intro z
    rw [Finset.mem_filter, hS_iff]
    constructor
    · rintro ⟨⟨_, hfz⟩, hzR⟩
      have hnot_fr : z ∉ frontier (Complex.Rectangle z₁ z₂) := fun hfr ↦ hfr_ne z hfr hfz
      have hint := Complex.mem_Ioo_reProdIm_of_mem_rectangle hre him hzR hnot_fr
      exact ⟨hint.1.1, hfz⟩
    · rintro ⟨hzre, hfz⟩
      have hltR : ‖z‖ < R := by
        by_contra hge
        push Not at hge
        exact hbound z hzre.le hge hfz
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) (2 * R + 1) := by
        rw [mem_closedBall_zero_iff]
        linarith
      have hz_rect : z ∈ Complex.Rectangle z₁ z₂ := by
        rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le hre, uIcc_of_le him]
        have hre_le : z.re ≤ R := (Complex.re_le_norm z).trans hltR.le
        have him_abs : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hltR.le
        rw [abs_le] at him_abs
        exact ⟨⟨hzre.le, hre_le⟩, ⟨by linarith [him_abs.1], him_abs.2⟩⟩
      exact ⟨⟨hz_cb, hfz⟩, hz_rect⟩
  rw [rhpZeroCount_eq_finset_sum hfilter, Nat.cast_sum, harg, inv_mul_cancel_left₀ h2pi]

private lemma continuousOn_rectBoundary_integral {F : ℝ → ℂ → ℂ} {a b R : ℝ}
    (hR : 0 < R) (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Set.univ))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℂ ↦ deriv (F p.1) p.2) (Icc a b ×ˢ Set.univ))
    (hF_ne : ∀ t ∈ Icc a b, ∀ z ∈ frontier (Complex.Rectangle ⟨0, -R⟩ ⟨R, R⟩), F t z ≠ 0) :
    ContinuousOn
      (fun t : ℝ ↦
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ s in (0 : ℝ)..4,
            deriv (Complex.rectBoundary ⟨0, -R⟩ ⟨R, R⟩) s •
              logDeriv (F t) (Complex.rectBoundary ⟨0, -R⟩ ⟨R, R⟩ s))
      (Icc a b) := by
  let z₁ : ℂ := ⟨0, -R⟩
  let z₂ : ℂ := ⟨R, R⟩
  have hre : z₁.re ≤ z₂.re := by simp [z₁, z₂, hR.le]
  have him : z₁.im ≤ z₂.im := by simp [z₁, z₂]; linarith
  have hlog_cont : ContinuousOn (fun p : ℝ × ℂ ↦ logDeriv (F p.1) p.2)
      (Icc a b ×ˢ frontier (Complex.Rectangle z₁ z₂)) := by
    have heq : (fun p : ℝ × ℂ ↦ logDeriv (F p.1) p.2) =
        fun p ↦ deriv (F p.1) p.2 / F p.1 p.2 := by
      ext p; rfl
    rw [heq]
    refine ContinuousOn.div
      (hF'_cont.mono (Set.prod_mono_right (subset_univ _)))
      (hF_cont.mono (Set.prod_mono_right (subset_univ _))) ?_
    intro p hp
    exact hF_ne p.1 hp.1 p.2 hp.2
  have hrewrite : EqOn
      (fun t : ℝ ↦
        ∫ s in (0 : ℝ)..4,
          deriv (Complex.rectBoundary z₁ z₂) s • logDeriv (F t) (Complex.rectBoundary z₁ z₂ s))
      (fun t : ℝ ↦
        (∫ x : ℝ in (0 : ℝ)..R, logDeriv (F t) ((x : ℂ) + (-R : ℝ) * Complex.I)) -
        (∫ x : ℝ in (0 : ℝ)..R, logDeriv (F t) ((x : ℂ) + (R : ℝ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (-R : ℝ)..R, logDeriv (F t) ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-R : ℝ)..R, logDeriv (F t) ((0 : ℂ) + (y : ℂ) * Complex.I)))
      (Icc a b) := by
    intro t ht
    have hcont_t : ContinuousOn (logDeriv (F t)) (frontier (Complex.Rectangle z₁ z₂)) :=
      hlog_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨ht, hz⟩
    simpa [z₁, z₂] using Complex.integral_rectBoundary hcont_t
  have hparam_cont : ∀ (c d : ℝ) (hc : c ≤ d) (γ : ℝ → ℂ), Continuous γ →
      (∀ u ∈ Icc c d, γ u ∈ frontier (Complex.Rectangle z₁ z₂)) →
      ContinuousOn (fun t : ℝ ↦ ∫ u in c..d, logDeriv (F t) (γ u)) (Icc a b) := by
    intro c d hc γ hγ hγ_fr
    let G : (Icc a b) → ℝ → ℂ := fun t u ↦ logDeriv (F t.1) (γ (Set.projIcc c d hc u))
    have hG_cont : Continuous (Function.uncurry G) := by
      have hmap : Continuous (fun p : (Icc a b) × ℝ ↦ (p.1.1, γ (Set.projIcc c d hc p.2))) :=
        (continuous_subtype_val.comp continuous_fst).prodMk
          (hγ.comp (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
      have hmaps : ∀ p : (Icc a b) × ℝ,
          (p.1.1, γ (Set.projIcc c d hc p.2)) ∈ Icc a b ×ˢ frontier (Complex.Rectangle z₁ z₂) :=
        fun p ↦ ⟨p.1.2, hγ_fr _ (Set.projIcc c d hc p.2).2⟩
      exact hlog_cont.comp_continuous hmap hmaps
    have hsub_cont : Continuous (fun t : Icc a b ↦ ∫ u in c..d, G t u) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_cont c d
    have hsub_eq : (Icc a b).domRestrict (fun t : ℝ ↦ ∫ u in c..d, logDeriv (F t) (γ u)) =
        fun t : Icc a b ↦ ∫ u in c..d, G t u := by
      ext t
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hc] at hu
      simp [G, Set.projIcc_of_mem hc hu]
    rw [continuousOn_iff_continuous_domRestrict, hsub_eq]
    exact hsub_cont
  have hbot : ContinuousOn
      (fun t : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..R, logDeriv (F t) ((x : ℂ) + (-R : ℝ) * Complex.I))
      (Icc a b) :=
    hparam_cont 0 R hR.le (fun x : ℝ ↦ (x : ℂ) + (-R : ℝ) * Complex.I) (by fun_prop) fun x hx ↦ by
      rw [Complex.frontier_rectangle, uIcc_of_le hre, uIcc_of_le him]
      exact Or.inl ⟨by simpa [z₁, z₂] using hx, Or.inl (by simp [z₁])⟩
  have htop : ContinuousOn
      (fun t : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..R, logDeriv (F t) ((x : ℂ) + (R : ℝ) * Complex.I))
      (Icc a b) :=
    hparam_cont 0 R hR.le (fun x : ℝ ↦ (x : ℂ) + (R : ℝ) * Complex.I) (by fun_prop) fun x hx ↦ by
      rw [Complex.frontier_rectangle, uIcc_of_le hre, uIcc_of_le him]
      exact Or.inl ⟨by simpa [z₁, z₂] using hx, Or.inr (by simp [z₂])⟩
  have hright : ContinuousOn
      (fun t : ℝ ↦ ∫ y : ℝ in (-R : ℝ)..R, logDeriv (F t) ((R : ℂ) + (y : ℂ) * Complex.I))
      (Icc a b) :=
    hparam_cont (-R) R (by linarith) (fun y : ℝ ↦ (R : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
      fun y hy ↦ by
        rw [Complex.frontier_rectangle, uIcc_of_le hre, uIcc_of_le him]
        exact Or.inr ⟨Or.inr (by simp [z₂]), by simpa [z₁, z₂] using hy⟩
  have hleft : ContinuousOn
      (fun t : ℝ ↦ ∫ y : ℝ in (-R : ℝ)..R, logDeriv (F t) ((0 : ℂ) + (y : ℂ) * Complex.I))
      (Icc a b) :=
    hparam_cont (-R) R (by linarith) (fun y : ℝ ↦ (0 : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
      fun y hy ↦ by
        rw [Complex.frontier_rectangle, uIcc_of_le hre, uIcc_of_le him]
        exact Or.inr ⟨Or.inl (by simp [z₁]), by simpa [z₁, z₂] using hy⟩
  have hcomb : ContinuousOn
      (fun t : ℝ ↦
        (∫ x : ℝ in (0 : ℝ)..R, logDeriv (F t) ((x : ℂ) + (-R : ℝ) * Complex.I)) -
        (∫ x : ℝ in (0 : ℝ)..R, logDeriv (F t) ((x : ℂ) + (R : ℝ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (-R : ℝ)..R, logDeriv (F t) ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-R : ℝ)..R, logDeriv (F t) ((0 : ℂ) + (y : ℂ) * Complex.I)))
      (Icc a b) :=
    ((hbot.sub htop).add (hright.const_smul Complex.I)).sub (hleft.const_smul Complex.I)
  exact (hcomb.congr hrewrite).const_mul _

/-- **General Ruan–Wei invariance of the open right-half-plane zero count.**
Let `F : ℝ → ℂ → ℂ` be a parameter family of entire functions on `[a, b]` that is jointly
continuous in `(t, z)` together with its `z`-derivative, has a uniform right-half-plane root
radius bound `R > 0`, and never vanishes on the imaginary axis for `t ∈ [a, b]`. Then
`rhpZeroCount (F t) = rhpZeroCount (F a)` for every `t ∈ [a, b]`. -/
theorem rhpZeroCount_eq_of_no_imag_zeros {F : ℝ → ℂ → ℂ} {a b R : ℝ}
    (hR : 0 < R) (hF_diff : ∀ t ∈ Icc a b, Differentiable ℂ (F t))
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Set.univ))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℂ ↦ deriv (F p.1) p.2) (Icc a b ×ˢ Set.univ))
    (hbound : ∀ t ∈ Icc a b, ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → F t z ≠ 0)
    (himag : ∀ t ∈ Icc a b, ∀ ω : ℝ, F t (Complex.I * (ω : ℂ)) ≠ 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    rhpZeroCount (F t) = rhpZeroCount (F a) := by
  let z₁ : ℂ := ⟨0, -R⟩
  let z₂ : ℂ := ⟨R, R⟩
  have hfr_ne : ∀ s ∈ Icc a b, ∀ w ∈ frontier (Complex.Rectangle z₁ z₂), F s w ≠ 0 :=
    fun s hs ↦ ne_zero_on_frontier_rhpRect hR (hbound s hs) (himag s hs)
  have hcont_int := continuousOn_rectBoundary_integral hR hF_cont hF'_cont hfr_ne
  have heq_on : EqOn (fun s : ℝ ↦ (rhpZeroCount (F s) : ℂ))
      (fun s : ℝ ↦
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ u in (0 : ℝ)..4,
            deriv (Complex.rectBoundary z₁ z₂) u •
              logDeriv (F s) (Complex.rectBoundary z₁ z₂ u))
      (Icc a b) :=
    fun s hs ↦ rhpZeroCount_eq_rectBoundary_integral hR (hF_diff s hs) (hbound s hs) (himag s hs)
  have hcont_count_R : ContinuousOn (fun s : ℝ ↦ (rhpZeroCount (F s) : ℝ)) (Icc a b) := by
    have : (fun s : ℝ ↦ (rhpZeroCount (F s) : ℝ)) =
        Complex.re ∘ fun s : ℝ ↦ (rhpZeroCount (F s) : ℂ) := by ext s; simp
    exact this ▸ Complex.continuous_re.comp_continuousOn (hcont_int.congr heq_on)
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hcont_nat : ContinuousOn (fun s : ℝ ↦ rhpZeroCount (F s)) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_discrete_rng]
    intro n
    have hpre : ((Icc a b).domRestrict (fun s : ℝ ↦ rhpZeroCount (F s))) ⁻¹' {n} =
        ((Icc a b).domRestrict (fun s : ℝ ↦ (rhpZeroCount (F s) : ℝ))) ⁻¹'
          Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
      ext ⟨s, hs⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.domRestrict_apply, Set.mem_Ioo]
      refine ⟨fun h ↦ by rw [h]; constructor <;> linarith, fun ⟨h1, h2⟩ ↦ ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((rhpZeroCount (F s) : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
        linarith
      · have : (n : ℝ) + 1 ≤ ((rhpZeroCount (F s) : ℕ) : ℝ) := by exact_mod_cast hgt
        linarith
    rw [hpre]
    exact isOpen_Ioo.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_count_R)
  exact isPreconnected_Icc.constant hcont_nat ht ha

/-- **Stability preservation along a parameter family without imaginary-axis crossings.**
Under the hypotheses of `rhpZeroCount_eq_of_no_imag_zeros`, if all zeros of `F a` lie in
the open left half-plane (`z.re < 0`), then all zeros of `F t` lie in the open left half-plane
for every `t ∈ [a, b]`. -/
theorem forall_re_neg_of_no_imag_zeros {F : ℝ → ℂ → ℂ} {a b R : ℝ}
    (hR : 0 < R) (hF_diff : ∀ t ∈ Icc a b, Differentiable ℂ (F t))
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Set.univ))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℂ ↦ deriv (F p.1) p.2) (Icc a b ×ˢ Set.univ))
    (hbound : ∀ t ∈ Icc a b, ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → F t z ≠ 0)
    (himag : ∀ t ∈ Icc a b, ∀ ω : ℝ, F t (Complex.I * (ω : ℂ)) ≠ 0)
    (hinit : ∀ z : ℂ, F a z = 0 → z.re < 0)
    {t : ℝ} (ht : t ∈ Icc a b) {z : ℂ} (hz : F t z = 0) :
    z.re < 0 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hcount_a : rhpZeroCount (F a) = 0 :=
    (rhpZeroCount_eq_zero_iff hR (hF_diff a ha) (hbound a ha)).mpr fun w hw hFw ↦
      not_lt_of_ge hw.le (hinit w hFw)
  have hcount_t : rhpZeroCount (F t) = 0 := by
    rw [rhpZeroCount_eq_of_no_imag_zeros hR hF_diff hF_cont hF'_cont hbound himag ht, hcount_a]
  have hno_pos : ∀ w : ℂ, 0 < w.re → F t w ≠ 0 :=
    (rhpZeroCount_eq_zero_iff hR (hF_diff t ht) (hbound t ht)).mp hcount_t
  rcases lt_trichotomy z.re 0 with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hz_eq : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [heq]
    exact himag t ht z.im (hz_eq ▸ hz)
  · exact absurd hz (hno_pos z hgt)

/-! ### Part 3: Concrete Non-Vacuity Witnesses -/

/-- **Zero-delay 2 × 2 spectral witness:** at `τ = 0`, the characteristic quasipolynomial of the
coupled system `A₀ = !![-2, 1; 0, -3]`, `A = ![!![-1, 0; 2, -1]]` has exact eigenvalues `-2` and
`-5`, all lying in `{z | z.re ≤ -2}`. -/
theorem delayCharacteristicQuasipolynomial_zeroDelay_witness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 0, -3]
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := ![!![-1, 0; 2, -1]]
    delayCharacteristicQuasipolynomial A₀ A 0 (-2) = 0 ∧
      delayCharacteristicQuasipolynomial A₀ A 0 (-5) = 0 ∧
      ∀ z : ℂ, delayCharacteristicQuasipolynomial A₀ A 0 z = 0 → z.re ≤ -2 := by
  intro A₀ A
  have hdet : ∀ z : ℂ,
      delayCharacteristicQuasipolynomial A₀ A 0 z = (z + 2) * (z + 5) := by
    intro z
    rw [delayCharacteristicQuasipolynomial_zero_delay, Matrix.det_fin_two]
    simp [A₀, A]
    ring
  refine ⟨by rw [hdet]; ring, by rw [hdet]; ring, fun z hz ↦ ?_⟩
  rw [hdet] at hz
  rcases mul_eq_zero.mp hz with h1 | h2
  · have hz2 : z = -2 := eq_neg_of_add_eq_zero_left h1
    rw [hz2]; norm_num
  · have hz5 : z = -5 := eq_neg_of_add_eq_zero_left h2
    rw [hz5]; norm_num

/-- **Hurwitz 2 × 2 positive-delay witness:** the coupled positive-delay system
`A₀ = !![-5, 1; 0, -5]`, `A = ![!![-1, 0; 1, -1]]`, `τ = ![1]` satisfies the explicit spectral gap
`z.re < -1 / 2` for every characteristic root and has `rhpZeroCount = 0`. -/
theorem delayCharacteristicQuasipolynomial_hurwitz_witness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![-5, 1; 0, -5]
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := ![!![-1, 0; 1, -1]]
    let τ : Fin 1 → ℝ := ![1]
    (∀ k, 0 < τ k) ∧
      (∀ z : ℂ, delayCharacteristicQuasipolynomial A₀ A τ z = 0 → z.re < -(1 / 2 : ℝ)) ∧
      rhpZeroCount (delayCharacteristicQuasipolynomial A₀ A τ) = 0 := by
  intro A₀ A τ
  have hτ_pos : ∀ k, 0 < τ k := fun k ↦ by fin_cases k; simp [τ]
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hne : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re →
      delayCharacteristicQuasipolynomial A₀ A τ z ≠ 0 := by
    intro z hzre
    rw [delayCharacteristicQuasipolynomial_apply]
    set B : Matrix (Fin 2) (Fin 2) ℂ :=
      z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₀.map Complex.ofReal -
        ∑ k : Fin 1, Complex.exp (-z * (τ k : ℂ)) • (A k).map Complex.ofReal
    have hexp_norm : ‖Complex.exp (-z)‖ < 2 := by
      rw [Complex.norm_exp, Complex.neg_re]
      exact (Real.exp_le_exp.mpr (by linarith)).trans_lt hexp_half
    have hdiag_norm : 5 / 2 < ‖z + 5 + Complex.exp (-z)‖ := by
      have hre : 9 / 2 ≤ (z + 5 : ℂ).re := by simp; linarith
      have hz5 : 9 / 2 ≤ ‖z + 5‖ := hre.trans (Complex.re_le_norm (z + 5))
      have htri := norm_sub_norm_le (z + 5) (-Complex.exp (-z))
      rw [sub_neg_eq_add, norm_neg] at htri
      linarith
    refine det_ne_zero_of_sum_row_lt_diag fun i ↦ ?_
    fin_cases i <;> dsimp
    · have h00 : B 0 0 = z + 5 + Complex.exp (-z) := by
        simp [B, A₀, A, τ]
      have h01 : B 0 1 = -1 := by
        simp [B, A₀, A, τ]
      rw [show (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} by decide,
        Finset.sum_singleton, h00, h01, norm_neg, norm_one]
      linarith
    · have h10 : B 1 0 = -Complex.exp (-z) := by
        simp [B, A₀, A, τ]
      have h11 : B 1 1 = z + 5 + Complex.exp (-z) := by
        simp [B, A₀, A, τ]
      rw [show (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} by decide,
        Finset.sum_singleton, h10, h11, norm_neg]
      linarith
  have hgap : ∀ z : ℂ, delayCharacteristicQuasipolynomial A₀ A τ z = 0 → z.re < -(1 / 2 : ℝ) := by
    intro z hz
    by_contra hnot
    push Not at hnot
    exact hne z hnot hz
  refine ⟨hτ_pos, hgap, ?_⟩
  obtain ⟨R, hR, hbound⟩ := exists_norm_lt_of_delayCharacteristicQuasipolynomial_eq_zero
    A₀ A (fun k ↦ (hτ_pos k).le) (by norm_num : (0 : ℝ) ≤ 0)
  refine (rhpZeroCount_eq_zero_iff hR
    (differentiable_delayCharacteristicQuasipolynomial A₀ A τ)
    (fun z hzre hznorm hzero ↦ absurd (hbound z (by simpa using hzre) hzero) hznorm.not_gt)).mpr ?_
  intro z hzre hzero
  linarith [hgap z hzero]

end

end Analysis.DelayKrasovskiiLienard
