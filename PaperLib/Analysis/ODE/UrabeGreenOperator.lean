/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.ODE.DysonSeries

import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Urabe's Periodic Green Operator and Strict Frobenius Propagation Bounds

This module develops the linear periodic Green's operator and Frobenius propagation estimates
underlying Urabe's a posteriori existence and error-bound method for periodic ordinary differential
equations:

1. **Euclidean matrix-vector action and Frobenius norm bounds**: `ODE.euclidMulVec` and
   `ODE.euclidCLM` transport matrix multiplication to `EuclideanSpace ℝ n`, with operator and
   Frobenius norm bounds (`ODE.norm_euclidMulVec_le_matrixFrobeniusNorm`,
   `ODE.opNorm_euclidCLM_le_matrixFrobeniusNorm`) and Urabe's strict multidimensional inequality
   `ODE.norm_euclidMulVec_lt_matrixFrobeniusNorm` (`‖B x‖ < ‖B‖_F ‖x‖` when `IsUnit B`,
   `2 ≤ Fintype.card n`, and `x ≠ 0`).
2. **Periodic Green's kernel**: `ODE.urabeGreenKernel` constructs the piecewise continuous periodic
   Green's matrix `H(t, s)` from the fundamental matrix `TauCeti.dysonSeriesLeft A` when
   `1 - TauCeti.dysonSeriesLeft A T` is invertible, proving the diagonal jump identity, boundary
   and shift periodicity, and everywhere invertibility (`ODE.isUnit_urabeGreenKernel`).
3. **Periodic resolvent**: `ODE.urabePeriodicInit` and `ODE.urabePeriodicSol` construct the
   unique `C¹` `T`-periodic solution of `u'(t) = A(t) u(t) + g(t)`, together with linearity in `g`,
   global differentiation and `C¹` regularity, periodicity, uniqueness, and representation by
   `∫ s in 0..T, euclidMulVec (urabeGreenKernel A T t s) (g s)` on `[0, T]`.
4. **Uniform and strict Frobenius propagation bounds**: `ODE.urabePropagationBound` defines
   Urabe's Frobenius constant `M`, proving `0 < M` for nonempty dimension and `0 < T`, the uniform
   Cauchy–Schwarz bound `ODE.norm_urabePeriodicSol_le`, and the unconditional strict bound
   `ODE.norm_urabePeriodicSol_lt` whenever `2 ≤ Fintype.card n` and `0 < B`.

## Main declarations

* `ODE.euclidMulVec`, `ODE.euclidCLM`, `ODE.hasDerivAt_euclidCLM`, `ODE.hasDerivAt_euclidMulVec`:
  Euclidean matrix-vector multiplication and continuous linear operator bridge.
* `ODE.matrixFrobeniusSq`, `ODE.matrixFrobeniusNorm`,
  `ODE.norm_euclidMulVec_le_matrixFrobeniusNorm`, `ODE.opNorm_euclidCLM_le_matrixFrobeniusNorm`,
  `ODE.norm_euclidMulVec_lt_matrixFrobeniusNorm`: Frobenius norm and strict multidimensional
  contraction inequality.
* `ODE.urabeGreenKernel`, `ODE.isUnit_urabeGreenKernel`, `ODE.urabeGreenKernel_T_eq_zero`,
  `ODE.tendsto_urabeGreenKernel_sub_nhdsGT`: periodic Green's kernel and jump/periodicity laws.
* `ODE.urabePeriodicInit`, `ODE.urabePeriodicSol`, `ODE.hasDerivAt_urabePeriodicSol`,
  `ODE.contDiff_urabePeriodicSol`, `ODE.periodic_urabePeriodicSol`,
  `ODE.eq_urabePeriodicSol_of_periodic`, `ODE.urabePeriodicSol_eq_integral_urabeGreenKernel`:
  global periodic linear resolvent and Green integral representation.
* `ODE.urabePropagationBound`, `ODE.urabePropagationBound_pos`, `ODE.norm_urabePeriodicSol_le`,
  `ODE.norm_urabePeriodicSol_lt`: Urabe's Frobenius propagation constant and uniform/strict bounds.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set intervalIntegral Filter
open scoped Matrix Matrix.Norms.Operator Topology InnerProductSpace

namespace ODE

/-! ### Euclidean Matrix-Vector Multiplication and Frobenius Norm Bounds -/

section EuclidMulVec

/-- Euclidean matrix-vector multiplication `B x` sending `x : EuclideanSpace ℝ n` to
`EuclideanSpace ℝ m`. -/
def euclidMulVec {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ m :=
  WithLp.toLp 2 (B *ᵥ x.ofLp)

/-- Definitional unfolding of `ODE.euclidMulVec`. -/
theorem euclidMulVec_def {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    euclidMulVec B x = WithLp.toLp 2 (B *ᵥ x.ofLp) := rfl

@[simp, grind =]
theorem euclidMulVec_apply {m n : Type*} [Fintype n] (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (i : m) :
    euclidMulVec B x i = ∑ j : n, B i j * x j := rfl

@[simp]
theorem ofLp_euclidMulVec {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (euclidMulVec B x).ofLp = B *ᵥ x.ofLp := rfl

@[simp]
theorem euclidMulVec_toLp {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (v : n → ℝ) :
    euclidMulVec B (WithLp.toLp 2 v) = WithLp.toLp 2 (B *ᵥ v) := rfl

@[simp]
theorem euclidMulVec_add {m n : Type*} [Fintype n] (B : Matrix m n ℝ)
    (x y : EuclideanSpace ℝ n) :
    euclidMulVec B (x + y) = euclidMulVec B x + euclidMulVec B y :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_add B x.ofLp y.ofLp)

@[simp]
theorem add_euclidMulVec {m n : Type*} [Fintype n] (B C : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    euclidMulVec (B + C) x = euclidMulVec B x + euclidMulVec C x :=
  WithLp.ofLp_injective 2 (Matrix.add_mulVec B C x.ofLp)

@[simp]
theorem euclidMulVec_sub {m n : Type*} [Fintype n] (B : Matrix m n ℝ)
    (x y : EuclideanSpace ℝ n) :
    euclidMulVec B (x - y) = euclidMulVec B x - euclidMulVec B y :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_sub B x.ofLp y.ofLp)

@[simp]
theorem sub_euclidMulVec {m n : Type*} [Fintype n] (B C : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    euclidMulVec (B - C) x = euclidMulVec B x - euclidMulVec C x :=
  WithLp.ofLp_injective 2 (Matrix.sub_mulVec B C x.ofLp)

@[simp]
theorem euclidMulVec_neg {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    euclidMulVec B (-x) = -euclidMulVec B x := by
  ext i
  simp [mul_neg, Finset.sum_neg_distrib]

@[simp]
theorem neg_euclidMulVec {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    euclidMulVec (-B) x = -euclidMulVec B x := by
  ext i
  simp [neg_mul, Finset.sum_neg_distrib]

@[simp]
theorem euclidMulVec_smul {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ n) :
    euclidMulVec B (c • x) = c • euclidMulVec B x :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_smul B c x.ofLp)

@[simp]
theorem smul_euclidMulVec {m n : Type*} [Fintype n] (c : ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    euclidMulVec (c • B) x = c • euclidMulVec B x :=
  WithLp.ofLp_injective 2 (Matrix.smul_mulVec c B x.ofLp)

@[simp]
theorem euclidMulVec_zero {m n : Type*} [Fintype n] (B : Matrix m n ℝ) :
    euclidMulVec B 0 = 0 :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_zero B)

@[simp]
theorem zero_euclidMulVec {m n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    euclidMulVec (0 : Matrix m n ℝ) x = 0 :=
  WithLp.ofLp_injective 2 (Matrix.zero_mulVec x.ofLp)

@[simp]
theorem euclidMulVec_one {n : Type*} [Fintype n] [DecidableEq n] (x : EuclideanSpace ℝ n) :
    euclidMulVec (1 : Matrix n n ℝ) x = x :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec x.ofLp)

@[simp]
theorem euclidMulVec_mul {l m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix l m ℝ) (C : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    euclidMulVec (B * C) x = euclidMulVec B (euclidMulVec C x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp B C).symm

/-- An invertible square matrix acts injectively on `EuclideanSpace ℝ n`. -/
theorem euclidMulVec_injective_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : IsUnit B) :
    Function.Injective (euclidMulVec B) := by
  intro x y hxy
  have hinv : (↑hB.unit⁻¹ : Matrix n n ℝ) * B = 1 := by
    calc (↑hB.unit⁻¹ : Matrix n n ℝ) * B
        = ↑hB.unit⁻¹ * ↑hB.unit := by rw [hB.unit_spec]
      _ = 1 := Units.inv_mul hB.unit
  have hmul := congrArg (euclidMulVec (↑hB.unit⁻¹ : Matrix n n ℝ)) hxy
  simp only [← euclidMulVec_mul, hinv, euclidMulVec_one] at hmul
  exact hmul

/-- An invertible square matrix maps every nonzero vector in `EuclideanSpace ℝ n` to a nonzero
vector. -/
theorem euclidMulVec_ne_zero_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : IsUnit B) {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    euclidMulVec B x ≠ 0 := by
  intro h0
  exact hx ((euclidMulVec_injective_of_isUnit hB) (h0.trans (euclidMulVec_zero B).symm))

end EuclidMulVec

section Frobenius

/-- The squared Frobenius norm `∑ i, ∑ j, (B i j) ^ 2` of a real matrix `B : Matrix m n ℝ`. -/
def matrixFrobeniusSq {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (B i j) ^ 2

/-- Definitional unfolding of `ODE.matrixFrobeniusSq`. -/
theorem matrixFrobeniusSq_def {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    matrixFrobeniusSq B = ∑ i : m, ∑ j : n, (B i j) ^ 2 := rfl

/-- `ODE.matrixFrobeniusSq` is everywhere nonnegative. -/
theorem matrixFrobeniusSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    0 ≤ matrixFrobeniusSq B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem matrixFrobeniusSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    matrixFrobeniusSq (0 : Matrix m n ℝ) = 0 := by
  simp [matrixFrobeniusSq_def]

@[simp]
theorem matrixFrobeniusSq_neg {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    matrixFrobeniusSq (-B) = matrixFrobeniusSq B := by
  simp [matrixFrobeniusSq_def]

/-- Scaling behavior of `ODE.matrixFrobeniusSq`. -/
theorem matrixFrobeniusSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (B : Matrix m n ℝ) :
    matrixFrobeniusSq (c • B) = c ^ 2 * matrixFrobeniusSq B := by
  simp only [matrixFrobeniusSq_def, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- `ODE.matrixFrobeniusSq B = 0` holds if and only if `B = 0`. -/
@[simp]
theorem matrixFrobeniusSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    matrixFrobeniusSq B = 0 ↔ B = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ matrixFrobeniusSq_zero⟩
  ext i j
  have hi : ∑ j' : n, (B i j') ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h i
      (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j
    (Finset.mem_univ j))

/-- The Frobenius norm `√(∑ i, ∑ j, (B i j) ^ 2)` of a real matrix `B : Matrix m n ℝ`. -/
def matrixFrobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) : ℝ :=
  Real.sqrt (matrixFrobeniusSq B)

/-- Definitional unfolding of `ODE.matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    matrixFrobeniusNorm B = Real.sqrt (matrixFrobeniusSq B) := rfl

/-- `ODE.matrixFrobeniusNorm` is everywhere nonnegative. -/
theorem matrixFrobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    0 ≤ matrixFrobeniusNorm B :=
  Real.sqrt_nonneg _

/-- Squaring `ODE.matrixFrobeniusNorm` recovers `ODE.matrixFrobeniusSq`. -/
theorem sq_matrixFrobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    matrixFrobeniusNorm B ^ 2 = matrixFrobeniusSq B :=
  Real.sq_sqrt (matrixFrobeniusSq_nonneg B)

@[simp]
theorem matrixFrobeniusNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    matrixFrobeniusNorm (0 : Matrix m n ℝ) = 0 := by
  simp [matrixFrobeniusNorm_def]

@[simp]
theorem matrixFrobeniusNorm_neg {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    matrixFrobeniusNorm (-B) = matrixFrobeniusNorm B := by
  simp [matrixFrobeniusNorm_def]

/-- Positive homogeneity of `ODE.matrixFrobeniusNorm` under real scalar multiplication. -/
theorem matrixFrobeniusNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (B : Matrix m n ℝ) :
    matrixFrobeniusNorm (c • B) = |c| * matrixFrobeniusNorm B := by
  rw [matrixFrobeniusNorm_def, matrixFrobeniusSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, matrixFrobeniusNorm_def]

/-- `ODE.matrixFrobeniusNorm B = 0` holds if and only if `B = 0`. -/
@[simp]
theorem matrixFrobeniusNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    matrixFrobeniusNorm B = 0 ↔ B = 0 := by
  rw [matrixFrobeniusNorm_def, Real.sqrt_eq_zero (matrixFrobeniusSq_nonneg B),
    matrixFrobeniusSq_eq_zero_iff]

/-- `0 < ODE.matrixFrobeniusNorm B` holds if and only if `B ≠ 0`. -/
theorem matrixFrobeniusNorm_pos_iff {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    0 < matrixFrobeniusNorm B ↔ B ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (matrixFrobeniusNorm_nonneg B), ne_comm, not_iff_not,
    matrixFrobeniusNorm_eq_zero_iff]

/-- Every invertible square matrix on a nonempty index set has strictly positive Frobenius norm. -/
theorem matrixFrobeniusNorm_pos_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : IsUnit B) :
    0 < matrixFrobeniusNorm B := by
  refine (matrixFrobeniusNorm_pos_iff B).2 fun h0 ↦ ?_
  have h1 : B * (↑hB.unit⁻¹ : Matrix n n ℝ) = 1 := by
    simpa [hB.unit_spec] using Units.mul_inv hB.unit
  have hzero : (0 : Matrix n n ℝ) * (↑hB.unit⁻¹ : Matrix n n ℝ) = 1 :=
    (congrArg (fun M : Matrix n n ℝ ↦ M * (↑hB.unit⁻¹ : Matrix n n ℝ)) h0.symm).trans h1
  rw [Matrix.zero_mul] at hzero
  let i₀ : n := Classical.arbitrary n
  have h11 := congrFun (congrFun hzero i₀) i₀
  simp at h11

/-- Every invertible square matrix on a nonempty index set has strictly positive squared
Frobenius norm. -/
theorem matrixFrobeniusSq_pos_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : IsUnit B) :
    0 < matrixFrobeniusSq B := by
  rw [← sq_matrixFrobeniusNorm]
  exact sq_pos_of_pos (matrixFrobeniusNorm_pos_of_isUnit hB)

/-- Continuity of `ODE.matrixFrobeniusSq` under the operator matrix norm. -/
theorem continuous_matrixFrobeniusSq {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (matrixFrobeniusSq : Matrix m n ℝ → ℝ) := by
  have hentry (i : m) (j : n) : Continuous (fun B : Matrix m n ℝ ↦ B i j) := by
    refine continuous_iff_continuousAt.2 fun B₀ ↦ Metric.continuousAt_iff.2 fun ε hε ↦
      ⟨ε, hε, fun {B} hB ↦ ?_⟩
    rw [dist_eq_norm] at hB
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    exact (by simpa [Matrix.sub_apply] using
      Matrix.norm_apply_le_linfty_opNorm (B - B₀) i j : ‖B i j - B₀ i j‖ ≤ ‖B - B₀‖).trans_lt hB
  have hcont_sum :
      ∀ (s : Finset m), Continuous fun B : Matrix m n ℝ ↦ ∑ i ∈ s, ∑ j : n, (B i j) ^ 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hrow : Continuous fun B : Matrix m n ℝ ↦ ∑ j : n, (B i j) ^ 2 := by
        have hterm :
            ∀ (t : Finset n), Continuous fun B : Matrix m n ℝ ↦ ∑ j ∈ t, (B i j) ^ 2 := by
          intro t
          induction t using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert j t hj iht =>
            simp_rw [Finset.sum_insert hj]
            exact ((hentry i j).pow 2).add iht
        exact hterm Finset.univ
      exact hrow.add ih
  exact hcont_sum Finset.univ

/-- Continuity of `ODE.matrixFrobeniusNorm` under the operator matrix norm. -/
theorem continuous_matrixFrobeniusNorm {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (matrixFrobeniusNorm : Matrix m n ℝ → ℝ) :=
  continuous_matrixFrobeniusSq.sqrt

/-- **Cauchy–Schwarz Frobenius bound for Euclidean matrix-vector multiplication:**
`‖euclidMulVec B x‖ ≤ matrixFrobeniusNorm B * ‖x‖`. -/
theorem norm_euclidMulVec_le_matrixFrobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖euclidMulVec B x‖ ≤ matrixFrobeniusNorm B * ‖x‖ := by
  have hsq : ‖euclidMulVec B x‖ ^ 2 ≤ (matrixFrobeniusNorm B * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, sq_matrixFrobeniusNorm,
      matrixFrobeniusSq_def, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [euclidMulVec_apply] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ B i j) (fun j ↦ x j)
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (matrixFrobeniusNorm_nonneg B)
    (norm_nonneg x)) hsq

/-- **Strict multidimensional Frobenius bound:** if `B : Matrix n n ℝ` is invertible,
`2 ≤ Fintype.card n`, and `x ≠ 0`, then `‖euclidMulVec B x‖ < matrixFrobeniusNorm B * ‖x‖`. -/
theorem norm_euclidMulVec_lt_matrixFrobeniusNorm {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : IsUnit B) (hn : 2 ≤ Fintype.card n) {x : EuclideanSpace ℝ n}
    (hx : x ≠ 0) :
    ‖euclidMulVec B x‖ < matrixFrobeniusNorm B * ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  let u₁ : EuclideanSpace ℝ n := (‖x‖)⁻¹ • x
  have hu₁_norm : ‖u₁‖ = 1 := by simp [u₁, norm_smul, hx_pos.ne']
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by simp [h] at hu₁_norm
  let K : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ {u₁}
  have hdim : Module.finrank ℝ K + Module.finrank ℝ Kᗮ = Module.finrank ℝ (EuclideanSpace ℝ n) :=
    K.finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu₁_ne, finrank_euclideanSpace] at hdim
  have hKorth_ne : Kᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot, add_zero] at hdim
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKorth_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  let u₂ : EuclideanSpace ℝ n := (‖v‖)⁻¹ • v
  have hu₂_norm : ‖u₂‖ = 1 := by simp [u₂, norm_smul, hv_pos.ne']
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by simp [h] at hu₂_norm
  have h12 : ⟪u₁, u₂⟫_ℝ = 0 := by
    have hv_orth : ⟪u₁, v⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right (u := u₁) (v := v)).1 hv_mem
    simp [u₂, inner_smul_right, hv_orth]
  have hbessel_row (i : n) :
      euclidMulVec B u₁ i ^ 2 + euclidMulVec B u₂ i ^ 2 ≤ ∑ j : n, B i j ^ 2 := by
    let r : EuclideanSpace ℝ n := WithLp.toLp 2 (B i)
    have hr1 : ⟪r, u₁⟫_ℝ = euclidMulVec B u₁ i := by simp [r, PiLp.inner_apply, mul_comm]
    have hr2 : ⟪r, u₂⟫_ℝ = euclidMulVec B u₂ i := by simp [r, PiLp.inner_apply, mul_comm]
    have hr_sq : ‖r‖ ^ 2 = ∑ j : n, B i j ^ 2 := by simp [r, EuclideanSpace.real_norm_sq_eq]
    have hnonneg : 0 ≤ ‖r - ⟪r, u₁⟫_ℝ • u₁ - ⟪r, u₂⟫_ℝ • u₂‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at hnonneg
    have h11 : ⟪u₁, u₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁_norm]; norm_num
    have h22 : ⟪u₂, u₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂_norm]; norm_num
    have h21 : ⟪u₂, u₁⟫_ℝ = 0 := by rw [real_inner_comm, h12]
    have hexp :
        ⟪r - ⟪r, u₁⟫_ℝ • u₁ - ⟪r, u₂⟫_ℝ • u₂, r - ⟪r, u₁⟫_ℝ • u₁ - ⟪r, u₂⟫_ℝ • u₂⟫_ℝ =
          ‖r‖ ^ 2 - ⟪r, u₁⟫_ℝ ^ 2 - ⟪r, u₂⟫_ℝ ^ 2 := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, h11, h22, h12, h21, real_inner_comm u₁ r,
        real_inner_comm u₂ r]
      ring
    rw [← hr1, ← hr2, ← hr_sq]
    linarith
  have hbessel : ‖euclidMulVec B u₁‖ ^ 2 + ‖euclidMulVec B u₂‖ ^ 2 ≤ matrixFrobeniusSq B := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib,
      matrixFrobeniusSq_def]
    exact Finset.sum_le_sum fun i _ ↦ hbessel_row i
  have hBu₂_pos : 0 < ‖euclidMulVec B u₂‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (euclidMulVec_ne_zero_of_isUnit hB hu₂_ne))
  have hBu₁_lt : ‖euclidMulVec B u₁‖ ^ 2 < matrixFrobeniusSq B := by linarith
  have hx_eq : x = ‖x‖ • u₁ := by simp [u₁, smul_smul, mul_inv_cancel₀ hx_pos.ne']
  have hlt_sq : ‖euclidMulVec B x‖ ^ 2 < (matrixFrobeniusNorm B * ‖x‖) ^ 2 := by
    conv_lhs => rw [hx_eq, euclidMulVec_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos]
    rw [mul_pow, mul_pow, sq_matrixFrobeniusNorm]
    nlinarith [sq_pos_of_pos hx_pos]
  exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (matrixFrobeniusNorm_nonneg B) hx_pos.le) hlt_sq

/-- Continuous linear map `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m` induced by a matrix
`B : Matrix m n ℝ`. -/
def euclidCLM {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.mkContinuous
    { toFun := euclidMulVec B
      map_add' := euclidMulVec_add B
      map_smul' := fun c x ↦ euclidMulVec_smul B c x }
    (matrixFrobeniusNorm B)
    (norm_euclidMulVec_le_matrixFrobeniusNorm B)

/-- Definitional unfolding of `ODE.euclidCLM`. -/
theorem euclidCLM_def {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    euclidCLM B =
      LinearMap.mkContinuous
        { toFun := euclidMulVec B
          map_add' := euclidMulVec_add B
          map_smul' := fun c x ↦ euclidMulVec_smul B c x }
        (matrixFrobeniusNorm B)
        (norm_euclidMulVec_le_matrixFrobeniusNorm B) := rfl

@[simp, grind =]
theorem euclidCLM_apply {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    euclidCLM B x = euclidMulVec B x := rfl

@[simp]
theorem euclidCLM_zero {m n : Type*} [Fintype m] [Fintype n] :
    euclidCLM (0 : Matrix m n ℝ) = 0 := by ext x; simp

@[simp]
theorem euclidCLM_one {n : Type*} [Fintype n] [DecidableEq n] :
    euclidCLM (1 : Matrix n n ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) := by
  ext x; simp

@[simp]
theorem euclidCLM_add {m n : Type*} [Fintype m] [Fintype n] (B C : Matrix m n ℝ) :
    euclidCLM (B + C) = euclidCLM B + euclidCLM C := by ext x; simp

@[simp]
theorem euclidCLM_sub {m n : Type*} [Fintype m] [Fintype n] (B C : Matrix m n ℝ) :
    euclidCLM (B - C) = euclidCLM B - euclidCLM C := by ext x; simp

@[simp]
theorem euclidCLM_neg {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    euclidCLM (-B) = -euclidCLM B := by ext x; simp

@[simp]
theorem euclidCLM_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (B : Matrix m n ℝ) :
    euclidCLM (c • B) = c • euclidCLM B := by ext x; simp

@[simp]
theorem euclidCLM_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (B : Matrix l m ℝ) (C : Matrix m n ℝ) :
    euclidCLM (B * C) = (euclidCLM B).comp (euclidCLM C) := by ext x; simp

/-- The Euclidean operator norm of `ODE.euclidCLM B` is bounded by `ODE.matrixFrobeniusNorm B`. -/
theorem opNorm_euclidCLM_le_matrixFrobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    ‖euclidCLM B‖ ≤ matrixFrobeniusNorm B :=
  ContinuousLinearMap.opNorm_le_bound _ (matrixFrobeniusNorm_nonneg B)
    (norm_euclidMulVec_le_matrixFrobeniusNorm B)

private theorem matrixFrobeniusNorm_le_sqrt_card_mul_opNorm {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    matrixFrobeniusNorm B ≤ Real.sqrt (Fintype.card m * Fintype.card n) * ‖B‖ := by
  have hsq : matrixFrobeniusSq B ≤ (Real.sqrt (Fintype.card m * Fintype.card n) * ‖B‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), matrixFrobeniusSq_def]
    calc ∑ _i : m, ∑ _j : n, B _i _j ^ 2
        ≤ ∑ _i : m, ∑ _j : n, ‖B‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            simpa [Real.norm_eq_abs, sq_abs] using
              sq_le_sq.2 (by simpa [Real.norm_eq_abs] using
                Matrix.norm_apply_le_linfty_opNorm B i j)
      _ = (Fintype.card m * Fintype.card n : ℝ) * ‖B‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [matrixFrobeniusNorm_def]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private def euclidCLMLinear {m n : Type*} [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) :=
  LinearMap.mkContinuous
    { toFun := euclidCLM
      map_add' := euclidCLM_add
      map_smul' := fun c B ↦ euclidCLM_smul c B }
    (Real.sqrt (Fintype.card m * Fintype.card n))
    (fun B ↦ (opNorm_euclidCLM_le_matrixFrobeniusNorm B).trans
      (matrixFrobeniusNorm_le_sqrt_card_mul_opNorm B))

/-- Continuity of `B ↦ euclidCLM B` under the operator matrix norm. -/
theorem continuous_euclidCLM {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (euclidCLM : Matrix m n ℝ → EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) :=
  euclidCLMLinear.continuous

/-- Derivative product rule for `t ↦ euclidCLM (B t)` under the operator matrix norm. -/
theorem hasDerivAt_euclidCLM {m n : Type*} [Fintype m] [Fintype n]
    {B : ℝ → Matrix m n ℝ} {B' : Matrix m n ℝ} {t : ℝ} (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ euclidCLM (B s)) (euclidCLM B') t := by
  change HasDerivAt (euclidCLMLinear ∘ B) (euclidCLMLinear B') t
  exact euclidCLMLinear.hasFDerivAt.comp_hasDerivAt t hB

/-- Continuity of `t ↦ euclidMulVec (B t) (x t)` for continuous paths `B` and `x`. -/
theorem continuous_euclidMulVec {α m n : Type*} [TopologicalSpace α] [Fintype n]
    {B : α → Matrix m n ℝ} {x : α → EuclideanSpace ℝ n} (hB : Continuous B) (hx : Continuous x) :
    Continuous (fun a ↦ euclidMulVec (B a) (x a)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hterm (j : n) : Continuous (fun a ↦ B a i j * x a j) :=
    ((continuous_apply j).comp ((continuous_apply i).comp hB)).mul
      ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).comp hx))
  change Continuous (fun a ↦ ∑ j : n, B a i j * x a j)
  fun_prop (disch := exact hterm)

/-- Product rule for Euclidean matrix-vector multiplication `t ↦ euclidMulVec (B t) (x t)`. -/
theorem hasDerivAt_euclidMulVec {n : Type*} [Fintype n]
    {B : ℝ → Matrix n n ℝ} {B' : Matrix n n ℝ}
    {x : ℝ → EuclideanSpace ℝ n} {x' : EuclideanSpace ℝ n} {t : ℝ}
    (hB : HasDerivAt B B' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ euclidMulVec (B s) (x s))
      (euclidMulVec B' (x t) + euclidMulVec (B t) x') t := by
  exact ((hasDerivAt_euclidCLM hB).clm_apply hx).congr_deriv (by simp)

end Frobenius

/-! ### Urabe's Periodic Green's Kernel -/

section GreenKernel

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem mul_one_sub_inv_comm {M : Matrix n n ℝ} (hM : IsUnit (1 - M)) :
    M * (1 - M)⁻¹ = (1 - M)⁻¹ * M := by
  have hL : (1 - M)⁻¹ * (1 - M) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hM)
  have hR : (1 - M) * (1 - M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hM)
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at hR
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_iff_eq_add] at hL
  calc M * (1 - M)⁻¹ = (1 + M * (1 - M)⁻¹) - 1 := (add_sub_cancel_left 1 _).symm
    _ = (1 - M)⁻¹ - 1 := by rw [← hR]
    _ = (1 + (1 - M)⁻¹ * M) - 1 := by conv_lhs => rw [hL]
    _ = (1 - M)⁻¹ * M := add_sub_cancel_left 1 _

private theorem inv_one_sub_mul_add_one {M : Matrix n n ℝ} (hM : IsUnit (1 - M)) :
    (1 - M)⁻¹ * M + 1 = (1 - M)⁻¹ := by
  have hL : (1 - M)⁻¹ * (1 - M) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hM)
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_iff_eq_add] at hL
  conv_rhs => rw [hL, add_comm]

/-- **Urabe's periodic Green's kernel** `H(t, s)` associated with a matrix path `A` and period `T`,
defined from `Φ = TauCeti.dysonSeriesLeft A` and `Φ⁻¹ = TauCeti.dysonSeries (-A)`. -/
def urabeGreenKernel (A : ℝ → Matrix n n ℝ) (T t s : ℝ) : Matrix n n ℝ :=
  if s ≤ t then
    TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ * TauCeti.dysonSeries (-A) s
  else
    TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
      TauCeti.dysonSeriesLeft A T * TauCeti.dysonSeries (-A) s

/-- Definitional unfolding of `ODE.urabeGreenKernel`. -/
theorem urabeGreenKernel_def (A : ℝ → Matrix n n ℝ) (T t s : ℝ) :
    urabeGreenKernel A T t s =
      if s ≤ t then
        TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
          TauCeti.dysonSeries (-A) s
      else
        TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
          TauCeti.dysonSeriesLeft A T * TauCeti.dysonSeries (-A) s := rfl

/-- Evaluation of `ODE.urabeGreenKernel` on the lower triangle `s ≤ t`. -/
theorem urabeGreenKernel_of_le (A : ℝ → Matrix n n ℝ) (T : ℝ) {t s : ℝ} (hst : s ≤ t) :
    urabeGreenKernel A T t s =
      TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
        TauCeti.dysonSeries (-A) s := by
  simp [urabeGreenKernel_def, hst]

/-- Evaluation of `ODE.urabeGreenKernel` on the strict upper triangle `t < s`. -/
theorem urabeGreenKernel_of_gt (A : ℝ → Matrix n n ℝ) (T : ℝ) {t s : ℝ} (hts : t < s) :
    urabeGreenKernel A T t s =
      TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
        TauCeti.dysonSeriesLeft A T * TauCeti.dysonSeries (-A) s := by
  simp [urabeGreenKernel_def, not_le_of_gt hts]

/-- Diagonal evaluation `urabeGreenKernel A T t t`. -/
theorem urabeGreenKernel_self (A : ℝ → Matrix n n ℝ) (T t : ℝ) :
    urabeGreenKernel A T t t =
      TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
        TauCeti.dysonSeries (-A) t :=
  urabeGreenKernel_of_le A T le_rfl

/-- Algebraic jump identity between the lower and upper branches of `ODE.urabeGreenKernel` at
coinciding arguments `(t, t)`. -/
theorem urabeGreenKernel_sub_branch {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) (t : ℝ) :
    urabeGreenKernel A T t t -
        TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
          TauCeti.dysonSeriesLeft A T * TauCeti.dysonSeries (-A) t = 1 := by
  rw [urabeGreenKernel_self]
  have hC : (1 - TauCeti.dysonSeriesLeft A T)⁻¹ * (1 - TauCeti.dysonSeriesLeft A T) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hI)
  calc TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
          TauCeti.dysonSeries (-A) t -
        TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
          TauCeti.dysonSeriesLeft A T * TauCeti.dysonSeries (-A) t
      = TauCeti.dysonSeriesLeft A t *
          ((1 - TauCeti.dysonSeriesLeft A T)⁻¹ * (1 - TauCeti.dysonSeriesLeft A T)) *
          TauCeti.dysonSeries (-A) t := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeries (-A) t := by rw [hC, Matrix.mul_one]
    _ = 1 := TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t

/-- Left-hand limit of `s ↦ urabeGreenKernel A T t s` as `s → t⁻`. -/
theorem tendsto_urabeGreenKernel_nhdsLT {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (T t : ℝ) :
    Tendsto (fun s ↦ urabeGreenKernel A T t s) (𝓝[<] t) (𝓝 (urabeGreenKernel A T t t)) := by
  rw [urabeGreenKernel_self]
  have hcont : Continuous fun s ↦
      TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
        TauCeti.dysonSeries (-A) s :=
    continuous_const.mul (TauCeti.continuous_dysonSeries hA.neg)
  refine (hcont.tendsto t).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
  exact (urabeGreenKernel_of_le A T hs.le).symm

/-- Right-hand limit of `s ↦ urabeGreenKernel A T t s` as `s → t⁺`, equal to
`urabeGreenKernel A T t t - 1`. -/
theorem tendsto_urabeGreenKernel_nhdsGT {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) (t : ℝ) :
    Tendsto (fun s ↦ urabeGreenKernel A T t s) (𝓝[>] t)
      (𝓝 (urabeGreenKernel A T t t - 1)) := by
  have hcont : Continuous fun s ↦
      TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
        TauCeti.dysonSeriesLeft A T * TauCeti.dysonSeries (-A) s :=
    continuous_const.mul (TauCeti.continuous_dysonSeries hA.neg)
  have hlim :
      TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
          TauCeti.dysonSeriesLeft A T * TauCeti.dysonSeries (-A) t =
        urabeGreenKernel A T t t - 1 := by
    have hsub := urabeGreenKernel_sub_branch hA hI t
    calc TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
            TauCeti.dysonSeriesLeft A T * TauCeti.dysonSeries (-A) t
        = urabeGreenKernel A T t t -
            (urabeGreenKernel A T t t -
              TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
                TauCeti.dysonSeriesLeft A T * TauCeti.dysonSeries (-A) t) := by abel
      _ = urabeGreenKernel A T t t - 1 := by rw [hsub]
  rw [← hlim]
  refine (hcont.tendsto t).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
  exact (urabeGreenKernel_of_gt A T hs).symm

/-- **Jump identity** `H(t, t⁻) - H(t, t⁺) = 1` for `ODE.urabeGreenKernel`. -/
theorem tendsto_urabeGreenKernel_sub_nhdsGT {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) (t : ℝ) :
    Tendsto (fun s ↦ urabeGreenKernel A T t t - urabeGreenKernel A T t s) (𝓝[>] t) (𝓝 1) := by
  have h := (tendsto_const_nhds (x := urabeGreenKernel A T t t)).sub
    (tendsto_urabeGreenKernel_nhdsGT hA hI t)
  simpa only [sub_sub_cancel] using h

/-- Pointwise invertibility of `ODE.urabeGreenKernel A T t s` for all `t, s : ℝ`. -/
theorem isUnit_urabeGreenKernel {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) (t s : ℝ) :
    IsUnit (urabeGreenKernel A T t s) := by
  have hinv_unit : IsUnit (1 - TauCeti.dysonSeriesLeft A T)⁻¹ := by
    refine ⟨⟨(1 - TauCeti.dysonSeriesLeft A T)⁻¹, 1 - TauCeti.dysonSeriesLeft A T, ?_, ?_⟩, rfl⟩
    · exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hI)
    · exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hI)
  have hneg_unit : IsUnit (TauCeti.dysonSeries (-A) s) :=
    ⟨⟨TauCeti.dysonSeries (-A) s, TauCeti.dysonSeriesLeft A s,
      TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hA s,
      TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA s⟩, rfl⟩
  have ht_unit := TauCeti.isUnit_dysonSeriesLeft hA t
  have hT_unit := TauCeti.isUnit_dysonSeriesLeft hA T
  rw [urabeGreenKernel_def]
  split_ifs
  · exact (ht_unit.mul hinv_unit).mul hneg_unit
  · exact ((ht_unit.mul hinv_unit).mul hT_unit).mul hneg_unit

/-- Periodic boundary matching `H(T, s) = H(0, s)` for `0 < s < T`. -/
theorem urabeGreenKernel_T_eq_zero {A : ℝ → Matrix n n ℝ} {T : ℝ}
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) {s : ℝ} (hs0 : 0 < s) (hsT : s < T) :
    urabeGreenKernel A T T s = urabeGreenKernel A T 0 s := by
  rw [urabeGreenKernel_of_le A T hsT.le, urabeGreenKernel_of_gt A T hs0,
    TauCeti.dysonSeriesLeft_zero, Matrix.one_mul, mul_one_sub_inv_comm hI]

/-- Shift invariance `H(t + T, s + T) = H(t, s)` when `A` is continuous and `T`-periodic. -/
theorem urabeGreenKernel_add_period {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    (hAper : Function.Periodic A T) (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (t s : ℝ) :
    urabeGreenKernel A T (t + T) (s + T) = urabeGreenKernel A T t s := by
  have hinv_add (r : ℝ) :
      TauCeti.dysonSeries (-A) (r + T) =
        TauCeti.dysonSeries (-A) T * TauCeti.dysonSeries (-A) r := by
    have hmul : TauCeti.dysonSeriesLeft A (r + T) *
        (TauCeti.dysonSeries (-A) T * TauCeti.dysonSeries (-A) r) = 1 := by
      rw [TauCeti.dysonSeriesLeft_add_of_periodic hA hAper r, Matrix.mul_assoc,
        ← Matrix.mul_assoc (TauCeti.dysonSeriesLeft A T),
        TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA T, Matrix.one_mul,
        TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA r]
    calc TauCeti.dysonSeries (-A) (r + T)
        = TauCeti.dysonSeries (-A) (r + T) * 1 := (Matrix.mul_one _).symm
      _ = TauCeti.dysonSeries (-A) (r + T) * (TauCeti.dysonSeriesLeft A (r + T) *
            (TauCeti.dysonSeries (-A) T * TauCeti.dysonSeries (-A) r)) := by rw [hmul]
      _ = (TauCeti.dysonSeries (-A) (r + T) * TauCeti.dysonSeriesLeft A (r + T)) *
            (TauCeti.dysonSeries (-A) T * TauCeti.dysonSeries (-A) r) := by
            simp only [Matrix.mul_assoc]
      _ = TauCeti.dysonSeries (-A) T * TauCeti.dysonSeries (-A) r := by
          rw [TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hA (r + T), Matrix.one_mul]
  have hcomm := mul_one_sub_inv_comm hI
  have hΦ_cancel :
      TauCeti.dysonSeriesLeft A T * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
          TauCeti.dysonSeries (-A) T =
        (1 - TauCeti.dysonSeriesLeft A T)⁻¹ := by
    rw [hcomm, Matrix.mul_assoc, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA T, Matrix.mul_one]
  rw [urabeGreenKernel_def, urabeGreenKernel_def]
  simp only [add_le_add_iff_right]
  split_ifs
  · rw [TauCeti.dysonSeriesLeft_add_of_periodic hA hAper t, hinv_add s]
    calc TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeriesLeft A T *
            (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
            (TauCeti.dysonSeries (-A) T * TauCeti.dysonSeries (-A) s)
        = TauCeti.dysonSeriesLeft A t *
            (TauCeti.dysonSeriesLeft A T * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
              TauCeti.dysonSeries (-A) T) * TauCeti.dysonSeries (-A) s := by
            simp only [Matrix.mul_assoc]
      _ = TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
            TauCeti.dysonSeries (-A) s := by rw [hΦ_cancel]
  · rw [TauCeti.dysonSeriesLeft_add_of_periodic hA hAper t, hinv_add s]
    calc TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeriesLeft A T *
            (1 - TauCeti.dysonSeriesLeft A T)⁻¹ * TauCeti.dysonSeriesLeft A T *
            (TauCeti.dysonSeries (-A) T * TauCeti.dysonSeries (-A) s)
        = TauCeti.dysonSeriesLeft A t *
            ((1 - TauCeti.dysonSeriesLeft A T)⁻¹ * TauCeti.dysonSeriesLeft A T) *
            (TauCeti.dysonSeriesLeft A T * TauCeti.dysonSeries (-A) T) *
            TauCeti.dysonSeries (-A) s := by
            simp only [Matrix.mul_assoc, hcomm]
      _ = TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
            TauCeti.dysonSeriesLeft A T * TauCeti.dysonSeries (-A) s := by
          rw [TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA T, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

end GreenKernel

/-! ### Periodic Resolvent Trajectory and Green Integral Representation -/

section PeriodicSol

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Initial value `u(0)` of the unique `T`-periodic solution of `u' = A u + g`, given by
`(1 - Φ(T))⁻¹ Φ(T) ∫₀ᵀ Φ(s)⁻¹ g(s) ds`. -/
def urabePeriodicInit (A : ℝ → Matrix n n ℝ) (T : ℝ) (g : ℝ → EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  euclidMulVec ((1 - TauCeti.dysonSeriesLeft A T)⁻¹ * TauCeti.dysonSeriesLeft A T)
    (∫ s in 0..T, euclidMulVec (TauCeti.dysonSeries (-A) s) (g s))

/-- Definitional unfolding of `ODE.urabePeriodicInit`. -/
theorem urabePeriodicInit_def (A : ℝ → Matrix n n ℝ) (T : ℝ) (g : ℝ → EuclideanSpace ℝ n) :
    urabePeriodicInit A T g =
      euclidMulVec ((1 - TauCeti.dysonSeriesLeft A T)⁻¹ * TauCeti.dysonSeriesLeft A T)
        (∫ s in 0..T, euclidMulVec (TauCeti.dysonSeries (-A) s) (g s)) := rfl

/-- Global variation-of-constants trajectory `ODE.urabePeriodicSol A T g t` solving
`u' = A u + g` with initial condition `urabePeriodicInit A T g`. -/
def urabePeriodicSol (A : ℝ → Matrix n n ℝ) (T : ℝ) (g : ℝ → EuclideanSpace ℝ n)
    (t : ℝ) : EuclideanSpace ℝ n :=
  euclidMulVec (TauCeti.dysonSeriesLeft A t)
    (urabePeriodicInit A T g + ∫ s in 0..t, euclidMulVec (TauCeti.dysonSeries (-A) s) (g s))

/-- Definitional unfolding of `ODE.urabePeriodicSol`. -/
theorem urabePeriodicSol_def (A : ℝ → Matrix n n ℝ) (T : ℝ) (g : ℝ → EuclideanSpace ℝ n)
    (t : ℝ) :
    urabePeriodicSol A T g t =
      euclidMulVec (TauCeti.dysonSeriesLeft A t)
        (urabePeriodicInit A T g +
          ∫ s in 0..t, euclidMulVec (TauCeti.dysonSeries (-A) s) (g s)) :=
  rfl

@[simp]
theorem urabePeriodicSol_zero_time (A : ℝ → Matrix n n ℝ) (T : ℝ)
    (g : ℝ → EuclideanSpace ℝ n) :
    urabePeriodicSol A T g 0 = urabePeriodicInit A T g := by
  simp [urabePeriodicSol_def]

@[simp]
theorem urabePeriodicSol_zero (A : ℝ → Matrix n n ℝ) (T t : ℝ) :
    urabePeriodicSol A T 0 t = 0 := by
  simp [urabePeriodicSol_def, urabePeriodicInit_def]

@[simp]
theorem urabePeriodicSol_smul (A : ℝ → Matrix n n ℝ) (T c : ℝ)
    (g : ℝ → EuclideanSpace ℝ n) (t : ℝ) :
    urabePeriodicSol A T (c • g) t = c • urabePeriodicSol A T g t := by
  simp only [urabePeriodicSol_def, urabePeriodicInit_def, Pi.smul_apply, euclidMulVec_smul,
    intervalIntegral.integral_smul, ← smul_add]

private theorem intervalIntegrable_euclidMulVec_dysonSeries_neg
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {g : ℝ → EuclideanSpace ℝ n} (hg : Continuous g)
    (a b : ℝ) :
    IntervalIntegrable (fun s ↦ euclidMulVec (TauCeti.dysonSeries (-A) s) (g s))
      volume a b :=
  (continuous_euclidMulVec (TauCeti.continuous_dysonSeries hA.neg) hg).intervalIntegrable a b

/-- Additivity of `ODE.urabePeriodicSol` in the forcing term `g`. -/
theorem urabePeriodicSol_add {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (T : ℝ)
    {g₁ g₂ : ℝ → EuclideanSpace ℝ n} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (t : ℝ) :
    urabePeriodicSol A T (g₁ + g₂) t =
      urabePeriodicSol A T g₁ t + urabePeriodicSol A T g₂ t := by
  have hi₁ := intervalIntegrable_euclidMulVec_dysonSeries_neg hA hg₁
  have hi₂ := intervalIntegrable_euclidMulVec_dysonSeries_neg hA hg₂
  simp only [urabePeriodicSol_def, urabePeriodicInit_def, Pi.add_apply]
  simp_rw [euclidMulVec_add]
  rw [intervalIntegral.integral_add (hi₁ 0 T) (hi₂ 0 T),
    intervalIntegral.integral_add (hi₁ 0 t) (hi₂ 0 t),
    euclidMulVec_add, euclidMulVec_add, euclidMulVec_add, add_add_add_comm]

/-- Subtraction compatibility of `ODE.urabePeriodicSol` in the forcing term `g`. -/
theorem urabePeriodicSol_sub {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (T : ℝ)
    {g₁ g₂ : ℝ → EuclideanSpace ℝ n} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (t : ℝ) :
    urabePeriodicSol A T (g₁ - g₂) t =
      urabePeriodicSol A T g₁ t - urabePeriodicSol A T g₂ t := by
  have hi₁ := intervalIntegrable_euclidMulVec_dysonSeries_neg hA hg₁
  have hi₂ := intervalIntegrable_euclidMulVec_dysonSeries_neg hA hg₂
  simp only [urabePeriodicSol_def, urabePeriodicInit_def, Pi.sub_apply]
  simp_rw [euclidMulVec_sub]
  rw [intervalIntegral.integral_sub (hi₁ 0 T) (hi₂ 0 T),
    intervalIntegral.integral_sub (hi₁ 0 t) (hi₂ 0 t),
    euclidMulVec_sub, euclidMulVec_add, euclidMulVec_sub, euclidMulVec_sub]
  simp_rw [euclidMulVec_add]
  abel

/-- `ODE.urabePeriodicSol A T g` solves the inhomogeneous ODE `u'(t) = A(t) u(t) + g(t)` on `ℝ`. -/
theorem hasDerivAt_urabePeriodicSol {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (T : ℝ)
    {g : ℝ → EuclideanSpace ℝ n} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (urabePeriodicSol A T g)
      (euclidMulVec (A t) (urabePeriodicSol A T g t) + g t) t := by
  let y : ℝ → EuclideanSpace ℝ n := fun s ↦
    urabePeriodicInit A T g + ∫ r in 0..s, euclidMulVec (TauCeti.dysonSeries (-A) r) (g r)
  have hyc : Continuous fun r ↦ euclidMulVec (TauCeti.dysonSeries (-A) r) (g r) :=
    continuous_euclidMulVec (TauCeti.continuous_dysonSeries hA.neg) hg
  have hy : HasDerivAt y (euclidMulVec (TauCeti.dysonSeries (-A) t) (g t)) t :=
    (hyc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (urabePeriodicInit A T g)
  have hsol : urabePeriodicSol A T g = fun s ↦ euclidMulVec (TauCeti.dysonSeriesLeft A s) (y s) :=
    funext fun s ↦ urabePeriodicSol_def A T g s
  rw [hsol]
  refine (hasDerivAt_euclidMulVec (TauCeti.hasDerivAt_dysonSeriesLeft hA t) hy).congr_deriv ?_
  rw [euclidMulVec_mul, ← euclidMulVec_mul (TauCeti.dysonSeriesLeft A t),
    TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t, euclidMulVec_one]

/-- `C¹` regularity of `ODE.urabePeriodicSol A T g` for continuous `A` and `g`. -/
theorem contDiff_urabePeriodicSol {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (T : ℝ)
    {g : ℝ → EuclideanSpace ℝ n} (hg : Continuous g) :
    ContDiff ℝ 1 (urabePeriodicSol A T g) := by
  refine contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hasDerivAt_urabePeriodicSol hA T hg t).differentiableAt, ?_⟩
  rw [funext fun t ↦ (hasDerivAt_urabePeriodicSol hA T hg t).deriv]
  have hcont : Continuous (urabePeriodicSol A T g) :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_urabePeriodicSol hA T hg t).continuousAt
  exact (continuous_euclidMulVec hA hcont).add hg

/-- Endpoint matching `urabePeriodicSol A T g T = urabePeriodicSol A T g 0` when `1 - Φ(T)` is a
unit. -/
theorem urabePeriodicSol_T_eq_zero (A : ℝ → Matrix n n ℝ) {T : ℝ}
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) (g : ℝ → EuclideanSpace ℝ n) :
    urabePeriodicSol A T g T = urabePeriodicSol A T g 0 := by
  let IT := ∫ s in 0..T, euclidMulVec (TauCeti.dysonSeries (-A) s) (g s)
  rw [urabePeriodicSol_zero_time, urabePeriodicSol_def, urabePeriodicInit_def]
  change euclidMulVec (TauCeti.dysonSeriesLeft A T)
      (euclidMulVec ((1 - TauCeti.dysonSeriesLeft A T)⁻¹ * TauCeti.dysonSeriesLeft A T) IT + IT) =
    euclidMulVec ((1 - TauCeti.dysonSeriesLeft A T)⁻¹ * TauCeti.dysonSeriesLeft A T) IT
  calc euclidMulVec (TauCeti.dysonSeriesLeft A T)
        (euclidMulVec ((1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
          TauCeti.dysonSeriesLeft A T) IT + IT)
      = euclidMulVec (TauCeti.dysonSeriesLeft A T)
          (euclidMulVec ((1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
            TauCeti.dysonSeriesLeft A T) IT + euclidMulVec (1 : Matrix n n ℝ) IT) := by
          rw [euclidMulVec_one]
    _ = euclidMulVec (TauCeti.dysonSeriesLeft A T)
          (euclidMulVec ((1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
            TauCeti.dysonSeriesLeft A T + 1) IT) := by rw [← add_euclidMulVec]
    _ = euclidMulVec (TauCeti.dysonSeriesLeft A T * (1 - TauCeti.dysonSeriesLeft A T)⁻¹) IT := by
          rw [inv_one_sub_mul_add_one hI, ← euclidMulVec_mul]
    _ = euclidMulVec ((1 - TauCeti.dysonSeriesLeft A T)⁻¹ * TauCeti.dysonSeriesLeft A T) IT := by
          rw [mul_one_sub_inv_comm hI]

private theorem eq_dysonSeriesLeft_euclidMulVec {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {w : ℝ → EuclideanSpace ℝ n} (hw : ∀ t, HasDerivAt w (euclidMulVec (A t) (w t)) t)
    (t : ℝ) :
    w t = euclidMulVec (TauCeti.dysonSeriesLeft A t) (w 0) := by
  let z : ℝ → EuclideanSpace ℝ n := fun s ↦ euclidMulVec (TauCeti.dysonSeries (-A) s) (w s)
  have hz (s : ℝ) : HasDerivAt z 0 s := by
    refine (hasDerivAt_euclidMulVec (TauCeti.hasDerivAt_dysonSeries hA.neg s) (hw s)).congr_deriv ?_
    simp [Pi.neg_apply, ← euclidMulVec_mul]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hz s).differentiableAt) fun s ↦ (hz s).deriv
  have hzt : z t = w 0 := by simpa [z, TauCeti.dysonSeries_zero] using hconst t 0
  have hmul := congrArg (euclidMulVec (TauCeti.dysonSeriesLeft A t)) hzt
  simpa [z, ← euclidMulVec_mul, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t] using hmul

/-- Periodicity of `ODE.urabePeriodicSol A T g` when `A` and `g` are continuous and `T`-periodic
and `1 - Φ(T)` is invertible. -/
theorem periodic_urabePeriodicSol {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    (hAper : Function.Periodic A T) {g : ℝ → EuclideanSpace ℝ n} (hg : Continuous g)
    (hgper : Function.Periodic g T) (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) :
    Function.Periodic (urabePeriodicSol A T g) T := by
  intro t
  let d : ℝ → EuclideanSpace ℝ n :=
    fun s ↦ urabePeriodicSol A T g (s + T) - urabePeriodicSol A T g s
  have hd (s : ℝ) : HasDerivAt d (euclidMulVec (A s) (d s)) s := by
    have hsT := (hasDerivAt_urabePeriodicSol hA T hg (s + T)).comp_add_const s T
    have hs := hasDerivAt_urabePeriodicSol hA T hg s
    refine (hsT.sub hs).congr_deriv ?_
    simp only [d, hAper s, hgper s, euclidMulVec_sub]
    abel
  have hdt := eq_dysonSeriesLeft_euclidMulVec hA hd t
  have hd0 : d 0 = 0 := by simp [d, urabePeriodicSol_T_eq_zero A hI g]
  rw [hd0, euclidMulVec_zero] at hdt
  exact sub_eq_zero.1 hdt

/-- **Uniqueness of periodic solutions:** any global solution of `u' = A u + g` with matching
endpoints `u T = u 0` (in particular, any `T`-periodic solution) coincides everywhere with
`ODE.urabePeriodicSol A T g`. -/
theorem eq_urabePeriodicSol_of_eq_endpoints {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    {g : ℝ → EuclideanSpace ℝ n} (hg : Continuous g)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) {u : ℝ → EuclideanSpace ℝ n}
    (hu : ∀ t, HasDerivAt u (euclidMulVec (A t) (u t) + g t) t) (huT : u T = u 0) :
    u = urabePeriodicSol A T g := by
  let w : ℝ → EuclideanSpace ℝ n := fun s ↦ u s - urabePeriodicSol A T g s
  have hw (s : ℝ) : HasDerivAt w (euclidMulVec (A s) (w s)) s := by
    refine ((hu s).sub (hasDerivAt_urabePeriodicSol hA T hg s)).congr_deriv ?_
    simp [w, euclidMulVec_sub]
  have hw0_T : w T = w 0 := by simp [w, huT, urabePeriodicSol_T_eq_zero A hI g]
  have hwT : w T = euclidMulVec (TauCeti.dysonSeriesLeft A T) (w 0) :=
    eq_dysonSeriesLeft_euclidMulVec hA hw T
  have hdiff0 : euclidMulVec (1 - TauCeti.dysonSeriesLeft A T) (w 0) = 0 := by
    rw [sub_euclidMulVec, euclidMulVec_one, ← hwT, hw0_T, sub_self]
  have hw0 : w 0 = 0 :=
    (euclidMulVec_injective_of_isUnit hI) (hdiff0.trans (euclidMulVec_zero _).symm)
  funext t
  have hwt := eq_dysonSeriesLeft_euclidMulVec hA hw t
  rw [hw0, euclidMulVec_zero] at hwt
  exact sub_eq_zero.1 hwt

/-- Uniqueness of `T`-periodic solutions of `u' = A u + g`. -/
theorem eq_urabePeriodicSol_of_periodic {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    {g : ℝ → EuclideanSpace ℝ n} (hg : Continuous g)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) {u : ℝ → EuclideanSpace ℝ n}
    (hu : ∀ t, HasDerivAt u (euclidMulVec (A t) (u t) + g t) t)
    (huper : Function.Periodic u T) :
    u = urabePeriodicSol A T g :=
  eq_urabePeriodicSol_of_eq_endpoints hA hg hI hu (by simpa using huper 0)

private theorem intervalIntegrable_urabeGreenKernel_map {E : Type*} [NormedAddCommGroup E]
    (A : ℝ → Matrix n n ℝ) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) (F : ℝ → Matrix n n ℝ → E)
    (hF₁ : Continuous fun s ↦ F s
      (TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
        TauCeti.dysonSeries (-A) s))
    (hF₂ : Continuous fun s ↦ F s
      (TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
        TauCeti.dysonSeriesLeft A T * TauCeti.dysonSeries (-A) s)) :
    IntervalIntegrable (fun s ↦ F s (urabeGreenKernel A T t s)) volume 0 t ∧
      IntervalIntegrable (fun s ↦ F s (urabeGreenKernel A T t s)) volume t T := by
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact (hF₁.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun s hs ↦ by rw [urabeGreenKernel_of_le A T hs.2]) measurableSet_Ioc
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2]
    exact (hF₂.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun s hs ↦ by rw [urabeGreenKernel_of_gt A T hs.1]) measurableSet_Ioc

private theorem intervalIntegrable_euclidMulVec_urabeGreenKernel
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {g : ℝ → EuclideanSpace ℝ n} (hg : Continuous g)
    {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ euclidMulVec (urabeGreenKernel A T t s) (g s)) volume 0 t ∧
      IntervalIntegrable (fun s ↦ euclidMulVec (urabeGreenKernel A T t s) (g s)) volume t T :=
  intervalIntegrable_urabeGreenKernel_map A ht (fun s M ↦ euclidMulVec M (g s))
    (continuous_euclidMulVec (continuous_const.mul (TauCeti.continuous_dysonSeries hA.neg)) hg)
    (continuous_euclidMulVec (continuous_const.mul (TauCeti.continuous_dysonSeries hA.neg)) hg)

/-- **Green's integral representation on `[0, T]`:** for `0 ≤ T` and `t ∈ [0, T]`,
`urabePeriodicSol A T g t = ∫ s in 0..T, euclidMulVec (urabeGreenKernel A T t s) (g s)`. -/
theorem urabePeriodicSol_eq_integral_urabeGreenKernel {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {T : ℝ} (_hT : 0 ≤ T) {g : ℝ → EuclideanSpace ℝ n} (hg : Continuous g)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    urabePeriodicSol A T g t = ∫ s in 0..T, euclidMulVec (urabeGreenKernel A T t s) (g s) := by
  have hint_neg := intervalIntegrable_euclidMulVec_dysonSeries_neg hA hg
  have hsplit_neg :
      (∫ s in 0..T, euclidMulVec (TauCeti.dysonSeries (-A) s) (g s)) =
        (∫ s in 0..t, euclidMulVec (TauCeti.dysonSeries (-A) s) (g s)) +
          ∫ s in t..T, euclidMulVec (TauCeti.dysonSeries (-A) s) (g s) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_neg 0 t) (hint_neg t T)).symm
  obtain ⟨hi₁, hi₂⟩ := intervalIntegrable_euclidMulVec_urabeGreenKernel hA hg ht
  have hsplit_green :
      (∫ s in 0..T, euclidMulVec (urabeGreenKernel A T t s) (g s)) =
        (∫ s in 0..t, euclidMulVec (urabeGreenKernel A T t s) (g s)) +
          ∫ s in t..T, euclidMulVec (urabeGreenKernel A T t s) (g s) :=
    (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂).symm
  have hpart₁ :
      (∫ s in 0..t, euclidMulVec (urabeGreenKernel A T t s) (g s)) =
        euclidMulVec (TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹)
          (∫ s in 0..t, euclidMulVec (TauCeti.dysonSeries (-A) s) (g s)) := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    have hcongr :
        (∫ s in Ioc 0 t, euclidMulVec (urabeGreenKernel A T t s) (g s)) =
          ∫ s in Ioc 0 t, euclidCLM
            (TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹)
            (euclidMulVec (TauCeti.dysonSeries (-A) s) (g s)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [euclidCLM_apply, ← euclidMulVec_mul, urabeGreenKernel_of_le A T hs.2]
    rw [hcongr]
    exact ContinuousLinearMap.integral_comp_comm _
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1 (hint_neg 0 t))
  have hpart₂ :
      (∫ s in t..T, euclidMulVec (urabeGreenKernel A T t s) (g s)) =
        euclidMulVec
          (TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
            TauCeti.dysonSeriesLeft A T)
          (∫ s in t..T, euclidMulVec (TauCeti.dysonSeries (-A) s) (g s)) := by
    rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
    have hcongr :
        (∫ s in Ioc t T, euclidMulVec (urabeGreenKernel A T t s) (g s)) =
          ∫ s in Ioc t T, euclidCLM
            (TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
              TauCeti.dysonSeriesLeft A T)
            (euclidMulVec (TauCeti.dysonSeries (-A) s) (g s)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [euclidCLM_apply, ← euclidMulVec_mul, urabeGreenKernel_of_gt A T hs.1]
    rw [hcongr]
    exact ContinuousLinearMap.integral_comp_comm _
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).1 (hint_neg t T))
  set I₁ := ∫ s in 0..t, euclidMulVec (TauCeti.dysonSeries (-A) s) (g s)
  set I₂ := ∫ s in t..T, euclidMulVec (TauCeti.dysonSeries (-A) s) (g s)
  rw [hsplit_green, hpart₁, hpart₂, urabePeriodicSol_def, urabePeriodicInit_def]
  change euclidMulVec (TauCeti.dysonSeriesLeft A t)
      (euclidMulVec ((1 - TauCeti.dysonSeriesLeft A T)⁻¹ * TauCeti.dysonSeriesLeft A T)
        (∫ s in 0..T, euclidMulVec (TauCeti.dysonSeries (-A) s) (g s)) + I₁) =
    euclidMulVec (TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹) I₁ +
      euclidMulVec (TauCeti.dysonSeriesLeft A t * (1 - TauCeti.dysonSeriesLeft A T)⁻¹ *
        TauCeti.dysonSeriesLeft A T) I₂
  rw [hsplit_neg, euclidMulVec_add, euclidMulVec_add, euclidMulVec_add,
    ← euclidMulVec_mul, ← euclidMulVec_mul, add_right_comm, ← add_euclidMulVec,
    show TauCeti.dysonSeriesLeft A t *
          ((1 - TauCeti.dysonSeriesLeft A T)⁻¹ * TauCeti.dysonSeriesLeft A T) +
        TauCeti.dysonSeriesLeft A t =
      TauCeti.dysonSeriesLeft A t *
        ((1 - TauCeti.dysonSeriesLeft A T)⁻¹ * TauCeti.dysonSeriesLeft A T + 1) by
      rw [Matrix.mul_add, Matrix.mul_one],
    inv_one_sub_mul_add_one hI, Matrix.mul_assoc]

end PeriodicSol

/-! ### Urabe Frobenius Propagation Bound and Uniform / Strict Cauchy–Schwarz Estimates -/

section PropagationBound

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Urabe's Frobenius propagation constant**
`M = √(T * sup_{t ∈ [0, T]} ∫₀ᵀ ‖H(t, s)‖_F² ds)`. -/
def urabePropagationBound (A : ℝ → Matrix n n ℝ) (T : ℝ) : ℝ :=
  Real.sqrt (T * sSup ((fun t ↦ ∫ s in 0..T, matrixFrobeniusSq (urabeGreenKernel A T t s)) ''
    Set.Icc 0 T))

/-- Definitional unfolding of `ODE.urabePropagationBound`. -/
theorem urabePropagationBound_def (A : ℝ → Matrix n n ℝ) (T : ℝ) :
    urabePropagationBound A T =
      Real.sqrt (T * sSup ((fun t ↦ ∫ s in 0..T, matrixFrobeniusSq (urabeGreenKernel A T t s)) ''
        Set.Icc 0 T)) := rfl

/-- `ODE.urabePropagationBound` is everywhere nonnegative. -/
theorem urabePropagationBound_nonneg (A : ℝ → Matrix n n ℝ) (T : ℝ) :
    0 ≤ urabePropagationBound A T :=
  Real.sqrt_nonneg _

private theorem intervalIntegrable_matrixFrobeniusSq_urabeGreenKernel
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ matrixFrobeniusSq (urabeGreenKernel A T t s)) volume 0 T :=
  let h := intervalIntegrable_urabeGreenKernel_map A ht (fun _ M ↦ matrixFrobeniusSq M)
    (continuous_matrixFrobeniusSq.comp
      (continuous_const.mul (TauCeti.continuous_dysonSeries hA.neg)))
    (continuous_matrixFrobeniusSq.comp
      (continuous_const.mul (TauCeti.continuous_dysonSeries hA.neg)))
  h.1.trans h.2

private theorem intervalIntegrable_matrixFrobeniusNorm_urabeGreenKernel
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ matrixFrobeniusNorm (urabeGreenKernel A T t s)) volume 0 T :=
  let h := intervalIntegrable_urabeGreenKernel_map A ht (fun _ M ↦ matrixFrobeniusNorm M)
    (continuous_matrixFrobeniusNorm.comp
      (continuous_const.mul (TauCeti.continuous_dysonSeries hA.neg)))
    (continuous_matrixFrobeniusNorm.comp
      (continuous_const.mul (TauCeti.continuous_dysonSeries hA.neg)))
  h.1.trans h.2

/-- Boundedness above of the family `t ↦ ∫₀ᵀ ‖H(t, s)‖_F² ds` over `t ∈ [0, T]`. -/
theorem bddAbove_integral_matrixFrobeniusSq_urabeGreenKernel
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ} (hT : 0 ≤ T) :
    BddAbove ((fun t ↦ ∫ s in 0..T, matrixFrobeniusSq (urabeGreenKernel A T t s)) ''
      Set.Icc 0 T) := by
  let C : Matrix n n ℝ := (1 - TauCeti.dysonSeriesLeft A T)⁻¹
  let CT : Matrix n n ℝ := C * TauCeti.dysonSeriesLeft A T
  let B₁ : ℝ × ℝ → Matrix n n ℝ := fun q ↦
    TauCeti.dysonSeriesLeft A q.1 * C * TauCeti.dysonSeries (-A) q.2
  let B₂ : ℝ × ℝ → Matrix n n ℝ := fun q ↦
    TauCeti.dysonSeriesLeft A q.1 * CT * TauCeti.dysonSeries (-A) q.2
  have hB₁_cont : Continuous (fun q ↦ matrixFrobeniusSq (B₁ q)) :=
    continuous_matrixFrobeniusSq.comp
      ((((TauCeti.continuous_dysonSeriesLeft hA).comp continuous_fst).mul
        (continuous_const : Continuous fun _ : ℝ × ℝ ↦ C)).mul
        ((TauCeti.continuous_dysonSeries hA.neg).comp continuous_snd))
  have hB₂_cont : Continuous (fun q ↦ matrixFrobeniusSq (B₂ q)) :=
    continuous_matrixFrobeniusSq.comp
      ((((TauCeti.continuous_dysonSeriesLeft hA).comp continuous_fst).mul
        (continuous_const : Continuous fun _ : ℝ × ℝ ↦ CT)).mul
        ((TauCeti.continuous_dysonSeries hA.neg).comp continuous_snd))
  have hcomp : IsCompact (Set.Icc 0 T ×ˢ Set.Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K₁, hK₁⟩ := hcomp.exists_bound_of_continuousOn hB₁_cont.continuousOn
  obtain ⟨K₂, hK₂⟩ := hcomp.exists_bound_of_continuousOn hB₂_cont.continuousOn
  refine ⟨T * max K₁ K₂, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hle : ∀ s ∈ Set.Icc 0 T, matrixFrobeniusSq (urabeGreenKernel A T t s) ≤ max K₁ K₂ := by
    intro s hs
    rw [urabeGreenKernel_def]
    split_ifs
    · exact ((le_abs_self _).trans (hK₁ (t, s) ⟨ht, hs⟩)).trans (le_max_left K₁ K₂)
    · have hB₂_eq : B₂ (t, s) = TauCeti.dysonSeriesLeft A t * C *
          TauCeti.dysonSeriesLeft A T * TauCeti.dysonSeries (-A) s := by
        simp only [B₂, CT, Matrix.mul_assoc]
      rw [← hB₂_eq]
      exact ((le_abs_self _).trans (hK₂ (t, s) ⟨ht, hs⟩)).trans (le_max_right K₁ K₂)
  calc ∫ s in 0..T, matrixFrobeniusSq (urabeGreenKernel A T t s)
      ≤ ∫ _ in 0..T, max K₁ K₂ :=
        intervalIntegral.integral_mono_on hT
          (intervalIntegrable_matrixFrobeniusSq_urabeGreenKernel hA ht) intervalIntegrable_const hle
    _ = T * max K₁ K₂ := by simp [intervalIntegral.integral_const]

/-- Strict positivity of `ODE.urabePropagationBound A T` for `0 < T`, `[Nonempty n]`, continuous
`A`, and invertible `1 - Φ(T)`. -/
theorem urabePropagationBound_pos [Nonempty n] {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {T : ℝ} (hT : 0 < T) (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) :
    0 < urabePropagationBound A T := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hint_pos : 0 < ∫ s in 0..T, matrixFrobeniusSq (urabeGreenKernel A T 0 s) :=
    intervalIntegral.intervalIntegral_pos_of_pos
      (intervalIntegrable_matrixFrobeniusSq_urabeGreenKernel hA h0_mem)
      (fun s ↦ matrixFrobeniusSq_pos_of_isUnit (isUnit_urabeGreenKernel hA hI 0 s)) hT
  have hsup_ge :
      ∫ s in 0..T, matrixFrobeniusSq (urabeGreenKernel A T 0 s) ≤
        sSup ((fun t ↦ ∫ s in 0..T, matrixFrobeniusSq (urabeGreenKernel A T t s)) ''
          Set.Icc 0 T) :=
    le_csSup (bddAbove_integral_matrixFrobeniusSq_urabeGreenKernel hA hT.le) ⟨0, h0_mem, rfl⟩
  rw [urabePropagationBound_def]
  exact Real.sqrt_pos.2 (mul_pos hT (hint_pos.trans_le hsup_ge))

private theorem integral_matrixFrobeniusNorm_urabeGreenKernel_le
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ} (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    ∫ s in 0..T, matrixFrobeniusNorm (urabeGreenKernel A T t s) ≤ urabePropagationBound A T := by
  let φ : ℝ → ℝ := fun s ↦ matrixFrobeniusNorm (urabeGreenKernel A T t s)
  have hCS : (∫ s in 0..T, φ s) ^ 2 ≤
      T * ∫ s in 0..T, matrixFrobeniusSq (urabeGreenKernel A T t s) := by
    have hsq_on : IntegrableOn (fun s ↦ φ s ^ 2) (Ioc 0 T) volume :=
      ((intervalIntegrable_matrixFrobeniusSq_urabeGreenKernel hA ht).1).congr_fun
        (fun s _ ↦ (sq_matrixFrobeniusNorm _).symm) measurableSet_Ioc
    have h := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
      (μ := volume) φ (Ioc 0 T) measure_Ioc_lt_top.ne hsq_on
    rw [Real.volume_real_Ioc_of_le hT, sub_zero, ← integral_of_le hT] at h
    have hsq_int : (∫ s in Ioc 0 T, φ s ^ 2) =
        ∫ s in 0..T, matrixFrobeniusSq (urabeGreenKernel A T t s) := by
      rw [← integral_of_le hT]
      exact intervalIntegral.integral_congr fun s _ ↦ sq_matrixFrobeniusNorm _
    rwa [hsq_int] at h
  have hsup :
      ∫ s in 0..T, matrixFrobeniusSq (urabeGreenKernel A T t s) ≤
        sSup ((fun τ ↦ ∫ s in 0..T, matrixFrobeniusSq (urabeGreenKernel A T τ s)) ''
          Set.Icc 0 T) :=
    le_csSup (bddAbove_integral_matrixFrobeniusSq_urabeGreenKernel hA hT) ⟨t, ht, rfl⟩
  rw [urabePropagationBound_def]
  exact Real.le_sqrt_of_sq_le (hCS.trans (mul_le_mul_of_nonneg_left hsup hT))

private theorem periodic_shift_Ico {E : Type*} {f : ℝ → E} {T : ℝ}
    (hf : Function.Periodic f T) (hT : 0 < T) (t : ℝ) :
    ∃ t₀ ∈ Set.Ico 0 T, f t = f t₀ := by
  let k : ℤ := ⌊t / T⌋
  refine ⟨t - k * T, ⟨?_, ?_⟩, ?_⟩
  · have hle := mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) hT.le
    rw [div_mul_cancel₀ t hT.ne'] at hle
    linarith
  · have hlt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) hT
    rw [div_mul_cancel₀ t hT.ne'] at hlt
    linarith
  · simpa [sub_eq_add_neg, neg_mul] using (hf.int_mul (-k) t).symm

/-- **Uniform Cauchy–Schwarz bound on `[0, T]`:** for `0 ≤ T`, `t ∈ [0, T]`, and
`‖g s‖ ≤ B` on `[0, T]`, `‖urabePeriodicSol A T g t‖ ≤ urabePropagationBound A T * B`. -/
theorem norm_urabePeriodicSol_le_on_Icc {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    (hT : 0 ≤ T) {g : ℝ → EuclideanSpace ℝ n} (hg : Continuous g)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) {B : ℝ}
    (hgB : ∀ s ∈ Set.Icc 0 T, ‖g s‖ ≤ B) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖urabePeriodicSol A T g t‖ ≤ urabePropagationBound A T * B := by
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hgB 0 ⟨le_rfl, hT⟩)
  rw [urabePeriodicSol_eq_integral_urabeGreenKernel hA hT hg hI ht]
  have hint_g := (intervalIntegrable_euclidMulVec_urabeGreenKernel hA hg ht).1.trans
    (intervalIntegrable_euclidMulVec_urabeGreenKernel hA hg ht).2
  have hint_rhs : IntervalIntegrable
      (fun s ↦ matrixFrobeniusNorm (urabeGreenKernel A T t s) * B) volume 0 T :=
    (intervalIntegrable_matrixFrobeniusNorm_urabeGreenKernel hA ht).mul_const B
  calc ‖∫ s in 0..T, euclidMulVec (urabeGreenKernel A T t s) (g s)‖
      ≤ ∫ s in 0..T, ‖euclidMulVec (urabeGreenKernel A T t s) (g s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hT
    _ ≤ ∫ s in 0..T, matrixFrobeniusNorm (urabeGreenKernel A T t s) * B := by
        refine intervalIntegral.integral_mono_on hT hint_g.norm hint_rhs fun s hs ↦ ?_
        exact (norm_euclidMulVec_le_matrixFrobeniusNorm _ _).trans
          (mul_le_mul_of_nonneg_left (hgB s hs) (matrixFrobeniusNorm_nonneg _))
    _ = (∫ s in 0..T, matrixFrobeniusNorm (urabeGreenKernel A T t s)) * B :=
        intervalIntegral.integral_mul_const B _
    _ ≤ urabePropagationBound A T * B :=
        mul_le_mul_of_nonneg_right (integral_matrixFrobeniusNorm_urabeGreenKernel_le hA hT ht) hB0

/-- **Uniform Cauchy–Schwarz bound on `ℝ`:** for continuous `T`-periodic `A` and `g` (`0 < T`)
with `1 - Φ(T)` invertible and `‖g s‖ ≤ B` on `[0, T]`,
`‖urabePeriodicSol A T g t‖ ≤ urabePropagationBound A T * B` for all `t : ℝ`. -/
theorem norm_urabePeriodicSol_le {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    (hT : 0 < T) (hAper : Function.Periodic A T) {g : ℝ → EuclideanSpace ℝ n} (hg : Continuous g)
    (hgper : Function.Periodic g T) (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) {B : ℝ}
    (hgB : ∀ s ∈ Set.Icc 0 T, ‖g s‖ ≤ B) (t : ℝ) :
    ‖urabePeriodicSol A T g t‖ ≤ urabePropagationBound A T * B := by
  obtain ⟨t₀, ht₀, heq⟩ := periodic_shift_Ico (periodic_urabePeriodicSol hA hAper hg hgper hI) hT t
  rw [heq]
  exact norm_urabePeriodicSol_le_on_Icc hA hT.le hg hI hgB ⟨ht₀.1, ht₀.2.le⟩

/-- **Strict multidimensional Frobenius bound on `[0, T]`:** when `2 ≤ Fintype.card n` and
`0 < B`, `‖urabePeriodicSol A T g t‖ < urabePropagationBound A T * B` for all `t ∈ [0, T]`. -/
theorem norm_urabePeriodicSol_lt_on_Icc {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    (hT : 0 < T) {g : ℝ → EuclideanSpace ℝ n} (hg : Continuous g)
    (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T)) (hn : 2 ≤ Fintype.card n) {B : ℝ}
    (hB : 0 < B) (hgB : ∀ s ∈ Set.Icc 0 T, ‖g s‖ ≤ B) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖urabePeriodicSol A T g t‖ < urabePropagationBound A T * B := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  rw [urabePeriodicSol_eq_integral_urabeGreenKernel hA hT.le hg hI ht]
  have hint_g := (intervalIntegrable_euclidMulVec_urabeGreenKernel hA hg ht).1.trans
    (intervalIntegrable_euclidMulVec_urabeGreenKernel hA hg ht).2
  have hint_rhs : IntervalIntegrable
      (fun s ↦ matrixFrobeniusNorm (urabeGreenKernel A T t s) * B) volume 0 T :=
    (intervalIntegrable_matrixFrobeniusNorm_urabeGreenKernel hA ht).mul_const B
  have hnorm_le :
      ‖∫ s in 0..T, euclidMulVec (urabeGreenKernel A T t s) (g s)‖ ≤
        ∫ s in 0..T, ‖euclidMulVec (urabeGreenKernel A T t s) (g s)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hT.le
  have hdiff_pos : 0 < ∫ s in 0..T,
      (matrixFrobeniusNorm (urabeGreenKernel A T t s) * B -
        ‖euclidMulVec (urabeGreenKernel A T t s) (g s)‖) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint_rhs.sub hint_g.norm) ?_ hT
    intro s hs
    have hunit := isUnit_urabeGreenKernel hA hI t s
    have hF_pos := matrixFrobeniusNorm_pos_of_isUnit hunit
    refine sub_pos.2 ?_
    by_cases hgs : g s = 0
    · rw [hgs, euclidMulVec_zero, norm_zero]
      exact mul_pos hF_pos hB
    · exact (norm_euclidMulVec_lt_matrixFrobeniusNorm hunit hn hgs).trans_le
        (mul_le_mul_of_nonneg_left (hgB s ⟨hs.1.le, hs.2.le⟩) hF_pos.le)
  rw [intervalIntegral.integral_sub hint_rhs hint_g.norm, sub_pos] at hdiff_pos
  calc ‖∫ s in 0..T, euclidMulVec (urabeGreenKernel A T t s) (g s)‖
      ≤ ∫ s in 0..T, ‖euclidMulVec (urabeGreenKernel A T t s) (g s)‖ := hnorm_le
    _ < ∫ s in 0..T, matrixFrobeniusNorm (urabeGreenKernel A T t s) * B := hdiff_pos
    _ = (∫ s in 0..T, matrixFrobeniusNorm (urabeGreenKernel A T t s)) * B :=
        intervalIntegral.integral_mul_const B _
    _ ≤ urabePropagationBound A T * B :=
        mul_le_mul_of_nonneg_right
          (integral_matrixFrobeniusNorm_urabeGreenKernel_le hA hT.le ht) hB.le

/-- **Unconditional strict multidimensional Frobenius bound on `ℝ`:** for continuous `T`-periodic
`A` and `g` (`0 < T`) with `1 - Φ(T)` invertible, `2 ≤ Fintype.card n`, `0 < B`, and
`‖g s‖ ≤ B` on `[0, T]`, `‖urabePeriodicSol A T g t‖ < urabePropagationBound A T * B` for all
`t : ℝ`. -/
theorem norm_urabePeriodicSol_lt {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    (hT : 0 < T) (hAper : Function.Periodic A T) {g : ℝ → EuclideanSpace ℝ n} (hg : Continuous g)
    (hgper : Function.Periodic g T) (hI : IsUnit (1 - TauCeti.dysonSeriesLeft A T))
    (hn : 2 ≤ Fintype.card n) {B : ℝ} (hB : 0 < B)
    (hgB : ∀ s ∈ Set.Icc 0 T, ‖g s‖ ≤ B) (t : ℝ) :
    ‖urabePeriodicSol A T g t‖ < urabePropagationBound A T * B := by
  obtain ⟨t₀, ht₀, heq⟩ := periodic_shift_Ico (periodic_urabePeriodicSol hA hAper hg hgper hI) hT t
  rw [heq]
  exact norm_urabePeriodicSol_lt_on_Icc hA hT hg hI hn hB hgB ⟨ht₀.1, ht₀.2.le⟩

end PropagationBound

end ODE

end
