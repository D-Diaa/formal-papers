module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Infinite-Horizon Stochastic $H_2/H_\infty$ Control: Operators, Filtrations, and Moments

Foundational definitions and theorems for discrete-time stochastic linear time-invariant (SDLTI)
systems with state- and disturbance-dependent multiplicative white noise:
\[
  x_{k+1} = A_1 x_k + B_1 u_k + C_1 v_k + (A_2 x_k + C_2 v_k) \omega_k,
\]
developing the stochastic Lyapunov operators, natural white-noise filtration, $l_\omega^2$ spaces,
and controlled trajectory second-moment propagation in Lean with standard Lean axioms:

1. **Stochastic Lyapunov and closed-loop covariance operators**: `Matrix.stochLyapunovMap` and
   `Matrix.stochClosedLoopOp`, linearity, symmetry, positive-semidefiniteness preservation, Loewner
   monotonicity, and finite-sum contraction criteria (`Matrix.posDef_lyapunov_of_tendsto_zero`).
2. **Natural white-noise filtration and $l_\omega^2$ processes**: `ProbabilityTheory.noiseSigma`,
   `ProbabilityTheory.pastNoiseSigma`, `ProbabilityTheory.noiseFiltration`,
   `ProbabilityTheory.IsIndependentWhiteNoise`, `ProbabilityTheory.IsNoiseNonAnticipative`,
   `ProbabilityTheory.l2ProcessNormSq`, `ProbabilityTheory.IsL2Process`, and a canonical
   Rademacher white-noise sequence on `ULift (ℕ → Bool)`
   (`ProbabilityTheory.exists_isIndependentWhiteNoise`).
3. **Controlled SDLTI trajectories and quadratic moment propagation**:
   `Matrix.stochStateTrajectory`, `Matrix.stochAutTrajectory`, `Matrix.closedLoopDistTraj`,
   non-anticipativity and $L^2$ preservation, exact second-moment step identities, and autonomous
   iterated moment propagation.

## Main declarations

- `Matrix.stochLyapunovMap`, `Matrix.stochClosedLoopOp`, `Matrix.posDef_lyapunov_of_tendsto_zero`.
- `ProbabilityTheory.noiseSigma`, `ProbabilityTheory.pastNoiseSigma`,
  `ProbabilityTheory.noiseFiltration`, `ProbabilityTheory.IsIndependentWhiteNoise`,
  `ProbabilityTheory.IsNoiseNonAnticipative`, `ProbabilityTheory.l2ProcessNormSq`,
  `ProbabilityTheory.IsL2Process`, `ProbabilityTheory.exists_isIndependentWhiteNoise`.
- `Matrix.stochStateTrajectory`, `Matrix.stochAutTrajectory`, `Matrix.closedLoopDistTraj`,
  `Matrix.isNoiseNonAnticipative_stochStateTrajectory`, `Matrix.memLp_stochStateTrajectory`,
  `Matrix.integral_dotProduct_mulVec_stochStateTrajectory_succ`,
  `Matrix.integral_dotProduct_mulVec_stochClosedLoop`,
  `Matrix.integral_dotProduct_mulVec_stochAutTrajectory`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Matrix

/-! ### Private matrix quadratic-form and symmetry helpers -/

section PrivateHelpers

private lemma dotProduct_self_nonneg' {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma dotProduct_self_pos' {n : Type*} [Fintype n] {x : n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (f := fun j ↦ x j * x j) (fun j _ ↦ mul_self_nonneg (x j))
      (Finset.mem_univ i))

private lemma posSemidef_of_isSymm_of_forall_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) :
    S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posDef_of_isSymm_of_forall_pos {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) :
    S.PosDef :=
  PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hS) fun x hx ↦ by
    simpa using h x hx

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) :
    (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma sq_sum_abs_le_card_mul_dotProduct {n : Type*} [Fintype n] (x : n → ℝ) :
    (∑ i : n, |x i|) ^ 2 ≤ (Fintype.card n : ℝ) * (x ⬝ᵥ x) := by
  have hnonneg : 0 ≤ ∑ i : n, ∑ j : n, (|x i| - |x j|) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i : n, ∑ j : n, (|x i| - |x j|) ^ 2) =
      2 * ((Fintype.card n : ℝ) * (x ⬝ᵥ x) - (∑ i : n, |x i|) ^ 2) := by
    have hpt : ∀ i j : n, (|x i| - |x j|) ^ 2 = x i * x i + x j * x j - 2 * (|x i| * |x j|) :=
      fun i j ↦ by nlinarith [sq_abs (x i), sq_abs (x j)]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [dotProduct, sq]
    ring
  linarith

end PrivateHelpers

/-! ### Section 1: Stochastic Lyapunov and closed-loop covariance operators -/

section StochasticLyapunov

variable {n m₁ m₂ : Type*} [Fintype n]

/-- The **autonomous stochastic discrete-time Lyapunov operator**
$\mathcal{T}(A_1, A_2)(P) = A_1^\top P A_1 + A_2^\top P A_2 \in M_n(\mathbb{R})$. -/
def stochLyapunovMap (A₁ A₂ P : Matrix n n ℝ) : Matrix n n ℝ :=
  A₁ᵀ * P * A₁ + A₂ᵀ * P * A₂

/-- Definitional formula for `Matrix.stochLyapunovMap`. -/
theorem stochLyapunovMap_def (A₁ A₂ P : Matrix n n ℝ) :
    stochLyapunovMap A₁ A₂ P = A₁ᵀ * P * A₁ + A₂ᵀ * P * A₂ := rfl

/-- Entrywise evaluation of `Matrix.stochLyapunovMap`. -/
@[simp, grind =]
lemma stochLyapunovMap_apply (A₁ A₂ P : Matrix n n ℝ) (i j : n) :
    stochLyapunovMap A₁ A₂ P i j = (A₁ᵀ * P * A₁ + A₂ᵀ * P * A₂) i j := rfl

/-- Zero matrix preservation of `Matrix.stochLyapunovMap`. -/
@[simp]
lemma stochLyapunovMap_zero (A₁ A₂ : Matrix n n ℝ) :
    stochLyapunovMap A₁ A₂ 0 = 0 := by
  simp [stochLyapunovMap_def]

/-- Additivity of `Matrix.stochLyapunovMap` in `P`. -/
theorem stochLyapunovMap_add (A₁ A₂ P₁ P₂ : Matrix n n ℝ) :
    stochLyapunovMap A₁ A₂ (P₁ + P₂) =
      stochLyapunovMap A₁ A₂ P₁ + stochLyapunovMap A₁ A₂ P₂ := by
  simp only [stochLyapunovMap_def, Matrix.mul_add, Matrix.add_mul]
  abel

/-- Scalar homogeneity of `Matrix.stochLyapunovMap` in `P`. -/
theorem stochLyapunovMap_smul (A₁ A₂ : Matrix n n ℝ) (c : ℝ) (P : Matrix n n ℝ) :
    stochLyapunovMap A₁ A₂ (c • P) = c • stochLyapunovMap A₁ A₂ P := by
  simp only [stochLyapunovMap_def, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- Subtraction law for `Matrix.stochLyapunovMap` in `P`. -/
theorem stochLyapunovMap_sub (A₁ A₂ P₁ P₂ : Matrix n n ℝ) :
    stochLyapunovMap A₁ A₂ (P₁ - P₂) =
      stochLyapunovMap A₁ A₂ P₁ - stochLyapunovMap A₁ A₂ P₂ := by
  simp only [stochLyapunovMap_def, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Symmetry preservation for `Matrix.stochLyapunovMap`. -/
theorem isSymm_stochLyapunovMap (A₁ A₂ : Matrix n n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) :
    (stochLyapunovMap A₁ A₂ P).IsSymm :=
  (isSymm_transpose_mul_mul A₁ hP).add (isSymm_transpose_mul_mul A₂ hP)

/-- Positive semidefiniteness preservation for `Matrix.stochLyapunovMap`. -/
theorem posSemidef_stochLyapunovMap (A₁ A₂ : Matrix n n ℝ) {P : Matrix n n ℝ}
    (hP : P.PosSemidef) : (stochLyapunovMap A₁ A₂ P).PosSemidef :=
  (posSemidef_transpose_mul_mul A₁ hP).add (posSemidef_transpose_mul_mul A₂ hP)

/-- Quadratic form evaluation of `Matrix.stochLyapunovMap`. -/
theorem dotProduct_stochLyapunovMap_mulVec (A₁ A₂ P : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (stochLyapunovMap A₁ A₂ P *ᵥ x) =
      (A₁ *ᵥ x) ⬝ᵥ (P *ᵥ (A₁ *ᵥ x)) + (A₂ *ᵥ x) ⬝ᵥ (P *ᵥ (A₂ *ᵥ x)) := by
  rw [stochLyapunovMap_def, add_mulVec, dotProduct_add,
    dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_mul_mulVec]

/-- Iterated `stochLyapunovMap` preserves symmetry. -/
theorem isSymm_iterate_stochLyapunovMap (A₁ A₂ : Matrix n n ℝ) {P : Matrix n n ℝ}
    (hP : P.IsSymm) (k : ℕ) : ((stochLyapunovMap A₁ A₂)^[k] P).IsSymm := by
  induction k with
  | zero => exact hP
  | succ k ih => rw [Function.iterate_succ_apply']; exact isSymm_stochLyapunovMap A₁ A₂ ih

/-- Iterated `stochLyapunovMap` preserves positive semidefiniteness. -/
theorem posSemidef_iterate_stochLyapunovMap (A₁ A₂ : Matrix n n ℝ) {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (k : ℕ) : ((stochLyapunovMap A₁ A₂)^[k] P).PosSemidef := by
  induction k with
  | zero => exact hP
  | succ k ih => rw [Function.iterate_succ_apply']; exact posSemidef_stochLyapunovMap A₁ A₂ ih

/-- Iterated `stochLyapunovMap` is additive in `P`. -/
theorem iterate_stochLyapunovMap_add (A₁ A₂ P₁ P₂ : Matrix n n ℝ) (k : ℕ) :
    (stochLyapunovMap A₁ A₂)^[k] (P₁ + P₂) =
      (stochLyapunovMap A₁ A₂)^[k] P₁ + (stochLyapunovMap A₁ A₂)^[k] P₂ := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply', ih, stochLyapunovMap_add]

/-- Iterated `stochLyapunovMap` is homogeneous in `P`. -/
theorem iterate_stochLyapunovMap_smul (A₁ A₂ : Matrix n n ℝ) (c : ℝ) (P : Matrix n n ℝ)
    (k : ℕ) :
    (stochLyapunovMap A₁ A₂)^[k] (c • P) = c • (stochLyapunovMap A₁ A₂)^[k] P := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply', ih, stochLyapunovMap_smul]

/-- Iterated `stochLyapunovMap` preserves Loewner dominance. -/
theorem posSemidef_iterate_stochLyapunovMap_sub (A₁ A₂ : Matrix n n ℝ)
    {P₁ P₂ : Matrix n n ℝ} (h : (P₂ - P₁).PosSemidef) (k : ℕ) :
    ((stochLyapunovMap A₁ A₂)^[k] P₂ - (stochLyapunovMap A₁ A₂)^[k] P₁).PosSemidef := by
  have heq : P₂ = P₁ + (P₂ - P₁) := (add_sub_cancel P₁ P₂).symm
  rw [heq, iterate_stochLyapunovMap_add, add_sub_cancel_left]
  exact posSemidef_iterate_stochLyapunovMap A₁ A₂ h k

/-- Telescoping sum identity for `stochLyapunovMap` iterates. -/
theorem stochLyapunovMap_sum_range_sub (A₁ A₂ P : Matrix n n ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (stochLyapunovMap A₁ A₂)^[k] P) -
        stochLyapunovMap A₁ A₂ (∑ k ∈ Finset.range N, (stochLyapunovMap A₁ A₂)^[k] P) =
      P - (stochLyapunovMap A₁ A₂)^[N] P := by
  have hlin : stochLyapunovMap A₁ A₂ (∑ k ∈ Finset.range N, (stochLyapunovMap A₁ A₂)^[k] P) =
      ∑ k ∈ Finset.range N, (stochLyapunovMap A₁ A₂)^[k + 1] P := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, stochLyapunovMap_add, ih, Finset.sum_range_succ,
        Function.iterate_succ_apply']
  rw [hlin]
  simpa using (Finset.sum_range_sub' (fun k ↦ (stochLyapunovMap A₁ A₂)^[k] P) N)

/-- If `(stochLyapunovMap A₁ A₂)^[k] 1 → 0` entrywise as `k → ∞`, then there exists `P > 0`
satisfying the strict stochastic Lyapunov inequality `P - stochLyapunovMap A₁ A₂ P > 0`. -/
theorem posDef_lyapunov_of_tendsto_zero [DecidableEq n] (A₁ A₂ : Matrix n n ℝ)
    (htend : Tendsto (fun k : ℕ ↦ (stochLyapunovMap A₁ A₂)^[k] 1) atTop (𝓝 0)) :
    ∃ P : Matrix n n ℝ, P.PosDef ∧ (P - stochLyapunovMap A₁ A₂ P).PosDef := by
  have hpi : ∀ i j : n,
      Tendsto (fun k : ℕ ↦ ((stochLyapunovMap A₁ A₂)^[k] 1) i j) atTop (𝓝 0) :=
    fun i j ↦ (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend i) j)
  let c : ℝ := 1 / (2 * ((Fintype.card n : ℝ) + 1))
  have hc_pos : 0 < c := by positivity
  have hev : ∀ i j : n,
      ∀ᶠ k : ℕ in atTop, |((stochLyapunovMap A₁ A₂)^[k] 1) i j| ≤ c := fun i j ↦ by
    have hball := (hpi i j).eventually (Metric.ball_mem_nhds (0 : ℝ) hc_pos)
    filter_upwards [hball] with k hk
    simpa [Real.dist_eq] using hk.le
  have hall : ∀ᶠ k : ℕ in atTop,
      ∀ i j : n, |((stochLyapunovMap A₁ A₂)^[k] 1) i j| ≤ c :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hev i j
  obtain ⟨N, hN, hN_ge⟩ := (hall.and (eventually_ge_atTop 1)).exists
  let P : Matrix n n ℝ := ∑ k ∈ Finset.range N, (stochLyapunovMap A₁ A₂)^[k] 1
  have hP_symm : P.IsSymm := by
    rw [IsSymm, transpose_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      (isSymm_iterate_stochLyapunovMap A₁ A₂ isSymm_one k).eq
  have hP_posDef : P.PosDef := by
    refine posDef_of_isSymm_of_forall_pos hP_symm fun x hx ↦ ?_
    have hsplit : P = 1 + ∑ k ∈ Finset.Ico 1 N, (stochLyapunovMap A₁ A₂)^[k] 1 := by
      have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      dsimp [P]
      rw [hrange, Finset.sum_insert (by simp)]
      simp
    rw [hsplit, add_mulVec, dotProduct_add, one_mulVec]
    have hpos1 : 0 < x ⬝ᵥ x := dotProduct_self_pos' hx
    have hnonneg2 :
        0 ≤ x ⬝ᵥ ((∑ k ∈ Finset.Ico 1 N, (stochLyapunovMap A₁ A₂)^[k] 1) *ᵥ x) := by
      rw [sum_mulVec, dotProduct_sum]
      exact Finset.sum_nonneg fun k _ ↦
        posSemidef_quad_nonneg (posSemidef_iterate_stochLyapunovMap A₁ A₂ PosDef.one.posSemidef k) x
    linarith
  have hdiff_symm : (P - stochLyapunovMap A₁ A₂ P).IsSymm :=
    hP_symm.sub (isSymm_stochLyapunovMap A₁ A₂ hP_symm)
  refine ⟨P, hP_posDef, posDef_of_isSymm_of_forall_pos hdiff_symm fun x hx ↦ ?_⟩
  rw [stochLyapunovMap_sum_range_sub A₁ A₂ 1 N, sub_mulVec, dotProduct_sub, one_mulVec]
  have hbound : x ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[N] 1 *ᵥ x) ≤ (1 / 2 : ℝ) * (x ⬝ᵥ x) := by
    have hpt : x ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[N] 1 *ᵥ x) =
        ∑ i : n, ∑ j : n, ((stochLyapunovMap A₁ A₂)^[N] 1) i j * (x i * x j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hle1 : (∑ i : n, ∑ j : n, ((stochLyapunovMap A₁ A₂)^[N] 1) i j * (x i * x j)) ≤
        ∑ i : n, ∑ j : n, c * (|x i| * |x j|) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have habs : ((stochLyapunovMap A₁ A₂)^[N] 1) i j * (x i * x j) ≤
          |((stochLyapunovMap A₁ A₂)^[N] 1) i j| * (|x i| * |x j|) := by
        rw [← abs_mul, ← abs_mul]; exact le_abs_self _
      exact habs.trans (mul_le_mul_of_nonneg_right (hN i j) (by positivity))
    have hle2 : (∑ i : n, ∑ j : n, c * (|x i| * |x j|)) = c * (∑ i : n, |x i|) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hc_card : c * (Fintype.card n : ℝ) ≤ 1 / 2 := by
      dsimp [c]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc x ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[N] 1 *ᵥ x)
        = ∑ i : n, ∑ j : n, ((stochLyapunovMap A₁ A₂)^[N] 1) i j * (x i * x j) := hpt
      _ ≤ ∑ i : n, ∑ j : n, c * (|x i| * |x j|) := hle1
      _ = c * (∑ i : n, |x i|) ^ 2 := hle2
      _ ≤ c * ((Fintype.card n : ℝ) * (x ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left (sq_sum_abs_le_card_mul_dotProduct x) hc_pos.le
      _ = (c * (Fintype.card n : ℝ)) * (x ⬝ᵥ x) := by ring
      _ ≤ (1 / 2 : ℝ) * (x ⬝ᵥ x) :=
          mul_le_mul_of_nonneg_right hc_card (dotProduct_self_nonneg' x)
  linarith [dotProduct_self_pos' hx]

/-- The **closed-loop covariance propagation operator** $\mathcal{A}(X, Y_1, Y_2)$:
\[
  \mathcal{A}(X, Y_1, Y_2) = (A_1 + B_1 Y_2 + C_1 Y_1)^\top X (A_1 + B_1 Y_2 + C_1 Y_1)
    + (A_2 + C_2 Y_1)^\top X (A_2 + C_2 Y_1).
\] -/
def stochClosedLoopOp [Fintype m₁] [Fintype m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (X : Matrix n n ℝ) (Y₁ : Matrix m₂ n ℝ) (Y₂ : Matrix m₁ n ℝ) : Matrix n n ℝ :=
  stochLyapunovMap (A₁ + B₁ * Y₂ + C₁ * Y₁) (A₂ + C₂ * Y₁) X

/-- Definitional formula for `Matrix.stochClosedLoopOp`. -/
theorem stochClosedLoopOp_def [Fintype m₁] [Fintype m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (X : Matrix n n ℝ) (Y₁ : Matrix m₂ n ℝ) (Y₂ : Matrix m₁ n ℝ) :
    stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ X Y₁ Y₂ =
      (A₁ + B₁ * Y₂ + C₁ * Y₁)ᵀ * X * (A₁ + B₁ * Y₂ + C₁ * Y₁) +
        (A₂ + C₂ * Y₁)ᵀ * X * (A₂ + C₂ * Y₁) := rfl

/-- Entrywise evaluation of `Matrix.stochClosedLoopOp`. -/
@[simp, grind =]
lemma stochClosedLoopOp_apply [Fintype m₁] [Fintype m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (X : Matrix n n ℝ) (Y₁ : Matrix m₂ n ℝ) (Y₂ : Matrix m₁ n ℝ) (i j : n) :
    stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ X Y₁ Y₂ i j =
      ((A₁ + B₁ * Y₂ + C₁ * Y₁)ᵀ * X * (A₁ + B₁ * Y₂ + C₁ * Y₁) +
        (A₂ + C₂ * Y₁)ᵀ * X * (A₂ + C₂ * Y₁)) i j := rfl

/-- Symmetry preservation of `Matrix.stochClosedLoopOp`. -/
theorem isSymm_stochClosedLoopOp [Fintype m₁] [Fintype m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) (Y₁ : Matrix m₂ n ℝ) (Y₂ : Matrix m₁ n ℝ) :
    (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ X Y₁ Y₂).IsSymm :=
  isSymm_stochLyapunovMap _ _ hX

/-- Positive semidefiniteness preservation of `Matrix.stochClosedLoopOp`. -/
theorem posSemidef_stochClosedLoopOp [Fintype m₁] [Fintype m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (Y₁ : Matrix m₂ n ℝ) (Y₂ : Matrix m₁ n ℝ) :
    (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ X Y₁ Y₂).PosSemidef :=
  posSemidef_stochLyapunovMap _ _ hX

/-- Additivity of `Matrix.stochClosedLoopOp` in `X`. -/
theorem stochClosedLoopOp_add [Fintype m₁] [Fintype m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (X₁ X₂ : Matrix n n ℝ) (Y₁ : Matrix m₂ n ℝ) (Y₂ : Matrix m₁ n ℝ) :
    stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ (X₁ + X₂) Y₁ Y₂ =
      stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ X₁ Y₁ Y₂ +
        stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ X₂ Y₁ Y₂ :=
  stochLyapunovMap_add _ _ X₁ X₂

/-- Subtraction of `Matrix.stochClosedLoopOp` in `X`. -/
theorem stochClosedLoopOp_sub [Fintype m₁] [Fintype m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (X₁ X₂ : Matrix n n ℝ) (Y₁ : Matrix m₂ n ℝ) (Y₂ : Matrix m₁ n ℝ) :
    stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ (X₁ - X₂) Y₁ Y₂ =
      stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ X₁ Y₁ Y₂ -
        stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ X₂ Y₁ Y₂ :=
  stochLyapunovMap_sub _ _ X₁ X₂

end StochasticLyapunov

end Matrix

/-! ### Section 2: Natural white-noise filtration and non-anticipative $l_\omega^2$ processes -/

namespace ProbabilityTheory

section FiltrationAndProcesses

/-- The $\sigma$-algebra $\mathcal{F}_k = \sigma(\omega_s : 0 \le s \le k)$ generated by the noise
process up to time `k`. -/
@[instance_reducible]
def noiseSigma {Ω : Type*} (ω : ℕ → Ω → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ s ∈ Finset.range (k + 1), MeasurableSpace.comap (ω s) inferInstance

/-- Definitional formula for `ProbabilityTheory.noiseSigma`. -/
theorem noiseSigma_def {Ω : Type*} (ω : ℕ → Ω → ℝ) (k : ℕ) :
    noiseSigma ω k = ⨆ s ∈ Finset.range (k + 1), MeasurableSpace.comap (ω s) inferInstance := rfl

/-- The pre-$k$ $\sigma$-algebra $\mathcal{F}_{k-1}$ generated by $\{\omega_s : 0 \le s < k\}$,
equal to `⊥` (`\{\emptyset, \Omega\}`) at `k = 0`. -/
@[instance_reducible]
def pastNoiseSigma {Ω : Type*} (ω : ℕ → Ω → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ s ∈ Finset.range k, MeasurableSpace.comap (ω s) inferInstance

/-- Definitional formula for `ProbabilityTheory.pastNoiseSigma`. -/
theorem pastNoiseSigma_def {Ω : Type*} (ω : ℕ → Ω → ℝ) (k : ℕ) :
    pastNoiseSigma ω k = ⨆ s ∈ Finset.range k, MeasurableSpace.comap (ω s) inferInstance := rfl

/-- At `k = 0`, `pastNoiseSigma ω 0` is the trivial $\sigma$-algebra `⊥`. -/
@[simp]
lemma pastNoiseSigma_zero {Ω : Type*} (ω : ℕ → Ω → ℝ) : pastNoiseSigma ω 0 = ⊥ := by
  simp [pastNoiseSigma_def]

/-- At `k + 1`, `pastNoiseSigma ω (k + 1)` equals `noiseSigma ω k`. -/
@[simp]
lemma pastNoiseSigma_succ {Ω : Type*} (ω : ℕ → Ω → ℝ) (k : ℕ) :
    pastNoiseSigma ω (k + 1) = noiseSigma ω k := rfl

/-- Monotonicity of `pastNoiseSigma ω`. -/
theorem monotone_pastNoiseSigma {Ω : Type*} (ω : ℕ → Ω → ℝ) : Monotone (pastNoiseSigma ω) := by
  intro i j hij
  exact iSup₂_le fun s hs ↦ le_iSup₂_of_le s
    (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hs) hij)) le_rfl

/-- Monotonicity of `noiseSigma ω`. -/
theorem monotone_noiseSigma {Ω : Type*} (ω : ℕ → Ω → ℝ) : Monotone (noiseSigma ω) :=
  fun _ _ hij ↦ monotone_pastNoiseSigma ω (Nat.add_le_add_right hij 1)

/-- Each `pastNoiseSigma ω k` is a sub-$\sigma$-algebra of the ambient `MeasurableSpace Ω`
when every `ω s` is measurable. -/
theorem pastNoiseSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ω : ℕ → Ω → ℝ) (hω : ∀ s, Measurable (ω s)) (k : ℕ) :
    pastNoiseSigma ω k ≤ mΩ :=
  iSup₂_le fun s _ ↦ (hω s).comap_le

/-- The natural discrete-time **noise filtration** `Filtration ℕ mΩ` generated by a measurable
noise sequence `ω : ℕ → Ω → ℝ`. -/
private def noiseFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ω : ℕ → Ω → ℝ) (hω : ∀ s, Measurable (ω s)) :
    MeasureTheory.Filtration ℕ mΩ where
  seq := noiseSigma ω
  mono' := monotone_noiseSigma ω
  le' k := pastNoiseSigma_le ω hω (k + 1)

/-- A sequence `ω : ℕ → Ω → ℝ` is an **independent wide-sense stationary white noise** process on
`(Ω, μ)` if `μ` is a probability measure, the coordinates `ω k` are mutually independent,
measurable, square-integrable, zero-mean, and unit-variance. -/
def IsIndependentWhiteNoise {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ω : ℕ → Ω → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ k, Measurable (ω k)) ∧
    iIndepFun ω μ ∧
    (∀ k, MemLp (ω k) 2 μ) ∧
    (∀ k, ∫ a, ω k a ∂μ = 0) ∧
    (∀ s k, ∫ a, ω s a * ω k a ∂μ = if s = k then 1 else 0)

/-- Definitional unfolding of `ProbabilityTheory.IsIndependentWhiteNoise`. -/
theorem isIndependentWhiteNoise_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ω : ℕ → Ω → ℝ) :
    IsIndependentWhiteNoise μ ω = (IsProbabilityMeasure μ ∧ (∀ k, Measurable (ω k)) ∧
      iIndepFun ω μ ∧ (∀ k, MemLp (ω k) 2 μ) ∧ (∀ k, ∫ a, ω k a ∂μ = 0) ∧
      (∀ s k, ∫ a, ω s a * ω k a ∂μ = if s = k then 1 else 0)) := rfl

/-- Characterization of `ProbabilityTheory.IsIndependentWhiteNoise` where off-diagonal
orthogonality is derived automatically from mutual independence and zero mean. -/
theorem isIndependentWhiteNoise_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} :
    IsIndependentWhiteNoise μ ω ↔
      IsProbabilityMeasure μ ∧ (∀ k, Measurable (ω k)) ∧ iIndepFun ω μ ∧
        (∀ k, MemLp (ω k) 2 μ) ∧ (∀ k, ∫ a, ω k a ∂μ = 0) ∧
        (∀ k, ∫ a, ω k a * ω k a ∂μ = 1) := by
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, fun k ↦ by simpa using h6 k k⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, fun s k ↦ ?_⟩⟩
  by_cases hsk : s = k
  · subst hsk; simp [h6 s]
  · simp only [hsk, ↓reduceIte]
    rw [(h3.indepFun hsk).integral_fun_mul_eq_mul_integral
      (h4 s).aestronglyMeasurable (h4 k).aestronglyMeasurable, h5 s, zero_mul]

/-- Under `IsIndependentWhiteNoise μ ω`, the innovation `ω k` is independent of the past
$\sigma$-algebra `pastNoiseSigma ω k`. -/
theorem IsIndependentWhiteNoise.indep_pastNoiseSigma {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (k : ℕ) :
    Indep (MeasurableSpace.comap (ω k) inferInstance) (pastNoiseSigma ω k) μ := by
  rcases hω with ⟨_, hmeas, hindep, _, _, _⟩
  have hle : ∀ i : ℕ, MeasurableSpace.comap (ω i) inferInstance ≤ mΩ :=
    fun i ↦ (hmeas i).comap_le
  have hdisj : Disjoint ({k} : Set ℕ) (Finset.range k : Set ℕ) := by simp
  have hi := indep_iSup_of_disjoint hle hindep.iIndep hdisj
  simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left, Finset.mem_coe, pastNoiseSigma_def] using hi

/-- Under `IsIndependentWhiteNoise μ ω`, any random variable measurable with respect to
`pastNoiseSigma ω k` is independent of `ω k`. -/
theorem IsIndependentWhiteNoise.indepFun_of_measurable_past {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) {k : ℕ}
    {Y : Ω → α} (hY : Measurable[pastNoiseSigma ω k] Y) :
    (ω k) ⟂ᵢ[μ] Y := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (hω.indep_pastNoiseSigma k) hY.comap_le

/-- A stochastic vector process `φ : ℕ → Ω → r → ℝ` is **non-anticipative** with respect to `ω`
if `φ k` is `pastNoiseSigma ω k`-measurable for every `k : ℕ`. -/
def IsNoiseNonAnticipative {Ω r : Type*} (ω : ℕ → Ω → ℝ) (φ : ℕ → Ω → r → ℝ) : Prop :=
  ∀ k : ℕ, Measurable[pastNoiseSigma ω k] (φ k)

/-- Definitional formula for `ProbabilityTheory.IsNoiseNonAnticipative`. -/
theorem isNoiseNonAnticipative_def {Ω r : Type*} (ω : ℕ → Ω → ℝ) (φ : ℕ → Ω → r → ℝ) :
    IsNoiseNonAnticipative ω φ = ∀ k : ℕ, Measurable[pastNoiseSigma ω k] (φ k) := rfl

/-- Coordinatewise characterization of `ProbabilityTheory.IsNoiseNonAnticipative`. -/
@[simp, grind =]
theorem isNoiseNonAnticipative_iff {Ω r : Type*} (ω : ℕ → Ω → ℝ) (φ : ℕ → Ω → r → ℝ) :
    IsNoiseNonAnticipative ω φ ↔
      ∀ (k : ℕ) (i : r), Measurable[pastNoiseSigma ω k] (fun a ↦ φ k a i) :=
  forall_congr' fun k ↦ @measurable_pi_iff Ω r (fun _ ↦ ℝ) (pastNoiseSigma ω k) _ (φ k)

/-- Any deterministic sequence defines a non-anticipative process. -/
theorem isNoiseNonAnticipative_const {Ω r : Type*} (ω : ℕ → Ω → ℝ) (φ : ℕ → r → ℝ) :
    IsNoiseNonAnticipative ω (fun k _ ↦ φ k) :=
  fun k ↦ @measurable_const (r → ℝ) Ω _ (pastNoiseSigma ω k) (φ k)

/-- The squared $l_\omega^2(\mathcal{N}_+, \mathbb{R}^r)$ norm
$\sum_{k=0}^\infty \mathbb{E}[\|\phi_k\|^2]$ of a vector-valued stochastic process. -/
noncomputable def l2ProcessNormSq {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    (μ : Measure Ω) (φ : ℕ → Ω → r → ℝ) : ℝ :=
  ∑' k : ℕ, ∫ a, φ k a ⬝ᵥ φ k a ∂μ

/-- Definitional formula for `ProbabilityTheory.l2ProcessNormSq`. -/
theorem l2ProcessNormSq_def {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    (μ : Measure Ω) (φ : ℕ → Ω → r → ℝ) :
    l2ProcessNormSq μ φ = ∑' k : ℕ, ∫ a, φ k a ⬝ᵥ φ k a ∂μ := rfl

/-- Non-negativity of `ProbabilityTheory.l2ProcessNormSq`. -/
theorem l2ProcessNormSq_nonneg {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    (μ : Measure Ω) (φ : ℕ → Ω → r → ℝ) :
    0 ≤ l2ProcessNormSq μ φ :=
  tsum_nonneg fun k ↦ integral_nonneg fun a ↦
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (φ k a i)

/-- Membership in $l_\omega^2(\mathcal{N}_+, \mathbb{R}^r)$: `φ` is non-anticipative,
coordinatewise square-integrable at every step, and has summable expected squared Euclidean norm. -/
def IsL2Process {Ω r : Type*} [MeasurableSpace Ω] [Fintype r] (μ : Measure Ω) (ω : ℕ → Ω → ℝ)
    (φ : ℕ → Ω → r → ℝ) : Prop :=
  IsNoiseNonAnticipative ω φ ∧
    (∀ (k : ℕ) (i : r), MemLp (fun a ↦ φ k a i) 2 μ) ∧
    Summable (fun k : ℕ ↦ ∫ a, φ k a ⬝ᵥ φ k a ∂μ)

/-- Definitional formula for `ProbabilityTheory.IsL2Process`. -/
theorem isL2Process_def {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    (μ : Measure Ω) (ω : ℕ → Ω → ℝ) (φ : ℕ → Ω → r → ℝ) :
    IsL2Process μ ω φ = (IsNoiseNonAnticipative ω φ ∧
      (∀ (k : ℕ) (i : r), MemLp (fun a ↦ φ k a i) 2 μ) ∧
      Summable (fun k : ℕ ↦ ∫ a, φ k a ⬝ᵥ φ k a ∂μ)) := rfl

/-- Unfolding equivalence for `ProbabilityTheory.IsL2Process`. -/
theorem isL2Process_iff {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    (μ : Measure Ω) (ω : ℕ → Ω → ℝ) (φ : ℕ → Ω → r → ℝ) :
    IsL2Process μ ω φ ↔
      IsNoiseNonAnticipative ω φ ∧
        (∀ (k : ℕ) (i : r), MemLp (fun a ↦ φ k a i) 2 μ) ∧
        Summable (fun k : ℕ ↦ ∫ a, φ k a ⬝ᵥ φ k a ∂μ) := Iff.rfl

/-- Zero process belongs to $l_\omega^2(\mathcal{N}_+, \mathbb{R}^r)$. -/
theorem isL2Process_zero {Ω r : Type*} [MeasurableSpace Ω] [Fintype r]
    (μ : Measure Ω) (ω : ℕ → Ω → ℝ) :
    IsL2Process μ ω (0 : ℕ → Ω → r → ℝ) :=
  ⟨fun k ↦ @measurable_const (r → ℝ) Ω _ (pastNoiseSigma ω k) 0, fun _ _ ↦ MemLp.zero, by simp⟩

/-- Canonical Rademacher white-noise sequence on `ULift.{u} (ℕ → Bool)`, proving that
`IsIndependentWhiteNoise` is inhabited in every universe `u` with standard Lean axioms. -/
theorem exists_isIndependentWhiteNoise.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ω : ℕ → Ω → ℝ),
      IsIndependentWhiteNoise μ ω := by
  let μ₀ : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
  have hμ₀ : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  let μseq : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let rademacher : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ω₀ : ℕ → (ℕ → Bool) → ℝ := fun k a ↦ rademacher (a k)
  let Ω : Type u := ULift.{u, 0} (ℕ → Bool)
  let μ : Measure Ω := Measure.map ULift.up μseq
  let ω : ℕ → Ω → ℝ := fun k a ↦ rademacher (a.down k)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply measurable_up MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hω_meas : ∀ k, Measurable (ω k) := fun k ↦
    (measurable_of_countable rademacher).comp ((measurable_pi_apply k).comp measurable_down)
  refine ⟨Ω, inferInstance, μ, ω,
    isIndependentWhiteNoise_iff.mpr ⟨hμ_prob, hω_meas, ?_, ?_, ?_, ?_⟩⟩
  · have hind₀ : iIndepFun ω₀ μseq :=
      iIndepFun_infinitePi (fun _ ↦ measurable_of_countable rademacher)
    have hω₀_meas : ∀ k, Measurable (ω₀ k) := fun k ↦
      (measurable_of_countable rademacher).comp (measurable_pi_apply k)
    have hmap_all : μ.map (fun a k ↦ ω k a) = μseq.map (fun a k ↦ ω₀ k a) := by
      dsimp only [μ]
      rw [Measure.map_map (measurable_pi_iff.mpr fun k ↦ hω_meas k) measurable_up]
      rfl
    have hmap_each : (fun k ↦ μ.map (ω k)) = fun k ↦ μseq.map (ω₀ k) := by
      ext1 k
      dsimp only [μ]
      rw [Measure.map_map (hω_meas k) measurable_up]
      rfl
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hω_meas, hmap_all, hmap_each]
    exact hind₀.map_fun_eq_infinitePi_map hω₀_meas
  · refine fun k ↦ MemLp.of_bound (hω_meas k).aestronglyMeasurable 1 (ae_of_all μ fun a ↦ ?_)
    dsimp [ω, rademacher]; split_ifs <;> norm_num
  · intro k
    have hint_up : ∫ a, ω k a ∂μ = ∫ b, ω₀ k b ∂μseq := by
      dsimp only [μ]
      rw [integral_map measurable_up.aemeasurable (hω_meas k).aestronglyMeasurable]
    have hint : ∫ b, rademacher (b k) ∂μseq = ∫ b, rademacher b ∂μ₀ := by
      rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) k,
        integral_map (measurable_pi_apply k).aemeasurable
          (measurable_of_countable rademacher).aestronglyMeasurable]
    rw [hint_up, show (∫ b, ω₀ k b ∂μseq) = ∫ b, rademacher b ∂μ₀ from hint]
    simp only [μ₀, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac]
    norm_num [rademacher]
  · intro k
    have hsq : (fun a ↦ ω k a * ω k a) = fun _ ↦ (1 : ℝ) := by
      ext a; dsimp [ω, rademacher]; split_ifs <;> norm_num
    simp [hsq]

end FiltrationAndProcesses

end ProbabilityTheory

/-! ### Section 3: Controlled and autonomous SDLTI state trajectories and moments -/

namespace Matrix

section StateTrajectories

variable {Ω : Type*} {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]

/-- Controlled state trajectory $x_k(\omega)$ of the SDLTI system
$x_{k+1} = A_1 x_k + B_1 u_k + C_1 v_k + (A_2 x_k + C_2 v_k)\omega_k$ initialized at deterministic
state `x₀`. -/
def stochStateTrajectory (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) : ℕ → Ω → n → ℝ
  | 0, _ => x₀
  | k + 1, a =>
      let xk := stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v k a
      A₁ *ᵥ xk + B₁ *ᵥ u k a + C₁ *ᵥ v k a + ω k a • (A₂ *ᵥ xk + C₂ *ᵥ v k a)

/-- Unfolding at time `0` for `Matrix.stochStateTrajectory`. -/
@[simp]
lemma stochStateTrajectory_zero (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) :
    stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v 0 = fun _ ↦ x₀ := rfl

/-- Unfolding at time `k + 1` for `Matrix.stochStateTrajectory`. -/
@[simp]
lemma stochStateTrajectory_succ (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ)
    (u : ℕ → Ω → m₁ → ℝ) (v : ℕ → Ω → m₂ → ℝ) (k : ℕ) (a : Ω) :
    stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v (k + 1) a =
      let xk := stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v k a
      A₁ *ᵥ xk + B₁ *ᵥ u k a + C₁ *ᵥ v k a + ω k a • (A₂ *ᵥ xk + C₂ *ᵥ v k a) := rfl

/-- Autonomous SDLTI state trajectory $x_{k+1} = A_1 x_k + A_2 x_k \omega_k$ initialized at `x₀`. -/
def stochAutTrajectory (A₁ A₂ : Matrix n n ℝ) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ) :
    ℕ → Ω → n → ℝ
  | 0, _ => x₀
  | k + 1, a =>
      let xk := stochAutTrajectory A₁ A₂ ω x₀ k a
      A₁ *ᵥ xk + ω k a • (A₂ *ᵥ xk)

/-- Unfolding at time `0` for `Matrix.stochAutTrajectory`. -/
@[simp]
lemma stochAutTrajectory_zero (A₁ A₂ : Matrix n n ℝ) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ) :
    stochAutTrajectory A₁ A₂ ω x₀ 0 = fun _ ↦ x₀ := rfl

/-- Unfolding at time `k + 1` for `Matrix.stochAutTrajectory`. -/
@[simp]
lemma stochAutTrajectory_succ (A₁ A₂ : Matrix n n ℝ) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ)
    (k : ℕ) (a : Ω) :
    stochAutTrajectory A₁ A₂ ω x₀ (k + 1) a =
      A₁ *ᵥ stochAutTrajectory A₁ A₂ ω x₀ k a +
        ω k a • (A₂ *ᵥ stochAutTrajectory A₁ A₂ ω x₀ k a) := rfl

/-- Identification of `stochAutTrajectory` with zero-input `stochStateTrajectory`. -/
theorem stochAutTrajectory_eq_stochStateTrajectory (A₁ A₂ : Matrix n n ℝ)
    (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ) (ω : ℕ → Ω → ℝ) (x₀ : n → ℝ) :
    stochAutTrajectory A₁ A₂ ω x₀ =
      stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ 0 0 := by
  ext k a i
  induction k generalizing a i with
  | zero => rfl
  | succ k ih =>
    have hxk : stochAutTrajectory A₁ A₂ ω x₀ k a =
        stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ 0 0 k a :=
      funext fun j ↦ ih a j
    simp [stochAutTrajectory_succ, stochStateTrajectory_succ, hxk]

/-- Closed-loop state trajectory under linear state feedback $u_k = K_2 x_k$ and disturbance
$v_k$. -/
def closedLoopDistTraj (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (ω : ℕ → Ω → ℝ) (K₂ : Matrix m₁ n ℝ)
    (x₀ : n → ℝ) (v : ℕ → Ω → m₂ → ℝ) : ℕ → Ω → n → ℝ
  | 0, _ => x₀
  | k + 1, a =>
      let xk := closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ v k a
      (A₁ + B₁ * K₂) *ᵥ xk + C₁ *ᵥ v k a + ω k a • (A₂ *ᵥ xk + C₂ *ᵥ v k a)

/-- Unfolding at time `0` for `Matrix.closedLoopDistTraj`. -/
@[simp]
lemma closedLoopDistTraj_zero (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (ω : ℕ → Ω → ℝ) (K₂ : Matrix m₁ n ℝ)
    (x₀ : n → ℝ) (v : ℕ → Ω → m₂ → ℝ) :
    closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ v 0 = fun _ ↦ x₀ := rfl

/-- Unfolding at time `k + 1` for `Matrix.closedLoopDistTraj`. -/
@[simp]
lemma closedLoopDistTraj_succ (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (ω : ℕ → Ω → ℝ) (K₂ : Matrix m₁ n ℝ)
    (x₀ : n → ℝ) (v : ℕ → Ω → m₂ → ℝ) (k : ℕ) (a : Ω) :
    closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ v (k + 1) a =
      let xk := closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ v k a
      (A₁ + B₁ * K₂) *ᵥ xk + C₁ *ᵥ v k a + ω k a • (A₂ *ᵥ xk + C₂ *ᵥ v k a) := rfl

/-- Equivalence between `closedLoopDistTraj` and `stochStateTrajectory` with $u_k = K_2 x_k$. -/
theorem closedLoopDistTraj_eq_stochStateTrajectory (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (ω : ℕ → Ω → ℝ) (K₂ : Matrix m₁ n ℝ)
    (x₀ : n → ℝ) (v : ℕ → Ω → m₂ → ℝ) :
    let x := closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ v
    x = stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ (fun k a ↦ K₂ *ᵥ x k a) v := by
  intro x
  ext k a i
  induction k generalizing a i with
  | zero => rfl
  | succ k ih =>
    have hxk : x k a =
        stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ (fun k a ↦ K₂ *ᵥ x k a) v k a :=
      funext fun j ↦ ih a j
    simp only [x, closedLoopDistTraj_succ, stochStateTrajectory_succ, ← hxk]
    rw [add_mulVec, mulVec_mulVec]

/-- When $v = 0$, `closedLoopDistTraj` reduces to `stochAutTrajectory (A₁ + B₁ * K₂) A₂`. -/
theorem closedLoopDistTraj_zero_dist (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (ω : ℕ → Ω → ℝ) (K₂ : Matrix m₁ n ℝ) (x₀ : n → ℝ) :
    closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ 0 =
      stochAutTrajectory (A₁ + B₁ * K₂) A₂ ω x₀ := by
  ext k a i
  induction k generalizing a i with
  | zero => rfl
  | succ k ih =>
    have hxk : closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ 0 k a =
        stochAutTrajectory (A₁ + B₁ * K₂) A₂ ω x₀ k a :=
      funext fun j ↦ ih a j
    simp [closedLoopDistTraj_succ, stochAutTrajectory_succ, hxk]

private lemma measurable_mulVec_coord {Ω r s : Type*} [Fintype r]
    {m : MeasurableSpace Ω} (M : Matrix s r ℝ) {X : Ω → r → ℝ}
    (hX : ∀ j, Measurable[m] (fun a ↦ X a j)) (i : s) :
    Measurable[m] (fun a ↦ (M *ᵥ X a) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact @Finset.measurable_fun_sum ℝ r Ω _ _ _ m _ Finset.univ
    (fun j _ ↦ @Measurable.const_mul ℝ Ω _ _ m _ _ (hX j) (M i j))

/-- Non-anticipativity of `stochStateTrajectory` whenever `u`, `v` are non-anticipative. -/
theorem isNoiseNonAnticipative_stochStateTrajectory
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (ω : ℕ → Ω → ℝ)
    (x₀ : n → ℝ) {u : ℕ → Ω → m₁ → ℝ} {v : ℕ → Ω → m₂ → ℝ}
    (hu : IsNoiseNonAnticipative ω u) (hv : IsNoiseNonAnticipative ω v) :
    IsNoiseNonAnticipative ω (stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v) := by
  intro k
  induction k with
  | zero => exact @measurable_const (n → ℝ) Ω _ (pastNoiseSigma ω 0) x₀
  | succ k ih =>
    rw [@measurable_pi_iff Ω n (fun _ ↦ ℝ) (pastNoiseSigma ω (k + 1)) _]
    intro i
    have hmono := monotone_pastNoiseSigma ω (Nat.le_succ k)
    have hxk : ∀ j, Measurable[pastNoiseSigma ω (k + 1)]
        (fun a ↦ stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v k a j) :=
      fun j ↦ ((@measurable_pi_iff Ω n (fun _ ↦ ℝ) (pastNoiseSigma ω k) _ _).mp ih j).mono
        hmono le_rfl
    have huk : ∀ j, Measurable[pastNoiseSigma ω (k + 1)] (fun a ↦ u k a j) :=
      fun j ↦ ((isNoiseNonAnticipative_iff ω u).mp hu k j).mono hmono le_rfl
    have hvk : ∀ j, Measurable[pastNoiseSigma ω (k + 1)] (fun a ↦ v k a j) :=
      fun j ↦ ((isNoiseNonAnticipative_iff ω v).mp hv k j).mono hmono le_rfl
    have hωk : Measurable[pastNoiseSigma ω (k + 1)] (ω k) := by
      rw [pastNoiseSigma_succ, noiseSigma_def]
      exact measurable_iff_comap_le.mpr
        (le_iSup₂_of_le k (Finset.mem_range.mpr (Nat.lt_succ_self k)) le_rfl)
    simp only [stochStateTrajectory_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (((measurable_mulVec_coord A₁ hxk i).add (measurable_mulVec_coord B₁ huk i)).add
      (measurable_mulVec_coord C₁ hvk i)).add
      (hωk.mul ((measurable_mulVec_coord A₂ hxk i).add (measurable_mulVec_coord C₂ hvk i)))

/-- Non-anticipativity of `closedLoopDistTraj`. -/
theorem isNoiseNonAnticipative_closedLoopDistTraj
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (ω : ℕ → Ω → ℝ)
    (K₂ : Matrix m₁ n ℝ) (x₀ : n → ℝ) {v : ℕ → Ω → m₂ → ℝ} (hv : IsNoiseNonAnticipative ω v) :
    IsNoiseNonAnticipative ω (closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ v) := by
  have h0 : closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ v =
      stochStateTrajectory (A₁ + B₁ * K₂) A₂ (0 : Matrix n m₁ ℝ) C₁ C₂ ω x₀ 0 v := by
    ext k a i
    induction k generalizing a i with
    | zero => rfl
    | succ k ih =>
      have hxk : closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ v k a =
          stochStateTrajectory (A₁ + B₁ * K₂) A₂ (0 : Matrix n m₁ ℝ) C₁ C₂ ω x₀ 0 v k a :=
        funext fun j ↦ ih a j
      simp [closedLoopDistTraj_succ, stochStateTrajectory_succ, hxk]
  rw [h0]
  exact isNoiseNonAnticipative_stochStateTrajectory (A₁ + B₁ * K₂) A₂ 0 C₁ C₂ ω x₀
    (isNoiseNonAnticipative_const ω 0) hv

private lemma memLp_two_mul_of_indepFun [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[μ] Y) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    MemLp (fun a ↦ X a * Y a) 2 μ := by
  change MemLp (X * Y) 2 μ
  rw [memLp_two_iff_integrable_sq (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)]
  have hX2 : Integrable (fun a ↦ X a ^ 2) μ :=
    (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
  have hY2 : Integrable (fun a ↦ Y a ^ 2) μ :=
    (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mp hY
  have hprod : Integrable (fun a ↦ X a ^ 2 * Y a ^ 2) μ :=
    (hXY.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul hX2 hY2
  exact hprod.congr (ae_of_all μ fun a ↦ by simp only [Pi.mul_apply]; ring)

private lemma memLp_finset_sum_const_mul [MeasurableSpace Ω] {ι : Type*} (s : Finset ι)
    {μ : Measure Ω} (c : ι → ℝ) {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, MemLp (f j) 2 μ) :
    MemLp (fun a ↦ ∑ j ∈ s, c j * f j a) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact ((hf j (Finset.mem_insert_self j s)).const_mul (c j)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Coordinatewise $L^2(\mu)$ preservation along `stochStateTrajectory` for non-anticipative
$L^2$ inputs `u, v` driven by white noise `ω`. -/
theorem memLp_stochStateTrajectory [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω)
    (x₀ : n → ℝ) {u : ℕ → Ω → m₁ → ℝ} {v : ℕ → Ω → m₂ → ℝ}
    (hu_na : IsNoiseNonAnticipative ω u) (hv_na : IsNoiseNonAnticipative ω v)
    (hu_lp : ∀ k j, MemLp (fun a ↦ u k a j) 2 μ)
    (hv_lp : ∀ k j, MemLp (fun a ↦ v k a j) 2 μ) (k : ℕ) (i : n) :
    MemLp (fun a ↦ stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v k a i) 2 μ := by
  have := hω.1
  have hx_na := isNoiseNonAnticipative_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ hu_na hv_na
  induction k generalizing i with
  | zero => exact memLp_const (x₀ i)
  | succ k ih =>
    let xk := stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v k
    have hdx_meas : Measurable[pastNoiseSigma ω k]
        (fun a ↦ (A₂ *ᵥ xk a + C₂ *ᵥ v k a) i) := by
      have h1 := measurable_mulVec_coord A₂
        ((@measurable_pi_iff Ω n (fun _ ↦ ℝ) (pastNoiseSigma ω k) _ _).mp (hx_na k)) i
      have h2 := measurable_mulVec_coord C₂
        ((@measurable_pi_iff Ω m₂ (fun _ ↦ ℝ) (pastNoiseSigma ω k) _ _).mp (hv_na k)) i
      exact h1.add h2
    have hind : (ω k) ⟂ᵢ[μ] (fun a ↦ (A₂ *ᵥ xk a + C₂ *ᵥ v k a) i) :=
      hω.indepFun_of_measurable_past hdx_meas
    have hAx1 : MemLp (fun a ↦ (A₁ *ᵥ xk a) i) 2 μ :=
      memLp_finset_sum_const_mul Finset.univ (fun j ↦ A₁ i j) fun j _ ↦ ih j
    have hBu : MemLp (fun a ↦ (B₁ *ᵥ u k a) i) 2 μ :=
      memLp_finset_sum_const_mul Finset.univ (fun j ↦ B₁ i j) fun j _ ↦ hu_lp k j
    have hCv1 : MemLp (fun a ↦ (C₁ *ᵥ v k a) i) 2 μ :=
      memLp_finset_sum_const_mul Finset.univ (fun j ↦ C₁ i j) fun j _ ↦ hv_lp k j
    have hAx2 : MemLp (fun a ↦ (A₂ *ᵥ xk a) i) 2 μ :=
      memLp_finset_sum_const_mul Finset.univ (fun j ↦ A₂ i j) fun j _ ↦ ih j
    have hCv2 : MemLp (fun a ↦ (C₂ *ᵥ v k a) i) 2 μ :=
      memLp_finset_sum_const_mul Finset.univ (fun j ↦ C₂ i j) fun j _ ↦ hv_lp k j
    have hnoise : MemLp (fun a ↦ ω k a * (A₂ *ᵥ xk a + C₂ *ᵥ v k a) i) 2 μ :=
      memLp_two_mul_of_indepFun hind (hω.2.2.2.1 k) (hAx2.add hCv2)
    have hsum := ((hAx1.add hBu).add hCv1).add hnoise
    refine MemLp.ae_eq (ae_of_all μ fun a ↦ ?_) hsum
    simp [xk, Pi.add_apply, mul_add]

/-- Coordinatewise $L^2(\mu)$ preservation along `closedLoopDistTraj`. -/
theorem memLp_closedLoopDistTraj [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω)
    (K₂ : Matrix m₁ n ℝ) (x₀ : n → ℝ) {v : ℕ → Ω → m₂ → ℝ}
    (hv_na : IsNoiseNonAnticipative ω v) (hv_lp : ∀ k j, MemLp (fun a ↦ v k a j) 2 μ)
    (k : ℕ) (i : n) :
    MemLp (fun a ↦ closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ v k a i) 2 μ := by
  have h0 : closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ v =
      stochStateTrajectory (A₁ + B₁ * K₂) A₂ (0 : Matrix n m₁ ℝ) C₁ C₂ ω x₀ 0 v := by
    ext t a r
    induction t generalizing a r with
    | zero => rfl
    | succ t ih =>
      have hxt : closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ x₀ v t a =
          stochStateTrajectory (A₁ + B₁ * K₂) A₂ (0 : Matrix n m₁ ℝ) C₁ C₂ ω x₀ 0 v t a :=
        funext fun j ↦ ih a j
      simp [closedLoopDistTraj_succ, stochStateTrajectory_succ, hxt]
  rw [h0]
  exact memLp_stochStateTrajectory (A₁ + B₁ * K₂) A₂ 0 C₁ C₂ hω x₀
    (isNoiseNonAnticipative_const ω 0) hv_na (fun _ _ ↦ MemLp.zero) hv_lp k i

private lemma memLp_dotProduct_mulVec [MeasurableSpace Ω] {r : Type*} [Fintype r]
    {μ : Measure Ω} {X Y : Ω → r → ℝ} (hX : ∀ i, MemLp (fun a ↦ X a i) 2 μ)
    (hY : ∀ i, MemLp (fun a ↦ Y a i) 2 μ) (M : Matrix r r ℝ) :
    Integrable (fun a ↦ X a ⬝ᵥ (M *ᵥ Y a)) μ := by
  have hpt : (fun a ↦ X a ⬝ᵥ (M *ᵥ Y a)) =
      fun a ↦ ∑ i : r, ∑ j : r, M i j * (X a i * Y a j) := by
    ext a
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ((hX i).integrable_mul (hY j)).const_mul (M i j)

private lemma measurable_quad_pair {Ω r : Type*} [Fintype r]
    {m : MeasurableSpace Ω} {X Y : Ω → r → ℝ}
    (hX : Measurable[m] X) (hY : Measurable[m] Y) (M : Matrix r r ℝ) :
    Measurable[m] (fun a ↦ X a ⬝ᵥ (M *ᵥ Y a)) := by
  simp only [dotProduct]
  have hXc := (@measurable_pi_iff Ω r (fun _ ↦ ℝ) m _ X).mp hX
  have hYc := (@measurable_pi_iff Ω r (fun _ ↦ ℝ) m _ Y).mp hY
  exact @Finset.measurable_fun_sum ℝ r Ω _ _ _ m _ Finset.univ fun i _ ↦
    (hXc i).mul (measurable_mulVec_coord M hYc i)

/-- **One-step quadratic expectation identity for controlled SDLTI trajectories**:
for any $P \in M_n(\mathbb{R})$ and non-anticipative $L^2$ inputs `(u, v)`,
\[
  \mathbb{E}[x_{k+1}^\top P x_{k+1}]
  = \mathbb{E}\bigl[(A_1 x_k + B_1 u_k + C_1 v_k)^\top P (A_1 x_k + B_1 u_k + C_1 v_k)
    + (A_2 x_k + C_2 v_k)^\top P (A_2 x_k + C_2 v_k)\bigr].
\] -/
theorem integral_dotProduct_mulVec_stochStateTrajectory_succ [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    {u : ℕ → Ω → m₁ → ℝ} {v : ℕ → Ω → m₂ → ℝ}
    (hu_na : IsNoiseNonAnticipative ω u) (hv_na : IsNoiseNonAnticipative ω v)
    (hu_lp : ∀ k j, MemLp (fun a ↦ u k a j) 2 μ)
    (hv_lp : ∀ k j, MemLp (fun a ↦ v k a j) 2 μ) (P : Matrix n n ℝ) (k : ℕ) :
    let x := stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ u v
    let d : Ω → n → ℝ := fun a ↦ A₁ *ᵥ x k a + B₁ *ᵥ u k a + C₁ *ᵥ v k a
    let g : Ω → n → ℝ := fun a ↦ A₂ *ᵥ x k a + C₂ *ᵥ v k a
    ∫ a, x (k + 1) a ⬝ᵥ (P *ᵥ x (k + 1) a) ∂μ =
      ∫ a, d a ⬝ᵥ (P *ᵥ d a) + g a ⬝ᵥ (P *ᵥ g a) ∂μ := by
  intro x d g
  have := hω.1
  have hx_na := isNoiseNonAnticipative_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ ω x₀ hu_na hv_na
  have hx_lp : ∀ j, MemLp (fun a ↦ x k a j) 2 μ :=
    memLp_stochStateTrajectory A₁ A₂ B₁ C₁ C₂ hω x₀ hu_na hv_na hu_lp hv_lp k
  have hd_lp : ∀ i, MemLp (fun a ↦ d a i) 2 μ := fun i ↦
    ((memLp_finset_sum_const_mul Finset.univ (fun j ↦ A₁ i j) fun j _ ↦ hx_lp j).add
      (memLp_finset_sum_const_mul Finset.univ (fun j ↦ B₁ i j) fun j _ ↦ hu_lp k j)).add
      (memLp_finset_sum_const_mul Finset.univ (fun j ↦ C₁ i j) fun j _ ↦ hv_lp k j)
  have hg_lp : ∀ i, MemLp (fun a ↦ g a i) 2 μ := fun i ↦
    (memLp_finset_sum_const_mul Finset.univ (fun j ↦ A₂ i j) fun j _ ↦ hx_lp j).add
      (memLp_finset_sum_const_mul Finset.univ (fun j ↦ C₂ i j) fun j _ ↦ hv_lp k j)
  have hd_meas : Measurable[pastNoiseSigma ω k] d := by
    rw [@measurable_pi_iff Ω n (fun _ ↦ ℝ) (pastNoiseSigma ω k) _]
    intro i
    have h1 := measurable_mulVec_coord A₁
      ((@measurable_pi_iff Ω n (fun _ ↦ ℝ) (pastNoiseSigma ω k) _ _).mp (hx_na k)) i
    have h2 := measurable_mulVec_coord B₁
      ((@measurable_pi_iff Ω m₁ (fun _ ↦ ℝ) (pastNoiseSigma ω k) _ _).mp (hu_na k)) i
    have h3 := measurable_mulVec_coord C₁
      ((@measurable_pi_iff Ω m₂ (fun _ ↦ ℝ) (pastNoiseSigma ω k) _ _).mp (hv_na k)) i
    exact (h1.add h2).add h3
  have hg_meas : Measurable[pastNoiseSigma ω k] g := by
    rw [@measurable_pi_iff Ω n (fun _ ↦ ℝ) (pastNoiseSigma ω k) _]
    intro i
    have h1 := measurable_mulVec_coord A₂
      ((@measurable_pi_iff Ω n (fun _ ↦ ℝ) (pastNoiseSigma ω k) _ _).mp (hx_na k)) i
    have h2 := measurable_mulVec_coord C₂
      ((@measurable_pi_iff Ω m₂ (fun _ ↦ ℝ) (pastNoiseSigma ω k) _ _).mp (hv_na k)) i
    exact h1.add h2
  let cross : Ω → ℝ := fun a ↦ d a ⬝ᵥ (P *ᵥ g a) + g a ⬝ᵥ (P *ᵥ d a)
  let qg : Ω → ℝ := fun a ↦ g a ⬝ᵥ (P *ᵥ g a)
  have hcross_meas : Measurable[pastNoiseSigma ω k] cross :=
    (measurable_quad_pair hd_meas hg_meas P).add (measurable_quad_pair hg_meas hd_meas P)
  have hqg_meas : Measurable[pastNoiseSigma ω k] qg :=
    measurable_quad_pair hg_meas hg_meas P
  have hdd_int : Integrable (fun a ↦ d a ⬝ᵥ (P *ᵥ d a)) μ := memLp_dotProduct_mulVec hd_lp hd_lp P
  have hgg_int : Integrable qg μ := memLp_dotProduct_mulVec hg_lp hg_lp P
  have hcross_int : Integrable cross μ :=
    (memLp_dotProduct_mulVec hd_lp hg_lp P).add (memLp_dotProduct_mulVec hg_lp hd_lp P)
  have hω_int : Integrable (ω k) μ := (hω.2.2.2.1 k).integrable one_le_two
  have hω2_int : Integrable (fun a ↦ ω k a * ω k a) μ :=
    (hω.2.2.2.1 k).integrable_mul (hω.2.2.2.1 k)
  have hind_cross := hω.indepFun_of_measurable_past hcross_meas
  have hind_qg : (fun a ↦ ω k a * ω k a) ⟂ᵢ[μ] qg :=
    (hω.indepFun_of_measurable_past hqg_meas).comp (measurable_id.mul measurable_id) measurable_id
  have hω_cross_int : Integrable (fun a ↦ ω k a * cross a) μ :=
    hind_cross.integrable_mul hω_int hcross_int
  have hω2_qg_int : Integrable (fun a ↦ (ω k a * ω k a) * qg a) μ :=
    hind_qg.integrable_mul hω2_int hgg_int
  have hpt : (fun a ↦ x (k + 1) a ⬝ᵥ (P *ᵥ x (k + 1) a)) =
      fun a ↦ (d a ⬝ᵥ (P *ᵥ d a) + ω k a * cross a) + (ω k a * ω k a) * qg a := by
    ext a
    have hx_eq : x (k + 1) a = d a + ω k a • g a := rfl
    rw [hx_eq]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, cross, qg]
    ring
  have h12 : Integrable (fun a ↦ d a ⬝ᵥ (P *ᵥ d a) + ω k a * cross a) μ :=
    hdd_int.add hω_cross_int
  rw [hpt, integral_add h12 hω2_qg_int, integral_add hdd_int hω_cross_int,
    hind_cross.integral_fun_mul_eq_mul_integral hω_int.aestronglyMeasurable
      hcross_int.aestronglyMeasurable,
    hind_qg.integral_fun_mul_eq_mul_integral hω2_int.aestronglyMeasurable
      hgg_int.aestronglyMeasurable,
    hω.2.2.2.2.1 k, zero_mul, add_zero, hω.2.2.2.2.2 k k]
  simp only [↓reduceIte, one_mul]
  rw [← integral_add hdd_int hgg_int]

/-- Closed-loop quadratic expectation identity:
when $u_k = K_2 x_k$ and $v_k = K_1 x_k$,
$\mathbb{E}[x_{k+1}^\top P x_{k+1}] = \mathbb{E}[x_k^\top \mathcal{A}(P, K_1, K_2) x_k]$. -/
theorem integral_dotProduct_mulVec_stochClosedLoop [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    {μ : Measure Ω} {ω : ℕ → Ω → ℝ} (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ)
    (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) (P : Matrix n n ℝ) (k : ℕ) :
    let Acl₁ := A₁ + B₁ * K₂ + C₁ * K₁
    let Acl₂ := A₂ + C₂ * K₁
    let x := stochAutTrajectory Acl₁ Acl₂ ω x₀
    ∫ a, x (k + 1) a ⬝ᵥ (P *ᵥ x (k + 1) a) ∂μ =
      ∫ a, x k a ⬝ᵥ (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P K₁ K₂ *ᵥ x k a) ∂μ := by
  intro Acl₁ Acl₂ x
  have hx_eq : x =
      stochStateTrajectory Acl₁ Acl₂ (0 : Matrix n Empty ℝ)
        (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) ω x₀ 0 0 :=
    stochAutTrajectory_eq_stochStateTrajectory Acl₁ Acl₂
      (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) ω x₀
  rw [hx_eq]
  have hstep := integral_dotProduct_mulVec_stochStateTrajectory_succ Acl₁ Acl₂
    (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) hω x₀ (u := 0) (v := 0)
    (isNoiseNonAnticipative_const ω 0) (isNoiseNonAnticipative_const ω 0)
    (fun _ _ ↦ MemLp.zero) (fun _ _ ↦ MemLp.zero) P k
  refine hstep.trans (integral_congr_ae (ae_of_all μ fun a ↦ ?_))
  dsimp only [Acl₁, Acl₂]
  simp only [Matrix.zero_mulVec, add_zero, stochClosedLoopOp_def,
    add_mulVec, dotProduct_add, dotProduct_transpose_mul_mul_mulVec]

/-- Autonomous quadratic expectation propagation:
$\mathbb{E}[x_k^\top P x_k] = x_0^\top (\mathcal{T}(A_1, A_2)^{[k]}(P) x_0)$. -/
theorem integral_dotProduct_mulVec_stochAutTrajectory [MeasurableSpace Ω]
    (A₁ A₂ : Matrix n n ℝ) {μ : Measure Ω} {ω : ℕ → Ω → ℝ}
    (hω : IsIndependentWhiteNoise μ ω) (x₀ : n → ℝ) (P : Matrix n n ℝ) (k : ℕ) :
    ∫ a, stochAutTrajectory A₁ A₂ ω x₀ k a ⬝ᵥ (P *ᵥ stochAutTrajectory A₁ A₂ ω x₀ k a) ∂μ =
      x₀ ⬝ᵥ ((stochLyapunovMap A₁ A₂)^[k] P *ᵥ x₀) := by
  have := hω.1
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    have hstep := integral_dotProduct_mulVec_stochClosedLoop
      (m₁ := Empty) (m₂ := Empty) A₁ A₂ 0 0 0 hω x₀ 0 0 P k
    have hcl_eq : stochAutTrajectory
        (A₁ + (0 : Matrix n Empty ℝ) * (0 : Matrix Empty n ℝ) +
          (0 : Matrix n Empty ℝ) * (0 : Matrix Empty n ℝ))
        (A₂ + (0 : Matrix n Empty ℝ) * (0 : Matrix Empty n ℝ)) ω x₀ =
        stochAutTrajectory A₁ A₂ ω x₀ := by
      simp
    have hop_eq : stochClosedLoopOp A₁ A₂ (0 : Matrix n Empty ℝ)
        (0 : Matrix n Empty ℝ) (0 : Matrix n Empty ℝ) P 0 0 =
        stochLyapunovMap A₁ A₂ P := by
      simp [stochClosedLoopOp_def, stochLyapunovMap_def]
    dsimp only at hstep
    rw [hcl_eq, hop_eq] at hstep
    rw [hstep, ih (stochLyapunovMap A₁ A₂ P), Function.iterate_succ_apply]

end StateTrajectories

end Matrix
