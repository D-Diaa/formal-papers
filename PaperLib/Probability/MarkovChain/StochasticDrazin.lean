module

public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.MarkovChain.AbsorbingMarkovChain.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.LinearAlgebra.Matrix.CoreEP.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.GelfandRadius

/-!
# Stochastic Matrices, Group Inverses, and the Ergodic Projection

This module develops the Campbell–Meyer Drazin / group-inverse theory for finite-state stochastic
matrices (`Matrix.rowStochastic` and `Matrix.colStochastic`) over `ℝ`:

1. **The ergodic projection**: `Matrix.ergodicProjection P := 1 - (1 - P) * drazinInverse (1 - P)`,
   its transpose symmetry, unconditional idempotence and Drazin annihilation, fixed-vector
   action, affine invariance `ergodicProjection (α • 1 + (1 - α) • P) = ergodicProjection P`, and
   right/left absorption laws when `drazinIndex (1 - P) ≤ 1`.
2. **Campbell–Meyer Theorem 8.2.1**: every row-stochastic or column-stochastic matrix `P` satisfies
   `IsGroupInvertible (1 - P)` and `drazinIndex (1 - P) ≤ 1` (with equality `= 1` when
   `[Nonempty S]`), proved via bounded power action and the Ben-Israel–Greville rank criterion.
3. **Campbell–Meyer Theorem 8.2.2 (all four convergence branches)**:
   - *Branch 1 (Cesàro averages)*: `(N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, P ^ k → ergodicProjection P`
     for arbitrary row- or column-stochastic matrices, yielding
     `ergodicProjection P ∈ rowStochastic` (resp. `colStochastic`) and coincidence with
     `IsUnichain.stationaryMatrix`.
   - *Branch 2 (Lazy / damped chains)*: `(α • 1 + (1 - α) • P) ^ n → ergodicProjection P` for
     `0 < α < 1`, proved by spectral deflation and Gelfand's spectral-radius formula.
   - *Branch 3 (Primitive / regular chains)*: `P ^ n → ergodicProjection P` when `P.IsPrimitive`
     (including via `∃ k > 0, ∀ i j, 0 < (P ^ k) i j`), identifying the Perron projection.
   - *Branch 4 (Absorbing chains)*: `P ^ n → ergodicProjection P` when
     `PaperLib.Matrix.IsAbsorbingChain P` (or `PaperLib.Matrix.IsAbsorbingChain Pᵀ`),
     identifying the canonical fundamental-matrix absorption block limit.
4. **Concrete witnesses**: periodic `ProbabilityTheory.swapMatrixFinTwo` (where `P ^ n` oscillates
   while both Cesàro averages and lazy powers converge to `1/2 • !![1, 1; 1, 1]`), a non-stochastic
   Jordan-defect witness with `drazinIndex (1 - M) > 1`, and the 3-state absorbing witness.
-/

public section

open Filter
open scoped Matrix NNReal ENNReal Topology

namespace Matrix

open PaperLib.Matrix (mul_drazinInverse_comm drazinInverse_mul_self_mul
  isGroupInvertible_iff_drazinIndex_le_one isDrazinInverseOf_drazinInverse
  drazinIndex_eq_zero_iff_isUnit)

/-! ### 1. The Ergodic Projection and Group-Invertible Algebra -/

section ErgodicProjection

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The **ergodic projection** $E_P = I - (I - P)(I - P)^D$ associated with a square real matrix
`P : Matrix S S ℝ`. -/
noncomputable def ergodicProjection (P : Matrix S S ℝ) : Matrix S S ℝ :=
  1 - (1 - P) * drazinInverse (1 - P)

/-- Definitional unfolding of `Matrix.ergodicProjection`. -/
theorem ergodicProjection_def (P : Matrix S S ℝ) :
    ergodicProjection P = 1 - (1 - P) * drazinInverse (1 - P) := by rfl

/-- Equivalent form `(1 - P) * drazinInverse (1 - P) = 1 - ergodicProjection P`. -/
theorem one_sub_mul_drazinInverse_eq_one_sub_ergodicProjection (P : Matrix S S ℝ) :
    (1 - P) * drazinInverse (1 - P) = 1 - ergodicProjection P := by
  rw [ergodicProjection_def, sub_sub_cancel]

/-- The ergodic projection of the identity matrix is the identity matrix. -/
@[simp, grind =]
theorem ergodicProjection_one : ergodicProjection (1 : Matrix S S ℝ) = 1 := by
  simp [ergodicProjection_def]

/-- The ergodic projection of the zero matrix is the zero matrix. -/
@[simp, grind =]
theorem ergodicProjection_zero : ergodicProjection (0 : Matrix S S ℝ) = 0 := by
  simp [ergodicProjection_def]

/-- Transposition commutes with `Matrix.ergodicProjection`. -/
@[simp, grind =]
theorem ergodicProjection_transpose (P : Matrix S S ℝ) :
    ergodicProjection Pᵀ = (ergodicProjection P)ᵀ := by
  have h1P : 1 - Pᵀ = (1 - P)ᵀ := by rw [transpose_sub, transpose_one]
  rw [ergodicProjection_def, ergodicProjection_def, h1P, drazinInverse_transpose,
    ← transpose_mul, ← mul_drazinInverse_comm, transpose_sub, transpose_one]

/-- `ergodicProjection P` is unconditionally idempotent: `E * E = E`. -/
@[simp, grind =]
theorem ergodicProjection_mul_self (P : Matrix S S ℝ) :
    ergodicProjection P * ergodicProjection P = ergodicProjection P := by
  set T : Matrix S S ℝ := (1 - P) * drazinInverse (1 - P)
  have hidem : T * T = T := by
    dsimp only [T]
    rw [Matrix.mul_assoc (1 - P) (drazinInverse (1 - P)),
      ← Matrix.mul_assoc (drazinInverse (1 - P)), drazinInverse_mul_self_mul]
  have hE : ergodicProjection P = 1 - T := ergodicProjection_def P
  rw [hE, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    hidem, sub_self, sub_zero]

/-- Right annihilation `ergodicProjection P * drazinInverse (1 - P) = 0`. -/
@[simp, grind =]
theorem ergodicProjection_mul_drazinInverse (P : Matrix S S ℝ) :
    ergodicProjection P * drazinInverse (1 - P) = 0 := by
  rw [ergodicProjection_def, Matrix.sub_mul, Matrix.one_mul, mul_drazinInverse_comm,
    drazinInverse_mul_self_mul, sub_self]

/-- Left annihilation `drazinInverse (1 - P) * ergodicProjection P = 0`. -/
@[simp, grind =]
theorem drazinInverse_mul_ergodicProjection (P : Matrix S S ℝ) :
    drazinInverse (1 - P) * ergodicProjection P = 0 := by
  rw [ergodicProjection_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    drazinInverse_mul_self_mul, sub_self]

/-- Every right fixed vector of `P` is fixed by `ergodicProjection P`. -/
theorem ergodicProjection_mulVec_of_mulVec_eq {P : Matrix S S ℝ} {v : S → ℝ} (hv : P *ᵥ v = v) :
    ergodicProjection P *ᵥ v = v := by
  have h1P : (1 - P) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_self]
  rw [ergodicProjection_def, Matrix.sub_mulVec, Matrix.one_mulVec, mul_drazinInverse_comm,
    ← Matrix.mulVec_mulVec, h1P, Matrix.mulVec_zero, sub_zero]

/-- When `drazinIndex (1 - P) ≤ 1`, `ergodicProjection P * (1 - P) = 0`. -/
theorem ergodicProjection_mul_one_sub {P : Matrix S S ℝ} (hP : drazinIndex (1 - P) ≤ 1) :
    ergodicProjection P * (1 - P) = 0 := by
  have hgrp : IsGroupInvertible (1 - P) := isGroupInvertible_iff_drazinIndex_le_one.mpr hP
  rw [ergodicProjection_def, Matrix.sub_mul, Matrix.one_mul,
    IsGroupInvertible.mul_drazinInverse_mul hgrp, sub_self]

/-- When `drazinIndex (1 - P) ≤ 1`, `(1 - P) * ergodicProjection P = 0`. -/
theorem one_sub_mul_ergodicProjection {P : Matrix S S ℝ} (hP : drazinIndex (1 - P) ≤ 1) :
    (1 - P) * ergodicProjection P = 0 := by
  have hgrp : IsGroupInvertible (1 - P) := isGroupInvertible_iff_drazinIndex_le_one.mpr hP
  rw [ergodicProjection_def, Matrix.mul_sub, Matrix.mul_one, mul_drazinInverse_comm,
    ← Matrix.mul_assoc, IsGroupInvertible.mul_drazinInverse_mul hgrp, sub_self]

/-- When `drazinIndex (1 - P) ≤ 1`, `ergodicProjection P * P = ergodicProjection P`. -/
theorem ergodicProjection_mul {P : Matrix S S ℝ} (hP : drazinIndex (1 - P) ≤ 1) :
    ergodicProjection P * P = ergodicProjection P := by
  have h0 := ergodicProjection_mul_one_sub hP
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h0
  exact h0.symm

/-- When `drazinIndex (1 - P) ≤ 1`, `P * ergodicProjection P = ergodicProjection P`. -/
theorem mul_ergodicProjection {P : Matrix S S ℝ} (hP : drazinIndex (1 - P) ≤ 1) :
    P * ergodicProjection P = ergodicProjection P := by
  have h0 := one_sub_mul_ergodicProjection hP
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
  exact h0.symm

/-- When `drazinIndex (1 - P) ≤ 1`, `ergodicProjection P * P ^ k = ergodicProjection P`. -/
theorem ergodicProjection_mul_pow {P : Matrix S S ℝ} (hP : drazinIndex (1 - P) ≤ 1) (k : ℕ) :
    ergodicProjection P * P ^ k = ergodicProjection P := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mul_assoc, ergodicProjection_mul hP, ih]

/-- When `drazinIndex (1 - P) ≤ 1`, `P ^ k * ergodicProjection P = ergodicProjection P`. -/
theorem pow_mul_ergodicProjection {P : Matrix S S ℝ} (hP : drazinIndex (1 - P) ≤ 1) (k : ℕ) :
    P ^ k * ergodicProjection P = ergodicProjection P := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_assoc, mul_ergodicProjection hP, ih]

/-- When `drazinIndex (1 - P) ≤ 1`, `ergodicProjection P` fixes `v` iff `P *ᵥ v = v`. -/
theorem ergodicProjection_mulVec_eq_self_iff {P : Matrix S S ℝ} (hP : drazinIndex (1 - P) ≤ 1)
    {v : S → ℝ} : ergodicProjection P *ᵥ v = v ↔ P *ᵥ v = v := by
  refine ⟨fun h ↦ ?_, ergodicProjection_mulVec_of_mulVec_eq⟩
  calc P *ᵥ v = P *ᵥ (ergodicProjection P *ᵥ v) := by rw [h]
    _ = (P * ergodicProjection P) *ᵥ v := Matrix.mulVec_mulVec _ _ _
    _ = ergodicProjection P *ᵥ v := by rw [mul_ergodicProjection hP]
    _ = v := h

private lemma isDrazinInverseOf_smul {A X : Matrix S S ℝ} {k : ℕ} {c : ℝ} (hc : c ≠ 0)
    (h : IsDrazinInverseOf A X k) : IsDrazinInverseOf (c • A) (c⁻¹ • X) k := by
  rw [isDrazinInverseOf_iff] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, h.1.eq]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h.2.1, mul_inv_cancel₀ hc, mul_one]
  · simp only [smul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h.2.2, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private lemma drazinInverse_smul_eq (A : Matrix S S ℝ) {c : ℝ} (hc : c ≠ 0) :
    drazinInverse (c • A) = c⁻¹ • drazinInverse A := by
  exact (isDrazinInverseOf_smul hc (isDrazinInverseOf_drazinInverse A)).eq_drazinInverse.symm

/-- Affine damping invariance: for every `α ≠ 1`, the lazy/damped matrix
`α • 1 + (1 - α) • P` has the same ergodic projection as `P`. -/
theorem ergodicProjection_affine (P : Matrix S S ℝ) {α : ℝ} (hα : α ≠ 1) :
    ergodicProjection (α • (1 : Matrix S S ℝ) + (1 - α) • P) = ergodicProjection P := by
  have hc : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hsub : (1 : Matrix S S ℝ) - (α • (1 : Matrix S S ℝ) + (1 - α) • P) =
      (1 - α) • (1 - P) := by
    ext i j
    simp
    ring
  rw [ergodicProjection_def, ergodicProjection_def, hsub, drazinInverse_smul_eq (1 - P) hc,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

end ErgodicProjection

/-! ### 2. Index-One Drazin Property for Stochastic Matrices (Campbell–Meyer 8.2.1) -/

section IndexOneTheorem

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma mulVec_pow_eq_sub_nsmul_of_sq_mulVec_zero {P : Matrix S S ℝ} {x : S → ℝ}
    (hx : ((1 - P) ^ 2) *ᵥ x = 0) (N : ℕ) :
    (P ^ N) *ᵥ x = x - (N : ℝ) • ((1 - P) *ᵥ x) := by
  set y : S → ℝ := (1 - P) *ᵥ x
  have h1Py : (1 - P) *ᵥ y = 0 := by
    rwa [Matrix.mulVec_mulVec, ← sq]
  have hPy : P *ᵥ y = y := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1Py
    exact h1Py.symm
  have hPx : P *ᵥ x = x - y := by
    have hy : y = x - P *ᵥ x := by simp [y, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hy]
    abel
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_sub, Matrix.mulVec_smul, hPx, hPy]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma abs_mulVec_le_sum_abs_of_mem_rowStochastic {M : Matrix S S ℝ}
    (hM : M ∈ rowStochastic ℝ S) (x : S → ℝ) (i : S) :
    |(M *ᵥ x) i| ≤ ∑ j : S, |x j| := by
  set C : ℝ := ∑ j : S, |x j|
  have hle : ∀ j : S, |x j| ≤ C := fun j ↦
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ j)
  calc |(M *ᵥ x) i| = |∑ j : S, M i j * x j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j : S, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : S, M i j * |x j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hM)]
    _ ≤ ∑ j : S, M i j * C :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hle j) (nonneg_of_mem_rowStochastic hM)
    _ = (∑ j : S, M i j) * C := (Finset.sum_mul _ _ _).symm
    _ = C := by rw [sum_row_of_mem_rowStochastic hM i, one_mul]

private lemma ker_one_sub_sq_le_ker_one_sub {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) :
    LinearMap.ker ((1 - P) ^ 2).mulVecLin ≤ LinearMap.ker (1 - P).mulVecLin := by
  intro x hx
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  ext i
  rw [Pi.zero_apply]
  set y : S → ℝ := (1 - P) *ᵥ x
  change y i = 0
  set C : ℝ := ∑ j : S, |x j|
  have hbound : ∀ N : ℕ, (N : ℝ) * |y i| ≤ |x i| + C := fun N ↦ by
    have hPN : P ^ N ∈ rowStochastic ℝ S := pow_mem hP N
    have h1 : |(x - (N : ℝ) • y) i| ≤ C := by
      simpa [mulVec_pow_eq_sub_nsmul_of_sq_mulVec_zero hx N] using
        abs_mulVec_le_sum_abs_of_mem_rowStochastic hPN x i
    have h2 : |(N : ℝ) * y i| ≤ |x i| + |x i - (N : ℝ) * y i| := by
      calc |(N : ℝ) * y i| = |x i - (x i - (N : ℝ) * y i)| := by congr 1; ring
        _ ≤ |x i| + |x i - (N : ℝ) * y i| := abs_sub _ _
    have h3 : |(N : ℝ) * y i| = (N : ℝ) * |y i| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    have h4 : |x i - (N : ℝ) * y i| = |(x - (N : ℝ) • y) i| := by simp
    linarith
  by_contra hyi
  have hy_pos : 0 < |y i| := abs_pos.mpr hyi
  obtain ⟨N, hN⟩ := exists_nat_gt ((|x i| + C) / |y i|)
  have hlt : |x i| + C < (N : ℝ) * |y i| := (div_lt_iff₀ hy_pos).mp hN
  linarith [hbound N]

/-- **Campbell–Meyer Theorem 8.2.1 (row-stochastic group invertibility)**: for every finite
row-stochastic matrix `P`, `1 - P` is group invertible. -/
theorem isGroupInvertible_one_sub_of_mem_rowStochastic {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) : IsGroupInvertible (1 - P) := by
  rw [isGroupInvertible_iff_rank_eq_rank_pow_two]
  have hker_eq : LinearMap.ker ((1 - P) ^ 2).mulVecLin = LinearMap.ker (1 - P).mulVecLin := by
    refine le_antisymm (ker_one_sub_sq_le_ker_one_sub hP) fun x hx ↦ ?_
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    rw [sq, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker (1 - P).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker ((1 - P) ^ 2).mulVecLin
  rw [hker_eq] at h2
  change Module.finrank ℝ (LinearMap.range (1 - P).mulVecLin) =
    Module.finrank ℝ (LinearMap.range ((1 - P) ^ 2).mulVecLin)
  omega

/-- **Campbell–Meyer Theorem 8.2.1 (row-stochastic Drazin index)**: for every finite row-stochastic
matrix `P`, `drazinIndex (1 - P) ≤ 1`. -/
theorem drazinIndex_one_sub_le_one_of_mem_rowStochastic {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) : drazinIndex (1 - P) ≤ 1 :=
  isGroupInvertible_iff_drazinIndex_le_one.mp (isGroupInvertible_one_sub_of_mem_rowStochastic hP)

/-- On a nonempty state space, every row-stochastic matrix `P` satisfies
`drazinIndex (1 - P) = 1`. -/
theorem drazinIndex_one_sub_eq_one_of_mem_rowStochastic [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) : drazinIndex (1 - P) = 1 := by
  refine le_antisymm (drazinIndex_one_sub_le_one_of_mem_rowStochastic hP) ?_
  by_contra! hlt
  have h0 : drazinIndex (1 - P) = 0 := by omega
  have hu : IsUnit (1 - P) := drazinIndex_eq_zero_iff_isUnit.mp h0
  have hmul : (1 - P) *ᵥ (1 : S → ℝ) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, one_vecMul_of_mem_rowStochastic hP, sub_self]
  have h1 : (1 : S → ℝ) = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hu) (by
    simpa [Matrix.mulVec_zero] using hmul)
  obtain ⟨i₀⟩ := ‹Nonempty S›
  exact one_ne_zero (congrFun h1 i₀)

/-- **Campbell–Meyer Theorem 8.2.1 (column-stochastic group invertibility)**: for every finite
column-stochastic matrix `P`, `1 - P` is group invertible. -/
theorem isGroupInvertible_one_sub_of_mem_colStochastic {P : Matrix S S ℝ}
    (hP : P ∈ colStochastic ℝ S) : IsGroupInvertible (1 - P) := by
  have hPT : Pᵀ ∈ rowStochastic ℝ S := transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hP
  rw [← isGroupInvertible_transpose_iff, transpose_sub, transpose_one]
  exact isGroupInvertible_one_sub_of_mem_rowStochastic hPT

/-- **Campbell–Meyer Theorem 8.2.1 (column-stochastic Drazin index)**: for every finite
column-stochastic matrix `P`, `drazinIndex (1 - P) ≤ 1`. -/
theorem drazinIndex_one_sub_le_one_of_mem_colStochastic {P : Matrix S S ℝ}
    (hP : P ∈ colStochastic ℝ S) : drazinIndex (1 - P) ≤ 1 :=
  isGroupInvertible_iff_drazinIndex_le_one.mp (isGroupInvertible_one_sub_of_mem_colStochastic hP)

/-- On a nonempty state space, every column-stochastic matrix `P` satisfies
`drazinIndex (1 - P) = 1`. -/
theorem drazinIndex_one_sub_eq_one_of_mem_colStochastic [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ colStochastic ℝ S) : drazinIndex (1 - P) = 1 := by
  have hPT : Pᵀ ∈ rowStochastic ℝ S := transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hP
  rw [← drazinIndex_transpose (1 - P), transpose_sub, transpose_one]
  exact drazinIndex_one_sub_eq_one_of_mem_rowStochastic hPT

end IndexOneTheorem

/-! ### 3. Ergodic Projection Limit Theorems (Campbell–Meyer 8.2.2) -/

section ErgodicLimits

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! #### Branch 1: Cesàro averages -/

/-- Exact telescoping identity when `drazinIndex (1 - P) ≤ 1`:
`∑ k ∈ Finset.range N, (P ^ k - ergodicProjection P) = drazinInverse (1 - P) * (1 - P ^ N)`. -/
theorem sum_range_pow_sub_ergodicProjection_eq {P : Matrix S S ℝ} (hP : drazinIndex (1 - P) ≤ 1)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, (P ^ k - ergodicProjection P) = drazinInverse (1 - P) * (1 - P ^ N) := by
  have htel : (1 - P) * ∑ k ∈ Finset.range N, (P ^ k - ergodicProjection P) = 1 - P ^ N := by
    rw [Matrix.mul_sum]
    have hterm (k : ℕ) : (1 - P) * (P ^ k - ergodicProjection P) = P ^ k - P ^ (k + 1) := by
      rw [Matrix.mul_sub, one_sub_mul_ergodicProjection hP, sub_zero, Matrix.sub_mul,
        Matrix.one_mul, pow_succ']
    simp_rw [hterm]
    exact Finset.sum_range_sub' (fun k ↦ P ^ k) N
  have hleft : drazinInverse (1 - P) * ((1 - P) * ∑ k ∈ Finset.range N,
      (P ^ k - ergodicProjection P)) =
      ∑ k ∈ Finset.range N, (P ^ k - ergodicProjection P) := by
    rw [← Matrix.mul_assoc, ← mul_drazinInverse_comm,
      one_sub_mul_drazinInverse_eq_one_sub_ergodicProjection, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sum]
    have hzero (k : ℕ) : ergodicProjection P * (P ^ k - ergodicProjection P) = 0 := by
      rw [Matrix.mul_sub, ergodicProjection_mul_pow hP k, ergodicProjection_mul_self, sub_self]
    simp [hzero]
  rw [← hleft, htel]

/-- **Campbell–Meyer Theorem 8.2.2 (Branch 1, row-stochastic Cesàro limit)**: for every finite
row-stochastic matrix `P`, the Cesàro averages `(N : ℝ)⁻¹ • ∑ k < N, P ^ k` converge to
`ergodicProjection P` as `N → ∞`. -/
theorem tendsto_cesaro_pow_ergodicProjection {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, P ^ k) atTop
      (𝓝 (ergodicProjection P)) := by
  have hd : drazinIndex (1 - P) ≤ 1 := drazinIndex_one_sub_le_one_of_mem_rowStochastic hP
  set E := ergodicProjection P
  set X := drazinInverse (1 - P)
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hbound : ∀ N : ℕ,
      ‖(N : ℝ)⁻¹ * (X * (1 - P ^ N)) i j‖ ≤ (2 * ∑ l : S, |X i l|) * (N : ℝ)⁻¹ := fun N ↦ by
    have hPN : P ^ N ∈ rowStochastic ℝ S := pow_mem hP N
    have hmat : |(X * (1 - P ^ N)) i j| ≤ 2 * ∑ l : S, |X i l| := by
      rw [Matrix.mul_apply]
      calc |∑ l : S, X i l * (1 - P ^ N) l j|
          ≤ ∑ l : S, |X i l * (1 - P ^ N) l j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l : S, |X i l| * |(1 - P ^ N) l j| := by simp_rw [abs_mul]
        _ ≤ ∑ l : S, |X i l| * 2 := by
            refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hle1 : |(1 - P ^ N) l j| ≤ |(1 : Matrix S S ℝ) l j| + |(P ^ N) l j| :=
              abs_sub _ _
            have h1 : |(1 : Matrix S S ℝ) l j| ≤ 1 := by
              by_cases hlj : l = j <;> simp [Matrix.one_apply, hlj]
            have h2 : |(P ^ N) l j| ≤ 1 := by
              rw [abs_of_nonneg (nonneg_of_mem_rowStochastic hPN)]
              exact le_one_of_mem_rowStochastic hPN
            linarith
        _ = 2 * ∑ l : S, |X i l| := by rw [← Finset.sum_mul, mul_comm]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), mul_comm]
    exact mul_le_mul_of_nonneg_right hmat (inv_nonneg.mpr (Nat.cast_nonneg N))
  have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (X * (1 - P ^ N)) i j) atTop (𝓝 0) :=
    squeeze_zero_norm hbound (by
      simpa only [mul_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := 2 * ∑ l : S, |X i l|)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  have hE : Tendsto (fun N : ℕ ↦ E i j + (N : ℝ)⁻¹ * (X * (1 - P ^ N)) i j) atTop (𝓝 (E i j)) :=
    by simpa only [add_zero] using tendsto_const_nhds.add h0
  refine hE.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := congrFun (congrFun (sum_range_pow_sub_ergodicProjection_eq hd N) i) j
  simp only [Matrix.sum_apply, Matrix.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hid : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (P ^ k) i j =
      E i j + (N : ℝ)⁻¹ * (X * (1 - P ^ N)) i j := by
    rw [← hsum]
    field_simp [hN0]
    ring
  simpa [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using hid.symm

/-- **Campbell–Meyer Theorem 8.2.2 (Branch 1, column-stochastic Cesàro limit)**: for every
finite column-stochastic matrix `P`, the Cesàro averages `(N : ℝ)⁻¹ • ∑ k < N, P ^ k` converge to
`ergodicProjection P` as `N → ∞`. -/
theorem tendsto_cesaro_pow_ergodicProjection_col {P : Matrix S S ℝ} (hP : P ∈ colStochastic ℝ S) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, P ^ k) atTop
      (𝓝 (ergodicProjection P)) := by
  have hPT : Pᵀ ∈ rowStochastic ℝ S := transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hP
  have hlim := tendsto_cesaro_pow_ergodicProjection hPT
  rw [ergodicProjection_transpose] at hlim
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim j) i
  refine hij.congr fun N ↦ ?_
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← transpose_pow, transpose_apply]

/-- The ergodic projection of any row-stochastic matrix is itself row-stochastic. -/
theorem ergodicProjection_mem_rowStochastic {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) :
    ergodicProjection P ∈ rowStochastic ℝ S := by
  have hd : drazinIndex (1 - P) ≤ 1 := drazinIndex_one_sub_le_one_of_mem_rowStochastic hP
  have hlim := tendsto_cesaro_pow_ergodicProjection hP
  refine (mem_rowStochastic_iff_sum).mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j
    refine ge_of_tendsto hij (Eventually.of_forall fun N ↦ ?_)
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact nonneg_of_mem_rowStochastic (pow_mem hP k)
  · have hmul := ergodicProjection_mulVec_of_mulVec_eq (one_vecMul_of_mem_rowStochastic hP)
    simpa [Matrix.mulVec, dotProduct] using congrFun hmul i

/-- The ergodic projection of any column-stochastic matrix is itself column-stochastic. -/
theorem ergodicProjection_mem_colStochastic {P : Matrix S S ℝ} (hP : P ∈ colStochastic ℝ S) :
    ergodicProjection P ∈ colStochastic ℝ S := by
  rw [← transpose_mem_rowStochastic_iff_mem_colStochastic, ← ergodicProjection_transpose]
  have hPT : Pᵀ ∈ rowStochastic ℝ S := transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hP
  exact ergodicProjection_mem_rowStochastic hPT

/-- For any finite unichain matrix `P`, its stationary limit matrix `IsUnichain.stationaryMatrix`
coincides with `ergodicProjection P`. -/
theorem IsUnichain.stationaryMatrix_eq_ergodicProjection {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationaryMatrix = ergodicProjection P := by
  have hsto : P ∈ rowStochastic ℝ S :=
    (mem_rowStochastic_iff_sum).mpr ⟨hP.isStochasticMatrix.nonneg, hP.isStochasticMatrix.row_sum⟩
  exact tendsto_nhds_unique
    (by simpa only [one_div] using hP.tendsto_cesaro_pow_matrix)
    (tendsto_cesaro_pow_ergodicProjection hsto)

/-! #### Branch 2: Lazy / damped stochastic chains -/

private lemma norm_affine_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {lam : ℂ}
    (hnorm : ‖lam‖ ≤ 1) (hne : lam ≠ 1) :
    ‖(α : ℂ) + ((1 - α : ℝ) : ℂ) * lam‖ < 1 := by
  have hnsq_lam : Complex.normSq lam ≤ 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg lam]
  have hre_le : lam.re ≤ 1 := (Complex.re_le_norm lam).trans hnorm
  have hre_lt : lam.re < 1 := by
    refine lt_of_le_of_ne hre_le fun hre ↦ hne ?_
    have him0 : lam.im = 0 := by
      have hn : Complex.normSq lam = lam.re * lam.re + lam.im * lam.im := Complex.normSq_apply lam
      rw [hre, mul_one] at hn
      nlinarith [sq_nonneg lam.im]
    exact Complex.ext hre him0
  have hnsq_combo : Complex.normSq ((α : ℂ) + ((1 - α : ℝ) : ℂ) * lam) < 1 := by
    have hre_c : ((α : ℂ) + ((1 - α : ℝ) : ℂ) * lam).re = α + (1 - α) * lam.re := by simp
    have him_c : ((α : ℂ) + ((1 - α : ℝ) : ℂ) * lam).im = (1 - α) * lam.im := by simp
    rw [Complex.normSq_apply, hre_c, him_c]
    have hsq_lam : lam.re * lam.re + lam.im * lam.im ≤ 1 := by
      simpa [Complex.normSq_apply] using hnsq_lam
    have hcross : 2 * α * (1 - α) * lam.re < 2 * α * (1 - α) := by
      have hpos : 0 < 2 * α * (1 - α) := by nlinarith
      nlinarith
    have hb2 : (1 - α) ^ 2 * (lam.re * lam.re + lam.im * lam.im) ≤ (1 - α) ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) hsq_lam
    nlinarith
  rw [Complex.norm_def]
  exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hnsq_combo)

private lemma pow_succ_lazy_sub_ergodicProjection {P : Matrix S S ℝ} (hd : drazinIndex (1 - P) ≤ 1)
    (α : ℝ) (n : ℕ) :
    (α • (1 : Matrix S S ℝ) + (1 - α) • P) ^ (n + 1) =
      ergodicProjection P + (α • (1 : Matrix S S ℝ) + (1 - α) • P - ergodicProjection P) ^ (n + 1)
    := by
  set E := ergodicProjection P
  set Pα := α • (1 : Matrix S S ℝ) + (1 - α) • P
  set B := Pα - E
  have hEPα : E * Pα = E := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      ergodicProjection_mul hd, ← add_smul, add_sub_cancel, one_smul]
  have hPαE : Pα * E = E := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      mul_ergodicProjection hd, ← add_smul, add_sub_cancel, one_smul]
  have hEB : E * B = 0 := by rw [Matrix.mul_sub, hEPα, ergodicProjection_mul_self, sub_self]
  have hBE : B * E = 0 := by rw [Matrix.sub_mul, hPαE, ergodicProjection_mul_self, sub_self]
  have hdecomp : Pα = E + B := (add_sub_cancel E Pα).symm
  induction n with
  | zero => rw [zero_add, pow_one, pow_one, hdecomp]
  | succ n ih =>
    have hBnE : B ^ (n + 1) * E = 0 := by rw [pow_succ, Matrix.mul_assoc, hBE, Matrix.mul_zero]
    rw [pow_succ Pα (n + 1), ih, hdecomp, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      ergodicProjection_mul_self, hEB, hBnE, add_zero, zero_add, ← pow_succ B (n + 1)]

/-- **Campbell–Meyer Theorem 8.2.2 (Branch 2, row-stochastic lazy / damped limit)**: for every
finite row-stochastic matrix `P` and every `α ∈ (0, 1)`, the powers `(α • 1 + (1 - α) • P) ^ n`
converge to `ergodicProjection P` as `n → ∞`. -/
theorem tendsto_lazy_pow_ergodicProjection {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ (α • (1 : Matrix S S ℝ) + (1 - α) • P) ^ n) atTop
      (𝓝 (ergodicProjection P)) := by
  set E := ergodicProjection P
  set Pα := α • (1 : Matrix S S ℝ) + (1 - α) • P
  set B := Pα - E
  cases isEmpty_or_nonempty S with
  | inl _ =>
    exact tendsto_const_nhds.congr fun n ↦ Subsingleton.elim _ _
  | inr _ =>
    have hd : drazinIndex (1 - P) ≤ 1 := drazinIndex_one_sub_le_one_of_mem_rowStochastic hP
    have hEPα : E * Pα = E := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
        ergodicProjection_mul hd, ← add_smul, add_sub_cancel, one_smul]
    have hEB : E * B = 0 := by rw [Matrix.mul_sub, hEPα, ergodicProjection_mul_self, sub_self]
    have hspec : ∀ μ ∈ spectrum ℂ (B.map Complex.ofReal), ‖μ‖ < 1 := by
      intro μ hμ
      by_cases hμ0 : μ = 0
      · simp [hμ0]
      · obtain ⟨z, hz, hBz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
        have hEB_map : E.map Complex.ofReal * B.map Complex.ofReal = 0 := by
          ext i j
          simpa [Matrix.mul_apply] using congrArg Complex.ofReal (congrFun (congrFun hEB i) j)
        have hEz : E.map Complex.ofReal *ᵥ z = 0 := by
          have hmul : E.map Complex.ofReal *ᵥ (B.map Complex.ofReal *ᵥ z) = 0 := by
            rw [mulVec_mulVec, hEB_map, zero_mulVec]
          rw [hBz, mulVec_smul, smul_eq_zero] at hmul
          exact hmul.resolve_left hμ0
        have hPαz : Pα.map Complex.ofReal *ᵥ z = μ • z := by
          have hadd : Pα.map Complex.ofReal = B.map Complex.ofReal + E.map Complex.ofReal := by
            ext i j; simp [B]
          rw [hadd, add_mulVec, hBz, hEz, add_zero]
        have h1αC : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        set lam : ℂ := (μ - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
        have hPz : P.map Complex.ofReal *ᵥ z = lam • z := by
          have hPα_eq : Pα.map Complex.ofReal =
              (α : ℂ) • (1 : Matrix S S ℂ) + ((1 - α : ℝ) : ℂ) • P.map Complex.ofReal := by
            ext i j; by_cases hij : i = j <;> simp [Pα, hij]
          rw [hPα_eq, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec] at hPαz
          have hscaled : ((1 - α : ℝ) : ℂ) • (P.map Complex.ofReal *ᵥ z) =
              (μ - (α : ℂ)) • z := by
            rw [sub_smul, ← hPαz, add_sub_cancel_left]
          have hinv := congrArg (((1 - α : ℝ) : ℂ)⁻¹ • ·) hscaled
          rw [smul_smul, inv_mul_cancel₀ h1αC, one_smul, smul_smul] at hinv
          simpa [lam, div_eq_inv_mul] using hinv
        have hlam_norm : ‖lam‖ ≤ 1 :=
          norm_le_of_mulVec_le_smul (v := (1 : S → ℝ)) (r := (1 : ℝ))
            (fun _ _ ↦ nonneg_of_mem_rowStochastic hP) (fun _ ↦ zero_lt_one)
            (by rw [one_smul, one_vecMul_of_mem_rowStochastic hP]) hz hPz
        have hlam_ne : lam ≠ 1 := by
          intro hlam1
          rw [hlam1, one_smul] at hPz
          have hre : P *ᵥ (fun i ↦ (z i).re) = fun i ↦ (z i).re := by
            ext i
            simpa [mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re (congrFun hPz i)
          have him : P *ᵥ (fun i ↦ (z i).im) = fun i ↦ (z i).im := by
            ext i
            simpa [mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im (congrFun hPz i)
          have hEre0 : E *ᵥ (fun i ↦ (z i).re) = 0 := by
            ext i
            simpa [mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re (congrFun hEz i)
          have hEim0 : E *ᵥ (fun i ↦ (z i).im) = 0 := by
            ext i
            simpa [mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im (congrFun hEz i)
          have hz_re : (fun i ↦ (z i).re) = 0 := by
            rw [← ergodicProjection_mulVec_of_mulVec_eq hre, hEre0]
          have hz_im : (fun i ↦ (z i).im) = 0 := by
            rw [← ergodicProjection_mulVec_of_mulVec_eq him, hEim0]
          exact hz (funext fun i ↦ Complex.ext (congrFun hz_re i) (congrFun hz_im i))
        have hμ_eq : μ = (α : ℂ) + ((1 - α : ℝ) : ℂ) * lam := by
          dsimp only [lam]
          rw [mul_div_cancel₀ _ h1αC]
          ring
        rw [hμ_eq]
        exact norm_affine_lt_one hα0 hα1 hlam_norm hlam_ne
    have hρB : perronRoot B < 1 := by
      let _ : NormedRing (Matrix S S ℂ) := Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℂ (Matrix S S ℂ) := Matrix.linftyOpNormedAlgebra
      have hsrad : spectralRadius ℂ (B.map Complex.ofReal) < ((1 : ℝ≥0) : ℝ≥0∞) :=
        spectrum.spectralRadius_lt_of_forall_lt (B.map Complex.ofReal) fun μ hμ ↦ by
          rw [← NNReal.coe_lt_coe, coe_nnNorm]
          exact hspec μ hμ
      rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot B] at hsrad
      exact (ENNReal.ofReal_lt_coe_iff (perronRoot_nonneg B)).mp hsrad
    have hB_lim : Tendsto (fun n : ℕ ↦ B ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_zero_of_perronRoot_lt_one hρB).comp (tendsto_add_atTop_nat 1)
    have hsucc : Tendsto (fun n : ℕ ↦ Pα ^ (n + 1)) atTop (𝓝 E) := by
      have hEB_lim : Tendsto (fun n : ℕ ↦ E + B ^ (n + 1)) atTop (𝓝 E) := by
        simpa only [add_zero] using tendsto_const_nhds.add hB_lim
      exact hEB_lim.congr fun n ↦ (pow_succ_lazy_sub_ergodicProjection hd α n).symm
    exact (tendsto_add_atTop_iff_nat 1).mp hsucc

/-- **Campbell–Meyer Theorem 8.2.2 (Branch 2, column-stochastic lazy / damped limit)**: for every
finite column-stochastic matrix `P` and every `α ∈ (0, 1)`, the powers `(α • 1 + (1 - α) • P) ^ n`
converge to `ergodicProjection P` as `n → ∞`. -/
theorem tendsto_lazy_pow_ergodicProjection_col {P : Matrix S S ℝ} (hP : P ∈ colStochastic ℝ S)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ (α • (1 : Matrix S S ℝ) + (1 - α) • P) ^ n) atTop
      (𝓝 (ergodicProjection P)) := by
  have hPT : Pᵀ ∈ rowStochastic ℝ S := transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hP
  have hlim := tendsto_lazy_pow_ergodicProjection hPT hα0 hα1
  rw [ergodicProjection_transpose] at hlim
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim j) i
  refine hij.congr fun n ↦ ?_
  have hT : (α • (1 : Matrix S S ℝ) + (1 - α) • Pᵀ) ^ n =
      ((α • (1 : Matrix S S ℝ) + (1 - α) • P) ^ n)ᵀ := by
    rw [transpose_pow, transpose_add, transpose_smul, transpose_one, transpose_smul]
  rw [hT, transpose_apply]

/-! #### Branch 3: Primitive (regular) stochastic chains -/

/-- Convenience constructor for `Matrix.IsPrimitive` from entrywise nonnegativity and a positive
power with strictly positive entries. -/
theorem isPrimitive_of_exists_pow_pos {S' R : Type*} [Fintype S'] [DecidableEq S']
    [Ring R] [LinearOrder R] {P : Matrix S' S' R} (hnn : ∀ i j, 0 ≤ P i j)
    (hpos : ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (P ^ k) i j) : P.IsPrimitive :=
  ⟨hnn, hpos⟩

/-- **Campbell–Meyer Theorem 8.2.2 (Branch 3, row-stochastic primitive limit)**: if
`P ∈ rowStochastic ℝ S` is primitive on a nonempty finite state space, then `P ^ n` converges to
`ergodicProjection P` as `n → ∞`. -/
theorem tendsto_pow_ergodicProjection_of_isPrimitive [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) (hprim : P.IsPrimitive) :
    Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (ergodicProjection P)) := by
  have hlim : Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 hprim.isIrreducible.perronProjection) := by
    have hp := hprim.tendsto_pow_perronRoot_inv_smul
    rwa [perronRoot_eq_one_of_mem_rowStochastic hP, inv_one, one_smul] at hp
  have hces_L : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, P ^ k) atTop
      (𝓝 hprim.isIrreducible.perronProjection) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j).cesaro
  have heq : hprim.isIrreducible.perronProjection = ergodicProjection P :=
    tendsto_nhds_unique hces_L (tendsto_cesaro_pow_ergodicProjection hP)
  rwa [← heq]

/-- For a nonempty primitive row-stochastic matrix `P`, its Perron projection equals
`ergodicProjection P`. -/
theorem perronProjection_eq_ergodicProjection_of_isPrimitive_rowStochastic [Nonempty S]
    {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) (hprim : P.IsPrimitive) :
    hprim.isIrreducible.perronProjection = ergodicProjection P := by
  have hp := hprim.tendsto_pow_perronRoot_inv_smul
  rw [perronRoot_eq_one_of_mem_rowStochastic hP, inv_one, one_smul] at hp
  exact tendsto_nhds_unique hp (tendsto_pow_ergodicProjection_of_isPrimitive hP hprim)

/-- Regular-power variant of Branch 3 for row-stochastic matrices: if `(P ^ k) i j > 0` for all
`i, j` at some `k > 0`, then `P ^ n → ergodicProjection P`. -/
theorem tendsto_pow_ergodicProjection_of_exists_pow_pos [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) (hpos : ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (P ^ k) i j) :
    Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (ergodicProjection P)) :=
  tendsto_pow_ergodicProjection_of_isPrimitive hP
    (isPrimitive_of_exists_pow_pos (fun _ _ ↦ nonneg_of_mem_rowStochastic hP) hpos)

/-- **Campbell–Meyer Theorem 8.2.2 (Branch 3, column-stochastic primitive limit)**: if
`P ∈ colStochastic ℝ S` is primitive on a nonempty finite state space, then `P ^ n` converges to
`ergodicProjection P` as `n → ∞`. -/
theorem tendsto_pow_ergodicProjection_col_of_isPrimitive [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ colStochastic ℝ S) (hprim : P.IsPrimitive) :
    Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (ergodicProjection P)) := by
  have hPT : Pᵀ ∈ rowStochastic ℝ S := transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hP
  have hlim := tendsto_pow_ergodicProjection_of_isPrimitive hPT hprim.transpose
  rw [ergodicProjection_transpose] at hlim
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim j) i
  refine hij.congr fun n ↦ ?_
  rw [← transpose_pow, transpose_apply]

/-- Regular-power variant of Branch 3 for column-stochastic matrices: if `(P ^ k) i j > 0` for all
`i, j` at some `k > 0`, then `P ^ n → ergodicProjection P`. -/
theorem tendsto_pow_ergodicProjection_col_of_exists_pow_pos [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ colStochastic ℝ S) (hpos : ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (P ^ k) i j) :
    Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (ergodicProjection P)) :=
  tendsto_pow_ergodicProjection_col_of_isPrimitive hP
    (isPrimitive_of_exists_pow_pos (fun _ _ ↦ nonneg_of_mem_colStochastic hP) hpos)

/-! #### Branch 4: Absorbing Markov chains -/

private lemma reindex_pow_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (e : m ≃ n) (k : ℕ) :
    (A.reindex e e) ^ k = (A ^ k).reindex e e := by
  induction k with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [Matrix.reindex_apply, hij]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp fun l ↦ (A ^ k) (e.symm i) l * A l (e.symm j)

/-- **Campbell–Meyer Theorem 8.2.2 (Branch 4, row-stochastic absorbing limit)**: for every finite
absorbing Markov chain `P` (`PaperLib.Matrix.IsAbsorbingChain P`), `P ^ n` converges to
`ergodicProjection P` as `n → ∞`. -/
theorem tendsto_pow_ergodicProjection_of_isAbsorbingChain {P : Matrix S S ℝ}
    (habs : PaperLib.Matrix.IsAbsorbingChain P) :
    Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (ergodicProjection P)) := by
  classical
  let e := PaperLib.Matrix.absorbingPartitionEquiv P
  let _ : Fintype {x : S // ¬ PaperLib.Matrix.IsAbsorbingState P x} := Fintype.ofFinite _
  let _ : Fintype {x : S // PaperLib.Matrix.IsAbsorbingState P x} := Fintype.ofFinite _
  let Q : Matrix {x : S // ¬ PaperLib.Matrix.IsAbsorbingState P x}
      {x : S // ¬ PaperLib.Matrix.IsAbsorbingState P x} ℝ :=
    P.submatrix Subtype.val Subtype.val
  let R : Matrix {x : S // ¬ PaperLib.Matrix.IsAbsorbingState P x}
      {x : S // PaperLib.Matrix.IsAbsorbingState P x} ℝ :=
    P.submatrix Subtype.val Subtype.val
  let hQR : @PaperLib.Matrix.IsAbsorbingBlock
      {x : S // ¬ PaperLib.Matrix.IsAbsorbingState P x}
      {x : S // PaperLib.Matrix.IsAbsorbingState P x}
      (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance Q R :=
    habs.isAbsorbingBlock_transient
  have hblk_lim := @PaperLib.Matrix.IsAbsorbingBlock.tendsto_fromBlocks_pow
    {x : S // ¬ PaperLib.Matrix.IsAbsorbingState P x}
    {x : S // PaperLib.Matrix.IsAbsorbingState P x}
    (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance Q R hQR
  have hP_eq : P.reindex e.symm e.symm = Matrix.fromBlocks Q R 0 1 :=
    PaperLib.Matrix.isStochasticMatrix_reindex_sumCompl_eq_fromBlocks habs.isStochasticMatrix
  set L : Matrix S S ℝ := (Matrix.fromBlocks 0 ((1 - Q)⁻¹ * R) 0 1).reindex e e
  have hpow_lim : Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 L) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hblk_lim (e.symm i)) (e.symm j)
    refine hij.congr fun n ↦ ?_
    have h1 : (Matrix.fromBlocks Q R 0 1 ^ n) (e.symm i) (e.symm j) = (P ^ n) i j := by
      rw [← hP_eq, reindex_pow_eq]
      simp [Matrix.reindex_apply]
    exact h1
  have hces_L : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, P ^ k) atTop (𝓝 L) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hpow_lim i) j).cesaro
  have hsto : P ∈ rowStochastic ℝ S :=
    (mem_rowStochastic_iff_sum).mpr
      ⟨habs.isStochasticMatrix.nonneg, habs.isStochasticMatrix.row_sum⟩
  have heq : L = ergodicProjection P :=
    tendsto_nhds_unique hces_L (tendsto_cesaro_pow_ergodicProjection hsto)
  rwa [← heq]

/-- **Campbell–Meyer Theorem 8.2.2 (Branch 4, column-stochastic absorbing limit)**: for every
finite matrix `P` whose transpose `Pᵀ` is an absorbing Markov chain, `P ^ n` converges to
`ergodicProjection P` as `n → ∞`. -/
theorem tendsto_pow_ergodicProjection_col_of_isAbsorbingChain {P : Matrix S S ℝ}
    (habs : PaperLib.Matrix.IsAbsorbingChain Pᵀ) :
    Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (ergodicProjection P)) := by
  have hlim := tendsto_pow_ergodicProjection_of_isAbsorbingChain habs
  rw [ergodicProjection_transpose] at hlim
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim j) i
  refine hij.congr fun n ↦ ?_
  rw [← transpose_pow, transpose_apply]

/-- Identification of the ergodic projection of an absorbing block matrix
`Matrix.fromBlocks Q R 0 1` with its fundamental-matrix absorption limit
`Matrix.fromBlocks 0 ((1 - Q)⁻¹ * R) 0 1`. -/
theorem ergodicProjection_fromBlocks_of_isAbsorbingBlock {T A : Type*} [Fintype T] [DecidableEq T]
    [Fintype A] [DecidableEq A] {Q : Matrix T T ℝ} {R : Matrix T A ℝ}
    (hQR : PaperLib.Matrix.IsAbsorbingBlock Q R) :
    ergodicProjection (Matrix.fromBlocks Q R (0 : Matrix A T ℝ) (1 : Matrix A A ℝ)) =
      Matrix.fromBlocks 0 ((1 - Q)⁻¹ * R) (0 : Matrix A T ℝ) (1 : Matrix A A ℝ) :=
  tendsto_nhds_unique
    (tendsto_pow_ergodicProjection_of_isAbsorbingChain hQR.isAbsorbingChain)
    hQR.tendsto_fromBlocks_pow

end ErgodicLimits

/-! ### 4. Concrete `Fin 2` and Absorbing Chain Witnesses -/

section Witnesses

private lemma swapMatrixFinTwo_mem_rowStochastic :
    ProbabilityTheory.swapMatrixFinTwo ∈ rowStochastic ℝ (Fin 2) :=
  (mem_rowStochastic_iff_sum).mpr
    ⟨ProbabilityTheory.isStochasticMatrix_swapMatrixFinTwo.nonneg,
      ProbabilityTheory.isStochasticMatrix_swapMatrixFinTwo.row_sum⟩

private lemma swapMatrixFinTwo_pow_even_odd (k : ℕ) :
    ProbabilityTheory.swapMatrixFinTwo ^ (2 * k) = 1 ∧
      ProbabilityTheory.swapMatrixFinTwo ^ (2 * k + 1) = ProbabilityTheory.swapMatrixFinTwo := by
  have hsq : ProbabilityTheory.swapMatrixFinTwo * ProbabilityTheory.swapMatrixFinTwo = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, ProbabilityTheory.swapMatrixFinTwo_apply,
        Matrix.one_apply]
  induction k with
  | zero => exact ⟨pow_zero _, pow_one _⟩
  | succ k ih =>
    have heven : ProbabilityTheory.swapMatrixFinTwo ^ (2 * (k + 1)) = 1 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ih.2, hsq]
    exact ⟨heven, by rw [pow_succ, heven, Matrix.one_mul]⟩

/-- Explicit group/Drazin inverse of `1 - ProbabilityTheory.swapMatrixFinTwo`. -/
theorem drazinInverse_one_sub_swapMatrixFinTwo :
    drazinInverse (1 - ProbabilityTheory.swapMatrixFinTwo) =
      (1 / 4 : ℝ) • (1 - ProbabilityTheory.swapMatrixFinTwo) := by
  symm
  refine eq_drazinInverse_of_group_inverse ?_ ?_ ?_ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, ProbabilityTheory.swapMatrixFinTwo_apply])

/-- Exact Drazin index `1` for `1 - ProbabilityTheory.swapMatrixFinTwo`. -/
theorem drazinIndex_one_sub_swapMatrixFinTwo :
    drazinIndex (1 - ProbabilityTheory.swapMatrixFinTwo) = 1 :=
  drazinIndex_one_sub_eq_one_of_mem_rowStochastic swapMatrixFinTwo_mem_rowStochastic

/-- Explicit ergodic projection of the periodic `Fin 2` swap matrix:
`ergodicProjection swapMatrixFinTwo = (1 / 2) • !![1, 1; 1, 1]`. -/
theorem ergodicProjection_swapMatrixFinTwo :
    ergodicProjection ProbabilityTheory.swapMatrixFinTwo =
      (1 / 2 : ℝ) • Matrix.of ![![(1 : ℝ), 1], ![1, 1]] := by
  rw [ergodicProjection_def, drazinInverse_one_sub_swapMatrixFinTwo]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, ProbabilityTheory.swapMatrixFinTwo_apply]

/-- Negative witness: the powers `swapMatrixFinTwo ^ n` oscillate and do not converge to any matrix.
-/
theorem not_tendsto_pow_swapMatrixFinTwo :
    ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
      Tendsto (fun n : ℕ ↦ ProbabilityTheory.swapMatrixFinTwo ^ n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h00 : Tendsto (fun n : ℕ ↦ (ProbabilityTheory.swapMatrixFinTwo ^ n) 0 0) atTop
      (𝓝 (L 0 0)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL 0) 0
  have heven_atTop : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k (by omega)) tendsto_id
  have hodd_atTop : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp only [id]; omega) tendsto_id
  have heven : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (L 0 0)) :=
    (h00.comp heven_atTop).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [(swapMatrixFinTwo_pow_even_odd k).1]; simp
  have hodd : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (L 0 0)) :=
    (h00.comp hodd_atTop).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [(swapMatrixFinTwo_pow_even_odd k).2]
      norm_num [ProbabilityTheory.swapMatrixFinTwo_apply]
  have h1 : (1 : ℝ) = L 0 0 := tendsto_nhds_unique tendsto_const_nhds heven
  have h0 : (0 : ℝ) = L 0 0 := tendsto_nhds_unique tendsto_const_nhds hodd
  linarith

/-- Positive witness (Branch 1 on periodic chain): Cesàro averages of `swapMatrixFinTwo ^ k`
converge to `(1 / 2) • !![1, 1; 1, 1]`. -/
theorem tendsto_cesaro_pow_swapMatrixFinTwo :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, ProbabilityTheory.swapMatrixFinTwo ^ k)
      atTop (𝓝 ((1 / 2 : ℝ) • Matrix.of ![![(1 : ℝ), 1], ![1, 1]])) := by
  simpa only [ergodicProjection_swapMatrixFinTwo] using
    tendsto_cesaro_pow_ergodicProjection swapMatrixFinTwo_mem_rowStochastic

/-- Positive witness (Branch 2 on periodic chain): lazy powers
`((1 / 2) • 1 + (1 / 2) • swapMatrixFinTwo) ^ n` converge to `(1 / 2) • !![1, 1; 1, 1]`. -/
theorem tendsto_lazy_pow_swapMatrixFinTwo :
    Tendsto (fun n : ℕ ↦
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 / 2 : ℝ) • ProbabilityTheory.swapMatrixFinTwo) ^ n)
      atTop (𝓝 ((1 / 2 : ℝ) • Matrix.of ![![(1 : ℝ), 1], ![1, 1]])) := by
  have h := tendsto_lazy_pow_ergodicProjection swapMatrixFinTwo_mem_rowStochastic
    (α := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h
  simpa only [ergodicProjection_swapMatrixFinTwo] using h

/-- Sharpness witness for Campbell–Meyer Theorem 8.2.1: the non-stochastic matrix `!![1, -1; 0, 1]`
satisfies `¬ IsGroupInvertible (1 - M)` and `1 < drazinIndex (1 - M)`. -/
theorem not_isGroupInvertible_one_sub_finTwo_sharpness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1]]
    M ∉ rowStochastic ℝ (Fin 2) ∧ ¬ IsGroupInvertible (1 - M) ∧ 1 < drazinIndex (1 - M) := by
  intro M
  have hnot_sto : M ∉ rowStochastic ℝ (Fin 2) := fun h ↦ by
    have h01 := nonneg_of_mem_rowStochastic h (i := 0) (j := 1)
    norm_num [M] at h01
  have h1M : 1 - M = Matrix.of ![![(0 : ℝ), 1], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M]
  have hnot_grp : ¬ IsGroupInvertible (1 - M) := by
    rw [h1M]
    exact not_isGroupInvertible_fin_two_nilpotent.1
  have hlt : 1 < drazinIndex (1 - M) := by
    by_contra! hle
    exact hnot_grp (isGroupInvertible_iff_drazinIndex_le_one.mpr hle)
  exact ⟨hnot_sto, hnot_grp, hlt⟩

/-- Absorbing chain witness (Branch 4): powers of `PaperLib.Matrix.threeStateAbsorbingMatrix`
converge to `ergodicProjection PaperLib.Matrix.threeStateAbsorbingMatrix`. -/
theorem tendsto_pow_ergodicProjection_threeStateAbsorbingMatrix :
    Tendsto (fun n : ℕ ↦ PaperLib.Matrix.threeStateAbsorbingMatrix ^ n) atTop
      (𝓝 (ergodicProjection PaperLib.Matrix.threeStateAbsorbingMatrix)) :=
  tendsto_pow_ergodicProjection_of_isAbsorbingChain
    PaperLib.Matrix.isAbsorbingChain_threeStateAbsorbingMatrix

end Witnesses

end Matrix
