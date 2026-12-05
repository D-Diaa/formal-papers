module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.CoordinateSimplex
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Matrix Schatten–Hölder Trace Inequalities and Iterated Duhamel Derivative Bounds

This module develops finite-dimensional matrix Schatten–Hölder inequalities, trace bounds for
interleaved products of Hermitian matrix exponentials and arbitrary matrices, the coordinate-free
iterated Duhamel integral formula for higher Fréchet derivatives of `NormedSpace.exp`, and the
resulting sharp derivative bounds for `X ↦ Tr(exp X)` and affine Hermitian families.

Singular-value composition bounds reuse `ContinuousLinearMap.tsum_singularValue_comp_rpow_le` from
`PaperLib.Analysis.OperatorIdeal.SchattenHolder`, matrix Schatten quasinorms reuse
`Matrix.schattenNorm`, Hermitian exponential positivity reuses `Matrix.IsHermitian.posDef_exp` and
`Matrix.IsHermitian.trace_exp_pos` from `TauCeti`, simplex geometry reuses
`TauCeti.coordinateSimplex`, and first-order exponential differentiation reuses
`TauCeti.expFDeriv_apply_eq_integral`.

## Main declarations

- **Finite-matrix Schatten–Hölder and trace bounds**:
  `Matrix.schattenNorm_mul_le`, `Matrix.schattenNorm_mul_le_l2_opNorm_mul`,
  `Matrix.schattenNorm_mul_le_mul_l2_opNorm`, `Matrix.norm_trace_le_schattenNorm_one`,
  `Matrix.re_trace_exp_nonneg`, `Matrix.re_trace_exp_pos`, `Matrix.schattenNorm_exp_smul_eq`.
- **Interleaved exponential-matrix products**:
  `Matrix.interleavedExpProd` (`_def`, `_zero`, `_succ`),
  `Matrix.schattenNorm_interleavedExpProd_le`, `Matrix.norm_trace_interleavedExpProd_le`.
- **Duhamel simplex and iterated Duhamel formula**:
  `Matrix.duhamelSimplex` (`_def`, `mem_duhamelSimplex_iff`, `isCompact_duhamelSimplex`,
  `isClosed_duhamelSimplex`, `measurableSet_duhamelSimplex`),
  `Matrix.duhamelWeights` (`_def`, `_zero`, `_succ`, `sum_duhamelWeights`,
  `duhamelWeights_nonneg_of_mem`, `duhamelWeights_le_one_of_mem`),
  `Matrix.volume_real_duhamelSimplex`, `Matrix.iteratedFDeriv_exp_eq_sum_integral`,
  `Matrix.norm_iteratedFDeriv_trace_exp_le`.
- **Affine Hermitian family corollaries**:
  `Matrix.contDiff_re_trace_exp_affine`, `Matrix.abs_iteratedFDeriv_re_trace_exp_affine_le`,
  `Matrix.abs_iteratedFDeriv_normalized_re_trace_exp_affine_le`,
  `Matrix.normalized_re_trace_exp_affine_pos`, `Matrix.normalized_re_trace_exp_affine_le_exp`.
- **Sharpness and non-vacuity witnesses on `Fin 2`**:
  `Matrix.iteratedFDeriv_trace_exp_const_one`,
  `Matrix.norm_iteratedFDeriv_trace_exp_diagonal_fin_two_eq`,
  `Matrix.iteratedFDeriv_trace_exp_pauli_one_eq_zero`,
  `Matrix.iteratedFDeriv_trace_exp_pauli_two_eq`,
  `Matrix.exists_strict_norm_iteratedFDeriv_trace_exp_fin_two`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory NormedSpace Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

namespace Matrix

/-! ### Finite-Matrix Schatten–Hölder Inequality and Trace Bounds -/

section SchattenHolderMatrix

variable {𝕜 m l n : Type*} [RCLike 𝕜] [Fintype m] [Fintype l] [Fintype n]

private lemma tsum_singularValue_rpow [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    (∑' k : ℕ, ((LinearMap.toContinuousLinearMap A.toEuclideanLin).singularValue k : ℝ≥0∞) ^ p) ^
        (1 / p) = ENNReal.ofReal (schattenNorm p A) := by
  let T := LinearMap.toContinuousLinearMap A.toEuclideanLin
  have hterm (k : ℕ) : (T.singularValue k : ℝ≥0∞) ^ p =
      ENNReal.ofReal ((A.toEuclideanLin.singularValues k) ^ p) := by
    have hsv : (T.singularValue k : ℝ) = A.toEuclideanLin.singularValues k := by
      simpa [T] using T.singularValue_eq_linearMap_singularValues k
    rw [← hsv, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hp.le]
  have htsum : ∑' k : ℕ, (T.singularValue k : ℝ≥0∞) ^ p =
      ENNReal.ofReal (∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p) := by
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.range (Fintype.card n))]
    · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
            Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg k) p,
          ← Fin.sum_univ_eq_sum_range]
    · intro k hk
      have hge : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) ≤ k := by
        rw [finrank_euclideanSpace]; exact not_lt.mp (by simpa [Finset.mem_range] using hk)
      rw [A.toEuclideanLin.singularValues_of_finrank_le hge, Real.zero_rpow hp.ne',
        ENNReal.ofReal_zero]
  rw [htsum, schattenNorm_def]
  exact ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun (i : Fin (Fintype.card n)) _ ↦
      Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p)
    (one_div_pos.mpr hp).le

/-- **Finite-matrix Schatten–Hölder inequality.** For positive exponents satisfying
`1 / r = 1 / p + 1 / q`, `schattenNorm r (A * B) ≤ schattenNorm p A * schattenNorm q B`. -/
theorem schattenNorm_mul_le [DecidableEq l] [DecidableEq n] {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpqr : 1 / r = 1 / p + 1 / q)
    (A : Matrix m l 𝕜) (B : Matrix l n 𝕜) :
    schattenNorm r (A * B) ≤ schattenNorm p A * schattenNorm q B := by
  have hmul : LinearMap.toContinuousLinearMap (A * B).toEuclideanLin =
      (LinearMap.toContinuousLinearMap A.toEuclideanLin).comp
        (LinearMap.toContinuousLinearMap B.toEuclideanLin) := by
    ext1 x; change toLpLin 2 2 (A * B) x = (toLpLin 2 2 A ∘ₗ toLpLin 2 2 B) x; rw [toLpLin_mul_same]
  have h := ContinuousLinearMap.tsum_singularValue_comp_rpow_le
    (LinearMap.toContinuousLinearMap A.toEuclideanLin)
    (LinearMap.toContinuousLinearMap B.toEuclideanLin) hp hq hr hpqr
  rw [← hmul, tsum_singularValue_rpow hr (A * B), tsum_singularValue_rpow hp A,
    tsum_singularValue_rpow hq B, ← ENNReal.ofReal_mul (schattenNorm_nonneg p A)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (schattenNorm_nonneg p A) (schattenNorm_nonneg q B))).mp h

private lemma schattenNorm_le_of_singularValue_le {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (X : Matrix m₁ n₁ 𝕜) (Y : Matrix m₂ n₂ 𝕜)
    (h : ∀ k : ℕ, ((LinearMap.toContinuousLinearMap X.toEuclideanLin).singularValue k : ℝ≥0∞) ≤
      ENNReal.ofReal c * (LinearMap.toContinuousLinearMap Y.toEuclideanLin).singularValue k) :
    schattenNorm p X ≤ c * schattenNorm p Y := by
  have hsum :
      ∑' k : ℕ, ((LinearMap.toContinuousLinearMap X.toEuclideanLin).singularValue k : ℝ≥0∞) ^ p ≤
        ENNReal.ofReal c ^ p * ∑' k : ℕ,
          ((LinearMap.toContinuousLinearMap Y.toEuclideanLin).singularValue k : ℝ≥0∞) ^ p := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun k ↦ (ENNReal.rpow_le_rpow (h k) hp.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ hp.le)
  have hrpow := ENNReal.rpow_le_rpow hsum (one_div_pos.mpr hp).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one, tsum_singularValue_rpow hp X,
    tsum_singularValue_rpow hp Y, ← ENNReal.ofReal_mul hc] at hrpow
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (schattenNorm_nonneg p Y))).mp hrpow

/-- Left operator-norm ideal inequality for matrix Schatten quasinorms (`p > 0`):
`schattenNorm p (A * B) ≤ ‖A‖ * schattenNorm p B`. -/
theorem schattenNorm_mul_le_l2_opNorm_mul [DecidableEq l] [DecidableEq n] {p : ℝ} (hp : 0 < p)
    (A : Matrix m l 𝕜) (B : Matrix l n 𝕜) :
    schattenNorm p (A * B) ≤ ‖A‖ * schattenNorm p B := by
  refine schattenNorm_le_of_singularValue_le hp (norm_nonneg A) (A * B) B fun k ↦ ?_
  have hmul : LinearMap.toContinuousLinearMap (A * B).toEuclideanLin =
      (LinearMap.toContinuousLinearMap A.toEuclideanLin).comp
        (LinearMap.toContinuousLinearMap B.toEuclideanLin) := by
    ext1 x; change toLpLin 2 2 (A * B) x = (toLpLin 2 2 A ∘ₗ toLpLin 2 2 B) x; rw [toLpLin_mul_same]
  have hA : (‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖A‖ := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, l2_opNorm_def]; rfl
  rw [hmul, ← hA, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.mpr (ContinuousLinearMap.singularValue_comp_le_left _ _ k)

/-- Right operator-norm ideal inequality for matrix Schatten quasinorms (`p > 0`):
`schattenNorm p (A * B) ≤ schattenNorm p A * ‖B‖`. -/
theorem schattenNorm_mul_le_mul_l2_opNorm [DecidableEq l] [DecidableEq n] {p : ℝ} (hp : 0 < p)
    (A : Matrix m l 𝕜) (B : Matrix l n 𝕜) :
    schattenNorm p (A * B) ≤ schattenNorm p A * ‖B‖ := by
  rw [mul_comm]
  refine schattenNorm_le_of_singularValue_le hp (norm_nonneg B) (A * B) A fun k ↦ ?_
  have hmul : LinearMap.toContinuousLinearMap (A * B).toEuclideanLin =
      (LinearMap.toContinuousLinearMap A.toEuclideanLin).comp
        (LinearMap.toContinuousLinearMap B.toEuclideanLin) := by
    ext1 x; change toLpLin 2 2 (A * B) x = (toLpLin 2 2 A ∘ₗ toLpLin 2 2 B) x; rw [toLpLin_mul_same]
  have hB : (‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖B‖ := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, l2_opNorm_def]; rfl
  rw [hmul, ← hB, mul_comm, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.mpr (ContinuousLinearMap.singularValue_comp_le_right _ _ k)

/-- **Trace–nuclear norm inequality.** For every square matrix `A : Matrix n n 𝕜`,
`‖A.trace‖ ≤ schattenNorm 1 A`. -/
theorem norm_trace_le_schattenNorm_one [DecidableEq n] (A : Matrix n n 𝕜) :
    ‖A.trace‖ ≤ schattenNorm 1 A := by
  let T := A.toEuclideanLin
  let b := T.rightSingularBasis
  have htr : A.trace = ∑ i, ⟪b i, T (b i)⟫_𝕜 := by
    have h1 : A.trace = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n) T := by
      have hT : T = Matrix.toLin (EuclideanSpace.basisFun n 𝕜).toBasis
          (EuclideanSpace.basisFun n 𝕜).toBasis A := by
        simp only [T, toEuclideanLin_eq_toLin_orthonormal]
      rw [hT]; exact (Matrix.trace_toLin_eq A (EuclideanSpace.basisFun n 𝕜).toBasis).symm
    rw [h1, LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis T, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rw [htr, schattenNorm_one]
  calc ‖∑ i, ⟪b i, T (b i)⟫_𝕜‖
      ≤ ∑ i, ‖⟪b i, T (b i)⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖b i‖ * ‖T (b i)‖ := Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm _ _
    _ = ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)), T.singularValues i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [b.orthonormal.1 i, one_mul, T.norm_apply_rightSingularBasis i]
    _ = ∑ i : Fin (Fintype.card n), T.singularValues i :=
        Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ by simp

/-- The real part of the trace of the exponential of a Hermitian matrix is nonnegative. -/
theorem re_trace_exp_nonneg [DecidableEq n] {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    0 ≤ RCLike.re (NormedSpace.exp H).trace := by
  simpa only [map_zero] using (RCLike.le_iff_re_im.mp hH.posDef_exp.posSemidef.trace_nonneg).1

/-- For a nonempty index type, the real part of the trace of the exponential of a Hermitian
matrix is strictly positive. -/
theorem re_trace_exp_pos [DecidableEq n] [Nonempty n] {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    0 < RCLike.re (NormedSpace.exp H).trace := by
  have htr : (0 : 𝕜) < (NormedSpace.exp H).trace := hH.trace_exp_pos
  have hle := RCLike.le_iff_re_im.mp htr.le
  simp only [map_zero] at hle
  rcases eq_or_lt_of_le hle.1 with heq | hlt
  · exact absurd (RCLike.ext (by simp [heq]) (by simp [← hle.2])) htr.ne'
  · exact hlt

/-- **Schatten norm of a Hermitian matrix exponential.** For Hermitian `H` and `t > 0`,
`schattenNorm (1 / t) (exp (t • H)) = (re Tr(exp H)) ^ t`. -/
theorem schattenNorm_exp_smul_eq [DecidableEq n] {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    {t : ℝ} (ht : 0 < t) :
    schattenNorm (1 / t) (NormedSpace.exp (t • H)) =
      (RCLike.re (NormedSpace.exp H).trace) ^ t := by
  have htH : (t • H).IsHermitian := hH.smul (IsSelfAdjoint.all t)
  have hP : (NormedSpace.exp (t • H)).PosDef := htH.posDef_exp
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hP.posSemidef,
    hP.rpow_eq_exp_smul_cfc_log, htH.cfc_log_exp, smul_smul, one_div_mul_cancel ht.ne',
    one_smul, one_div_one_div]

end SchattenHolderMatrix

/-! ### Interleaved Exponential-Matrix Products and Multi-Factor Trace Bounds -/

section InterleavedExpProd

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The interleaved product
`exp (t 0 • H) * B 0 * exp (t 1 • H) * ⋯ * B (k - 1) * exp (t k • H)`. -/
def interleavedExpProd {k : ℕ} (H : Matrix n n 𝕜) (B : Fin k → Matrix n n 𝕜)
    (t : Fin (k + 1) → ℝ) : Matrix n n 𝕜 :=
  NormedSpace.exp (t 0 • H) *
    ((List.finRange k).map fun j ↦ B j * NormedSpace.exp (t j.succ • H)).prod

/-- Definitional expansion of `Matrix.interleavedExpProd`. -/
theorem interleavedExpProd_def {k : ℕ} (H : Matrix n n 𝕜) (B : Fin k → Matrix n n 𝕜)
    (t : Fin (k + 1) → ℝ) : interleavedExpProd H B t = NormedSpace.exp (t 0 • H) *
      ((List.finRange k).map fun j ↦ B j * NormedSpace.exp (t j.succ • H)).prod := rfl

/-- At `k = 0`, `interleavedExpProd H B t = exp (t 0 • H)`. -/
@[simp, grind =]
theorem interleavedExpProd_zero (H : Matrix n n 𝕜) (B : Fin 0 → Matrix n n 𝕜) (t : Fin 1 → ℝ) :
    interleavedExpProd H B t = NormedSpace.exp (t 0 • H) := by simp [interleavedExpProd]

/-- Recursive left-peeling identity for `Matrix.interleavedExpProd`. -/
@[simp, grind =]
theorem interleavedExpProd_succ {k : ℕ} (H : Matrix n n 𝕜) (B : Fin (k + 1) → Matrix n n 𝕜)
    (t : Fin (k + 2) → ℝ) : interleavedExpProd H B t =
      NormedSpace.exp (t 0 • H) * B 0 * interleavedExpProd H (B ∘ Fin.succ) (t ∘ Fin.succ) := by
  simp only [interleavedExpProd, List.finRange_succ, List.map_cons, List.prod_cons,
    List.map_map, Function.comp_def, Matrix.mul_assoc]

private lemma norm_interleavedExpProd_of_sum_eq_zero {k : ℕ} (H : Matrix n n 𝕜)
    (B : Fin k → Matrix n n 𝕜) (t : Fin (k + 1) → ℝ) (ht : ∀ j, 0 ≤ t j)
    (hsum : ∑ j, t j = 0) : ‖interleavedExpProd H B t‖ ≤ ∏ j : Fin k, ‖B j‖ := by
  have hall : ∀ j, t j = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ht i).mp hsum j (Finset.mem_univ j)
  induction k with
  | zero => simpa [hall 0, NormedSpace.exp_zero] using l2_opNorm_one_le (n := n) (𝕜 := 𝕜)
  | succ k ih =>
    rw [interleavedExpProd_succ, hall 0, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
      Fin.prod_univ_succ]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact ih (B ∘ Fin.succ) (t ∘ Fin.succ) (fun j ↦ ht j.succ)
      (Finset.sum_eq_zero fun j _ ↦ hall j.succ) (fun j ↦ hall j.succ)

/-- **Multi-factor interleaved Schatten–Hölder bound.** If `H` is Hermitian, `t j ≥ 0`, and
`s = ∑ j, t j > 0`, then
`schattenNorm (1 / s) (interleavedExpProd H B t) ≤ (re Tr(exp H)) ^ s * ∏ j, ‖B j‖`. -/
theorem schattenNorm_interleavedExpProd_le {k : ℕ} {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    (B : Fin k → Matrix n n 𝕜) (t : Fin (k + 1) → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : 0 < ∑ j, t j) :
    schattenNorm (1 / ∑ j, t j) (interleavedExpProd H B t) ≤
      (RCLike.re (NormedSpace.exp H).trace) ^ (∑ j, t j) * ∏ j : Fin k, ‖B j‖ := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_one] at hs ⊢
    simp only [interleavedExpProd_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact (schattenNorm_exp_smul_eq hH hs).le
  | succ k ih =>
    rw [interleavedExpProd_succ, Fin.prod_univ_succ]; rw [Fin.sum_univ_succ] at hs ⊢
    set s' : ℝ := ∑ j : Fin (k + 1), t j.succ
    have hs'_nonneg : 0 ≤ s' := Finset.sum_nonneg fun j _ ↦ ht j.succ
    have htr_nonneg : 0 ≤ RCLike.re (NormedSpace.exp H).trace := re_trace_exp_nonneg hH
    rcases eq_or_lt_of_le (ht 0) with ht0 | ht0
    · have hs'_pos : 0 < s' := by linarith
      rw [← ht0, zero_add, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
      calc schattenNorm (1 / s') (B 0 * interleavedExpProd H (B ∘ Fin.succ) (t ∘ Fin.succ))
          ≤ ‖B 0‖ * schattenNorm (1 / s') (interleavedExpProd H (B ∘ Fin.succ) (t ∘ Fin.succ)) :=
            schattenNorm_mul_le_l2_opNorm_mul (one_div_pos.mpr hs'_pos) _ _
        _ ≤ ‖B 0‖ * ((RCLike.re (NormedSpace.exp H).trace) ^ s' * ∏ j : Fin k, ‖B j.succ‖) :=
            mul_le_mul_of_nonneg_left
              (ih (B ∘ Fin.succ) (t ∘ Fin.succ) (fun j ↦ ht j.succ) hs'_pos) (norm_nonneg _)
        _ = _ := by ring
    · rcases eq_or_lt_of_le hs'_nonneg with hs'0 | hs'_pos
      · rw [← hs'0, add_zero, Matrix.mul_assoc]
        have hP : ‖B 0 * interleavedExpProd H (B ∘ Fin.succ) (t ∘ Fin.succ)‖ ≤
            ‖B 0‖ * ∏ j : Fin k, ‖B j.succ‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
          (norm_interleavedExpProd_of_sum_eq_zero H (B ∘ Fin.succ) (t ∘ Fin.succ)
            (fun j ↦ ht j.succ) hs'0.symm) (norm_nonneg _))
        refine (schattenNorm_mul_le_mul_l2_opNorm (one_div_pos.mpr ht0) _ _).trans ?_
        rw [schattenNorm_exp_smul_eq hH ht0]
        exact mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg htr_nonneg _)
      · have hleft : schattenNorm (1 / t 0) (NormedSpace.exp (t 0 • H) * B 0) ≤
            (RCLike.re (NormedSpace.exp H).trace) ^ (t 0) * ‖B 0‖ := by
          rw [← schattenNorm_exp_smul_eq hH ht0]
          exact schattenNorm_mul_le_mul_l2_opNorm (one_div_pos.mpr ht0) _ _
        have hrpow_add : (RCLike.re (NormedSpace.exp H).trace) ^ (t 0) *
            (RCLike.re (NormedSpace.exp H).trace) ^ s' =
            (RCLike.re (NormedSpace.exp H).trace) ^ (t 0 + s') := by
          rcases eq_or_lt_of_le htr_nonneg with htr0 | htr_pos
          · rw [← htr0, Real.zero_rpow ht0.ne', Real.zero_rpow hs'_pos.ne',
              Real.zero_rpow hs.ne', mul_zero]
          · exact (Real.rpow_add htr_pos (t 0) s').symm
        calc schattenNorm (1 / (t 0 + s')) (NormedSpace.exp (t 0 • H) * B 0 *
                interleavedExpProd H (B ∘ Fin.succ) (t ∘ Fin.succ))
            ≤ schattenNorm (1 / t 0) (NormedSpace.exp (t 0 • H) * B 0) *
                schattenNorm (1 / s') (interleavedExpProd H (B ∘ Fin.succ) (t ∘ Fin.succ)) :=
              schattenNorm_mul_le (one_div_pos.mpr ht0) (one_div_pos.mpr hs'_pos)
                (one_div_pos.mpr hs) (by simp only [one_div_one_div]) _ _
          _ ≤ ((RCLike.re (NormedSpace.exp H).trace) ^ (t 0) * ‖B 0‖) *
                ((RCLike.re (NormedSpace.exp H).trace) ^ s' * ∏ j : Fin k, ‖B j.succ‖) :=
              mul_le_mul hleft (ih (B ∘ Fin.succ) (t ∘ Fin.succ) (fun j ↦ ht j.succ) hs'_pos)
                (schattenNorm_nonneg _ _)
                (mul_nonneg (Real.rpow_nonneg htr_nonneg _) (norm_nonneg _))
          _ = _ := by rw [← hrpow_add]; ring

/-- **Multi-factor interleaved exponential trace inequality.** For Hermitian `H`, arbitrary
matrices `B : Fin k → Matrix n n 𝕜`, and nonnegative weights summing to `1`,
`‖Tr(interleavedExpProd H B t)‖ ≤ re Tr(exp H) * ∏ j, ‖B j‖`. -/
theorem norm_trace_interleavedExpProd_le {k : ℕ} {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    (B : Fin k → Matrix n n 𝕜) (t : Fin (k + 1) → ℝ) (ht : ∀ j, 0 ≤ t j) (hsum : ∑ j, t j = 1) :
    ‖(interleavedExpProd H B t).trace‖ ≤
      RCLike.re (NormedSpace.exp H).trace * ∏ j : Fin k, ‖B j‖ := by
  have h1 := schattenNorm_interleavedExpProd_le hH B t ht (hsum.symm ▸ zero_lt_one)
  rw [hsum, div_one, Real.rpow_one] at h1
  exact (norm_trace_le_schattenNorm_one _).trans h1

end InterleavedExpProd

/-! ### Duhamel Simplex and Volume -/

section DuhamelSimplex

/-- The standard `k`-dimensional Duhamel simplex `{t : Fin k → ℝ | (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1}`,
coinciding with `TauCeti.coordinateSimplex (Fin k)`. -/
def duhamelSimplex (k : ℕ) : Set (Fin k → ℝ) := TauCeti.coordinateSimplex (Fin k)

/-- Definitional expansion of `Matrix.duhamelSimplex`. -/
theorem duhamelSimplex_def (k : ℕ) :
    duhamelSimplex k = {t : Fin k → ℝ | (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1} := by
  ext t; exact TauCeti.mem_coordinateSimplex (Fin k) t

/-- Membership characterization for `Matrix.duhamelSimplex`. -/
@[simp, grind =] theorem mem_duhamelSimplex_iff {k : ℕ} {t : Fin k → ℝ} :
    t ∈ duhamelSimplex k ↔ (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1 :=
  TauCeti.mem_coordinateSimplex (Fin k) t

/-- The Duhamel simplex is compact. -/
theorem isCompact_duhamelSimplex (k : ℕ) : IsCompact (duhamelSimplex k) :=
  TauCeti.isCompact_coordinateSimplex (Fin k)

/-- The Duhamel simplex is closed. -/
theorem isClosed_duhamelSimplex (k : ℕ) : IsClosed (duhamelSimplex k) :=
  TauCeti.isClosed_coordinateSimplex (Fin k)

/-- The Duhamel simplex is measurable. -/
theorem measurableSet_duhamelSimplex (k : ℕ) : MeasurableSet (duhamelSimplex k) :=
  (isClosed_duhamelSimplex k).measurableSet

/-- Barycentric weights `Fin.cons (1 - ∑ j, t j) t` associated with `t : Fin k → ℝ`. -/
def duhamelWeights {k : ℕ} (t : Fin k → ℝ) : Fin (k + 1) → ℝ := Fin.cons (1 - ∑ j, t j) t

/-- Definitional expansion of `Matrix.duhamelWeights`. -/
theorem duhamelWeights_def {k : ℕ} (t : Fin k → ℝ) :
    duhamelWeights t = Fin.cons (1 - ∑ j, t j) t := rfl

/-- The zeroth Duhamel weight is the residual mass `1 - ∑ j, t j`. -/
@[simp, grind =] theorem duhamelWeights_zero {k : ℕ} (t : Fin k → ℝ) :
    duhamelWeights t 0 = 1 - ∑ j, t j := rfl

/-- Positive-index Duhamel weights recover the simplex coordinates. -/
@[simp, grind =] theorem duhamelWeights_succ {k : ℕ} (t : Fin k → ℝ) (j : Fin k) :
    duhamelWeights t j.succ = t j := rfl

/-- The Duhamel weights always sum to `1`. -/
@[simp] theorem sum_duhamelWeights {k : ℕ} (t : Fin k → ℝ) :
    ∑ j : Fin (k + 1), duhamelWeights t j = 1 := by
  rw [Fin.sum_univ_succ]; simp [duhamelWeights]

/-- Every Duhamel weight is nonnegative on `duhamelSimplex k`. -/
theorem duhamelWeights_nonneg_of_mem {k : ℕ} {t : Fin k → ℝ} (ht : t ∈ duhamelSimplex k)
    (j : Fin (k + 1)) : 0 ≤ duhamelWeights t j := by
  rw [mem_duhamelSimplex_iff] at ht
  cases j using Fin.cases with
  | zero => simp [duhamelWeights, sub_nonneg.mpr ht.2]
  | succ i => exact ht.1 i

/-- Every Duhamel weight is at most `1` on `duhamelSimplex k`. -/
theorem duhamelWeights_le_one_of_mem {k : ℕ} {t : Fin k → ℝ} (ht : t ∈ duhamelSimplex k)
    (j : Fin (k + 1)) : duhamelWeights t j ≤ 1 := by
  have hle := Finset.single_le_sum (fun i _ ↦ duhamelWeights_nonneg_of_mem ht i) (Finset.mem_univ j)
  rwa [sum_duhamelWeights] at hle

private lemma continuous_duhamelWeights {k : ℕ} : Continuous (duhamelWeights (k := k)) :=
  continuous_pi fun j ↦ by
    cases j using Fin.cases with
    | zero => exact continuous_const.sub (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
    | succ i => exact continuous_apply i

private def splitCoord {k : ℕ} (j : Fin (k + 1)) (t : Fin k → ℝ) (u : ℝ) : Fin (k + 1) → ℝ :=
  Fin.cases (Fin.cons u t) (fun r ↦ r.succ.insertNth u (Function.update t r (t r - u))) j

private def splitWeights {k : ℕ} (j : Fin (k + 1)) (w : Fin (k + 1) → ℝ) (u : ℝ) :
    Fin (k + 2) → ℝ :=
  j.succ.insertNth u (Function.update w j (w j - u))

private lemma splitWeights_zero {k : ℕ} (w : Fin (k + 1) → ℝ) (u : ℝ) :
    splitWeights (0 : Fin (k + 1)) w u = Fin.cons (w 0 - u) (Fin.cons u (w ∘ Fin.succ)) := by
  ext i; cases i using Fin.cases with
  | zero =>
    have h0 : (Fin.succ (0 : Fin (k + 1))).succAbove 0 = 0 := by simp [Fin.succAbove]
    rw [splitWeights, ← h0, Fin.insertNth_apply_succAbove]; simp
  | succ i =>
    cases i using Fin.cases with
    | zero => simp [splitWeights]
    | succ m =>
      have h1 : (Fin.succ (0 : Fin (k + 1))).succAbove m.succ = m.succ.succ := by
        simp [Fin.succAbove]
      rw [splitWeights, ← h1, Fin.insertNth_apply_succAbove]; simp

private lemma splitWeights_succ {k : ℕ} (r : Fin (k + 1)) (w : Fin (k + 2) → ℝ) (u : ℝ) :
    splitWeights r.succ w u = Fin.cons (w 0) (splitWeights r (w ∘ Fin.succ) u) := by
  ext i; cases i using Fin.cases with
  | zero =>
    have h0 : r.succ.succ.succAbove 0 = 0 := by simp [Fin.succAbove]
    rw [splitWeights, ← h0, Fin.insertNth_apply_succAbove, h0, Fin.cons_zero,
      Function.update_of_ne (Fin.succ_ne_zero r).symm]
  | succ i =>
    rw [Fin.cons_succ, splitWeights, splitWeights]
    refine r.succ.succAboveCases (by simp) (fun m ↦ ?_) i
    rw [← Fin.succ_succAbove_succ r.succ m, Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_succAbove]
    rcases eq_or_ne m r with rfl | hne
    · simp
    · simp [Fin.succ_inj, hne]

private lemma duhamelWeights_splitCoord {k : ℕ} (j : Fin (k + 1)) (t : Fin k → ℝ) (u : ℝ) :
    duhamelWeights (splitCoord j t u) = splitWeights j (duhamelWeights t) u := by
  cases j using Fin.cases with
  | zero =>
    ext i; cases i using Fin.cases with
    | zero =>
      simp only [duhamelWeights, splitCoord, splitWeights_zero, Fin.cases_zero, Fin.cons_zero,
        Fin.sum_univ_succ, Fin.cons_succ]; ring
    | succ i => cases i using Fin.cases <;> simp [duhamelWeights, splitCoord, splitWeights_zero]
  | succ r =>
    cases k with
    | zero => exact Fin.elim0 r
    | succ k =>
      have hsum : ∑ i : Fin (k + 2), splitCoord r.succ t u i = ∑ i : Fin (k + 1), t i := by
        simp only [splitCoord, Fin.cases_succ, Fin.sum_univ_succAbove _ r.succ,
          Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          Finset.sum_update_of_mem (Finset.mem_univ r)]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), Finset.sdiff_singleton_eq_erase]; ring
      ext i; cases i using Fin.cases with
      | zero =>
        rw [duhamelWeights_zero, splitWeights_succ, Fin.cons_zero, duhamelWeights_zero, hsum]
      | succ i => rw [duhamelWeights_succ, splitWeights_succ, Fin.cons_succ]; rfl

private lemma setIntegral_duhamelSimplex_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {F : (Fin (k + 1) → ℝ) → E} (hF : IntegrableOn F (duhamelSimplex (k + 1)))
    (j : Fin (k + 1)) :
    ∫ t in duhamelSimplex k, ∫ u in Icc 0 (duhamelWeights t j), F (splitCoord j t u) =
      ∫ t' in duhamelSimplex (k + 1), F t' := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) j
  have he : MeasurePreserving e.symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) j).symm
  set B : Set (ℝ × (Fin k → ℝ)) := e.symm ⁻¹' duhamelSimplex (k + 1)
  have hBm : MeasurableSet B := (measurableSet_duhamelSimplex _).preimage e.symm.measurable
  let g : ℝ × (Fin k → ℝ) → E := B.indicator fun q ↦ F (e.symm q)
  have hg_int : Integrable g := (integrable_indicator_iff hBm).2
    ((he.integrableOn_comp_preimage e.symm.measurableEmbedding).2 hF)
  cases j using Fin.cases with
  | zero =>
    have he_app (q : ℝ × (Fin k → ℝ)) : e.symm q = Fin.cons q.1 q.2 := by
      ext i; cases i using Fin.cases <;> simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hmem (t : Fin k → ℝ) (u : ℝ) :
        (u, t) ∈ B ↔ t ∈ duhamelSimplex k ∧ u ∈ Icc 0 (1 - ∑ i, t i) := by
      simp only [B, mem_preimage, he_app, mem_duhamelSimplex_iff, Fin.forall_fin_succ,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mem_Icc]
      exact ⟨fun ⟨⟨hu, ht⟩, hs⟩ ↦ ⟨⟨ht, by linarith⟩, hu, by linarith⟩,
        fun ⟨⟨ht, _⟩, hu, hs⟩ ↦ ⟨⟨hu, ht⟩, by linarith⟩⟩
    have hslice (t : Fin k → ℝ) : ∫ u, g (u, t) = (duhamelSimplex k).indicator
        (fun t ↦ ∫ u in Icc 0 (duhamelWeights t 0), F (splitCoord 0 t u)) t := by
      by_cases ht : t ∈ duhamelSimplex k
      · rw [indicator_of_mem ht, ← integral_indicator measurableSet_Icc]
        congr 1 with u; by_cases hu : u ∈ Icc 0 (duhamelWeights t 0)
        · rw [indicator_of_mem hu]; dsimp only [g]
          rw [indicator_of_mem ((hmem t u).2 ⟨ht, hu⟩), he_app]; rfl
        · rw [indicator_of_notMem hu]; dsimp only [g]
          rw [indicator_of_notMem (fun h ↦ hu ((hmem t u).1 h).2)]
      · rw [indicator_of_notMem ht]
        exact integral_eq_zero_of_ae (Eventually.of_forall fun u ↦
          indicator_of_notMem (fun h ↦ ht ((hmem t u).1 h).1) _)
    calc ∫ t in duhamelSimplex k, ∫ u in Icc 0 (duhamelWeights t 0), F (splitCoord 0 t u)
        = ∫ t, ∫ u, g (u, t) := by
          rw [← integral_indicator (measurableSet_duhamelSimplex k)]; simp_rw [← hslice]
      _ = ∫ q in B, F (e.symm q) := by
          rw [← integral_prod_symm _ hg_int, integral_indicator hBm]; rfl
      _ = ∫ t' in duhamelSimplex (k + 1), F t' :=
          he.setIntegral_preimage_emb e.symm.measurableEmbedding F (duhamelSimplex (k + 1))
  | succ r =>
    have he_app (q : ℝ × (Fin k → ℝ)) : e.symm q = r.succ.insertNth q.1 q.2 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hupd (t : Fin k → ℝ) (u : ℝ) : Function.update t r (t r - u) = t - Pi.single r u := by
      ext i; by_cases hi : i = r <;> simp [hi]
    have hmem (t : Fin k → ℝ) (u : ℝ) :
        (u, t - Pi.single r u) ∈ B ↔ t ∈ duhamelSimplex k ∧ u ∈ Icc 0 (t r) := by
      simp only [B, mem_preimage, he_app, mem_duhamelSimplex_iff, mem_Icc,
        r.succ.forall_iff_succAbove, Fin.sum_univ_succAbove _ r.succ, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
      have hsum_eq : u + ∑ i : Fin k, (t - Pi.single r u : Fin k → ℝ) i = ∑ i : Fin k, t i := by
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]; ring
      rw [hsum_eq]; constructor
      · rintro ⟨⟨hu, hsub⟩, hle⟩
        refine ⟨⟨fun i ↦ ?_, hle⟩, hu, by linarith [show 0 ≤ t r - u by simpa using hsub r]⟩
        by_cases hi : i = r
        · subst hi; linarith [show 0 ≤ t i - u by simpa using hsub i]
        · simpa [hi] using hsub i
      · rintro ⟨⟨ht, hle⟩, hu, hur⟩
        refine ⟨⟨hu, fun i ↦ ?_⟩, hle⟩
        by_cases hi : i = r
        · subst hi; simpa using sub_nonneg.mpr hur
        · simpa [hi] using ht i
    have hsm : Measurable (fun u : ℝ ↦ (Pi.single r u : Fin k → ℝ)) :=
      measurable_pi_iff.mpr fun i ↦ by
        by_cases hi : i = r; · subst hi; simpa using measurable_id'
        · simp [hi]
    let shear : ℝ × (Fin k → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
      { toFun := fun q ↦ (q.1, q.2 - Pi.single r q.1)
        invFun := fun q ↦ (q.1, q.2 + Pi.single r q.1)
        left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
        measurable_toFun := measurable_fst.prodMk (measurable_snd.sub (hsm.comp measurable_fst))
        measurable_invFun := measurable_fst.prodMk (measurable_snd.add (hsm.comp measurable_fst)) }
    have hmp : MeasurePreserving shear := (MeasurePreserving.id volume).skew_product
      (measurable_snd.sub (hsm.comp measurable_fst))
      (Eventually.of_forall fun u ↦ (measurePreserving_sub_right volume (Pi.single r u)).map_eq)
    have hslice (t : Fin k → ℝ) : ∫ u, g (shear (u, t)) = (duhamelSimplex k).indicator
        (fun t ↦ ∫ u in Icc 0 (duhamelWeights t r.succ), F (splitCoord r.succ t u)) t := by
      by_cases ht : t ∈ duhamelSimplex k
      · rw [indicator_of_mem ht, ← integral_indicator measurableSet_Icc]
        congr 1 with u; by_cases hu : u ∈ Icc 0 (duhamelWeights t r.succ)
        · rw [indicator_of_mem hu]; dsimp only [g, shear, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          rw [indicator_of_mem ((hmem t u).2 ⟨ht, hu⟩), he_app, splitCoord, Fin.cases_succ, hupd]
        · rw [indicator_of_notMem hu]
          dsimp only [g, shear, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          rw [indicator_of_notMem (fun h ↦ hu ((hmem t u).1 h).2)]
      · rw [indicator_of_notMem ht]
        exact integral_eq_zero_of_ae (Eventually.of_forall fun u ↦
          indicator_of_notMem (fun h ↦ ht ((hmem t u).1 h).1) _)
    calc ∫ t in duhamelSimplex k,
            ∫ u in Icc 0 (duhamelWeights t r.succ), F (splitCoord r.succ t u)
        = ∫ t, ∫ u, g (shear (u, t)) := by
          rw [← integral_indicator (measurableSet_duhamelSimplex k)]; simp_rw [← hslice]
      _ = ∫ q, g (shear q) :=
          (integral_prod_symm _ ((hmp.integrable_comp_emb shear.measurableEmbedding).2 hg_int)).symm
      _ = ∫ q in B, F (e.symm q) := by
          rw [hmp.integral_comp shear.measurableEmbedding g, integral_indicator hBm]
      _ = ∫ t' in duhamelSimplex (k + 1), F t' :=
          he.setIntegral_preimage_emb e.symm.measurableEmbedding F (duhamelSimplex (k + 1))

/-- **Volume of the standard `k`-dimensional Duhamel simplex:**
`(volume (duhamelSimplex k)).toReal = (k ! : ℝ)⁻¹`. -/
theorem volume_real_duhamelSimplex (k : ℕ) :
    (MeasureTheory.volume (duhamelSimplex k)).toReal = ((k.factorial : ℝ))⁻¹ := by
  induction k with
  | zero =>
    have huniv : duhamelSimplex 0 = Set.univ := by ext t; simp [mem_duhamelSimplex_iff]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; simp
    rw [huniv, hvol]; simp
  | succ k ih =>
    have hsplit (j : Fin (k + 1)) :
        ∫ t in duhamelSimplex k, duhamelWeights t j =
          (MeasureTheory.volume (duhamelSimplex (k + 1))).toReal := by
      have h1 := setIntegral_duhamelSimplex_split (k := k) (F := fun _ ↦ (1 : ℝ))
        (integrableOn_const (isCompact_duhamelSimplex (k + 1)).measure_lt_top.ne) j
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at h1
      rw [← h1]
      refine setIntegral_congr_fun (measurableSet_duhamelSimplex k) fun t ht ↦ ?_
      rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (duhamelWeights_nonneg_of_mem ht j)]
    have hsum : ((k + 1 : ℕ) : ℝ) * (MeasureTheory.volume (duhamelSimplex (k + 1))).toReal =
        (MeasureTheory.volume (duhamelSimplex k)).toReal := by
      calc ((k + 1 : ℕ) : ℝ) * (MeasureTheory.volume (duhamelSimplex (k + 1))).toReal
          = ∑ j : Fin (k + 1), ∫ t in duhamelSimplex k, duhamelWeights t j := by simp [hsplit]
        _ = ∫ t in duhamelSimplex k, ∑ j : Fin (k + 1), duhamelWeights t j :=
            (integral_finsetSum _ fun j _ ↦ ((continuous_apply j).comp
              continuous_duhamelWeights).continuousOn.integrableOn_compact
              (isCompact_duhamelSimplex k)).symm
        _ = (MeasureTheory.volume (duhamelSimplex k)).toReal := by
            simp [sum_duhamelWeights, Measure.real_def]
    rw [ih] at hsum
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    exact mul_left_cancel₀ hk1 (by rw [hsum, ← mul_assoc, mul_inv_cancel₀ hk1, one_mul])

end DuhamelSimplex

/-! ### Coordinate-Free Iterated Duhamel Formula and Exact Derivative Bound -/

section IteratedDuhamel

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private def permInsertEquiv (k : ℕ) :
    Fin (k + 1) × Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin (k + 1)) := by
  let f (p : Fin (k + 1) × Equiv.Perm (Fin k)) : Fin (k + 1) → Fin (k + 1) :=
    Fin.insertNth (α := fun _ ↦ Fin (k + 1)) p.1 0 (Fin.succ ∘ p.2)
  let toPerm (p : Fin (k + 1) × Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
    Equiv.ofBijective (f p) (by
      rw [← Finite.injective_iff_bijective]
      intro a b
      refine p.1.succAboveCases ?_ (fun i ↦ ?_) a <;>
        refine p.1.succAboveCases ?_ (fun j ↦ ?_) b <;> intro hab
      · rfl
      · simp [f] at hab; exact absurd hab.symm (Fin.succ_ne_zero _)
      · simp [f] at hab
      · simp only [f, Fin.insertNth_apply_succAbove, Function.comp_apply, Fin.succ_inj] at hab
        exact congrArg p.1.succAbove (p.2.injective hab))
  refine Equiv.ofBijective toPerm (Fintype.bijective_iff_injective_and_card _ |>.2 ⟨?_, ?_⟩)
  · rintro ⟨j₁, σ₁⟩ ⟨j₂, σ₂⟩ h
    have h0 : toPerm (j₂, σ₂) j₁ = 0 := by rw [← h]; simp [toPerm, f]
    have hj : j₁ = j₂ := (toPerm (j₂, σ₂)).injective (h0.trans (by simp [toPerm, f]))
    subst hj; congr 1; ext1 i
    simpa [toPerm, f] using congrArg (fun τ : Equiv.Perm (Fin (k + 1)) ↦ τ (j₁.succAbove i)) h
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ]

private lemma permInsertEquiv_comp {α : Type*} {k : ℕ} (Y : Fin (k + 1) → α)
    (j : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    Y ∘ (permInsertEquiv k (j, σ)) = j.insertNth (Y 0) (Fin.tail Y ∘ σ) := by
  ext1 i; refine j.succAboveCases ?_ (fun m ↦ ?_) i <;> simp [permInsertEquiv, Fin.tail]

private lemma continuous_interleavedExpProd_comp {T : Type*} [TopologicalSpace T] :
    ∀ {m : ℕ} (X : Matrix n n 𝕜) (B : Fin m → Matrix n n 𝕜) (v : T → Fin (m + 1) → ℝ),
      Continuous v → Continuous (fun t ↦ interleavedExpProd X B (v t))
  | 0, X, _, v, hv => by
    let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
    simp only [interleavedExpProd_zero]
    exact (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 0)).continuous.comp
      (((continuous_apply 0).comp hv).smul continuous_const)
  | _ + 1, X, B, v, hv => by
    let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
    simp only [interleavedExpProd_succ]
    exact (((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 0)).continuous.comp
      (((continuous_apply 0).comp hv).smul continuous_const)).mul continuous_const).mul
      (continuous_interleavedExpProd_comp X (B ∘ Fin.succ) (fun t ↦ v t ∘ Fin.succ)
        (continuous_pi fun i ↦ (continuous_apply i.succ).comp hv))

private def interleavedExpProdSubstCLM :
    {k : ℕ} → Matrix n n 𝕜 → (Fin k → Matrix n n 𝕜) → (Fin (k + 1) → ℝ) → Fin (k + 1) →
      (Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)
  | 0, _, _, _, _ => ContinuousLinearMap.id ℝ (Matrix n n 𝕜)
  | _ + 1, X, A, w, j =>
    Fin.cases
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip
        (A 0 * interleavedExpProd X (A ∘ Fin.succ) (w ∘ Fin.succ)))
      (fun r ↦ (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) (NormedSpace.exp (w 0 • X) * A 0)).comp
        (interleavedExpProdSubstCLM X (A ∘ Fin.succ) (w ∘ Fin.succ) r)) j

private lemma interleavedExpProdSubstCLM_exp_mul_exp :
    ∀ {k : ℕ} (X : Matrix n n 𝕜) (A : Fin k → Matrix n n 𝕜) (w : Fin (k + 1) → ℝ)
      (j : Fin (k + 1)) (Z : Matrix n n 𝕜) (u : ℝ),
      interleavedExpProdSubstCLM X A w j
          (NormedSpace.exp ((w j - u) • X) * Z * NormedSpace.exp (u • X)) =
        interleavedExpProd X (j.insertNth Z A) (splitWeights j w u)
  | 0, X, A, w, j, Z, u => by
    rw [Fin.eq_zero j]; simp [interleavedExpProdSubstCLM, splitWeights_zero]
  | k + 1, X, A, w, j, Z, u => by
    cases j using Fin.cases with
    | zero =>
      have h0 : Fin.insertNth (α := fun _ ↦ Matrix n n 𝕜) (0 : Fin (k + 2)) Z A 0 = Z :=
        Fin.insertNth_apply_same (α := fun _ ↦ Matrix n n 𝕜) _ _ _
      have htail :
          Fin.insertNth (α := fun _ ↦ Matrix n n 𝕜) (0 : Fin (k + 2)) Z A ∘ Fin.succ = A := by
        ext1 i; exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Matrix n n 𝕜) 0 Z A i
      simp only [interleavedExpProdSubstCLM, Fin.cases_zero, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', interleavedExpProd_succ, splitWeights_zero, Fin.cons_zero,
        h0, htail, Function.comp_def, Fin.cons_succ, Matrix.mul_assoc]
    | succ r =>
      have h0 : Fin.insertNth (α := fun _ ↦ Matrix n n 𝕜) r.succ Z A 0 = A 0 := by
        have h : r.succ.succAbove 0 = 0 := by simp [Fin.succAbove]
        rw [← h]; exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Matrix n n 𝕜) r.succ Z A 0
      have htail : Fin.insertNth (α := fun _ ↦ Matrix n n 𝕜) r.succ Z A ∘ Fin.succ =
          r.insertNth Z (A ∘ Fin.succ) := by
        ext1 i; refine r.succAboveCases (by simp) (fun m ↦ ?_) i
        simp only [Function.comp_apply, ← Fin.succ_succAbove_succ r m]
        exact (Fin.insertNth_apply_succAbove (α := fun _ ↦ Matrix n n 𝕜) r.succ Z A m.succ).trans
          (Fin.insertNth_apply_succAbove (α := fun _ ↦ Matrix n n 𝕜) r Z (A ∘ Fin.succ) m).symm
      have hw : Fin.cons (w 0) (splitWeights r (w ∘ Fin.succ) u) ∘ Fin.succ =
          splitWeights r (w ∘ Fin.succ) u := by ext1 i; simp
      rw [interleavedExpProdSubstCLM, Fin.cases_succ, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply', interleavedExpProd_succ, splitWeights_succ, Fin.cons_zero,
        h0, htail, hw]
      exact congrArg _
        (interleavedExpProdSubstCLM_exp_mul_exp X (A ∘ Fin.succ) (w ∘ Fin.succ) r Z u)

private lemma continuous_interleavedExpProdSubstCLM_comp {T : Type*} [TopologicalSpace T] :
    ∀ {k : ℕ} (X : Matrix n n 𝕜) (A : Fin k → Matrix n n 𝕜) (w : T → Fin (k + 1) → ℝ)
      (_hw : Continuous w) (j : Fin (k + 1)),
      Continuous (fun t : T ↦ interleavedExpProdSubstCLM X A (w t) j)
  | 0, _, _, _, _, _ => continuous_const
  | _ + 1, X, A, w, hw, j => by
    let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
    cases j using Fin.cases with
    | zero =>
      exact ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip.continuous).comp
        (continuous_const.mul (continuous_interleavedExpProd_comp X (A ∘ Fin.succ)
          (fun t ↦ w t ∘ Fin.succ) (continuous_pi fun i ↦ (continuous_apply i.succ).comp hw)))
    | succ r =>
      have hleft : Continuous (fun t ↦ ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)
          (NormedSpace.exp (w t 0 • X) * A 0)) :=
        (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).continuous.comp
          ((((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 0)).continuous).comp
            (((continuous_apply 0).comp hw).smul continuous_const)).mul continuous_const)
      exact hleft.clm_comp (continuous_interleavedExpProdSubstCLM_comp X (A ∘ Fin.succ)
        (fun t ↦ w t ∘ Fin.succ) (continuous_pi fun i ↦ (continuous_apply i.succ).comp hw) r)

private lemma hasFDerivAt_interleavedExpProd :
    ∀ {k : ℕ} (X : Matrix n n 𝕜) (A : Fin k → Matrix n n 𝕜) (w : Fin (k + 1) → ℝ),
      HasFDerivAt (fun U ↦ interleavedExpProd U A w)
        (∑ j : Fin (k + 1), (interleavedExpProdSubstCLM X A w j).comp
          ((TauCeti.expFDeriv ℝ (w j • X)).comp (w j • ContinuousLinearMap.id ℝ (Matrix n n 𝕜)))) X
  | 0, X, _, w => by
    let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
    rw [Fin.sum_univ_one]
    simp only [interleavedExpProd_zero, interleavedExpProdSubstCLM, ContinuousLinearMap.id_comp]
    exact (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (w 0 • X)).comp X ((hasFDerivAt_id X).const_smul (w 0))
  | _ + 1, X, A, w => by
    let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
    have h0 : HasFDerivAt (fun U : Matrix n n 𝕜 ↦ NormedSpace.exp (w 0 • U) * A 0)
        (((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (A 0)).comp
          ((TauCeti.expFDeriv ℝ (w 0 • X)).comp
            (w 0 • ContinuousLinearMap.id ℝ (Matrix n n 𝕜)))) X :=
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (A 0)).hasFDerivAt.comp X
        ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (w 0 • X)).comp X ((hasFDerivAt_id X).const_smul (w 0)))
    have hmul := (h0.mul'
      (hasFDerivAt_interleavedExpProd X (A ∘ Fin.succ) (w ∘ Fin.succ))).congr_of_eventuallyEq
      (Eventually.of_forall fun U ↦ interleavedExpProd_succ U A w)
    refine hmul.congr_fderiv ?_
    ext1 Z
    simp only [Fin.sum_univ_succ, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.flip_apply, interleavedExpProdSubstCLM, Fin.cases_zero, Fin.cases_succ,
      Function.comp_apply, smul_eq_mul, op_smul_eq_mul, mul_add, Finset.mul_sum, Matrix.mul_assoc]
    rw [add_comm]

private lemma norm_exp_smul_le_of_mem {U : Matrix n n 𝕜} {R a : ℝ} (hU : ‖U‖ ≤ R)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : ‖NormedSpace.exp (a • U)‖ ≤ Real.exp R := by
  let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  refine (TauCeti.norm_exp_le_exp_norm l2_opNorm_one_le (a • U)).trans ?_
  rw [Real.exp_le_exp, norm_smul, Real.norm_of_nonneg ha0]; nlinarith [norm_nonneg U]

private lemma norm_interleavedExpProd_le_of_le {k : ℕ} {U : Matrix n n 𝕜}
    (A : Fin k → Matrix n n 𝕜) {w : Fin (k + 1) → ℝ} {R : ℝ}
    (hU : ‖U‖ ≤ R) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) :
    ‖interleavedExpProd U A w‖ ≤ Real.exp R ^ (k + 1) * ∏ j : Fin k, ‖A j‖ := by
  induction k with
  | zero => simpa [interleavedExpProd_zero] using norm_exp_smul_le_of_mem hU (hw0 0) (hw1 0)
  | succ k ih =>
    rw [interleavedExpProd_succ, Fin.prod_univ_succ, pow_succ']
    have h1 := norm_exp_smul_le_of_mem hU (hw0 0) (hw1 0)
    have h2 : ‖interleavedExpProd U (A ∘ Fin.succ) (w ∘ Fin.succ)‖ ≤
        Real.exp R ^ (k + 1) * ∏ j : Fin k, ‖A j.succ‖ :=
      ih (A ∘ Fin.succ) (w := w ∘ Fin.succ) (fun j ↦ hw0 j.succ) (fun j ↦ hw1 j.succ)
    calc ‖NormedSpace.exp (w 0 • U) * A 0 * interleavedExpProd U (A ∘ Fin.succ) (w ∘ Fin.succ)‖
        ≤ ‖NormedSpace.exp (w 0 • U)‖ * ‖A 0‖ *
            ‖interleavedExpProd U (A ∘ Fin.succ) (w ∘ Fin.succ)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp R * ‖A 0‖ * (Real.exp R ^ (k + 1) * ∏ j : Fin k, ‖A j.succ‖) := by gcongr
      _ = Real.exp R * Real.exp R ^ (k + 1) * (‖A 0‖ * ∏ j : Fin k, ‖A j.succ‖) := by ring

private lemma norm_interleavedExpProdSubstCLM_le :
    ∀ {k : ℕ} {U : Matrix n n 𝕜} (A : Fin k → Matrix n n 𝕜) {w : Fin (k + 1) → ℝ} {R : ℝ}
      (_hU : ‖U‖ ≤ R) (_hw0 : ∀ j, 0 ≤ w j) (_hw1 : ∀ j, w j ≤ 1) (j : Fin (k + 1)),
      ‖interleavedExpProdSubstCLM U A w j‖ ≤ Real.exp R ^ k * ∏ i : Fin k, ‖A i‖
  | 0, _, _, _, _, _, _, _, _ => by
    simp only [interleavedExpProdSubstCLM, pow_zero, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one]; exact ContinuousLinearMap.norm_id_le
  | k + 1, U, A, w, R, hU, hw0, hw1, j => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M ↦ ?_
    cases j using Fin.cases with
    | zero =>
      rw [Fin.prod_univ_succ]
      simp only [interleavedExpProdSubstCLM, Fin.cases_zero, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', ← Matrix.mul_assoc]
      have htail : ‖interleavedExpProd U (A ∘ Fin.succ) (w ∘ Fin.succ)‖ ≤
          Real.exp R ^ (k + 1) * ∏ i : Fin k, ‖A i.succ‖ :=
        norm_interleavedExpProd_le_of_le (A ∘ Fin.succ) hU
          (fun i ↦ hw0 i.succ) (fun i ↦ hw1 i.succ)
      calc ‖M * A 0 * interleavedExpProd U (A ∘ Fin.succ) (w ∘ Fin.succ)‖
          ≤ ‖M‖ * ‖A 0‖ * ‖interleavedExpProd U (A ∘ Fin.succ) (w ∘ Fin.succ)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ‖M‖ * ‖A 0‖ * (Real.exp R ^ (k + 1) * ∏ i : Fin k, ‖A i.succ‖) := by gcongr
        _ = Real.exp R ^ (k + 1) * (‖A 0‖ * ∏ i : Fin k, ‖A i.succ‖) * ‖M‖ := by ring
    | succ r =>
      rw [Fin.prod_univ_succ, pow_succ']
      simp only [interleavedExpProdSubstCLM, Fin.cases_succ, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply']
      have h0 := norm_exp_smul_le_of_mem hU (hw0 0) (hw1 0)
      have hsub : ‖interleavedExpProdSubstCLM U (A ∘ Fin.succ) (w ∘ Fin.succ) r‖ ≤
          Real.exp R ^ k * ∏ i : Fin k, ‖A i.succ‖ :=
        norm_interleavedExpProdSubstCLM_le (A ∘ Fin.succ) hU
          (fun i ↦ hw0 i.succ) (fun i ↦ hw1 i.succ) r
      calc ‖NormedSpace.exp (w 0 • U) * A 0 *
              interleavedExpProdSubstCLM U (A ∘ Fin.succ) (w ∘ Fin.succ) r M‖
          ≤ ‖NormedSpace.exp (w 0 • U)‖ * ‖A 0‖ *
              (‖interleavedExpProdSubstCLM U (A ∘ Fin.succ) (w ∘ Fin.succ) r‖ * ‖M‖) :=
            (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _)
              (ContinuousLinearMap.le_opNorm _ M) (norm_nonneg _) (by positivity))
        _ ≤ Real.exp R * ‖A 0‖ * ((Real.exp R ^ k * ∏ i : Fin k, ‖A i.succ‖) * ‖M‖) := by gcongr
        _ = Real.exp R * Real.exp R ^ k * (‖A 0‖ * ∏ i : Fin k, ‖A i.succ‖) * ‖M‖ := by ring

private lemma norm_expFDeriv_smul_le {U : Matrix n n 𝕜} {R a : ℝ} (hU : ‖U‖ ≤ R)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ‖(TauCeti.expFDeriv ℝ (a • U)).comp (a • ContinuousLinearMap.id ℝ (Matrix n n 𝕜))‖ ≤
      Real.exp (2 * R) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Z ↦ ?_
  rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    TauCeti.expFDeriv_apply_eq_integral]
  have hle : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖NormedSpace.exp ((1 - s) • (a • U)) * (a • Z) * NormedSpace.exp (s • (a • U))‖ ≤
        Real.exp (2 * R) * ‖Z‖ := fun s hs ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hs
    have h1 := norm_exp_smul_le_of_mem hU
      (mul_nonneg (sub_nonneg.mpr hs.2) ha0) (by nlinarith [hs.1])
    have h2 := norm_exp_smul_le_of_mem hU (mul_nonneg hs.1.le ha0) (by nlinarith [hs.2])
    have h3 : ‖a • Z‖ ≤ ‖Z‖ := by
      rw [norm_smul, Real.norm_of_nonneg ha0]; exact mul_le_of_le_one_left (norm_nonneg Z) ha1
    rw [smul_smul, smul_smul]
    calc ‖NormedSpace.exp (((1 - s) * a) • U) * (a • Z) * NormedSpace.exp ((s * a) • U)‖
        ≤ ‖NormedSpace.exp (((1 - s) * a) • U)‖ * ‖a • Z‖ * ‖NormedSpace.exp ((s * a) • U)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp R * ‖Z‖ * Real.exp R := by gcongr
      _ = Real.exp (2 * R) * ‖Z‖ := by rw [two_mul, Real.exp_add]; ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hle

private lemma expFDeriv_smul_eq_integral_Icc (X Z : Matrix n n 𝕜) {a : ℝ} (ha : 0 ≤ a) :
    TauCeti.expFDeriv ℝ (a • X) (a • Z) =
      ∫ u in Icc 0 a, NormedSpace.exp ((a - u) • X) * Z * NormedSpace.exp (u • X) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · rw [TauCeti.expFDeriv_apply_eq_integral]
    have hpull : (∫ s in (0 : ℝ)..1,
          NormedSpace.exp ((1 - s) • (a • X)) * (a • Z) * NormedSpace.exp (s • (a • X))) =
        a • ∫ s in (0 : ℝ)..1,
          NormedSpace.exp ((a - s * a) • X) * Z * NormedSpace.exp ((s * a) • X) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [show (1 - s) • (a • X) = (a - s * a) • X by rw [smul_smul]; congr 1; ring,
        smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hchg := intervalIntegral.integral_comp_mul_right
      (fun u : ℝ ↦ NormedSpace.exp ((a - u) • X) * Z * NormedSpace.exp (u • X)) ha_pos.ne'
      (a := (0 : ℝ)) (b := 1)
    rw [zero_mul, one_mul] at hchg
    rw [hpull, hchg, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul,
      intervalIntegral.integral_of_le ha, integral_Icc_eq_integral_Ioc]

private lemma continuous_expFDeriv_matrix :
    Continuous (fun U : Matrix n n 𝕜 ↦ TauCeti.expFDeriv ℝ U) := by
  let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  have hf : (fun U : Matrix n n 𝕜 ↦ TauCeti.expFDeriv ℝ U) =
      fderiv ℝ (NormedSpace.exp : Matrix n n 𝕜 → Matrix n n 𝕜) := by
    ext1 U; exact (TauCeti.fderiv_exp (𝕂 := ℝ) U).symm
  rw [hf]; exact (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 1)).continuous_fderiv one_ne_zero

private def interleavedDerivTerm {k : ℕ} (U : Matrix n n 𝕜) (A : Fin k → Matrix n n 𝕜)
    (w : Fin (k + 1) → ℝ) (j : Fin (k + 1)) : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
  (interleavedExpProdSubstCLM U A w j).comp
    ((TauCeti.expFDeriv ℝ (w j • U)).comp (w j • ContinuousLinearMap.id ℝ (Matrix n n 𝕜)))

private lemma continuous_interleavedDerivTerm {k : ℕ} (X : Matrix n n 𝕜)
    (A : Fin k → Matrix n n 𝕜) (j : Fin (k + 1)) :
    Continuous (fun t : Fin k → ℝ ↦ interleavedDerivTerm X A (duhamelWeights t) j) :=
  (continuous_interleavedExpProdSubstCLM_comp X A duhamelWeights
    continuous_duhamelWeights j).clm_comp
    (((continuous_expFDeriv_matrix (𝕜 := 𝕜) (n := n)).comp
      (((continuous_apply j).comp continuous_duhamelWeights).smul continuous_const)).clm_comp
      (((continuous_apply j).comp continuous_duhamelWeights).smul continuous_const))

private lemma hasFDerivAt_integral_interleavedExpProd {k : ℕ} (X : Matrix n n 𝕜)
    (A : Fin k → Matrix n n 𝕜) :
    HasFDerivAt (fun U : Matrix n n 𝕜 ↦
        ∫ t in duhamelSimplex k, interleavedExpProd U A (duhamelWeights t))
      (∫ t in duhamelSimplex k, ∑ j : Fin (k + 1),
        interleavedDerivTerm X A (duhamelWeights t) j) X := by
  set R : ℝ := ‖X‖ + 1
  set C : ℝ := ((k + 1 : ℕ) : ℝ) * (Real.exp R ^ k * (∏ i : Fin k, ‖A i‖) * Real.exp (2 * R))
  have hbound : ∀ᵐ t ∂volume.restrict (duhamelSimplex k), ∀ U ∈ Metric.ball X 1,
      ‖∑ j : Fin (k + 1), interleavedDerivTerm U A (duhamelWeights t) j‖ ≤ C := by
    filter_upwards [ae_restrict_mem (measurableSet_duhamelSimplex k)] with t ht U hU
    have hUnorm : ‖U‖ ≤ R := by
      have hd : ‖U - X‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hU
      linarith [sub_add_cancel U X ▸ norm_add_le (U - X) X]
    calc ‖∑ j : Fin (k + 1), interleavedDerivTerm U A (duhamelWeights t) j‖
        ≤ ∑ j : Fin (k + 1), ‖interleavedDerivTerm U A (duhamelWeights t) j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (k + 1), (Real.exp R ^ k * (∏ i : Fin k, ‖A i‖) * Real.exp (2 * R)) :=
          Finset.sum_le_sum fun j _ ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
            mul_le_mul (norm_interleavedExpProdSubstCLM_le A hUnorm
              (duhamelWeights_nonneg_of_mem ht) (duhamelWeights_le_one_of_mem ht) j)
              (norm_expFDeriv_smul_le hUnorm
                (duhamelWeights_nonneg_of_mem ht j) (duhamelWeights_le_one_of_mem ht j))
              (norm_nonneg _) (by positivity)
      _ = C := by simp [C]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds X zero_lt_one)
    (Eventually.of_forall fun U ↦ (continuous_interleavedExpProd_comp U A duhamelWeights
      continuous_duhamelWeights).aestronglyMeasurable)
    ((continuous_interleavedExpProd_comp X A duhamelWeights
      continuous_duhamelWeights).continuousOn.integrableOn_compact (isCompact_duhamelSimplex k))
    (continuous_finsetSum _ fun j _ ↦ continuous_interleavedDerivTerm X A j).aestronglyMeasurable
    hbound (integrableOn_const (isCompact_duhamelSimplex k).measure_lt_top.ne)
    (Eventually.of_forall fun t U _ ↦ hasFDerivAt_interleavedExpProd U A (duhamelWeights t))

private lemma fderiv_integral_interleavedExpProd {k : ℕ} (X Z : Matrix n n 𝕜)
    (A : Fin k → Matrix n n 𝕜) :
    fderiv ℝ (fun U : Matrix n n 𝕜 ↦
        ∫ t in duhamelSimplex k, interleavedExpProd U A (duhamelWeights t)) X Z =
      ∑ j : Fin (k + 1), ∫ t' in duhamelSimplex (k + 1),
        interleavedExpProd X (j.insertNth Z A) (duhamelWeights t') := by
  let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  rw [(hasFDerivAt_integral_interleavedExpProd X A).fderiv,
    ContinuousLinearMap.integral_apply ((continuous_finsetSum _ fun j _ ↦
      continuous_interleavedDerivTerm X A j).continuousOn.integrableOn_compact
      (isCompact_duhamelSimplex k)) Z]
  simp_rw [sum_apply]
  rw [integral_finsetSum _ fun j _ ↦ ((continuous_interleavedDerivTerm X A j).clm_apply
    continuous_const).continuousOn.integrableOn_compact (isCompact_duhamelSimplex k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ∫ t in duhamelSimplex k, interleavedDerivTerm X A (duhamelWeights t) j Z =
      ∫ t in duhamelSimplex k, ∫ u in Icc 0 (duhamelWeights t j),
        interleavedExpProd X (j.insertNth Z A) (duhamelWeights (splitCoord j t u)) := by
    refine setIntegral_congr_fun (measurableSet_duhamelSimplex k) fun t ht ↦ ?_
    simp only [interleavedDerivTerm, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    rw [expFDeriv_smul_eq_integral_Icc X Z (duhamelWeights_nonneg_of_mem ht j)]
    have hexp := (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 0) (A := Matrix n n 𝕜)).continuous
    have hint_u : IntegrableOn (fun u : ℝ ↦ NormedSpace.exp ((duhamelWeights t j - u) • X) * Z *
        NormedSpace.exp (u • X)) (Icc 0 (duhamelWeights t j)) :=
      (((hexp.comp ((continuous_const.sub continuous_id).smul continuous_const)).mul
        continuous_const).mul
        (hexp.comp (continuous_id.smul continuous_const))).continuousOn.integrableOn_compact
        isCompact_Icc
    rw [← (interleavedExpProdSubstCLM X A (duhamelWeights t) j).integral_comp_comm hint_u]
    exact setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by
      rw [interleavedExpProdSubstCLM_exp_mul_exp, duhamelWeights_splitCoord]
  rw [hinner]
  exact setIntegral_duhamelSimplex_split ((continuous_interleavedExpProd_comp X (j.insertNth Z A)
    duhamelWeights continuous_duhamelWeights).continuousOn.integrableOn_compact
    (isCompact_duhamelSimplex (k + 1))) j

/-- **Coordinate-free iterated Duhamel formula for `NormedSpace.exp` on matrices.** For every
`k : ℕ`, `X : Matrix n n 𝕜`, and directions `Y : Fin k → Matrix n n 𝕜`,
`iteratedFDeriv ℝ k NormedSpace.exp X Y` equals the sum over `σ : Equiv.Perm (Fin k)` of the
integral of `interleavedExpProd X (Y ∘ σ) (duhamelWeights t)` over `duhamelSimplex k`. -/
theorem iteratedFDeriv_exp_eq_sum_integral {k : ℕ} (X : Matrix n n 𝕜)
    (Y : Fin k → Matrix n n 𝕜) :
    iteratedFDeriv ℝ k (NormedSpace.exp : Matrix n n 𝕜 → Matrix n n 𝕜) X Y =
      ∑ σ : Equiv.Perm (Fin k),
        ∫ t in duhamelSimplex k, interleavedExpProd X (Y ∘ σ) (duhamelWeights t) := by
  let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  induction k generalizing X with
  | zero =>
    rw [iteratedFDeriv_zero_apply]
    have h1 : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext σ; simp [Subsingleton.elim σ 1]
    rw [h1, Finset.sum_singleton]
    have hconst (t : Fin 0 → ℝ) :
        interleavedExpProd X (Y ∘ (1 : Equiv.Perm (Fin 0))) (duhamelWeights t) =
          NormedSpace.exp X := by simp [interleavedExpProd_zero, duhamelWeights]
    simp_rw [hconst]
    rw [setIntegral_const, Measure.real_def, volume_real_duhamelSimplex 0]; simp
  | succ k ih =>
    have hdiff_iter : DifferentiableAt ℝ
        (iteratedFDeriv ℝ k (NormedSpace.exp : Matrix n n 𝕜 → Matrix n n 𝕜)) X :=
      ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := (k + 1 : ℕ))).differentiable_iteratedFDeriv
        (by norm_cast; exact Nat.lt_succ_self k)).differentiableAt
    rw [hdiff_iter.iteratedFDeriv_succ_apply_left']
    have hfun : (fun U : Matrix n n 𝕜 ↦
          iteratedFDeriv ℝ k (NormedSpace.exp : Matrix n n 𝕜 → Matrix n n 𝕜) U (Fin.tail Y)) =
        fun U ↦ ∑ σ : Equiv.Perm (Fin k),
          ∫ t in duhamelSimplex k, interleavedExpProd U (Fin.tail Y ∘ σ) (duhamelWeights t) := by
      ext1 U; exact ih U (Fin.tail Y)
    have hsum_diff : HasFDerivAt (fun U : Matrix n n 𝕜 ↦ ∑ σ : Equiv.Perm (Fin k),
          ∫ t in duhamelSimplex k, interleavedExpProd U (Fin.tail Y ∘ σ) (duhamelWeights t))
        (∑ σ : Equiv.Perm (Fin k), fderiv ℝ (fun U : Matrix n n 𝕜 ↦
          ∫ t in duhamelSimplex k, interleavedExpProd U (Fin.tail Y ∘ σ) (duhamelWeights t)) X) X :=
      HasFDerivAt.fun_sum fun σ _ ↦
        (hasFDerivAt_integral_interleavedExpProd X (Fin.tail Y ∘ σ)).differentiableAt.hasFDerivAt
    rw [hfun, hsum_diff.fderiv, sum_apply]
    simp_rw [fderiv_integral_interleavedExpProd]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (permInsertEquiv k) _ _ fun ⟨j, σ⟩ ↦ ?_
    simp only [permInsertEquiv_comp Y j σ]

private lemma iteratedFDeriv_trace_exp_eq {k : ℕ} (X : Matrix n n 𝕜) (Y : Fin k → Matrix n n 𝕜) :
    iteratedFDeriv ℝ k (fun U : Matrix n n 𝕜 ↦ (NormedSpace.exp U).trace) X Y =
      (iteratedFDeriv ℝ k (NormedSpace.exp : Matrix n n 𝕜 → Matrix n n 𝕜) X Y).trace := by
  let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  let trCLM : Matrix n n 𝕜 →L[ℝ] 𝕜 :=
    ((Matrix.traceLinearMap n 𝕜 𝕜).restrictScalars ℝ).toContinuousLinearMap
  exact DFunLike.congr_fun
    (trCLM.iteratedFDeriv_comp_left
      (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := (k : ℕ∞))).contDiffAt (i := k) (x := X) le_rfl) Y

/-- **Sharp coordinate-free trace-exponential derivative bound.** For Hermitian `H : Matrix n n 𝕜`
and arbitrary directions `Y : Fin k → Matrix n n 𝕜`,
`‖iteratedFDeriv ℝ k (fun X ↦ (exp X).trace) H Y‖ ≤ re Tr(exp H) * ∏ j, ‖Y j‖`. -/
theorem norm_iteratedFDeriv_trace_exp_le {k : ℕ} {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    (Y : Fin k → Matrix n n 𝕜) :
    ‖iteratedFDeriv ℝ k (fun X : Matrix n n 𝕜 ↦ (NormedSpace.exp X).trace) H Y‖ ≤
      RCLike.re (NormedSpace.exp H).trace * ∏ j : Fin k, ‖Y j‖ := by
  let trCLM : Matrix n n 𝕜 →L[ℝ] 𝕜 :=
    ((Matrix.traceLinearMap n 𝕜 𝕜).restrictScalars ℝ).toContinuousLinearMap
  rw [iteratedFDeriv_trace_exp_eq, iteratedFDeriv_exp_eq_sum_integral]
  change ‖trCLM (∑ σ : Equiv.Perm (Fin k),
      ∫ t in duhamelSimplex k, interleavedExpProd H (Y ∘ σ) (duhamelWeights t))‖ ≤ _
  rw [map_sum]
  have hterm (σ : Equiv.Perm (Fin k)) :
      ‖trCLM (∫ t in duhamelSimplex k, interleavedExpProd H (Y ∘ σ) (duhamelWeights t))‖ ≤
        ((k.factorial : ℝ))⁻¹ * (RCLike.re (NormedSpace.exp H).trace * ∏ j : Fin k, ‖Y j‖) := by
    have hint : IntegrableOn (fun t : Fin k → ℝ ↦
        interleavedExpProd H (Y ∘ σ) (duhamelWeights t)) (duhamelSimplex k) volume :=
      (continuous_interleavedExpProd_comp H (Y ∘ σ) duhamelWeights
        continuous_duhamelWeights).continuousOn.integrableOn_compact (isCompact_duhamelSimplex k)
    rw [← trCLM.integral_comp_comm hint]
    have hbound : ∀ t ∈ duhamelSimplex k,
        ‖trCLM (interleavedExpProd H (Y ∘ σ) (duhamelWeights t))‖ ≤
          RCLike.re (NormedSpace.exp H).trace * ∏ j : Fin k, ‖Y j‖ := fun t ht ↦ by
      have h1 := norm_trace_interleavedExpProd_le hH (Y ∘ σ) (duhamelWeights t)
        (duhamelWeights_nonneg_of_mem ht) (sum_duhamelWeights t)
      have hprod : ∏ j : Fin k, ‖(Y ∘ σ) j‖ = ∏ j : Fin k, ‖Y j‖ :=
        Equiv.prod_comp σ (fun j ↦ ‖Y j‖)
      rw [hprod] at h1
      simpa only [trCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
        Matrix.traceLinearMap_apply] using h1
    calc ‖∫ t in duhamelSimplex k, trCLM (interleavedExpProd H (Y ∘ σ) (duhamelWeights t))‖
        ≤ (RCLike.re (NormedSpace.exp H).trace * ∏ j : Fin k, ‖Y j‖) *
            (volume (duhamelSimplex k)).toReal :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const
            (isCompact_duhamelSimplex k).measure_lt_top hbound
      _ = ((k.factorial : ℝ))⁻¹ * (RCLike.re (NormedSpace.exp H).trace * ∏ j : Fin k, ‖Y j‖) := by
          rw [volume_real_duhamelSimplex, mul_comm]
  calc ‖∑ σ : Equiv.Perm (Fin k),
          trCLM (∫ t in duhamelSimplex k, interleavedExpProd H (Y ∘ σ) (duhamelWeights t))‖
      ≤ ∑ σ : Equiv.Perm (Fin k),
          ‖trCLM (∫ t in duhamelSimplex k, interleavedExpProd H (Y ∘ σ) (duhamelWeights t))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k),
          ((k.factorial : ℝ))⁻¹ * (RCLike.re (NormedSpace.exp H).trace * ∏ j : Fin k, ‖Y j‖) :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = RCLike.re (NormedSpace.exp H).trace * ∏ j : Fin k, ‖Y j‖ := by
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]

end IteratedDuhamel

/-! ### Affine Hermitian Family Corollaries -/

section AffineHermitianFamily

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_sum_real_smul {M : ι → Matrix n n ℂ}
    (hM : ∀ i, (M i).IsHermitian) (g : ι → ℝ) : (∑ i : ι, (g i : ℂ) • M i).IsHermitian := by
  refine Finset.sum_induction (fun i ↦ (g i : ℂ) • M i) (fun X : Matrix n n ℂ ↦ X.IsHermitian)
    (fun _ _ ha hb ↦ ha.add hb) isHermitian_zero fun i _ ↦ ?_
  rw [show (g i : ℂ) • M i = g i • M i by ext a b; simp [Complex.real_smul]]
  exact (hM i).smul (IsSelfAdjoint.all (g i))

/-- The map `g ↦ Re Tr(exp (∑ i, g_i M_i))` is `C^∞` on `ι → ℝ`. -/
theorem contDiff_re_trace_exp_affine (M : ι → Matrix n n ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun g : ι → ℝ ↦
      Complex.re (NormedSpace.exp (∑ i : ι, (g i : ℂ) • M i)).trace) := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  let L : (ι → ℝ) →L[ℝ] Matrix n n ℂ :=
    ∑ i : ι, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).smulRight (M i)
  let trCLM : Matrix n n ℂ →L[ℝ] ℂ :=
    ((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
  have hfun : (fun g : ι → ℝ ↦ Complex.re (NormedSpace.exp (∑ i : ι, (g i : ℂ) • M i)).trace) =
      Complex.reCLM ∘ trCLM ∘ NormedSpace.exp ∘ L := by ext g; simp [L, trCLM]
  rw [hfun]
  exact Complex.reCLM.contDiff.comp (trCLM.contDiff.comp
    ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := (⊤ : ℕ∞))).comp L.contDiff))

/-- **Affine Hermitian family iterated partial derivative bound.** For Hermitian
`M : ι → Matrix n n ℂ`, `k : ℕ`, `idx : Fin k → ι`, and `g : ι → ℝ`,
`|D^k f(g)(e_{idx 0}, …, e_{idx (k-1)})| ≤ (∏ r, ‖M (idx r)‖) * f(g)`
where `f(g) = Re Tr(exp (∑ i, g_i M_i))`. -/
theorem abs_iteratedFDeriv_re_trace_exp_affine_le [DecidableEq ι]
    {M : ι → Matrix n n ℂ} (hM : ∀ i, (M i).IsHermitian) {k : ℕ}
    (idx : Fin k → ι) (g : ι → ℝ) :
    |iteratedFDeriv ℝ k (fun x : ι → ℝ ↦
        Complex.re (NormedSpace.exp (∑ i : ι, (x i : ℂ) • M i)).trace) g
        (fun r ↦ Pi.single (idx r) (1 : ℝ))| ≤
      (∏ r : Fin k, ‖M (idx r)‖) *
        Complex.re (NormedSpace.exp (∑ i : ι, (g i : ℂ) • M i)).trace := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  let L : (ι → ℝ) →L[ℝ] Matrix n n ℂ :=
    ∑ i : ι, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).smulRight (M i)
  have hL (x : ι → ℝ) : L x = ∑ i : ι, (x i : ℂ) • M i := by simp [L]
  have hL_single (i : ι) : L (Pi.single i (1 : ℝ)) = M i := by
    rw [hL, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcomp :
      iteratedFDeriv ℝ k (fun x : ι → ℝ ↦
          Complex.re (NormedSpace.exp (∑ i : ι, (x i : ℂ) • M i)).trace) g
          (fun r ↦ Pi.single (idx r) (1 : ℝ)) =
        Complex.re (iteratedFDeriv ℝ k (fun X : Matrix n n ℂ ↦ (NormedSpace.exp X).trace)
          (L g) (fun r ↦ M (idx r))) := by
    have hfun : (fun x : ι → ℝ ↦ Complex.re (NormedSpace.exp (∑ i : ι, (x i : ℂ) • M i)).trace) =
        Complex.reCLM ∘ ((fun X : Matrix n n ℂ ↦ (NormedSpace.exp X).trace) ∘ L) := by
      ext x; simp [hL]
    rw [hfun]
    let trCLM : Matrix n n ℂ →L[ℝ] ℂ :=
      ((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
    have htr_exp : ContDiff ℝ (k : ℕ∞) (fun X : Matrix n n ℂ ↦ (NormedSpace.exp X).trace) :=
      trCLM.contDiff.comp (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := (k : ℕ∞)))
    have h1 := DFunLike.congr_fun (Complex.reCLM.iteratedFDeriv_comp_left
      (htr_exp.comp L.contDiff).contDiffAt (i := k) (x := g) le_rfl)
      (fun r ↦ Pi.single (idx r) (1 : ℝ))
    have h2 := DFunLike.congr_fun (L.iteratedFDeriv_comp_right htr_exp g (i := k) le_rfl)
      (fun r ↦ Pi.single (idx r) (1 : ℝ))
    rw [h1]
    change Complex.re (iteratedFDeriv ℝ k ((fun X : Matrix n n ℂ ↦ (NormedSpace.exp X).trace) ∘ L) g
      (fun r ↦ Pi.single (idx r) (1 : ℝ))) = _
    rw [h2]; simp [hL_single]
  rw [hcomp]
  refine (Complex.abs_re_le_norm _).trans <|
    (norm_iteratedFDeriv_trace_exp_le (hL g ▸ isHermitian_sum_real_smul hM g) _).trans_eq ?_
  rw [hL, RCLike.re_to_complex, mul_comm]

/-- **Normalized trace affine Hermitian family derivative bound.** -/
theorem abs_iteratedFDeriv_normalized_re_trace_exp_affine_le [DecidableEq ι]
    {M : ι → Matrix n n ℂ} (hM : ∀ i, (M i).IsHermitian) {k : ℕ}
    (idx : Fin k → ι) (g : ι → ℝ) :
    |iteratedFDeriv ℝ k (fun x : ι → ℝ ↦ (Fintype.card n : ℝ)⁻¹ *
        Complex.re (NormedSpace.exp (∑ i : ι, (x i : ℂ) • M i)).trace) g
        (fun r ↦ Pi.single (idx r) (1 : ℝ))| ≤
      (∏ r : Fin k, ‖M (idx r)‖) * ((Fintype.card n : ℝ)⁻¹ *
        Complex.re (NormedSpace.exp (∑ i : ι, (g i : ℂ) • M i)).trace) := by
  have hsmul := DFunLike.congr_fun (iteratedFDeriv_const_smul_apply
    ((contDiff_re_trace_exp_affine M).contDiffAt.of_le (by exact_mod_cast le_top)) (x := g)
    (a := (Fintype.card n : ℝ)⁻¹) (i := k)) (fun r ↦ Pi.single (idx r) (1 : ℝ))
  simp only [smul_apply, smul_eq_mul] at hsmul
  change |iteratedFDeriv ℝ k ((Fintype.card n : ℝ)⁻¹ • fun x : ι → ℝ ↦
      Complex.re (NormedSpace.exp (∑ i : ι, (x i : ℂ) • M i)).trace) g
      (fun r ↦ Pi.single (idx r) (1 : ℝ))| ≤ _
  rw [hsmul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (abs_iteratedFDeriv_re_trace_exp_affine_le hM idx g)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)

/-- Strict positivity of the normalized exponential trace `(card n)⁻¹ * Re Tr(exp (∑ i, g_i M_i))`
for nonempty `n` and Hermitian `M i`. -/
theorem normalized_re_trace_exp_affine_pos [Nonempty n]
    {M : ι → Matrix n n ℂ} (hM : ∀ i, (M i).IsHermitian) (g : ι → ℝ) :
    0 < (Fintype.card n : ℝ)⁻¹ *
      Complex.re (NormedSpace.exp (∑ i : ι, (g i : ℂ) • M i)).trace :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (by simpa only [RCLike.re_to_complex] using re_trace_exp_pos (isHermitian_sum_real_smul hM g))

/-- Upper exponential growth bound for the normalized exponential trace:
`(card n)⁻¹ * Re Tr(exp (∑ i, g_i M_i)) ≤ exp (∑ i, |g_i| * ‖M_i‖)`. -/
theorem normalized_re_trace_exp_affine_le_exp (M : ι → Matrix n n ℂ) (g : ι → ℝ) :
    (Fintype.card n : ℝ)⁻¹ *
      Complex.re (NormedSpace.exp (∑ i : ι, (g i : ℂ) • M i)).trace ≤
      Real.exp (∑ i : ι, |g i| * ‖M i‖) := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  set H : Matrix n n ℂ := ∑ i : ι, (g i : ℂ) • M i
  have h1 : (Fintype.card n : ℝ)⁻¹ * Complex.re (NormedSpace.exp H).trace ≤
      ‖((Fintype.card n : ℕ) : ℂ)⁻¹ * (NormedSpace.exp H).trace‖ := by
    have hre : Complex.re (((Fintype.card n : ℕ) : ℂ)⁻¹ * (NormedSpace.exp H).trace) =
        (Fintype.card n : ℝ)⁻¹ * Complex.re (NormedSpace.exp H).trace := by
      rw [show ((Fintype.card n : ℕ) : ℂ)⁻¹ = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [← hre]; exact Complex.re_le_norm _
  have hnormH : ‖H‖ ≤ ∑ i : ι, |g i| * ‖M i‖ := (norm_sum_le _ _).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs])
  exact h1.trans <| (norm_normalized_trace_le_l2_opNorm (NormedSpace.exp H)).trans <|
    (TauCeti.norm_exp_le_exp_norm l2_opNorm_one_le H).trans (Real.exp_le_exp.mpr hnormH)

end AffineHermitianFamily

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma interleavedExpProd_const_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {k : ℕ} (H : Matrix n n 𝕜) (t : Fin (k + 1) → ℝ) :
    interleavedExpProd H (fun _ : Fin k ↦ (1 : Matrix n n 𝕜)) t =
      NormedSpace.exp ((∑ j, t j) • H) := by
  induction k with
  | zero => simp [interleavedExpProd_zero]
  | succ k ih =>
    rw [interleavedExpProd_succ, Matrix.mul_one, Fin.sum_univ_succ,
      NormedSpace.exp_add_smul (𝕂 := ℝ)]
    congr 1; exact ih (t ∘ Fin.succ)

/-- **Commuting identity-direction evaluation.** Differentiating `X ↦ Tr(exp X)` along `k` copies
of the identity matrix yields `Tr(exp H)`. -/
theorem iteratedFDeriv_trace_exp_const_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (k : ℕ) (H : Matrix n n 𝕜) :
    iteratedFDeriv ℝ k (fun X : Matrix n n 𝕜 ↦ (NormedSpace.exp X).trace) H
        (fun _ : Fin k ↦ (1 : Matrix n n 𝕜)) = (NormedSpace.exp H).trace := by
  rw [iteratedFDeriv_trace_exp_eq, iteratedFDeriv_exp_eq_sum_integral]
  have hconst (σ : Equiv.Perm (Fin k)) (t : Fin k → ℝ) :
      interleavedExpProd H ((fun _ : Fin k ↦ (1 : Matrix n n 𝕜)) ∘ σ) (duhamelWeights t) =
        NormedSpace.exp H := by
    change interleavedExpProd H (fun _ : Fin k ↦ (1 : Matrix n n 𝕜)) (duhamelWeights t) = _
    rw [interleavedExpProd_const_one, sum_duhamelWeights, one_smul]
  simp_rw [hconst, setIntegral_const, Measure.real_def, volume_real_duhamelSimplex]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hfac, one_smul]

/-- **Commuting sharp attainment witness on `Fin 2`.** For `H = diagonal ![a, b]` and `Y_r = 1`,
`norm_iteratedFDeriv_trace_exp_le` is attained with exact equality. -/
theorem norm_iteratedFDeriv_trace_exp_diagonal_fin_two_eq (k : ℕ) (a b : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(a : ℂ), (b : ℂ)]
    let Y : Fin k → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    ‖iteratedFDeriv ℝ k (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (NormedSpace.exp X).trace) H Y‖ =
      RCLike.re (NormedSpace.exp H).trace * ∏ r : Fin k, ‖Y r‖ := by
  intro H Y; rw [iteratedFDeriv_trace_exp_const_one]
  have hexpH : (NormedSpace.exp H).trace = ((Real.exp a + Real.exp b : ℝ) : ℂ) := by
    have hd : NormedSpace.exp H = diagonal ![(Real.exp a : ℂ), (Real.exp b : ℂ)] := by
      dsimp only [H]; rw [Matrix.exp_diagonal]
      congr 1; ext i; fin_cases i <;> simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
    rw [hd, Matrix.trace_diagonal, Fin.sum_univ_two]; simp
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp) (by simp)
  rw [hexpH, Complex.norm_real, Real.norm_of_nonneg (by positivity), RCLike.re_to_complex,
    Complex.ofReal_re]; simp [Y, hnorm1]

private def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), (-1 : ℂ)]

private def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℂ) else 0

private lemma isHermitian_pauliZ : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

private lemma isHermitian_pauliX : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

private lemma norm_pauliX : ‖pauliX‖ = 1 := by
  have hsq : pauliXᴴ * pauliX = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  have hnorm_sq : ‖pauliX‖ * ‖pauliX‖ = 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, hsq, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp) (by simp)
  nlinarith [norm_nonneg pauliX]

private lemma exp_smul_pauliZ (s : ℝ) :
    NormedSpace.exp (s • pauliZ) = diagonal ![(Real.exp s : ℂ), (Real.exp (-s) : ℂ)] := by
  have hsmul : s • pauliZ = diagonal ![(s : ℂ), ((-s : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Complex.real_smul]
  rw [hsmul, Matrix.exp_diagonal]; congr 1; ext i
  fin_cases i <;> simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

private lemma pauliX_mul_diag_mul_pauliX (a b : ℂ) :
    pauliX * diagonal ![a, b] * pauliX = diagonal ![b, a] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hasDerivAt_exp_affine (a b u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (a * x + b)) (a * Real.exp (a * u + b)) u :=
  ((Real.hasDerivAt_exp _).comp u
    (((hasDerivAt_id u).const_mul a).add_const b)).congr_deriv (by simp only [id_eq]; ring)

/-- **First-order Pauli witness on `Fin 2`.** For `H = diag(1, -1)` and `X₁ = σ_x`,
the first derivative of `Tr(exp ·)` at `H` in direction `X₁` vanishes. -/
theorem iteratedFDeriv_trace_exp_pauli_one_eq_zero :
    iteratedFDeriv ℝ 1 (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (NormedSpace.exp X).trace)
        (diagonal ![(1 : ℂ), (-1 : ℂ)])
        ![Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℂ) else 0] = 0 := by
  let trCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
    ((Matrix.traceLinearMap (Fin 2) ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
  change iteratedFDeriv ℝ 1 (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (NormedSpace.exp X).trace)
      pauliZ ![pauliX] = 0
  rw [iteratedFDeriv_trace_exp_eq, iteratedFDeriv_exp_eq_sum_integral]
  change trCLM (∑ σ : Equiv.Perm (Fin 1),
      ∫ t in duhamelSimplex 1, interleavedExpProd pauliZ (![pauliX] ∘ σ) (duhamelWeights t)) = 0
  rw [map_sum]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hint : IntegrableOn (fun t : Fin 1 → ℝ ↦
      interleavedExpProd pauliZ (![pauliX] ∘ σ) (duhamelWeights t)) (duhamelSimplex 1) volume :=
    (continuous_interleavedExpProd_comp pauliZ (![pauliX] ∘ σ) duhamelWeights
      continuous_duhamelWeights).continuousOn.integrableOn_compact (isCompact_duhamelSimplex 1)
  rw [← trCLM.integral_comp_comm hint]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
  have hσ0 : (![pauliX] ∘ σ) 0 = pauliX := by simp [Function.comp_apply, Fin.eq_zero (σ 0)]
  simp only [trCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
    Matrix.traceLinearMap_apply, interleavedExpProd_succ, interleavedExpProd_zero, hσ0,
    Function.comp_apply, exp_smul_pauliZ]
  simp [pauliX, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Second-order Pauli witness on `Fin 2`.** For `H = diag(1, -1)` and `Y = ![σ_x, σ_x]`,
the second derivative of `Tr(exp ·)` at `H` equals `2 * sinh 1`. -/
theorem iteratedFDeriv_trace_exp_pauli_two_eq :
    iteratedFDeriv ℝ 2 (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (NormedSpace.exp X).trace)
        (diagonal ![(1 : ℂ), (-1 : ℂ)])
        ![Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℂ) else 0,
          Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℂ) else 0] =
      ((2 * Real.sinh 1 : ℝ) : ℂ) := by
  let trCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
    ((Matrix.traceLinearMap (Fin 2) ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
  change iteratedFDeriv ℝ 2 (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (NormedSpace.exp X).trace)
      pauliZ ![pauliX, pauliX] = ((2 * Real.sinh 1 : ℝ) : ℂ)
  rw [iteratedFDeriv_trace_exp_eq, iteratedFDeriv_exp_eq_sum_integral]
  change trCLM (∑ σ : Equiv.Perm (Fin 2), ∫ t in duhamelSimplex 2,
      interleavedExpProd pauliZ (![pauliX, pauliX] ∘ σ) (duhamelWeights t)) = _
  rw [map_sum]
  have htr_val (σ : Equiv.Perm (Fin 2)) (t : Fin 2 → ℝ) :
      trCLM (interleavedExpProd pauliZ (![pauliX, pauliX] ∘ σ) (duhamelWeights t)) =
        ((Real.exp ((-2) * t 0 + 1) + Real.exp (2 * t 0 + (-1)) : ℝ) : ℂ) := by
    have hσ : (![pauliX, pauliX] ∘ σ) = fun _ ↦ pauliX := funext fun i ↦ by
      simp only [Function.comp_apply]; generalize σ i = j; fin_cases j <;> rfl
    rw [hσ]
    simp only [trCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
      Matrix.traceLinearMap_apply, interleavedExpProd_succ, interleavedExpProd_zero,
      Function.comp_apply, duhamelWeights_zero, duhamelWeights_succ, Fin.sum_univ_two,
      exp_smul_pauliZ]
    have hmul : ∀ a b c : Matrix (Fin 2) (Fin 2) ℂ,
        a * pauliX * (b * pauliX * c) = a * (pauliX * b * pauliX) * c := fun _ _ _ ↦ by
      simp only [Matrix.mul_assoc]
    rw [hmul, pauliX_mul_diag_mul_pauliX, diagonal_mul_diagonal, diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have ht1 : t (Fin.succ 0) = t 1 := rfl
    congr 1; rw [ht1, show 1 - (t 0 + t 1) + -t 0 + t 1 = (-2) * t 0 + 1 by ring,
      show -(1 - (t 0 + t 1)) + t 0 + -t 1 = 2 * t 0 + (-1) by ring]
  have hreal_int : ∫ t in duhamelSimplex 2,
      (Real.exp ((-2) * t 0 + 1) + Real.exp (2 * t 0 + (-1))) = Real.sinh 1 := by
    have hF_int : IntegrableOn (fun t : Fin 2 → ℝ ↦
        Real.exp ((-2) * t 0 + 1) + Real.exp (2 * t 0 + (-1))) (duhamelSimplex 2) :=
      (by fun_prop : Continuous fun t : Fin 2 → ℝ ↦ Real.exp ((-2) * t 0 + 1) +
        Real.exp (2 * t 0 + (-1))).continuousOn.integrableOn_compact (isCompact_duhamelSimplex 2)
    rw [← setIntegral_duhamelSimplex_split hF_int (0 : Fin 2)]
    have h1 : ∀ t ∈ duhamelSimplex 1, (∫ u in Icc 0 (duhamelWeights t 0),
          (Real.exp ((-2) * splitCoord 0 t u 0 + 1) + Real.exp (2 * splitCoord 0 t u 0 + (-1)))) =
        (Real.exp ((-2) * t 0 + 1) - Real.exp (2 * t 0 + (-1))) / 2 + Real.sinh 1 := fun t ht ↦ by
      have hnonneg : 0 ≤ 1 - t 0 := by
        simpa [duhamelWeights, Fin.sum_univ_one] using duhamelWeights_nonneg_of_mem ht 0
      have hcoord (u : ℝ) : splitCoord (0 : Fin 2) t u 0 = u := rfl
      simp_rw [hcoord, duhamelWeights_zero, Fin.sum_univ_one]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hnonneg]
      have hG : ∀ u ∈ Set.uIcc 0 (1 - t 0), HasDerivAt (fun x ↦ (-(1 / 2 : ℝ)) *
            Real.exp ((-2) * x + 1) + (1 / 2 : ℝ) * Real.exp (2 * x + (-1)))
          (Real.exp ((-2) * u + 1) + Real.exp (2 * u + (-1))) u := fun u _ ↦
        (((hasDerivAt_exp_affine (-2) 1 u).const_mul _).add
          ((hasDerivAt_exp_affine 2 (-1) u).const_mul _)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        (Continuous.intervalIntegrable (by fun_prop) _ _), Real.sinh_eq,
        show (-2) * (1 - t 0) + 1 = 2 * t 0 + (-1) by ring,
        show 2 * (1 - t 0) + (-1) = (-2) * t 0 + 1 by ring,
        show (-2 : ℝ) * 0 + 1 = 1 by ring, show (2 : ℝ) * 0 + (-1) = -1 by ring]; ring
    rw [setIntegral_congr_fun (measurableSet_duhamelSimplex 1) h1,
      ← setIntegral_duhamelSimplex_split (k := 0) ((by fun_prop : Continuous fun t : Fin 1 → ℝ ↦
        (Real.exp ((-2) * t 0 + 1) - Real.exp (2 * t 0 + (-1))) / 2 +
          Real.sinh 1).continuousOn.integrableOn_compact (isCompact_duhamelSimplex 1)) (0 : Fin 1)]
    have hconst0 (t : Fin 0 → ℝ) : (∫ u in Icc 0 (duhamelWeights t 0),
          ((Real.exp ((-2) * splitCoord 0 t u 0 + 1) -
            Real.exp (2 * splitCoord 0 t u 0 + (-1))) / 2 + Real.sinh 1)) = Real.sinh 1 := by
      have hw0 : duhamelWeights t 0 = 1 := by simp [duhamelWeights]
      have hcoord (u : ℝ) : splitCoord (0 : Fin 1) t u 0 = u := rfl
      simp_rw [hw0, hcoord]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have hH : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ (-(1 / 4 : ℝ)) *
            (Real.exp ((-2) * x + 1) + Real.exp (2 * x + (-1))) + x * Real.sinh 1)
          ((Real.exp ((-2) * u + 1) - Real.exp (2 * u + (-1))) / 2 + Real.sinh 1) u := fun u _ ↦
        ((((hasDerivAt_exp_affine (-2) 1 u).add
          (hasDerivAt_exp_affine 2 (-1) u)).const_mul _).add
          (by simpa using (hasDerivAt_id u).mul_const (Real.sinh 1))).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        show (-2 : ℝ) * 1 + 1 = -1 by ring, show (2 : ℝ) * 1 + (-1) = 1 by ring,
        show (-2 : ℝ) * 0 + 1 = 1 by ring, show (2 : ℝ) * 0 + (-1) = -1 by ring]; ring
    simp_rw [hconst0]
    rw [setIntegral_const, Measure.real_def, volume_real_duhamelSimplex 0]; simp
  have hterm (σ : Equiv.Perm (Fin 2)) : trCLM (∫ t in duhamelSimplex 2,
        interleavedExpProd pauliZ (![pauliX, pauliX] ∘ σ) (duhamelWeights t)) =
      ((Real.sinh 1 : ℝ) : ℂ) := by
    have hint : IntegrableOn (fun t : Fin 2 → ℝ ↦ interleavedExpProd pauliZ (![pauliX, pauliX] ∘ σ)
        (duhamelWeights t)) (duhamelSimplex 2) volume :=
      (continuous_interleavedExpProd_comp pauliZ (![pauliX, pauliX] ∘ σ) duhamelWeights
        continuous_duhamelWeights).continuousOn.integrableOn_compact (isCompact_duhamelSimplex 2)
    rw [← trCLM.integral_comp_comm hint]; simp_rw [htr_val σ]
    change ∫ t in duhamelSimplex 2,
      Complex.ofRealCLM (Real.exp ((-2) * t 0 + 1) + Real.exp (2 * t 0 + (-1))) = _
    rw [Complex.ofRealCLM.integral_comp_comm ((by fun_prop : Continuous fun t : Fin 2 → ℝ ↦
      Real.exp ((-2) * t 0 + 1) + Real.exp (2 * t 0 + (-1))).continuousOn.integrableOn_compact
      (isCompact_duhamelSimplex 2))]
    simp only [Complex.ofRealCLM_apply]; rw [hreal_int]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial, Nat.succ_eq_add_one, nsmul_eq_mul]; push_cast; ring

/-- **Non-commuting strict inequality witness on `Fin 2`.** With `H = diag(1, -1)` and `X₁ = σ_x`,
both `H` and `X₁` are Hermitian, `‖X₁‖ = 1`, `Re Tr(exp H) = 2 cosh 1`, the first derivative
vanishes (`0 < 2 cosh 1`), and the second derivative satisfies
`‖D²(Tr ∘ exp)(H)(X₁, X₁)‖ = 2 sinh 1 < 2 cosh 1 = Re Tr(exp H) * ‖X₁‖²`. -/
theorem exists_strict_norm_iteratedFDeriv_trace_exp_fin_two :
    ∃ H Y₀ : Matrix (Fin 2) (Fin 2) ℂ,
      H.IsHermitian ∧ Y₀.IsHermitian ∧ ‖Y₀‖ = 1 ∧
      RCLike.re (NormedSpace.exp H).trace = 2 * Real.cosh 1 ∧
      ‖iteratedFDeriv ℝ 1 (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (NormedSpace.exp X).trace)
          H ![Y₀]‖ = 0 ∧
      ‖iteratedFDeriv ℝ 2 (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (NormedSpace.exp X).trace)
          H ![Y₀, Y₀]‖ = 2 * Real.sinh 1 ∧
      ‖iteratedFDeriv ℝ 2 (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (NormedSpace.exp X).trace)
          H ![Y₀, Y₀]‖ <
        RCLike.re (NormedSpace.exp H).trace * ∏ r : Fin 2, ‖(![Y₀, Y₀] : Fin 2 → _) r‖ := by
  have htr : RCLike.re (NormedSpace.exp pauliZ).trace = 2 * Real.cosh 1 := by
    have h1 : pauliZ = (1 : ℝ) • pauliZ := (one_smul ℝ _).symm
    rw [h1, exp_smul_pauliZ, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.re_to_complex, Complex.add_re,
      Complex.ofReal_re, Real.cosh_eq]; ring
  have hsinh_nonneg : 0 ≤ 2 * Real.sinh 1 := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)]
  have h2 : ‖iteratedFDeriv ℝ 2 (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (NormedSpace.exp X).trace)
      pauliZ ![pauliX, pauliX]‖ = 2 * Real.sinh 1 := by
    dsimp only [pauliZ, pauliX]
    rw [iteratedFDeriv_trace_exp_pauli_two_eq, Complex.norm_real, Real.norm_of_nonneg hsinh_nonneg]
  refine ⟨pauliZ, pauliX, isHermitian_pauliZ, isHermitian_pauliX, norm_pauliX, htr, ?_, h2, ?_⟩
  · dsimp only [pauliZ, pauliX]
    rw [iteratedFDeriv_trace_exp_pauli_one_eq_zero, norm_zero]
  · rw [h2, htr, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_pauliX, mul_one]
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-1 : ℝ)]

end Witnesses

end Matrix
