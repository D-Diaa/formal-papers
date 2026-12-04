/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.Analysis.Polynomial.ExpPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Matrix Exponentials of Jordan Forms and Exponential-Vandermonde Simplex Integrals

Closed-form matrix exponentials for upper Jordan blocks `Matrix.upperJordanBlock`, flattened
block-diagonal matrices `Matrix.sigmaBlockDiag`, Jordan normal matrices
`Matrix.jordanNormalMatrix`, and unit-conjugated matrices, together with positivity of
exponential-Vandermonde determinants, the exact ordered-simplex Lebesgue integral of
exponential-Vandermonde determinants, and the ordered-simplex integral of Jordan-block
exponential determinants.

## Main declarations

- **Jordan and block-diagonal matrix exponentials**:
  `Matrix.exp_smul_upperJordanBlock_apply_of_field`, `Matrix.exp_smul_upperJordanBlock_apply`,
  `Matrix.exp_smul_upperJordanBlock_complex_apply`, `Matrix.exp_upperJordanBlock_apply`,
  `Matrix.exp_smul_upperJordanBlock_isUpperTriangular`, `Matrix.exp_sigmaBlockDiag`,
  `Matrix.exp_smul_sigmaBlockDiag`, `Matrix.exp_jordanNormalMatrix`,
  `Matrix.exp_smul_jordanNormalMatrix`, `Matrix.exp_smul_conj`.
- **Exponential-Vandermonde determinant positivity and simplex integral**:
  `Matrix.det_exp_mul_pos_of_strictMono`, `Matrix.integral_simplex_det_exp_mul`.
- **Jordan-block simplex determinant integral**:
  `Matrix.jordanLastBasisVec`, `Matrix.jordanLastBasisVec_def`, `Matrix.jordanLastBasisVec_apply`,
  `Matrix.jordanLastBasisVec_apply_last`, `Matrix.jordanLastBasisVec_apply_of_ne`,
  `Matrix.exp_smul_jordanNormalMatrix_mulVec_jordanLastBasisVec`,
  `Matrix.integral_simplex_abs_det_exp_smul_jordanNormalMatrix`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Polynomial

namespace Matrix

/-! ### 1. Exponentials of Upper Jordan Blocks, Block-Diagonal Matrices, and Conjugations -/

section JordanExponentials

/-- Closed-form entrywise formula for `NormedSpace.exp (t • upperJordanBlock r μ)` over a
complete normed field extending `ℚ`. -/
theorem exp_smul_upperJordanBlock_apply_of_field {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜] (r : ℕ) (t μ : 𝕜) (i j : Fin r) :
    NormedSpace.exp (t • upperJordanBlock r μ) i j =
      if (i : ℕ) ≤ j then
        NormedSpace.exp (t * μ) * t ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : 𝕜)
      else 0 := by
  let S : Matrix (Fin r) (Fin r) 𝕜 := Matrix.diagonal (fun _ ↦ t * μ)
  let N : Matrix (Fin r) (Fin r) 𝕜 := TauCeti.superdiagonalShift r
  have hsplit : t • upperJordanBlock r μ = S + t • N := by
    ext a b
    simp only [S, N, Matrix.smul_apply, upperJordanBlock_apply, Matrix.add_apply,
      Matrix.diagonal_apply, TauCeti.superdiagonalShift_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      have hne : (a : ℕ) + 1 ≠ a := by omega
      simp
    · by_cases hsup : (b : ℕ) = (a : ℕ) + 1
      · simp [hab, hsup]
      · simp [hab, hsup]
  have hcomm : Commute S (t • N) := by
    ext a b
    simp [S, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hexp :
      NormedSpace.exp (t • upperJordanBlock r μ) =
        Matrix.diagonal (fun _ ↦ NormedSpace.exp (t * μ)) * NormedSpace.exp (t • N) := by
    rw [hsplit, Matrix.exp_add_of_commute S (t • N) hcomm, Matrix.exp_diagonal]
    congr 2
    funext x
    exact Pi.coe_exp _ x
  have hN : NormedSpace.exp (t • N) i j =
      if (i : ℕ) ≤ j then t ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : 𝕜) else 0 := by
    have hs := Matrix.exp_series_hasSum_exp_apply (t • N) i j
    have hpow (k : ℕ) : ((t • N) ^ k) i j = if (i : ℕ) + k = j then t ^ k else 0 := by
      rw [PaperLib.Matrix.smul_superdiagonalShift_pow, Matrix.smul_apply,
        PaperLib.Matrix.superdiagonalShift_pow_apply, smul_eq_mul]
      split_ifs <;> simp
    have hterm (k : ℕ) : (k.factorial⁻¹ : ℚ) • ((t • N) ^ k) i j =
        if (i : ℕ) + k = j then t ^ k / (k.factorial : 𝕜) else 0 := by
      rw [hpow k, Algebra.smul_def]
      split_ifs <;> simp [div_eq_mul_inv, mul_comm]
    simp_rw [hterm] at hs
    by_cases hij : (i : ℕ) ≤ j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
      have hfun :
          (fun k : ℕ ↦ if (i : ℕ) + k = j then t ^ k / (k.factorial : 𝕜) else 0) =
            fun k : ℕ ↦
              if k = (j : ℕ) - i then t ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : 𝕜)
              else 0 := by
        ext k
        by_cases hk : k = (j : ℕ) - i
        · subst hk
          have heq : (i : ℕ) + ((j : ℕ) - i) = j := by omega
          simp [heq]
        · have hne : (i : ℕ) + k ≠ j := by omega
          simp [hk, hne]
      rw [hfun] at hs
      exact hs.unique (hasSum_ite_eq ((j : ℕ) - i) _)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      have hzero :
          (fun k : ℕ ↦ if (i : ℕ) + k = j then t ^ k / (k.factorial : 𝕜) else 0) = 0 := by
        ext k; simp only [Pi.zero_apply, ite_eq_right_iff]; intro heq; omega
      rw [hzero] at hs
      exact hs.unique hasSum_zero
  rw [hexp, Matrix.diagonal_mul, hN]
  split_ifs <;> simp [mul_div_assoc]

/-- Closed-form entrywise formula for the real matrix exponential
`NormedSpace.exp (t • upperJordanBlock r μ)`. -/
theorem exp_smul_upperJordanBlock_apply (r : ℕ) (t μ : ℝ) (i j : Fin r) :
    NormedSpace.exp (t • upperJordanBlock r μ) i j =
      if (i : ℕ) ≤ j then
        Real.exp (t * μ) * t ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : ℝ)
      else 0 := by
  simpa [Real.exp_eq_exp_ℝ] using exp_smul_upperJordanBlock_apply_of_field r t μ i j

/-- Closed-form entrywise formula for the complex matrix exponential
`NormedSpace.exp (t • upperJordanBlock r μ)`. -/
theorem exp_smul_upperJordanBlock_complex_apply (r : ℕ) (t μ : ℂ) (i j : Fin r) :
    NormedSpace.exp (t • upperJordanBlock r μ) i j =
      if (i : ℕ) ≤ j then
        Complex.exp (t * μ) * t ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : ℂ)
      else 0 := by
  simpa [Complex.exp_eq_exp_ℂ] using exp_smul_upperJordanBlock_apply_of_field r t μ i j

/-- Closed-form entrywise formula for `NormedSpace.exp (upperJordanBlock r μ)` over `ℝ`. -/
theorem exp_upperJordanBlock_apply (r : ℕ) (μ : ℝ) (i j : Fin r) :
    NormedSpace.exp (upperJordanBlock r μ) i j =
      if (i : ℕ) ≤ j then Real.exp μ / (((j : ℕ) - i).factorial : ℝ) else 0 := by
  simpa using exp_smul_upperJordanBlock_apply r 1 μ i j

/-- The matrix exponential `NormedSpace.exp (t • upperJordanBlock r μ)` is upper triangular. -/
theorem exp_smul_upperJordanBlock_isUpperTriangular {S 𝔸 : Type*} [Ring 𝔸]
    [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] [Algebra ℚ 𝔸] [T2Space 𝔸]
    [SMulZeroClass S 𝔸] (r : ℕ) (t : S) (μ : 𝔸) :
    (NormedSpace.exp (t • upperJordanBlock r μ)).IsUpperTriangular := by
  refine Matrix.BlockTriangular.exp fun i j hij ↦ ?_
  rw [Matrix.smul_apply, upperJordanBlock_isUpperTriangular r μ hij, smul_zero]

/-- Matrix exponentiation commutes with `Matrix.sigmaBlockDiag`. -/
theorem exp_sigmaBlockDiag {p n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) 𝔸) :
    NormedSpace.exp (sigmaBlockDiag r hsum B) =
      sigmaBlockDiag r hsum (fun i ↦ NormedSpace.exp (B i)) := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  ext a b
  obtain ⟨⟨k₁, i₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨k₂, i₂⟩, rfl⟩ := e.surjective b
  simp only [e, Equiv.trans_apply, finCongr_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [sigmaBlockDiag_apply_same]
    refine Matrix.exp_apply_eq_of_forall_pow_apply_eq (sigmaBlockDiag r hsum B) (B k₁)
      _ _ i₁ i₂ fun m ↦ ?_
    rw [← sigmaBlockDiag_pow, sigmaBlockDiag_apply_same]
  · rw [sigmaBlockDiag_apply_ne r hsum _ hk]
    have hs := Matrix.exp_series_hasSum_exp_apply (sigmaBlockDiag r hsum B)
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
      (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩))
    have hzero :
        (fun m : ℕ ↦ (m.factorial⁻¹ : ℚ) • ((sigmaBlockDiag r hsum B ^ m)
          (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩)))) = 0 := by
      ext m; rw [Pi.zero_apply, ← sigmaBlockDiag_pow, sigmaBlockDiag_apply_ne r hsum _ hk,
        smul_zero]
    rw [hzero] at hs
    exact hs.unique hasSum_zero

/-- Scaled matrix exponentiation commutes with `Matrix.sigmaBlockDiag`. -/
theorem exp_smul_sigmaBlockDiag {p n : ℕ} {S 𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] [SMulZeroClass S 𝔸]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (t : S)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) 𝔸) :
    NormedSpace.exp (t • sigmaBlockDiag r hsum B) =
      sigmaBlockDiag r hsum (fun i ↦ NormedSpace.exp (t • B i)) := by
  rw [← sigmaBlockDiag_smul]
  exact exp_sigmaBlockDiag r hsum (t • B)

/-- Matrix exponentiation of `Matrix.jordanNormalMatrix` distributes blockwise. -/
theorem exp_jordanNormalMatrix {p n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] (r : Fin p → ℕ) (μ : Fin p → 𝔸) (hsum : ∑ i, r i = n) :
    NormedSpace.exp (jordanNormalMatrix r μ hsum) =
      sigmaBlockDiag r hsum (fun i ↦ NormedSpace.exp (upperJordanBlock (r i) (μ i))) := by
  rw [jordanNormalMatrix_def]
  exact exp_sigmaBlockDiag r hsum _

/-- Scaled matrix exponentiation of `Matrix.jordanNormalMatrix` distributes blockwise. -/
theorem exp_smul_jordanNormalMatrix {p n : ℕ} {S 𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] [SMulZeroClass S 𝔸]
    (r : Fin p → ℕ) (μ : Fin p → 𝔸) (hsum : ∑ i, r i = n) (t : S) :
    NormedSpace.exp (t • jordanNormalMatrix r μ hsum) =
      sigmaBlockDiag r hsum (fun i ↦ NormedSpace.exp (t • upperJordanBlock (r i) (μ i))) := by
  rw [jordanNormalMatrix_def]
  exact exp_smul_sigmaBlockDiag r hsum t _

/-- Matrix exponentiation of a scaled unit conjugation commutes with conjugation. -/
theorem exp_smul_conj {n : Type*} [Fintype n] [DecidableEq n] {S 𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    [SMul S 𝔸] [IsScalarTower S 𝔸 𝔸] [SMulCommClass S 𝔸 𝔸]
    (P : (Matrix n n 𝔸)ˣ) (t : S) (A : Matrix n n 𝔸) :
    NormedSpace.exp (t • (P.val * A * P.inv)) =
      P.val * NormedSpace.exp (t • A) * P.inv := by
  have hsc (a : 𝔸) : t • a = (t • (1 : 𝔸)) * a := by
    simpa only [one_mul] using (smul_mul_assoc t (1 : 𝔸) a).symm
  have hcomm (a : 𝔸) : (t • (1 : 𝔸)) * a = a * (t • (1 : 𝔸)) := by
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have hsmul : t • (P.val * A * P.inv) = P.val * (t • A) * P.inv := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply]
    rw [hsc]
    simp_rw [hsc (A _ _), Finset.sum_mul, Finset.mul_sum, mul_assoc]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← mul_assoc (t • (1 : 𝔸)), hcomm, mul_assoc]
  rw [hsmul]
  exact Matrix.exp_units_conj P (t • A)

end JordanExponentials

/-! ### 2. Positive Exponential-Vandermonde Determinants and Ordered-Simplex Integrals -/

section ExpVandermondeSimplex

/-- For strictly increasing real sequences `lam` and `t`, the exponential-Vandermonde matrix
`(Real.exp (lam i * t j))` has strictly positive determinant. -/
theorem det_exp_mul_pos_of_strictMono {n : ℕ} {lam t : Fin n → ℝ}
    (hlam : StrictMono lam) (ht : StrictMono t) :
    0 < (Matrix.of fun i j ↦ Real.exp (lam i * t j)).det :=
  PaperLib.Real.det_exp_mul_pos hlam ht

private lemma fin_Iic_zero (m : ℕ) : Finset.Iic (0 : Fin (m + 1)) = {0} := by
  ext l
  simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val,
    Fin.val_zero]
  omega

private lemma fin_Iic_succ {m : ℕ} (j : Fin m) :
    Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
  ext l
  simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_iff_val_le_val,
    Fin.val_succ, Fin.val_castSucc]
  omega

private def cumsumLinearEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun s k := ∑ m ∈ Finset.Iic k, s m
  invFun t k := if hk : (k : ℕ) = 0 then t k else t k - t ⟨(k : ℕ) - 1, by omega⟩
  map_add' s₁ s₂ := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c s := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
  left_inv s := by
    cases n with
    | zero => ext k; exact Fin.elim0 k
    | succ m =>
      ext k; dsimp only
      by_cases hk : (k : ℕ) = 0
      · rw [dite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
        obtain rfl : k = 0 := Fin.ext hk
        rw [fin_Iic_zero, Finset.sum_singleton]
      · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
        obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (fun h ↦ hk (congrArg Fin.val h))
        have hpred : (⟨(j.succ : ℕ) - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := by ext; simp
        have hnot : j.succ ∉ Finset.Iic j.castSucc := by
          simp only [Finset.mem_Iic, Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
          omega
        rw [hpred, fin_Iic_succ, Finset.sum_insert hnot, add_sub_cancel_right]
  right_inv t := by
    cases n with
    | zero => ext k; exact Fin.elim0 k
    | succ m =>
      ext k; dsimp only
      induction k using Fin.induction with
      | zero =>
        change (∑ l ∈ Finset.Iic (0 : Fin (m + 1)),
          if hk : (l : ℕ) = 0 then t l else t l - t ⟨(l : ℕ) - 1, by omega⟩) = t 0
        rw [fin_Iic_zero, Finset.sum_singleton]; simp
      | succ j ih =>
        have hnot : j.succ ∉ Finset.Iic j.castSucc := by
          simp only [Finset.mem_Iic, Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
          omega
        have hpred : (⟨(j.succ : ℕ) - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := by ext; simp
        change (∑ l ∈ Finset.Iic j.succ,
          if hk : (l : ℕ) = 0 then t l else t l - t ⟨(l : ℕ) - 1, by omega⟩) = t j.succ
        rw [fin_Iic_succ, Finset.sum_insert hnot]
        have ih' : ∑ l ∈ Finset.Iic j.castSucc,
            (if hk : (l : ℕ) = 0 then t l else t l - t ⟨(l : ℕ) - 1, by omega⟩) =
            t j.castSucc := ih
        have hjne : (j.succ : ℕ) ≠ 0 := by simp
        rw [ih', dite_eq_right_iff.mpr (fun h ↦ absurd h hjne), hpred, sub_add_cancel]

private lemma cumsumLinearEquiv_det (n : ℕ) :
    LinearMap.det (cumsumLinearEquiv n).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix']
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (cumsumLinearEquiv n).toLinearMap
  change M.det = 1
  have hM_apply (k m : Fin n) : M k m = if m ≤ k then 1 else 0 := by
    simp [M, LinearMap.toMatrix'_apply, cumsumLinearEquiv, Pi.single_apply, eq_comm]
  have htri : Mᵀ.IsUpperTriangular := fun i j hij ↦ by
    rw [Matrix.transpose_apply, hM_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hij)
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun i _ ↦ by simp [Matrix.transpose_apply, hM_apply]

private lemma cumsumLinearEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (cumsumLinearEquiv n) volume volume := by
  refine ⟨(cumsumLinearEquiv n).toLinearMap.continuous_of_finiteDimensional.measurable, ?_⟩
  change Measure.map (cumsumLinearEquiv n).toLinearMap volume = volume
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by simp [cumsumLinearEquiv_det]),
    cumsumLinearEquiv_det, inv_one, abs_one, ENNReal.ofReal_one, one_smul]

private lemma cumsumLinearEquiv_image_posOrthant (n : ℕ) :
    (cumsumLinearEquiv n) '' (Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)) =
      {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ StrictMono t} := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left] at hs
    refine ⟨fun k ↦ Finset.sum_pos (fun m _ ↦ hs m) ⟨k, Finset.mem_Iic.mpr le_rfl⟩,
      fun a b hab ↦ ?_⟩
    change ∑ m ∈ Finset.Iic a, s m < ∑ m ∈ Finset.Iic b, s m
    rw [← sub_pos]
    have hsplit : Finset.Iic b = Finset.Iic a ∪ Finset.Ioc a b := by
      ext m; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Iic a) (Finset.Ioc a b) := by
      rw [Finset.disjoint_left]; intro m hma hmb
      simp only [Finset.mem_Iic, Finset.mem_Ioc] at hma hmb; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    exact Finset.sum_pos (fun m _ ↦ hs m) ⟨b, Finset.mem_Ioc.mpr ⟨hab, le_rfl⟩⟩
  · rintro ⟨ht_pos, ht_mono⟩
    refine ⟨(cumsumLinearEquiv n).symm t, ?_, (cumsumLinearEquiv n).apply_symm_apply t⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left]
    intro k
    change 0 < if hk : (k : ℕ) = 0 then t k else t k - t ⟨(k : ℕ) - 1, by omega⟩
    by_cases hk : (k : ℕ) = 0
    · simp [hk, ht_pos k]
    · simp only [dite_eq_right_iff.mpr (fun h ↦ absurd h hk), sub_pos]
      exact ht_mono (Fin.lt_def.mpr (by simp; omega))

private noncomputable def permSimplexSum {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℝ) / ∏ m : Fin n, ∑ k ∈ Finset.Ici m, lam (σ k)

private lemma coeff_prod_X_add_C {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∏ j ∈ s, (Polynomial.X + Polynomial.C (a j))).Monic ∧
      (∏ j ∈ s, (Polynomial.X + Polynomial.C (a j))).natDegree = s.card ∧
      (s.Nonempty →
        (∏ j ∈ s, (Polynomial.X + Polynomial.C (a j))).coeff (s.card - 1) = ∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rcases ih with ⟨hmon, hdeg, hcoeff⟩
    have hmon_lin : (Polynomial.X + Polynomial.C (a k)).Monic := Polynomial.monic_X_add_C (a k)
    have hmon' : (∏ j ∈ insert k s, (Polynomial.X + Polynomial.C (a j))).Monic := by
      rw [Finset.prod_insert hk]; exact hmon_lin.mul hmon
    have hdeg' : (∏ j ∈ insert k s, (Polynomial.X + Polynomial.C (a j))).natDegree =
        (insert k s).card := by
      rw [Finset.prod_insert hk, Polynomial.Monic.natDegree_mul' hmon_lin hmon.ne_zero,
        Polynomial.natDegree_X_add_C, hdeg, Finset.card_insert_of_notMem hk, add_comm]
    refine ⟨hmon', hdeg', fun _ ↦ ?_⟩
    rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, Nat.add_sub_cancel,
      Finset.sum_insert hk]
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simp
    · have hs_eq : s.card = (s.card - 1) + 1 := (Nat.sub_add_cancel hsne.card_pos).symm
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      conv_lhs => arg 1; rw [hs_eq, Polynomial.coeff_X_mul]
      have hlead : (∏ j ∈ s, (Polynomial.X + Polynomial.C (a j))).coeff s.card = 1 := by
        rw [← hdeg]; exact hmon.leadingCoeff
      rw [hcoeff hsne, hlead, mul_one, add_comm]

private lemma lagrange_sum_ratio_eq_sum {m : ℕ} {v : Fin (m + 1) → ℝ}
    (hv : Function.Injective v) :
    ∑ r : Fin (m + 1), v r *
        (∏ j ∈ Finset.univ.erase r, (v r + v j)) /
        (∏ j ∈ Finset.univ.erase r, (v r - v j)) =
      ∑ j : Fin (m + 1), v j := by
  let Pplus : ℝ[X] := ∏ j : Fin (m + 1), (Polynomial.X + Polynomial.C (v j))
  let Pminus : ℝ[X] := ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (v j))
  have hPplus := coeff_prod_X_add_C Finset.univ v
  have hPminus_eq : Pminus = ∏ j : Fin (m + 1), (Polynomial.X + Polynomial.C (-v j)) :=
    Finset.prod_congr rfl fun j _ ↦ by simp [sub_eq_add_neg, Polynomial.C_neg]
  have hPminus := coeff_prod_X_add_C Finset.univ (fun j ↦ -v j)
  rw [← hPminus_eq] at hPminus
  let Q : ℝ[X] := Pplus - Pminus
  have hQdeg : Q.degree < ((Finset.univ : Finset (Fin (m + 1))).card : WithBot ℕ) := by
    have hdeg_eq : Pplus.degree = Pminus.degree := by
      rw [Polynomial.degree_eq_natDegree hPplus.1.ne_zero,
        Polynomial.degree_eq_natDegree hPminus.1.ne_zero, hPplus.2.1, hPminus.2.1]
    have hlt := Polynomial.degree_sub_lt_left hdeg_eq hPplus.1.ne_zero
      (by rw [hPplus.1.leadingCoeff, hPminus.1.leadingCoeff])
    exact lt_of_lt_of_le hlt
      (by rw [Polynomial.degree_eq_natDegree hPplus.1.ne_zero, hPplus.2.1])
  have hcoeffQ : Q.coeff ((Finset.univ : Finset (Fin (m + 1))).card - 1) =
      2 * ∑ j : Fin (m + 1), v j := by
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    have hp := hPplus.2.2 hne
    have hm := hPminus.2.2 hne
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hp hm
    rw [Polynomial.coeff_sub, hp, hm, Finset.sum_neg_distrib]; ring
  have hLag := Lagrange.coeff_eq_sum (s := Finset.univ) (v := v) (hv.injOn) hQdeg
  rw [hcoeffQ] at hLag
  have heval (r : Fin (m + 1)) :
      Q.eval (v r) = 2 * (v r * ∏ j ∈ Finset.univ.erase r, (v r + v j)) := by
    have hzero : Pminus.eval (v r) = 0 := by
      simp only [Pminus, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (sub_self (v r))
    simp only [Q, Polynomial.eval_sub, hzero, sub_zero, Pplus, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ v r + v j) (Finset.mem_univ r)]; ring
  simp_rw [heval, mul_div_assoc] at hLag
  rw [← Finset.mul_sum] at hLag
  simpa only [mul_div_assoc] using (mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) hLag).symm

private lemma prod_Ioi_succAbove {n : ℕ} (g : Fin (n + 1) → Fin (n + 1) → ℝ)
    (r : Fin (n + 1)) :
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, g i j) =
      (∏ i ∈ Finset.Iio r, g i r) * (∏ j ∈ Finset.Ioi r, g r j) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g (r.succAbove i) (r.succAbove j)) := by
  have hIoi {m : ℕ} (h : Fin m → Fin m → ℝ) (i : Fin m) :
      (∏ j ∈ Finset.Ioi i, h i j) = ∏ j : Fin m, if i < j then h i j else 1 := by
    rw [show Finset.Ioi i = Finset.univ.filter (i < ·) from by ext; simp, Finset.prod_filter]
  have hIio : (∏ i ∈ Finset.Iio r, g i r) =
      ∏ i : Fin n, if r.succAbove i < r then g (r.succAbove i) r else 1 := by
    have h1 : (∏ i ∈ Finset.Iio r, g i r) = ∏ i : Fin (n + 1), if i < r then g i r else 1 := by
      rw [show Finset.Iio r = Finset.univ.filter (· < r) from by ext; simp, Finset.prod_filter]
    rw [h1, Fin.prod_univ_succAbove (fun x ↦ if x < r then g x r else 1) r,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl r)), one_mul]
  have hsub :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g (r.succAbove i) (r.succAbove j)) =
        ∏ i : Fin n, ∏ j : Fin n, if i < j then g (r.succAbove i) (r.succAbove j) else 1 :=
    Finset.prod_congr rfl fun i _ ↦ hIoi (fun a b ↦ g (r.succAbove a) (r.succAbove b)) i
  simp_rw [hIoi]
  rw [Fin.prod_univ_succAbove (fun i ↦ ∏ j : Fin (n + 1), if i < j then g i j else 1) r]
  have hrow : (∏ j : Fin (n + 1), if r < j then g r j else 1) = ∏ j ∈ Finset.Ioi r, g r j :=
    (hIoi g r).symm
  have hrest :
      (∏ i : Fin n, ∏ j : Fin (n + 1), if r.succAbove i < j then g (r.succAbove i) j else 1) =
        (∏ i : Fin n, if r.succAbove i < r then g (r.succAbove i) r else 1) *
          ∏ i : Fin n, ∏ j : Fin n,
            if i < j then g (r.succAbove i) (r.succAbove j) else 1 := by
    simp_rw [Fin.prod_univ_succAbove (fun j ↦ if r.succAbove _ < j then g _ j else 1) r,
      Finset.prod_mul_distrib, Fin.succAbove_lt_succAbove_iff]
  rw [hrow, hrest, ← hIio, hsub]
  ring

private lemma prod_erase_eq_Iio_mul_Ioi {n : ℕ} (f : Fin n → ℝ) (r : Fin n) :
    ∏ j ∈ Finset.univ.erase r, f j = (∏ i ∈ Finset.Iio r, f i) * (∏ j ∈ Finset.Ioi r, f j) := by
  have hunion : Finset.univ.erase r = Finset.Iio r ∪ Finset.Ioi r := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.Iio r) (Finset.Ioi r) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Iio, Finset.mem_Ioi] at h1 h2
    omega
  rw [hunion, Finset.prod_union hdisj]

private lemma card_Ioi_fin {n : ℕ} (r : Fin (n + 1)) :
    (Finset.Ioi r).card = n - (r : ℕ) := by
  have hsub : (Finset.Ioi r).map ⟨Fin.val, Fin.val_injective⟩ = Finset.Ioo (r : ℕ) (n + 1) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_Ioi, Function.Embedding.coeFn_mk, Finset.mem_Ioo]
    exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ ⟨hj, j.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hsub, Nat.card_Ioo]; omega

private lemma card_Iio_fin {n : ℕ} (r : Fin (n + 1)) :
    (Finset.Iio r).card = (r : ℕ) := by
  have hsub : (Finset.Iio r).map ⟨Fin.val, Fin.val_injective⟩ = Finset.range (r : ℕ) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_Iio, Function.Embedding.coeFn_mk, Finset.mem_range]
    exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hj, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hsub, Finset.card_range]

private lemma permSimplexSum_eq :
    ∀ {n : ℕ} {lam : Fin n → ℝ}, Function.Injective lam → (∀ i, lam i < 0) →
      permSimplexSum lam =
        (1 / ∏ i : Fin n, lam i) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i) / -(lam i + lam j)
  | 0, _, _, _ => by simp [permSimplexSum]
  | 1, lam, _, _ => by simp [permSimplexSum]
  | k + 2, lam, hlam, hneg => by
    have hsum_neg : ∑ j : Fin (k + 2), lam j < 0 :=
      Finset.sum_neg (fun j _ ↦ hneg j) ⟨0, Finset.mem_univ _⟩
    have hsum_ne : ∑ j : Fin (k + 2), lam j ≠ 0 := hsum_neg.ne
    have hdecomp : permSimplexSum lam =
        (∑ j : Fin (k + 2), lam j)⁻¹ *
          ∑ r : Fin (k + 2), (-1 : ℝ) ^ (r : ℕ) * permSimplexSum (lam ∘ r.succAbove) := by
      unfold permSimplexSum
      rw [← Fintype.sum_equiv Equiv.Perm.decomposeFin'.symm _ _ (fun _ ↦ rfl),
        Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp only [Equiv.Perm.decomposeFin'_symm, Equiv.Perm.sign_decomposeFin'Symm]
      rw [Fin.prod_univ_succ]
      have h0 : ∑ m ∈ Finset.Ici (0 : Fin (k + 2)), lam (Equiv.Perm.decomposeFin'Symm r τ m) =
          ∑ j : Fin (k + 2), lam j := by
        rw [show Finset.Ici (0 : Fin (k + 2)) = Finset.univ from
          Finset.eq_univ_iff_forall.mpr (fun _ ↦ Finset.mem_Ici.mpr (Fin.zero_le _))]
        exact Equiv.sum_comp (Equiv.Perm.decomposeFin'Symm r τ) lam
      have hrest :
          ∏ m : Fin (k + 1), ∑ j ∈ Finset.Ici m.succ,
            lam (Equiv.Perm.decomposeFin'Symm r τ j) =
          ∏ m : Fin (k + 1), ∑ j ∈ Finset.Ici m, lam (r.succAbove (τ j)) := by
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        have himg : Finset.Ici m.succ = (Finset.Ici m).map (Fin.succEmb (k + 1)) := by
          ext j
          simp only [Finset.mem_Ici, Finset.mem_map, Fin.coe_succEmb]
          constructor
          · intro hj
            obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero fun h0 ↦
              absurd (h0 ▸ hj) (not_le.mpr (Fin.succ_pos m))
            exact ⟨j', Fin.succ_le_succ_iff.mp hj, rfl⟩
          · rintro ⟨j', hj', rfl⟩; exact Fin.succ_le_succ_iff.mpr hj'
        rw [himg, Finset.sum_map]
        exact Finset.sum_congr rfl fun j _ ↦ by simp
      rw [h0, hrest]; push_cast; simp only [Function.comp_def]; ring
    have hIH (r : Fin (k + 2)) :
        permSimplexSum (lam ∘ r.succAbove) =
          (1 / ∏ i : Fin (k + 1), lam (r.succAbove i)) *
            ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i,
              (lam (r.succAbove j) - lam (r.succAbove i)) /
                -(lam (r.succAbove i) + lam (r.succAbove j)) :=
      permSimplexSum_eq (hlam.comp Fin.succAbove_right_injective) (fun i ↦ hneg _)
    let D : ℝ := ∏ i : Fin (k + 2), lam i
    let Num : ℝ := ∏ i : Fin (k + 2), ∏ j ∈ Finset.Ioi i, (lam j - lam i)
    let Den : ℝ := ∏ i : Fin (k + 2), ∏ j ∈ Finset.Ioi i, -(lam i + lam j)
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hneg i).ne
    have hDen_ne : Den ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
        neg_ne_zero.mpr (add_neg (hneg i) (hneg j)).ne
    have hRHS_eq :
        (1 / D) * ∏ i : Fin (k + 2), ∏ j ∈ Finset.Ioi i, (lam j - lam i) / -(lam i + lam j) =
          (1 / D) * (Num / Den) := by
      congr 1; simp_rw [Finset.prod_div_distrib]; rfl
    have hterm (r : Fin (k + 2)) :
        (-1 : ℝ) ^ (r : ℕ) * permSimplexSum (lam ∘ r.succAbove) =
          ((1 / D) * (Num / Den)) *
            (lam r * (∏ j ∈ Finset.univ.erase r, (lam r + lam j)) /
              (∏ j ∈ Finset.univ.erase r, (lam r - lam j))) := by
      rw [hIH r]
      have hlam_prod : ∏ i : Fin (k + 1), lam (r.succAbove i) = D / lam r := by
        rw [eq_div_iff (hneg r).ne, mul_comm]
        simpa [D] using (Fin.prod_univ_succAbove lam r).symm
      have hnum_split := prod_Ioi_succAbove (fun i j ↦ lam j - lam i) r
      have hnum_fac :
          (∏ i ∈ Finset.Iio r, (lam r - lam i)) * (∏ j ∈ Finset.Ioi r, (lam j - lam r)) =
            (-1 : ℝ) ^ (k + 1 - (r : ℕ)) * ∏ j ∈ Finset.univ.erase r, (lam r - lam j) := by
        have hswap : ∏ j ∈ Finset.Ioi r, (lam j - lam r) =
            (-1 : ℝ) ^ (k + 1 - (r : ℕ)) * ∏ j ∈ Finset.Ioi r, (lam r - lam j) := by
          simp_rw [show ∀ j, lam j - lam r = (-1 : ℝ) * (lam r - lam j) from fun j ↦ by ring,
            Finset.prod_mul_distrib, Finset.prod_const, card_Ioi_fin]
        rw [hswap, prod_erase_eq_Iio_mul_Ioi (fun j ↦ lam r - lam j) r]; ring
      have hden_split := prod_Ioi_succAbove (fun i j ↦ -(lam i + lam j)) r
      have hr_le : (r : ℕ) ≤ k + 1 := Nat.le_of_lt_succ r.isLt
      have hden_fac :
          (∏ i ∈ Finset.Iio r, -(lam i + lam r)) * (∏ j ∈ Finset.Ioi r, -(lam r + lam j)) =
            (-1 : ℝ) ^ (k + 1) * ∏ j ∈ Finset.univ.erase r, (lam r + lam j) := by
        simp_rw [show ∀ i, -(lam i + lam r) = (-1 : ℝ) * (lam r + lam i) from fun i ↦ by ring,
          show ∀ j, -(lam r + lam j) = (-1 : ℝ) * (lam r + lam j) from fun j ↦ by ring,
          Finset.prod_mul_distrib, Finset.prod_const, card_Iio_fin, card_Ioi_fin,
          prod_erase_eq_Iio_mul_Ioi (fun j ↦ lam r + lam j) r]
        rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hr_le]
      have hsub_num_ne : ∏ j ∈ Finset.univ.erase r, (lam r - lam j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦
          sub_ne_zero.mpr (hlam.ne (Finset.ne_of_mem_erase hj).symm)
      have hsub_den_ne : ∏ j ∈ Finset.univ.erase r, (lam r + lam j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ (add_neg (hneg r) (hneg j)).ne
      have hpow_ne1 : (-1 : ℝ) ^ (k + 1 - (r : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hpow_ne2 : (-1 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hsign :
          (-1 : ℝ) ^ (r : ℕ) * (-1 : ℝ) ^ (k + 1) / (-1 : ℝ) ^ (k + 1 - (r : ℕ)) = 1 := by
        rw [show (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ (r : ℕ) * (-1 : ℝ) ^ (k + 1 - (r : ℕ)) from by
          rw [← pow_add, Nat.add_sub_of_le hr_le]]
        field_simp [hpow_ne1]
        rw [← pow_mul, mul_comm (r : ℕ) 2, pow_mul, neg_one_sq, one_pow]
      have hsub_num_eq :
          ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (lam (r.succAbove j) - lam (r.succAbove i)) =
            Num / ((-1 : ℝ) ^ (k + 1 - (r : ℕ)) *
              ∏ j ∈ Finset.univ.erase r, (lam r - lam j)) := by
        rw [eq_div_iff (mul_ne_zero hpow_ne1 hsub_num_ne), ← hnum_fac, mul_comm]
        exact hnum_split.symm
      have hsub_den_eq :
          ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, -(lam (r.succAbove i) + lam (r.succAbove j)) =
            Den / ((-1 : ℝ) ^ (k + 1) * ∏ j ∈ Finset.univ.erase r, (lam r + lam j)) := by
        rw [eq_div_iff (mul_ne_zero hpow_ne2 hsub_den_ne), ← hden_fac, mul_comm]
        exact hden_split.symm
      simp_rw [Finset.prod_div_distrib]
      rw [hlam_prod, hsub_num_eq, hsub_den_eq]
      have hneg_r : lam r ≠ 0 := (hneg r).ne
      calc
        (-1 : ℝ) ^ (r : ℕ) * ((1 / (D / lam r)) *
            ((Num / ((-1 : ℝ) ^ (k + 1 - (r : ℕ)) *
              ∏ j ∈ Finset.univ.erase r, (lam r - lam j))) /
            (Den / ((-1 : ℝ) ^ (k + 1) * ∏ j ∈ Finset.univ.erase r, (lam r + lam j)))))
          = (((-1 : ℝ) ^ (r : ℕ) * (-1 : ℝ) ^ (k + 1) / (-1 : ℝ) ^ (k + 1 - (r : ℕ))) *
              ((1 / D) * (Num / Den))) *
            (lam r * (∏ j ∈ Finset.univ.erase r, (lam r + lam j)) /
              (∏ j ∈ Finset.univ.erase r, (lam r - lam j))) := by
              field_simp [hD_ne, hDen_ne, hneg_r, hpow_ne1, hpow_ne2, hsub_num_ne, hsub_den_ne]
        _ = ((1 / D) * (Num / Den)) * (lam r * (∏ j ∈ Finset.univ.erase r, (lam r + lam j)) /
              (∏ j ∈ Finset.univ.erase r, (lam r - lam j))) := by rw [hsign, one_mul]
    rw [hdecomp, Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum,
      lagrange_sum_ratio_eq_sum hlam, ← mul_assoc ((∑ j, lam j)⁻¹),
      mul_comm ((∑ j, lam j)⁻¹) (1 / D * (Num / Den)), mul_assoc, inv_mul_cancel₀ hsum_ne,
      mul_one, hRHS_eq]

private lemma integrable_exp_mul_Ioi {a : ℝ} (ha : a < 0) :
    Integrable (fun x : ℝ ↦ Real.exp (a * x)) (volume.restrict (Set.Ioi 0)) := by
  have h : (fun x : ℝ ↦ Real.exp (a * x)) = fun x : ℝ ↦ Real.exp (-(-a) * x) := by
    ext x; ring_nf
  rw [h]
  exact exp_neg_integrableOn_Ioi 0 (neg_pos.mpr ha)

/-- Exact closed-form ordered-simplex integral of the exponential-Vandermonde determinant
`(Matrix.of fun i j ↦ Real.exp (lam i * t j)).det` over `{t | (∀ i, 0 < t i) ∧ StrictMono t}`
for any strictly increasing negative exponent vector `lam`. -/
theorem integral_simplex_det_exp_mul {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hneg : ∀ i, lam i < 0) :
    ∫ t in {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ StrictMono t},
        (Matrix.of fun i j ↦ Real.exp (lam i * t j)).det =
      ((-1 : ℝ) ^ n / ∏ i : Fin n, lam i) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (lam j - lam i) / -(lam i + lam j) := by
  let L := cumsumLinearEquiv n
  let posOrth : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)
  have hmp : MeasurePreserving L volume volume := cumsumLinearEquiv_measurePreserving n
  have hemb : MeasurableEmbedding L :=
    (Homeomorph.mk L.toEquiv L.toLinearMap.continuous_of_finiteDimensional
      L.symm.toLinearMap.continuous_of_finiteDimensional).measurableEmbedding
  have himg : L '' posOrth = {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ StrictMono t} :=
    cumsumLinearEquiv_image_posOrthant n
  rw [← himg, hmp.setIntegral_image_emb hemb]
  let a : Equiv.Perm (Fin n) → Fin n → ℝ := fun σ m ↦ ∑ j ∈ Finset.Ici m, lam (σ j)
  have ha_neg : ∀ σ m, a σ m < 0 := fun σ m ↦
    Finset.sum_neg (fun j _ ↦ hneg (σ j)) ⟨m, Finset.mem_Ici.mpr le_rfl⟩
  have hdet_eq (s : Fin n → ℝ) :
      (Matrix.of fun i j ↦ Real.exp (lam i * (L s) j)).det =
        ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) * ∏ m : Fin n, Real.exp (a σ m * s m) := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    simp only [Matrix.of_apply, ← Real.exp_sum]
    congr 1
    have hL_apply (j : Fin n) : (L s) j = ∑ m ∈ Finset.Iic j, s m := rfl
    simp_rw [hL_apply, Finset.mul_sum]
    have hswap :
        (∑ j : Fin n, ∑ m ∈ Finset.Iic j, lam (σ j) * s m) =
          ∑ m : Fin n, ∑ j ∈ Finset.Ici m, lam (σ j) * s m := by
      have h1 : ∀ j : Fin n,
          (∑ m ∈ Finset.Iic j, lam (σ j) * s m) =
            ∑ m : Fin n, if m ≤ j then lam (σ j) * s m else 0 := fun j ↦ by
        rw [← Finset.sum_filter]
        congr 1; ext m; simp
      have h2 : ∀ m : Fin n,
          (∑ j ∈ Finset.Ici m, lam (σ j) * s m) =
            ∑ j : Fin n, if m ≤ j then lam (σ j) * s m else 0 := fun m ↦ by
        rw [← Finset.sum_filter]
        congr 1; ext j; simp
      simp_rw [h1, h2]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
  simp_rw [hdet_eq]
  have hmeas : volume.restrict posOrth =
      Measure.pi (fun _ : Fin n ↦ volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hmeas]
  have hint_prod (σ : Equiv.Perm (Fin n)) :
      Integrable (fun s : Fin n → ℝ ↦ (Equiv.Perm.sign σ : ℝ) *
          ∏ m : Fin n, Real.exp (a σ m * s m))
        (Measure.pi (fun _ : Fin n ↦ volume.restrict (Set.Ioi (0 : ℝ)))) :=
    (MeasureTheory.Integrable.fintype_prod
      (fun m ↦ integrable_exp_mul_Ioi (ha_neg σ m))).const_mul _
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun σ _ ↦ hint_prod σ)]
  have hterm (σ : Equiv.Perm (Fin n)) :
      (∫ s : Fin n → ℝ,
          (Equiv.Perm.sign σ : ℝ) * ∏ m : Fin n, Real.exp (a σ m * s m)
          ∂Measure.pi (fun _ : Fin n ↦ volume.restrict (Set.Ioi (0 : ℝ)))) =
        (-1 : ℝ) ^ n * ((Equiv.Perm.sign σ : ℝ) / ∏ m : Fin n, a σ m) := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_fin_nat_prod_eq_prod (E := fun _ ↦ ℝ)
        (fun m x ↦ Real.exp (a σ m * x))]
    have h1d (m : Fin n) :
        (∫ x : ℝ in Set.Ioi 0, Real.exp (a σ m * x)) = (-1 : ℝ) / a σ m := by
      simpa using integral_exp_mul_Ioi (ha_neg σ m) 0
    simp_rw [h1d, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  change (-1 : ℝ) ^ n * permSimplexSum lam = _
  rw [permSimplexSum_eq hlam.injective hneg]
  ring

end ExpVandermondeSimplex

/-! ### 3. Jordan-Block Ordered-Simplex Determinant Integrals -/

section JordanSimplexIntegral

/-- The standard basis-aligned kernel vector placing `c i` at the last index `m i - 1` of each
Jordan block `i` (with block sizes `m` summing to `n`) and `0` elsewhere. -/
@[expose] def jordanLastBasisVec {q n : ℕ} (m : Fin q → ℕ) (hm : ∀ i, 0 < m i)
    (hsum : ∑ i, m i = n) (c : Fin q → ℝ) : Fin n → ℝ :=
  fun r ↦
    let p := finSigmaFinEquiv.symm (Fin.cast hsum.symm r)
    if p.2 = ⟨m p.1 - 1, Nat.sub_lt (hm p.1) Nat.one_pos⟩ then c p.1 else 0

/-- Definitional equation for `Matrix.jordanLastBasisVec`. -/
theorem jordanLastBasisVec_def {q n : ℕ} (m : Fin q → ℕ) (hm : ∀ i, 0 < m i)
    (hsum : ∑ i, m i = n) (c : Fin q → ℝ) :
    jordanLastBasisVec m hm hsum c = fun r ↦
      let p := finSigmaFinEquiv.symm (Fin.cast hsum.symm r)
      if p.2 = ⟨m p.1 - 1, Nat.sub_lt (hm p.1) Nat.one_pos⟩ then c p.1 else 0 := rfl

/-- Block-coordinate evaluation of `Matrix.jordanLastBasisVec`. -/
@[simp]
theorem jordanLastBasisVec_apply {q n : ℕ} (m : Fin q → ℕ) (hm : ∀ i, 0 < m i)
    (hsum : ∑ i, m i = n) (c : Fin q → ℝ) (i : Fin q) (d : Fin (m i)) :
    jordanLastBasisVec m hm hsum c (Fin.cast hsum (finSigmaFinEquiv ⟨i, d⟩)) =
      if d = ⟨m i - 1, Nat.sub_lt (hm i) Nat.one_pos⟩ then c i else 0 := by
  rw [jordanLastBasisVec]
  let F : (Σ k, Fin (m k)) → ℝ := fun p ↦
    if p.2 = ⟨m p.1 - 1, Nat.sub_lt (hm p.1) Nat.one_pos⟩ then c p.1 else 0
  change F (finSigmaFinEquiv.symm (Fin.cast hsum.symm
    (Fin.cast hsum (finSigmaFinEquiv ⟨i, d⟩)))) = F ⟨i, d⟩
  congr 1; simp

/-- Evaluation of `Matrix.jordanLastBasisVec` at the last index of block `i`. -/
theorem jordanLastBasisVec_apply_last {q n : ℕ} (m : Fin q → ℕ) (hm : ∀ i, 0 < m i)
    (hsum : ∑ i, m i = n) (c : Fin q → ℝ) (i : Fin q) :
    jordanLastBasisVec m hm hsum c
      (Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨m i - 1, Nat.sub_lt (hm i) Nat.one_pos⟩⟩)) = c i := by
  simp

/-- Vanishing of `Matrix.jordanLastBasisVec` away from the last index of block `i`. -/
theorem jordanLastBasisVec_apply_of_ne {q n : ℕ} (m : Fin q → ℕ) (hm : ∀ i, 0 < m i)
    (hsum : ∑ i, m i = n) (c : Fin q → ℝ) (i : Fin q) (d : Fin (m i))
    (hd : d ≠ ⟨m i - 1, Nat.sub_lt (hm i) Nat.one_pos⟩) :
    jordanLastBasisVec m hm hsum c (Fin.cast hsum (finSigmaFinEquiv ⟨i, d⟩)) = 0 := by
  simp [hd]

/-- Closed-form block-coordinate formula for
`NormedSpace.exp (t • jordanNormalMatrix m lam hsum) *ᵥ jordanLastBasisVec m hm hsum c`. -/
theorem exp_smul_jordanNormalMatrix_mulVec_jordanLastBasisVec {q n : ℕ}
    (m : Fin q → ℕ) (hm : ∀ i, 0 < m i) (hsum : ∑ i, m i = n)
    (lam c : Fin q → ℝ) (t : ℝ) (i : Fin q) (d : Fin (m i)) :
    (NormedSpace.exp (t • jordanNormalMatrix m lam hsum) *ᵥ
        jordanLastBasisVec m hm hsum c) (Fin.cast hsum (finSigmaFinEquiv ⟨i, d⟩)) =
      c i * Real.exp (lam i * t) * t ^ (m i - 1 - (d : ℕ)) /
        ((m i - 1 - (d : ℕ)).factorial : ℝ) := by
  rw [exp_smul_jordanNormalMatrix, Matrix.mulVec]
  let e : (Σ k, Fin (m k)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  change ∑ s : Fin n,
    sigmaBlockDiag m hsum (fun k ↦ NormedSpace.exp (t • upperJordanBlock (m k) (lam k)))
      (e ⟨i, d⟩) s * jordanLastBasisVec m hm hsum c s = _
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_sigma, e, Equiv.trans_apply, finCongr_apply]
  have hsingle :
      (∑ k : Fin q, ∑ l : Fin (m k),
        sigmaBlockDiag m hsum (fun x ↦ NormedSpace.exp (t • upperJordanBlock (m x) (lam x)))
          (Fin.cast hsum (finSigmaFinEquiv ⟨i, d⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨k, l⟩)) *
          jordanLastBasisVec m hm hsum c (Fin.cast hsum (finSigmaFinEquiv ⟨k, l⟩))) =
        ∑ l : Fin (m i),
          sigmaBlockDiag m hsum (fun x ↦ NormedSpace.exp (t • upperJordanBlock (m x) (lam x)))
            (Fin.cast hsum (finSigmaFinEquiv ⟨i, d⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨i, l⟩)) *
            jordanLastBasisVec m hm hsum c (Fin.cast hsum (finSigmaFinEquiv ⟨i, l⟩)) :=
    Finset.sum_eq_single i (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ by
      rw [sigmaBlockDiag_apply_ne m hsum _ hk.symm, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h)
  rw [hsingle]
  let last : Fin (m i) := ⟨m i - 1, Nat.sub_lt (hm i) Nat.one_pos⟩
  rw [Finset.sum_eq_single last
    (fun l _ hl ↦ by rw [jordanLastBasisVec_apply_of_ne m hm hsum c i l hl, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ last) h),
    sigmaBlockDiag_apply_same, jordanLastBasisVec_apply_last, exp_smul_upperJordanBlock_apply]
  have hle : (d : ℕ) ≤ (last : ℕ) := by change (d : ℕ) ≤ m i - 1; omega
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
  change (Real.exp (t * lam i) * t ^ (m i - 1 - (d : ℕ)) /
      ((m i - 1 - (d : ℕ)).factorial : ℝ)) * c i = _
  rw [mul_comm t (lam i)]; ring

private lemma sq_prod_Ioi_eq_prod_ite {m : ℕ} {f : Fin m → Fin m → ℝ}
    (hf : ∀ a b, f a b = f b a) :
    (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, f a b) ^ 2 =
      ∏ a : Fin m, ∏ b : Fin m, (if b = a then 1 else f a b) := by
  have hsplit (a : Fin m) :
      (∏ b : Fin m, if b = a then 1 else f a b) =
        (∏ b ∈ Finset.Iio a, f a b) * (∏ b ∈ Finset.Ioi a, f a b) := by
    rw [← prod_erase_eq_Iio_mul_Ioi (f a) a,
      ← Finset.mul_prod_erase Finset.univ (fun b ↦ if b = a then 1 else f a b)
        (Finset.mem_univ a), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
    exact Finset.prod_congr rfl fun b hb ↦
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hb))
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hIio :
      (∏ a : Fin m, ∏ b ∈ Finset.Iio a, f a b) = ∏ b : Fin m, ∏ a ∈ Finset.Ioi b, f b a := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by simpa [Finset.mem_Iio, Finset.mem_Ioi] using hp)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa [Finset.mem_Ioi, Finset.mem_Iio] using hq, rfl⟩)
      (fun p _ ↦ hf p.1 p.2)
  rw [hIio, sq]

private lemma prod_Ioi_sigma_eq {q n : ℕ} (m : Fin q → ℕ)
    (e : (Σ i, Fin (m i)) ≃ Fin n)
    {g : (Σ i, Fin (m i)) → (Σ i, Fin (m i)) → ℝ}
    (hg_sym : ∀ x y, g x y = g y x) (hg_nonneg : ∀ x y, 0 ≤ g x y) :
    (∏ r : Fin n, ∏ s ∈ Finset.Ioi r, g (e.symm r) (e.symm s)) =
      (∏ i : Fin q, ∏ d₁ : Fin (m i), ∏ d₂ ∈ Finset.Ioi d₁, g ⟨i, d₁⟩ ⟨i, d₂⟩) *
        (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ∏ d₁ : Fin (m i), ∏ d₂ : Fin (m j),
          g ⟨i, d₁⟩ ⟨j, d₂⟩) := by
  have hL0 : 0 ≤ ∏ r : Fin n, ∏ s ∈ Finset.Ioi r, g (e.symm r) (e.symm s) :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hg_nonneg _ _
  have hR0 : 0 ≤ (∏ i : Fin q, ∏ d₁ : Fin (m i), ∏ d₂ ∈ Finset.Ioi d₁, g ⟨i, d₁⟩ ⟨i, d₂⟩) *
      (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ∏ d₁ : Fin (m i), ∏ d₂ : Fin (m j),
        g ⟨i, d₁⟩ ⟨j, d₂⟩) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ hg_nonneg _ _)
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hg_nonneg _ _)
  refine (sq_eq_sq₀ hL0 hR0).mp ?_
  rw [sq_prod_Ioi_eq_prod_ite (fun r s ↦ hg_sym (e.symm r) (e.symm s)),
    Fintype.prod_equiv e.symm _ (fun x ↦ ∏ s : Fin n, if s = e x then 1 else g x (e.symm s))
      (fun r ↦ by simp)]
  have hinner (x : Σ i, Fin (m i)) :
      (∏ s : Fin n, if s = e x then 1 else g x (e.symm s)) =
        ∏ y : Σ j, Fin (m j), if y = x then 1 else g x y :=
    Fintype.prod_equiv e.symm _ (fun y ↦ if y = x then 1 else g x y) fun s ↦ by
      by_cases hs : s = e x
      · subst hs; simp
      · have hne : e.symm s ≠ x := fun h ↦ hs (e.symm_apply_eq.mp h)
        simp [hs, hne]
  simp_rw [hinner]
  rw [Fintype.prod_sigma]
  simp_rw [Fintype.prod_sigma]
  have hsplit_i (i : Fin q) :
      (∏ d₁ : Fin (m i), ∏ j : Fin q, ∏ d₂ : Fin (m j),
        if (⟨j, d₂⟩ : Σ k, Fin (m k)) = ⟨i, d₁⟩ then 1 else g ⟨i, d₁⟩ ⟨j, d₂⟩) =
      (∏ d₁ : Fin (m i), ∏ d₂ : Fin (m i), if d₂ = d₁ then 1 else g ⟨i, d₁⟩ ⟨i, d₂⟩) *
        ∏ j : Fin q, if j = i then 1 else
          ∏ d₁ : Fin (m i), ∏ d₂ : Fin (m j), g ⟨i, d₁⟩ ⟨j, d₂⟩ := by
    rw [Finset.prod_comm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hsame : (∏ d₁ : Fin (m i), ∏ d₂ : Fin (m i),
        if (⟨i, d₂⟩ : Σ k, Fin (m k)) = ⟨i, d₁⟩ then 1 else g ⟨i, d₁⟩ ⟨i, d₂⟩) =
        ∏ d₁ : Fin (m i), ∏ d₂ : Fin (m i), if d₂ = d₁ then 1 else g ⟨i, d₁⟩ ⟨i, d₂⟩ :=
      Finset.prod_congr rfl fun d₁ _ ↦ Finset.prod_congr rfl fun d₂ _ ↦ by simp [Sigma.ext_iff]
    have hdiff :
        (∏ j ∈ Finset.univ.erase i, ∏ d₁ : Fin (m i), ∏ d₂ : Fin (m j),
          if (⟨j, d₂⟩ : Σ k, Fin (m k)) = ⟨i, d₁⟩ then 1 else g ⟨i, d₁⟩ ⟨j, d₂⟩) =
        ∏ j : Fin q, if j = i then 1 else
          ∏ d₁ : Fin (m i), ∏ d₂ : Fin (m j), g ⟨i, d₁⟩ ⟨j, d₂⟩ := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ if j = i then 1 else ∏ d₁ : Fin (m i), ∏ d₂ : Fin (m j), g ⟨i, d₁⟩ ⟨j, d₂⟩)
        (Finset.mem_univ i), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      exact Finset.prod_congr rfl fun d₁ _ ↦ Finset.prod_congr rfl fun d₂ _ ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Sigma.fst h) hne)
    rw [hsame, hdiff]
  simp_rw [hsplit_i, Finset.prod_mul_distrib, mul_pow]
  congr 1
  · rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦
      (sq_prod_Ioi_eq_prod_ite (m := m i) (fun d₁ d₂ ↦ hg_sym ⟨i, d₁⟩ ⟨i, d₂⟩)).symm
  · refine (sq_prod_Ioi_eq_prod_ite (m := q)
        (f := fun i j ↦ ∏ d₁ : Fin (m i), ∏ d₂ : Fin (m j), g ⟨i, d₁⟩ ⟨j, d₂⟩)
        (fun i j ↦ ?_)).symm
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun d₁ _ ↦ Finset.prod_congr rfl fun d₂ _ ↦ hg_sym _ _

private lemma prod_range_sub_eq_factorial :
    ∀ n : ℕ, ∏ j ∈ Finset.range n, ((n : ℝ) - (j : ℝ)) = (n.factorial : ℝ)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero,
      mul_comm _ (((n + 1 : ℕ) : ℝ)), Nat.factorial_succ, Nat.cast_mul,
      ← prod_range_sub_eq_factorial n]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring

private lemma prod_Ioi_sub_mul (M : ℕ) (ε : ℝ) :
    (∏ d₁ : Fin M, ∏ d₂ ∈ Finset.Ioi d₁, (((d₂ : ℝ) - (d₁ : ℝ)) * ε)) =
      ∏ d : Fin M, ((d : ℕ).factorial : ℝ) * ε ^ (d : ℕ) := by
  have hswap :
      (∏ d₁ : Fin M, ∏ d₂ ∈ Finset.Ioi d₁, (((d₂ : ℝ) - (d₁ : ℝ)) * ε)) =
        ∏ d₂ : Fin M, ∏ d₁ ∈ Finset.Iio d₂, (((d₂ : ℝ) - (d₁ : ℝ)) * ε) := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by simpa [Finset.mem_Ioi, Finset.mem_Iio] using hp)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa [Finset.mem_Iio, Finset.mem_Ioi] using hq, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hswap]
  refine Finset.prod_congr rfl fun d₂ _ ↦ ?_
  have hIio :
      (∏ d₁ ∈ Finset.Iio d₂, (((d₂ : ℝ) - (d₁ : ℝ)) * ε)) =
        ∏ j ∈ Finset.range (d₂ : ℕ), (((d₂ : ℝ) - (j : ℝ)) * ε) :=
    Finset.prod_bij (fun d₁ _ ↦ (d₁ : ℕ))
      (fun d₁ hd₁ ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hd₁)))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, lt_trans (Finset.mem_range.mp hj) d₂.isLt⟩,
        Finset.mem_Iio.mpr (Fin.lt_def.mpr (Finset.mem_range.mp hj)), rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hIio, Finset.prod_mul_distrib, prod_range_sub_eq_factorial, Finset.prod_const,
    Finset.card_range]

private lemma sum_card_Ioi_fin : ∀ M : ℕ, ∑ d : Fin M, (Finset.Ioi d).card = M * (M - 1) / 2
  | 0 => by simp
  | k + 1 => by
    simp_rw [card_Ioi_fin, Nat.add_sub_cancel]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ k - r) (k + 1)]
    change (∑ r ∈ Finset.range (k + 1), (k + 1 - 1 - r)) = (k + 1) * k / 2
    rw [Finset.sum_range_reflect (fun r ↦ r) (k + 1), Finset.sum_range_id, Nat.add_sub_cancel,
      mul_comm]

private lemma finiteDiff_binom (lam ε t : ℝ) (hε : ε ≠ 0) (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1),
        ((-1 : ℝ) ^ k * (d.choose k : ℝ) / ((d.factorial : ℝ) * ε ^ d)) *
          Real.exp ((lam - (k : ℝ) * ε) * t)) =
      ((1 - Real.exp (-ε * t)) / ε) ^ d / (d.factorial : ℝ) * Real.exp (lam * t) := by
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hterm (k : ℕ) :
      ((-1 : ℝ) ^ k * (d.choose k : ℝ) / ((d.factorial : ℝ) * ε ^ d)) *
          Real.exp ((lam - (k : ℝ) * ε) * t) =
        (Real.exp (lam * t) / ((d.factorial : ℝ) * ε ^ d)) *
          ((-Real.exp (-ε * t)) ^ k * (1 : ℝ) ^ (d - k) * (d.choose k : ℝ)) := by
    have hexp : Real.exp ((lam - (k : ℝ) * ε) * t) =
        Real.exp (lam * t) * (Real.exp (-ε * t)) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [hexp, neg_pow, one_pow, mul_one]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum,
    ← add_pow (-Real.exp (-ε * t)) (1 : ℝ) d, div_pow, div_eq_mul_inv,
    show -Real.exp (-ε * t) + 1 = 1 - Real.exp (-ε * t) by ring]
  field_simp [hfac_ne, hε]

private lemma one_sub_exp_div_nonneg_le {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    0 ≤ (1 - Real.exp (-ε * t)) / ε ∧ (1 - Real.exp (-ε * t)) / ε ≤ t := by
  have h1 : Real.exp (-ε * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : -ε * t + 1 ≤ Real.exp (-ε * t) := Real.add_one_le_exp (-ε * t)
  exact ⟨div_nonneg (sub_nonneg.mpr h1) hε.le, (div_le_iff₀ hε).mpr (by linarith)⟩

private lemma tendsto_one_sub_exp_div (t : ℝ) :
    Tendsto (fun ε : ℝ ↦ (1 - Real.exp (-ε * t)) / ε) (nhdsWithin 0 {0}ᶜ) (nhds t) := by
  have hlin : HasDerivAt (fun ε : ℝ ↦ -ε * t) (-t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const t
  have hexp : HasDerivAt (fun ε : ℝ ↦ Real.exp (-ε * t)) (-t) 0 := by
    have hcomp := HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_exp (-0 * t)) hlin
    exact hcomp.congr_deriv (by simp)
  have hsl : Tendsto (fun ε : ℝ ↦ -((Real.exp (-ε * t) - 1) / ε))
      (nhdsWithin 0 {0}ᶜ) (nhds t) := by
    have h0 := hexp.tendsto_slope_zero.neg
    rw [neg_neg] at h0
    exact h0.congr fun ε ↦ by simp [div_eq_inv_mul]
  exact hsl.congr fun ε ↦ by ring

private lemma integrableOn_pow_mul_exp_Ioi {a : ℝ} (ha : a < 0) (d : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ d * Real.exp (a * x)) (Set.Ioi 0) volume := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (d : ℝ)) (b := -a)
    (by linarith [Nat.cast_nonneg (α := ℝ) d]) one_pos (neg_pos.mpr ha)
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [Real.rpow_one, Real.rpow_natCast]; simp [neg_neg]

private lemma abs_units_intCast (u : ℤˣ) : |(u : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Exact closed-form ordered-simplex integral of the absolute determinant of the Jordan
exponential column matrix `j ↦ NormedSpace.exp (t j • jordanNormalMatrix m lam hsum) *ᵥ
jordanLastBasisVec m hm hsum c` over `{t : Fin n → ℝ | (∀ i, 0 < t i) ∧ StrictMono t}` for
negative eigenvalues `lam`. -/
theorem integral_simplex_abs_det_exp_smul_jordanNormalMatrix {q n : ℕ}
    (m : Fin q → ℕ) (hm : ∀ i, 0 < m i) (hsum : ∑ i, m i = n)
    (lam c : Fin q → ℝ) (hneg : ∀ i, lam i < 0) :
    ∫ t in {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ StrictMono t},
        |(Matrix.of fun r j ↦
          (NormedSpace.exp (t j • jordanNormalMatrix m lam hsum) *ᵥ
            jordanLastBasisVec m hm hsum c) r).det| =
      |∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ((lam i - lam j) / (lam i + lam j)) ^ (m i * m j)| *
        |∏ i : Fin q, (c i / lam i) ^ m i / (2 * lam i) ^ (m i * (m i - 1) / 2)| := by
  let e : (Σ i, Fin (m i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let simplex : Set (Fin n → ℝ) := {t : Fin n → ℝ | (∀ i, 0 < t i) ∧ StrictMono t}
  let M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    Matrix.of fun r j ↦
      (NormedSpace.exp (t j • jordanNormalMatrix m lam hsum) *ᵥ
        jordanLastBasisVec m hm hsum c) r
  change (∫ t in simplex, |(M t).det|) = _
  by_cases hc : ∃ i, c i = 0
  · obtain ⟨i₀, hci₀⟩ := hc
    have hdet0 (t : Fin n → ℝ) : (M t).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero
        (e ⟨i₀, ⟨m i₀ - 1, Nat.sub_lt (hm i₀) Nat.one_pos⟩⟩) fun j ↦ ?_
      simp only [M, Matrix.of_apply, e, Equiv.trans_apply, finCongr_apply]
      rw [exp_smul_jordanNormalMatrix_mulVec_jordanLastBasisVec, hci₀]; simp
    simp_rw [hdet0, abs_zero, integral_zero]
    have hRHS0 : (∏ i : Fin q, (c i / lam i) ^ m i / (2 * lam i) ^ (m i * (m i - 1) / 2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by rw [hci₀, zero_div, zero_pow (hm i₀).ne', zero_div])
    rw [hRHS0, abs_zero, mul_zero]
  push Not at hc
  by_cases hlam : Function.Injective lam
  · let revSigma : (Σ i, Fin (m i)) ≃ (Σ i, Fin (m i)) :=
      ⟨fun ⟨i, d⟩ ↦ ⟨i, d.rev⟩, fun ⟨i, d⟩ ↦ ⟨i, d.rev⟩,
        fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
    let revPerm : Equiv.Perm (Fin n) := e.symm.trans (revSigma.trans e)
    let M_rev (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := (M t).submatrix revPerm id
    have hM_abs (t : Fin n → ℝ) : |(M t).det| = |(M_rev t).det| := by
      rw [Matrix.det_permute revPerm (M t), abs_mul, abs_units_intCast, one_mul]
    have hM_rev_entry (t : Fin n → ℝ) (i : Fin q) (d : Fin (m i)) (j : Fin n) :
        M_rev t (e ⟨i, d⟩) j =
          c i * (t j ^ (d : ℕ) / ((d : ℕ).factorial : ℝ)) * Real.exp (lam i * t j) := by
      have hrev : revPerm (e ⟨i, d⟩) = e ⟨i, d.rev⟩ := by simp [revPerm, revSigma]
      change M t (revPerm (e ⟨i, d⟩)) j = _
      rw [hrev]
      simp only [M, Matrix.of_apply, e, Equiv.trans_apply, finCongr_apply]
      rw [exp_smul_jordanNormalMatrix_mulVec_jordanLastBasisVec,
        show m i - 1 - (d.rev : ℕ) = (d : ℕ) by rw [Fin.val_rev]; omega]
      ring
    let S_off : Finset (Fin q × Fin q) := Finset.offDiag Finset.univ
    let Δ : ℝ := if hS : S_off.Nonempty then S_off.inf' hS (fun p ↦ |lam p.1 - lam p.2|) else 1
    have hΔ_pos : 0 < Δ := by
      dsimp only [Δ]; split_ifs with hS
      · exact (Finset.lt_inf'_iff hS).mpr fun p hp ↦
          abs_pos.mpr (sub_ne_zero.mpr (hlam.ne (Finset.mem_offDiag.mp hp).2.2))
      · exact one_pos
    let M_max : ℕ := (Finset.univ : Finset (Fin q)).sup m + 1
    have hM_max_pos : (0 : ℝ) < (M_max : ℝ) := by positivity
    let ε₀ : ℝ := Δ / (2 * (M_max : ℝ))
    have hε₀_pos : 0 < ε₀ := div_pos hΔ_pos (mul_pos two_pos hM_max_pos)
    let ε (k : ℕ) : ℝ := ε₀ / ((k : ℝ) + 2)
    have hε_pos (k : ℕ) : 0 < ε k := div_pos hε₀_pos (by positivity)
    have hε_lt (k : ℕ) : ε k < ε₀ :=
      div_lt_self hε₀_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hε0 : Tendsto ε atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hε_tendsto : Tendsto ε atTop (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε hε0
        (Eventually.of_forall fun k ↦ (hε_pos k).ne')
    let μ (δ : ℝ) (r : Fin n) : ℝ := let p := e.symm r; lam p.1 - (p.2 : ℝ) * δ
    have hμ_e (δ : ℝ) (i : Fin q) (l : Fin (m i)) : μ δ (e ⟨i, l⟩) = lam i - (l : ℝ) * δ :=
      congrArg (fun p : Σ k, Fin (m k) ↦ lam p.1 - (p.2 : ℝ) * δ) (e.symm_apply_apply ⟨i, l⟩)
    have hμ_neg (δ : ℝ) (hδ : 0 < δ) (r : Fin n) : μ δ r < 0 := by
      dsimp only [μ]
      linarith [hneg (e.symm r).1, mul_nonneg (Nat.cast_nonneg (α := ℝ) (e.symm r).2.1) hδ.le]
    have hμ_inj (δ : ℝ) (hδ_pos : 0 < δ) (hδ_lt : δ < ε₀) : Function.Injective (μ δ) := by
      intro r₁ r₂ heq
      obtain ⟨⟨i₁, d₁⟩, rfl⟩ := e.surjective r₁; obtain ⟨⟨i₂, d₂⟩, rfl⟩ := e.surjective r₂
      rw [hμ_e, hμ_e] at heq
      by_cases hi : i₁ = i₂
      · subst hi
        exact congrArg (fun d ↦ e ⟨i₁, d⟩)
          (Fin.ext (Nat.cast_injective (mul_right_cancel₀ hδ_pos.ne' (by linarith))))
      · have hmem : (i₁, i₂) ∈ S_off :=
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hi⟩
        have hΔ_le : Δ ≤ |lam i₁ - lam i₂| := by
          dsimp only [Δ]; split_ifs with hS
          · exact Finset.inf'_le _ hmem
          · exact absurd ⟨_, hmem⟩ hS
        have hbd : |(d₁ : ℝ) - (d₂ : ℝ)| ≤ (M_max : ℝ) := by
          have hle (u : Fin q) (d : Fin (m u)) : (d : ℝ) ≤ (M_max : ℝ) := by
            exact_mod_cast (lt_of_lt_of_le d.isLt
              (Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ u)))).le
          rw [abs_le]; constructor <;> linarith [hle i₁ d₁, hle i₂ d₂,
            Nat.cast_nonneg (α := ℝ) d₁.1, Nat.cast_nonneg (α := ℝ) d₂.1]
        have hlt : |lam i₁ - lam i₂| < Δ := by
          rw [show lam i₁ - lam i₂ = ((d₁ : ℝ) - (d₂ : ℝ)) * δ by linarith,
            abs_mul, abs_of_pos hδ_pos]
          calc |((d₁ : ℝ) - (d₂ : ℝ))| * δ ≤ (M_max : ℝ) * δ :=
                mul_le_mul_of_nonneg_right hbd hδ_pos.le
            _ < (M_max : ℝ) * (Δ / (2 * (M_max : ℝ))) := mul_lt_mul_of_pos_left hδ_lt hM_max_pos
            _ = Δ / 2 := by field_simp [hM_max_pos.ne']
            _ < Δ := half_lt_self hΔ_pos
        exact absurd (hΔ_le.trans_lt hlt) (lt_irrefl Δ)
    let B (i : Fin q) (δ : ℝ) : Matrix (Fin (m i)) (Fin (m i)) ℝ :=
      Matrix.of fun d k ↦
        if (k : ℕ) ≤ d then
          (-1 : ℝ) ^ (k : ℕ) * ((d : ℕ).choose (k : ℕ) : ℝ) /
            (((d : ℕ).factorial : ℝ) * δ ^ (d : ℕ))
        else 0
    let T (δ : ℝ) : Matrix (Fin n) (Fin n) ℝ := sigmaBlockDiag m hsum (fun i ↦ B i δ)
    let E (δ : ℝ) (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun r j ↦ Real.exp (μ δ r * t j)
    let D (δ : ℝ) (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun r j ↦
        let p := e.symm r
        c p.1 * (((1 - Real.exp (-δ * t j)) / δ) ^ (p.2 : ℕ) / ((p.2 : ℕ).factorial : ℝ)) *
          Real.exp (lam p.1 * t j)
    have hD_e (δ : ℝ) (t : Fin n → ℝ) (i : Fin q) (d : Fin (m i)) (j : Fin n) :
        D δ t (e ⟨i, d⟩) j =
          c i * (((1 - Real.exp (-δ * t j)) / δ) ^ (d : ℕ) / ((d : ℕ).factorial : ℝ)) *
            Real.exp (lam i * t j) := by
      dsimp only [D]; rw [Matrix.of_apply, e.symm_apply_apply]
    have hD_fac (δ : ℝ) (hδ : δ ≠ 0) (t : Fin n → ℝ) :
        D δ t = Matrix.of fun r j ↦ c (e.symm r).1 * (T δ * E δ t) r j := by
      ext r j
      obtain ⟨⟨i, d⟩, rfl⟩ := e.surjective r
      rw [hD_e, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.mul_apply, ← Equiv.sum_comp e,
        Fintype.sum_sigma]
      have hblock :
          (∑ a : Fin q, ∑ l : Fin (m a), T δ (e ⟨i, d⟩) (e ⟨a, l⟩) * E δ t (e ⟨a, l⟩) j) =
            ∑ l : Fin (m i), B i δ d l * Real.exp (μ δ (e ⟨i, l⟩) * t j) := by
        simp only [T, e, Equiv.trans_apply, finCongr_apply]
        rw [Finset.sum_eq_single i
          (fun a _ ha ↦ Finset.sum_eq_zero fun l _ ↦ by
            rw [sigmaBlockDiag_apply_ne m hsum _ (Ne.symm ha), zero_mul])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [sigmaBlockDiag_apply_same]; rfl
      rw [hblock]
      have hite (l : Fin (m i)) :
          B i δ d l * Real.exp (μ δ (e ⟨i, l⟩) * t j) =
            if (l : ℕ) ≤ d then
              ((-1 : ℝ) ^ (l : ℕ) * ((d : ℕ).choose (l : ℕ) : ℝ) /
                (((d : ℕ).factorial : ℝ) * δ ^ (d : ℕ))) *
                Real.exp ((lam i - (l : ℝ) * δ) * t j)
            else 0 := by simp only [B, Matrix.of_apply, hμ_e]; split_ifs <;> simp
      have hfilter :
          (∑ l : Fin (m i), B i δ d l * Real.exp (μ δ (e ⟨i, l⟩) * t j)) =
            ∑ u ∈ Finset.range ((d : ℕ) + 1),
              ((-1 : ℝ) ^ u * ((d : ℕ).choose u : ℝ) /
                (((d : ℕ).factorial : ℝ) * δ ^ (d : ℕ))) *
                Real.exp ((lam i - (u : ℝ) * δ) * t j) := by
        simp_rw [hite, ← Finset.sum_filter]
        exact Finset.sum_bij (fun l _ ↦ (l : ℕ))
          (fun l hl ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hl).2))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun u hu ↦ ⟨⟨u, lt_of_lt_of_le (Finset.mem_range.mp hu) d.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hfilter, finiteDiff_binom (lam i) δ (t j) hδ (d : ℕ)]; ring
    have hT_det (δ : ℝ) (hδ : 0 < δ) :
        |(T δ).det| =
          (∏ i : Fin q, ∏ d : Fin (m i), (((d : ℕ).factorial : ℝ) * δ ^ (d : ℕ)))⁻¹ := by
      have htrans : (T δ)ᵀ = sigmaBlockDiag m hsum (fun i ↦ (B i δ)ᵀ) := by
        ext a b
        obtain ⟨⟨i₁, d₁⟩, rfl⟩ := e.surjective a
        obtain ⟨⟨i₂, d₂⟩, rfl⟩ := e.surjective b
        simp only [T, e, Equiv.trans_apply, finCongr_apply, Matrix.transpose_apply]
        by_cases hi : i₁ = i₂
        · subst hi
          rw [sigmaBlockDiag_apply_same, sigmaBlockDiag_apply_same, Matrix.transpose_apply]
        · rw [sigmaBlockDiag_apply_ne m hsum _ (Ne.symm hi), sigmaBlockDiag_apply_ne m hsum _ hi]
      have htri : (T δ)ᵀ.IsUpperTriangular := by
        rw [htrans]
        exact isUpperTriangular_sigmaBlockDiag m hsum fun i a b hab ↦ by
          simp only [Matrix.transpose_apply, B, Matrix.of_apply]
          exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hab)
      rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri,
        (Fintype.prod_equiv e (fun p ↦ (T δ)ᵀ (e p) (e p)) (fun r ↦ (T δ)ᵀ r r)
          (fun _ ↦ rfl)).symm, Fintype.prod_sigma]
      have hdiag2 : (∏ i : Fin q, ∏ d : Fin (m i), (T δ)ᵀ (e ⟨i, d⟩) (e ⟨i, d⟩)) =
          ∏ i : Fin q, ∏ d : Fin (m i),
            (-1 : ℝ) ^ (d : ℕ) / (((d : ℕ).factorial : ℝ) * δ ^ (d : ℕ)) :=
        Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun d _ ↦ by
          simp only [T, e, Equiv.trans_apply, finCongr_apply, Matrix.transpose_apply]
          rw [sigmaBlockDiag_apply_same]; simp [B, Nat.choose_self]
      rw [hdiag2, Finset.abs_prod]
      simp_rw [Finset.abs_prod, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        one_div, Finset.prod_inv_distrib]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun d _ ↦
        abs_of_pos (by positivity)
    have hc_prod : |∏ r : Fin n, c (e.symm r).1| = ∏ i : Fin q, |c i| ^ m i := by
      rw [Fintype.prod_equiv e.symm (fun r ↦ c (e.symm r).1) (fun p ↦ c p.1) (fun _ ↦ rfl),
        Fintype.prod_sigma, Finset.prod_congr rfl (fun i _ ↦ Finset.prod_const (c i)),
        Finset.abs_prod]
      simp_rw [Finset.card_fin, abs_pow]
    have hsimplex_meas : MeasurableSet simplex := by
      have h1 : IsOpen {t : Fin n → ℝ | ∀ i, 0 < t i} := by
        rw [show {t : Fin n → ℝ | ∀ i, 0 < t i} = ⋂ i : Fin n, (fun t ↦ t i) ⁻¹' Set.Ioi 0 by
          ext; simp]
        exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
      have h2 : IsOpen {t : Fin n → ℝ | StrictMono t} := by
        rw [show {t : Fin n → ℝ | StrictMono t} =
            ⋂ p : {p : Fin n × Fin n // p.1 < p.2},
              (fun t ↦ t p.1.2 - t p.1.1) ⁻¹' Set.Ioi 0 by ext t; simp [StrictMono, sub_pos]]
        exact isOpen_iInter_of_finite fun p ↦ isOpen_Ioi.preimage
          ((continuous_apply p.1.2).sub (continuous_apply p.1.1))
      exact (h1.inter h2).measurableSet
    have hD_int (k : ℕ) :
        (∫ t in simplex, |(D (ε k) t).det|) =
          (∏ i : Fin q, |c i| ^ m i / ∏ d : Fin (m i), |lam i - (d : ℝ) * ε k|) *
            (∏ i : Fin q, (∏ d₁ : Fin (m i), ∏ d₂ ∈ Finset.Ioi d₁,
              |2 * lam i - ((d₁ : ℝ) + (d₂ : ℝ)) * ε k|)⁻¹) *
            (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ∏ d₁ : Fin (m i), ∏ d₂ : Fin (m j),
              |lam i - (d₁ : ℝ) * ε k - (lam j - (d₂ : ℝ) * ε k)| /
                |lam i - (d₁ : ℝ) * ε k + (lam j - (d₂ : ℝ) * ε k)|) := by
      let δ := ε k
      have hδ_pos := hε_pos k
      let σ : Equiv.Perm (Fin n) := Tuple.sort (μ δ)
      let ν : Fin n → ℝ := μ δ ∘ σ
      have hν_mono : StrictMono ν :=
        (Tuple.monotone_sort (μ δ)).strictMono_of_injective
          ((hμ_inj δ hδ_pos (hε_lt k)).comp σ.injective)
      have hν_neg : ∀ r, ν r < 0 := fun r ↦ hμ_neg δ hδ_pos (σ r)
      have hdet_eq (t : Fin n → ℝ) (ht : t ∈ simplex) :
          |(D δ t).det| = (∏ i : Fin q, |c i| ^ m i) * |(T δ).det| *
            (Matrix.of fun i j ↦ Real.exp (ν i * t j)).det := by
        rw [hD_fac δ hδ_pos.ne' t, Matrix.det_mul_column, Matrix.det_mul, abs_mul, abs_mul,
          hc_prod, ← mul_assoc]
        congr 1
        have hperm : (Matrix.of fun i j ↦ Real.exp (ν i * t j)).det =
            (Equiv.Perm.sign σ : ℝ) * (E δ t).det := Matrix.det_permute σ (E δ t)
        have hpos : 0 < (Matrix.of fun i j ↦ Real.exp (ν i * t j)).det :=
          det_exp_mul_pos_of_strictMono hν_mono ht.2
        rw [← abs_of_pos hpos, hperm, abs_mul, abs_units_intCast, one_mul]
      rw [MeasureTheory.setIntegral_congr_fun hsimplex_meas hdet_eq,
        MeasureTheory.integral_const_mul, integral_simplex_det_exp_mul hν_mono hν_neg]
      have hI_nonneg :
          0 ≤ ((-1 : ℝ) ^ n / ∏ i : Fin n, ν i) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (ν j - ν i) / -(ν i + ν j) := by
        rw [← integral_simplex_det_exp_mul hν_mono hν_neg]
        exact MeasureTheory.setIntegral_nonneg hsimplex_meas fun t ht ↦
          (det_exp_mul_pos_of_strictMono hν_mono ht.2).le
      rw [← abs_of_nonneg hI_nonneg, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow]
      have hν_prod : |∏ i : Fin n, ν i| =
          ∏ i : Fin q, ∏ d : Fin (m i), |lam i - (d : ℝ) * δ| := by
        rw [Fintype.prod_equiv σ ν (μ δ) (fun _ ↦ rfl),
          Fintype.prod_equiv e.symm (μ δ) (fun p ↦ lam p.1 - (p.2 : ℝ) * δ) (fun _ ↦ rfl),
          Fintype.prod_sigma, Finset.abs_prod]
        simp_rw [Finset.abs_prod]
      have hpair_abs :
          |∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (ν j - ν i) / -(ν i + ν j)| =
            (∏ i : Fin q, ∏ d₁ : Fin (m i), ∏ d₂ ∈ Finset.Ioi d₁,
              (((d₂ : ℝ) - (d₁ : ℝ)) * δ) / |2 * lam i - ((d₁ : ℝ) + (d₂ : ℝ)) * δ|) *
            (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ∏ d₁ : Fin (m i), ∏ d₂ : Fin (m j),
              |lam i - (d₁ : ℝ) * δ - (lam j - (d₂ : ℝ) * δ)| /
                |lam i - (d₁ : ℝ) * δ + (lam j - (d₂ : ℝ) * δ)|) := by
        have hperm_prod := Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod σ
          (f := fun a b ↦ (μ δ b - μ δ a) / -(μ δ a + μ δ b)) (fun a b ↦ by ring)
        change |∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (μ δ (σ j) - μ δ (σ i)) /
          -(μ δ (σ i) + μ δ (σ j))| = _
        rw [hperm_prod, abs_mul, abs_units_intCast, one_mul, Finset.abs_prod]
        simp_rw [Finset.abs_prod, abs_div, abs_neg]
        let g : (Σ i, Fin (m i)) → (Σ i, Fin (m i)) → ℝ := fun p₁ p₂ ↦
          |(lam p₂.1 - (p₂.2 : ℝ) * δ) - (lam p₁.1 - (p₁.2 : ℝ) * δ)| /
            |(lam p₁.1 - (p₁.2 : ℝ) * δ) + (lam p₂.1 - (p₂.2 : ℝ) * δ)|
        have hre := prod_Ioi_sigma_eq m e
          (g := g) (fun x y ↦ by dsimp only [g]; rw [abs_sub_comm, add_comm])
          (fun _ _ ↦ by positivity)
        change (∏ r : Fin n, ∏ s ∈ Finset.Ioi r, g (e.symm r) (e.symm s)) = _ at hre
        rw [hre]; congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun d₁ _ ↦
            Finset.prod_congr rfl fun d₂ hd₂ ↦ ?_
          have hlt : (d₁ : ℝ) < (d₂ : ℝ) := by exact_mod_cast Finset.mem_Ioi.mp hd₂
          dsimp only [g]
          rw [show (lam i - (d₂ : ℝ) * δ) - (lam i - (d₁ : ℝ) * δ) =
              -(((d₂ : ℝ) - (d₁ : ℝ)) * δ) by ring,
            abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hlt), abs_of_pos hδ_pos,
            show (lam i - (d₁ : ℝ) * δ) + (lam i - (d₂ : ℝ) * δ) =
              2 * lam i - ((d₁ : ℝ) + (d₂ : ℝ)) * δ by ring]
        · exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
            Finset.prod_congr rfl fun d₁ _ ↦ Finset.prod_congr rfl fun d₂ _ ↦ by
              dsimp only [g]; rw [abs_sub_comm]
      rw [hT_det δ hδ_pos, hν_prod, hpair_abs]
      simp_rw [Finset.prod_div_distrib, prod_Ioi_sub_mul, Finset.prod_inv_distrib]
      have hfac_ne :
          (∏ i : Fin q, ∏ d : Fin (m i), (((d : ℕ).factorial : ℝ) * δ ^ (d : ℕ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun d _ ↦
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (pow_ne_zero _ hδ_pos.ne')
      field_simp [hfac_ne]; dsimp only [δ]
    let bound (t : Fin n → ℝ) : ℝ :=
      ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n,
        |c (e.symm (σ j)).1| *
          (t j ^ ((e.symm (σ j)).2 : ℕ) / (((e.symm (σ j)).2 : ℕ).factorial : ℝ)) *
          Real.exp (lam (e.symm (σ j)).1 * t j)
    have hbound_int : Integrable bound (volume.restrict simplex) := by
      let posOrth : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)
      have hpos_int : Integrable bound (volume.restrict posOrth) := by
        rw [volume_pi, Measure.restrict_pi_pi]
        refine MeasureTheory.integrable_finsetSum Finset.univ fun σ _ ↦
          MeasureTheory.Integrable.fintype_prod
            (f := fun j x ↦ |c (e.symm (σ j)).1| *
              (x ^ ((e.symm (σ j)).2 : ℕ) / (((e.symm (σ j)).2 : ℕ).factorial : ℝ)) *
              Real.exp (lam (e.symm (σ j)).1 * x)) fun j ↦
          MeasureTheory.IntegrableOn.congr_fun
            ((integrableOn_pow_mul_exp_Ioi (hneg (e.symm (σ j)).1)
              ((e.symm (σ j)).2 : ℕ)).const_mul
              (|c (e.symm (σ j)).1| / (((e.symm (σ j)).2 : ℕ).factorial : ℝ)))
            (fun x _ ↦ by ring) measurableSet_Ioi
      have hsub : simplex ⊆ posOrth := by rintro t ⟨ht, _⟩ i _; exact ht i
      exact hpos_int.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hbound_le (k : ℕ) : ∀ᵐ t ∂(volume.restrict simplex), ‖|(D (ε k) t).det|‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem hsimplex_meas] with t ht
      dsimp only [simplex] at ht
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, D, Matrix.of_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
      rw [abs_mul, abs_units_intCast, one_mul, Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
      have hq := one_sub_exp_div_nonneg_le (hε_pos k) (ht.1 j)
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_of_nonneg hq.1,
        abs_of_pos (a := (((e.symm (σ j)).2 : ℕ).factorial : ℝ)) (by positivity),
        abs_of_pos (a := Real.exp (lam (e.symm (σ j)).1 * t j)) (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hq.1 hq.2 _) (by positivity))
        (abs_nonneg _)) (Real.exp_pos _).le
    have hmeas_D (k : ℕ) :
        AEStronglyMeasurable (fun t : Fin n → ℝ ↦ |(D (ε k) t).det|)
          (volume.restrict simplex) := by
      refine Continuous.aestronglyMeasurable (Continuous.abs ?_)
      rw [show (fun t : Fin n → ℝ ↦ (D (ε k) t).det) = fun t ↦ ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, D (ε k) t (σ j) j by
        ext t; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
      refine continuous_finsetSum _ fun σ _ ↦
        continuous_const.mul (continuous_finsetProd _ fun j _ ↦ ?_)
      simp only [D, Matrix.of_apply]
      have hdiv : Continuous (fun x : ℝ ↦ (1 - Real.exp (-ε k * x)) / ε k) :=
        (continuous_const.sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div_const _
      exact ((continuous_const.mul ((hdiv.pow _).div_const _)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).comp (continuous_apply j)
    have hlim_pt : ∀ᵐ t ∂(volume.restrict simplex),
        Tendsto (fun k : ℕ ↦ |(D (ε k) t).det|) atTop (nhds |(M t).det|) := by
      refine Eventually.of_forall fun t ↦ ?_
      rw [hM_abs t]; refine Tendsto.abs ?_
      simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      refine tendsto_finsetSum _ fun σ _ ↦ Tendsto.const_mul _ (tendsto_finsetProd _ fun j _ ↦ ?_)
      obtain ⟨⟨i, d⟩, hσj⟩ := e.surjective (σ j)
      rw [← hσj, hM_rev_entry]
      simp_rw [hD_e]
      exact (tendsto_const_nhds.mul
        (((tendsto_one_sub_exp_div (t j)).comp hε_tendsto).pow _ |>.div_const _)).mul
        tendsto_const_nhds
    have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence bound hmeas_D hbound_int
      hbound_le hlim_pt
    have hlim_rhs :
        Tendsto (fun k : ℕ ↦
          (∏ i : Fin q, |c i| ^ m i / ∏ d : Fin (m i), |lam i - (d : ℝ) * ε k|) *
            (∏ i : Fin q, (∏ d₁ : Fin (m i), ∏ d₂ ∈ Finset.Ioi d₁,
              |2 * lam i - ((d₁ : ℝ) + (d₂ : ℝ)) * ε k|)⁻¹) *
            (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ∏ d₁ : Fin (m i), ∏ d₂ : Fin (m j),
              |lam i - (d₁ : ℝ) * ε k - (lam j - (d₂ : ℝ) * ε k)| /
                |lam i - (d₁ : ℝ) * ε k + (lam j - (d₂ : ℝ) * ε k)|))
          atTop
          (nhds (|∏ i : Fin q, ∏ j ∈ Finset.Ioi i,
              ((lam i - lam j) / (lam i + lam j)) ^ (m i * m j)| *
            |∏ i : Fin q, (c i / lam i) ^ m i / (2 * lam i) ^ (m i * (m i - 1) / 2)|)) := by
      have h1 : Tendsto (fun k : ℕ ↦
            ∏ i : Fin q, |c i| ^ m i / ∏ d : Fin (m i), |lam i - (d : ℝ) * ε k|)
          atTop (nhds (∏ i : Fin q, |c i| ^ m i / |lam i| ^ m i)) := by
        refine tendsto_finsetProd _ fun i _ ↦
          tendsto_const_nhds.div ?_ (pow_ne_zero _ (abs_ne_zero.mpr (hneg i).ne))
        rw [show |lam i| ^ m i = ∏ _d : Fin (m i), |lam i| by simp]
        exact tendsto_finsetProd _ fun _ _ ↦ by
          simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hε0)).abs
      have h2 : Tendsto (fun k : ℕ ↦
            ∏ i : Fin q, (∏ d₁ : Fin (m i), ∏ d₂ ∈ Finset.Ioi d₁,
              |2 * lam i - ((d₁ : ℝ) + (d₂ : ℝ)) * ε k|)⁻¹)
          atTop (nhds (∏ i : Fin q, (|2 * lam i| ^ (m i * (m i - 1) / 2))⁻¹)) := by
        refine tendsto_finsetProd _ fun i _ ↦
          Tendsto.inv₀ ?_ (pow_ne_zero _ (abs_ne_zero.mpr (mul_ne_zero two_ne_zero (hneg i).ne)))
        rw [show |2 * lam i| ^ (m i * (m i - 1) / 2) =
            ∏ d₁ : Fin (m i), ∏ _d₂ ∈ Finset.Ioi d₁, |2 * lam i| by
          simp_rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]]
        exact tendsto_finsetProd _ fun d₁ _ ↦ tendsto_finsetProd _ fun d₂ _ ↦ by
          simpa using ((tendsto_const_nhds (x := 2 * lam i)).sub
            ((tendsto_const_nhds (x := (d₁ : ℝ) + (d₂ : ℝ))).mul hε0)).abs
      have h3 : Tendsto (fun k : ℕ ↦
            ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, ∏ d₁ : Fin (m i), ∏ d₂ : Fin (m j),
              |lam i - (d₁ : ℝ) * ε k - (lam j - (d₂ : ℝ) * ε k)| /
                |lam i - (d₁ : ℝ) * ε k + (lam j - (d₂ : ℝ) * ε k)|)
          atTop (nhds (∏ i : Fin q, ∏ j ∈ Finset.Ioi i,
            (|lam i - lam j| / |lam i + lam j|) ^ (m i * m j))) := by
        refine tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun j _ ↦ ?_
        rw [show (|lam i - lam j| / |lam i + lam j|) ^ (m i * m j) =
            ∏ _d₁ : Fin (m i), ∏ _d₂ : Fin (m j), |lam i - lam j| / |lam i + lam j| by
          simp [div_pow, ← pow_mul, mul_comm]]
        refine tendsto_finsetProd _ fun d₁ _ ↦ tendsto_finsetProd _ fun d₂ _ ↦ ?_
        let hL (u : Fin q) (d : Fin (m u)) :=
          (tendsto_const_nhds (x := lam u)).sub ((tendsto_const_nhds (x := (d : ℝ))).mul hε0)
        rw [show |lam i - lam j| / |lam i + lam j| =
            |lam i - (d₁ : ℝ) * 0 - (lam j - (d₂ : ℝ) * 0)| /
              |lam i - (d₁ : ℝ) * 0 + (lam j - (d₂ : ℝ) * 0)| by simp]
        exact ((hL i d₁).sub (hL j d₂)).abs.div ((hL i d₁).add (hL j d₂)).abs
          (by simpa using abs_ne_zero.mpr (add_neg (hneg i) (hneg j)).ne)
      have hlim_eq :
          (∏ i : Fin q, |c i| ^ m i / |lam i| ^ m i) *
              (∏ i : Fin q, (|2 * lam i| ^ (m i * (m i - 1) / 2))⁻¹) *
              (∏ i : Fin q, ∏ j ∈ Finset.Ioi i,
                (|lam i - lam j| / |lam i + lam j|) ^ (m i * m j)) =
            |∏ i : Fin q, ∏ j ∈ Finset.Ioi i,
                ((lam i - lam j) / (lam i + lam j)) ^ (m i * m j)| *
              |∏ i : Fin q, (c i / lam i) ^ m i / (2 * lam i) ^ (m i * (m i - 1) / 2)| := by
        rw [Finset.abs_prod, Finset.abs_prod]
        simp_rw [Finset.abs_prod, abs_div, abs_pow, abs_div]
        rw [mul_comm _ (∏ i : Fin q, ∏ j ∈ Finset.Ioi i, _)]
        congr 1; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [div_pow]; exact (div_eq_mul_inv _ _).symm
      rw [← hlim_eq]; exact (h1.mul h2).mul h3
    simp_rw [hD_int] at hDCT; exact tendsto_nhds_unique hDCT hlim_rhs
  · rw [Function.not_injective_iff] at hlam
    obtain ⟨i₁, i₂, hlam_eq, hne⟩ := hlam
    let r₁ : Fin n := e ⟨i₁, ⟨m i₁ - 1, Nat.sub_lt (hm i₁) Nat.one_pos⟩⟩
    let r₂ : Fin n := e ⟨i₂, ⟨m i₂ - 1, Nat.sub_lt (hm i₂) Nat.one_pos⟩⟩
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hne (congrArg Sigma.fst (e.injective h))
    have hdet0 (t : Fin n → ℝ) : (M t).det = 0 := by
      have hrow : (M t) r₂ = (c i₂ / c i₁) • (M t) r₁ := by
        ext j
        simp only [M, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, r₁, r₂,
          e, Equiv.trans_apply, finCongr_apply]
        simp_rw [exp_smul_jordanNormalMatrix_mulVec_jordanLastBasisVec, hlam_eq, Nat.sub_self,
          pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
        field_simp [hc i₁]
      have hup : (M t).updateRow r₂ ((c i₂ / c i₁) • (M t) r₁) = M t := by
        rw [← hrow, Matrix.updateRow_eq_self]
      rw [← hup, Matrix.det_updateRow_smul, Matrix.det_zero_of_row_eq hr_ne
        (by rw [Matrix.updateRow_self, Matrix.updateRow_ne hr_ne]), mul_zero]
    simp_rw [hdet0, abs_zero, integral_zero]
    have hzero_pair :
        (∏ i : Fin q, ∏ j ∈ Finset.Ioi i,
          ((lam i - lam j) / (lam i + lam j)) ^ (m i * m j)) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Finset.prod_eq_zero (Finset.mem_univ i₁) (Finset.prod_eq_zero
          (Finset.mem_Ioi.mpr hlt) (by rw [hlam_eq, sub_self, zero_div,
            zero_pow (mul_pos (hm i₁) (hm i₂)).ne']))
      · exact Finset.prod_eq_zero (Finset.mem_univ i₂) (Finset.prod_eq_zero
          (Finset.mem_Ioi.mpr hlt) (by rw [hlam_eq, sub_self, zero_div,
            zero_pow (mul_pos (hm i₂) (hm i₁)).ne']))
    rw [hzero_pair, abs_zero, zero_mul]

end JordanSimplexIntegral

section NonVacuity

private example : NormedSpace.exp ((1 : ℝ) • upperJordanBlock 2 (0 : ℝ)) 0 1 = 1 := by
  rw [exp_smul_upperJordanBlock_apply]; norm_num

private example :
    ∫ t in {t : Fin 1 → ℝ | (∀ i, 0 < t i) ∧ StrictMono t},
        |(Matrix.of fun r j ↦
          (NormedSpace.exp (t j • jordanNormalMatrix ![1] ![-1] (by simp)) *ᵥ
            jordanLastBasisVec ![1] (fun i ↦ by fin_cases i; norm_num)
              (by simp) ![1]) r).det| = 1 := by
  rw [integral_simplex_abs_det_exp_smul_jordanNormalMatrix]
  · simp
  · intro i; fin_cases i; norm_num

end NonVacuity

end Matrix
