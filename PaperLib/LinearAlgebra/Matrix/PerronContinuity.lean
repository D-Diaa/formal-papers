/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Continuity, Monotonicity, and Similarity Invariance of the Real Perron Root

This module establishes the fundamental analytic and order-theoretic properties of the real Perron
root `Matrix.perronRoot` for real square matrices on a finite index type, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Entrywise monotonicity and diagonal lower bounds**:
   for entrywise nonnegative real matrices `0 ≤ A ≤ B`, `perronRoot A ≤ perronRoot B`
   (`Matrix.perronRoot_mono`), and every diagonal entry bounds the Perron root from below
   (`Matrix.le_perronRoot_of_nonneg_diag`).
2. **Similarity invariance, diagonal domination, and eigenvalue domination**:
   conjugation by an invertible matrix preserves `perronRoot` (`Matrix.perronRoot_conj`,
   `Matrix.perronRoot_conj_diagonal`); left multiplication by a nonnegative bounded diagonal matrix
   obeys `perronRoot (diagonal d * A) ≤ C * perronRoot A` (`Matrix.perronRoot_mul_diagonal_le`);
   and every real eigenvalue satisfies `|r| ≤ perronRoot A`
   (`Matrix.abs_le_perronRoot_of_mulVec_eq_smul`, `Matrix.le_perronRoot_of_mulVec_eq_smul`).
3. **Continuity on nonnegative matrices**:
   `Matrix.continuousOn_perronRoot_nonneg` proves that `perronRoot` is continuous on the closed
   cone `{A : Matrix ι ι ℝ | ∀ i j, 0 ≤ A i j}`, combining upper semicontinuity from Gelfand's
   formula with lower semicontinuity from the Perron–Frobenius eigenvector and the Collatz–Wielandt
   bound (`Matrix.exists_mulVec_eq_smul_of_nonneg` and
   `Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec`).

## Main results

* `Matrix.perronRoot_mono`: entrywise monotonicity of `perronRoot` on nonnegative matrices.
* `Matrix.le_perronRoot_of_nonneg_diag`: diagonal lower bound `A i i ≤ perronRoot A`.
* `Matrix.perronRoot_conj`, `Matrix.perronRoot_conj_diagonal`: similarity invariance.
* `Matrix.abs_le_perronRoot_of_mulVec_eq_smul`, `Matrix.le_perronRoot_of_mulVec_eq_smul`:
  real eigenvalue domination by `perronRoot`.
* `Matrix.perronRoot_mul_diagonal_le`: diagonal domination
  `perronRoot (diagonal d * A) ≤ C * perronRoot A`.
* `Matrix.continuousOn_perronRoot_nonneg`: continuity of `perronRoot` on nonnegative matrices.
* `Matrix.perronRoot_fin_two_diag_conj_witness`, `Matrix.perronRoot_fin_two_mono_witness`:
  concrete `2 × 2` witnesses.

## References

* O. Perron, *Zur Theorie der Matrices*, Math. Ann. **64** (1907), 248–263,
  `doi:10.1007/bf01449896`.
* H. Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. **52** (1950), 642–648,
  `doi:10.1007/bf02230720`.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in
  Applied Mathematics **9**, SIAM, 1994, `doi:10.1137/1.9781611971262`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, `ISBN 978-0-521-54823-6`.
* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981,
  `doi:10.1007/0-387-32792-4`.

## Tags

Perron root, spectral radius, nonnegative matrix, continuity, similarity invariance
-/

public section

open Filter Topology
open scoped Matrix NNReal

namespace Matrix

variable {ι : Type*} [Fintype ι]

private theorem map_ofReal_pow_eq [DecidableEq ι] (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal :=
  (Matrix.map_pow A Complex.ofRealHom k).symm

private theorem perronRoot_eq_zero_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) :
    perronRoot A = 0 := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius]
  have h0 : A.map Complex.ofReal = 0 := Subsingleton.elim _ _
  simp [h0, gelfandRadius_zero]

private theorem pow_entry_le_of_nonneg [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (k : ℕ) (i j : ι) :
    (A ^ k) i j ≤ (B ^ k) i j := by
  have hB : ∀ a b, 0 ≤ B a b := fun a b ↦ (hA a b).trans (hAB a b)
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    exact mul_le_mul (ih i l) (hAB l j) (hA l j) (pow_apply_nonneg hB k i l)

private theorem linfty_opNorm_map_ofReal_of_nonneg [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : ∀ i j, 0 ≤ A i j) :
    let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    ‖A.map Complex.ofReal‖ =
      ((Finset.univ.sup fun i : ι ↦ ∑ j : ι, (⟨A i j, hA i j⟩ : ℝ≥0) : ℝ≥0) : ℝ) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  dsimp only
  rw [Matrix.linfty_opNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext
  change ‖(A i j : ℂ)‖ = A i j
  rw [Complex.norm_real, Real.norm_of_nonneg (hA i j)]

/-- **Entrywise monotonicity of the Perron root**: if `0 ≤ A ≤ B` entrywise on a finite index
type, then `perronRoot A ≤ perronRoot B`. -/
theorem perronRoot_mono {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) : perronRoot A ≤ perronRoot B := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA i j).trans (hAB i j)
  refine gelfandRadius_le_of_norm_pow_le 1 fun k ↦ ?_
  rw [one_mul, map_ofReal_pow_eq, map_ofReal_pow_eq,
    linfty_opNorm_map_ofReal_of_nonneg _ (pow_apply_nonneg hA k),
    linfty_opNorm_map_ofReal_of_nonneg _ (pow_apply_nonneg hB k), NNReal.coe_le_coe]
  refine Finset.sup_mono_fun fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact NNReal.coe_le_coe.mp (pow_entry_le_of_nonneg hA hAB k i j)

/-- Every diagonal entry of an entrywise nonnegative real matrix is bounded above by its Perron
root. -/
theorem le_perronRoot_of_nonneg_diag {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (i : ι) :
    A i i ≤ perronRoot A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius]
  have hpow : ∀ k : ℕ, A i i ^ k ≤ (A ^ k) i i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      calc A i i ^ k * A i i
          ≤ (A ^ k) i i * A i i := mul_le_mul_of_nonneg_right ih (hA i i)
        _ ≤ ∑ l : ι, (A ^ k) i l * A l i :=
            Finset.single_le_sum (fun l _ ↦ mul_nonneg (pow_apply_nonneg hA k i l) (hA l i))
              (Finset.mem_univ i)
  have hnorm (k : ℕ) : A i i ^ k ≤ ‖(A.map Complex.ofReal) ^ k‖ := by
    rw [map_ofReal_pow_eq, linfty_opNorm_map_ofReal_of_nonneg _ (pow_apply_nonneg hA k)]
    have h1 : A i i ^ k ≤ ∑ j : ι, (A ^ k) i j := (hpow k).trans
      (Finset.single_le_sum (fun j _ ↦ pow_apply_nonneg hA k i j) (Finset.mem_univ i))
    have h2 : ∑ j : ι, (A ^ k) i j =
        ((∑ j : ι, (⟨(A ^ k) i j, pow_apply_nonneg hA k i j⟩ : ℝ≥0) : ℝ≥0) : ℝ) :=
      (NNReal.coe_sum Finset.univ
        (fun j : ι ↦ (⟨(A ^ k) i j, pow_apply_nonneg hA k i j⟩ : ℝ≥0))).symm
    rw [h2] at h1
    exact h1.trans (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun x : ι ↦
      ∑ j : ι, (⟨(A ^ k) x j, pow_apply_nonneg hA k x j⟩ : ℝ≥0)) (Finset.mem_univ i)))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_gelfandRadius (A.map Complex.ofReal)) ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hkn : (0 : ℝ) ≤ (k : ℝ)⁻¹ := by positivity
  calc A i i = (A i i ^ k) ^ (k : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast (hA i i) hk).symm
    _ ≤ ‖(A.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg (hA i i) k) (hnorm k) hkn

private theorem perronRoot_conj_le [DecidableEq ι] (A : Matrix ι ι ℝ) {P Q : Matrix ι ι ℝ}
    (hPQ : P * Q = 1) : perronRoot (Q * A * P) ≤ perronRoot A := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  -- Step 1: Express positive powers of `Q * A * P` as `Q * A ^ k * P`.
  have hpow : ∀ k : ℕ, 1 ≤ k → (Q * A * P) ^ k = Q * A ^ k * P := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih (by omega), pow_succ]
      calc Q * A ^ (m + 1) * P * (Q * A * P)
          = Q * A ^ (m + 1) * (P * Q) * A * P := by simp only [Matrix.mul_assoc]
        _ = Q * A ^ (m + 1) * A * P := by rw [hPQ, Matrix.mul_one]
        _ = Q * (A ^ (m + 1) * A) * P := by simp only [Matrix.mul_assoc]
  -- Step 2: Bound `‖((Q * A * P).map Complex.ofReal) ^ k‖` by `C * ‖(A.map Complex.ofReal) ^ k‖`.
  set C : ℝ := ‖Q.map Complex.ofReal‖ * ‖P.map Complex.ofReal‖ + 1
  have hC_pos : 0 < C := by positivity
  have hle : ∀ k : ℕ, 1 ≤ k →
      ‖((Q * A * P).map Complex.ofReal) ^ k‖ ≤ C * ‖(A.map Complex.ofReal) ^ k‖ := fun k hk ↦ by
    rw [map_ofReal_pow_eq, hpow k hk]
    have hmap : (Q * A ^ k * P).map Complex.ofReal =
        Q.map Complex.ofReal * (A ^ k).map Complex.ofReal * P.map Complex.ofReal := by
      change (Q * A ^ k * P).map Complex.ofRealHom =
        Q.map Complex.ofRealHom * (A ^ k).map Complex.ofRealHom * P.map Complex.ofRealHom
      rw [Matrix.map_mul, Matrix.map_mul]
    rw [hmap, ← map_ofReal_pow_eq]
    calc ‖Q.map Complex.ofReal * (A.map Complex.ofReal) ^ k * P.map Complex.ofReal‖
        ≤ ‖Q.map Complex.ofReal * (A.map Complex.ofReal) ^ k‖ * ‖P.map Complex.ofReal‖ :=
          norm_mul_le _ _
      _ ≤ ‖Q.map Complex.ofReal‖ * ‖(A.map Complex.ofReal) ^ k‖ * ‖P.map Complex.ofReal‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = (‖Q.map Complex.ofReal‖ * ‖P.map Complex.ofReal‖) * ‖(A.map Complex.ofReal) ^ k‖ := by
          ring
      _ ≤ C * ‖(A.map Complex.ofReal) ^ k‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  -- Step 3: Take `k`-th roots and pass to the Gelfand limit as `k → ∞`.
  have hlim_rhs : Tendsto
      (fun k : ℕ ↦ (C * ‖(A.map Complex.ofReal) ^ k‖) ^ (k : ℝ)⁻¹)
      atTop (𝓝 (1 * gelfandRadius (A.map Complex.ofReal))) := by
    have h1 : Tendsto (fun k : ℕ ↦ C ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hcont : ContinuousAt (fun x : ℝ ↦ C ^ x) 0 := Real.continuousAt_const_rpow hC_pos.ne'
      have hcomp : Tendsto (fun k : ℕ ↦ C ^ (k : ℝ)⁻¹) atTop (𝓝 (C ^ (0 : ℝ))) :=
        hcont.tendsto.comp h0
      simpa [Real.rpow_zero] using hcomp
    have h2 := tendsto_gelfandRadius (A.map Complex.ofReal)
    refine (h1.mul h2).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    rw [Real.mul_rpow hC_pos.le (norm_nonneg _)]
  rw [one_mul] at hlim_rhs
  refine le_of_tendsto_of_tendsto (tendsto_gelfandRadius ((Q * A * P).map Complex.ofReal))
    hlim_rhs ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact Real.rpow_le_rpow (norm_nonneg _) (hle k hk) (by positivity)

/-- **Similarity invariance of the Perron root**: conjugating a real square matrix by an invertible
matrix preserves `perronRoot`. -/
theorem perronRoot_conj [DecidableEq ι] (A : Matrix ι ι ℝ) {P Q : Matrix ι ι ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) : perronRoot (Q * A * P) = perronRoot A := by
  refine le_antisymm (perronRoot_conj_le A hPQ) ?_
  have h := perronRoot_conj_le (Q * A * P) hQP
  have heq : P * (Q * A * P) * Q = A := by
    calc P * (Q * A * P) * Q = (P * Q) * A * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
  rwa [heq] at h

private theorem diagonal_mul_diagonal_eq_one [DecidableEq ι] {f g : ι → ℝ}
    (hfg : ∀ i, f i * g i = 1) : Matrix.diagonal f * Matrix.diagonal g = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp [hfg i]
  · simp [h]

/-- Diagonal similarity `D⁻¹ A D` with nowhere-vanishing diagonal entries preserves `perronRoot`.
-/
theorem perronRoot_conj_diagonal [DecidableEq ι] (A : Matrix ι ι ℝ) {d : ι → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    perronRoot (Matrix.diagonal (fun i ↦ (d i)⁻¹) * A * Matrix.diagonal d) = perronRoot A :=
  perronRoot_conj A (diagonal_mul_diagonal_eq_one fun i ↦ mul_inv_cancel₀ (hd i))
    (diagonal_mul_diagonal_eq_one fun i ↦ inv_mul_cancel₀ (hd i))

/-- Every real eigenvalue `r` of a real square matrix `A` satisfies `|r| ≤ perronRoot A`. -/
theorem abs_le_perronRoot_of_mulVec_eq_smul {A : Matrix ι ι ℝ} {r : ℝ} {v : ι → ℝ}
    (hv : v ≠ 0) (hAv : A *ᵥ v = r • v) : |r| ≤ perronRoot A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  -- Step 1: Show `(r : ℂ)` lies in the complex spectrum of `A.map Complex.ofReal`.
  have hmem : (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [spectrum.mem_iff]
    intro hu
    obtain ⟨B, hBA⟩ := hu.exists_left_inv
    set w : ι → ℂ := fun i ↦ (v i : ℂ)
    have hmw : ((algebraMap ℂ (Matrix ι ι ℂ) (r : ℂ) - A.map Complex.ofReal) *ᵥ w) = 0 := by
      ext i
      have hi := congrFun hAv i
      simp only [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hmul : (A.map Complex.ofReal *ᵥ w) i = ((A *ᵥ v) i : ℂ) := by
        simp [Matrix.mulVec, dotProduct, w, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hmul, hi]
      simp [w]
    have hw0 : w = 0 := by
      calc w = (1 : Matrix ι ι ℂ) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = (B * (algebraMap ℂ (Matrix ι ι ℂ) (r : ℂ) - A.map Complex.ofReal)) *ᵥ w := by
            rw [hBA]
        _ = B *ᵥ ((algebraMap ℂ (Matrix ι ι ℂ) (r : ℂ) - A.map Complex.ofReal) *ᵥ w) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmw, Matrix.mulVec_zero]
    apply hv
    ext i
    exact Complex.ofReal_eq_zero.mp (congrFun hw0 i)
  -- Step 2: Compare `‖(r : ℂ)‖₊` with `spectralRadius ℂ (A.map Complex.ofReal) = perronRoot A`.
  have hle : (‖(r : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le (r : ℂ) hmem le_rfl
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hle
  have hcoe : (‖(r : ℂ)‖₊ : ENNReal) = ENNReal.ofReal |r| := by
    rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg r)]
    congr 1
    ext
    simp
  rw [hcoe] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)).mp hle

/-- Every real eigenvalue `r` of a real square matrix `A` satisfies `r ≤ perronRoot A`. -/
theorem le_perronRoot_of_mulVec_eq_smul {A : Matrix ι ι ℝ} {r : ℝ} {v : ι → ℝ}
    (hv : v ≠ 0) (hAv : A *ᵥ v = r • v) : r ≤ perronRoot A :=
  (le_abs_self r).trans (abs_le_perronRoot_of_mulVec_eq_smul hv hAv)

private theorem perronRoot_smul {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℝ) :
    perronRoot (c • A) = c * perronRoot A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have hsmul : (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
    ext i j
    simp
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius, hsmul,
    gelfandRadius_smul, Complex.norm_real, Real.norm_of_nonneg hc]

/-- Left multiplication of an entrywise nonnegative matrix `A` by a diagonal matrix with entries
in `[0, C]` scales the Perron root by at most `C`. -/
theorem perronRoot_mul_diagonal_le [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {d : ι → ℝ} {C : ℝ} (hd0 : ∀ i, 0 ≤ d i) (hdC : ∀ i, d i ≤ C) :
    perronRoot (Matrix.diagonal d * A) ≤ C * perronRoot A := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    simp [perronRoot_eq_zero_of_isEmpty]
  | inr h =>
    obtain ⟨i₀⟩ := h
    have hC : 0 ≤ C := (hd0 i₀).trans (hdC i₀)
    rw [← perronRoot_smul hC A]
    refine perronRoot_mono (fun i j ↦ ?_) (fun i j ↦ ?_)
    · rw [Matrix.diagonal_mul]
      exact mul_nonneg (hd0 i) (hA i j)
    · rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hdC i) (hA i j)

private theorem continuous_linfty_opNorm_map_ofReal_pow [DecidableEq ι] (k : ℕ) :
    let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    Continuous (fun B : Matrix ι ι ℝ ↦ ‖(B.map Complex.ofReal) ^ k‖) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  have hmap : Continuous (fun B : Matrix ι ι ℝ ↦ B.map Complex.ofReal) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have hpow : Continuous (fun B : Matrix ι ι ℝ ↦ (B.map Complex.ofReal) ^ k) := hmap.pow k
  have hnorm : Continuous (fun M : Matrix ι ι ℂ ↦ ‖M‖) := by
    have hsup : Continuous (Finset.univ.sup fun (i : ι) (M : Matrix ι ι ℂ) ↦ ∑ j : ι, ‖M i j‖₊) :=
      Continuous.finset_sup fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        continuous_nnNorm.comp ((continuous_apply j).comp (continuous_apply i))
    have heq : (fun M : Matrix ι ι ℂ ↦ ‖M‖) =
        fun M ↦ ((Finset.univ.sup (fun (i : ι) (N : Matrix ι ι ℂ) ↦ ∑ j : ι, ‖N i j‖₊) M : ℝ≥0) :
          ℝ) := by
      ext M
      rw [Finset.sup_apply]
      exact Matrix.linfty_opNorm_def M
    rw [heq]
    exact NNReal.continuous_coe.comp hsup
  exact hnorm.comp hpow

private theorem eventually_perronRoot_lt (A : Matrix ι ι ℝ) {b : ℝ}
    (hb : perronRoot A < b) : ∀ᶠ B in 𝓝 A, perronRoot B < b := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  have hb_pos : 0 < b := (perronRoot_nonneg A).trans_lt hb
  have hlim : Tendsto (fun k : ℕ ↦ ‖(A.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹) atTop
      (𝓝 (perronRoot A)) := by
    rw [perronRoot_eq_gelfandRadius]
    exact tendsto_gelfandRadius (A.map Complex.ofReal)
  obtain ⟨k, hlt, hk1⟩ :=
    ((hlim.eventually (gt_mem_nhds hb)).and (eventually_ge_atTop 1)).exists
  have hk0 : k ≠ 0 := by omega
  have hpow_lt : ‖(A.map Complex.ofReal) ^ k‖ < b ^ k := by
    have h1 := Real.rpow_lt_rpow (by positivity) hlt (by positivity : (0 : ℝ) < (k : ℝ))
    rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk0),
      Real.rpow_one, Real.rpow_natCast] at h1
    exact h1
  have hcont := continuous_linfty_opNorm_map_ofReal_pow (ι := ι) k
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hpow_lt)] with B hB
  have hg : perronRoot B ^ k ≤ ‖(B.map Complex.ofReal) ^ k‖ := by
    rw [perronRoot_eq_gelfandRadius]
    exact gelfandRadius_pow_le_norm_pow (B.map Complex.ofReal) hk0
  exact (pow_lt_pow_iff_left₀ (perronRoot_nonneg B) hb_pos.le hk0).mp (hg.trans_lt hB)

private theorem eventually_lt_perronRoot_nonneg [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {a : ℝ} (ha : a < perronRoot A) :
    ∀ᶠ B in 𝓝[{B : Matrix ι ι ℝ | ∀ i j, 0 ≤ B i j}] A, a < perronRoot B := by
  -- Step 1: Extract a nonnegative Perron–Frobenius eigenvector `v ≠ 0` for `r = perronRoot A`.
  obtain ⟨r, hr0, hρ, v, hv0, hv_ne, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : perronRoot A = r := by
    rw [perronRoot_def, hρ, ENNReal.toReal_ofReal hr0]
  rw [hr_eq] at ha
  set t : ℝ := (a + r) / 2
  have hat : a < t := by dsimp [t]; linarith
  have htr : t < r := by dsimp [t]; linarith
  -- Step 2: Preserve `t * v i < (B *ᵥ v) i` on the support `{i | 0 < v i}` near `A`.
  have hcoord : ∀ i : ι, 0 < v i →
      ∀ᶠ B in 𝓝 A, t * v i < (B *ᵥ v) i := fun i hvi ↦ by
    have hcont : Continuous (fun B : Matrix ι ι ℝ ↦ (B *ᵥ v) i) :=
      (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)
    have hlt : t * v i < (A *ᵥ v) i := by
      rw [hAv, Pi.smul_apply, smul_eq_mul]
      exact mul_lt_mul_of_pos_right htr hvi
    exact hcont.continuousAt.eventually (lt_mem_nhds hlt)
  have hall : ∀ᶠ B in 𝓝 A, ∀ i : ι, 0 < v i → t * v i < (B *ᵥ v) i := by
    rw [eventually_all]
    intro i
    by_cases hvi : 0 < v i
    · filter_upwards [hcoord i hvi] with B hB _ using hB
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hvi
  -- Step 3: Apply the Collatz–Wielandt lower bound inside the nonnegative cone.
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hall, self_mem_nhdsWithin] with B hB hBnn
  have hle : t • v ≤ B *ᵥ v := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul]
    rcases (hv0 i).eq_or_lt with hvi0 | hvi_pos
    · rw [← hvi0]
      simp only [Pi.zero_apply, mul_zero]
      exact mulVec_nonneg hBnn hv0 i
    · exact (hB i hvi_pos).le
  have hspec := ofReal_le_spectralRadius_of_smul_le_mulVec hBnn hv0 hv_ne hle
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hspec
  have ht_le : t ≤ perronRoot B := by
    by_cases ht0 : 0 ≤ t
    · exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg B)).mp hspec
    · linarith [perronRoot_nonneg B]
  exact hat.trans_le ht_le

/-- **Continuity of the Perron root on nonnegative matrices**: the real spectral radius
`Matrix.perronRoot` is continuous on the closed cone `{A : Matrix ι ι ℝ | ∀ i j, 0 ≤ A i j}`. -/
theorem continuousOn_perronRoot_nonneg :
    ContinuousOn (perronRoot (ι := ι)) {A : Matrix ι ι ℝ | ∀ i j, 0 ≤ A i j} := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have hconst : (perronRoot (ι := ι)) = fun _ ↦ 0 := funext perronRoot_eq_zero_of_isEmpty
    rw [hconst]
    exact continuousOn_const
  | inr _ =>
    intro A hA
    rw [ContinuousWithinAt, tendsto_order]
    refine ⟨fun a ha ↦ eventually_lt_perronRoot_nonneg hA ha, fun b hb ↦ ?_⟩
    exact eventually_nhdsWithin_of_eventually_nhds (eventually_perronRoot_lt A hb)

/-! ### Concrete `2 × 2` witnesses -/

/-- Concrete `2 × 2` witness verifying diagonal similarity invariance and diagonal lower bound for
`perronRoot`. -/
theorem perronRoot_fin_two_diag_conj_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 0 else 3)
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5
    perronRoot (Matrix.diagonal (fun i ↦ (d i)⁻¹) * A * Matrix.diagonal d) = perronRoot A ∧
      3 ≤ perronRoot A := by
  intro A d
  refine ⟨perronRoot_conj_diagonal A fun i ↦ by fin_cases i <;> norm_num [d], ?_⟩
  have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  simpa [A] using le_perronRoot_of_nonneg_diag hnn 1

/-- Concrete `2 × 2` witness verifying monotonicity and scalar homogeneity of `perronRoot` on
nonnegative matrices. -/
theorem perronRoot_fin_two_mono_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 1) else (if j = 0 then 0 else 1)
    let B : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • A
    perronRoot A ≤ perronRoot B ∧ perronRoot B = 2 * perronRoot A := by
  intro A B
  have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  refine ⟨perronRoot_mono hnn fun i j ↦ ?_, perronRoot_smul (by norm_num) A⟩
  fin_cases i <;> fin_cases j <;> norm_num [A, B]

end Matrix
