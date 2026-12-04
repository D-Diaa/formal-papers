module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.LinearAlgebra.Quaternion.Polynomial
public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum

/-!
# Companion Matrices over Division Rings and Quaternions

This module develops the left and right spectral theory of Frobenius companion matrices
`Matrix.companion n p` ($C_{f_r}$) and `(Matrix.companion n p)ᵀ` ($C_{f_l}$) over noncommutative
rings, division rings, and the Hamilton quaternions `ℍ[ℝ]`, together with diagonal similarity
scaling and exact spectral-norm formulas for subdiagonal, single-column, single-entry, and
$2 \times 2$ antidiagonal quaternionic matrices:

1. **Left and right spectra of companion matrices**:
   Over a division ring `D`, for $p \in D[X]$ with `p.coeff (d + 1) = 1` and `p.degree ≤ d + 1`,
   the left eigenvalues of `(Matrix.companion (d + 1) p)ᵀ` coincide with the roots of `p` under
   `Polynomial.eval` (`Matrix.leftEigenvalues_transpose_companion`), while the left eigenvalues of
   `Matrix.companion (d + 1) p` coincide with the roots of `p` under `Polynomial.rightCoeffEval`
   (`Matrix.leftEigenvalues_companion`). Over `ℍ[ℝ]`, real similarity conjugation
   $W^{-1} C_{f_l} W$ preserves left eigenvalues
   (`Matrix.leftEigenvalues_inv_conj_real_transpose_companion`,
   `Matrix.leftEigenvalues_inv_conj_diagonal_transpose_companion`). While every `Polynomial.eval`
   root of `p` is a right eigenvalue of `(Matrix.companion (d + 1) p)ᵀ`
   (`Matrix.mem_rightEigenvalues_transpose_companion_of_eval_eq_zero`), the converse fails
   (`Matrix.exists_mem_rightEigenvalues_transpose_companion_eval_ne_zero`).
2. **Complex-adjoint characteristic polynomial and spectral-radius root bounds**:
   For every $n \in \mathbb{N}$ and $p \in \mathbb{H}[X]$ with `p.coeff n = 1` and `p.degree ≤ n`,
   both `(Matrix.companion n p).quatToComplex.charpoly` and
   `((Matrix.companion n p)ᵀ).quatToComplex.charpoly` equal `p.quatNormPoly.map (algebraMap ℝ ℂ)`
   (`Matrix.charpoly_quatToComplex_companion`, `Matrix.charpoly_quatToComplex_transpose_companion`).
   Hence every `Polynomial.eval` or `Polynomial.rightCoeffEval` root $z \in \mathbb{H}$ of $p$
   yields the embedded upper-half-plane right eigenvalue `(Quaternion.stdUpperHalfRep z : ℍ[ℝ])`,
   lies in `rightEigenvalues` of both `Matrix.companion n p` and `(Matrix.companion n p)ᵀ`, and
   is bounded in norm by their quaternionic right spectral radii.
3. **Diagonal scaling and block spectral-norm identities**:
   Explicit unit/inverse identities for nonzero diagonal matrices, entrywise conjugation formulas
   `Matrix.diagInv_mul_companion_mul_diag` and `Matrix.diagInv_mul_transpose_companion_mul_diag`,
   and exact `Matrix.quatSpectralNorm` identities for subdiagonal matrices
   (`Matrix.quatSpectralNorm_subdiag`), single-column matrices
   (`Matrix.quatSpectralNorm_of_only_col`), single-entry matrices
   (`Matrix.quatSpectralNorm_of_only_entry`), and $2 \times 2$ antidiagonal matrices
   (`Matrix.quatSpectralNorm_antidiag_fin_two`).

## Main declarations

* `Matrix.mem_leftEigenvalues_transpose_companion_of_eval_eq_zero`,
  `Matrix.mem_leftEigenvalues_transpose_companion_iff`,
  `Matrix.leftEigenvalues_transpose_companion`,
  `Matrix.leftEigenvalues_transpose_companion_of_monic`,
  `Matrix.leftEigenvalues_inv_conj_real_transpose_companion`,
  `Matrix.leftEigenvalues_inv_conj_real_transpose_companion_of_monic`,
  `Matrix.leftEigenvalues_inv_conj_diagonal_transpose_companion`,
  `Matrix.leftEigenvalues_inv_conj_diagonal_transpose_companion_of_monic`,
  `Matrix.leftEigenvalues_diagInv_mul_transpose_companion_mul_diag`:
  left spectrum of $C_{f_l} = (\mathrm{companion}\;(d + 1)\;p)^{\mathsf{T}}$ and invariance under
  real and positive-diagonal similarity conjugation.
* `Matrix.mem_rightEigenvalues_transpose_companion_of_eval_eq_zero`,
  `Matrix.mem_rightEigenvalues_transpose_companion_of_monic`,
  `Matrix.exists_mem_rightEigenvalues_transpose_companion_eval_ne_zero`:
  inclusion of `Polynomial.eval` roots in right eigenvalues of $C_{f_l}$ and counterexample to
  the converse.
* `Matrix.mem_leftEigenvalues_companion_of_rightCoeffEval_eq_zero`,
  `Matrix.mem_leftEigenvalues_companion_iff`, `Matrix.leftEigenvalues_companion`,
  `Matrix.leftEigenvalues_companion_of_monic`,
  `Matrix.leftEigenvalues_diagInv_mul_companion_mul_diag`:
  left spectrum of $C_{f_r} = \mathrm{companion}\;(d + 1)\;p$.
* `Matrix.charpoly_quatToComplex_companion`, `Matrix.charpoly_quatToComplex_transpose_companion`,
  `Matrix.charpoly_quatToComplex_companion_of_monic`,
  `Matrix.charpoly_quatToComplex_transpose_companion_of_monic`,
  `Matrix.coeComplex_stdUpperHalfRep_mem_rightEigenvalues_companion_of_eval_eq_zero`,
  `Matrix.coeComplex_stdUpperHalfRep_mem_rightEigenvalues_companion_of_rightCoeffEval_eq_zero`,
  `Matrix.mem_rightEigenvalues_companion_of_eval_eq_zero`,
  `Matrix.mem_rightEigenvalues_companion_of_rightCoeffEval_eq_zero`,
  `Matrix.mem_rightEigenvalues_transpose_companion_of_rightCoeffEval_eq_zero`,
  `Matrix.norm_le_quatRightSpectralRadius_companion_of_eval_eq_zero`,
  `Matrix.norm_le_quatRightSpectralRadius_companion_of_rightCoeffEval_eq_zero`,
  `Matrix.norm_le_quatRightSpectralRadius_companion_of_monic_of_eval`,
  `Matrix.norm_le_quatRightSpectralRadius_companion_of_monic_of_rightCoeffEval`,
  `Matrix.norm_le_quatRightSpectralRadius_transpose_companion_of_eval_eq_zero`,
  `Matrix.norm_le_quatRightSpectralRadius_transpose_companion_of_rightCoeffEval_eq_zero`:
  complex-adjoint characteristic polynomial and spectral-radius root bounds.
* `Matrix.diagonal_mul_diagonal_inv_of_ne_zero`, `Matrix.diagonal_inv_mul_diagonal_of_ne_zero`,
  `Matrix.isUnit_diagonal_of_forall_ne_zero`, `Matrix.inv_diagonal_map_coe`,
  `Matrix.diagInv_mul_companion_mul_diag`, `Matrix.diagInv_mul_companion_mul_diag_castSucc`,
  `Matrix.diagInv_mul_companion_mul_diag_last`,
  `Matrix.diagInv_mul_transpose_companion_mul_diag`,
  `Matrix.diagInv_mul_transpose_companion_mul_diag_castSucc`,
  `Matrix.diagInv_mul_transpose_companion_mul_diag_last`,
  `Matrix.rightEigenvalues_diagInv_mul_companion_mul_diag`,
  `Matrix.quatRightSpectralRadius_diagInv_mul_companion_mul_diag`,
  `Matrix.quatSpectralNorm_subdiag`, `Matrix.quatSpectralNorm_subdiag_eq_sup`,
  `Matrix.quatSpectralNorm_subdiag_zero`, `Matrix.quatSpectralNorm_subdiag_eq_sup'`,
  `Matrix.quatSpectralNorm_of_only_col`, `Matrix.quatSpectralNorm_of_only_col_eq_sqrt`,
  `Matrix.quatSpectralNorm_of_only_entry`, `Matrix.quatSpectralNorm_antidiag_fin_two`:
  diagonal similarity formulas and exact quaternionic block spectral norms.
-/

@[expose] public section


open PaperLib PaperLib.Matrix
open Polynomial
open scoped Quaternion NNReal

namespace Matrix

/-! ### 1. Left and right spectra of companion matrices over rings and division rings -/

section CompanionSpectra

private lemma eval_eq_sum_fin_add_pow {R : Type*} [Semiring R] {d : ℕ} {p : R[X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) (z : R) :
    p.eval z = (∑ i : Fin (d + 1), p.coeff i.1 * z ^ i.1) + z ^ (d + 1) := by
  have hnat : p.natDegree < d + 2 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hdeg)
  rw [Polynomial.eval_eq_sum_range' hnat, Finset.sum_range_succ, hc, one_mul,
    Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k * z ^ k)]

private lemma rightCoeffEval_eq_sum_fin_add_pow {R : Type*} [Semiring R] {d : ℕ} {p : R[X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) (z : R) :
    p.rightCoeffEval z = (∑ i : Fin (d + 1), z ^ i.1 * p.coeff i.1) + z ^ (d + 1) := by
  have hnat : p.natDegree < d + 2 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hdeg)
  rw [Polynomial.rightCoeffEval_eq_sum_range' hnat, Finset.sum_range_succ, hc, mul_one,
    Fin.sum_univ_eq_sum_range (fun k ↦ z ^ k * p.coeff k)]

private lemma coeff_and_degree_le_of_monic {R : Type*} [Semiring R] {n : ℕ} {p : R[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) :
    p.coeff n = 1 ∧ p.degree ≤ (n : ℕ) :=
  ⟨hdeg ▸ hp.coeff_natDegree, hdeg ▸ Polynomial.degree_le_natDegree⟩

private lemma transpose_companion_mulVec_castSucc {R : Type*} [Ring R] (d : ℕ) (p : R[X])
    (x : Fin (d + 1) → R) (j : Fin d) :
    ((companion (d + 1) p)ᵀ *ᵥ x) j.castSucc = x j.succ := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single j.succ]
  · rw [transpose_apply, companion_castSucc_apply, ite_eq_left rfl, one_mul]
  · intro k hk
    rw [transpose_apply, companion_castSucc_apply, ite_eq_right hk, zero_mul]

private lemma transpose_companion_mulVec_last {R : Type*} [Ring R] (d : ℕ) (p : R[X])
    (x : Fin (d + 1) → R) :
    ((companion (d + 1) p)ᵀ *ᵥ x) (Fin.last d) = -∑ j : Fin (d + 1), p.coeff j.1 * x j := by
  rw [mulVec, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transpose_apply, companion_last_apply, neg_mul]

private lemma companion_mulVec_zero {R : Type*} [Ring R] (d : ℕ) (p : R[X])
    (x : Fin (d + 1) → R) :
    (companion (d + 1) p *ᵥ x) 0 = -p.coeff 0 * x (Fin.last d) := by
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc, companion_last_apply, Fin.val_zero]
  have hzero : ∑ j : Fin d, companion (d + 1) p 0 j.castSucc * x j.castSucc = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [companion_castSucc_apply, ite_eq_right (Fin.succ_ne_zero j).symm, zero_mul]
  rw [hzero, zero_add]

private lemma companion_mulVec_succ {R : Type*} [Ring R] (d : ℕ) (p : R[X])
    (x : Fin (d + 1) → R) (k : Fin d) :
    (companion (d + 1) p *ᵥ x) k.succ =
      x k.castSucc - p.coeff (k.1 + 1) * x (Fin.last d) := by
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc, companion_last_apply, Fin.val_succ, neg_mul,
    ← sub_eq_add_neg]
  congr 1
  rw [Finset.sum_eq_single k]
  · rw [companion_castSucc_apply, ite_eq_left rfl, one_mul]
  · intro j _ hjk
    rw [companion_castSucc_apply, ite_eq_right (Fin.succ_inj.ne.mpr hjk.symm), zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma pow_vec_ne_zero {R : Type*} [Ring R] [Nontrivial R] (d : ℕ) (z : R) :
    (fun i : Fin (d + 1) ↦ z ^ i.1) ≠ 0 := by
  intro h0
  have hzero : z ^ (0 : Fin (d + 1)).1 = 0 := congr_fun h0 0
  rw [Fin.val_zero, pow_zero] at hzero
  exact one_ne_zero hzero

private lemma transpose_companion_mulVec_pow {R : Type*} [Ring R] {d : ℕ} {p : R[X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) {z : R} (hz : p.eval z = 0) :
    (companion (d + 1) p)ᵀ *ᵥ (fun i : Fin (d + 1) ↦ z ^ i.1) =
      fun i : Fin (d + 1) ↦ z * z ^ i.1 := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [transpose_companion_mulVec_last]
    have heval := eval_eq_sum_fin_add_pow hc hdeg z
    rw [hz] at heval
    have hneg : -(∑ k : Fin (d + 1), p.coeff k.1 * z ^ k.1) = z ^ (d + 1) :=
      neg_eq_of_add_eq_zero_right heval.symm
    rw [hneg, Fin.val_last, pow_succ']
  · rw [transpose_companion_mulVec_castSucc, Fin.val_succ, Fin.val_castSucc, pow_succ']

/-- Every `Polynomial.eval` root `z` of a polynomial `p : R[X]` with `p.coeff (d + 1) = 1` and
`p.degree ≤ d + 1` over a nontrivial ring `R` is a left eigenvalue of
`(Matrix.companion (d + 1) p)ᵀ`. -/
theorem mem_leftEigenvalues_transpose_companion_of_eval_eq_zero {R : Type*} [Ring R] [Nontrivial R]
    {d : ℕ} {p : R[X]} (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) {z : R}
    (hz : p.eval z = 0) :
    z ∈ ((companion (d + 1) p)ᵀ).leftEigenvalues := by
  simp only [mem_leftEigenvalues_iff, isLeftEigenpair_iff]
  refine ⟨fun i : Fin (d + 1) ↦ z ^ i.1, pow_vec_ne_zero d z, ?_⟩
  exact transpose_companion_mulVec_pow hc hdeg hz

/-- Over a division ring `D`, `z` is a left eigenvalue of `(Matrix.companion (d + 1) p)ᵀ` if and
only if `p.eval z = 0` whenever `p.coeff (d + 1) = 1` and `p.degree ≤ d + 1`. -/
theorem mem_leftEigenvalues_transpose_companion_iff {D : Type*} [DivisionRing D] {d : ℕ}
    {p : D[X]} (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) (z : D) :
    z ∈ ((companion (d + 1) p)ᵀ).leftEigenvalues ↔ p.eval z = 0 := by
  refine ⟨fun hz ↦ ?_, mem_leftEigenvalues_transpose_companion_of_eval_eq_zero hc hdeg⟩
  simp only [mem_leftEigenvalues_iff, isLeftEigenpair_iff] at hz
  obtain ⟨x, hx0, hcx⟩ := hz
  have hpow : ∀ (k : ℕ) (hk : k < d + 1), x ⟨k, hk⟩ = z ^ k * x 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [pow_zero, one_mul]
      rfl
    | succ k ih =>
      intro hk
      have hk' : k < d := Nat.lt_of_succ_lt_succ hk
      let j : Fin d := ⟨k, hk'⟩
      have hrow := congr_fun hcx j.castSucc
      rw [transpose_companion_mulVec_castSucc, Pi.smul_apply, smul_eq_mul] at hrow
      have hcast : j.castSucc = ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl
      have hsucc : (⟨k + 1, hk⟩ : Fin (d + 1)) = j.succ := rfl
      rw [hsucc, hrow, hcast, ih (Nat.lt_of_succ_lt hk), ← mul_assoc, ← pow_succ']
  have hx_zero_ne : x 0 ≠ 0 := by
    intro h0
    apply hx0
    funext i
    rw [show i = ⟨i.1, i.2⟩ from Fin.ext rfl, hpow i.1 i.2, h0, mul_zero, Pi.zero_apply]
  have hlast := congr_fun hcx (Fin.last d)
  rw [transpose_companion_mulVec_last, Pi.smul_apply, smul_eq_mul] at hlast
  have hlast_rhs : z * x (Fin.last d) = z ^ (d + 1) * x 0 := by
    have hfl : Fin.last d = ⟨d, Nat.lt_succ_self d⟩ := rfl
    rw [hfl, hpow d (Nat.lt_succ_self d), ← mul_assoc, ← pow_succ']
  have hlast_lhs : -(∑ j : Fin (d + 1), p.coeff j.1 * x j) =
      -(∑ j : Fin (d + 1), p.coeff j.1 * z ^ j.1) * x 0 := by
    rw [neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show j = ⟨j.1, j.2⟩ from Fin.ext rfl, hpow j.1 j.2, mul_assoc]
  rw [hlast_lhs, hlast_rhs] at hlast
  have hmul : p.eval z * x 0 = 0 := by
    rw [eval_eq_sum_fin_add_pow hc hdeg z, add_mul, ← hlast, neg_mul, add_neg_cancel]
  exact (mul_eq_zero.mp hmul).resolve_right hx_zero_ne

/-- Over a division ring `D`, for $p \in D[X]$ with `p.coeff (d + 1) = 1` and `p.degree ≤ d + 1`,
the left spectrum of `(Matrix.companion (d + 1) p)ᵀ` equals `{ z : D | p.eval z = 0 }`. -/
theorem leftEigenvalues_transpose_companion {D : Type*} [DivisionRing D] {d : ℕ} {p : D[X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) :
    ((companion (d + 1) p)ᵀ).leftEigenvalues = { z : D | p.eval z = 0 } :=
  Set.ext fun z ↦ mem_leftEigenvalues_transpose_companion_iff hc hdeg z

/-- Monic corollary of `Matrix.leftEigenvalues_transpose_companion`. -/
theorem leftEigenvalues_transpose_companion_of_monic {D : Type*} [DivisionRing D] {d : ℕ}
    {p : D[X]} (hp : p.Monic) (hdeg : p.natDegree = d + 1) :
    ((companion (d + 1) p)ᵀ).leftEigenvalues = { z : D | p.eval z = 0 } :=
  have h := coeff_and_degree_le_of_monic hp hdeg
  leftEigenvalues_transpose_companion h.1 h.2

/-- Over `ℍ[ℝ]`, conjugating `(Matrix.companion (d + 1) p)ᵀ` by any invertible real matrix `W`
preserves its left eigenvalues, which coincide with `{ z : ℍ[ℝ] | p.eval z = 0 }`. -/
theorem leftEigenvalues_inv_conj_real_transpose_companion {d : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ))
    {W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hW : IsUnit W) :
    (W⁻¹.map Quaternion.coe * (companion (d + 1) p)ᵀ *
      W.map Quaternion.coe).leftEigenvalues = { z : ℍ[ℝ] | p.eval z = 0 } := by
  rw [leftEigenvalues_inv_conj_real _ hW, leftEigenvalues_transpose_companion hc hdeg]

/-- Monic corollary of `Matrix.leftEigenvalues_inv_conj_real_transpose_companion`. -/
theorem leftEigenvalues_inv_conj_real_transpose_companion_of_monic {d : ℕ} {p : ℍ[ℝ][X]}
    (hp : p.Monic) (hdeg : p.natDegree = d + 1)
    {W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hW : IsUnit W) :
    (W⁻¹.map Quaternion.coe * (companion (d + 1) p)ᵀ *
      W.map Quaternion.coe).leftEigenvalues = { z : ℍ[ℝ] | p.eval z = 0 } :=
  have h := coeff_and_degree_le_of_monic hp hdeg
  leftEigenvalues_inv_conj_real_transpose_companion h.1 h.2 hW

/-- Every `Polynomial.eval` root `z` of `p : R[X]` with `p.coeff (d + 1) = 1` and
`p.degree ≤ d + 1` over a nontrivial ring `R` is a right eigenvalue of
`(Matrix.companion (d + 1) p)ᵀ`. -/
theorem mem_rightEigenvalues_transpose_companion_of_eval_eq_zero {R : Type*} [Ring R] [Nontrivial R]
    {d : ℕ} {p : R[X]} (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) {z : R}
    (hz : p.eval z = 0) :
    z ∈ ((companion (d + 1) p)ᵀ).rightEigenvalues := by
  simp only [mem_rightEigenvalues_iff, isRightEigenpair_iff]
  refine ⟨fun i : Fin (d + 1) ↦ z ^ i.1, pow_vec_ne_zero d z, ?_⟩
  rw [transpose_companion_mulVec_pow hc hdeg hz]
  funext i
  rw [Commute.pow_self z i.1]

/-- Monic corollary of `Matrix.mem_rightEigenvalues_transpose_companion_of_eval_eq_zero`. -/
theorem mem_rightEigenvalues_transpose_companion_of_monic {R : Type*} [Ring R] [Nontrivial R]
    {d : ℕ} {p : R[X]} (hp : p.Monic) (hdeg : p.natDegree = d + 1) {z : R}
    (hz : p.eval z = 0) :
    z ∈ ((companion (d + 1) p)ᵀ).rightEigenvalues :=
  have h := coeff_and_degree_le_of_monic hp hdeg
  mem_rightEigenvalues_transpose_companion_of_eval_eq_zero h.1 h.2 hz

/-- Concrete witness over `ℍ[ℝ]` showing that right eigenvalues of
`(Matrix.companion 2 p)ᵀ` need not be roots of `p` under `Polynomial.eval`: for
`p = X ^ 2 - C ⟨0, 2, 0, 0⟩`, `z = ⟨1, -1, 0, 0⟩` belongs to `((companion 2 p)ᵀ).rightEigenvalues`
even though `p.eval z ≠ 0`. -/
theorem exists_mem_rightEigenvalues_transpose_companion_eval_ne_zero :
    let p : ℍ[ℝ][X] := X ^ 2 - C ⟨0, 2, 0, 0⟩
    let z : ℍ[ℝ] := ⟨1, -1, 0, 0⟩
    z ∈ ((companion 2 p)ᵀ).rightEigenvalues ∧ p.eval z ≠ 0 := by
  dsimp only
  set p : ℍ[ℝ][X] := X ^ 2 - C ⟨0, 2, 0, 0⟩
  set w : ℍ[ℝ] := ⟨1, 1, 0, 0⟩
  set z : ℍ[ℝ] := ⟨1, -1, 0, 0⟩
  have hp_monic : p.Monic := by
    simpa [p] using (monic_X_pow (R := ℍ[ℝ]) 2).sub_of_left (degree_C_le.trans_lt (by norm_num))
  have hp_deg : p.natDegree = 1 + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hw_root : p.eval w = 0 := by
    rw [eval_sub, eval_X_pow, eval_C]
    ext <;> simp [w, sq]; norm_num
  have hw_mem : w ∈ ((companion 2 p)ᵀ).rightEigenvalues :=
    mem_rightEigenvalues_transpose_companion_of_monic hp_monic hp_deg hw_root
  have hsim : Quaternion.IsQuatSimilar w z := by
    rw [Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq]
    refine ⟨rfl, ?_⟩
    simp [Quaternion.normSq_def', w, z]
  have hz_mem : z ∈ ((companion 2 p)ᵀ).rightEigenvalues :=
    (mem_rightEigenvalues_iff_of_isQuatSimilar _ hsim).mp hw_mem
  have hz_ne : p.eval z ≠ 0 := by
    intro h0
    rw [eval_sub, eval_X_pow, eval_C] at h0
    have him := congrArg QuaternionAlgebra.imI h0
    simp [z, sq] at him
    norm_num at him
  exact ⟨hz_mem, hz_ne⟩

/-- Every `Polynomial.rightCoeffEval` root `z` of `p : R[X]` with `p.coeff (d + 1) = 1` and
`p.degree ≤ d + 1` over a nontrivial ring `R` is a left eigenvalue of `Matrix.companion (d + 1) p`.
-/
theorem mem_leftEigenvalues_companion_of_rightCoeffEval_eq_zero {R : Type*} [Ring R] [Nontrivial R]
    {d : ℕ} {p : R[X]} (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) {z : R}
    (hz : p.rightCoeffEval z = 0) :
    z ∈ (companion (d + 1) p).leftEigenvalues := by
  simp only [mem_leftEigenvalues_iff, isLeftEigenpair_iff]
  let x : Fin (d + 1) → R :=
    fun i ↦ ∑ m ∈ Finset.Ico (i.1 + 1) (d + 2), z ^ (m - (i.1 + 1)) * p.coeff m
  have hx_last : x (Fin.last d) = 1 := by
    have hico : Finset.Ico ((Fin.last d).1 + 1) (d + 2) = {d + 1} := by
      rw [Fin.val_last, Nat.Ico_succ_singleton]
    dsimp only [x]
    rw [hico, Finset.sum_singleton, Fin.val_last, Nat.sub_self, pow_zero, one_mul, hc]
  have hx_ne : x ≠ 0 := fun h0 ↦
    one_ne_zero (hx_last.symm.trans (congr_fun h0 (Fin.last d)))
  refine ⟨x, hx_ne, funext fun i ↦ ?_⟩
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · rw [companion_mulVec_zero, hx_last, mul_one, Pi.smul_apply, smul_eq_mul]
    have hsum : p.coeff 0 + z * x 0 = 0 := by
      have hico : Finset.Ico 0 (d + 2) = insert 0 (Finset.Ico 1 (d + 2)) :=
        (Finset.insert_Ico_succ_left_eq_Ico (Nat.zero_lt_succ _)).symm
      have hmul : z * x 0 = ∑ m ∈ Finset.Ico 1 (d + 2), z ^ m * p.coeff m := by
        dsimp only [x]
        rw [Fin.val_zero, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm1]
      have heval : (∑ m ∈ Finset.range (d + 2), z ^ m * p.coeff m) = 0 := by
        have hnat : p.natDegree < d + 2 :=
          Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hdeg)
        rw [← Polynomial.rightCoeffEval_eq_sum_range' hnat z, hz]
      rw [hmul, show p.coeff 0 = z ^ 0 * p.coeff 0 by rw [pow_zero, one_mul],
        ← Finset.sum_insert (f := fun m ↦ z ^ m * p.coeff m) (by simp), ← hico,
        Nat.Ico_zero_eq_range, heval]
    exact neg_eq_of_add_eq_zero_right hsum
  · rw [companion_mulVec_succ, hx_last, mul_one, Pi.smul_apply, smul_eq_mul]
    have hico : Finset.Ico (k.1 + 1) (d + 2) =
        insert (k.1 + 1) (Finset.Ico (k.1 + 2) (d + 2)) := by
      have hlt : k.1 + 1 < d + 2 := Nat.lt_succ_of_lt (Nat.add_lt_add_right k.2 1)
      exact (Finset.insert_Ico_succ_left_eq_Ico hlt).symm
    have hcast : x k.castSucc = p.coeff (k.1 + 1) + z * x k.succ := by
      dsimp only [x]
      rw [Fin.val_castSucc, Fin.val_succ, hico, Finset.sum_insert (by simp),
        Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm2 : k.1 + 2 ≤ m := (Finset.mem_Ico.mp hm).1
      rw [← mul_assoc, ← pow_succ', show m - (k.1 + 2) + 1 = m - (k.1 + 1) by omega]
    rw [hcast, add_sub_cancel_left]

/-- Over a division ring `D`, `z` is a left eigenvalue of `Matrix.companion (d + 1) p` if and only
if `p.rightCoeffEval z = 0` whenever `p.coeff (d + 1) = 1` and `p.degree ≤ d + 1`. -/
theorem mem_leftEigenvalues_companion_iff {D : Type*} [DivisionRing D] {d : ℕ} {p : D[X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) (z : D) :
    z ∈ (companion (d + 1) p).leftEigenvalues ↔ p.rightCoeffEval z = 0 := by
  refine ⟨fun hz ↦ ?_, mem_leftEigenvalues_companion_of_rightCoeffEval_eq_zero hc hdeg⟩
  simp only [mem_leftEigenvalues_iff, isLeftEigenpair_iff] at hz
  obtain ⟨x, hx0, hcx⟩ := hz
  have hrow0 : z * x 0 = -p.coeff 0 * x (Fin.last d) := by
    have h0 := congr_fun hcx 0
    rw [companion_mulVec_zero, Pi.smul_apply, smul_eq_mul] at h0
    exact h0.symm
  have hrow_succ : ∀ k : Fin d,
      z * x k.succ = x k.castSucc - p.coeff (k.1 + 1) * x (Fin.last d) := fun k ↦ by
    have hk := congr_fun hcx k.succ
    rw [companion_mulVec_succ, Pi.smul_apply, smul_eq_mul] at hk
    exact hk.symm
  have hx_last_ne : x (Fin.last d) ≠ 0 := by
    intro hlast
    have hdown : ∀ n : ℕ, ∀ i : Fin (d + 1), d - i.1 = n → x i = 0 := by
      intro n
      induction n with
      | zero =>
        intro i hi
        have hilast : i = Fin.last d := Fin.ext (by rw [Fin.val_last]; omega)
        rwa [hilast]
      | succ n ih =>
        intro i hi
        let k : Fin d := ⟨i.1, by omega⟩
        have hk_val : k.1 = i.1 := rfl
        have hcast : i = k.castSucc := rfl
        have hk := hrow_succ k
        rw [hlast, mul_zero, sub_zero] at hk
        have hnext : x k.succ = 0 := ih k.succ (by rw [Fin.val_succ, hk_val]; omega)
        rw [hcast, ← hk, hnext, mul_zero]
    apply hx0
    funext i
    exact hdown (d - i.1) i rfl
  have hrec : ∀ (k : ℕ) (hk : k < d + 1),
      z ^ (k + 1) * x ⟨k, hk⟩ =
        -(∑ j ∈ Finset.range (k + 1), z ^ j * p.coeff j) * x (Fin.last d) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [pow_one, Finset.sum_range_one, pow_zero, one_mul, neg_mul]
      simpa using hrow0
    | succ k ih =>
      intro hk
      let k' : Fin d := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hsucc : (⟨k + 1, hk⟩ : Fin (d + 1)) = k'.succ := rfl
      have hcast : k'.castSucc = ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl
      have hk_val : k'.1 + 1 = k + 1 := rfl
      calc
        z ^ (k + 1 + 1) * x ⟨k + 1, hk⟩
            = z ^ (k + 1) * (z * x k'.succ) := by rw [hsucc, pow_succ, mul_assoc]
        _ = z ^ (k + 1) * x ⟨k, Nat.lt_of_succ_lt hk⟩ -
              z ^ (k + 1) * p.coeff (k + 1) * x (Fin.last d) := by
            rw [hrow_succ k', mul_sub, hcast, hk_val, mul_assoc]
        _ = -(∑ j ∈ Finset.range (k + 1), z ^ j * p.coeff j) * x (Fin.last d) -
              z ^ (k + 1) * p.coeff (k + 1) * x (Fin.last d) := by
            rw [ih (Nat.lt_of_succ_lt hk)]
        _ = -((∑ j ∈ Finset.range (k + 1), z ^ j * p.coeff j) +
              z ^ (k + 1) * p.coeff (k + 1)) * x (Fin.last d) := by
            rw [neg_mul, neg_mul, sub_eq_add_neg, ← neg_add, ← add_mul, ← neg_mul]
        _ = -(∑ j ∈ Finset.range (k + 1 + 1), z ^ j * p.coeff j) * x (Fin.last d) := by
            rw [← Finset.sum_range_succ (fun j ↦ z ^ j * p.coeff j) (k + 1)]
  have hlast := hrec d (Nat.lt_succ_self d)
  have hfl : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
  rw [hfl] at hlast
  have hmul : p.rightCoeffEval z * x (Fin.last d) = 0 := by
    rw [rightCoeffEval_eq_sum_fin_add_pow hc hdeg z,
      Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j * p.coeff j), add_mul, hlast, neg_mul,
      add_neg_cancel]
  exact (mul_eq_zero.mp hmul).resolve_right hx_last_ne

/-- Over a division ring `D`, for $p \in D[X]$ with `p.coeff (d + 1) = 1` and `p.degree ≤ d + 1`,
the left spectrum of `Matrix.companion (d + 1) p` equals `{ z : D | p.rightCoeffEval z = 0 }`. -/
theorem leftEigenvalues_companion {D : Type*} [DivisionRing D] {d : ℕ} {p : D[X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) :
    (companion (d + 1) p).leftEigenvalues = { z : D | p.rightCoeffEval z = 0 } :=
  Set.ext fun z ↦ mem_leftEigenvalues_companion_iff hc hdeg z

/-- Monic corollary of `Matrix.leftEigenvalues_companion`. -/
theorem leftEigenvalues_companion_of_monic {D : Type*} [DivisionRing D] {d : ℕ} {p : D[X]}
    (hp : p.Monic) (hdeg : p.natDegree = d + 1) :
    (companion (d + 1) p).leftEigenvalues = { z : D | p.rightCoeffEval z = 0 } :=
  have h := coeff_and_degree_le_of_monic hp hdeg
  leftEigenvalues_companion h.1 h.2

end CompanionSpectra

/-! ### 2. Complex-adjoint characteristic polynomial and spectral-radius root bounds -/

section ComplexAdjointCharpoly

private def shiftPerm (d : ℕ) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last d) Fin.castSucc
  left_inv i := by refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
  right_inv i := by refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp

private lemma shiftPerm_castSucc (d : ℕ) (k : Fin d) : shiftPerm d k.castSucc = k.succ := by
  dsimp [shiftPerm]
  rw [Fin.lastCases_castSucc]

private lemma shiftPerm_last (d : ℕ) : shiftPerm d (Fin.last d) = 0 := by
  dsimp [shiftPerm]
  rw [Fin.lastCases_last]

private def upperRowZeroReal (d : ℕ) (t : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then t ^ j.1 else if i = j then 1 else 0

private lemma upperRowZeroReal_apply_zero (d : ℕ) (t : ℝ) (j : Fin (d + 1)) :
    upperRowZeroReal d t 0 j = t ^ j.1 := by
  simp [upperRowZeroReal]

private lemma upperRowZeroReal_apply_succ (d : ℕ) (t : ℝ) (k : Fin d) (j : Fin (d + 1)) :
    upperRowZeroReal d t k.succ j = if k.succ = j then 1 else 0 := by
  simp [upperRowZeroReal, Fin.succ_ne_zero k]

private lemma upperRowZeroReal_isUpperTriangular (d : ℕ) (t : ℝ) :
    (upperRowZeroReal d t).IsUpperTriangular := by
  intro i j hji
  dsimp only [id_eq] at hji
  by_cases hi : i = 0
  · subst hi
    exact absurd hji (Fin.not_lt_zero _)
  · simp [upperRowZeroReal, hi, Fin.ne_of_gt hji]

private lemma det_upperRowZeroReal (d : ℕ) (t : ℝ) : (upperRowZeroReal d t).det = 1 := by
  rw [det_of_isUpperTriangular (upperRowZeroReal_isUpperTriangular d t)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  by_cases hi : i = 0
  · subst hi
    simp [upperRowZeroReal]
  · simp [upperRowZeroReal, hi]

private lemma det_quatToComplex_map_coe_of_det_one {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U.det = 1) :
    ((U.map Quaternion.coe).quatToComplex).det = 1 := by
  rw [quatToComplex_map_coe, det_fromBlocks_zero₁₂]
  have hC : (U.map Complex.ofReal).det = 1 := by
    have hmap : U.map Complex.ofReal = (Complex.ofRealHom).mapMatrix U := rfl
    rw [hmap, ← RingHom.map_det, hU, map_one]
  rw [hC, mul_one]

private lemma det_quatToComplex_submatrix_perm_left {n : ℕ} (f : Equiv.Perm (Fin n))
    (N : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ((N.submatrix f id).quatToComplex).det = N.quatToComplex.det := by
  rw [quatToComplex_submatrix]
  have hid : Sum.map (id : Fin n → Fin n) (id : Fin n → Fin n) = id := by
    ext x
    rcases x with a | a <;> rfl
  have hperm : Sum.map (f : Fin n → Fin n) f = (f.sumCongr f : Equiv.Perm (Fin n ⊕ Fin n)) := by
    ext x
    rcases x with a | a <;> rfl
  rw [hid, hperm, det_permute, Equiv.Perm.sign_sumCongr]
  rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h <;> simp [h]

private lemma det_quatToComplex_submatrix_perm_right {n : ℕ} (f : Equiv.Perm (Fin n))
    (N : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ((N.submatrix id f).quatToComplex).det = N.quatToComplex.det := by
  rw [quatToComplex_submatrix]
  have hid : Sum.map (id : Fin n → Fin n) (id : Fin n → Fin n) = id := by
    ext x
    rcases x with a | a <;> rfl
  have hperm : Sum.map (f : Fin n → Fin n) f = (f.sumCongr f : Equiv.Perm (Fin n ⊕ Fin n)) := by
    ext x
    rcases x with a | a <;> rfl
  rw [hid, hperm, det_permute', Equiv.Perm.sign_sumCongr]
  rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h <;> simp [h]

private def blockFiberEquiv {n : ℕ} (b : Fin n ⊕ Fin n → Fin n) (k k' : Fin n)
    (hfib : ∀ x : Fin n ⊕ Fin n, b x = k' ↔ Sum.elim id id x = k) :
    Fin 1 ⊕ Fin 1 ≃ { x : Fin n ⊕ Fin n // b x = k' } where
  toFun := Sum.elim
    (fun _ ↦ ⟨Sum.inl k, (hfib (Sum.inl k)).mpr rfl⟩)
    (fun _ ↦ ⟨Sum.inr k, (hfib (Sum.inr k)).mpr rfl⟩)
  invFun x := match x.1 with
    | Sum.inl _ => Sum.inl 0
    | Sum.inr _ => Sum.inr 0
  left_inv := by rintro (a | a) <;> fin_cases a <;> rfl
  right_inv := by
    rintro ⟨a | a, ha⟩
    · have ha' : a = k := (hfib (Sum.inl a)).mp ha
      subst ha'
      rfl
    · have ha' : a = k := (hfib (Sum.inr a)).mp ha
      subst ha'
      rfl

private lemma det_toSquareBlock_quatToComplex {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (b : Fin n ⊕ Fin n → Fin n) (k k' : Fin n)
    (hfib : ∀ x : Fin n ⊕ Fin n, b x = k' ↔ Sum.elim id id x = k) :
    (Q.quatToComplex.toSquareBlock b k').det = ((Quaternion.normSq (Q k k) : ℝ) : ℂ) := by
  let e := blockFiberEquiv b k k' hfib
  have hsub : (Q.quatToComplex.toSquareBlock b k').submatrix e e =
      quatToComplex (Matrix.of fun _ _ : Fin 1 ↦ Q k k) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v <;>
      simp [e, blockFiberEquiv, toSquareBlock_def]
  rw [← det_submatrix_equiv_self e, hsub, det_quatToComplex_fin_one]

private lemma det_quatToComplex_of_isUpperTriangular {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (hQ : Q.IsUpperTriangular) :
    Q.quatToComplex.det = ∏ k : Fin n, ((Quaternion.normSq (Q k k) : ℝ) : ℂ) := by
  let b : Fin n ⊕ Fin n → Fin n := Sum.elim id id
  have hbt : Q.quatToComplex.BlockTriangular b := by
    intro x y hxy
    dsimp only [b] at hxy
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hxy
    · rw [quatToComplex_inl_inl, hQ hxy, Quaternion.cFst_zero]
    · rw [quatToComplex_inl_inr, hQ hxy, Quaternion.cSnd_zero]
    · rw [quatToComplex_inr_inl, hQ hxy, Quaternion.cSnd_zero, star_zero, neg_zero]
    · rw [quatToComplex_inr_inr, hQ hxy, Quaternion.cFst_zero, star_zero]
  rw [hbt.det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact det_toSquareBlock_quatToComplex Q b k k fun _ ↦ Iff.rfl

private lemma det_quatToComplex_of_isLowerTriangular {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (hQ : Q.IsLowerTriangular) :
    Q.quatToComplex.det = ∏ k : Fin n, ((Quaternion.normSq (Q k k) : ℝ) : ℂ) := by
  let b : Fin n ⊕ Fin n → Fin n := fun x ↦ Fin.rev (Sum.elim id id x)
  have hbt : Q.quatToComplex.BlockTriangular b := by
    intro x y hxy
    have hlt : Sum.elim id id x < Sum.elim id id y := Fin.rev_lt_rev.mp hxy
    rcases x with i | i <;> rcases y with j | j
    · rw [quatToComplex_inl_inl, hQ hlt, Quaternion.cFst_zero]
    · rw [quatToComplex_inl_inr, hQ hlt, Quaternion.cSnd_zero]
    · rw [quatToComplex_inr_inl, hQ hlt, Quaternion.cSnd_zero, star_zero, neg_zero]
    · rw [quatToComplex_inr_inr, hQ hlt, Quaternion.cFst_zero, star_zero]
  rw [hbt.det_fintype]
  have hterm : ∀ k' : Fin n,
      (Q.quatToComplex.toSquareBlock b k').det =
        ((Quaternion.normSq (Q (Fin.rev k') (Fin.rev k')) : ℝ) : ℂ) := fun k' ↦
    det_toSquareBlock_quatToComplex Q b (Fin.rev k') k' fun x ↦ by
      simp [b, Fin.rev_eq_iff, eq_comm]
  simp_rw [hterm]
  let revEquiv : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  exact Fintype.prod_equiv revEquiv
    (fun k' ↦ ((Quaternion.normSq (Q (Fin.rev k') (Fin.rev k')) : ℝ) : ℂ))
    (fun k ↦ ((Quaternion.normSq (Q k k) : ℝ) : ℂ)) fun _ ↦ rfl

private lemma quatToComplex_scalar_sub {n : ℕ} (t : ℝ) (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (Matrix.scalar (Fin n) (t : ℍ[ℝ]) - A).quatToComplex =
      Matrix.scalar (Fin n ⊕ Fin n) (t : ℂ) - A.quatToComplex := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> by_cases hij : i = j <;>
    simp [Matrix.scalar_apply, hij]

private lemma upperRowZeroReal_mul_charmat_row_succ {d : ℕ} (p : ℍ[ℝ][X]) (t : ℝ)
    (k : Fin d) (j : Fin (d + 1)) :
    ((upperRowZeroReal d t).map Quaternion.coe *
      (Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p)) k.succ j =
      (Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p) k.succ j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single k.succ]
  · rw [Matrix.map_apply, upperRowZeroReal_apply_succ, ite_eq_left rfl, Quaternion.coe_one,
      one_mul]
  · intro r hr
    rw [Matrix.map_apply, upperRowZeroReal_apply_succ, ite_eq_right hr.symm, Quaternion.coe_zero,
      zero_mul]

private lemma upperRowZeroReal_mul_charmat_row_zero_castSucc {d : ℕ} (p : ℍ[ℝ][X]) (t : ℝ)
    (k : Fin d) :
    ((upperRowZeroReal d t).map Quaternion.coe *
      (Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p)) 0 k.castSucc = 0 := by
  have hM : ∀ r : Fin (d + 1),
      (Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p) r k.castSucc =
        (if r = k.castSucc then (t : ℍ[ℝ]) else 0) -
          (if r = k.succ then (1 : ℍ[ℝ]) else 0) := fun r ↦ by
    rw [Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply, companion_castSucc_apply, eq_comm]
  rw [Matrix.mul_apply]
  have hterm : ∀ r : Fin (d + 1),
      ((upperRowZeroReal d t).map Quaternion.coe) 0 r *
        (Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p) r k.castSucc =
        (if r = k.castSucc then ((t ^ r.1 : ℝ) : ℍ[ℝ]) * (t : ℍ[ℝ]) else 0) -
          (if r = k.succ then ((t ^ r.1 : ℝ) : ℍ[ℝ]) else 0) := fun r ↦ by
    have hu : ((upperRowZeroReal d t).map Quaternion.coe) 0 r = ((t ^ r.1 : ℝ) : ℍ[ℝ]) := by
      rw [Matrix.map_apply, upperRowZeroReal_apply_zero]
    rw [hu, hM r, mul_sub]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, Fin.val_castSucc, Fin.val_succ]
  rw [← Quaternion.coe_mul, ← pow_succ, sub_self]

private lemma upperRowZeroReal_mul_charmat_row_zero_last {d : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) (t : ℝ) :
    ((upperRowZeroReal d t).map Quaternion.coe *
      (Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p)) 0 (Fin.last d) =
      p.eval (t : ℍ[ℝ]) := by
  have hM : ∀ r : Fin (d + 1),
      (Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p) r (Fin.last d) =
        (if r = Fin.last d then (t : ℍ[ℝ]) else 0) + p.coeff r.1 := fun r ↦ by
    rw [Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply, companion_last_apply, eq_comm,
      sub_neg_eq_add]
  rw [Matrix.mul_apply]
  have hterm : ∀ r : Fin (d + 1),
      ((upperRowZeroReal d t).map Quaternion.coe) 0 r *
        (Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p) r (Fin.last d) =
        (if r = Fin.last d then ((t ^ r.1 : ℝ) : ℍ[ℝ]) * (t : ℍ[ℝ]) else 0) +
          p.coeff r.1 * (t : ℍ[ℝ]) ^ r.1 := fun r ↦ by
    have hu : ((upperRowZeroReal d t).map Quaternion.coe) 0 r = ((t ^ r.1 : ℝ) : ℍ[ℝ]) := by
      rw [Matrix.map_apply, upperRowZeroReal_apply_zero]
    rw [hu, hM r, mul_add, mul_ite, mul_zero, ← Quaternion.coe_pow,
      Quaternion.coe_commutes (t ^ r.1) (p.coeff r.1)]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, Fin.val_last]
  rw [← Quaternion.coe_mul, ← pow_succ, Quaternion.coe_pow, add_comm]
  exact (eval_eq_sum_fin_add_pow hc hdeg (t : ℍ[ℝ])).symm

private lemma shifted_upperRowZeroReal_mul_charmat_spec {d : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) (t : ℝ) :
    (((upperRowZeroReal d t).map Quaternion.coe *
      (Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p)).submatrix
        (shiftPerm d) id).IsUpperTriangular ∧
      (∀ k : Fin d,
        (((upperRowZeroReal d t).map Quaternion.coe *
          (Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p)).submatrix
            (shiftPerm d) id) k.castSucc k.castSucc = -1) ∧
      (((upperRowZeroReal d t).map Quaternion.coe *
        (Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p)).submatrix
          (shiftPerm d) id) (Fin.last d) (Fin.last d) = p.eval (t : ℍ[ℝ]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hji
    dsimp only [id_eq] at hji
    revert hji
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> intro hji
    · have hj_lt : j.1 < d := by simpa [Fin.val_last] using Fin.lt_def.mp hji
      let k : Fin d := ⟨j.1, hj_lt⟩
      have hj_eq : j = k.castSucc := rfl
      rw [hj_eq, Matrix.submatrix_apply, id_eq, shiftPerm_last]
      exact upperRowZeroReal_mul_charmat_row_zero_castSucc p t k
    · rw [Matrix.submatrix_apply, id_eq, shiftPerm_castSucc, upperRowZeroReal_mul_charmat_row_succ]
      have hjk_lt : j.1 < k.1 := Fin.lt_def.mp hji
      have hj_lt_d : j.1 < d := Nat.lt_trans hjk_lt k.2
      let m : Fin d := ⟨j.1, hj_lt_d⟩
      have hj_eq : j = m.castSucc := rfl
      have hne_diag : k.succ ≠ m.castSucc :=
        Fin.ne_of_gt (Nat.lt_trans hjk_lt (Nat.lt_succ_self k.1))
      have hne_sub : k.succ ≠ m.succ := Fin.succ_inj.ne.mpr (Fin.ne_of_gt hjk_lt)
      rw [hj_eq, Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply_ne _ hne_diag,
        companion_castSucc_apply, ite_eq_right hne_sub, sub_zero]
  · intro k
    rw [Matrix.submatrix_apply, id_eq, shiftPerm_castSucc, upperRowZeroReal_mul_charmat_row_succ]
    have hne : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne.symm
    rw [Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply_ne _ hne,
      companion_castSucc_apply, ite_eq_left rfl, zero_sub]
  · rw [Matrix.submatrix_apply, id_eq, shiftPerm_last]
    exact upperRowZeroReal_mul_charmat_row_zero_last hc hdeg t

private lemma eval_charpoly_quatToComplex_companion_of_real {d : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) (t : ℝ) :
    ((companion (d + 1) p).quatToComplex.charpoly).eval (t : ℂ) =
      (p.quatNormPoly.map (algebraMap ℝ ℂ)).eval (t : ℂ) := by
  let M := Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p
  let Uq := (upperRowZeroReal d t).map Quaternion.coe
  let N := Uq * M
  let N' := N.submatrix (shiftPerm d) id
  obtain ⟨htri, hdiag_cast, hdiag_last⟩ := shifted_upperRowZeroReal_mul_charmat_spec hc hdeg t
  have hdetU : Uq.quatToComplex.det = 1 :=
    det_quatToComplex_map_coe_of_det_one (upperRowZeroReal d t) (det_upperRowZeroReal d t)
  have hdetN' : N'.quatToComplex.det =
      ((Quaternion.normSq (p.eval (t : ℍ[ℝ])) : ℝ) : ℂ) := by
    rw [det_quatToComplex_of_isUpperTriangular N' htri, Fin.prod_univ_castSucc]
    have hprod : ∏ k : Fin d, ((Quaternion.normSq (N' k.castSucc k.castSucc) : ℝ) : ℂ) = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ ?_
      dsimp only [N', N, Uq, M]
      rw [hdiag_cast k, Quaternion.normSq_neg, map_one, Complex.ofReal_one]
    rw [hprod, one_mul]
    dsimp only [N', N, Uq, M]
    rw [hdiag_last]
  have hevalC : ((p.quatNormPoly.eval t : ℝ) : ℂ) =
      (p.quatNormPoly.map (algebraMap ℝ ℂ)).eval (t : ℂ) := by
    rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_hom]
  rw [Matrix.eval_charpoly, ← quatToComplex_scalar_sub]
  calc
    M.quatToComplex.det = 1 * M.quatToComplex.det := (one_mul _).symm
    _ = Uq.quatToComplex.det * M.quatToComplex.det := by rw [hdetU]
    _ = N.quatToComplex.det := by rw [← Matrix.det_mul, ← quatToComplex_mul]
    _ = N'.quatToComplex.det := (det_quatToComplex_submatrix_perm_left (shiftPerm d) N).symm
    _ = ((Quaternion.normSq (p.eval (t : ℍ[ℝ])) : ℝ) : ℂ) := hdetN'
    _ = ((p.quatNormPoly.eval t : ℝ) : ℂ) := by rw [Polynomial.eval_quatNormPoly_coe_real]
    _ = (p.quatNormPoly.map (algebraMap ℝ ℂ)).eval (t : ℂ) := hevalC

private lemma eval_charpoly_quatToComplex_transpose_companion_of_real {d : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) (t : ℝ) :
    (((companion (d + 1) p)ᵀ).quatToComplex.charpoly).eval (t : ℂ) =
      (p.quatNormPoly.map (algebraMap ℝ ℂ)).eval (t : ℂ) := by
  let M := Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p
  let Uq := (upperRowZeroReal d t).map Quaternion.coe
  let N := Uq * M
  let N' := N.submatrix (shiftPerm d) id
  obtain ⟨htri, hdiag_cast, hdiag_last⟩ := shifted_upperRowZeroReal_mul_charmat_spec hc hdeg t
  have hMt : Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - (companion (d + 1) p)ᵀ = Mᵀ := by
    change Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - (companion (d + 1) p)ᵀ =
      (Matrix.scalar (Fin (d + 1)) (t : ℍ[ℝ]) - companion (d + 1) p)ᵀ
    rw [transpose_sub, Matrix.scalar_apply, Matrix.diagonal_transpose]
  have hNt : Mᵀ * Uqᵀ = Nᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, transpose_apply]
    dsimp only [N]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [transpose_apply, transpose_apply]
    change M r i * ((upperRowZeroReal d t j r : ℝ) : ℍ[ℝ]) =
      ((upperRowZeroReal d t j r : ℝ) : ℍ[ℝ]) * M r i
    exact (Quaternion.coe_commutes (upperRowZeroReal d t j r) (M r i)).symm
  have hN't : (Nᵀ).submatrix id (shiftPerm d) = N'ᵀ := rfl
  have hlow : (N'ᵀ).IsLowerTriangular := htri.transpose
  have hdetUt : (Uqᵀ).quatToComplex.det = 1 := by
    have hUt : Uqᵀ = ((upperRowZeroReal d t)ᵀ).map Quaternion.coe := by
      dsimp only [Uq]
      rw [← Matrix.transpose_map]
    rw [hUt]
    refine det_quatToComplex_map_coe_of_det_one ((upperRowZeroReal d t)ᵀ) ?_
    rw [det_transpose, det_upperRowZeroReal]
  have hdetN't : (N'ᵀ).quatToComplex.det =
      ((Quaternion.normSq (p.eval (t : ℍ[ℝ])) : ℝ) : ℂ) := by
    rw [det_quatToComplex_of_isLowerTriangular (N'ᵀ) hlow, Fin.prod_univ_castSucc]
    have hprod : ∏ k : Fin d,
        ((Quaternion.normSq ((N'ᵀ) k.castSucc k.castSucc) : ℝ) : ℂ) = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [transpose_apply]
      dsimp only [N', N, Uq, M]
      rw [hdiag_cast k, Quaternion.normSq_neg, map_one, Complex.ofReal_one]
    rw [hprod, one_mul, transpose_apply]
    dsimp only [N', N, Uq, M]
    rw [hdiag_last]
  have hevalC : ((p.quatNormPoly.eval t : ℝ) : ℂ) =
      (p.quatNormPoly.map (algebraMap ℝ ℂ)).eval (t : ℂ) := by
    rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_hom]
  rw [Matrix.eval_charpoly, ← quatToComplex_scalar_sub, hMt]
  calc
    (Mᵀ).quatToComplex.det = (Mᵀ).quatToComplex.det * 1 := (mul_one _).symm
    _ = (Mᵀ).quatToComplex.det * (Uqᵀ).quatToComplex.det := by rw [hdetUt]
    _ = (Nᵀ).quatToComplex.det := by rw [← Matrix.det_mul, ← quatToComplex_mul, hNt]
    _ = (N'ᵀ).quatToComplex.det := by
      rw [← hN't]
      exact (det_quatToComplex_submatrix_perm_right (shiftPerm d) (Nᵀ)).symm
    _ = ((Quaternion.normSq (p.eval (t : ℍ[ℝ])) : ℝ) : ℂ) := hdetN't
    _ = ((p.quatNormPoly.eval t : ℝ) : ℂ) := by rw [Polynomial.eval_quatNormPoly_coe_real]
    _ = (p.quatNormPoly.map (algebraMap ℝ ℂ)).eval (t : ℂ) := hevalC

private lemma eq_one_of_coeff_zero_eq_one_of_degree_le_zero {R : Type*} [Semiring R] {p : R[X]}
    (hc : p.coeff 0 = 1) (hdeg : p.degree ≤ (0 : ℕ)) : p = 1 := by
  ext k
  cases k with
  | zero => rw [hc, AddMonoidAlgebra.coeff_one_zero]
  | succ m =>
    have hlt : p.degree < (m + 1 : ℕ) :=
      lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr (Nat.succ_pos m))
    rw [coeff_eq_zero_of_degree_lt hlt, Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]

private lemma charpoly_quatToComplex_eq_of_eval_real_eq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℍ[ℝ]} {p : ℍ[ℝ][X]}
    (h : ∀ t : ℝ, (A.quatToComplex.charpoly).eval (t : ℂ) =
      (p.quatNormPoly.map (algebraMap ℝ ℂ)).eval (t : ℂ)) :
    A.quatToComplex.charpoly = p.quatNormPoly.map (algebraMap ℝ ℂ) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
  rintro _ ⟨t, rfl⟩
  exact h t

/-- For any $n \in \mathbb{N}$ and $p \in \mathbb{H}[X]$ with `p.coeff n = 1` and `p.degree ≤ n`,
the complex characteristic polynomial of `(Matrix.companion n p).quatToComplex` equals
`p.quatNormPoly.map (algebraMap ℝ ℂ)`. -/
theorem charpoly_quatToComplex_companion (n : ℕ) {p : ℍ[ℝ][X]} (hc : p.coeff n = 1)
    (hdeg : p.degree ≤ (n : ℕ)) :
    (companion n p).quatToComplex.charpoly = p.quatNormPoly.map (algebraMap ℝ ℂ) := by
  cases n with
  | zero =>
    have hp1 : p = 1 := eq_one_of_coeff_zero_eq_one_of_degree_le_zero hc hdeg
    rw [hp1, quatNormPoly_one, Polynomial.map_one, Matrix.charpoly_isEmpty]
  | succ d =>
    exact charpoly_quatToComplex_eq_of_eval_real_eq
      (eval_charpoly_quatToComplex_companion_of_real hc hdeg)

/-- Monic corollary of `Matrix.charpoly_quatToComplex_companion`. -/
theorem charpoly_quatToComplex_companion_of_monic (n : ℕ) {p : ℍ[ℝ][X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) :
    (companion n p).quatToComplex.charpoly = p.quatNormPoly.map (algebraMap ℝ ℂ) :=
  have h := coeff_and_degree_le_of_monic hp hdeg
  charpoly_quatToComplex_companion n h.1 h.2

/-- For any $n \in \mathbb{N}$ and $p \in \mathbb{H}[X]$ with `p.coeff n = 1` and `p.degree ≤ n`,
the complex characteristic polynomial of `((Matrix.companion n p)ᵀ).quatToComplex` equals
`p.quatNormPoly.map (algebraMap ℝ ℂ)`. -/
theorem charpoly_quatToComplex_transpose_companion (n : ℕ) {p : ℍ[ℝ][X]} (hc : p.coeff n = 1)
    (hdeg : p.degree ≤ (n : ℕ)) :
    ((companion n p)ᵀ).quatToComplex.charpoly = p.quatNormPoly.map (algebraMap ℝ ℂ) := by
  cases n with
  | zero =>
    have hp1 : p = 1 := eq_one_of_coeff_zero_eq_one_of_degree_le_zero hc hdeg
    rw [hp1, quatNormPoly_one, Polynomial.map_one, Matrix.charpoly_isEmpty]
  | succ d =>
    exact charpoly_quatToComplex_eq_of_eval_real_eq
      (eval_charpoly_quatToComplex_transpose_companion_of_real hc hdeg)

/-- Monic corollary of `Matrix.charpoly_quatToComplex_transpose_companion`. -/
theorem charpoly_quatToComplex_transpose_companion_of_monic (n : ℕ) {p : ℍ[ℝ][X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) :
    ((companion n p)ᵀ).quatToComplex.charpoly = p.quatNormPoly.map (algebraMap ℝ ℂ) :=
  have h := coeff_and_degree_le_of_monic hp hdeg
  charpoly_quatToComplex_transpose_companion n h.1 h.2

private lemma stdUpperHalfRep_eq_mk_norm_im (z : ℍ[ℝ]) :
    Quaternion.stdUpperHalfRep z = ⟨z.re, ‖z.im‖⟩ := by
  apply Complex.ext
  · exact Quaternion.re_stdUpperHalfRep z
  · rw [Quaternion.im_stdUpperHalfRep]
    have him : ‖z.im‖ * ‖z.im‖ = z.imI ^ 2 + z.imJ ^ 2 + z.imK ^ 2 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp
    rw [← him, Real.sqrt_mul_self (norm_nonneg z.im)]

/-- If `z : ℍ[ℝ]` satisfies `p.eval z = 0` for `p : ℍ[ℝ][X]` with `p.coeff n = 1` and
`p.degree ≤ n`, then `(Quaternion.stdUpperHalfRep z : ℍ[ℝ])` is a right eigenvalue of
`Matrix.companion n p`. -/
theorem coeComplex_stdUpperHalfRep_mem_rightEigenvalues_companion_of_eval_eq_zero {n : ℕ}
    {p : ℍ[ℝ][X]} (hc : p.coeff n = 1) (hdeg : p.degree ≤ (n : ℕ)) {z : ℍ[ℝ]}
    (hz : p.eval z = 0) :
    ((Quaternion.stdUpperHalfRep z : ℂ) : ℍ[ℝ]) ∈ (companion n p).rightEigenvalues := by
  rw [mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly,
    charpoly_quatToComplex_companion n hc hdeg, stdUpperHalfRep_eq_mk_norm_im]
  exact isRoot_quatNormPoly_of_eval_eq_zero hz

/-- If `z : ℍ[ℝ]` satisfies `p.rightCoeffEval z = 0` for `p : ℍ[ℝ][X]` with `p.coeff n = 1` and
`p.degree ≤ n`, then `(Quaternion.stdUpperHalfRep z : ℍ[ℝ])` is a right eigenvalue of
`Matrix.companion n p`. -/
theorem coeComplex_stdUpperHalfRep_mem_rightEigenvalues_companion_of_rightCoeffEval_eq_zero
    {n : ℕ} {p : ℍ[ℝ][X]} (hc : p.coeff n = 1) (hdeg : p.degree ≤ (n : ℕ)) {z : ℍ[ℝ]}
    (hz : p.rightCoeffEval z = 0) :
    ((Quaternion.stdUpperHalfRep z : ℂ) : ℍ[ℝ]) ∈ (companion n p).rightEigenvalues := by
  rw [mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly,
    charpoly_quatToComplex_companion n hc hdeg, stdUpperHalfRep_eq_mk_norm_im]
  exact isRoot_quatNormPoly_of_rightCoeffEval_eq_zero hz

private lemma coeComplex_stdUpperHalfRep_mem_transpose_eval {n : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff n = 1) (hdeg : p.degree ≤ (n : ℕ)) {z : ℍ[ℝ]} (hz : p.eval z = 0) :
    ((Quaternion.stdUpperHalfRep z : ℂ) : ℍ[ℝ]) ∈ ((companion n p)ᵀ).rightEigenvalues := by
  rw [mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly,
    charpoly_quatToComplex_transpose_companion n hc hdeg, stdUpperHalfRep_eq_mk_norm_im]
  exact isRoot_quatNormPoly_of_eval_eq_zero hz

private lemma coeComplex_stdUpperHalfRep_mem_transpose_rightCoeffEval {n : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff n = 1) (hdeg : p.degree ≤ (n : ℕ)) {z : ℍ[ℝ]}
    (hz : p.rightCoeffEval z = 0) :
    ((Quaternion.stdUpperHalfRep z : ℂ) : ℍ[ℝ]) ∈ ((companion n p)ᵀ).rightEigenvalues := by
  rw [mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly,
    charpoly_quatToComplex_transpose_companion n hc hdeg, stdUpperHalfRep_eq_mk_norm_im]
  exact isRoot_quatNormPoly_of_rightCoeffEval_eq_zero hz

/-- Every `Polynomial.eval` root `z : ℍ[ℝ]` of `p : ℍ[ℝ][X]` with `p.coeff n = 1` and
`p.degree ≤ n` belongs to `(Matrix.companion n p).rightEigenvalues`. -/
theorem mem_rightEigenvalues_companion_of_eval_eq_zero {n : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff n = 1) (hdeg : p.degree ≤ (n : ℕ)) {z : ℍ[ℝ]} (hz : p.eval z = 0) :
    z ∈ (companion n p).rightEigenvalues :=
  (mem_rightEigenvalues_iff_of_isQuatSimilar _
    (Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep z)).mpr
    (coeComplex_stdUpperHalfRep_mem_rightEigenvalues_companion_of_eval_eq_zero hc hdeg hz)

/-- Every `Polynomial.rightCoeffEval` root `z : ℍ[ℝ]` of `p : ℍ[ℝ][X]` with `p.coeff n = 1` and
`p.degree ≤ n` belongs to `(Matrix.companion n p).rightEigenvalues`. -/
theorem mem_rightEigenvalues_companion_of_rightCoeffEval_eq_zero {n : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff n = 1) (hdeg : p.degree ≤ (n : ℕ)) {z : ℍ[ℝ]}
    (hz : p.rightCoeffEval z = 0) :
    z ∈ (companion n p).rightEigenvalues :=
  (mem_rightEigenvalues_iff_of_isQuatSimilar _
    (Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep z)).mpr
    (coeComplex_stdUpperHalfRep_mem_rightEigenvalues_companion_of_rightCoeffEval_eq_zero
      hc hdeg hz)

/-- Every `Polynomial.rightCoeffEval` root `z : ℍ[ℝ]` of `p : ℍ[ℝ][X]` with `p.coeff n = 1` and
`p.degree ≤ n` belongs to `((Matrix.companion n p)ᵀ).rightEigenvalues`. -/
theorem mem_rightEigenvalues_transpose_companion_of_rightCoeffEval_eq_zero {n : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff n = 1) (hdeg : p.degree ≤ (n : ℕ)) {z : ℍ[ℝ]}
    (hz : p.rightCoeffEval z = 0) :
    z ∈ ((companion n p)ᵀ).rightEigenvalues :=
  (mem_rightEigenvalues_iff_of_isQuatSimilar _
    (Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep z)).mpr
    (coeComplex_stdUpperHalfRep_mem_transpose_rightCoeffEval hc hdeg hz)

/-- Spectral-radius root bound for `Matrix.companion n p` under `Polynomial.eval`. -/
theorem norm_le_quatRightSpectralRadius_companion_of_eval_eq_zero {n : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff n = 1) (hdeg : p.degree ≤ (n : ℕ)) {z : ℍ[ℝ]} (hz : p.eval z = 0) :
    ‖z‖ ≤ (companion n p).quatRightSpectralRadius :=
  norm_le_quatRightSpectralRadius _
    (mem_rightEigenvalues_companion_of_eval_eq_zero hc hdeg hz)

/-- Spectral-radius root bound for `Matrix.companion n p` under `Polynomial.rightCoeffEval`. -/
theorem norm_le_quatRightSpectralRadius_companion_of_rightCoeffEval_eq_zero {n : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff n = 1) (hdeg : p.degree ≤ (n : ℕ)) {z : ℍ[ℝ]}
    (hz : p.rightCoeffEval z = 0) :
    ‖z‖ ≤ (companion n p).quatRightSpectralRadius :=
  norm_le_quatRightSpectralRadius _
    (mem_rightEigenvalues_companion_of_rightCoeffEval_eq_zero hc hdeg hz)

/-- Monic corollary of `Matrix.norm_le_quatRightSpectralRadius_companion_of_eval_eq_zero`. -/
theorem norm_le_quatRightSpectralRadius_companion_of_monic_of_eval {n : ℕ} {p : ℍ[ℝ][X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) {z : ℍ[ℝ]} (hz : p.eval z = 0) :
    ‖z‖ ≤ (companion n p).quatRightSpectralRadius :=
  have h := coeff_and_degree_le_of_monic hp hdeg
  norm_le_quatRightSpectralRadius_companion_of_eval_eq_zero h.1 h.2 hz

/-- Monic corollary of
`Matrix.norm_le_quatRightSpectralRadius_companion_of_rightCoeffEval_eq_zero`. -/
theorem norm_le_quatRightSpectralRadius_companion_of_monic_of_rightCoeffEval {n : ℕ} {p : ℍ[ℝ][X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) {z : ℍ[ℝ]} (hz : p.rightCoeffEval z = 0) :
    ‖z‖ ≤ (companion n p).quatRightSpectralRadius :=
  have h := coeff_and_degree_le_of_monic hp hdeg
  norm_le_quatRightSpectralRadius_companion_of_rightCoeffEval_eq_zero h.1 h.2 hz

/-- Spectral-radius root bound for `(Matrix.companion n p)ᵀ` under `Polynomial.eval`. -/
theorem norm_le_quatRightSpectralRadius_transpose_companion_of_eval_eq_zero {n : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff n = 1) (hdeg : p.degree ≤ (n : ℕ)) {z : ℍ[ℝ]} (hz : p.eval z = 0) :
    ‖z‖ ≤ ((companion n p)ᵀ).quatRightSpectralRadius :=
  norm_le_quatRightSpectralRadius _
    ((mem_rightEigenvalues_iff_of_isQuatSimilar _
      (Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep z)).mpr
      (coeComplex_stdUpperHalfRep_mem_transpose_eval hc hdeg hz))

/-- Spectral-radius root bound for `(Matrix.companion n p)ᵀ` under `Polynomial.rightCoeffEval`. -/
theorem norm_le_quatRightSpectralRadius_transpose_companion_of_rightCoeffEval_eq_zero {n : ℕ}
    {p : ℍ[ℝ][X]} (hc : p.coeff n = 1) (hdeg : p.degree ≤ (n : ℕ)) {z : ℍ[ℝ]}
    (hz : p.rightCoeffEval z = 0) :
    ‖z‖ ≤ ((companion n p)ᵀ).quatRightSpectralRadius :=
  norm_le_quatRightSpectralRadius _
    (mem_rightEigenvalues_transpose_companion_of_rightCoeffEval_eq_zero hc hdeg hz)

end ComplexAdjointCharpoly

/-! ### 3. Diagonal scaling and reusable block spectral-norm identities -/

section DiagonalScaling

/-- Over a division ring `D`, multiplying `Matrix.diagonal w` on the right by
`Matrix.diagonal (fun i ↦ (w i)⁻¹)` yields `1` whenever every `w i` is nonzero. -/
theorem diagonal_mul_diagonal_inv_of_ne_zero {n D : Type*} [Fintype n] [DecidableEq n]
    [DivisionRing D] {w : n → D} (hw : ∀ i, w i ≠ 0) :
    Matrix.diagonal w * Matrix.diagonal (fun i ↦ (w i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    simp [mul_inv_cancel₀ (hw i)]
  · simp [h]

/-- Over a division ring `D`, multiplying `Matrix.diagonal (fun i ↦ (w i)⁻¹)` on the right by
`Matrix.diagonal w` yields `1` whenever every `w i` is nonzero. -/
theorem diagonal_inv_mul_diagonal_of_ne_zero {n D : Type*} [Fintype n] [DecidableEq n]
    [DivisionRing D] {w : n → D} (hw : ∀ i, w i ≠ 0) :
    Matrix.diagonal (fun i ↦ (w i)⁻¹) * Matrix.diagonal w = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    simp [inv_mul_cancel₀ (hw i)]
  · simp [h]

/-- Over a division ring `D`, `Matrix.diagonal w` is a unit whenever every `w i` is nonzero. -/
theorem isUnit_diagonal_of_forall_ne_zero {n D : Type*} [Fintype n] [DecidableEq n]
    [DivisionRing D] {w : n → D} (hw : ∀ i, w i ≠ 0) :
    IsUnit (Matrix.diagonal w) :=
  ⟨⟨Matrix.diagonal w, Matrix.diagonal (fun i ↦ (w i)⁻¹),
    diagonal_mul_diagonal_inv_of_ne_zero hw, diagonal_inv_mul_diagonal_of_ne_zero hw⟩, rfl⟩

/-- Entrywise formula for `(Matrix.diagonal w)⁻¹.map Quaternion.coe` when `w : n → ℝ` has
nonzero entries. -/
theorem inv_diagonal_map_coe {n : Type*} [Fintype n] [DecidableEq n] {w : n → ℝ}
    (hw : ∀ i, w i ≠ 0) :
    (Matrix.diagonal w)⁻¹.map Quaternion.coe = Matrix.diagonal (fun i ↦ ((w i)⁻¹ : ℍ[ℝ])) := by
  have hinv : (Matrix.diagonal w)⁻¹ = Matrix.diagonal (fun i ↦ (w i)⁻¹) :=
    Matrix.inv_eq_left_inv (diagonal_inv_mul_diagonal_of_ne_zero hw)
  rw [hinv, Matrix.diagonal_map Quaternion.coe_zero]
  refine Matrix.ext fun i j ↦ ?_
  by_cases h : i = j <;> simp [h]

/-- Over `ℍ[ℝ]`, conjugating `(Matrix.companion (d + 1) p)ᵀ` by a positive real diagonal matrix
`Matrix.diagonal w` preserves its left eigenvalues, which equal `{ z : ℍ[ℝ] | p.eval z = 0 }`. -/
theorem leftEigenvalues_inv_conj_diagonal_transpose_companion {d : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ))
    {w : Fin (d + 1) → ℝ} (hw : ∀ i, 0 < w i) :
    ((Matrix.diagonal w)⁻¹.map Quaternion.coe * (companion (d + 1) p)ᵀ *
      (Matrix.diagonal w).map Quaternion.coe).leftEigenvalues = { z : ℍ[ℝ] | p.eval z = 0 } :=
  leftEigenvalues_inv_conj_real_transpose_companion hc hdeg
    (isUnit_diagonal_of_forall_ne_zero fun i ↦ (hw i).ne')

/-- Monic corollary of `Matrix.leftEigenvalues_inv_conj_diagonal_transpose_companion`. -/
theorem leftEigenvalues_inv_conj_diagonal_transpose_companion_of_monic {d : ℕ} {p : ℍ[ℝ][X]}
    (hp : p.Monic) (hdeg : p.natDegree = d + 1)
    {w : Fin (d + 1) → ℝ} (hw : ∀ i, 0 < w i) :
    ((Matrix.diagonal w)⁻¹.map Quaternion.coe * (companion (d + 1) p)ᵀ *
      (Matrix.diagonal w).map Quaternion.coe).leftEigenvalues = { z : ℍ[ℝ] | p.eval z = 0 } :=
  have h := coeff_and_degree_le_of_monic hp hdeg
  leftEigenvalues_inv_conj_diagonal_transpose_companion h.1 h.2 hw

/-- Left-eigenvalue preservation for `diag(w⁻¹) * (companion (d + 1) p)ᵀ * diag(w)` with nonzero
real weights `w : Fin (d + 1) → ℝ`. -/
theorem leftEigenvalues_diagInv_mul_transpose_companion_mul_diag {d : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ))
    {w : Fin (d + 1) → ℝ} (hw : ∀ i, w i ≠ 0) :
    (Matrix.diagonal (fun i ↦ ((w i)⁻¹ : ℍ[ℝ])) * (companion (d + 1) p)ᵀ *
      Matrix.diagonal (fun i ↦ (w i : ℍ[ℝ]))).leftEigenvalues =
      { z : ℍ[ℝ] | p.eval z = 0 } := by
  have h1 : (Matrix.diagonal w)⁻¹.map Quaternion.coe =
      Matrix.diagonal (fun i ↦ ((w i)⁻¹ : ℍ[ℝ])) := inv_diagonal_map_coe hw
  have h2 : (Matrix.diagonal w).map Quaternion.coe = Matrix.diagonal (fun i ↦ (w i : ℍ[ℝ])) := by
    rw [Matrix.diagonal_map Quaternion.coe_zero]
  rw [← h1, ← h2]
  exact leftEigenvalues_inv_conj_real_transpose_companion hc hdeg
    (isUnit_diagonal_of_forall_ne_zero hw)

/-- Left-eigenvalue preservation for `diag(w⁻¹) * Matrix.companion (d + 1) p * diag(w)` with
nonzero real weights `w : Fin (d + 1) → ℝ`. -/
theorem leftEigenvalues_diagInv_mul_companion_mul_diag {d : ℕ} {p : ℍ[ℝ][X]}
    (hc : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ))
    {w : Fin (d + 1) → ℝ} (hw : ∀ i, w i ≠ 0) :
    (Matrix.diagonal (fun i ↦ ((w i)⁻¹ : ℍ[ℝ])) * companion (d + 1) p *
      Matrix.diagonal (fun i ↦ (w i : ℍ[ℝ]))).leftEigenvalues =
      { z : ℍ[ℝ] | p.rightCoeffEval z = 0 } := by
  have h1 : (Matrix.diagonal w)⁻¹.map Quaternion.coe =
      Matrix.diagonal (fun i ↦ ((w i)⁻¹ : ℍ[ℝ])) := inv_diagonal_map_coe hw
  have h2 : (Matrix.diagonal w).map Quaternion.coe = Matrix.diagonal (fun i ↦ (w i : ℍ[ℝ])) := by
    rw [Matrix.diagonal_map Quaternion.coe_zero]
  rw [← h1, ← h2, leftEigenvalues_inv_conj_real _ (isUnit_diagonal_of_forall_ne_zero hw),
    leftEigenvalues_companion hc hdeg]

/-- Explicit entrywise formula for the diagonal similarity conjugation
`diag(w⁻¹) * Matrix.companion (d + 1) p * diag(w)` over `ℍ[ℝ]`. -/
theorem diagInv_mul_companion_mul_diag {d : ℕ} (p : ℍ[ℝ][X]) (w : Fin (d + 1) → ℝ)
    (i j : Fin (d + 1)) :
    (Matrix.diagonal (fun k ↦ ((w k)⁻¹ : ℍ[ℝ])) * companion (d + 1) p *
        Matrix.diagonal (fun k ↦ (w k : ℍ[ℝ]))) i j =
      if j.1 + 1 < d + 1 then
        (if i.1 = j.1 + 1 then ((w j / w i : ℝ) : ℍ[ℝ]) else 0)
      else
        -((w (Fin.last d) / w i : ℝ) : ℍ[ℝ]) * p.coeff i.1 := by
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, companion_apply]
  split_ifs with hj hi
  · rw [one_mul, ← Quaternion.coe_inv, ← Quaternion.coe_mul, mul_comm (w i)⁻¹, ← div_eq_mul_inv]
  · simp
  · have hlast : j = Fin.last d := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hlast, neg_mul, mul_neg, (Quaternion.coe_commutes (w (Fin.last d)) (p.coeff i.1)).symm,
      ← mul_assoc, ← Quaternion.coe_inv, ← Quaternion.coe_mul, mul_comm (w i)⁻¹, ← div_eq_mul_inv,
      neg_mul]

/-- Non-final column formula for `diag(w⁻¹) * Matrix.companion (d + 1) p * diag(w)`. -/
theorem diagInv_mul_companion_mul_diag_castSucc {d : ℕ} (p : ℍ[ℝ][X]) (w : Fin (d + 1) → ℝ)
    (i : Fin (d + 1)) (j : Fin d) :
    (Matrix.diagonal (fun k ↦ ((w k)⁻¹ : ℍ[ℝ])) * companion (d + 1) p *
        Matrix.diagonal (fun k ↦ (w k : ℍ[ℝ]))) i j.castSucc =
      if i = j.succ then ((w j.castSucc / w j.succ : ℝ) : ℍ[ℝ]) else 0 := by
  rw [diagInv_mul_companion_mul_diag p w i j.castSucc, Fin.val_castSucc,
    ite_eq_left (Nat.add_lt_add_right j.2 1)]
  by_cases h : i = j.succ
  · subst h
    simp [Fin.val_succ]
  · have hne : i.1 ≠ j.1 + 1 := fun hv ↦ h (Fin.ext hv)
    rw [ite_eq_right hne, ite_eq_right h]

/-- Final column formula for `diag(w⁻¹) * Matrix.companion (d + 1) p * diag(w)`. -/
theorem diagInv_mul_companion_mul_diag_last {d : ℕ} (p : ℍ[ℝ][X]) (w : Fin (d + 1) → ℝ)
    (i : Fin (d + 1)) :
    (Matrix.diagonal (fun k ↦ ((w k)⁻¹ : ℍ[ℝ])) * companion (d + 1) p *
        Matrix.diagonal (fun k ↦ (w k : ℍ[ℝ]))) i (Fin.last d) =
      -((w (Fin.last d) / w i : ℝ) : ℍ[ℝ]) * p.coeff i.1 := by
  rw [diagInv_mul_companion_mul_diag p w i (Fin.last d), Fin.val_last,
    ite_eq_right (Nat.lt_irrefl (d + 1))]

/-- Explicit entrywise formula for the diagonal similarity conjugation
`diag(w⁻¹) * (Matrix.companion (d + 1) p)ᵀ * diag(w)` over `ℍ[ℝ]`. -/
theorem diagInv_mul_transpose_companion_mul_diag {d : ℕ} (p : ℍ[ℝ][X]) (w : Fin (d + 1) → ℝ)
    (i j : Fin (d + 1)) :
    (Matrix.diagonal (fun k ↦ ((w k)⁻¹ : ℍ[ℝ])) * (companion (d + 1) p)ᵀ *
        Matrix.diagonal (fun k ↦ (w k : ℍ[ℝ]))) i j =
      if i.1 + 1 < d + 1 then
        (if j.1 = i.1 + 1 then ((w j / w i : ℝ) : ℍ[ℝ]) else 0)
      else
        -((w j / w (Fin.last d) : ℝ) : ℍ[ℝ]) * p.coeff j.1 := by
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, transpose_apply, companion_apply]
  split_ifs with hi hj
  · rw [one_mul, ← Quaternion.coe_inv, ← Quaternion.coe_mul, mul_comm (w i)⁻¹, ← div_eq_mul_inv]
  · simp
  · have hlast : i = Fin.last d := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hlast, neg_mul, mul_neg, (Quaternion.coe_commutes (w j) (p.coeff j.1)).symm, ← mul_assoc,
      ← Quaternion.coe_inv, ← Quaternion.coe_mul, mul_comm (w (Fin.last d))⁻¹, ← div_eq_mul_inv,
      neg_mul]

/-- Non-final row formula for `diag(w⁻¹) * (Matrix.companion (d + 1) p)ᵀ * diag(w)`. -/
theorem diagInv_mul_transpose_companion_mul_diag_castSucc {d : ℕ} (p : ℍ[ℝ][X])
    (w : Fin (d + 1) → ℝ) (i : Fin d) (j : Fin (d + 1)) :
    (Matrix.diagonal (fun k ↦ ((w k)⁻¹ : ℍ[ℝ])) * (companion (d + 1) p)ᵀ *
        Matrix.diagonal (fun k ↦ (w k : ℍ[ℝ]))) i.castSucc j =
      if j = i.succ then ((w i.succ / w i.castSucc : ℝ) : ℍ[ℝ]) else 0 := by
  rw [diagInv_mul_transpose_companion_mul_diag p w i.castSucc j, Fin.val_castSucc,
    ite_eq_left (Nat.add_lt_add_right i.2 1)]
  by_cases h : j = i.succ
  · subst h
    simp [Fin.val_succ]
  · have hne : j.1 ≠ i.1 + 1 := fun hv ↦ h (Fin.ext hv)
    rw [ite_eq_right hne, ite_eq_right h]

/-- Final row formula for `diag(w⁻¹) * (Matrix.companion (d + 1) p)ᵀ * diag(w)`. -/
theorem diagInv_mul_transpose_companion_mul_diag_last {d : ℕ} (p : ℍ[ℝ][X])
    (w : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    (Matrix.diagonal (fun k ↦ ((w k)⁻¹ : ℍ[ℝ])) * (companion (d + 1) p)ᵀ *
        Matrix.diagonal (fun k ↦ (w k : ℍ[ℝ]))) (Fin.last d) j =
      -((w j / w (Fin.last d) : ℝ) : ℍ[ℝ]) * p.coeff j.1 := by
  rw [diagInv_mul_transpose_companion_mul_diag p w (Fin.last d) j, Fin.val_last,
    ite_eq_right (Nat.lt_irrefl (d + 1))]

/-- Similarity invariance of `rightEigenvalues` under diagonal conjugation
`diag(w⁻¹) * Matrix.companion (d + 1) p * diag(w)` with nonzero real weights `w`. -/
theorem rightEigenvalues_diagInv_mul_companion_mul_diag {d : ℕ} (p : ℍ[ℝ][X])
    {w : Fin (d + 1) → ℝ} (hw : ∀ i, w i ≠ 0) :
    (Matrix.diagonal (fun k ↦ ((w k)⁻¹ : ℍ[ℝ])) * companion (d + 1) p *
        Matrix.diagonal (fun k ↦ (w k : ℍ[ℝ]))).rightEigenvalues =
      (companion (d + 1) p).rightEigenvalues :=
  rightEigenvalues_conj_of_mul_eq_one _
    (diagonal_inv_mul_diagonal_of_ne_zero fun i h ↦ hw i (Quaternion.coe_inj.mp h))
    (diagonal_mul_diagonal_inv_of_ne_zero fun i h ↦ hw i (Quaternion.coe_inj.mp h))

/-- Similarity invariance of `quatRightSpectralRadius` under diagonal conjugation
`diag(w⁻¹) * Matrix.companion (d + 1) p * diag(w)` with nonzero real weights `w`. -/
theorem quatRightSpectralRadius_diagInv_mul_companion_mul_diag {d : ℕ} (p : ℍ[ℝ][X])
    {w : Fin (d + 1) → ℝ} (hw : ∀ i, w i ≠ 0) :
    (Matrix.diagonal (fun k ↦ ((w k)⁻¹ : ℍ[ℝ])) * companion (d + 1) p *
        Matrix.diagonal (fun k ↦ (w k : ℍ[ℝ]))).quatRightSpectralRadius =
      (companion (d + 1) p).quatRightSpectralRadius := by
  rw [quatRightSpectralRadius_def, quatRightSpectralRadius_def,
    rightEigenvalues_diagInv_mul_companion_mul_diag p hw]

end DiagonalScaling

section BlockSpectralNorms

private lemma norm_toLp_mul_const_right {k : Type*} [Fintype k] (y : k → ℍ[ℝ]) (q : ℍ[ℝ]) :
    ‖WithLp.toLp 2 (fun i ↦ y i * q)‖ = ‖q‖ * ‖WithLp.toLp 2 y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_pow, mul_comm]

/-- The quaternionic spectral norm of a `(m + 1) × (m + 1)` subdiagonal matrix with entries
`d : Fin m → ℍ[ℝ]` equals the supremum norm `‖d‖`. -/
theorem quatSpectralNorm_subdiag {m : ℕ} (d : Fin m → ℍ[ℝ]) :
    (Matrix.of fun i j : Fin (m + 1) ↦
      if h : i.1 = j.1 + 1 then d ⟨j.1, by omega⟩ else 0).quatSpectralNorm = ‖d‖ := by
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ[ℝ] :=
    Matrix.of fun i j ↦ if h : i.1 = j.1 + 1 then d ⟨j.1, by omega⟩ else 0
  have hS_zero : ∀ x : Fin (m + 1) → ℍ[ℝ], (S *ᵥ x) 0 = 0 := fun x ↦ by
    rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (0 : Fin (m + 1)).1 ≠ j.1 + 1 := Nat.ne_of_lt (Nat.succ_pos j.1)
    change (if h : (0 : Fin (m + 1)).1 = j.1 + 1 then d ⟨j.1, by omega⟩ else 0) * x j = 0
    rw [dite_eq_right hne, zero_mul]
  have hS_succ : ∀ (x : Fin (m + 1) → ℍ[ℝ]) (k : Fin m),
      (S *ᵥ x) k.succ = d k * x k.castSucc := fun x k ↦ by
    rw [mulVec, dotProduct, Fintype.sum_eq_single k.castSucc]
    · have heq : (k.succ : Fin (m + 1)).1 = k.castSucc.1 + 1 := rfl
      change (if h : (k.succ : Fin (m + 1)).1 = k.castSucc.1 + 1 then
        d ⟨k.castSucc.1, by omega⟩ else 0) * x k.castSucc = d k * x k.castSucc
      rw [dite_eq_left heq]
      rfl
    · intro j hj
      have hne : (k.succ : Fin (m + 1)).1 ≠ j.1 + 1 := fun h ↦
        hj (Fin.ext (by simpa [Fin.val_succ, Fin.val_castSucc] using h.symm))
      change (if h : (k.succ : Fin (m + 1)).1 = j.1 + 1 then d ⟨j.1, by omega⟩ else 0) * x j = 0
      rw [dite_eq_right hne, zero_mul]
  refine le_antisymm ?_ ?_
  · rw [quatSpectralNorm_le_iff S (norm_nonneg d)]
    intro x
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg d) (norm_nonneg _))).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ,
      Fin.sum_univ_castSucc]
    simp only [hS_zero, norm_zero, zero_pow two_ne_zero, zero_add]
    calc
      ∑ k : Fin m, ‖(S *ᵥ x) k.succ‖ ^ 2
          = ∑ k : Fin m, ‖d k‖ ^ 2 * ‖x k.castSucc‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hS_succ, norm_mul, mul_pow]
      _ ≤ ∑ k : Fin m, ‖d‖ ^ 2 * ‖x k.castSucc‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm d k) 2) (sq_nonneg _)
      _ = ‖d‖ ^ 2 * ∑ k : Fin m, ‖x k.castSucc‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖d‖ ^ 2 * (∑ k : Fin m, ‖x k.castSucc‖ ^ 2 + ‖x (Fin.last m)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  · rw [pi_norm_le_iff_of_nonneg (quatSpectralNorm_nonneg S)]
    intro k
    have hk : d k = S k.succ k.castSucc := by
      have heq : (k.succ : Fin (m + 1)).1 = k.castSucc.1 + 1 := rfl
      change d k = if h : (k.succ : Fin (m + 1)).1 = k.castSucc.1 + 1 then
        d ⟨k.castSucc.1, by omega⟩ else 0
      rw [dite_eq_left heq]
      rfl
    rw [hk]
    exact norm_apply_le_quatSpectralNorm S k.succ k.castSucc

/-- `ℝ≥0`-supremum form of `Matrix.quatSpectralNorm_subdiag`. -/
theorem quatSpectralNorm_subdiag_eq_sup {m : ℕ} (d : Fin m → ℍ[ℝ]) :
    (Matrix.of fun i j : Fin (m + 1) ↦
      if h : i.1 = j.1 + 1 then d ⟨j.1, by omega⟩ else 0).quatSpectralNorm =
      ((Finset.univ.sup (fun j : Fin m ↦ ‖d j‖₊) : ℝ≥0) : ℝ) := by
  rw [quatSpectralNorm_subdiag, Pi.norm_def]

/-- For `m = 0`, the `1 × 1` subdiagonal matrix has quaternionic spectral norm `0`. -/
theorem quatSpectralNorm_subdiag_zero (d : Fin 0 → ℍ[ℝ]) :
    (Matrix.of fun i j : Fin 1 ↦
      if h : i.1 = j.1 + 1 then d ⟨j.1, by omega⟩ else 0).quatSpectralNorm = 0 := by
  rw [quatSpectralNorm_subdiag, Subsingleton.elim d 0, norm_zero]

/-- On a nonempty `Fin m` (`[NeZero m]`), `Matrix.quatSpectralNorm_subdiag` equals the real
finite supremum `Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖d j‖)`. -/
theorem quatSpectralNorm_subdiag_eq_sup' {m : ℕ} [NeZero m] (d : Fin m → ℍ[ℝ]) :
    (Matrix.of fun i j : Fin (m + 1) ↦
      if h : i.1 = j.1 + 1 then d ⟨j.1, by omega⟩ else 0).quatSpectralNorm =
      Finset.univ.sup' (Finset.univ_nonempty (α := Fin m)) (fun j : Fin m ↦ ‖d j‖) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  rw [quatSpectralNorm_subdiag]
  have hnonneg : 0 ≤ Finset.univ.sup' (Finset.univ_nonempty (α := Fin m)) (fun j ↦ ‖d j‖) :=
    (norm_nonneg (d 0)).trans (Finset.le_sup' (fun j : Fin m ↦ ‖d j‖) (Finset.mem_univ 0))
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg hnonneg]
    intro j
    exact Finset.le_sup' (fun k : Fin m ↦ ‖d k‖) (Finset.mem_univ j)
  · exact Finset.sup'_le _ _ fun j _ ↦ norm_le_pi_norm d j

/-- The quaternionic spectral norm of a matrix supported in a single column `j₀` equals the
Euclidean `ℓ²` norm of column `j₀`. -/
theorem quatSpectralNorm_of_only_col {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) (j₀ : n) (hA : ∀ i j, j ≠ j₀ → A i j = 0) :
    A.quatSpectralNorm = ‖WithLp.toLp 2 (fun i ↦ A i j₀)‖ := by
  classical
  have hmv : ∀ x : n → ℍ[ℝ], A *ᵥ x = fun i ↦ A i j₀ * x j₀ := fun x ↦ by
    funext i
    rw [mulVec, dotProduct, Fintype.sum_eq_single j₀]
    intro j hj
    rw [hA i j hj, zero_mul]
  refine le_antisymm ?_ ?_
  · rw [quatSpectralNorm_le_iff A (norm_nonneg _)]
    intro x
    rw [hmv x, norm_toLp_mul_const_right, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (WithLp.toLp 2 x) j₀) (norm_nonneg _)
  · let e : n → ℍ[ℝ] := Pi.single (M := fun _ ↦ ℍ[ℝ]) j₀ (1 : ℍ[ℝ])
    have hnorm_e : ‖WithLp.toLp 2 e‖ = 1 := by
      have hsum : ∑ j : n, ‖e j‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp [e]
        · intro j _ hj
          simp [e, hj]
        · intro hj
          exact absurd (Finset.mem_univ j₀) hj
      rw [PiLp.norm_eq_of_L2]
      simpa only [WithLp.ofLp_toLp, hsum] using Real.sqrt_one
    have hej₀ : e j₀ = 1 := Pi.single_eq_same (M := fun _ ↦ ℍ[ℝ]) j₀ (1 : ℍ[ℝ])
    have hbound := norm_mulVec_le_quatSpectralNorm A e
    rw [hmv e, hej₀, hnorm_e, mul_one] at hbound
    simpa only [mul_one] using hbound

/-- Explicit square-root sum form of `Matrix.quatSpectralNorm_of_only_col`. -/
theorem quatSpectralNorm_of_only_col_eq_sqrt {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) (j₀ : n) (hA : ∀ i j, j ≠ j₀ → A i j = 0) :
    A.quatSpectralNorm = Real.sqrt (∑ i : m, ‖A i j₀‖ ^ 2) := by
  rw [quatSpectralNorm_of_only_col A j₀ hA, PiLp.norm_eq_of_L2]

/-- The quaternionic spectral norm of a matrix with at most one nonzero entry `(i₀, j₀)` equals
`‖A i₀ j₀‖`. -/
theorem quatSpectralNorm_of_only_entry {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) (i₀ : m) (j₀ : n)
    (hA : ∀ i j, (i ≠ i₀ ∨ j ≠ j₀) → A i j = 0) :
    A.quatSpectralNorm = ‖A i₀ j₀‖ := by
  rw [quatSpectralNorm_of_only_col_eq_sqrt A j₀ (fun i j hj ↦ hA i j (Or.inr hj)),
    Finset.sum_eq_single i₀]
  · exact Real.sqrt_sq (norm_nonneg _)
  · intro i _ hi
    rw [hA i j₀ (Or.inl hi), norm_zero, zero_pow two_ne_zero]
  · intro hi
    exact absurd (Finset.mem_univ i₀) hi

/-- The quaternionic spectral norm of a $2 \times 2$ antidiagonal matrix
$\begin{pmatrix} 0 & b \\ a & 0 \end{pmatrix}$ equals `max ‖a‖ ‖b‖`. -/
theorem quatSpectralNorm_antidiag_fin_two (a b : ℍ[ℝ]) :
    (Matrix.of fun i j : Fin 2 ↦
      Fin.cases (Fin.cases 0 (fun _ ↦ b) j)
        (fun _ ↦ Fin.cases a (fun _ ↦ 0) j) i).quatSpectralNorm =
      max ‖a‖ ‖b‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    Matrix.of fun i j : Fin 2 ↦
      Fin.cases (Fin.cases 0 (fun _ ↦ b) j) (fun _ ↦ Fin.cases a (fun _ ↦ 0) j) i
  have hA00 : A 0 0 = 0 := rfl
  have hA01 : A 0 1 = b := rfl
  have hA10 : A 1 0 = a := rfl
  have hA11 : A 1 1 = 0 := rfl
  have hmv0 : ∀ x : Fin 2 → ℍ[ℝ], (A *ᵥ x) 0 = b * x 1 := fun x ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01, zero_mul, zero_add]
  have hmv1 : ∀ x : Fin 2 → ℍ[ℝ], (A *ᵥ x) 1 = a * x 0 := fun x ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11, zero_mul, add_zero]
  refine le_antisymm ?_ ?_
  · rw [quatSpectralNorm_le_iff A (le_max_of_le_left (norm_nonneg a))]
    intro x
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (le_max_of_le_left (norm_nonneg a)) (norm_nonneg _))).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hmv0, hmv1, norm_mul, mul_pow]
    have ha : ‖a‖ ^ 2 ≤ (max ‖a‖ ‖b‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg a) (le_max_left ‖a‖ ‖b‖) 2
    have hb : ‖b‖ ^ 2 ≤ (max ‖a‖ ‖b‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg b) (le_max_right ‖a‖ ‖b‖) 2
    nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  · refine max_le ?_ ?_
    · rw [← hA10]
      exact norm_apply_le_quatSpectralNorm A 1 0
    · rw [← hA01]
      exact norm_apply_le_quatSpectralNorm A 0 1

end BlockSpectralNorms

end Matrix

end
