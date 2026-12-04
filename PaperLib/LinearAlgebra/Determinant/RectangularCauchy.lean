/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import PaperLib.LinearAlgebra.Determinant.ConfluentPolyVandermonde

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Rectangular Cauchy and Confluent Cauchy Determinants

Over arbitrary fields `K`, this module develops closed-form determinant identities and
nonvanishing / invertibility criteria for rectangular Cauchy matrices (bordered by monic
polynomials) and confluent Cauchy matrices:

1. **Rectangular Cauchy determinants** (`Matrix.rectCauchyLeftMatrix`,
   `Matrix.rectCauchyRightMatrix`, `Matrix.det_rectCauchyLeft`, `Matrix.det_rectCauchyRight`):
   for `x : Fin N → K` and `y : Fin M → K` with `x i - y j ≠ 0`, augmenting `(x i - y j)⁻¹` by
   monic polynomial columns (`M ≤ N`) or rows (`N ≤ M`) gives exact closed-form determinants in
   `Matrix.vdmProd x`, `Matrix.vdmProd y`, and `∏ i, ∏ j, (x i - y j)`.
2. **Confluent Cauchy determinants** (`Matrix.confluentCauchyMatrix`,
   `Matrix.det_confluentCauchyMatrix`):
   for `z : Fin (2 * N) → K`, `x : Fin N → K` with `z i - x j ≠ 0`, the matrix with columns
   `(z i - x j)⁻¹` and `((z i - x j) ^ 2)⁻¹` has determinant
   `(-1 : K) ^ (N * (N + 3) / 2) * vdmProd z * vdmProd x ^ 4 / ∏ i, ∏ j, (z i - x j) ^ 2`.
3. **Low-order and pole sharpness witnesses**: explicit `(N, M) = (2, 1), (1, 2)` and `N = 1, 2`
   evaluations over `ℚ` plus a pole sharpness witness for `Matrix.confluentCauchyMatrix`.

## Main declarations

* `Matrix.rectCauchyLeftMatrix`, `_def`, `_apply`, `_self`, `det_rectCauchyLeft_monic`,
  `det_rectCauchyLeft_pow`, `det_rectCauchyLeft`, `det_rectCauchyLeft_ne_zero_iff`
* `Matrix.rectCauchyRightMatrix`, `_def`, `_apply`, `_self`, `_transpose`,
  `det_rectCauchyRight_monic`, `det_rectCauchyRight_pow`, `det_rectCauchyRight`,
  `det_rectCauchyRight_ne_zero_iff`
* `Matrix.confluentCauchyMatrix`, `_def`, `_apply`, `det_confluentCauchyMatrix`,
  `det_confluentCauchyMatrix_ne_zero_iff`, `isUnit_confluentCauchyMatrix_iff`
* Witnesses: `det_rectCauchyLeft_witness_two_one`, `det_rectCauchyRight_witness_one_two`,
  `det_confluentCauchyMatrix_witness_one`, `det_confluentCauchyMatrix_witness_two`,
  `det_confluentCauchyMatrix_pole_witness_two`
-/

public section

open Finset Polynomial

namespace Matrix

/-! ### Private parity, index, and polynomial evaluation helpers -/

section Helpers

private lemma neg_one_pow_eq_of_mod_two {R : Type*} [Ring R] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  have ha : a = 2 * (a / 2) + a % 2 := by omega
  have hb : b = 2 * (b / 2) + b % 2 := by omega
  rw [ha, hb, pow_add, pow_add, pow_mul, pow_mul]; simp [h]

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))

private lemma two_mul_tri_succ (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  simpa [Nat.add_sub_cancel, mul_comm] using two_mul_tri (n + 1)

private lemma tri_add_eq (m d : ℕ) :
    (m + d) * (m + d - 1) / 2 = m * (m - 1) / 2 + d * (d - 1) / 2 + m * d := by
  have hm := two_mul_tri m
  have hd := two_mul_tri d
  have hmd := two_mul_tri (m + d)
  have hmul : (m + d) * (m + d - 1) = m * (m - 1) + d * (d - 1) + 2 * (m * d) := by
    rcases m with _ | m <;> rcases d with _ | d
    · rfl
    · simp
    · simp
    · change (m + 1 + (d + 1)) * (m + 1 + (d + 1) - 1) =
        (m + 1) * m + (d + 1) * d + 2 * ((m + 1) * (d + 1))
      rw [show m + 1 + (d + 1) - 1 = m + d + 1 by omega]; ring
  omega

private lemma tri_succ_add_tri_three_mod_two (n : ℕ) :
    (n * (n + 1) / 2 + n * (n + 3) / 2) % 2 = (n * n) % 2 := by
  have h2 := two_mul_tri_succ n
  have h3 : 2 * (n * (n + 3) / 2) = n * (n + 3) := by
    refine Nat.mul_div_cancel' ?_
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 3), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 2), by ring⟩
  have hsum : n * (n + 1) + n * (n + 3) = 2 * (n * n + 2 * n) := by ring
  omega

private lemma val_rev_eq {N : ℕ} (j : Fin N) : N - 1 - j.1 = (Fin.rev j).1 := by
  simp [Fin.val_rev]; omega

private lemma sum_fin_rev_idx {M : ℕ} {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    (∑ r : Fin M, g (M - 1 - r.1)) = ∑ k : Fin M, g k.1 := by
  refine Fintype.sum_equiv Fin.revPerm _ _ fun r ↦ ?_
  rw [Fin.revPerm_apply, ← val_rev_eq r]

private lemma sumFinEquiv_symm_inl {M N : ℕ} (hNM : M ≤ N) {c : Fin N} (hc : c.1 < M) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hNM))).symm c =
      Sum.inl ⟨c.1, hc⟩ :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hNM))).symm_apply_eq.mpr (by ext; simp)

private lemma sumFinEquiv_symm_inr {M N : ℕ} (hNM : M ≤ N) {c : Fin N} (hc : ¬ c.1 < M) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hNM))).symm c =
      Sum.inr ⟨c.1 - M, by omega⟩ :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hNM))).symm_apply_eq.mpr
    (by ext; simp; omega)

private lemma eval_eq_sum_fin {R : Type*} [CommRing R] {M : ℕ} (q : R[X])
    (hq : q.natDegree < M) (z : R) :
    q.eval z = ∑ r : Fin M, z ^ r.1 * q.coeff r.1 := by
  rw [Polynomial.eval_eq_sum_range' hq, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma deriv_eval_eq_sum_fin {R : Type*} [CommRing R] {M : ℕ} (q : R[X])
    (hq : q.natDegree < M) (z : R) :
    q.derivative.eval z =
      ∑ r : Fin M, (Polynomial.X ^ r.1 : R[X]).derivative.eval z * q.coeff r.1 := by
  have hpoly : q = ∑ r : Fin M, Polynomial.C (q.coeff r.1) * Polynomial.X ^ r.1 := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ Polynomial.C (q.coeff r) * Polynomial.X ^ r) M]
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' q M hq
  conv_lhs => rw [hpoly, Polynomial.derivative_sum]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

end Helpers

/-! ### 1. Rectangular Cauchy determinants over a field -/

section RectangularCauchy

variable {K : Type*} [Field K]

/-- The `N × N` left-augmented rectangular Cauchy matrix for `M ≤ N`, node vectors `x : Fin N → K`
and `y : Fin M → K`, and polynomials `p : Fin (N - M) → K[X]`. Its first `M` columns are
`(x i - y j)⁻¹`, and its remaining `N - M` columns are `(p k).eval (x i)`. -/
noncomputable def rectCauchyLeftMatrix {N M : ℕ} (hNM : M ≤ N) (x : Fin N → K) (y : Fin M → K)
    (p : Fin (N - M) → K[X]) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i c ↦
    match (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hNM))).symm c with
    | Sum.inl j => (x i - y j)⁻¹
    | Sum.inr k => (p k).eval (x i)

/-- Definitional unfolding of `Matrix.rectCauchyLeftMatrix`. -/
theorem rectCauchyLeftMatrix_def {N M : ℕ} (hNM : M ≤ N) (x : Fin N → K) (y : Fin M → K)
    (p : Fin (N - M) → K[X]) :
    rectCauchyLeftMatrix hNM x y p =
      Matrix.of fun i c ↦
        match (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hNM))).symm c with
        | Sum.inl j => (x i - y j)⁻¹
        | Sum.inr k => (p k).eval (x i) := by
  rfl

@[simp, grind =]
theorem rectCauchyLeftMatrix_apply {N M : ℕ} (hNM : M ≤ N) (x : Fin N → K) (y : Fin M → K)
    (p : Fin (N - M) → K[X]) (i c : Fin N) :
    rectCauchyLeftMatrix hNM x y p i c =
      if hc : c.1 < M then (x i - y ⟨c.1, hc⟩)⁻¹
      else (p ⟨c.1 - M, by omega⟩).eval (x i) := by
  rw [rectCauchyLeftMatrix_def, Matrix.of_apply]
  split_ifs with hc
  · rw [sumFinEquiv_symm_inl hNM hc]
  · rw [sumFinEquiv_symm_inr hNM hc]

/-- When `M = N`, `Matrix.rectCauchyLeftMatrix` coincides with `Matrix.cauchySubMatrix`. -/
theorem rectCauchyLeftMatrix_self {N : ℕ} (x y : Fin N → K) (p : Fin (N - N) → K[X]) :
    rectCauchyLeftMatrix le_rfl x y p = cauchySubMatrix x y := by
  ext i c
  simp [rectCauchyLeftMatrix_apply, cauchySubMatrix_apply, c.isLt]

private lemma prod_erase_eq_vdmProd_sq {R : Type*} [CommRing R] {M : ℕ} (y : Fin M → R) :
    (∏ j : Fin M, ∏ l ∈ Finset.univ.erase j, (y j - y l)) =
      (-1 : R) ^ (M * (M - 1) / 2) * vdmProd y ^ 2 := by
  have hpart : ∀ j : Fin M, Finset.univ.erase j = Finset.Iio j ∪ Finset.Ioi j := fun j ↦ by
    ext l; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj : ∀ j : Fin M, Disjoint (Finset.Iio j) (Finset.Ioi j) := fun j ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  have hsplit :
      (∏ j : Fin M, ∏ l ∈ Finset.univ.erase j, (y j - y l)) =
        (∏ j : Fin M, ∏ l ∈ Finset.Iio j, (y j - y l)) *
          (∏ j : Fin M, ∏ l ∈ Finset.Ioi j, (y j - y l)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hpart j, Finset.prod_union (hdisj j)]
  have hswap :
      (∏ j : Fin M, ∏ l ∈ Finset.Iio j, (y j - y l)) =
        ∏ l : Fin M, ∏ j ∈ Finset.Ioi l, (y j - y l) := by
    let s1 : Finset (Fin M × Fin M) := Finset.univ.filter fun p : Fin M × Fin M ↦ p.2 < p.1
    let s2 : Finset (Fin M × Fin M) := Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 < p.2
    have hlhs : (∏ j : Fin M, ∏ l ∈ Finset.Iio j, (y j - y l)) = ∏ p ∈ s1, (y p.1 - y p.2) := by
      rw [Finset.prod_filter, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [← Finset.prod_filter]; congr 1; ext l; simp
    have hrhs : (∏ l : Fin M, ∏ j ∈ Finset.Ioi l, (y j - y l)) = ∏ p ∈ s2, (y p.2 - y p.1) := by
      rw [Finset.prod_filter, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun l _ ↦ by rw [← Finset.prod_filter]; congr 1; ext j; simp
    rw [hlhs, hrhs]
    exact Finset.prod_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [s1, s2] using hp)
      (fun _ _ _ _ hab ↦ Prod.ext (congr_arg Prod.snd hab) (congr_arg Prod.fst hab))
      (fun q hq ↦ ⟨(q.2, q.1), by simpa [s1, s2] using hq, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsplit, hswap, ← Matrix.det_vandermonde, det_vandermonde_eq_neg_one_pow_mul_vdmProd,
    ← vdmProd_def]; ring

private lemma det_lagrange_nodal_coeff {M : ℕ} (y : Fin M → K) (hy : Function.Injective y) :
    (Matrix.of fun r j : Fin M ↦
      (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y l))).coeff r.1).det =
        vdmProd y := by
  let q : Fin M → K[X] := fun j ↦ ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y l))
  let C : Matrix (Fin M) (Fin M) K := Matrix.of fun r j ↦ (q j).coeff r.1
  have hdeg : ∀ j : Fin M, (q j).natDegree < M := fun j ↦ by
    have hnat := Polynomial.natDegree_prod_of_monic (Finset.univ.erase j)
      (fun l ↦ Polynomial.X - Polynomial.C (y l)) (fun l _ ↦ Polynomial.monic_X_sub_C _)
    change (q j).natDegree < M
    rw [hnat]; simp [Finset.card_erase_of_mem (Finset.mem_univ j)]; have := j.isLt; omega
  have hmul : Matrix.vandermonde y * C =
      Matrix.diagonal fun j : Fin M ↦ ∏ l ∈ Finset.univ.erase j, (y j - y l) := by
    ext s j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hsum : (∑ r : Fin M, Matrix.vandermonde y s r * C r j) = (q j).eval (y s) := by
      rw [eval_eq_sum_fin _ (hdeg j)]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [C]
    rw [hsum]; simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    split_ifs with hsj
    · subst hsj; rfl
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsj, Finset.mem_univ s⟩) (sub_self _)
  have hdet := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_diagonal, prod_erase_eq_vdmProd_sq,
    det_vandermonde_eq_neg_one_pow_mul_vdmProd] at hdet
  have hleft_ne : (-1 : K) ^ (M * (M - 1) / 2) * vdmProd y ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (vdmProd_ne_zero_iff.mpr hy)
  apply mul_left_cancel₀ hleft_ne; rw [hdet]; ring

/-- **Left rectangular Cauchy determinant (ascending monic polynomials)**: for `M ≤ N`,
`∀ i j, x i - y j ≠ 0`, and monic polynomials `p : Fin (N - M) → K[X]` with
`(p k).natDegree = k`, `det (rectCauchyLeftMatrix hNM x y p)` equals
`(-1) ^ (N * (N - 1) / 2) * vdmProd x * vdmProd y / ∏ i, ∏ j, (x i - y j)`. -/
theorem det_rectCauchyLeft_monic {N M : ℕ} (hNM : M ≤ N) {x : Fin N → K} {y : Fin M → K}
    (hxy : ∀ i j, x i - y j ≠ 0) (p : Fin (N - M) → K[X])
    (h_monic : ∀ k, (p k).Monic) (h_deg : ∀ k, (p k).natDegree = k.1) :
    (rectCauchyLeftMatrix hNM x y p).det =
      (-1 : K) ^ (N * (N - 1) / 2) * vdmProd x * vdmProd y /
        ∏ i : Fin N, ∏ j : Fin M, (x i - y j) := by
  by_cases hy : Function.Injective y
  · let w : Fin N → K := fun i ↦ ∏ l : Fin M, (x i - y l)
    have hw_ne : (∏ i : Fin N, w i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy i j
    let B : Matrix (Fin N) (Fin N) K :=
      Matrix.of fun i c ↦ w i * rectCauchyLeftMatrix hNM x y p i c
    have hB_det : B.det = (∏ i : Fin N, w i) * (rectCauchyLeftMatrix hNM x y p).det :=
      Matrix.det_mul_column w (rectCauchyLeftMatrix hNM x y p)
    let f : Fin N → K[X] := fun c ↦
      if hc : c.1 < M then ∏ l ∈ Finset.univ.erase ⟨c.1, hc⟩, (Polynomial.X - Polynomial.C (y l))
      else p ⟨c.1 - M, by omega⟩ * ∏ l : Fin M, (Polynomial.X - Polynomial.C (y l))
    have hf_entry : ∀ i c : Fin N, B i c = (f c).eval (x i) := fun i c ↦ by
      simp only [B, Matrix.of_apply, rectCauchyLeftMatrix_apply]
      by_cases hc : c.1 < M
      · dsimp only [f]; rw [dite_eq_left hc, dite_eq_left hc]
        let j : Fin M := ⟨c.1, hc⟩
        have hw_split : w i = (x i - y j) * ∏ l ∈ Finset.univ.erase j, (x i - y l) :=
          (Finset.mul_prod_erase Finset.univ (fun l ↦ x i - y l) (Finset.mem_univ j)).symm
        rw [hw_split, mul_assoc, mul_left_comm (x i - y j), mul_inv_cancel₀ (hxy i j), mul_one]
        simp [Polynomial.eval_prod, j]
      · dsimp only [f]; rw [dite_eq_right hc, dite_eq_right hc]
        simp [w, Polynomial.eval_prod, mul_comm]
    have hf_deg_left : ∀ (c : Fin N) (hc : c.1 < M), (f c).natDegree = M - 1 := fun c hc ↦ by
      dsimp only [f]; rw [dite_eq_left hc, Polynomial.natDegree_prod_of_monic _ _
        fun l _ ↦ Polynomial.monic_X_sub_C (y l)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ (⟨c.1, hc⟩ : Fin M))]
    have hf_deg_right : ∀ (c : Fin N) (hc : ¬ c.1 < M), (f c).natDegree = c.1 := fun c hc ↦ by
      dsimp only [f]; rw [dite_eq_right hc]
      have hqm : (∏ l : Fin M, (Polynomial.X - Polynomial.C (y l))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _
      rw [(h_monic _).natDegree_mul hqm, h_deg,
        Polynomial.natDegree_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C (y l)]
      simp; omega
    have hf_lt : ∀ c : Fin N, (f c).natDegree < N := fun c ↦ by
      by_cases hc : c.1 < M
      · rw [hf_deg_left c hc]; omega
      · rw [hf_deg_right c hc]; exact c.isLt
    let C : Matrix (Fin N) (Fin N) K := Matrix.of fun r c ↦ (f c).coeff r.1
    have hB_mul : B = Matrix.vandermonde x * C := by
      ext i c; rw [Matrix.mul_apply, hf_entry i c, eval_eq_sum_fin _ (hf_lt c)]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [C]
    let e : Fin M ⊕ Fin (N - M) ≃ Fin N :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hNM))
    let C₁₁ : Matrix (Fin M) (Fin M) K :=
      Matrix.of fun r j ↦
        (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y l))).coeff r.1
    let C₂₂ : Matrix (Fin (N - M)) (Fin (N - M)) K :=
      Matrix.of fun r k ↦ (f (e (Sum.inr k))).coeff (M + r.1)
    have hC_block : C.submatrix e e =
        Matrix.fromBlocks C₁₁ (Matrix.of fun r k ↦ C (e (Sum.inl r)) (e (Sum.inr k)))
          0 C₂₂ := by
      ext a b; rcases a with r | r <;> rcases b with c | c
      · have hc : (e (Sum.inl c)).1 < M := by simp [e]
        have heqc : (⟨(e (Sum.inl c)).1, hc⟩ : Fin M) = c := by ext; simp [e]
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, C, C₁₁, Matrix.of_apply]
        dsimp only [f]; rw [dite_eq_left hc, heqc]; simp [e]
      · simp [e]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, C]
        have hc : (e (Sum.inl c)).1 < M := by simp [e]
        have hr : M ≤ (e (Sum.inr r)).1 := by simp [e]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hf_deg_left _ hc]; omega)
      · simp [C, C₂₂, e]
    have hC₂₂_tri : C₂₂.IsUpperTriangular := fun r k hrk ↦ by
      have hc : ¬ (e (Sum.inr k)).1 < M := by simp [e]
      have hdeg_f : (f (e (Sum.inr k))).natDegree = M + k.1 := by rw [hf_deg_right _ hc]; simp [e]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [hdeg_f]; change k.1 < r.1 at hrk; omega)
    have hC₂₂_det : C₂₂.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hC₂₂_tri]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      have hc : ¬ (e (Sum.inr k)).1 < M := by simp [e]
      have hdeg_f : (f (e (Sum.inr k))).natDegree = M + k.1 := by rw [hf_deg_right _ hc]; simp [e]
      have hmonic_f : (f (e (Sum.inr k))).Monic := by
        dsimp only [f]; rw [dite_eq_right hc]
        exact (h_monic _).mul
          (Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _)
      simp only [C₂₂, Matrix.of_apply, ← hdeg_f]; exact hmonic_f.leadingCoeff
    have hC_det : C.det = vdmProd y := by
      rw [← Matrix.det_submatrix_equiv_self e C, hC_block, Matrix.det_fromBlocks_zero₂₁,
        hC₂₂_det, mul_one]; exact det_lagrange_nodal_coeff y hy
    rw [eq_div_iff hw_ne, mul_comm _ (∏ i, w i), ← hB_det, hB_mul, Matrix.det_mul,
      det_vandermonde_eq_neg_one_pow_mul_vdmProd, hC_det]
  · rw [Function.Injective] at hy; push Not at hy
    rcases hy with ⟨j₁, j₂, hj, hne⟩
    have hcne : (⟨j₁.1, lt_of_lt_of_le j₁.isLt hNM⟩ : Fin N) ≠
        ⟨j₂.1, lt_of_lt_of_le j₂.isLt hNM⟩ :=
      fun h ↦ hne (Fin.ext (congr_arg (Fin.val : Fin N → ℕ) h))
    have hzero : (rectCauchyLeftMatrix hNM x y p).det = 0 :=
      Matrix.det_zero_of_column_eq hcne fun i ↦ by
        simp [rectCauchyLeftMatrix_apply, j₁.isLt, j₂.isLt, hj]
    rw [hzero, vdmProd_eq_zero_iff.mpr ⟨j₁, j₂, hj, hne⟩, mul_zero, zero_div]

/-- **Left rectangular Cauchy determinant (monomials `X ^ k`)**: specialization of
`Matrix.det_rectCauchyLeft_monic` to `p k = X ^ k.1`. -/
theorem det_rectCauchyLeft_pow {N M : ℕ} (hNM : M ≤ N) {x : Fin N → K} {y : Fin M → K}
    (hxy : ∀ i j, x i - y j ≠ 0) :
    (rectCauchyLeftMatrix hNM x y fun k ↦ Polynomial.X ^ k.1).det =
      (-1 : K) ^ (N * (N - 1) / 2) * vdmProd x * vdmProd y /
        ∏ i : Fin N, ∏ j : Fin M, (x i - y j) :=
  det_rectCauchyLeft_monic hNM hxy _ (fun _ ↦ Polynomial.monic_X_pow _)
    (fun _ ↦ Polynomial.natDegree_X_pow _)

/-- **Left rectangular Cauchy determinant (descending monic polynomials)**: for `M ≤ N`,
`∀ i j, x i - y j ≠ 0`, and monic polynomials `p : Fin (N - M) → K[X]` with
`(p k).natDegree = N - M - 1 - k`, `det (rectCauchyLeftMatrix hNM x y p)` equals
`(-1) ^ (M * (M - 1) / 2 + M * (N - M)) * vdmProd x * vdmProd y / ∏ i, ∏ j, (x i - y j)`. -/
theorem det_rectCauchyLeft {N M : ℕ} (hNM : M ≤ N) {x : Fin N → K} {y : Fin M → K}
    (hxy : ∀ i j, x i - y j ≠ 0) (p : Fin (N - M) → K[X])
    (h_monic : ∀ k, (p k).Monic) (h_deg : ∀ k, (p k).natDegree = N - M - 1 - k.1) :
    (rectCauchyLeftMatrix hNM x y p).det =
      (-1 : K) ^ (M * (M - 1) / 2 + M * (N - M)) * vdmProd x * vdmProd y /
        ∏ i : Fin N, ∏ j : Fin M, (x i - y j) := by
  let q : Fin (N - M) → K[X] := fun k ↦ p ⟨N - M - 1 - k.1, by omega⟩
  have hq_deg : ∀ k, (q k).natDegree = k.1 := fun k ↦ by dsimp only [q]; rw [h_deg]; dsimp; omega
  let e : Fin M ⊕ Fin (N - M) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hNM))
  let σ : Equiv.Perm (Fin N) := e.permCongr (Equiv.sumCongr (Equiv.refl (Fin M)) Fin.revPerm)
  have hσ_sign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ ((N - M).choose 2) := by
    simp [σ, Fin.sign_revPerm]
  have hmat :
      rectCauchyLeftMatrix hNM x y p = (rectCauchyLeftMatrix hNM x y q).submatrix id σ := by
    ext i c; simp only [Matrix.submatrix_apply, id_eq, rectCauchyLeftMatrix_apply]
    by_cases hc : c.1 < M
    · have hσc : σ c = c := by
        have hc_eq : c = e (Sum.inl ⟨c.1, hc⟩) := by ext; simp [e]
        rw [hc_eq]; simp [σ]
      rw [hσc, dite_eq_left hc, dite_eq_left hc]
    · have hc_eq : c = e (Sum.inr ⟨c.1 - M, by omega⟩) := by ext; simp [e]; omega
      have hσc : σ c = e (Sum.inr (Fin.rev ⟨c.1 - M, by omega⟩)) := by
        conv_lhs => rw [hc_eq]; simp [σ, Fin.revPerm]
      have hσc_not : ¬ (σ c).1 < M := by rw [hσc]; simp [e]
      have hidx : (⟨N - M - 1 - ((σ c).1 - M), by omega⟩ : Fin (N - M)) =
          ⟨c.1 - M, by omega⟩ := by
        ext; dsimp
        have hval : (σ c).1 - M = (Fin.rev (⟨c.1 - M, by omega⟩ : Fin (N - M))).1 := by
          rw [hσc]; simp [e]
        rw [hval, Fin.val_rev]; dsimp; omega
      rw [dite_eq_right hc, dite_eq_right hσc_not]; dsimp only [q]; rw [hidx]
  rw [hmat, Matrix.det_permute', hσ_sign, Nat.choose_two_right, Units.val_pow_eq_pow_val,
    det_rectCauchyLeft_monic hNM hxy q (fun _ ↦ h_monic _) hq_deg]
  simp only [Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [mul_div_assoc', ← mul_assoc, ← mul_assoc, ← pow_add]
  congr 3; refine neg_one_pow_eq_of_mod_two ?_
  have htri := tri_add_eq M (N - M); rw [Nat.add_sub_cancel' hNM] at htri; omega

/-- Nonvanishing criterion for `Matrix.rectCauchyLeftMatrix`. -/
theorem det_rectCauchyLeft_ne_zero_iff {N M : ℕ} (hNM : M ≤ N) {x : Fin N → K} {y : Fin M → K}
    (hxy : ∀ i j, x i - y j ≠ 0) (p : Fin (N - M) → K[X])
    (h_monic : ∀ k, (p k).Monic) (h_deg : ∀ k, (p k).natDegree = N - M - 1 - k.1) :
    (rectCauchyLeftMatrix hNM x y p).det ≠ 0 ↔
      Function.Injective x ∧ Function.Injective y := by
  have hden : (∏ i : Fin N, ∏ j : Fin M, (x i - y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy i j
  have hneg : (-1 : K) ^ (M * (M - 1) / 2 + M * (N - M)) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [det_rectCauchyLeft hNM hxy p h_monic h_deg, div_ne_zero_iff, and_iff_left hden,
    mul_ne_zero_iff, mul_ne_zero_iff, and_iff_right hneg, vdmProd_ne_zero_iff,
    vdmProd_ne_zero_iff]

/-- The `M × M` right-augmented rectangular Cauchy matrix for `N ≤ M`, `x : Fin N → K`,
`y : Fin M → K`, and `p : Fin (M - N) → K[X]`. Its first `N` rows are `(x i - y j)⁻¹`, and its
remaining `M - N` rows are `(p k).eval (y j)`. -/
noncomputable def rectCauchyRightMatrix {N M : ℕ} (hNM : N ≤ M) (x : Fin N → K) (y : Fin M → K)
    (p : Fin (M - N) → K[X]) : Matrix (Fin M) (Fin M) K :=
  Matrix.of fun r j ↦
    match (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hNM))).symm r with
    | Sum.inl i => (x i - y j)⁻¹
    | Sum.inr k => (p k).eval (y j)

/-- Definitional unfolding of `Matrix.rectCauchyRightMatrix`. -/
theorem rectCauchyRightMatrix_def {N M : ℕ} (hNM : N ≤ M) (x : Fin N → K) (y : Fin M → K)
    (p : Fin (M - N) → K[X]) :
    rectCauchyRightMatrix hNM x y p =
      Matrix.of fun r j ↦
        match (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hNM))).symm r with
        | Sum.inl i => (x i - y j)⁻¹
        | Sum.inr k => (p k).eval (y j) := by
  rfl

@[simp, grind =]
theorem rectCauchyRightMatrix_apply {N M : ℕ} (hNM : N ≤ M) (x : Fin N → K) (y : Fin M → K)
    (p : Fin (M - N) → K[X]) (r j : Fin M) :
    rectCauchyRightMatrix hNM x y p r j =
      if hr : r.1 < N then (x ⟨r.1, hr⟩ - y j)⁻¹
      else (p ⟨r.1 - N, by omega⟩).eval (y j) := by
  rw [rectCauchyRightMatrix_def, Matrix.of_apply]
  split_ifs with hr
  · rw [sumFinEquiv_symm_inl hNM hr]
  · rw [sumFinEquiv_symm_inr hNM hr]

/-- When `N = M`, `Matrix.rectCauchyRightMatrix` coincides with `Matrix.cauchySubMatrix`. -/
theorem rectCauchyRightMatrix_self {N : ℕ} (x y : Fin N → K) (p : Fin (N - N) → K[X]) :
    rectCauchyRightMatrix le_rfl x y p = cauchySubMatrix x y := by
  ext r j; simp [rectCauchyRightMatrix_apply, cauchySubMatrix_apply, r.isLt]

/-- Transpose relation connecting `rectCauchyRightMatrix` and `rectCauchyLeftMatrix`. -/
theorem rectCauchyRightMatrix_transpose {N M : ℕ} (hNM : N ≤ M) (x : Fin N → K)
    (y : Fin M → K) (p : Fin (M - N) → K[X]) :
    (rectCauchyRightMatrix hNM x y p)ᵀ =
      Matrix.of fun j c ↦
        (if c.1 < N then (-1 : K) else 1) * rectCauchyLeftMatrix hNM y x p j c := by
  ext j c
  simp only [Matrix.transpose_apply, Matrix.of_apply, rectCauchyRightMatrix_apply,
    rectCauchyLeftMatrix_apply]
  split_ifs with hc
  · rw [neg_one_mul, ← inv_neg, neg_sub]
  · rw [one_mul]

private lemma det_rectCauchyRight_of_left {N M : ℕ} (hNM : N ≤ M) {x : Fin N → K}
    {y : Fin M → K} (hxy : ∀ i j, x i - y j ≠ 0) (p : Fin (M - N) → K[X]) {s : ℕ}
    (hleft : (rectCauchyLeftMatrix hNM y x p).det =
      (-1 : K) ^ s * vdmProd y * vdmProd x / ∏ j : Fin M, ∏ i : Fin N, (y j - x i)) :
    (rectCauchyRightMatrix hNM x y p).det =
      (-1 : K) ^ (N * M + s + N) * vdmProd x * vdmProd y /
        ∏ i : Fin N, ∏ j : Fin M, (x i - y j) := by
  rw [← Matrix.det_transpose, rectCauchyRightMatrix_transpose, Matrix.det_mul_row]
  have hcol : (∏ c : Fin M, (if c.1 < N then (-1 : K) else 1)) = (-1 : K) ^ N := by
    let e : Fin N ⊕ Fin (M - N) ≃ Fin M :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hNM))
    rw [← e.prod_comp, Fintype.prod_sum_type]
    have h1 : (∏ a : Fin N, (if (e (Sum.inl a)).1 < N then (-1 : K) else 1)) = (-1 : K) ^ N := by
      simp [e]
    have h2 : (∏ b : Fin (M - N), (if (e (Sum.inr b)).1 < N then (-1 : K) else 1)) = 1 := by
      have : ∀ b : Fin (M - N), ¬ (e (Sum.inr b)).1 < N := fun b ↦ by simp [e]
      simp [this]
    rw [h1, h2, mul_one]
  have hden :
      (∏ j : Fin M, ∏ i : Fin N, (y j - x i)) =
        (-1 : K) ^ (N * M) * ∏ i : Fin N, ∏ j : Fin M, (x i - y j) := by
    rw [Finset.prod_comm]
    have hrw : (∏ i : Fin N, ∏ j : Fin M, (y j - x i)) =
        ∏ i : Fin N, ∏ j : Fin M, ((-1 : K) * (x i - y j)) :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hrw]; simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [← pow_mul, mul_comm M N]
  have hden_ne : (∏ i : Fin N, ∏ j : Fin M, (x i - y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy i j
  have hneg_ne : (-1 : K) ^ (N * M) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hexp :
      (-1 : K) ^ N * (-1 : K) ^ s = (-1 : K) ^ (N * M) * (-1 : K) ^ (N * M + s + N) := by
    rw [← pow_add, ← pow_add]; exact neg_one_pow_eq_of_mod_two (by omega)
  rw [hcol, hleft, hden]; field_simp
  rw [show (-1 : K) ^ N * (-1 : K) ^ s * vdmProd y * vdmProd x =
    vdmProd y * vdmProd x * ((-1 : K) ^ N * (-1 : K) ^ s) by ring, hexp]; ring

/-- **Right rectangular Cauchy determinant (ascending monic polynomials)**: for `N ≤ M`,
`∀ i j, x i - y j ≠ 0`, and monic polynomials `p : Fin (M - N) → K[X]` with
`(p k).natDegree = k`, `det (rectCauchyRightMatrix hNM x y p)` equals
`(-1) ^ (N * M + M * (M - 1) / 2 + N) * vdmProd x * vdmProd y / ∏ i, ∏ j, (x i - y j)`. -/
theorem det_rectCauchyRight_monic {N M : ℕ} (hNM : N ≤ M) {x : Fin N → K} {y : Fin M → K}
    (hxy : ∀ i j, x i - y j ≠ 0) (p : Fin (M - N) → K[X])
    (h_monic : ∀ k, (p k).Monic) (h_deg : ∀ k, (p k).natDegree = k.1) :
    (rectCauchyRightMatrix hNM x y p).det =
      (-1 : K) ^ (N * M + M * (M - 1) / 2 + N) * vdmProd x * vdmProd y /
        ∏ i : Fin N, ∏ j : Fin M, (x i - y j) :=
  det_rectCauchyRight_of_left hNM hxy p
    (det_rectCauchyLeft_monic hNM (fun j i h ↦ hxy i j (by rw [← neg_sub, h, neg_zero]))
      p h_monic h_deg)

/-- **Right rectangular Cauchy determinant (monomials `X ^ k`)**: specialization of
`Matrix.det_rectCauchyRight_monic` to `p k = X ^ k.1`. -/
theorem det_rectCauchyRight_pow {N M : ℕ} (hNM : N ≤ M) {x : Fin N → K} {y : Fin M → K}
    (hxy : ∀ i j, x i - y j ≠ 0) :
    (rectCauchyRightMatrix hNM x y fun k ↦ Polynomial.X ^ k.1).det =
      (-1 : K) ^ (N * M + M * (M - 1) / 2 + N) * vdmProd x * vdmProd y /
        ∏ i : Fin N, ∏ j : Fin M, (x i - y j) :=
  det_rectCauchyRight_monic hNM hxy _ (fun _ ↦ Polynomial.monic_X_pow _)
    (fun _ ↦ Polynomial.natDegree_X_pow _)

/-- **Right rectangular Cauchy determinant (descending monic polynomials)**: for `N ≤ M`,
`∀ i j, x i - y j ≠ 0`, and monic polynomials `p : Fin (M - N) → K[X]` with
`(p k).natDegree = M - N - 1 - k`, `det (rectCauchyRightMatrix hNM x y p)` equals
`(-1)^(N*M + M*(M-1)/2 + N + (M-N)*(M-N-1)/2) * vdmProd x * vdmProd y / ∏ (x i - y j)`. -/
theorem det_rectCauchyRight {N M : ℕ} (hNM : N ≤ M) {x : Fin N → K} {y : Fin M → K}
    (hxy : ∀ i j, x i - y j ≠ 0) (p : Fin (M - N) → K[X])
    (h_monic : ∀ k, (p k).Monic) (h_deg : ∀ k, (p k).natDegree = M - N - 1 - k.1) :
    (rectCauchyRightMatrix hNM x y p).det =
      (-1 : K) ^ (N * M + M * (M - 1) / 2 + N + (M - N) * (M - N - 1) / 2) *
          vdmProd x * vdmProd y /
        ∏ i : Fin N, ∏ j : Fin M, (x i - y j) := by
  have hyx : ∀ j i, y j - x i ≠ 0 := fun j i h ↦ hxy i j (by rw [← neg_sub, h, neg_zero])
  rw [det_rectCauchyRight_of_left hNM hxy p (det_rectCauchyLeft hNM hyx p h_monic h_deg)]
  congr 3
  refine neg_one_pow_eq_of_mod_two ?_
  have htri := tri_add_eq N (M - N)
  rw [Nat.add_sub_cancel' hNM] at htri; omega

/-- Nonvanishing criterion for `Matrix.rectCauchyRightMatrix`. -/
theorem det_rectCauchyRight_ne_zero_iff {N M : ℕ} (hNM : N ≤ M) {x : Fin N → K} {y : Fin M → K}
    (hxy : ∀ i j, x i - y j ≠ 0) (p : Fin (M - N) → K[X])
    (h_monic : ∀ k, (p k).Monic) (h_deg : ∀ k, (p k).natDegree = M - N - 1 - k.1) :
    (rectCauchyRightMatrix hNM x y p).det ≠ 0 ↔
      Function.Injective x ∧ Function.Injective y := by
  have hden : (∏ i : Fin N, ∏ j : Fin M, (x i - y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy i j
  have hneg : (-1 : K) ^ (N * M + M * (M - 1) / 2 + N + (M - N) * (M - N - 1) / 2) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [det_rectCauchyRight hNM hxy p h_monic h_deg, div_ne_zero_iff, and_iff_left hden,
    mul_ne_zero_iff, mul_ne_zero_iff, and_iff_right hneg, vdmProd_ne_zero_iff,
    vdmProd_ne_zero_iff]

end RectangularCauchy

/-! ### 2. Confluent Cauchy determinants over a field -/

section ConfluentCauchy

variable {K : Type*} [Field K]

/-- The `(2 * N) × (2 * N)` confluent Cauchy matrix associated with `z : Fin (2 * N) → K` and
`x : Fin N → K`: its first `N` columns have entries `(z i - x j)⁻¹` and its next `N` columns
have entries `((z i - x j) ^ 2)⁻¹`. -/
def confluentCauchyMatrix {N : ℕ} (z : Fin (2 * N) → K) (x : Fin N → K) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) K :=
  Matrix.of fun i c ↦
    if hc : c.1 < N then (z i - x ⟨c.1, hc⟩)⁻¹
    else ((z i - x ⟨c.1 - N, by omega⟩) ^ 2)⁻¹

/-- Definitional unfolding of `Matrix.confluentCauchyMatrix`. -/
theorem confluentCauchyMatrix_def {N : ℕ} (z : Fin (2 * N) → K) (x : Fin N → K) :
    confluentCauchyMatrix z x =
      Matrix.of fun i c ↦
        if hc : c.1 < N then (z i - x ⟨c.1, hc⟩)⁻¹
        else ((z i - x ⟨c.1 - N, by omega⟩) ^ 2)⁻¹ := by
  rfl

@[simp, grind =]
theorem confluentCauchyMatrix_apply {N : ℕ} (z : Fin (2 * N) → K) (x : Fin N → K)
    (i c : Fin (2 * N)) :
    confluentCauchyMatrix z x i c =
      if hc : c.1 < N then (z i - x ⟨c.1, hc⟩)⁻¹
      else ((z i - x ⟨c.1 - N, by omega⟩) ^ 2)⁻¹ := by
  rfl

private lemma eval_erase_prod_sq {N : ℕ} (x : Fin N → K) (j i : Fin N) :
    (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (x l)) ^ 2).eval (x i) =
      if i = j then ∏ l ∈ Finset.univ.erase j, (x j - x l) ^ 2 else 0 := by
  rw [Polynomial.eval_prod]
  split_ifs with hij
  · subst hij; simp
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (by simp)

private lemma deriv_eval_erase_prod_sq_ne {N : ℕ} (x : Fin N → K) {j i : Fin N} (hij : i ≠ j) :
    (Polynomial.derivative
      (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (x l)) ^ 2)).eval (x i) = 0 := by
  rw [Polynomial.derivative_prod_finset,
    show Polynomial.eval (x i) = (Polynomial.evalRingHom (x i)) from rfl, map_sum]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  change Polynomial.eval (x i) _ = 0
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  by_cases hil : l = i
  · subst hil; simp [Polynomial.derivative_pow]
  · rw [Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨Ne.symm hil, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩)
      (by simp), zero_mul]

/-- **Confluent Cauchy determinant formula**: over any field `K`, assuming `∀ i j, z i - x j ≠ 0`,
`det (confluentCauchyMatrix z x)` equals
`(-1) ^ (N * (N + 3) / 2) * vdmProd z * vdmProd x ^ 4 / ∏ i, ∏ j, (z i - x j) ^ 2`. -/
theorem det_confluentCauchyMatrix {N : ℕ} {z : Fin (2 * N) → K} {x : Fin N → K}
    (hzx : ∀ i j, z i - x j ≠ 0) :
    (confluentCauchyMatrix z x).det =
      (-1 : K) ^ (N * (N + 3) / 2) * vdmProd z * vdmProd x ^ 4 /
        ∏ i : Fin (2 * N), ∏ j : Fin N, (z i - x j) ^ 2 := by
  by_cases hx : Function.Injective x
  · let w : Fin (2 * N) → K := fun i ↦ ∏ l : Fin N, (z i - x l) ^ 2
    have hw_ne : (∏ i : Fin (2 * N), w i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 (hzx i j)
    let B : Matrix (Fin (2 * N)) (Fin (2 * N)) K :=
      Matrix.of fun i c ↦ w i * confluentCauchyMatrix z x i c
    have hB_det : B.det = (∏ i : Fin (2 * N), w i) * (confluentCauchyMatrix z x).det :=
      Matrix.det_mul_column w (confluentCauchyMatrix z x)
    let f : Fin (2 * N) → K[X] := fun c ↦
      if hc : c.1 < N then
        (Polynomial.X - Polynomial.C (x ⟨c.1, hc⟩)) *
          ∏ l ∈ Finset.univ.erase ⟨c.1, hc⟩, (Polynomial.X - Polynomial.C (x l)) ^ 2
      else
        ∏ l ∈ Finset.univ.erase ⟨c.1 - N, by omega⟩, (Polynomial.X - Polynomial.C (x l)) ^ 2
    have hf_entry : ∀ i c : Fin (2 * N), B i c = (f c).eval (z i) := fun i c ↦ by
      simp only [B, Matrix.of_apply, confluentCauchyMatrix_apply]
      by_cases hc : c.1 < N
      · dsimp only [f]; rw [dite_eq_left hc, dite_eq_left hc]
        let j : Fin N := ⟨c.1, hc⟩
        have hw_split : w i = (z i - x j) ^ 2 * ∏ l ∈ Finset.univ.erase j, (z i - x l) ^ 2 :=
          (Finset.mul_prod_erase Finset.univ (fun l ↦ (z i - x l) ^ 2) (Finset.mem_univ j)).symm
        rw [hw_split, sq, mul_assoc, mul_assoc,
          mul_left_comm (z i - x j) (∏ l ∈ Finset.univ.erase j, (z i - x l) ^ 2),
          mul_inv_cancel₀ (hzx i j), mul_one]
        simp [Polynomial.eval_prod, j]
      · dsimp only [f]; rw [dite_eq_right hc, dite_eq_right hc]
        let j : Fin N := ⟨c.1 - N, by omega⟩
        have hw_split : w i = (z i - x j) ^ 2 * ∏ l ∈ Finset.univ.erase j, (z i - x l) ^ 2 :=
          (Finset.mul_prod_erase Finset.univ (fun l ↦ (z i - x l) ^ 2) (Finset.mem_univ j)).symm
        rw [hw_split, mul_assoc, mul_left_comm ((z i - x j) ^ 2),
          mul_inv_cancel₀ (pow_ne_zero 2 (hzx i j)), mul_one]
        simp [Polynomial.eval_prod, j]
    have hprod_deg : ∀ j : Fin N,
        (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (x l)) ^ 2).natDegree =
          2 * (N - 1) := fun j ↦ by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun l _ ↦ (Polynomial.monic_X_sub_C _).pow 2]
      have hterm : ∀ l : Fin N, ((Polynomial.X - Polynomial.C (x l)) ^ 2).natDegree = 2 :=
        fun l ↦ by rw [(Polynomial.monic_X_sub_C _).natDegree_pow 2, Polynomial.natDegree_X_sub_C]
      simp [hterm, Finset.card_erase_of_mem (Finset.mem_univ j), mul_comm]
    have hf_lt : ∀ c : Fin (2 * N), (f c).natDegree < 2 * N := fun c ↦ by
      by_cases hc : c.1 < N
      · dsimp only [f]; rw [dite_eq_left hc]
        have hq :
            (∏ l ∈ Finset.univ.erase (⟨c.1, hc⟩ : Fin N),
              (Polynomial.X - Polynomial.C (x l)) ^ 2).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun l _ ↦ (Polynomial.monic_X_sub_C _).pow 2
        rw [(Polynomial.monic_X_sub_C _).natDegree_mul hq, Polynomial.natDegree_X_sub_C,
          hprod_deg]
        omega
      · dsimp only [f]; rw [dite_eq_right hc, hprod_deg]; have := c.isLt; omega
    let Vz : Matrix (Fin (2 * N)) (Fin (2 * N)) K :=
      Matrix.of fun i k : Fin (2 * N) ↦ (Polynomial.X ^ (2 * N - 1 - k.1) : K[X]).eval (z i)
    let Crev : Matrix (Fin (2 * N)) (Fin (2 * N)) K :=
      Matrix.of fun k c : Fin (2 * N) ↦ (f c).coeff (2 * N - 1 - k.1)
    have hB_mul : B = Vz * Crev := by
      ext i c
      rw [Matrix.mul_apply, hf_entry i c, eval_eq_sum_fin _ (hf_lt c)]
      simp only [Vz, Crev, Matrix.of_apply, Polynomial.eval_pow, Polynomial.eval_X]
      exact (sum_fin_rev_idx (fun t ↦ z i ^ t * (f c).coeff t)).symm
    have hVz_det : Vz.det = vdmProd z :=
      det_monicPoly_rev z (fun k : Fin (2 * N) ↦ Polynomial.X ^ k.1)
        (fun _ ↦ Polynomial.monic_X_pow _) (fun _ ↦ Polynomial.natDegree_X_pow _)
    let Wx := confluentPolyMatrix (fun k : Fin (2 * N) ↦ (Polynomial.X ^ k.1 : K[X])) x
    let P := Wx * Crev
    have hP_top : ∀ (i : Fin N) (c : Fin (2 * N)), P ⟨i.1, by omega⟩ c = (f c).eval (x i) :=
      fun i c ↦ by
        simp only [P, Matrix.mul_apply, Wx, Crev, Matrix.of_apply, confluentPolyMatrix_apply,
          dite_eq_left i.isLt, Polynomial.eval_pow, Polynomial.eval_X, Fin.eta]
        rw [eval_eq_sum_fin _ (hf_lt c)]
        exact sum_fin_rev_idx (fun t ↦ x i ^ t * (f c).coeff t)
    have hP_bot : ∀ (i : Fin N) (c : Fin (2 * N)),
        P ⟨N + i.1, by omega⟩ c = (f c).derivative.eval (x i) := fun i c ↦ by
      have hi_nlt : ¬ (⟨N + i.1, by omega⟩ : Fin (2 * N)).1 < N := by simp
      have hxi : x ⟨(⟨N + i.1, by omega⟩ : Fin (2 * N)).1 - N, by omega⟩ = x i :=
        congr_arg x (Fin.ext (by dsimp; omega))
      simp only [P, Matrix.mul_apply, Wx, Crev, Matrix.of_apply, confluentPolyMatrix_apply,
        dite_eq_right hi_nlt, hxi]
      rw [deriv_eval_eq_sum_fin _ (hf_lt c)]
      exact sum_fin_rev_idx
        (fun t ↦ (Polynomial.X ^ t : K[X]).derivative.eval (x i) * (f c).coeff t)
    let d : Fin N → K := fun j ↦ ∏ l ∈ Finset.univ.erase j, (x j - x l) ^ 2
    let e : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
      finSumFinEquiv.trans (finCongr (two_mul N).symm)
    let σcol : Equiv.Perm (Fin (2 * N)) :=
      (finCongr (two_mul N).symm).permCongr (finAddFlip.trans (finCongr rfl))
    have hσ_sign : Equiv.Perm.sign σcol = (-1 : ℤˣ) ^ (N * N) := by
      rw [Equiv.Perm.sign_permCongr]; exact TauCeti.sign_finAddFlip_trans_finCongr N N
    have hP_block :
        (P.submatrix id σcol).submatrix e e =
          Matrix.fromBlocks (Matrix.diagonal d) 0
            (Matrix.of fun i j : Fin N ↦ P (e (Sum.inr i)) (σcol (e (Sum.inl j))))
            (Matrix.diagonal d) := by
      have he_inl : ∀ i : Fin N, e (Sum.inl i) = ⟨i.1, by omega⟩ := fun i ↦ by ext; simp [e]
      have he_inr : ∀ i : Fin N, e (Sum.inr i) = ⟨N + i.1, by omega⟩ := fun i ↦ by
        ext; simp [e]; omega
      have hσ_inl : ∀ j : Fin N, σcol (e (Sum.inl j)) = ⟨N + j.1, by omega⟩ := fun j ↦ by
        ext; simp [σcol, e, finAddFlip_apply_castAdd]; omega
      have hσ_inr : ∀ j : Fin N, σcol (e (Sum.inr j)) = ⟨j.1, by omega⟩ := fun j ↦ by
        ext
        simp only [finCongr_refl, Equiv.trans_refl, Equiv.trans_apply,
          finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat, finCongr_apply,
          Equiv.permCongr_apply, finCongr_symm, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast,
          σcol, e]
        have hnat : j.addNat N = Fin.natAdd N j := Fin.ext (by simp [Nat.add_comm])
        rw [hnat, finAddFlip_apply_natAdd]; simp
      ext a b
      rcases a with i | i <;> rcases b with j | j
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁,
          Matrix.diagonal_apply]
        rw [hσ_inl, he_inl, hP_top]; dsimp only [f]; rw [dite_eq_right (by omega)]
        rw [eval_erase_prod_sq]
        by_cases hij : i = j
        · subst hij; simp [d]
        · simp [hij]
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [hσ_inr, he_inl, hP_top]; dsimp only [f]
        rw [dite_eq_left j.isLt, Polynomial.eval_mul, eval_erase_prod_sq]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · simp
      · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂,
          Matrix.diagonal_apply]
        rw [hσ_inr, he_inr, hP_bot]; dsimp only [f]
        rw [dite_eq_left j.isLt, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C,
          one_mul, Polynomial.eval_add, Polynomial.eval_mul]
        by_cases hij : i = j
        · subst hij; simp [eval_erase_prod_sq, d]
        · rw [eval_erase_prod_sq, ite_eq_right hij, deriv_eval_erase_prod_sq_ne x hij, mul_zero,
            zero_add, ite_eq_right hij]
    have hd_prod : (∏ j : Fin N, d j) = vdmProd x ^ 4 := by
      have hsq : (∏ j : Fin N, d j) =
          (∏ j : Fin N, ∏ l ∈ Finset.univ.erase j, (x j - x l)) ^ 2 := by
        simp_rw [d, Finset.prod_pow]
      rw [hsq, prod_erase_eq_vdmProd_sq, mul_pow, ← pow_mul]
      have hev : ((-1 : K) ^ (N * (N - 1) / 2 * 2)) = 1 := by rw [mul_comm, pow_mul]; simp
      rw [hev, one_mul]; ring
    have hP_det : Wx.det * Crev.det = (-1 : K) ^ (N * N) * vdmProd x ^ 8 := by
      have hsub : ((P.submatrix id σcol).submatrix e e).det = (-1 : K) ^ (N * N) * P.det := by
        rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute', hσ_sign,
          Units.val_pow_eq_pow_val]; simp
      rw [hP_block, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, hd_prod] at hsub
      have hpow_neg : (-1 : K) ^ (N * N) * (-1 : K) ^ (N * N) = 1 := by rw [← mul_pow]; simp
      rw [← Matrix.det_mul, show P.det = (-1 : K) ^ (N * N) * ((-1 : K) ^ (N * N) * P.det) by
        rw [← mul_assoc, hpow_neg, one_mul], ← hsub]; ring
    have hWx_val : Wx.det = (-1 : K) ^ (N * (N + 1) / 2) * vdmProd x ^ 4 :=
      det_confluentPolyMatrix (fun k : Fin (2 * N) ↦ (Polynomial.X ^ k.1 : K[X]))
        (fun _ ↦ Polynomial.monic_X_pow _) (fun _ ↦ Polynomial.natDegree_X_pow _) x
    have hWx_ne : Wx.det ≠ 0 := by
      rw [hWx_val]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (pow_ne_zero 4 (vdmProd_ne_zero_iff.mpr hx))
    have hCrev_det : Crev.det = (-1 : K) ^ (N * (N + 3) / 2) * vdmProd x ^ 4 := by
      apply mul_left_cancel₀ hWx_ne
      have hsign :
          (-1 : K) ^ (N * (N + 1) / 2) * (-1 : K) ^ (N * (N + 3) / 2) = (-1 : K) ^ (N * N) := by
        rw [← pow_add]; exact neg_one_pow_eq_of_mod_two (tri_succ_add_tri_three_mod_two N)
      rw [hP_det, hWx_val, ← hsign]; ring
    rw [eq_div_iff hw_ne, mul_comm _ (∏ i, w i), ← hB_det, hB_mul, Matrix.det_mul, hVz_det,
      hCrev_det]; ring
  · rw [Function.Injective] at hx; push Not at hx
    rcases hx with ⟨j₁, j₂, hj, hne⟩
    have hcne : (⟨j₁.1, by omega⟩ : Fin (2 * N)) ≠ ⟨j₂.1, by omega⟩ :=
      fun h ↦ hne (Fin.ext (congr_arg (Fin.val : Fin (2 * N) → ℕ) h))
    have hzero : (confluentCauchyMatrix z x).det = 0 :=
      Matrix.det_zero_of_column_eq hcne fun i ↦ by
        simp [confluentCauchyMatrix_apply, j₁.isLt, j₂.isLt, hj]
    rw [hzero, vdmProd_eq_zero_iff.mpr ⟨j₁, j₂, hj, hne⟩]; simp

/-- Nonvanishing criterion for `Matrix.confluentCauchyMatrix`. -/
theorem det_confluentCauchyMatrix_ne_zero_iff {N : ℕ} {z : Fin (2 * N) → K} {x : Fin N → K}
    (hzx : ∀ i j, z i - x j ≠ 0) :
    (confluentCauchyMatrix z x).det ≠ 0 ↔
      Function.Injective z ∧ Function.Injective x := by
  have hden : (∏ i : Fin (2 * N), ∏ j : Fin N, (z i - x j) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 (hzx i j)
  have hneg : (-1 : K) ^ (N * (N + 3) / 2) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [det_confluentCauchyMatrix hzx, div_ne_zero_iff, and_iff_left hden,
    mul_ne_zero_iff, mul_ne_zero_iff, and_iff_right hneg, pow_ne_zero_iff (by norm_num),
    vdmProd_ne_zero_iff, vdmProd_ne_zero_iff]

/-- Invertibility criterion for `Matrix.confluentCauchyMatrix`. -/
theorem isUnit_confluentCauchyMatrix_iff {N : ℕ} {z : Fin (2 * N) → K} {x : Fin N → K}
    (hzx : ∀ i j, z i - x j ≠ 0) :
    IsUnit (confluentCauchyMatrix z x) ↔
      Function.Injective z ∧ Function.Injective x := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_confluentCauchyMatrix_ne_zero_iff hzx]

end ConfluentCauchy

/-! ### 3. Low-order and sharpness witnesses -/

section Witnesses

/-- Concrete `(N, M) = (2, 1)` witness over `ℚ` for `Matrix.det_rectCauchyLeft` with `x = [2, 5]`,
`y = [1]`, and `p = [1]`. -/
theorem det_rectCauchyLeft_witness_two_one :
    let x : Fin 2 → ℚ := fun i ↦ if i = 0 then 2 else 5
    let y : Fin 1 → ℚ := fun _ ↦ 1
    let p : Fin 1 → ℚ[X] := fun _ ↦ 1
    (rectCauchyLeftMatrix (by omega : 1 ≤ 2) x y p).det = 3 / 4 := by
  dsimp only
  have hxy : ∀ (i : Fin 2) (j : Fin 1), (if i = 0 then (2 : ℚ) else 5) - 1 ≠ 0 :=
    fun i _ ↦ by fin_cases i <;> norm_num
  rw [det_rectCauchyLeft (by omega : 1 ≤ 2) hxy _ (fun _ ↦ Polynomial.monic_one)
    (fun k ↦ by fin_cases k; simp), vdmProd_two, vdmProd_one, Fin.prod_univ_two,
    Fin.prod_univ_one]
  norm_num

/-- Concrete `(N, M) = (1, 2)` witness over `ℚ` for `Matrix.det_rectCauchyRight` with `x = [4]`,
`y = [1, 3]`, and `p = [1]`. -/
theorem det_rectCauchyRight_witness_one_two :
    let x : Fin 1 → ℚ := fun _ ↦ 4
    let y : Fin 2 → ℚ := fun j ↦ if j = 0 then 1 else 3
    let p : Fin 1 → ℚ[X] := fun _ ↦ 1
    (rectCauchyRightMatrix (by omega : 1 ≤ 2) x y p).det = -2 / 3 := by
  dsimp only
  have hxy : ∀ (i : Fin 1) (j : Fin 2), (4 : ℚ) - (if j = 0 then 1 else 3) ≠ 0 :=
    fun _ j ↦ by fin_cases j <;> norm_num
  rw [det_rectCauchyRight (by omega : 1 ≤ 2) hxy _ (fun _ ↦ Polynomial.monic_one)
    (fun k ↦ by fin_cases k; simp), vdmProd_one, vdmProd_two, Fin.prod_univ_one,
    Fin.prod_univ_two]
  norm_num

/-- Concrete `N = 1` witness over `ℚ` for `Matrix.det_confluentCauchyMatrix` with `z = [2, 3]`
and `x = [0]`. -/
theorem det_confluentCauchyMatrix_witness_one :
    let z : Fin 2 → ℚ := fun i ↦ if i = 0 then 2 else 3
    let x : Fin 1 → ℚ := fun _ ↦ 0
    (confluentCauchyMatrix z x).det = -1 / 36 := by
  dsimp only
  have hzx : ∀ (i : Fin 2) (j : Fin 1), (if i = 0 then (2 : ℚ) else 3) - 0 ≠ 0 :=
    fun i _ ↦ by fin_cases i <;> norm_num
  rw [det_confluentCauchyMatrix hzx, vdmProd_two, vdmProd_one, Fin.prod_univ_two,
    Fin.prod_univ_one]
  norm_num

/-- Concrete `N = 2` witness over `ℚ` for `Matrix.det_confluentCauchyMatrix` with
`z = [2, 3, 4, 5]` and `x = [0, 1]`. -/
theorem det_confluentCauchyMatrix_witness_two :
    let z : Fin 4 → ℚ := fun i ↦ (i.1 : ℚ) + 2
    let x : Fin 2 → ℚ := fun j ↦ (j.1 : ℚ)
    (confluentCauchyMatrix z x).det = -1 / 691200 := by
  dsimp only
  have hzx : ∀ (i : Fin 4) (j : Fin 2), ((i.1 : ℚ) + 2) - (j.1 : ℚ) ≠ 0 :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  rw [det_confluentCauchyMatrix hzx]
  have hvz : vdmProd (fun i : Fin 4 ↦ (i.1 : ℚ) + 2) = 12 := by
    rw [vdmProd_def, Fin.prod_univ_four]
    have h0 : (Finset.Ioi (0 : Fin 4)) = {1, 2, 3} := by decide
    have h1 : (Finset.Ioi (1 : Fin 4)) = {2, 3} := by decide
    have h2 : (Finset.Ioi (2 : Fin 4)) = {3} := by decide
    have h3 : (Finset.Ioi (3 : Fin 4)) = ∅ := by decide
    rw [h0, h1, h2, h3]; simp [Finset.prod_insert]; norm_num
  have hvx : vdmProd (fun j : Fin 2 ↦ (j.1 : ℚ)) = -1 := by rw [vdmProd_two]; norm_num
  have hden : (∏ i : Fin 4, ∏ j : Fin 2, (((i.1 : ℚ) + 2) - (j.1 : ℚ)) ^ 2) = 8294400 := by
    rw [Fin.prod_univ_four, Fin.prod_univ_two]; norm_num
  rw [hvz, hvx, hden]; norm_num

/-- Sharpness witness for `Matrix.det_confluentCauchyMatrix`: at `N = 2` with `z = [0, 1, 2, 3]`
and `x = [0, -1]`, we have `z 0 = x 0` so the denominator vanishes while totalized `0⁻¹ = 0`
yields determinant `-23 / 5184`. -/
theorem det_confluentCauchyMatrix_pole_witness_two :
    let z : Fin 4 → ℚ := fun i ↦ (i.1 : ℚ)
    let x : Fin 2 → ℚ := fun j ↦ if j = 0 then 0 else -1
    Function.Injective z ∧ Function.Injective x ∧ z 0 - x 0 = 0 ∧
      (confluentCauchyMatrix z x).det ≠
        (-1 : ℚ) ^ (2 * (2 + 3) / 2) * vdmProd z * vdmProd x ^ 4 /
          ∏ i : Fin 4, ∏ j : Fin 2, (z i - x j) ^ 2 := by
  dsimp only
  have hz : Function.Injective (fun i : Fin 4 ↦ (i.1 : ℚ)) :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have hx : Function.Injective (fun j : Fin 2 ↦ if j = 0 then (0 : ℚ) else -1) :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  refine ⟨hz, hx, by norm_num, ?_⟩
  have hden : (∏ i : Fin 4, ∏ j : Fin 2, ((i.1 : ℚ) - if j = 0 then 0 else -1) ^ 2) = 0 := by
    rw [Fin.prod_univ_four, Fin.prod_univ_two]; norm_num
  have hdet :
      (confluentCauchyMatrix (fun i : Fin 4 ↦ (i.1 : ℚ))
        (fun j : Fin 2 ↦ if j = 0 then (0 : ℚ) else -1)).det = -23 / 5184 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_three,
      Matrix.submatrix_apply, Fin.succAbove, confluentCauchyMatrix_apply]
    norm_num
  rw [hden, div_zero, hdet]; norm_num

end Witnesses

end Matrix
