/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import PaperLib.NumericalAnalysis.FiniteDifference.DividedDifference

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Lagrange

/-!
# Newton Basis Matrix and Zero-Node Divided-Difference Factorization

This module develops the lower-triangular Newton basis matrix, its determinant and vector
factorization of Newton divided differences, and the zero-node divided-difference derivative limit
and norm-squared factorization identities, all proved unconditionally under standard Lean axioms:

1. **Newton basis matrix (`dividedDiffMatrix`)**: the `k × k` lower-triangular matrix with
   `(i, j)`-entry `∏ l < j, (x i - x l)`, its lower-triangularity and diagonal formulas, and its
   determinant `∏ i, ∏ l < i, (x i - x l)` (as well as the pair-product form over
   `p.1 < p.2`).
2. **Newton vector identity (`dividedDiffPrefix`, `mulVec_dividedDiffMatrix_dividedDiffPrefix`)**:
   for injective nodes `x : Fin k → K` over a field `K`, multiplying `dividedDiffMatrix x` by the
   prefix divided-difference vector `j ↦ dividedDiff (Finset.Iic j) x f` recovers
   `i ↦ f (x i)`.
3. **Zero-node divided-difference insert and derivative limit (`dividedDiffInsert`,
   `zeroNodeDividedDiffDeriv`)**: when `f` vanishes on all `k` base nodes `x i` and `w ∉ range x`,
   `dividedDiffInsert x w f = f w / ∏ i, (w - x i)`. Over a nontrivially normed field `𝕜`, if `x`
   is injective and `f` is differentiable at `x q`, then `dividedDiffInsert x w f` tends along
   `𝓝[≠] (x q)` to `f' (x q) / ∏ i ≠ q, (x q - x i)`, and the product of `‖f' (x q)‖ ^ 2`
   factors as `‖(dividedDiffMatrix x).det‖ ^ 4 * ∏ q, ‖zeroNodeDividedDiffDeriv x f' q‖ ^ 2`.
4. **Symmetric cluster-block double-product identity (`prod_norm_sq_sub_sq_eq_prod_ne`)**: for any
   symmetric relation `r : Fin k → Fin k → Prop` and points `x : Fin k → E` in a seminormed
   additive commutative group, the square of the upper-triangular `i < j ∧ r i j` norm-squared
   product equals the full off-diagonal `p ≠ q ∧ r q p` double product.
5. **Non-vacuity and sharpness witnesses**: concrete active witnesses on `ℚ` and `ℂ` together with
   counterexamples refuting the matrix identity, norm-squared factorization, and cluster-block
   identity when injectivity or symmetry is omitted.

## Main definitions

* `FiniteDifference.dividedDiffMatrix`: the `k × k` lower-triangular Newton basis matrix with
  `(i, j)`-entry `∏ l < j, (x i - x l)`.
* `FiniteDifference.dividedDiffPrefix`: the prefix divided-difference vector
  `j ↦ dividedDiff (Finset.Iic j) x f`.
* `FiniteDifference.dividedDiffInsert`: divided difference of `f` on the `(k + 1)`-node tuple
  `Fin.snoc x w`.
* `FiniteDifference.zeroNodeDividedDiffDeriv`: derivative limit value
  `f' (x q) / ∏ i ≠ q, (x q - x i)` for `dividedDiffInsert x w f` as `w → x q`.

## Main results

* `FiniteDifference.dividedDiffMatrix_def`, `FiniteDifference.dividedDiffMatrix_apply`,
  `FiniteDifference.dividedDiffMatrix_eq_zero_of_lt`,
  `FiniteDifference.dividedDiffMatrix_isLowerTriangular`, `FiniteDifference.dividedDiffMatrix_diag`,
  `FiniteDifference.det_dividedDiffMatrix`, `FiniteDifference.det_dividedDiffMatrix_eq_prod_lt`:
  definitional formulas, lower-triangularity, and determinant identities for the Newton basis
  matrix.
* `FiniteDifference.dividedDiffPrefix_def`,
  `FiniteDifference.mulVec_dividedDiffMatrix_dividedDiffPrefix`: Newton vector identity.
* `FiniteDifference.dividedDiffInsert_def`, `FiniteDifference.dividedDiffInsert_eq_div_of_vanish`,
  `FiniteDifference.zeroNodeDividedDiffDeriv_def`,
  `FiniteDifference.tendsto_dividedDiffInsert_of_vanish`,
  `FiniteDifference.prod_norm_sq_deriv_eq_det_pow_four_mul`: zero-node divided-difference insert,
  derivative limit, and determinant norm-fourth factorization.
* `FiniteDifference.prod_norm_sq_sub_sq_eq_prod_ne`: symmetric cluster-block double-product
  identity.
* `FiniteDifference.exists_dividedDiffMatrix_mulVec_rat`,
  `FiniteDifference.exists_tendsto_dividedDiffInsert_complex`,
  `FiniteDifference.exists_mulVec_dividedDiffMatrix_ne_of_not_injective_rat`,
  `FiniteDifference.exists_prod_norm_sq_deriv_ne_of_not_injective_complex`,
  `FiniteDifference.exists_prod_norm_sq_sub_sq_ne_of_not_symmetric_complex`: non-vacuity and
  sharpness witnesses on `ℚ` and `ℂ`.

## References

* E. Isaacson and H. B. Keller, *Analysis of Numerical Methods* (1994), Dover Publications,
  New York, Ch. 6 (§6.1), ISBN 978-0-486-66029-5.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Texts in Applied
  Mathematics 12, Springer, New York, 2002, Ch. 2 (§2.1), `doi:10.1007/978-0-387-21738-3`,
  ISBN 978-0-387-95452-3.

## Tags

Newton basis matrix, divided differences, Vandermonde determinant, Lagrange interpolation
-/

public section

open Filter Topology

namespace FiniteDifference

section MatrixDef

variable {k : ℕ} {K : Type*} [CommRing K]

/-- The lower-triangular Newton basis matrix associated with nodes `x : Fin k → K`, whose
`(i, j)`-entry is `∏ l < j, (x i - x l)`. -/
@[expose] def dividedDiffMatrix (x : Fin k → K) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun (i j : Fin k) ↦
    ∏ l ∈ Finset.univ.filter (fun l : Fin k ↦ (l : ℕ) < (j : ℕ)), (x i - x l)

/-- Definitional formula for `dividedDiffMatrix`. -/
theorem dividedDiffMatrix_def (x : Fin k → K) :
    dividedDiffMatrix x =
      Matrix.of fun (i j : Fin k) ↦
        ∏ l ∈ Finset.univ.filter (fun l : Fin k ↦ (l : ℕ) < (j : ℕ)), (x i - x l) :=
  rfl

/-- Entrywise evaluation of `dividedDiffMatrix`. -/
@[simp]
theorem dividedDiffMatrix_apply (x : Fin k → K) (i j : Fin k) :
    dividedDiffMatrix x i j =
      ∏ l ∈ Finset.univ.filter (fun l : Fin k ↦ (l : ℕ) < (j : ℕ)), (x i - x l) :=
  rfl

/-- Strict upper-triangular entries of `dividedDiffMatrix` vanish. -/
theorem dividedDiffMatrix_eq_zero_of_lt (x : Fin k → K) {i j : Fin k} (hij : (i : ℕ) < j) :
    dividedDiffMatrix x i j = 0 := by
  rw [dividedDiffMatrix_apply]
  refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩) ?_
  exact sub_self (x i)

/-- The Newton basis matrix `dividedDiffMatrix x` is lower triangular. -/
theorem dividedDiffMatrix_isLowerTriangular (x : Fin k → K) :
    (dividedDiffMatrix x).IsLowerTriangular := fun _ _ hij ↦
  dividedDiffMatrix_eq_zero_of_lt x hij

/-- Diagonal formula for `dividedDiffMatrix`. -/
theorem dividedDiffMatrix_diag (x : Fin k → K) (i : Fin k) :
    dividedDiffMatrix x i i =
      ∏ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i), (x i - x l) :=
  rfl

/-- Determinant of `dividedDiffMatrix` as an iterated product over `l < i`. -/
theorem det_dividedDiffMatrix (x : Fin k → K) :
    (dividedDiffMatrix x).det =
      ∏ i : Fin k, ∏ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i), (x i - x l) := by
  rw [Matrix.det_of_isLowerTriangular _ (dividedDiffMatrix_isLowerTriangular x)]
  rfl

/-- Pair-product formula for the determinant of `dividedDiffMatrix`. -/
theorem det_dividedDiffMatrix_eq_prod_lt (x : Fin k → K) :
    (dividedDiffMatrix x).det =
      ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2), (x p.2 - x p.1) := by
  rw [det_dividedDiffMatrix]
  have hprod :
      ∏ i : Fin k, ∏ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i), (x i - x l) =
        ∏ i : Fin k, ∏ l : Fin k, (if l < i then x i - x l else 1) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_filter]
  rw [hprod, Finset.prod_comm, ← Finset.prod_product', Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  split_ifs <;> rfl

end MatrixDef

section NewtonVector

private lemma card_Iic_fin {k : ℕ} (i : Fin k) : (Finset.Iic i).card = i.val + 1 := by
  rw [← Finset.card_map (Fin.valEmbedding : Fin k ↪ ℕ)]
  have hmap : (Finset.Iic i).map Fin.valEmbedding = Finset.Iic i.val := by
    ext a
    simp only [Finset.mem_map, Finset.mem_Iic, Fin.valEmbedding_apply, Fin.le_def]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
  rw [hmap, Nat.card_Iic]

private lemma card_filter_lt_fin {k : ℕ} (i : Fin k) :
    (Finset.univ.filter (fun l : Fin k ↦ (l : ℕ) < (i : ℕ))).card = i.val := by
  rw [← Finset.card_map (Fin.valEmbedding : Fin k ↪ ℕ)]
  have hmap :
      (Finset.univ.filter (fun l : Fin k ↦ (l : ℕ) < (i : ℕ))).map Fin.valEmbedding =
        Finset.range i.val := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨l, hl, rfl⟩; exact hl
    · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
  rw [hmap, Finset.card_range]

private lemma newton_poly_reconstruct {k : ℕ} {K : Type*} [Field K] {x : Fin k → K}
    (hx : Function.Injective x) (m : ℕ) (hm : m < k) :
    ∀ P : Polynomial K, P.degree < ((m + 1 : ℕ) : WithBot ℕ) →
      P = ∑ j ∈ Finset.Iic (⟨m, hm⟩ : Fin k),
        Polynomial.C (dividedDiff (Finset.Iic j) x (fun t ↦ P.eval t)) *
          ∏ l ∈ Finset.univ.filter (fun l : Fin k ↦ (l : ℕ) < (j : ℕ)),
            (Polynomial.X - Polynomial.C (x l)) := by
  induction m with
  | zero =>
    intro P hP
    have hIic : Finset.Iic (⟨0, hm⟩ : Fin k) = {⟨0, hm⟩} := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    have hfilt :
        Finset.univ.filter (fun l : Fin k ↦ (l : ℕ) < ((⟨0, hm⟩ : Fin k) : ℕ)) = ∅ := by
      ext l
      simp
    rw [hIic, Finset.sum_singleton, hIic, hfilt, Finset.prod_empty, mul_one,
      dividedDiff_singleton]
    have hdeg : P.degree ≤ 0 := by
      rw [Polynomial.degree_le_iff_coeff_zero]
      intro d hd
      rw [Polynomial.degree_lt_iff_coeff_zero] at hP
      exact hP d (by exact_mod_cast hd)
    rw [Polynomial.eq_C_of_degree_le_zero hdeg]
    simp
  | succ m ih =>
    intro P hP
    let i : Fin k := ⟨m + 1, hm⟩
    let i0 : Fin k := ⟨m, by omega⟩
    -- Step 1: Identify the `(m + 1)`-th coefficient of `P` with its prefix divided difference.
    have hIic_card : (Finset.Iic i).card = m + 2 := card_Iic_fin i
    have hP_lt : P.degree < (Finset.Iic i).card := by
      rw [hIic_card]; exact hP
    have hcoeff : dividedDiff (Finset.Iic i) x (fun t ↦ P.eval t) = P.coeff (m + 1) := by
      have hc := Lagrange.coeff_eq_sum hx.injOn hP_lt
      rw [hIic_card, show m + 2 - 1 = m + 1 by omega] at hc
      rw [hc, dividedDiff_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [nodalWeight_eq_inv_prod, div_eq_mul_inv]
    -- Step 2: Subtract the leading Newton basis term to drop degree strictly below `m + 1`.
    let s : Finset (Fin k) := Finset.univ.filter (fun l : Fin k ↦ (l : ℕ) < (i : ℕ))
    let M : Polynomial K := ∏ l ∈ s, (Polynomial.X - Polynomial.C (x l))
    have hs_card : s.card = m + 1 := card_filter_lt_fin i
    have hM_monic : M.Monic := Polynomial.monic_prod_X_sub_C x s
    have hM_natDeg : M.natDegree = m + 1 := by
      rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, hs_card]
    have hM_deg : M.degree = ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hM_monic.ne_zero, hM_natDeg]
    let c : K := dividedDiff (Finset.Iic i) x (fun t ↦ P.eval t)
    let Q : Polynomial K := P - Polynomial.C c * M
    have hQ_deg : Q.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro d hd
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hd with rfl | hgt
      · rw [← hM_natDeg, Polynomial.Monic.coeff_natDegree hM_monic, mul_one, hM_natDeg]
        dsimp only [c]
        rw [hcoeff, sub_self]
      · have hPd : P.coeff d = 0 := by
          rw [Polynomial.degree_lt_iff_coeff_zero] at hP
          exact hP d (by omega)
        have hMd : M.coeff d = 0 := by
          apply Polynomial.coeff_eq_zero_of_degree_lt
          rw [hM_deg]
          exact_mod_cast hgt
        rw [hPd, hMd, mul_zero, sub_zero]
    -- Step 3: Apply the induction hypothesis to `Q`, whose prefix divided differences match `P`.
    have hQ_ih := ih (by omega) Q hQ_deg
    have hIic_split : Finset.Iic i = insert i (Finset.Iic i0) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      dsimp only [i, i0]
      omega
    have hi_not_mem : i ∉ Finset.Iic i0 := by
      simp only [Finset.mem_Iic, Fin.le_def, i, i0]
      omega
    have hQ_congr : ∀ j ∈ Finset.Iic i0,
        dividedDiff (Finset.Iic j) x (fun t ↦ Q.eval t) =
          dividedDiff (Finset.Iic j) x (fun t ↦ P.eval t) := by
      intro j hj
      refine dividedDiff_congr fun r hr ↦ ?_
      have hr' : (r : ℕ) < (i : ℕ) := by
        have h1 := Finset.mem_Iic.mp hr
        have h2 := Finset.mem_Iic.mp hj
        simp only [Fin.le_def] at h1 h2
        dsimp only [i, i0] at h2 ⊢
        omega
      have hM_zero : M.eval (x r) = 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr'⟩) ?_
        simp
      simp [Q, hM_zero]
    calc P = Q + Polynomial.C c * M := by ring
      _ = (∑ j ∈ Finset.Iic i0,
            Polynomial.C (dividedDiff (Finset.Iic j) x (fun t ↦ P.eval t)) *
              ∏ l ∈ Finset.univ.filter (fun l : Fin k ↦ (l : ℕ) < (j : ℕ)),
                (Polynomial.X - Polynomial.C (x l))) +
            Polynomial.C c * M := by
          congr 1
          rw [hQ_ih]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hQ_congr j hj]
      _ = ∑ j ∈ Finset.Iic i,
            Polynomial.C (dividedDiff (Finset.Iic j) x (fun t ↦ P.eval t)) *
              ∏ l ∈ Finset.univ.filter (fun l : Fin k ↦ (l : ℕ) < (j : ℕ)),
                (Polynomial.X - Polynomial.C (x l)) := by
          rw [hIic_split, Finset.sum_insert hi_not_mem, add_comm]

variable {k : ℕ} {K : Type*} [Field K]

/-- The prefix divided-difference vector `j ↦ dividedDiff (Finset.Iic j) x f`. -/
@[expose] noncomputable def dividedDiffPrefix (x : Fin k → K) (f : K → K) (j : Fin k) : K :=
  dividedDiff (Finset.Iic j) x f

/-- Definitional formula for `dividedDiffPrefix`. -/
theorem dividedDiffPrefix_def (x : Fin k → K) (f : K → K) (j : Fin k) :
    dividedDiffPrefix x f j = dividedDiff (Finset.Iic j) x f :=
  rfl

/-- Newton vector identity: for injective nodes `x : Fin k → K`, multiplying
`dividedDiffMatrix x` by the prefix divided-difference vector `dividedDiffPrefix x f` recovers the
sample vector `fun i ↦ f (x i)`. -/
theorem mulVec_dividedDiffMatrix_dividedDiffPrefix {x : Fin k → K} (hx : Function.Injective x)
    (f : K → K) :
    (dividedDiffMatrix x).mulVec (dividedDiffPrefix x f) = fun i ↦ f (x i) := by
  ext i
  rw [Matrix.mulVec]
  simp only [dotProduct]
  have hsum_split :
      ∑ j : Fin k, dividedDiffMatrix x i j * dividedDiffPrefix x f j =
        ∑ j ∈ Finset.Iic i, dividedDiffMatrix x i j * dividedDiffPrefix x f j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ j ≤ i)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ j ≤ i),
          dividedDiffMatrix x i j * dividedDiffPrefix x f j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hij : (i : ℕ) < j := by
        have h := (Finset.mem_filter.mp hj).2
        exact Fin.lt_def.mp (not_le.mp h)
      rw [dividedDiffMatrix_eq_zero_of_lt x hij, zero_mul]
    rw [hzero, add_zero]
    congr 1
    ext j
    simp
  rw [hsum_split]
  let P : Polynomial K := Lagrange.interpolate (Finset.Iic i) x (fun r ↦ f (x r))
  have hP_deg : P.degree < ((i.val + 1 : ℕ) : WithBot ℕ) := by
    have hcard : (Finset.Iic i).card = i.val + 1 := card_Iic_fin i
    have hlt := Lagrange.degree_interpolate_lt (s := Finset.Iic i) (fun r ↦ f (x r)) hx.injOn
    rw [hcard] at hlt
    exact_mod_cast hlt
  have hP_rec :=
    congr_arg (Polynomial.eval (x i)) (newton_poly_reconstruct hx i.val i.isLt P hP_deg)
  have hP_eval : P.eval (x i) = f (x i) :=
    Lagrange.eval_interpolate_at_node (fun r ↦ f (x r)) hx.injOn (Finset.mem_Iic.mpr le_rfl)
  rw [hP_eval, Polynomial.eval_finsetSum] at hP_rec
  rw [hP_rec]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, dividedDiffMatrix_apply,
    dividedDiffPrefix_def, mul_comm (dividedDiff (Finset.Iic j) x _)]
  congr 1
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp
  · refine dividedDiff_congr fun r hr ↦ ?_
    have hr_mem : r ∈ Finset.Iic i :=
      Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hr).trans (Finset.mem_Iic.mp hj))
    exact (Lagrange.eval_interpolate_at_node (fun s ↦ f (x s)) hx.injOn hr_mem).symm

end NewtonVector

section ZeroNodeInsert

/-- Divided difference of `f` on the `(k + 1)`-node tuple obtained by appending `w` to `x`. -/
@[expose] noncomputable def dividedDiffInsert {k : ℕ} {K : Type*} [Field K] (x : Fin k → K)
    (w : K) (f : K → K) : K :=
  dividedDiff (Finset.univ : Finset (Fin (k + 1))) (Fin.snoc x w) f

/-- Definitional formula for `dividedDiffInsert`. -/
theorem dividedDiffInsert_def {k : ℕ} {K : Type*} [Field K] (x : Fin k → K) (w : K)
    (f : K → K) :
    dividedDiffInsert x w f =
      dividedDiff (Finset.univ : Finset (Fin (k + 1))) (Fin.snoc x w) f :=
  rfl

/-- If `f` vanishes at every node `x i` and `w ∉ Set.range x`, then the augmented divided
difference `dividedDiffInsert x w f` factors as `f w / ∏ i, (w - x i)`. -/
theorem dividedDiffInsert_eq_div_of_vanish {k : ℕ} {K : Type*} [Field K] {x : Fin k → K} {w : K}
    {f : K → K} (hw : w ∉ Set.range x) (hf : ∀ i, f (x i) = 0) :
    dividedDiffInsert x w f = f w / ∏ i : Fin k, (w - x i) := by
  have hprod_ne : ∏ i : Fin k, (w - x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (fun h ↦ hw ⟨i, h.symm⟩)
  rw [dividedDiffInsert_def, dividedDiff_def, Fin.sum_univ_castSucc]
  have hcast :
      ∑ i : Fin k, f (Fin.snoc (α := fun _ ↦ K) x w i.castSucc) *
          nodalWeight Finset.univ (Fin.snoc (α := fun _ ↦ K) x w) i.castSucc = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [Fin.snoc_castSucc, hf i, zero_mul]
  rw [hcast, zero_add, Fin.snoc_last, nodalWeight_eq_inv_prod]
  have herase :
      (Finset.univ : Finset (Fin (k + 1))).erase (Fin.last k) =
        Finset.univ.image Fin.castSucc := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    constructor
    · intro hj
      exact Fin.exists_castSucc_eq.mpr hj
    · rintro ⟨i, rfl⟩
      exact Fin.castSucc_ne_last i
  rw [herase, Finset.prod_image (fun a _ b _ h ↦ Fin.castSucc_injective k h)]
  have hprod_eq :
      ∏ i : Fin k,
          (Fin.snoc (α := fun _ ↦ K) x w (Fin.last k) -
            Fin.snoc (α := fun _ ↦ K) x w i.castSucc) =
        ∏ i : Fin k, (w - x i) :=
    Finset.prod_congr rfl fun i _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  rw [hprod_eq, eq_div_iff hprod_ne, mul_assoc, inv_mul_cancel₀ hprod_ne, mul_one]

/-- Derivative limit value `f' (x q) / ∏ i ≠ q, (x q - x i)` for `dividedDiffInsert x w f` as
`w → x q` when `f` vanishes on `x`. -/
@[expose] noncomputable def zeroNodeDividedDiffDeriv {k : ℕ} {K : Type*} [Field K] (x : Fin k → K)
    (f' : K → K) (q : Fin k) : K :=
  f' (x q) / ∏ i ∈ Finset.univ.erase q, (x q - x i)

/-- Definitional formula for `zeroNodeDividedDiffDeriv`. -/
theorem zeroNodeDividedDiffDeriv_def {k : ℕ} {K : Type*} [Field K] (x : Fin k → K) (f' : K → K)
    (q : Fin k) :
    zeroNodeDividedDiffDeriv x f' q = f' (x q) / ∏ i ∈ Finset.univ.erase q, (x q - x i) :=
  rfl

/-- Over any nontrivially normed field, if `x` is injective, `f` vanishes on all nodes `x i`, and
`f` has derivative `f' (x q)` at `x q`, then `dividedDiffInsert x w f` tends to
`zeroNodeDividedDiffDeriv x f' q` along `𝓝[≠] (x q)`. -/
theorem tendsto_dividedDiffInsert_of_vanish {k : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {x : Fin k → 𝕜} (hx : Function.Injective x) {f f' : 𝕜 → 𝕜} {q : Fin k}
    (hf : ∀ i, f (x i) = 0) (hf' : HasDerivAt f (f' (x q)) (x q)) :
    Tendsto (fun w ↦ dividedDiffInsert x w f) (𝓝[≠] (x q))
      (𝓝 (zeroNodeDividedDiffDeriv x f' q)) := by
  classical
  let S : Finset 𝕜 := (Finset.univ.erase q).image x
  have hxq_not_mem : x q ∉ (S : Set 𝕜) := by
    simp only [S, Finset.coe_image, Finset.coe_erase, Finset.coe_univ, Set.mem_image,
      Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, not_exists, not_and]
    intro i hi hxi
    exact hi (hx hxi)
  have hnot_S : ∀ᶠ w in 𝓝[≠] (x q), w ∉ S :=
    nhdsWithin_le_nhds ((S.isClosed.isOpen_compl).mem_nhds hxq_not_mem)
  have hne : ∀ᶠ w in 𝓝[≠] (x q), w ≠ x q := self_mem_nhdsWithin
  have heq :
      (fun w ↦ slope f (x q) w / ∏ i ∈ Finset.univ.erase q, (w - x i)) =ᶠ[𝓝[≠] (x q)]
        (fun w ↦ dividedDiffInsert x w f) := by
    filter_upwards [hne, hnot_S] with w hw_ne hw_S
    have hw_range : w ∉ Set.range x := by
      rintro ⟨i, rfl⟩
      rcases eq_or_ne i q with rfl | hiq
      · exact hw_ne rfl
      · exact hw_S (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hiq, Finset.mem_univ i⟩, rfl⟩)
    rw [dividedDiffInsert_eq_div_of_vanish hw_range hf,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ w - x i) (Finset.mem_univ q),
      slope_def_field, hf q, sub_zero, div_div, mul_comm (w - x q)]
  have hslope : Tendsto (slope f (x q)) (𝓝[≠] (x q)) (𝓝 (f' (x q))) := hf'.tendsto_slope
  have hcont_prod : Continuous (fun w : 𝕜 ↦ ∏ i ∈ Finset.univ.erase q, (w - x i)) :=
    continuous_finsetProd _ fun i _ ↦ continuous_id.sub continuous_const
  have hprod_tendsto :
      Tendsto (fun w : 𝕜 ↦ ∏ i ∈ Finset.univ.erase q, (w - x i)) (𝓝[≠] (x q))
        (𝓝 (∏ i ∈ Finset.univ.erase q, (x q - x i))) :=
    (hcont_prod.tendsto (x q)).mono_left nhdsWithin_le_nhds
  have hprod_ne : ∏ i ∈ Finset.univ.erase q, (x q - x i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr ?_
    exact fun h ↦ (Finset.mem_erase.mp hi).1 (hx h.symm)
  exact (hslope.div hprod_tendsto hprod_ne).congr' heq

end ZeroNodeInsert

section ClusterBlock

/-- Symmetric cluster-block double-product identity: for any symmetric relation `r` on `Fin k`
and points `x : Fin k → E` in a seminormed additive commutative group, the square of the
upper-triangular norm-squared product equals the full off-diagonal double product. -/
theorem prod_norm_sq_sub_sq_eq_prod_ne {k : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (x : Fin k → E) {r : Fin k → Fin k → Prop} [DecidableRel r] (hr : Std.Symm r) :
    (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ r i j), ‖x j - x i‖ ^ 2) ^ 2 =
      ∏ q : Fin k, ∏ p ∈ Finset.univ.filter (fun p ↦ p ≠ q ∧ r q p), ‖x q - x p‖ ^ 2 := by
  have hsplit : ∀ q : Fin k,
      Finset.univ.filter (fun p ↦ p ≠ q ∧ r q p) =
        Finset.univ.filter (fun p ↦ p < q ∧ r q p) ∪
          Finset.univ.filter (fun p ↦ q < p ∧ r q p) := by
    intro q
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun ⟨hpq, hrqp⟩ ↦ (lt_or_gt_of_ne hpq).imp (fun h ↦ ⟨h, hrqp⟩) (fun h ↦ ⟨h, hrqp⟩),
      fun h ↦ h.elim (fun ⟨hlt, hrqp⟩ ↦ ⟨hlt.ne, hrqp⟩) (fun ⟨hgt, hrqp⟩ ↦ ⟨hgt.ne', hrqp⟩)⟩
  have hdisj : ∀ q : Fin k,
      Disjoint (Finset.univ.filter (fun p ↦ p < q ∧ r q p))
        (Finset.univ.filter (fun p ↦ q < p ∧ r q p)) := by
    intro q
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2.1
    have h2 := (Finset.mem_filter.mp hp2).2.1
    exact lt_asymm h1 h2
  have hrhs_split :
      ∏ q : Fin k, ∏ p ∈ Finset.univ.filter (fun p ↦ p ≠ q ∧ r q p), ‖x q - x p‖ ^ 2 =
        (∏ q : Fin k, ∏ p ∈ Finset.univ.filter (fun p ↦ p < q ∧ r q p), ‖x q - x p‖ ^ 2) *
          (∏ q : Fin k, ∏ p ∈ Finset.univ.filter (fun p ↦ q < p ∧ r q p),
            ‖x q - x p‖ ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [hsplit q, Finset.prod_union (hdisj q)]
  have hP1 :
      ∏ q : Fin k, ∏ p ∈ Finset.univ.filter (fun p ↦ p < q ∧ r q p), ‖x q - x p‖ ^ 2 =
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ r i j), ‖x j - x i‖ ^ 2 := by
    have h1 :
        ∏ q : Fin k, ∏ p ∈ Finset.univ.filter (fun p ↦ p < q ∧ r q p), ‖x q - x p‖ ^ 2 =
          ∏ q : Fin k, ∏ p : Fin k, (if p < q ∧ r q p then ‖x q - x p‖ ^ 2 else 1) :=
      Finset.prod_congr rfl fun q _ ↦ Finset.prod_filter _ _
    have h2 :
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ r i j), ‖x j - x i‖ ^ 2 =
          ∏ i : Fin k, ∏ j : Fin k, (if i < j ∧ r i j then ‖x j - x i‖ ^ 2 else 1) :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_filter _ _
    rw [h1, h2, Finset.prod_comm]
    refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
    have hiff : r q p ↔ r p q := ⟨fun h ↦ hr.symm q p h, fun h ↦ hr.symm p q h⟩
    simp only [hiff]
  have hP2 :
      ∏ q : Fin k, ∏ p ∈ Finset.univ.filter (fun p ↦ q < p ∧ r q p), ‖x q - x p‖ ^ 2 =
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ r i j), ‖x j - x i‖ ^ 2 := by
    refine Finset.prod_congr rfl fun q _ ↦ Finset.prod_congr rfl fun p _ ↦ ?_
    rw [norm_sub_rev]
  rw [hrhs_split, hP1, hP2, sq]

/-- Determinant norm-fourth factorization: for injective nodes `x : Fin k → 𝕜` over a normed
field, the product of `‖f' (x q)‖ ^ 2` factors as `‖(dividedDiffMatrix x).det‖ ^ 4` times the
product of `‖zeroNodeDividedDiffDeriv x f' q‖ ^ 2`. -/
theorem prod_norm_sq_deriv_eq_det_pow_four_mul {k : ℕ} {𝕜 : Type*} [NormedField 𝕜]
    {x : Fin k → 𝕜} (hx : Function.Injective x) (f' : 𝕜 → 𝕜) :
    ∏ q : Fin k, ‖f' (x q)‖ ^ 2 =
      ‖(dividedDiffMatrix x).det‖ ^ 4 * ∏ q : Fin k, ‖zeroNodeDividedDiffDeriv x f' q‖ ^ 2 := by
  have hfactor : ∀ q : Fin k,
      f' (x q) =
        (∏ i ∈ Finset.univ.erase q, (x q - x i)) * zeroNodeDividedDiffDeriv x f' q := by
    intro q
    have hprod_ne : ∏ i ∈ Finset.univ.erase q, (x q - x i) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr ?_
      exact fun h ↦ (Finset.mem_erase.mp hi).1 (hx h.symm)
    rw [zeroNodeDividedDiffDeriv_def, mul_div_cancel₀ _ hprod_ne]
  have hlhs :
      ∏ q : Fin k, ‖f' (x q)‖ ^ 2 =
        (∏ q : Fin k, ∏ i ∈ Finset.univ.erase q, ‖x q - x i‖ ^ 2) *
          ∏ q : Fin k, ‖zeroNodeDividedDiffDeriv x f' q‖ ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    conv_lhs => rw [hfactor q]
    rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  have hcluster :=
    prod_norm_sq_sub_sq_eq_prod_ne x (r := fun _ _ : Fin k ↦ True) ⟨fun _ _ h ↦ h⟩
  have hErase : ∀ q : Fin k,
      Finset.univ.filter (fun p ↦ p ≠ q ∧ True) = Finset.univ.erase q := by
    intro q; ext p; simp [Finset.mem_erase]
  have hUpper :
      ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ True), ‖x j - x i‖ ^ 2 =
        ‖(dividedDiffMatrix x).det‖ ^ 2 := by
    rw [det_dividedDiffMatrix, norm_prod, ← Finset.prod_pow]
    have h1 :
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ True), ‖x j - x i‖ ^ 2 =
          ∏ i : Fin k, ∏ j : Fin k, (if i < j then ‖x j - x i‖ ^ 2 else 1) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Finset.prod_filter]
    have h2 :
        ∏ i : Fin k, ‖∏ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i), (x i - x l)‖ ^ 2 =
          ∏ i : Fin k, ∏ l : Fin k, (if l < i then ‖x i - x l‖ ^ 2 else 1) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [norm_prod, ← Finset.prod_pow, Finset.prod_filter]
    rw [h1, h2, Finset.prod_comm]
  have hprod_eq :
      ∏ q : Fin k, ∏ i ∈ Finset.univ.erase q, ‖x q - x i‖ ^ 2 =
        ‖(dividedDiffMatrix x).det‖ ^ 4 := by
    have hcluster' := hcluster
    simp_rw [hErase] at hcluster'
    rw [← hcluster', hUpper, ← pow_mul]
  rw [hlhs, hprod_eq]

end ClusterBlock

section Witnesses

/-- Active non-vacuity witness on `ℚ` (`k = 2`): nodes `1, 2` and `f(t) = (t - 1) * (t - 2)`
satisfy the determinant nonvanishing, Newton vector identity, and zero-node divided-difference
insert identity at `w = 4`. -/
theorem exists_dividedDiffMatrix_mulVec_rat :
    ∃ (x : Fin 2 → ℚ) (f : ℚ → ℚ),
      Function.Injective x ∧
        (dividedDiffMatrix x).det ≠ 0 ∧
        (dividedDiffMatrix x).mulVec (dividedDiffPrefix x f) = (fun i ↦ f (x i)) ∧
        dividedDiffInsert x 4 f = f 4 / ∏ i : Fin 2, (4 - x i) ∧
        dividedDiffInsert x 4 f = 1 := by
  let x : Fin 2 → ℚ := fun i ↦ (i : ℚ) + 1
  let f : ℚ → ℚ := fun t ↦ (t - 1) * (t - 2)
  have hx : Function.Injective x := fun a b h ↦ by
    dsimp only [x] at h
    exact Fin.val_injective (Nat.cast_injective (by linarith : (a : ℚ) = (b : ℚ)))
  have hdet : (dividedDiffMatrix x).det ≠ 0 := by
    rw [det_dividedDiffMatrix, Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    exact sub_ne_zero.mpr (hx.ne (Finset.mem_filter.mp hl).2.ne')
  have hw : (4 : ℚ) ∉ Set.range x := by
    rintro ⟨i, hi⟩
    fin_cases i <;> norm_num [x] at hi
  have hvan : ∀ i : Fin 2, f (x i) = 0 := fun i ↦ by
    fin_cases i <;> norm_num [f, x]
  have hins := dividedDiffInsert_eq_div_of_vanish hw hvan
  have hval : dividedDiffInsert x 4 f = 1 := by
    rw [hins, Fin.prod_univ_two]
    norm_num [f, x]
  exact ⟨x, f, hx, hdet, mulVec_dividedDiffMatrix_dividedDiffPrefix hx f, hins, hval⟩

/-- Active non-vacuity witness on `ℂ` (`k = 2`): nodes `1, 2` and `f(t) = (t - 1) * (t - 2)`
satisfy the zero-node derivative limit and nonzero determinant norm-fourth factorization. -/
theorem exists_tendsto_dividedDiffInsert_complex :
    ∃ (x : Fin 2 → ℂ) (f f' : ℂ → ℂ),
      Function.Injective x ∧
        (∀ q : Fin 2,
          Tendsto (fun w ↦ dividedDiffInsert x w f) (𝓝[≠] (x q))
            (𝓝 (zeroNodeDividedDiffDeriv x f' q))) ∧
        ∏ q : Fin 2, ‖f' (x q)‖ ^ 2 =
          ‖(dividedDiffMatrix x).det‖ ^ 4 *
            ∏ q : Fin 2, ‖zeroNodeDividedDiffDeriv x f' q‖ ^ 2 ∧
        0 < ∏ q : Fin 2, ‖f' (x q)‖ ^ 2 := by
  let x : Fin 2 → ℂ := fun i ↦ (i : ℂ) + 1
  let f : ℂ → ℂ := fun t ↦ (t - 1) * (t - 2)
  let f' : ℂ → ℂ := fun t ↦ 2 * t - 3
  have hx : Function.Injective x := fun a b h ↦ by
    dsimp only [x] at h
    have hnat : (a : ℂ) = (b : ℂ) := add_right_cancel h
    exact Fin.val_injective (Nat.cast_injective hnat)
  have hvan : ∀ i : Fin 2, f (x i) = 0 := fun i ↦ by
    fin_cases i <;> norm_num [f, x]
  have hderiv : ∀ q : Fin 2, HasDerivAt f (f' (x q)) (x q) := fun q ↦ by
    have h1 : HasDerivAt (fun t : ℂ ↦ t - 1) 1 (x q) := (hasDerivAt_id (x q)).sub_const 1
    have h2 : HasDerivAt (fun t : ℂ ↦ t - 2) 1 (x q) := (hasDerivAt_id (x q)).sub_const 2
    have hmul := h1.mul h2
    convert hmul using 1
    dsimp only [f']
    ring
  have hpos : 0 < ∏ q : Fin 2, ‖f' (x q)‖ ^ 2 := by
    rw [Fin.prod_univ_two]
    norm_num [f', x]
  exact ⟨x, f, f', hx, fun q ↦ tendsto_dividedDiffInsert_of_vanish hx hvan (hderiv q),
    prod_norm_sq_deriv_eq_det_pow_four_mul hx f', hpos⟩

/-- Sharpness witness on `ℚ` (`k = 3`): when `x` is not injective (`x = ![0, 0, 1]`),
`mulVec_dividedDiffMatrix_dividedDiffPrefix` fails for `f(t) = 1`. -/
theorem exists_mulVec_dividedDiffMatrix_ne_of_not_injective_rat :
    ∃ (x : Fin 3 → ℚ) (f : ℚ → ℚ),
      (dividedDiffMatrix x).mulVec (dividedDiffPrefix x f) ≠ (fun i ↦ f (x i)) := by
  let x : Fin 3 → ℚ := ![0, 0, 1]
  let f : ℚ → ℚ := fun _ ↦ 1
  refine ⟨x, f, fun h ↦ ?_⟩
  have h2 := congr_fun h 2
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
  have hm0 : dividedDiffMatrix x 2 0 = 1 := by
    rw [dividedDiffMatrix_apply]
    have hf : Finset.univ.filter (fun l : Fin 3 ↦ (l : ℕ) < (0 : Fin 3)) = ∅ := by decide
    rw [hf, Finset.prod_empty]
  have hm1 : dividedDiffMatrix x 2 1 = 1 := by
    rw [dividedDiffMatrix_apply]
    have hf : Finset.univ.filter (fun l : Fin 3 ↦ (l : ℕ) < (1 : Fin 3)) = {0} := by decide
    rw [hf, Finset.prod_singleton]
    norm_num [x]
  have hm2 : dividedDiffMatrix x 2 2 = 1 := by
    rw [dividedDiffMatrix_apply]
    have hf : Finset.univ.filter (fun l : Fin 3 ↦ (l : ℕ) < (2 : Fin 3)) = {0, 1} := by decide
    rw [hf, Finset.prod_pair (by decide)]
    norm_num [x]
  have hp0 : dividedDiffPrefix x f 0 = 1 := by
    rw [dividedDiffPrefix_def]
    have hIic : (Finset.Iic (0 : Fin 3)) = {0} := by decide
    rw [hIic, dividedDiff_singleton]
  have hp1 : dividedDiffPrefix x f 1 = 0 := by
    rw [dividedDiffPrefix_def]
    have hIic : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
    rw [hIic, dividedDiff_pair (by decide)]
    norm_num [f, x]
  have hp2 : dividedDiffPrefix x f 2 = 1 := by
    rw [dividedDiffPrefix_def, dividedDiff_def]
    have hIic : (Finset.Iic (2 : Fin 3)) = {0, 1, 2} := by decide
    rw [hIic]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, nodalWeight_def]
    have he0 : ({0, 1, 2} : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have he1 : ({0, 1, 2} : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have he2 : ({0, 1, 2} : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [he0, he1, he2, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide)]
    norm_num [f, x]
  rw [hm0, hm1, hm2, hp0, hp1, hp2] at h2
  norm_num [f] at h2

/-- Sharpness witness on `ℂ` (`k = 2`): when `x` is not injective (`x = ![0, 0]`),
`prod_norm_sq_deriv_eq_det_pow_four_mul` fails for `f'(t) = 1`. -/
theorem exists_prod_norm_sq_deriv_ne_of_not_injective_complex :
    ∃ (x : Fin 2 → ℂ) (f' : ℂ → ℂ),
      ∏ q : Fin 2, ‖f' (x q)‖ ^ 2 ≠
        ‖(dividedDiffMatrix x).det‖ ^ 4 *
          ∏ q : Fin 2, ‖zeroNodeDividedDiffDeriv x f' q‖ ^ 2 := by
  let x : Fin 2 → ℂ := fun _ ↦ 0
  let f' : ℂ → ℂ := fun _ ↦ 1
  refine ⟨x, f', ?_⟩
  have hdet : (dividedDiffMatrix x).det = 0 := by
    rw [det_dividedDiffMatrix, Fin.prod_univ_two]
    have hf1 : Finset.univ.filter (fun l : Fin 2 ↦ l < 1) = {0} := by decide
    rw [hf1, Finset.prod_singleton]
    simp [x]
  rw [hdet]
  simp [f']

/-- Sharpness witness on `ℂ` (`k = 2`): when `r` is not symmetric (`r i j := i < j`),
`prod_norm_sq_sub_sq_eq_prod_ne` fails for `x = ![0, 2]`. -/
theorem exists_prod_norm_sq_sub_sq_ne_of_not_symmetric_complex :
    ∃ (x : Fin 2 → ℂ) (r : Fin 2 → Fin 2 → Prop) (_ : DecidableRel r),
      (∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ r i j), ‖x j - x i‖ ^ 2) ^ 2 ≠
        ∏ q : Fin 2, ∏ p ∈ Finset.univ.filter (fun p ↦ p ≠ q ∧ r q p), ‖x q - x p‖ ^ 2 := by
  let x : Fin 2 → ℂ := ![0, 2]
  let r : Fin 2 → Fin 2 → Prop := fun i j ↦ i < j
  refine ⟨x, r, inferInstance, ?_⟩
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  have hL0 : Finset.univ.filter (fun j : Fin 2 ↦ 0 < j ∧ r 0 j) = {1} := by decide
  have hL1 : Finset.univ.filter (fun j : Fin 2 ↦ 1 < j ∧ r 1 j) = ∅ := by decide
  have hR0 : Finset.univ.filter (fun p : Fin 2 ↦ p ≠ 0 ∧ r 0 p) = {1} := by decide
  have hR1 : Finset.univ.filter (fun p : Fin 2 ↦ p ≠ 1 ∧ r 1 p) = ∅ := by decide
  rw [hL0, hL1, hR0, hR1]
  norm_num [x]

end Witnesses

end FiniteDifference
