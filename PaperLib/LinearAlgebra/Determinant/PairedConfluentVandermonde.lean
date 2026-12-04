/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.HermiteInterpolation
public import PaperLib.Probability.RandomMatrixUniversality.BBP.ConfluentVandermonde
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Paired and Difference-Bordered Confluent Vandermonde Determinants

Over arbitrary commutative rings `R`, this module develops the paired `2n × 2n` confluent
Vandermonde matrix `Matrix.pairedConfluentVandermonde` and the `(2n - 1) × (2n - 1)`
difference-bordered confluent Vandermonde matrix `Matrix.pairedConfluentDiff`, together with their
exact determinant identities in terms of `(Matrix.vandermonde lam).det ^ 4`:

1. **Paired confluent Vandermonde matrices** (`Matrix.pairedConfluentVandermonde`):
   for `lam : Fin n → R`, column `2j` evaluates `(lam j)^r` (`0 ≤ r < 2n`) and column `2j + 1`
   evaluates the formal derivative `r * (lam j)^(r - 1)` (with `0` at `r = 0`). Over any
   commutative ring `R`, unit-lower-triangular polynomial row reduction yields
   `(pairedConfluentVandermonde lam).det = (Matrix.vandermonde lam).det ^ 4`.
   Reindexing along `finCongr (Nat.mul_comm 2 n)` identifies `pairedConfluentVandermonde` with
   `Matrix.confluentVandermonde 2` from `HermiteInterpolation` (giving
   `(Matrix.confluentVandermonde 2 lam).det = (Matrix.vandermonde lam).det ^ 4` over
   `[CommRing R]`), and over `ℝ` its determinant agrees with `ProbabilityTheory.confluentMat`.
2. **Difference-bordered confluent Vandermonde matrices** (`Matrix.pairedConfluentDiff`):
   for `1 ≤ n` (totalized at `n = 0` as the empty `0 × 0` matrix with determinant `1`), rows
   `r : Fin (2n - 1)` carry exponents `r + 1`, with first `n - 1` columns
   `(lam c)^(r + 1) - (lam (n - 1))^(r + 1)` and last `n` columns `(r + 1) * (lam j)^r`.
   Bordering by row `0` (`e_{n-1}^T`) and column `n - 1` (`(lam (n - 1))^r`), clearing the
   differences via column operations, and permuting columns to paired order proves the exact
   signed determinant formula
   `(pairedConfluentDiff lam).det =`
   `(-1) ^ ((n - 1) * (n - 2) / 2) * (Matrix.vandermonde lam).det ^ 4`.
3. **Coalescent-node degeneracy and witnesses**:
   coalescence `lam i = lam j` (`i ≠ j`) forces both determinants to vanish over any commutative
   ring, characterizes vanishing over integral domains, and concrete `ℤ` evaluations confirm
   non-vacuity and the `(-1) ^ ((n - 1) * (n - 2) / 2)` sign at `n = 2` and `n = 3`.

## Main declarations

* `Matrix.pairedConfluentVandermonde`, `Matrix.pairedConfluentVandermonde_def`,
  `Matrix.pairedConfluentVandermonde_apply`, `Matrix.pairedConfluentVandermonde_even`,
  `Matrix.pairedConfluentVandermonde_odd`, `Matrix.map_pairedConfluentVandermonde`
* `Matrix.pairedConfluentVandermonde_reindex_eq_confluentVandermonde`,
  `Matrix.det_pairedConfluentVandermonde`, `Matrix.det_confluentVandermonde_two`,
  `Matrix.det_pairedConfluentVandermonde_eq_det_confluentMat`
* `Matrix.pairedConfluentDiff`, `Matrix.pairedConfluentDiff_def`,
  `Matrix.pairedConfluentDiff_apply`, `Matrix.map_pairedConfluentDiff`,
  `Matrix.det_pairedConfluentDiff_zero`, `Matrix.det_pairedConfluentDiff`
* `Matrix.det_pairedConfluentVandermonde_eq_zero_of_eq`,
  `Matrix.det_pairedConfluentVandermonde_eq_zero_iff`,
  `Matrix.det_pairedConfluentVandermonde_ne_zero_iff`,
  `Matrix.det_pairedConfluentDiff_eq_zero_of_eq`,
  `Matrix.det_pairedConfluentDiff_eq_zero_iff`,
  `Matrix.det_pairedConfluentDiff_ne_zero_iff`
* `Matrix.det_pairedConfluentDiff_fin_two`, `Matrix.det_pairedConfluentDiff_witness_fin_two`,
  `Matrix.det_pairedConfluentVandermonde_witness_fin_three`,
  `Matrix.det_pairedConfluentDiff_witness_fin_three`,
  `Matrix.det_pairedConfluentVandermonde_coalescent_witness`,
  `Matrix.det_pairedConfluentDiff_coalescent_witness`
-/

public section

open scoped Polynomial

namespace Matrix

/-! ### 1. Paired confluent Vandermonde matrices -/

section PairedConfluentVandermonde

section Semiring

variable {R : Type*} [Semiring R]

/-- The `(2 * n) × (2 * n)` paired confluent Vandermonde matrix associated with `lam : Fin n → R`,
having paired columns `(lam j ^ r, r * lam j ^ (r - 1))` for `j : Fin n` and `r : Fin (2 * n)`
(with derivative entry `0` at `r = 0`). -/
def pairedConfluentVandermonde {n : ℕ} (lam : Fin n → R) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.of fun r c ↦
    if c.val % 2 = 0 then (lam ⟨c.val / 2, by omega⟩) ^ r.val
    else if r.val = 0 then 0
    else (r.val : R) * (lam ⟨c.val / 2, by omega⟩) ^ (r.val - 1)

/-- Definitional expansion of `Matrix.pairedConfluentVandermonde`. -/
theorem pairedConfluentVandermonde_def {n : ℕ} (lam : Fin n → R) :
    pairedConfluentVandermonde lam = Matrix.of fun r c ↦
      if c.val % 2 = 0 then (lam ⟨c.val / 2, by omega⟩) ^ r.val
      else if r.val = 0 then 0
      else (r.val : R) * (lam ⟨c.val / 2, by omega⟩) ^ (r.val - 1) := by
  rfl

/-- Entrywise evaluation of `Matrix.pairedConfluentVandermonde`. -/
@[simp, grind =]
theorem pairedConfluentVandermonde_apply {n : ℕ} (lam : Fin n → R) (r c : Fin (2 * n)) :
    pairedConfluentVandermonde lam r c =
      if c.val % 2 = 0 then (lam ⟨c.val / 2, by omega⟩) ^ r.val
      else if r.val = 0 then 0
      else (r.val : R) * (lam ⟨c.val / 2, by omega⟩) ^ (r.val - 1) := by
  rfl

/-- Even-column evaluation of `Matrix.pairedConfluentVandermonde`. -/
theorem pairedConfluentVandermonde_even {n : ℕ} (lam : Fin n → R)
    (r : Fin (2 * n)) (j : Fin n) :
    pairedConfluentVandermonde lam r ⟨2 * j.val, by omega⟩ = (lam j) ^ r.val := by
  have hmod : (2 * j.val) % 2 = 0 := by omega
  have hdiv : (2 * j.val) / 2 = j.val := by omega
  simp [hmod, hdiv]

/-- Odd-column derivative evaluation of `Matrix.pairedConfluentVandermonde`. -/
theorem pairedConfluentVandermonde_odd {n : ℕ} (lam : Fin n → R)
    (r : Fin (2 * n)) (j : Fin n) :
    pairedConfluentVandermonde lam r ⟨2 * j.val + 1, by omega⟩ =
      if r.val = 0 then 0 else (r.val : R) * (lam j) ^ (r.val - 1) := by
  have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
  simp [hdiv]

/-- Functoriality of `Matrix.pairedConfluentVandermonde` under semiring homomorphisms. -/
@[simp]
theorem map_pairedConfluentVandermonde {S : Type*} [Semiring S] (φ : R →+* S) {n : ℕ}
    (lam : Fin n → R) :
    (pairedConfluentVandermonde lam).map φ = pairedConfluentVandermonde (φ ∘ lam) := by
  ext r c
  simp only [Matrix.map_apply, pairedConfluentVandermonde_apply, Function.comp_apply]
  split_ifs <;> simp

/-- Reindexing `Matrix.pairedConfluentVandermonde` along `finCongr (Nat.mul_comm 2 n)` recovers
`Matrix.confluentVandermonde 2` from Hermite interpolation. -/
theorem pairedConfluentVandermonde_reindex_eq_confluentVandermonde {n : ℕ} (lam : Fin n → R) :
    (pairedConfluentVandermonde lam).reindex
      (finCongr (Nat.mul_comm 2 n)) (finCongr (Nat.mul_comm 2 n)) =
      confluentVandermonde 2 lam := by
  ext r c
  have hfst : (finProdFinEquiv.symm c).1 = c.divNat := rfl
  have hsnd : (finProdFinEquiv.symm c).2 = c.modNat := rfl
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, confluentVandermonde_apply,
    jetVandermonde_apply, finCongr_symm, finCongr_apply, Fin.val_cast,
    pairedConfluentVandermonde_apply, hfst, hsnd, Fin.coe_modNat]
  have hdiv : c.divNat = ⟨c.val / 2, by omega⟩ := Fin.ext (by simp [Fin.coe_divNat])
  rw [hdiv]
  have hmod : c.val % 2 = 0 ∨ c.val % 2 = 1 := Nat.mod_two_eq_zero_or_one c.val
  rcases hmod with h0 | h1
  · simp [h0, Polynomial.eval_X_pow]
  · simp only [h1, Nat.one_ne_zero, ↓reduceIte, Polynomial.iterDeriv_one]
    rcases hr : r.val with _ | k
    · simp
    · simp

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

private lemma poly_eval_eq_sum_paired_even {n : ℕ} (lam : Fin n → R) (P : R[X])
    (hdeg : P.natDegree < 2 * n) (j : Fin n) :
    ∑ r : Fin (2 * n),
      P.coeff r.val * pairedConfluentVandermonde lam r ⟨2 * j.val, by omega⟩ =
      P.eval (lam j) := by
  rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [pairedConfluentVandermonde_even]

private lemma poly_deriv_eval_eq_sum_paired_odd {n : ℕ} (lam : Fin n → R) (P : R[X])
    (hdeg : P.natDegree < 2 * n) (j : Fin n) :
    ∑ r : Fin (2 * n),
      P.coeff r.val * pairedConfluentVandermonde lam r ⟨2 * j.val + 1, by omega⟩ =
      (Polynomial.derivative P).eval (lam j) := by
  have hd : (Polynomial.derivative P).natDegree < 2 * n :=
    lt_of_le_of_lt ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)) hdeg
  have hLHS :
      ∑ r : Fin (2 * n),
        P.coeff r.val * pairedConfluentVandermonde lam r ⟨2 * j.val + 1, by omega⟩ =
        ∑ r ∈ Finset.range (2 * n),
          P.coeff r * (if r = 0 then 0 else (r : R) * lam j ^ (r - 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pairedConfluentVandermonde_odd]
  rw [hLHS, Polynomial.eval_eq_sum_range' hd]
  cases hn : 2 * n with
  | zero => omega
  | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hgt : P.natDegree < m + 1 := hn ▸ hdeg
      have hlast : (Polynomial.derivative P).coeff m * lam j ^ m = 0 := by
        rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_derivative]
      push_cast
      ring

private lemma eval_prod_sq_zero {k : ℕ} (lam : Fin (k + 1) → R) (j : Fin k) :
    (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i.castSucc)) ^ 2).eval (lam j.castSucc) =
      0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma deriv_eval_prod_sq_zero {k : ℕ} (lam : Fin (k + 1) → R) (j : Fin k) :
    (Polynomial.derivative
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i.castSucc)) ^ 2)).eval
        (lam j.castSucc) = 0 := by
  rw [Polynomial.derivative_prod_finset,
    show Polynomial.eval (lam j.castSucc) = (Polynomial.evalRingHom (lam j.castSucc)) from rfl,
    map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change Polynomial.eval (lam j.castSucc) _ = 0
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  by_cases hij : i = j
  · subst hij
    simp [Polynomial.derivative_pow]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) (by simp),
      zero_mul]

private lemma det_vandermonde_succ {k : ℕ} (lam : Fin (k + 1) → R) :
    (vandermonde lam).det =
      (vandermonde (fun i : Fin k ↦ lam i.castSucc)).det *
        ∏ i : Fin k, (lam (Fin.last k) - lam i.castSucc) := by
  simp only [Matrix.det_vandermonde]
  rw [Fin.prod_univ_castSucc]
  have hlast : ∏ j ∈ Finset.Ioi (Fin.last k), (lam j - lam (Fin.last k)) = 1 := by
    have hempty : Finset.Ioi (Fin.last k) = ∅ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
      exact Fin.le_last j
    rw [hempty, Finset.prod_empty]
  rw [hlast, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hIoi : Finset.Ioi i.castSucc =
      insert (Fin.last k) ((Finset.Ioi i).image Fin.castSucc) := by
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [Fin.castSucc_lt_last]
    · simp [Fin.castSucc_lt_castSucc_iff]
  rw [hIoi, Finset.prod_insert (by simp),
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective k h), mul_comm]

/-- **Paired confluent Vandermonde determinant**: over any commutative ring `R`,
`(pairedConfluentVandermonde lam).det = (Matrix.vandermonde lam).det ^ 4`. -/
theorem det_pairedConfluentVandermonde : ∀ {n : ℕ} (lam : Fin n → R),
    (pairedConfluentVandermonde lam).det = (vandermonde lam).det ^ 4
  | 0, _ => by simp
  | k + 1, lam => by
      rcases subsingleton_or_nontrivial R with hs | hnt
      · exact Subsingleton.elim _ _
      · have : Nontrivial R := hnt
        let Q : R[X] := ∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i.castSucc)) ^ 2
        let Rpoly : R[X] := (Polynomial.X - Polynomial.C (lam (Fin.last k))) * Q
        have hQmonic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦
          (Polynomial.monic_X_sub_C _).pow 2
        have hRmonic : Rpoly.Monic := (Polynomial.monic_X_sub_C _).mul hQmonic
        have hdeg_each :
            ∀ i : Fin k, ((Polynomial.X - Polynomial.C (lam i.castSucc)) ^ 2).natDegree = 2 :=
          fun i ↦ by
            rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have hQdeg : Q.natDegree = 2 * k := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow 2]
          simp [hdeg_each, mul_comm]
        have hRdeg : Rpoly.natDegree = 2 * k + 1 := by
          rw [(Polynomial.monic_X_sub_C _).natDegree_mul hQmonic, Polynomial.natDegree_X_sub_C,
            hQdeg, add_comm]
        let L : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) R := Matrix.of fun r s ↦
          if r.val < 2 * k then if r = s then 1 else 0
          else if r.val = 2 * k then Q.coeff s.val
          else Rpoly.coeff s.val
        have hLlow : L.IsLowerTriangular := by
          intro r s hlt
          have hlt' : r.val < s.val := hlt
          have hne : r ≠ s := fun h ↦ by subst h; omega
          simp only [L, Matrix.of_apply, hne, ↓reduceIte]
          split_ifs with h1 h2
          · rfl
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hLdet : L.det = 1 := by
          rw [Matrix.det_of_isLowerTriangular _ hLlow]
          refine Finset.prod_eq_one fun r _ ↦ ?_
          simp only [L, Matrix.of_apply]
          split_ifs with h1 h2
          · simp
          · rw [h2, ← hQdeg]
            exact hQmonic.leadingCoeff
          · have hr : r.val = 2 * k + 1 := by omega
            rw [hr, ← hRdeg]
            exact hRmonic.leadingCoeff
        set M := L * pairedConfluentVandermonde lam
        have hMdet : (pairedConfluentVandermonde lam).det = M.det := by
          rw [Matrix.det_mul, hLdet, one_mul]
        rw [hMdet]
        let e : Fin (2 * k) ⊕ Fin 2 ≃ Fin (2 * (k + 1)) :=
          (finSumFinEquiv (m := 2 * k) (n := 2)).trans (finCongr (by omega))
        have he_inl : ∀ r : Fin (2 * k), (e (Sum.inl r)).val = r.val := fun r ↦ by
          simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
            finSumFinEquiv_apply_left, Fin.val_castAdd]
        have he_inr : ∀ r : Fin 2, (e (Sum.inr r)).val = 2 * k + r.val := fun r ↦ by
          simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
            finSumFinEquiv_apply_right, Fin.val_natAdd]
        rw [← Matrix.det_submatrix_equiv_self e M]
        have hblock : M.submatrix e e =
            Matrix.fromBlocks
              (pairedConfluentVandermonde (fun i : Fin k ↦ lam i.castSucc))
              (Matrix.of fun r c ↦ M (e (Sum.inl r)) (e (Sum.inr c)))
              0
              (Matrix.of fun r c ↦ M (e (Sum.inr r)) (e (Sum.inr c))) := by
          ext a b
          cases a with
          | inl r =>
              cases b with
              | inl c =>
                  simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, M,
                    Matrix.mul_apply]
                  have hr := he_inl r
                  have hc := he_inl c
                  have hlt : (e (Sum.inl r)).val < 2 * k := by rw [hr]; exact r.isLt
                  rw [Finset.sum_eq_single (e (Sum.inl r))]
                  · simp only [L, Matrix.of_apply, hlt, ↓reduceIte, one_mul]
                    simp only [pairedConfluentVandermonde_apply, hr, hc]
                    split_ifs <;> rfl
                  · intro s _ hs
                    simp only [L, Matrix.of_apply, hlt, ↓reduceIte, hs.symm, zero_mul]
                  · intro h; exact absurd (Finset.mem_univ _) h
              | inr c => simp
          | inr r =>
              cases b with
              | inl c =>
                  simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
                    M, Matrix.mul_apply]
                  have hc := he_inl c
                  set j : Fin k := ⟨c.val / 2, by omega⟩
                  fin_cases r
                  · have hr : (e (Sum.inr 0)).val = 2 * k := by simpa using he_inr 0
                    have hrow : ∀ s : Fin (2 * (k + 1)), L (e (Sum.inr 0)) s = Q.coeff s.val :=
                      fun s ↦ by simp [L, hr]
                    change ∑ s, L (e (Sum.inr 0)) s *
                        pairedConfluentVandermonde lam s (e (Sum.inl c)) = 0
                    simp_rw [hrow]
                    by_cases hmod : c.val % 2 = 0
                    · have hceq : e (Sum.inl c) = ⟨2 * j.castSucc.val, by omega⟩ :=
                        Fin.ext (by simp [hc, j]; omega)
                      rw [hceq, poly_eval_eq_sum_paired_even lam Q (by omega) j.castSucc]
                      exact eval_prod_sq_zero lam j
                    · have hceq : e (Sum.inl c) = ⟨2 * j.castSucc.val + 1, by omega⟩ :=
                        Fin.ext (by simp [hc, j]; omega)
                      rw [hceq, poly_deriv_eval_eq_sum_paired_odd lam Q (by omega) j.castSucc]
                      exact deriv_eval_prod_sq_zero lam j
                  · have hr : (e (Sum.inr 1)).val = 2 * k + 1 := by simpa using he_inr 1
                    have hrow :
                        ∀ s : Fin (2 * (k + 1)), L (e (Sum.inr 1)) s = Rpoly.coeff s.val :=
                      fun s ↦ by simp [L, hr]
                    change ∑ s, L (e (Sum.inr 1)) s *
                        pairedConfluentVandermonde lam s (e (Sum.inl c)) = 0
                    simp_rw [hrow]
                    by_cases hmod : c.val % 2 = 0
                    · have hceq : e (Sum.inl c) = ⟨2 * j.castSucc.val, by omega⟩ :=
                        Fin.ext (by simp [hc, j]; omega)
                      rw [hceq, poly_eval_eq_sum_paired_even lam Rpoly (by omega) j.castSucc]
                      simp [Rpoly, Q, eval_prod_sq_zero lam j]
                    · have hceq : e (Sum.inl c) = ⟨2 * j.castSucc.val + 1, by omega⟩ :=
                        Fin.ext (by simp [hc, j]; omega)
                      rw [hceq, poly_deriv_eval_eq_sum_paired_odd lam Rpoly (by omega) j.castSucc]
                      simp [Rpoly, Q, Polynomial.derivative_mul, eval_prod_sq_zero lam j,
                        deriv_eval_prod_sq_zero lam j]
              | inr c => simp
        rw [hblock, Matrix.det_fromBlocks_zero₂₁,
          det_pairedConfluentVandermonde (fun i : Fin k ↦ lam i.castSucc)]
        set B : Matrix (Fin 2) (Fin 2) R :=
          Matrix.of fun r c ↦ M (e (Sum.inr r)) (e (Sum.inr c))
        have hB00 : B 0 0 = ∏ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 := by
          simp only [B, Matrix.of_apply, M, Matrix.mul_apply]
          have hr : (e (Sum.inr 0)).val = 2 * k := by simpa using he_inr 0
          have hc : e (Sum.inr 0) = ⟨2 * (Fin.last k).val, by omega⟩ := Fin.ext (by simp [hr])
          have hrow : ∀ s, L (e (Sum.inr 0)) s = Q.coeff s.val := fun s ↦ by simp [L, hr]
          simp_rw [hrow]
          rw [hc, poly_eval_eq_sum_paired_even lam Q (by omega) (Fin.last k)]
          simp [Q, Polynomial.eval_prod]
        have hB10 : B 1 0 = 0 := by
          simp only [B, Matrix.of_apply, M, Matrix.mul_apply]
          have hr : (e (Sum.inr 1)).val = 2 * k + 1 := by simpa using he_inr 1
          have hc : e (Sum.inr 0) = ⟨2 * (Fin.last k).val, by omega⟩ :=
            Fin.ext (by simpa using he_inr 0)
          have hrow : ∀ s, L (e (Sum.inr 1)) s = Rpoly.coeff s.val := fun s ↦ by simp [L, hr]
          simp_rw [hrow]
          rw [hc, poly_eval_eq_sum_paired_even lam Rpoly (by omega) (Fin.last k)]
          simp [Rpoly]
        have hB11 : B 1 1 = ∏ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 := by
          simp only [B, Matrix.of_apply, M, Matrix.mul_apply]
          have hr : (e (Sum.inr 1)).val = 2 * k + 1 := by simpa using he_inr 1
          have hc : e (Sum.inr 1) = ⟨2 * (Fin.last k).val + 1, by omega⟩ := Fin.ext (by simp [hr])
          have hrow : ∀ s, L (e (Sum.inr 1)) s = Rpoly.coeff s.val := fun s ↦ by simp [L, hr]
          simp_rw [hrow]
          rw [hc, poly_deriv_eval_eq_sum_paired_odd lam Rpoly (by omega) (Fin.last k)]
          simp [Rpoly, Polynomial.derivative_mul, Q, Polynomial.eval_prod]
        have hBdet : B.det = (∏ i : Fin k, (lam (Fin.last k) - lam i.castSucc)) ^ 4 := by
          rw [Matrix.det_fin_two, hB00, hB10, hB11, mul_zero, sub_zero, ← Finset.prod_mul_distrib,
            ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun i _ ↦ by ring
        rw [hBdet, det_vandermonde_succ, mul_pow]

/-- Exact determinant formula for the Hermite confluent Vandermonde matrix of order `2` over
any commutative ring `R`. -/
theorem det_confluentVandermonde_two {n : ℕ} (lam : Fin n → R) :
    (confluentVandermonde 2 lam).det = (vandermonde lam).det ^ 4 := by
  rw [← pairedConfluentVandermonde_reindex_eq_confluentVandermonde, Matrix.det_reindex_self,
    det_pairedConfluentVandermonde]

/-- Over any commutative ring `R`, if `lam i = lam j` for distinct indices `i ≠ j`, then
`(pairedConfluentVandermonde lam).det = 0`. -/
theorem det_pairedConfluentVandermonde_eq_zero_of_eq {n : ℕ} {lam : Fin n → R}
    {i j : Fin n} (hij : i ≠ j) (h : lam i = lam j) :
    (pairedConfluentVandermonde lam).det = 0 := by
  have hcol : (⟨2 * i.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val, by omega⟩ := by
    intro hEq
    exact hij (Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega))
  refine Matrix.det_zero_of_column_eq hcol fun r ↦ ?_
  rw [pairedConfluentVandermonde_even, pairedConfluentVandermonde_even, h]

/-- Over an integral domain `R`, `(pairedConfluentVandermonde lam).det = 0` if and only if
two nodes coincide. -/
theorem det_pairedConfluentVandermonde_eq_zero_iff [IsDomain R] {n : ℕ} {lam : Fin n → R} :
    (pairedConfluentVandermonde lam).det = 0 ↔ ∃ i j : Fin n, lam i = lam j ∧ i ≠ j := by
  rw [det_pairedConfluentVandermonde, pow_eq_zero_iff (by decide),
    Matrix.det_vandermonde_eq_zero_iff]

/-- Over an integral domain `R`, `(pairedConfluentVandermonde lam).det ≠ 0` if and only if
`lam` is injective. -/
theorem det_pairedConfluentVandermonde_ne_zero_iff [IsDomain R] {n : ℕ} {lam : Fin n → R} :
    (pairedConfluentVandermonde lam).det ≠ 0 ↔ Function.Injective lam := by
  rw [det_pairedConfluentVandermonde, ne_eq, pow_eq_zero_iff (by decide), ← ne_eq,
    Matrix.det_vandermonde_ne_zero_iff]

end CommRing

/-- Over `ℝ`, the determinant of `Matrix.pairedConfluentVandermonde` coincides with that of
`ProbabilityTheory.confluentMat`. -/
theorem det_pairedConfluentVandermonde_eq_det_confluentMat {n : ℕ} (lam : Fin n → ℝ) :
    (pairedConfluentVandermonde lam).det = (ProbabilityTheory.confluentMat lam).det := by
  rw [det_pairedConfluentVandermonde, ProbabilityTheory.det_confluentMat,
    ProbabilityTheory.vandermondeProd_eq_det]

end PairedConfluentVandermonde

/-! ### 2. Difference-bordered confluent Vandermonde matrices -/

section PairedConfluentDiff

section Ring

variable {R : Type*} [Ring R]

/-- The `(2 * n - 1) × (2 * n - 1)` difference-bordered confluent Vandermonde matrix associated
with `lam : Fin n → R` (for `n = 0`, the empty `0 × 0` matrix with determinant `1`). For `1 ≤ n`
and row `r : Fin (2 * n - 1)` corresponding to exponent `r + 1`, the first `n - 1` columns hold
`lam c ^ (r + 1) - lam (n - 1) ^ (r + 1)` and the last `n` columns hold
`(r + 1) * lam (c - (n - 1)) ^ r`. -/
def pairedConfluentDiff {n : ℕ} (lam : Fin n → R) :
    Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R :=
  Matrix.of fun (r c : Fin (2 * n - 1)) ↦
    have hcn : c.val < 2 * n - 1 := c.isLt
    if hc : c.val < n - 1 then
      (lam ⟨c.val, by omega⟩) ^ (r.val + 1) - (lam ⟨n - 1, by omega⟩) ^ (r.val + 1)
    else
      ((r.val + 1 : ℕ) : R) * (lam ⟨c.val - (n - 1), by omega⟩) ^ r.val

/-- Definitional expansion of `Matrix.pairedConfluentDiff`. -/
theorem pairedConfluentDiff_def {n : ℕ} (lam : Fin n → R) :
    pairedConfluentDiff lam = Matrix.of fun (r c : Fin (2 * n - 1)) ↦
      have hcn : c.val < 2 * n - 1 := c.isLt
      if hc : c.val < n - 1 then
        (lam ⟨c.val, by omega⟩) ^ (r.val + 1) - (lam ⟨n - 1, by omega⟩) ^ (r.val + 1)
      else
        ((r.val + 1 : ℕ) : R) * (lam ⟨c.val - (n - 1), by omega⟩) ^ r.val := by
  rfl

/-- Entrywise evaluation of `Matrix.pairedConfluentDiff`. -/
@[simp, grind =]
theorem pairedConfluentDiff_apply {n : ℕ} (lam : Fin n → R) (r c : Fin (2 * n - 1)) :
    pairedConfluentDiff lam r c =
      have hcn : c.val < 2 * n - 1 := c.isLt
      if hc : c.val < n - 1 then
        (lam ⟨c.val, by omega⟩) ^ (r.val + 1) - (lam ⟨n - 1, by omega⟩) ^ (r.val + 1)
      else
        ((r.val + 1 : ℕ) : R) * (lam ⟨c.val - (n - 1), by omega⟩) ^ r.val := by
  rfl

/-- Functoriality of `Matrix.pairedConfluentDiff` under ring homomorphisms. -/
@[simp]
theorem map_pairedConfluentDiff {S : Type*} [Ring S] (φ : R →+* S) {n : ℕ} (lam : Fin n → R) :
    (pairedConfluentDiff lam).map φ = pairedConfluentDiff (φ ∘ lam) := by
  ext r c
  simp only [Matrix.map_apply, pairedConfluentDiff_apply, Function.comp_apply]
  split_ifs <;> simp

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- For `n = 0`, `Matrix.pairedConfluentDiff` is the empty `0 × 0` matrix with determinant `1`. -/
theorem det_pairedConfluentDiff_zero (lam : Fin 0 → R) :
    (pairedConfluentDiff lam).det = 1 := by
  simp

private def unpairPerm (n : ℕ) : Equiv.Perm (Fin (2 * n)) where
  toFun c :=
    if hc : c.val < n then ⟨2 * c.val, by omega⟩
    else ⟨2 * (c.val - n) + 1, by omega⟩
  invFun j :=
    if hj : j.val % 2 = 0 then ⟨j.val / 2, by omega⟩
    else ⟨n + j.val / 2, by omega⟩
  left_inv c := by
    by_cases hc : c.val < n
    · simp only [hc, ↓reduceDIte]
      have hmod : (2 * c.val) % 2 = 0 := by omega
      simp only [hmod, ↓reduceDIte]
      exact Fin.ext (by simp)
    · simp only [hc, ↓reduceDIte]
      have hmod : (2 * (c.val - n) + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceDIte]
      exact Fin.ext (by simp; omega)
  right_inv j := by
    by_cases hj : j.val % 2 = 0
    · simp only [hj, ↓reduceDIte]
      have hlt : j.val / 2 < n := by omega
      simp only [hlt, ↓reduceDIte]
      exact Fin.ext (by simp; omega)
    · simp only [hj, ↓reduceDIte]
      have hge : ¬ n + j.val / 2 < n := by omega
      simp only [hge, ↓reduceDIte]
      exact Fin.ext (by simp; omega)

private lemma unpairPerm_apply_lt {n : ℕ} (c : Fin (2 * n)) (hc : c.val < n) :
    (unpairPerm n c).val = 2 * c.val := by
  simp [unpairPerm, hc]

private lemma unpairPerm_apply_ge {n : ℕ} (c : Fin (2 * n)) (hc : n ≤ c.val) :
    (unpairPerm n c).val = 2 * (c.val - n) + 1 := by
  have hnot : ¬ c.val < n := by omega
  simp [unpairPerm, hnot]

private lemma sign_unpairPerm (n : ℕ) :
    Equiv.Perm.sign (unpairPerm n) = (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    (finSumFinEquiv (m := n) (n := n)).trans (finCongr (by omega))
  have he_inl : ∀ i : Fin n, (e (Sum.inl i)).val = i.val := fun i ↦ by
    simp [e, finSumFinEquiv_apply_left]
  have he_inr : ∀ j : Fin n, (e (Sum.inr j)).val = n + j.val := fun j ↦ by
    simp [e]
    omega
  rw [← Fintype.prod_equiv e (fun x ↦ ∏ j ∈ Finset.Ioi (e x),
      if unpairPerm n (e x) < unpairPerm n j then (1 : ℤˣ) else -1)
    (fun i ↦ ∏ j ∈ Finset.Ioi i,
      if unpairPerm n i < unpairPerm n j then (1 : ℤˣ) else -1) (fun _ ↦ rfl),
    Fintype.prod_sum_type]
  have hright :
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi (e (Sum.inr i)),
        (if unpairPerm n (e (Sum.inr i)) < unpairPerm n j then (1 : ℤˣ) else -1) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ ?_
    have hlt : e (Sum.inr i) < j := Finset.mem_Ioi.mp hj
    have hi : n ≤ (e (Sum.inr i)).val := by rw [he_inr]; omega
    have hj' : n ≤ j.val := le_trans hi (le_of_lt hlt)
    have hval : unpairPerm n (e (Sum.inr i)) < unpairPerm n j := by
      rw [Fin.lt_def, unpairPerm_apply_ge _ hi, unpairPerm_apply_ge _ hj']
      have : (e (Sum.inr i)).val < j.val := hlt
      omega
    simp [hval]
  rw [hright, mul_one]
  let f : Fin n ↪ Fin (2 * n) :=
    ⟨fun t ↦ e (Sum.inr t), fun _ _ h ↦ Sum.inr.inj (e.injective h)⟩
  have hf : ∀ t : Fin n, (f t).val = n + t.val := fun t ↦ he_inr t
  have hleft :
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi (e (Sum.inl i)),
        (if unpairPerm n (e (Sum.inl i)) < unpairPerm n j then (1 : ℤˣ) else -1) =
        ∏ i : Fin n, (-1 : ℤˣ) ^ i.val := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : (e (Sum.inl i)).val < n := by rw [he_inl]; exact i.isLt
    have hpart : Finset.Ioi (e (Sum.inl i)) =
        (Finset.Ioi (e (Sum.inl i))).filter (fun j ↦ j.val < n) ∪ Finset.univ.map f := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioi, Finset.mem_map,
        Finset.mem_univ, true_and]
      constructor
      · intro hj
        by_cases hjn : j.val < n
        · exact Or.inl ⟨hj, hjn⟩
        · right
          refine ⟨⟨j.val - n, by omega⟩, Fin.ext ?_⟩
          rw [hf]
          dsimp only
          omega
      · rintro (⟨hj, _⟩ | ⟨t, rfl⟩)
        · exact hj
        · rw [Fin.lt_def, he_inl, hf]
          omega
    have hdisj : Disjoint ((Finset.Ioi (e (Sum.inl i))).filter (fun j ↦ j.val < n))
        (Finset.univ.map f) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and,
        not_exists, and_imp]
      intro j _ hjn t hjt
      have hval := congrArg Fin.val hjt
      rw [hf] at hval
      omega
    rw [hpart, Finset.prod_union hdisj]
    have h1 :
        ∏ j ∈ (Finset.Ioi (e (Sum.inl i))).filter (fun j ↦ j.val < n),
          (if unpairPerm n (e (Sum.inl i)) < unpairPerm n j then (1 : ℤˣ) else -1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      rcases Finset.mem_filter.mp hj with ⟨hlt, hjn⟩
      have hval : unpairPerm n (e (Sum.inl i)) < unpairPerm n j := by
        rw [Fin.lt_def, unpairPerm_apply_lt _ hi, unpairPerm_apply_lt _ hjn]
        have : (e (Sum.inl i)).val < j.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hlt)
        omega
      simp [hval]
    rw [h1, one_mul, Finset.prod_map]
    have hcond : ∀ t : Fin n,
        (if unpairPerm n (e (Sum.inl i)) < unpairPerm n (f t) then (1 : ℤˣ) else -1) =
          if t < i then -1 else 1 := fun t ↦ by
      have ht : n ≤ (e (Sum.inr t)).val := by rw [he_inr]; omega
      have hcmp : unpairPerm n (e (Sum.inl i)) < unpairPerm n (f t) ↔ ¬ t < i := by
        change unpairPerm n (e (Sum.inl i)) < unpairPerm n (e (Sum.inr t)) ↔ ¬ t < i
        rw [Fin.lt_def, unpairPerm_apply_lt _ hi, unpairPerm_apply_ge _ ht, he_inl, he_inr]
        rw [Fin.lt_def]
        omega
      by_cases hti : t < i
      · have hnot : ¬ unpairPerm n (e (Sum.inl i)) < unpairPerm n (f t) :=
          fun h ↦ (hcmp.mp h) hti
        simp [hti, hnot]
      · have hyes : unpairPerm n (e (Sum.inl i)) < unpairPerm n (f t) :=
          hcmp.mpr hti
        simp [hti, hyes]
    simp_rw [hcond, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hcard : (Finset.univ.filter fun t : Fin n ↦ t < i).card = i.val := by
      have hset : (Finset.univ.filter fun t : Fin n ↦ t < i) = Finset.Iio i := by
        ext t; simp
      rw [hset, Fin.card_Iio]
    rw [hcard]
  rw [hleft, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun k ↦ k) n,
    Finset.sum_range_id]

private lemma even_mul_pred : ∀ n : ℕ, 2 ∣ n * (n - 1)
  | 0 => by simp
  | k + 1 => by
      rw [Nat.add_sub_cancel]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (2 * m + 1), by ring⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩

private lemma nat_paired_diff_sign_exp (n : ℕ) (hn : 1 ≤ n) :
    n - 1 + n * (n - 1) / 2 = 2 * (n - 1) + (n - 1) * (n - 2) / 2 := by
  cases n with
  | zero => omega
  | succ k =>
      cases k with
      | zero => simp
      | succ m =>
          have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
          have hsub2 : m + 1 + 1 - 2 = m := by omega
          rw [hsub1, hsub2, show m + 1 + 1 = m + 2 by omega]
          have h1 : 2 * ((m + 2) * (m + 1) / 2) = (m + 2) * (m + 1) := by
            simpa using Nat.mul_div_cancel' (even_mul_pred (m + 2))
          have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
            simpa using Nat.mul_div_cancel' (even_mul_pred (m + 1))
          have hmul : (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
          omega

/-- **Difference-bordered confluent Vandermonde determinant**: over any commutative ring `R`,
for `1 ≤ n` and `lam : Fin n → R`, `(pairedConfluentDiff lam).det` equals
`(-1 : R) ^ ((n - 1) * (n - 2) / 2) * (Matrix.vandermonde lam).det ^ 4`. -/
theorem det_pairedConfluentDiff {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → R) :
    (pairedConfluentDiff lam).det =
      (-1 : R) ^ ((n - 1) * (n - 2) / 2) * (vandermonde lam).det ^ 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hdim : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hdim2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  let B0 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) R :=
    Matrix.of fun (r c : Fin (2 * (k + 1))) ↦
      have hck : c.val < 2 * (k + 1) := c.isLt
      if r.val = 0 then if c.val = k then 1 else 0
      else if hc1 : c.val < k then
        (lam ⟨c.val, by omega⟩) ^ r.val - (lam ⟨k, by omega⟩) ^ r.val
      else if hc2 : c.val = k then (lam ⟨k, by omega⟩) ^ r.val
      else (r.val : R) * (lam ⟨c.val - (k + 1), by omega⟩) ^ (r.val - 1)
  let B1 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) R :=
    Matrix.of fun (r c : Fin (2 * (k + 1))) ↦
      have hck : c.val < 2 * (k + 1) := c.isLt
      if hc : c.val ≤ k then (lam ⟨c.val, by omega⟩) ^ r.val
      else if r.val = 0 then 0
      else (r.val : R) * (lam ⟨c.val - (k + 1), by omega⟩) ^ (r.val - 1)
  let Mcol : ℕ → Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) R := fun m ↦
    Matrix.of fun r c ↦ if c.val < m then B1 r c else B0 r c
  have hM0 : Mcol 0 = B0 := by
    ext r c
    simp [Mcol]
  have hMk : Mcol k = B1 := by
    ext r c
    simp only [Mcol, Matrix.of_apply]
    split_ifs with hlt
    · rfl
    · have hcge : k ≤ c.val := by omega
      by_cases hck : c.val = k
      · by_cases hr0 : r.val = 0
        · simp only [B0, B1, Matrix.of_apply, hr0, hck, le_refl, ↓reduceIte, ↓reduceDIte,
            pow_zero]
        · simp only [B0, B1, Matrix.of_apply, hr0, hck, le_refl, lt_irrefl, ↓reduceIte,
            ↓reduceDIte]
      · have hgt : ¬ c.val ≤ k := by omega
        have hlt' : ¬ c.val < k := by omega
        by_cases hr0 : r.val = 0
        · simp only [B0, B1, Matrix.of_apply, hr0, hgt, hck, ↓reduceIte, ↓reduceDIte]
        · simp only [B0, B1, Matrix.of_apply, hr0, hgt, hlt', hck, ↓reduceIte, ↓reduceDIte]
  have hMstep : ∀ m ≤ k, (Mcol m).det = B0.det := by
    intro m hm
    induction m with
    | zero => rw [hM0]
    | succ m ih =>
        have hmk : m < k := by omega
        have hupd : Mcol (m + 1) = (Mcol m).updateCol ⟨m, by omega⟩
            (fun r ↦ Mcol m r ⟨m, by omega⟩ + Mcol m r ⟨k, by omega⟩) := by
          ext r c
          by_cases hcm : c = ⟨m, by omega⟩
          · subst hcm
            have hm1 : (⟨m, by omega⟩ : Fin (2 * (k + 1))).val < m + 1 := by simp
            have hm0 : ¬ (⟨m, by omega⟩ : Fin (2 * (k + 1))).val < m := by simp
            have hk0 : ¬ (⟨k, by omega⟩ : Fin (2 * (k + 1))).val < m := by simp; omega
            simp only [Mcol, Matrix.updateCol_self, hm1, hm0, hk0, ↓reduceIte, Matrix.of_apply]
            by_cases hr0 : r.val = 0
            · have hne : m ≠ k := by omega
              simp only [B1, B0, Matrix.of_apply, hr0, hne, Nat.le_of_lt hmk, ↓reduceIte,
                ↓reduceDIte, pow_zero, zero_add]
            · simp only [B1, B0, Matrix.of_apply, hr0, hmk, Nat.le_of_lt hmk, lt_irrefl,
                ↓reduceIte, ↓reduceDIte]
              ring
          · have hne : c.val ≠ m := fun h ↦ hcm (Fin.ext h)
            have hiff : c.val < m + 1 ↔ c.val < m := by omega
            simp only [Mcol, Matrix.updateCol_ne hcm, Matrix.of_apply, hiff]
        rw [hupd, Matrix.det_updateCol_add_self (Mcol m) (Fin.ne_of_val_ne (by simp; omega)),
          ih (by omega)]
  have hB0B1 : B0.det = B1.det := by rw [← hMk, hMstep k (le_refl k)]
  let e : Fin (2 * k + 1 + 1) ≃ Fin (2 * (k + 1)) := finCongr hdim2.symm
  have he_val : ∀ x : Fin (2 * k + 1 + 1), (e x).val = x.val := fun x ↦ by simp [e]
  have hB0det : B0.det = (-1 : R) ^ k * (pairedConfluentDiff lam).det := by
    rw [← Matrix.det_reindex_self e.symm B0]
    have hre : (B0.reindex e.symm e.symm).det =
        (-1 : R) ^ k * ((B0.reindex e.symm e.symm).submatrix Fin.succ
          (⟨k, by omega⟩ : Fin (2 * k + 1 + 1)).succAbove).det := by
      rw [Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (2 * k + 1 + 1))]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          he_val, Fin.val_zero, ↓reduceIte, B0, Matrix.of_apply, mul_one]
      · intro j _ hj
        have hjval : j.val ≠ k := fun h ↦ hj (Fin.ext h)
        simp [B0, he_val, hjval]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hre]
    congr 1
    let f : Fin (2 * k + 1) ≃ Fin (2 * (k + 1) - 1) := finCongr hdim.symm
    rw [← Matrix.det_reindex_self f.symm (pairedConfluentDiff lam)]
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.symm_symm, he_val,
      Fin.val_succ, B0, Matrix.of_apply, f, finCongr_apply, Fin.val_cast,
      pairedConfluentDiff_apply]
    have hr0 : r.val + 1 ≠ 0 := by omega
    simp only [hr0, ↓reduceIte]
    by_cases hck : c.val < k
    · have hsucc : ((⟨k, by omega⟩ : Fin (2 * k + 1 + 1)).succAbove c).val = c.val := by
        simp [Fin.succAbove_of_castSucc_lt, Fin.lt_def, hck]
      have hksub : k + 1 - 1 = k := by omega
      simp [hsucc, hck, hksub]
    · have hge : (⟨k, by omega⟩ : Fin (2 * k + 1 + 1)) ≤ c.castSucc := by
        simp [Fin.le_def]; omega
      have hsucc : ((⟨k, by omega⟩ : Fin (2 * k + 1 + 1)).succAbove c).val = c.val + 1 := by
        simp [Fin.succAbove_of_le_castSucc, hge]
      have hnotlt : ¬ c.val + 1 < k := by omega
      have hne : c.val + 1 ≠ k := by omega
      have hksub : k + 1 - 1 = k := by omega
      have hsub1 : c.val + 1 - (k + 1) = c.val - (k + 1 - 1) := by omega
      have hsub2 : r.val + 1 - 1 = r.val := by omega
      simp only [hsucc, hnotlt, hne, hksub, hck, hsub1, hsub2, ↓reduceDIte]
  have hB1sub : B1 = (pairedConfluentVandermonde lam).submatrix id (unpairPerm (k + 1)) := by
    ext r c
    simp only [Matrix.submatrix_apply, id_eq, B1, Matrix.of_apply,
      pairedConfluentVandermonde_apply]
    by_cases hc : c.val < k + 1
    · have hle : c.val ≤ k := by omega
      have hval := unpairPerm_apply_lt c hc
      have hmod : (unpairPerm (k + 1) c).val % 2 = 0 := by rw [hval]; omega
      have hdiv : (unpairPerm (k + 1) c).val / 2 = c.val := by rw [hval]; omega
      simp [hle, hmod, hdiv]
    · have hnotle : ¬ c.val ≤ k := by omega
      have hge : k + 1 ≤ c.val := by omega
      have hval := unpairPerm_apply_ge c hge
      have hmod : (unpairPerm (k + 1) c).val % 2 ≠ 0 := by rw [hval]; omega
      have hdiv : (unpairPerm (k + 1) c).val / 2 = c.val - (k + 1) := by rw [hval]; omega
      simp [hnotle, hmod, hdiv]
  have hB1det : B1.det =
      (-1 : R) ^ ((k + 1) * k / 2) * (pairedConfluentVandermonde lam).det := by
    rw [hB1sub, Matrix.det_permute', sign_unpairPerm]
    simp
  have hmul := congrArg (fun x ↦ (-1 : R) ^ k * x) (hB0det.symm.trans (hB0B1.trans hB1det))
  have hcancel : (-1 : R) ^ k * ((-1 : R) ^ k * (pairedConfluentDiff lam).det) =
      (pairedConfluentDiff lam).det := by
    rw [← mul_assoc, ← pow_add, show k + k = 2 * k by omega, pow_mul, neg_one_sq, one_pow,
      one_mul]
  rw [hcancel] at hmul
  rw [hmul, ← mul_assoc, ← pow_add, det_pairedConfluentVandermonde]
  have hexp := nat_paired_diff_sign_exp (k + 1) (by omega)
  have hk1 : k + 1 - 1 = k := by omega
  rw [hk1] at hexp
  rw [show k + (k + 1) * k / 2 = 2 * k + k * (k + 1 - 2) / 2 from hexp, pow_add, pow_mul,
    neg_one_sq, one_pow, one_mul]
  simp [hk1]

/-- Over any commutative ring `R`, if `1 ≤ n` and `lam i = lam j` for distinct indices `i ≠ j`,
then `(pairedConfluentDiff lam).det = 0`. -/
theorem det_pairedConfluentDiff_eq_zero_of_eq {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → R}
    {i j : Fin n} (hij : i ≠ j) (h : lam i = lam j) :
    (pairedConfluentDiff lam).det = 0 := by
  rw [det_pairedConfluentDiff hn]
  have hv : (vandermonde lam).det = 0 := by
    rw [Matrix.det_vandermonde]
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [h]))
    · exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [h]))
  simp [hv]

/-- Over an integral domain `R`, for `1 ≤ n`, `(pairedConfluentDiff lam).det = 0` if and only if
two nodes coincide. -/
theorem det_pairedConfluentDiff_eq_zero_iff [IsDomain R] {n : ℕ} (hn : 1 ≤ n)
    {lam : Fin n → R} :
    (pairedConfluentDiff lam).det = 0 ↔ ∃ i j : Fin n, lam i = lam j ∧ i ≠ j := by
  rw [det_pairedConfluentDiff hn, mul_eq_zero]
  have hs : (-1 : R) ^ ((n - 1) * (n - 2) / 2) ≠ 0 := pow_ne_zero _ (by simp)
  simp only [hs, false_or, pow_eq_zero_iff (by decide : 4 ≠ 0),
    Matrix.det_vandermonde_eq_zero_iff]

/-- Over an integral domain `R`, for `1 ≤ n`, `(pairedConfluentDiff lam).det ≠ 0` if and only if
`lam` is injective. -/
theorem det_pairedConfluentDiff_ne_zero_iff [IsDomain R] {n : ℕ} (hn : 1 ≤ n)
    {lam : Fin n → R} :
    (pairedConfluentDiff lam).det ≠ 0 ↔ Function.Injective lam := by
  rw [ne_eq, det_pairedConfluentDiff_eq_zero_iff hn]
  simp [Function.Injective]

end CommRing

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Closed-form `2`-node difference-bordered confluent Vandermonde determinant `(b - a) ^ 4` over
any commutative ring `R`. -/
theorem det_pairedConfluentDiff_fin_two {R : Type*} [CommRing R] (a b : R) :
    (pairedConfluentDiff (![a, b] : Fin 2 → R)).det = (b - a) ^ 4 := by
  rw [det_pairedConfluentDiff (by omega), Matrix.det_vandermonde, Fin.prod_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by ext x; fin_cases x <;> decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext x; fin_cases x <;> decide
  simp [h0, h1]

/-- Non-vacuity witness at `n = 2` over `ℤ`:
`det (pairedConfluentDiff ![0, 2]) = 16`. -/
theorem det_pairedConfluentDiff_witness_fin_two :
    (pairedConfluentDiff (![0, 2] : Fin 2 → ℤ)).det = 16 := by
  rw [det_pairedConfluentDiff_fin_two]
  norm_num

/-- Non-vacuity witness at `n = 3` over `ℤ`:
`det (pairedConfluentVandermonde ![0, 1, 2]) = 16`. -/
theorem det_pairedConfluentVandermonde_witness_fin_three :
    (pairedConfluentVandermonde (![0, 1, 2] : Fin 3 → ℤ)).det = 16 := by
  rw [det_pairedConfluentVandermonde, Matrix.det_vandermonde, Fin.prod_univ_three]
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by ext x; fin_cases x <;> decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by ext x; fin_cases x <;> decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by ext x; fin_cases x <;> decide
  rw [h0, h1, h2]
  norm_num

/-- Non-vacuity and negative-sign witness at `n = 3` over `ℤ`:
`det (pairedConfluentDiff ![0, 1, 2]) = -16`. -/
theorem det_pairedConfluentDiff_witness_fin_three :
    (pairedConfluentDiff (![0, 1, 2] : Fin 3 → ℤ)).det = -16 := by
  rw [det_pairedConfluentDiff (by omega), Matrix.det_vandermonde, Fin.prod_univ_three]
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by ext x; fin_cases x <;> decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by ext x; fin_cases x <;> decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by ext x; fin_cases x <;> decide
  rw [h0, h1, h2]
  norm_num

/-- Sharpness witness for `Matrix.det_pairedConfluentVandermonde` under repeated nodes. -/
theorem det_pairedConfluentVandermonde_coalescent_witness :
    (pairedConfluentVandermonde (![1, 1, 2] : Fin 3 → ℤ)).det = 0 :=
  det_pairedConfluentVandermonde_eq_zero_of_eq (i := (0 : Fin 3)) (j := (1 : Fin 3))
    (by decide) (by decide)

/-- Sharpness witness for `Matrix.det_pairedConfluentDiff` under repeated nodes. -/
theorem det_pairedConfluentDiff_coalescent_witness :
    (pairedConfluentDiff (![1, 1, 2] : Fin 3 → ℤ)).det = 0 :=
  det_pairedConfluentDiff_eq_zero_of_eq (by omega) (i := (0 : Fin 3)) (j := (1 : Fin 3))
    (by decide) (by decide)

end Witnesses

end PairedConfluentDiff

end Matrix
