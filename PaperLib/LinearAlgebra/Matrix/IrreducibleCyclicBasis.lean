/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors

/-!
# Cyclic-Row Matrices, Irreducible Characteristic Polynomials, and `GL` Conjugacy Counting

This module develops the cyclic-row Krylov matrix `Matrix.cyclicRowMatrix a T` and uses it to
classify and count matrices with a prescribed monic irreducible characteristic polynomial over
fields and finite fields. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

1. **Cyclic-row matrix (`Matrix.cyclicRowMatrix`)**: for a row seed `a : Fin d → R` and matrix
   `T : Matrix (Fin d) (Fin d) R`, the $i$-th row of `Matrix.cyclicRowMatrix a T` is
   `(Tᵀ ^ i.1) *ᵥ a` (equivalently `a ᵥ* (T ^ i.1)` over commutative semirings), satisfying
   initial-row, shift-recurrence, and companion-transpose intertwining identities.
2. **Invertibility for irreducible characteristic polynomials**: over a field `K`, whenever `a ≠ 0`
   and `Irreducible T.charpoly`, the rows of `Matrix.cyclicRowMatrix a T` are linearly independent
   and `IsUnit (Matrix.cyclicRowMatrix a T).det`, yielding `Matrix.cyclicRowMatrixUnit`.
3. **Explicit conjugacy bijection (`Matrix.cyclicConjugacyEquiv`)**: for a monic irreducible
   polynomial $f \in K[X]$ of degree $d \ge 1$ and any nonzero row seed $a \in K^d \setminus \{0\}$,
   `T ↦ cyclicRowMatrixUnit ha hT` defines an explicit bijection between
   `{ T : Matrix (Fin d) (Fin d) K // T.charpoly = f }` and
   `{ M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a }`, with inverse
   `M ↦ (M : Matrix (Fin d) (Fin d) K)⁻¹ * (Matrix.companion d f)ᵀ * M`,
   together with the `GL (Fin d) K` variant whenever `f.coeff 0 ≠ 0` (in particular for `2 ≤ d`).
4. **Finite-field cardinality formulas**: over a finite field `K`, right-multiplication by `GL`
   shows that `|{ M : GL (Fin d) K // M 0 = a }|` is independent of `a ≠ 0`, yielding
   `(|K| ^ d - 1) * |{ T // T.charpoly = f }| = |GL (Fin d) K|` and the exact product formula
   `|{ T // T.charpoly = f }| = ∏ j ∈ Finset.Ico 1 d, (|K| ^ d - |K| ^ j)` via
   `Matrix.card_GL_field`.
5. **Concrete witnesses over `ZMod 2`**: verification for `d = 2`, `f = X^2 + X + 1`, `a = ![1, 0]`
   giving class size `2` and `(2^2 - 1) * 2 = 6 = |GL_2(ZMod 2)|`, alongside sharpness witnesses
   for `a = 0`, reducible `T.charpoly`, and `d = 1` with `f = X`.

## Main definitions

- `Matrix.cyclicRowMatrix`: cyclic-row Krylov matrix with $i$-th row `(Tᵀ ^ i.1) *ᵥ a`.
- `Matrix.cyclicRowMatrixUnit`: `GL (Fin d) K` lift of `Matrix.cyclicRowMatrix a T` when `a ≠ 0`
  and `Irreducible T.charpoly`.
- `Matrix.cyclicConjugacyEquiv`, `Matrix.charpolyEqEquivGL`, `Matrix.cyclicConjugacyGLEquiv`:
  explicit conjugacy equivalences for matrices and `GL (Fin d) K`.
- `Matrix.glRowZeroEquivOfNeZero`, `Matrix.glSigmaRowZeroEquiv`: transitivity equivalences and
  zeroth-row fiber decomposition of `GL (Fin d) K`.

## Main results

- `Matrix.cyclicRowMatrix_mul_eq_transpose_companion_mul`,
  `Matrix.cyclicRowMatrix_mul_eq_transpose_companion_mul_of_charpoly`,
  `Matrix.cyclicRowMatrix_conj_transpose_companion`: companion-transpose intertwining and
  conjugation recovery identities.
- `Matrix.linearIndependent_cyclicRowMatrix_of_irreducible`,
  `Matrix.isUnit_det_cyclicRowMatrix_of_irreducible`: linear independence and invertibility of the
  cyclic-row matrix for irreducible characteristic polynomials.
- `Matrix.isUnit_det_of_charpoly_eq`, `Matrix.coeff_zero_ne_zero_of_irreducible`: unit-determinant
  criterion and nonzero constant term for irreducible polynomials of degree at least `2`.
- `Matrix.natCard_charpoly_eq_of_irreducible`, `Matrix.natCard_charpoly_eq_prod_of_irreducible`,
  `Matrix.card_charpoly_eq_of_irreducible`, `Matrix.card_charpoly_eq_prod_of_irreducible`,
  `Matrix.card_gl_charpoly_eq_of_irreducible`,
  `Matrix.card_gl_charpoly_eq_of_irreducible_of_two_le`: finite-field cardinality formulas for
  irreducible characteristic-polynomial classes in `Matrix` and `GL`.
- `Matrix.irreducible_X_sq_add_X_add_one_zmodTwo`,
  `Matrix.card_charpoly_X_sq_add_X_add_one_zmodTwo`,
  `Matrix.card_gl_charpoly_X_sq_add_X_add_one_zmodTwo`,
  `Matrix.card_charpoly_witness_zmodTwo_identity`,
  `Matrix.not_isUnit_det_cyclicRowMatrix_zero_zmodTwo`,
  `Matrix.not_isUnit_det_cyclicRowMatrix_one_zmodTwo`,
  `Matrix.card_charpoly_X_fin_one_zmodTwo`, `Matrix.card_gl_charpoly_X_fin_one_zmodTwo`:
  concrete `ZMod 2` counting and sharpness witnesses.

## References

- I. Reiner, "On the number of matrices with given characteristic polynomial",
  *Illinois J. Math.* **5** (1961), doi:10.1215/ijm/1255629830.
- S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Springer, 2002,
  ISBN 978-0-387-95385-4, doi:10.1007/978-1-4613-0041-0.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, doi:10.1017/cbo9781139020411.
-/

public section


open PaperLib PaperLib.Matrix
open Polynomial

namespace Matrix

/-! ### 1. Cyclic-row matrix and companion-transpose intertwining -/

section Semiring

variable {d : ℕ} {R : Type*} [Semiring R]

/-- The cyclic-row Krylov matrix `Matrix.cyclicRowMatrix a T` over a semiring `R`, whose
`i`-th row is `(Tᵀ ^ i.1) *ᵥ a`. -/
@[expose] def cyclicRowMatrix (a : Fin d → R) (T : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦ ((Tᵀ ^ i.1) *ᵥ a) j

/-- Definitional unfolding of `Matrix.cyclicRowMatrix`. -/
lemma cyclicRowMatrix_def (a : Fin d → R) (T : Matrix (Fin d) (Fin d) R) :
    cyclicRowMatrix a T = Matrix.of fun i j ↦ ((Tᵀ ^ i.1) *ᵥ a) j :=
  rfl

/-- Entrywise evaluation of `Matrix.cyclicRowMatrix`. -/
@[simp, grind =]
lemma cyclicRowMatrix_apply (a : Fin d → R) (T : Matrix (Fin d) (Fin d) R) (i j : Fin d) :
    cyclicRowMatrix a T i j = ((Tᵀ ^ i.1) *ᵥ a) j :=
  rfl

/-- The `i`-th row of `Matrix.cyclicRowMatrix a T` equals `(Tᵀ ^ i.1) *ᵥ a`. -/
theorem cyclicRowMatrix_row (a : Fin d → R) (T : Matrix (Fin d) (Fin d) R) (i : Fin d) :
    cyclicRowMatrix a T i = (Tᵀ ^ i.1) *ᵥ a :=
  rfl

/-- The zeroth row of `Matrix.cyclicRowMatrix a T` recovers `a` whenever `d ≠ 0`. -/
@[simp]
theorem cyclicRowMatrix_zero [NeZero d] (a : Fin d → R) (T : Matrix (Fin d) (Fin d) R) :
    cyclicRowMatrix a T 0 = a := by
  rw [cyclicRowMatrix_row, Fin.val_zero, pow_zero, one_mulVec]

/-- Successor row recurrence for `Matrix.cyclicRowMatrix` in transpose matrix-vector form over
any semiring `R`. -/
theorem cyclicRowMatrix_succ_mulVec {m : ℕ} (a : Fin (m + 1) → R)
    (T : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin m) :
    cyclicRowMatrix a T i.succ = Tᵀ *ᵥ cyclicRowMatrix a T i.castSucc := by
  rw [cyclicRowMatrix_row, cyclicRowMatrix_row, Fin.val_succ, Fin.val_castSucc, pow_succ',
    ← mulVec_mulVec]

end Semiring

section CommSemiring

variable {d : ℕ} {R : Type*} [CommSemiring R]

/-- Over a commutative semiring `R`, the `i`-th row of `Matrix.cyclicRowMatrix a T` equals
`a ᵥ* (T ^ i.1)`. -/
theorem cyclicRowMatrix_eq_vecMul (a : Fin d → R) (T : Matrix (Fin d) (Fin d) R) (i : Fin d) :
    cyclicRowMatrix a T i = a ᵥ* (T ^ i.1) := by
  rw [cyclicRowMatrix_row, ← transpose_pow, mulVec_transpose]

/-- Over a commutative semiring `R`, successive rows of `Matrix.cyclicRowMatrix a T` satisfy
`cyclicRowMatrix a T i.succ = cyclicRowMatrix a T i.castSucc ᵥ* T`. -/
theorem cyclicRowMatrix_succ {m : ℕ} (a : Fin (m + 1) → R)
    (T : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin m) :
    cyclicRowMatrix a T i.succ = cyclicRowMatrix a T i.castSucc ᵥ* T := by
  rw [cyclicRowMatrix_eq_vecMul, cyclicRowMatrix_eq_vecMul, Fin.val_succ, Fin.val_castSucc,
    pow_succ, ← vecMul_vecMul]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

private lemma aeval_sum_fin_C_mul_X_pow {d : ℕ} (T : Matrix (Fin d) (Fin d) R)
    (r : Fin d → R) :
    Polynomial.aeval T (∑ k : Fin d, C (r k) * X ^ k.1) = ∑ k : Fin d, r k • (T ^ k.1) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma aeval_transpose_sum_fin_pow {d : ℕ} (T : Matrix (Fin d) (Fin d) R) (f : R[X])
    (hf_coeff : f.coeff d = 1) (hf_deg : f.degree ≤ d) (haeval : Polynomial.aeval Tᵀ f = 0) :
    Tᵀ ^ d = ∑ k : Fin d, (-f.coeff k.1) • (Tᵀ ^ k.1) := by
  have hf_eq : f = X ^ d + ∑ k : Fin d, C (f.coeff k.1) * X ^ k.1 :=
    (charpoly_companion_of_coeff hf_coeff hf_deg).symm.trans (charpoly_companion_eq d f)
  have heval : Polynomial.aeval Tᵀ (X ^ d + ∑ k : Fin d, C (f.coeff k.1) * X ^ k.1) = 0 := by
    rwa [← hf_eq]
  rw [map_add, map_pow, aeval_X, aeval_sum_fin_C_mul_X_pow] at heval
  rw [eq_neg_of_add_eq_zero_left heval, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_smul]

/-- Companion-transpose intertwining identity: if `f : R[X]` has `f.coeff (m + 1) = 1`,
`f.degree ≤ m + 1`, and `Polynomial.aeval Tᵀ f = 0`, then
`cyclicRowMatrix a T * T = (companion (m + 1) f)ᵀ * cyclicRowMatrix a T`. -/
theorem cyclicRowMatrix_mul_eq_transpose_companion_mul {m : ℕ} (a : Fin (m + 1) → R)
    (T : Matrix (Fin (m + 1)) (Fin (m + 1)) R) {f : R[X]} (hf_coeff : f.coeff (m + 1) = 1)
    (hf_deg : f.degree ≤ (m + 1 : ℕ)) (haeval : Polynomial.aeval Tᵀ f = 0) :
    cyclicRowMatrix a T * T = (companion (m + 1) f)ᵀ * cyclicRowMatrix a T := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · have hpow : Tᵀ ^ (m + 1) = ∑ k : Fin (m + 1), (-f.coeff k.1) • (Tᵀ ^ k.1) :=
      aeval_transpose_sum_fin_pow T f hf_coeff hf_deg haeval
    have hlhs : (∑ k : Fin (m + 1), cyclicRowMatrix a T (Fin.last m) k * T k j) =
        ((Tᵀ ^ (m + 1)) *ᵥ a) j := by
      have hvec : (∑ k : Fin (m + 1), cyclicRowMatrix a T (Fin.last m) k * T k j) =
          (cyclicRowMatrix a T (Fin.last m) ᵥ* T) j := rfl
      rw [hvec, cyclicRowMatrix_eq_vecMul, Fin.val_last, vecMul_vecMul, ← pow_succ,
        ← mulVec_transpose, transpose_pow]
    have hrhs : (∑ k : Fin (m + 1), (companion (m + 1) f)ᵀ (Fin.last m) k *
          cyclicRowMatrix a T k j) =
        ∑ k : Fin (m + 1), (-f.coeff k.1) * ((Tᵀ ^ k.1) *ᵥ a) j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [transpose_apply, companion_last_apply, cyclicRowMatrix_apply]
    rw [hlhs, hrhs, hpow, sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]
  · have hlhs : (∑ k : Fin (m + 1), cyclicRowMatrix a T r.castSucc k * T k j) =
        cyclicRowMatrix a T r.succ j := by
      have hvec : (∑ k : Fin (m + 1), cyclicRowMatrix a T r.castSucc k * T k j) =
          (cyclicRowMatrix a T r.castSucc ᵥ* T) j := rfl
      rw [hvec, ← cyclicRowMatrix_succ]
    have hrhs : (∑ k : Fin (m + 1), (companion (m + 1) f)ᵀ r.castSucc k *
          cyclicRowMatrix a T k j) = cyclicRowMatrix a T r.succ j := by
      rw [Finset.sum_eq_single r.succ]
      · rw [transpose_apply, companion_castSucc_apply, ite_eq_left rfl, one_mul]
      · intro k _ hkr
        rw [transpose_apply, companion_castSucc_apply, ite_eq_right hkr, zero_mul]
      · intro hr
        exact absurd (Finset.mem_univ r.succ) hr
    rw [hlhs, hrhs]

/-- Over any commutative ring `R` with `d ≠ 0`, if `T.charpoly = f`, then
`cyclicRowMatrix a T * T = (companion d f)ᵀ * cyclicRowMatrix a T`. -/
theorem cyclicRowMatrix_mul_eq_transpose_companion_mul_of_charpoly {d : ℕ} [NeZero d]
    (a : Fin d → R) (T : Matrix (Fin d) (Fin d) R) {f : R[X]} (hT : T.charpoly = f) :
    cyclicRowMatrix a T * T = (companion d f)ᵀ * cyclicRowMatrix a T := by
  cases subsingleton_or_nontrivial R with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
    have hf_monic : f.Monic := hT ▸ T.charpoly_monic
    have hf_deg : f.natDegree = m + 1 := by
      rw [← hT, charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hf_coeff : f.coeff (m + 1) = 1 := by
      rw [← hf_deg, coeff_natDegree, hf_monic.leadingCoeff]
    have haeval : Polynomial.aeval Tᵀ f = 0 := by
      rw [← hT, ← charpoly_transpose]
      exact aeval_self_charpoly Tᵀ
    exact cyclicRowMatrix_mul_eq_transpose_companion_mul a T hf_coeff
      (degree_le_of_natDegree_le hf_deg.le) haeval

private lemma companion_pow_zero_col_eq_single {m : ℕ} (f : R[X]) {k : ℕ} (hk : k < m + 1)
    (l : Fin (m + 1)) :
    (companion (m + 1) f ^ k) l 0 = if l = ⟨k, hk⟩ then 1 else 0 := by
  have h := congrFun (companion_pow_mulVec_single_zero m f hk) l
  rw [mulVec, dotProduct,
    Fintype.sum_eq_single 0 fun r hr ↦ by rw [Pi.single_eq_of_ne hr, mul_zero],
    Pi.single_eq_same, mul_one, Pi.single_apply] at h
  exact h

/-- Conjugation recovery identity over any commutative ring `R`: for any `M : GL (Fin d) R`
with zeroth row `a`, any `f : R[X]`, and `T = (M : Matrix (Fin d) (Fin d) R)⁻¹ *
(companion d f)ᵀ * (M : Matrix (Fin d) (Fin d) R)`, one has
`cyclicRowMatrix a T = (M : Matrix (Fin d) (Fin d) R)`. -/
theorem cyclicRowMatrix_conj_transpose_companion {d : ℕ} [NeZero d] (M : GL (Fin d) R)
    (f : R[X]) {a : Fin d → R} (hM : (M : Matrix (Fin d) (Fin d) R) 0 = a) :
    cyclicRowMatrix a
        ((M : Matrix (Fin d) (Fin d) R)⁻¹ * (companion d f)ᵀ *
          (M : Matrix (Fin d) (Fin d) R)) =
      (M : Matrix (Fin d) (Fin d) R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  set T : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)⁻¹ * (companion (m + 1) f)ᵀ *
      (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
  -- Step 1: Intertwine `M` with powers of `T` and `(companion (m + 1) f)ᵀ`.
  have hMT : ∀ k : ℕ, (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * T ^ k =
      ((companion (m + 1) f)ᵀ ^ k) * (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul]
    | succ k ih =>
      have hM_mul_inv : (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *
          (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)⁻¹ = 1 := by
        rw [← GeneralLinearGroup.coe_inv, ← GeneralLinearGroup.coe_mul, mul_inv_cancel,
          GeneralLinearGroup.coe_one]
      calc (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * T ^ (k + 1)
          = ((M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * T ^ k) * T := by
              rw [pow_succ, Matrix.mul_assoc]
        _ = (((companion (m + 1) f)ᵀ ^ k) * (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) * T := by
              rw [ih]
        _ = ((companion (m + 1) f)ᵀ ^ k) *
              (((M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) *
                (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)⁻¹) *
                (companion (m + 1) f)ᵀ * (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) := by
              simp only [T, Matrix.mul_assoc]
        _ = ((companion (m + 1) f)ᵀ ^ (k + 1)) * (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) := by
              rw [hM_mul_inv, Matrix.one_mul, pow_succ, Matrix.mul_assoc]
  -- Step 2: Compare row `0` of both sides to recover entry `(i, j)` of `M`.
  ext i j
  have h0j := congrFun (congrFun (hMT i.1) 0) j
  have hlhs : ((M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * T ^ i.1) 0 j =
      cyclicRowMatrix a T i j := by
    rw [cyclicRowMatrix_eq_vecMul, Matrix.mul_apply]
    change ∑ k, (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) 0 k * (T ^ i.1) k j =
      (a ᵥ* (T ^ i.1)) j
    rw [hM]
    rfl
  have hrhs : (((companion (m + 1) f)ᵀ ^ i.1) * (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) 0 j =
      (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j := by
    rw [Matrix.mul_apply, ← transpose_pow]
    have hsum : (∑ l : Fin (m + 1),
          ((companion (m + 1) f ^ i.1)ᵀ 0 l * (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) l j)) =
        ∑ l : Fin (m + 1),
          (if l = i then (1 : R) else 0) * (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) l j := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [transpose_apply, companion_pow_zero_col_eq_single f i.2 l]
    rw [hsum, Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, one_mul]
    · intro l _ hli
      rw [ite_eq_right hli, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← hlhs, h0j, hrhs]

end CommRing

/-! ### 2. Linear independence and invertibility for irreducible characteristic polynomials -/

section FieldInvertible

variable {d : ℕ} {K : Type*} [Field K]

/-- Over a field `K`, if `a ≠ 0` and `T.charpoly` is irreducible, then the rows of
`Matrix.cyclicRowMatrix a T` are linearly independent over `K`. -/
theorem linearIndependent_cyclicRowMatrix_of_irreducible {a : Fin d → K}
    {T : Matrix (Fin d) (Fin d) K} (ha : a ≠ 0) (hT : Irreducible T.charpoly) :
    LinearIndependent K (cyclicRowMatrix a T).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hc0
  push Not at hc0
  obtain ⟨i₀, hi₀⟩ := hc0
  -- Step 1: Build the nonzero polynomial `p` of degree `< d` from the linear relation.
  let p : K[X] := ∑ i : Fin d, C (c i) * X ^ i.1
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hcoeff := congrArg (fun q : K[X] ↦ q.coeff i₀.1) hp0
    rw [coeff_sum_fin_C_mul_X_pow, dite_eq_left i₀.2, coeff_zero] at hcoeff
    exact hi₀ hcoeff
  have hp_deg : p.natDegree < d := by
    by_contra hle
    have hd_le : d ≤ p.natDegree := Nat.le_of_not_lt hle
    have hlead : p.leadingCoeff = 0 := by
      rw [leadingCoeff, coeff_sum_fin_C_mul_X_pow, dite_eq_right (Nat.not_lt.mpr hd_le)]
    exact hp_ne (leadingCoeff_eq_zero.mp hlead)
  have hchar_deg : T.charpoly.natDegree = d := by
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hndvd : ¬ T.charpoly ∣ p := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hp_ne
    omega
  -- Step 2: By irreducibility of `T.charpoly`, `p` and `T.charpoly` are coprime, forcing `a = 0`.
  have hcop : IsCoprime p T.charpoly := by
    refine isCoprime_of_irreducible_dvd (fun h ↦ hp_ne h.1) fun z hz hzp hzc ↦ ?_
    obtain ⟨r, hr⟩ := hzc
    rcases hT.isUnit_or_isUnit hr with hz_unit | hr_unit
    · exact hz.not_isUnit hz_unit
    · obtain ⟨u, hu⟩ := hr_unit
      have hcz : T.charpoly ∣ z := ⟨↑(u⁻¹ : K[X]ˣ), by
        rw [hr, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
      exact hndvd (dvd_trans hcz hzp)
  obtain ⟨u, v, huv⟩ := hcop
  have hpeval : (Polynomial.aeval Tᵀ p) *ᵥ a = 0 := by
    rw [aeval_sum_fin_C_mul_X_pow, sum_mulVec]
    have hc' : ∑ i : Fin d, c i • cyclicRowMatrix a T i = 0 := hc
    simpa [smul_mulVec, cyclicRowMatrix_row] using hc'
  have haeval_mul : Polynomial.aeval Tᵀ u * Polynomial.aeval Tᵀ p = 1 := by
    have h := congrArg (Polynomial.aeval Tᵀ) huv
    rw [map_add, map_mul, map_mul, map_one] at h
    have hch : Polynomial.aeval Tᵀ T.charpoly = 0 := by
      rw [← charpoly_transpose]
      exact aeval_self_charpoly Tᵀ
    rwa [hch, mul_zero, add_zero] at h
  have ha0 : a = 0 := by
    calc a = (1 : Matrix (Fin d) (Fin d) K) *ᵥ a := (one_mulVec a).symm
      _ = (Polynomial.aeval Tᵀ u * Polynomial.aeval Tᵀ p) *ᵥ a := by rw [haeval_mul]
      _ = (Polynomial.aeval Tᵀ u) *ᵥ ((Polynomial.aeval Tᵀ p) *ᵥ a) := (mulVec_mulVec _ _ _).symm
      _ = (Polynomial.aeval Tᵀ u) *ᵥ 0 := by rw [hpeval]
      _ = 0 := mulVec_zero _
  exact ha ha0

/-- Over a field `K`, if `a ≠ 0` and `T.charpoly` is irreducible, then
`IsUnit (Matrix.cyclicRowMatrix a T).det`. -/
theorem isUnit_det_cyclicRowMatrix_of_irreducible {a : Fin d → K}
    {T : Matrix (Fin d) (Fin d) K} (ha : a ≠ 0) (hT : Irreducible T.charpoly) :
    IsUnit (cyclicRowMatrix a T).det := by
  have hli : LinearIndependent K (cyclicRowMatrix a T).row :=
    linearIndependent_cyclicRowMatrix_of_irreducible ha hT
  have hns : (cyclicRowMatrix a T).Nonsingular := Nonsingular.of_linearIndependent_row hli
  exact isUnit_iff_ne_zero.mpr (nonsingular_iff_det_ne_zero.mp hns)

/-- Element of `GL (Fin d) K` formed by `Matrix.cyclicRowMatrix a T` when `a ≠ 0` and
`T.charpoly` is irreducible. -/
@[expose] noncomputable def cyclicRowMatrixUnit {a : Fin d → K} {T : Matrix (Fin d) (Fin d) K}
    (ha : a ≠ 0) (hT : Irreducible T.charpoly) : GL (Fin d) K :=
  GeneralLinearGroup.mk'' (cyclicRowMatrix a T)
    (isUnit_det_cyclicRowMatrix_of_irreducible ha hT)

/-- Definitional unfolding of `Matrix.cyclicRowMatrixUnit`. -/
lemma cyclicRowMatrixUnit_def {a : Fin d → K} {T : Matrix (Fin d) (Fin d) K}
    (ha : a ≠ 0) (hT : Irreducible T.charpoly) :
    cyclicRowMatrixUnit ha hT =
      GeneralLinearGroup.mk'' (cyclicRowMatrix a T)
        (isUnit_det_cyclicRowMatrix_of_irreducible ha hT) :=
  rfl

/-- Coercing `Matrix.cyclicRowMatrixUnit` to a matrix recovers `Matrix.cyclicRowMatrix`. -/
@[simp]
theorem coe_cyclicRowMatrixUnit {a : Fin d → K} {T : Matrix (Fin d) (Fin d) K}
    (ha : a ≠ 0) (hT : Irreducible T.charpoly) :
    (cyclicRowMatrixUnit ha hT : Matrix (Fin d) (Fin d) K) = cyclicRowMatrix a T :=
  rfl

/-- The zeroth row of `Matrix.cyclicRowMatrixUnit` equals `a` whenever `d ≠ 0`. -/
@[simp]
theorem cyclicRowMatrixUnit_row_zero [NeZero d] {a : Fin d → K} {T : Matrix (Fin d) (Fin d) K}
    (ha : a ≠ 0) (hT : Irreducible T.charpoly) :
    (cyclicRowMatrixUnit ha hT : Matrix (Fin d) (Fin d) K) 0 = a :=
  cyclicRowMatrix_zero a T

end FieldInvertible

/-! ### 3. Explicit conjugacy bijection for irreducible characteristic polynomials -/

section ConjugacyEquiv

variable {d : ℕ} {K : Type*} [Field K]

/-- Explicit bijection between matrices in `Matrix (Fin d) (Fin d) K` with monic irreducible
characteristic polynomial `f` of degree `d ≥ 1` and elements `M : GL (Fin d) K` whose zeroth row
is a fixed nonzero vector `a`. -/
@[expose] noncomputable def cyclicConjugacyEquiv [NeZero d] {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hdeg : f.natDegree = d) {a : Fin d → K} (ha : a ≠ 0) :
    { T : Matrix (Fin d) (Fin d) K // T.charpoly = f } ≃
      { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a } where
  toFun T := ⟨cyclicRowMatrixUnit ha (T.2.symm ▸ hf_irr), cyclicRowMatrix_zero a T.1⟩
  invFun M :=
    ⟨(M.1 : Matrix (Fin d) (Fin d) K)⁻¹ * (companion d f)ᵀ * (M.1 : Matrix (Fin d) (Fin d) K), by
      rw [charpoly_units_conj', charpoly_transpose,
        charpoly_companion hf_monic (by rw [degree_eq_natDegree hf_monic.ne_zero, hdeg])]⟩
  left_inv T := by
    apply Subtype.ext
    let M : GL (Fin d) K := cyclicRowMatrixUnit ha (T.2.symm ▸ hf_irr)
    have hM_coe : (M : Matrix (Fin d) (Fin d) K) = cyclicRowMatrix a T.1 := rfl
    have h_inter : (M : Matrix (Fin d) (Fin d) K) * T.1 =
        (companion d f)ᵀ * (M : Matrix (Fin d) (Fin d) K) :=
      hM_coe ▸ cyclicRowMatrix_mul_eq_transpose_companion_mul_of_charpoly a T.1 T.2
    have hinv_mul : (M : Matrix (Fin d) (Fin d) K)⁻¹ * (M : Matrix (Fin d) (Fin d) K) = 1 := by
      rw [← GeneralLinearGroup.coe_inv, ← GeneralLinearGroup.coe_mul, inv_mul_cancel,
        GeneralLinearGroup.coe_one]
    calc (M : Matrix (Fin d) (Fin d) K)⁻¹ * (companion d f)ᵀ * (M : Matrix (Fin d) (Fin d) K)
        = (M : Matrix (Fin d) (Fin d) K)⁻¹ *
            ((companion d f)ᵀ * (M : Matrix (Fin d) (Fin d) K)) := Matrix.mul_assoc _ _ _
      _ = (M : Matrix (Fin d) (Fin d) K)⁻¹ * ((M : Matrix (Fin d) (Fin d) K) * T.1) := by
            rw [← h_inter]
      _ = ((M : Matrix (Fin d) (Fin d) K)⁻¹ * (M : Matrix (Fin d) (Fin d) K)) * T.1 :=
            (Matrix.mul_assoc _ _ _).symm
      _ = T.1 := by rw [hinv_mul, Matrix.one_mul]
  right_inv M := by
    apply Subtype.ext
    apply Units.ext
    exact cyclicRowMatrix_conj_transpose_companion M.1 f M.2

/-- Forward evaluation of `Matrix.cyclicConjugacyEquiv`. -/
@[simp]
theorem cyclicConjugacyEquiv_apply [NeZero d] {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hdeg : f.natDegree = d) {a : Fin d → K} (ha : a ≠ 0)
    (T : { T : Matrix (Fin d) (Fin d) K // T.charpoly = f }) :
    ((cyclicConjugacyEquiv hf_monic hf_irr hdeg ha T).1 : Matrix (Fin d) (Fin d) K) =
      cyclicRowMatrix a T.1 :=
  rfl

/-- Inverse evaluation of `Matrix.cyclicConjugacyEquiv`. -/
@[simp]
theorem cyclicConjugacyEquiv_symm_apply [NeZero d] {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hdeg : f.natDegree = d) {a : Fin d → K} (ha : a ≠ 0)
    (M : { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a }) :
    ((cyclicConjugacyEquiv hf_monic hf_irr hdeg ha).symm M).1 =
      (M.1 : Matrix (Fin d) (Fin d) K)⁻¹ * (companion d f)ᵀ * (M.1 : Matrix (Fin d) (Fin d) K) :=
  rfl

/-- Any matrix over a field `K` whose characteristic polynomial `f` has nonzero constant term
`f.coeff 0 ≠ 0` has unit determinant. -/
theorem isUnit_det_of_charpoly_eq {f : K[X]} (hf0 : f.coeff 0 ≠ 0)
    {T : Matrix (Fin d) (Fin d) K} (hT : T.charpoly = f) :
    IsUnit T.det := by
  have hdet : T.det = (-1) ^ d * f.coeff 0 := by
    rw [det_eq_sign_charpoly_coeff, Fintype.card_fin, hT]
  rw [hdet, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero d (by norm_num)) hf0

/-- Any irreducible polynomial of degree at least `2` over a field `K` has nonzero constant
coefficient. -/
theorem coeff_zero_ne_zero_of_irreducible {f : K[X]} (hf_irr : Irreducible f)
    (hdeg : 2 ≤ f.natDegree) :
    f.coeff 0 ≠ 0 := by
  intro hf0
  have hdvd : X ∣ f := X_dvd_iff.mpr hf0
  obtain ⟨q, hq⟩ := hdvd
  rcases hf_irr.isUnit_or_isUnit hq with hX | hq_unit
  · exact Polynomial.not_isUnit_X hX
  · have hq0 : q ≠ 0 := hq_unit.ne_zero
    have hdeg1 : f.natDegree = 1 := by
      rw [hq, natDegree_mul X_ne_zero hq0, natDegree_X, Polynomial.natDegree_eq_zero_of_isUnit
        hq_unit]
    omega

/-- Equivalence between `Matrix (Fin d) (Fin d) K` and `GL (Fin d) K` slices of matrices with
characteristic polynomial `f` whenever `f.coeff 0 ≠ 0`. -/
@[expose] noncomputable def charpolyEqEquivGL {f : K[X]} (hf0 : f.coeff 0 ≠ 0) :
    { T : Matrix (Fin d) (Fin d) K // T.charpoly = f } ≃
      { T : GL (Fin d) K // (T : Matrix (Fin d) (Fin d) K).charpoly = f } where
  toFun T := ⟨GeneralLinearGroup.mk'' T.1 (isUnit_det_of_charpoly_eq hf0 T.2), T.2⟩
  invFun T := ⟨(T.1 : Matrix (Fin d) (Fin d) K), T.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)

/-- Explicit bijection between `GL (Fin d) K` matrices with monic irreducible characteristic
polynomial `f` (`f.natDegree = d`, `f.coeff 0 ≠ 0`) and `GL (Fin d) K` matrices with fixed
nonzero zeroth row `a`. -/
@[expose] noncomputable def cyclicConjugacyGLEquiv [NeZero d] {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hdeg : f.natDegree = d) (hf0 : f.coeff 0 ≠ 0)
    {a : Fin d → K} (ha : a ≠ 0) :
    { T : GL (Fin d) K // (T : Matrix (Fin d) (Fin d) K).charpoly = f } ≃
      { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a } :=
  (charpolyEqEquivGL hf0).symm.trans (cyclicConjugacyEquiv hf_monic hf_irr hdeg ha)

end ConjugacyEquiv

/-! ### 4. Transitivity on nonzero row seeds and finite-field cardinality formulas -/

section RowZeroTransitivity

variable {d : ℕ} [NeZero d] {K : Type*} [Field K]

/-- Over a field `K` (with `d ≠ 0`), the zeroth row of any invertible matrix `M : GL (Fin d) K`
is nonzero. -/
theorem gl_row_zero_ne_zero (M : GL (Fin d) K) :
    (M : Matrix (Fin d) (Fin d) K) 0 ≠ 0 := by
  intro h0
  have hdet : (M : Matrix (Fin d) (Fin d) K).det = 0 :=
    det_eq_zero_of_row_eq_zero 0 (fun j ↦ congrFun h0 j)
  exact M.det_ne_zero hdet

private lemma mul_transpose_row_zero (M Q : Matrix (Fin d) (Fin d) K) :
    (M * Qᵀ) 0 = Q *ᵥ (M 0) := by
  ext j
  rw [Matrix.mul_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [transpose_apply, mul_comm]

/-- For any two nonzero vectors `a, b : Fin d → K`, right-multiplication in `GL (Fin d) K`
induces an equivalence between `GL` matrices with zeroth row `a` and those with zeroth row `b`.
-/
noncomputable def glRowZeroEquivOfNeZero {a b : Fin d → K} (ha : a ≠ 0) (hb : b ≠ 0) :
    { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a } ≃
      { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = b } := by
  classical
  let Q : GL (Fin d) K := Classical.choose (TauCeti.exists_smul_eq_of_ne_zero ha hb)
  have hQ : (Q : Matrix (Fin d) (Fin d) K) *ᵥ a = b := by
    simpa [Units.smul_def, Matrix.smul_eq_mulVec] using
      Classical.choose_spec (TauCeti.exists_smul_eq_of_ne_zero ha hb)
  let Qinv : Matrix (Fin d) (Fin d) K := ((Q⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K)
  have hQinv : Qinv *ᵥ b = a := by
    calc Qinv *ᵥ b
        = Qinv *ᵥ ((Q : Matrix (Fin d) (Fin d) K) *ᵥ a) := by rw [hQ]
      _ = (Qinv * (Q : Matrix (Fin d) (Fin d) K)) *ᵥ a := mulVec_mulVec _ _ _
      _ = (1 : Matrix (Fin d) (Fin d) K) *ᵥ a := by
            dsimp [Qinv]
            rw [← GeneralLinearGroup.coe_mul, inv_mul_cancel, GeneralLinearGroup.coe_one]
      _ = a := one_mulVec a
  let P : GL (Fin d) K :=
    { val := (Q : Matrix (Fin d) (Fin d) K)ᵀ
      inv := Qinvᵀ
      val_inv := by
        dsimp [Qinv]
        rw [← transpose_mul, ← GeneralLinearGroup.coe_mul, inv_mul_cancel,
          GeneralLinearGroup.coe_one, transpose_one]
      inv_val := by
        dsimp [Qinv]
        rw [← transpose_mul, ← GeneralLinearGroup.coe_mul, mul_inv_cancel,
          GeneralLinearGroup.coe_one, transpose_one] }
  have hP_row : ∀ M : GL (Fin d) K,
      ((M * P : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) 0 =
        (Q : Matrix (Fin d) (Fin d) K) *ᵥ ((M : Matrix (Fin d) (Fin d) K) 0) :=
    fun M ↦ by simpa [P] using mul_transpose_row_zero (M : Matrix (Fin d) (Fin d) K) Q
  have hPinv_row : ∀ N : GL (Fin d) K,
      ((N * P⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) 0 =
        Qinv *ᵥ ((N : Matrix (Fin d) (Fin d) K) 0) :=
    fun N ↦ by simpa [P] using mul_transpose_row_zero (N : Matrix (Fin d) (Fin d) K) Qinv
  exact
    { toFun := fun M ↦ ⟨M.1 * P, by rw [hP_row, M.2, hQ]⟩
      invFun := fun N ↦ ⟨N.1 * P⁻¹, by rw [hPinv_row, N.2, hQinv]⟩
      left_inv := fun M ↦ Subtype.ext (mul_inv_cancel_right M.1 P)
      right_inv := fun N ↦ Subtype.ext (inv_mul_cancel_right N.1 P) }

/-- Decomposition of `GL (Fin d) K` by zeroth row into nonzero-vector fibers. -/
@[expose] def glSigmaRowZeroEquiv :
    GL (Fin d) K ≃
      Σ a : { v : Fin d → K // v ≠ 0 },
        { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a.1 } where
  toFun M := ⟨⟨(M : Matrix (Fin d) (Fin d) K) 0, gl_row_zero_ne_zero M⟩, ⟨M, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨M, hM⟩⟩
    dsimp only at hM
    subst hM
    rfl

end RowZeroTransitivity

section FiniteFieldNatCard

variable {d : ℕ} {K : Type*} [Field K]

private lemma neZero_of_irreducible_natDegree {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hdeg : f.natDegree = d) : NeZero d := by
  refine ⟨fun hd0 ↦ ?_⟩
  have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_monic (hdeg.trans hd0)
  exact hf_irr.not_isUnit (hf1 ▸ isUnit_one)

private lemma single_zero_one_ne_zero [NeZero d] :
    (Pi.single 0 (1 : K) : Fin d → K) ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0
  rw [Pi.single_eq_same, Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- For any two nonzero vectors `a, b : Fin d → K`, the fibers of `GL (Fin d) K` having zeroth
row `a` and zeroth row `b` have the same cardinality. -/
theorem natCard_gl_row_zero_eq_of_ne_zero [NeZero d] {a b : Fin d → K} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    Nat.card { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a } =
      Nat.card { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = b } :=
  Nat.card_congr (glRowZeroEquivOfNeZero ha hb)

/-- Over a finite field `K`, multiplying `Nat.card { M : GL (Fin d) K // M 0 = a }` by
`|K| ^ d - 1` yields `Nat.card (GL (Fin d) K)`. -/
theorem card_sub_one_mul_natCard_gl_row_zero [NeZero d] [Fintype K] {a : Fin d → K} (ha : a ≠ 0) :
    (Fintype.card K ^ d - 1) *
        Nat.card { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a } =
      Nat.card (GL (Fin d) K) := by
  classical
  have hfib : ∀ v : { v : Fin d → K // v ≠ 0 },
      Nat.card { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = v.1 } =
        Nat.card { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a } :=
    fun v ↦ natCard_gl_row_zero_eq_of_ne_zero v.2 ha
  have hsig := Nat.card_congr (glSigmaRowZeroEquiv (d := d) (K := K))
  rw [Nat.card_sigma] at hsig
  have hsum : (∑ v : { v : Fin d → K // v ≠ 0 },
        Nat.card { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = v.1 }) =
      Fintype.card { v : Fin d → K // v ≠ 0 } *
        Nat.card { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a } := by
    rw [Finset.sum_congr rfl fun v _ ↦ hfib v, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hnz : Fintype.card { v : Fin d → K // v ≠ 0 } = Fintype.card K ^ d - 1 := by
    have h1 := TauCeti.natCard_nonzeroVectors (n := Fin d) (R := K)
    have he : ↥(TauCeti.nonzeroVectors (Fin d) K) ≃ { v : Fin d → K // v ≠ 0 } :=
      Equiv.subtypeEquivRight fun _ ↦ TauCeti.mem_nonzeroVectors
    rw [Nat.card_congr he, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    exact h1
  rw [hsig, hsum, hnz]

/-- For a monic irreducible `f : K[X]` of degree `d ≥ 1` and nonzero `a : Fin d → K`,
`Nat.card { T // T.charpoly = f } = Nat.card { M : GL (Fin d) K // M 0 = a }`. -/
theorem natCard_charpoly_eq_natCard_gl_row_zero [NeZero d] {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hdeg : f.natDegree = d) {a : Fin d → K} (ha : a ≠ 0) :
    Nat.card { T : Matrix (Fin d) (Fin d) K // T.charpoly = f } =
      Nat.card { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a } :=
  Nat.card_congr (cyclicConjugacyEquiv hf_monic hf_irr hdeg ha)

/-- Over a finite field `K`, for a monic irreducible `f : K[X]` of degree `d`,
`(Fintype.card K ^ d - 1) * Nat.card { T : Matrix (Fin d) (Fin d) K // T.charpoly = f } =
Nat.card (GL (Fin d) K)`. -/
theorem natCard_charpoly_eq_of_irreducible [Fintype K] {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hdeg : f.natDegree = d) :
    (Fintype.card K ^ d - 1) *
        Nat.card { T : Matrix (Fin d) (Fin d) K // T.charpoly = f } =
      Nat.card (GL (Fin d) K) := by
  have hd : NeZero d := neZero_of_irreducible_natDegree hf_monic hf_irr hdeg
  rw [natCard_charpoly_eq_natCard_gl_row_zero hf_monic hf_irr hdeg
    (single_zero_one_ne_zero (d := d) (K := K))]
  exact card_sub_one_mul_natCard_gl_row_zero (single_zero_one_ne_zero (d := d) (K := K))

/-- Over a finite field `K`, for a monic irreducible `f : K[X]` of degree `d`,
`Nat.card { T : Matrix (Fin d) (Fin d) K // T.charpoly = f } =
∏ j ∈ Finset.Ico 1 d, (Fintype.card K ^ d - Fintype.card K ^ j)`. -/
theorem natCard_charpoly_eq_prod_of_irreducible [Fintype K] {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hdeg : f.natDegree = d) :
    Nat.card { T : Matrix (Fin d) (Fin d) K // T.charpoly = f } =
      ∏ j ∈ Finset.Ico 1 d, (Fintype.card K ^ d - Fintype.card K ^ j) := by
  have hd : NeZero d := neZero_of_irreducible_natDegree hf_monic hf_irr hdeg
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have hmul := natCard_charpoly_eq_of_irreducible hf_monic hf_irr hdeg
  rw [card_GL_field, Fin.prod_univ_succ, Fin.val_zero, pow_zero] at hmul
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hpow : 1 < Fintype.card K ^ (m + 1) :=
    one_lt_pow₀ hq (Nat.succ_ne_zero m)
  have hpos : 0 < Fintype.card K ^ (m + 1) - 1 := Nat.sub_pos_of_lt hpow
  have hcancel := Nat.mul_left_cancel hpos hmul
  simp_rw [Fin.val_succ] at hcancel
  rw [hcancel, Fin.prod_univ_eq_prod_range
    (fun j ↦ Fintype.card K ^ (m + 1) - Fintype.card K ^ (j + 1))]
  have hico : Finset.Ico 1 (m + 1) = (Finset.range m).image (· + 1) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hx1, hxm⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hym, rfl⟩
      omega
  rw [hico, Finset.prod_image (fun x _ y _ h ↦ Nat.add_right_cancel h)]

end FiniteFieldNatCard

section FiniteFieldFintypeCard

variable {d : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Over a finite field `K` with decidable equality, `Fintype.card { M : GL (Fin d) K // M 0 = a }`
is independent of the nonzero row seed `a`. -/
theorem card_gl_row_zero_eq_of_ne_zero [NeZero d] {a b : Fin d → K} (ha : a ≠ 0) (hb : b ≠ 0) :
    Fintype.card { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a } =
      Fintype.card { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = b } :=
  Fintype.card_congr (glRowZeroEquivOfNeZero ha hb)

/-- Over a finite field `K` with decidable equality,
`(|K| ^ d - 1) * Fintype.card { M : GL (Fin d) K // M 0 = a } = Fintype.card (GL (Fin d) K)`. -/
theorem card_sub_one_mul_card_gl_row_zero [NeZero d] {a : Fin d → K} (ha : a ≠ 0) :
    (Fintype.card K ^ d - 1) *
        Fintype.card { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a } =
      Fintype.card (GL (Fin d) K) := by
  simpa only [Nat.card_eq_fintype_card] using card_sub_one_mul_natCard_gl_row_zero ha

/-- Over a finite field `K` with decidable equality,
`Fintype.card { T : Matrix (Fin d) (Fin d) K // T.charpoly = f } =
Fintype.card { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a }`. -/
theorem card_charpoly_eq_card_gl_row_zero [NeZero d] {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hdeg : f.natDegree = d) {a : Fin d → K} (ha : a ≠ 0) :
    Fintype.card { T : Matrix (Fin d) (Fin d) K // T.charpoly = f } =
      Fintype.card { M : GL (Fin d) K // (M : Matrix (Fin d) (Fin d) K) 0 = a } :=
  Fintype.card_congr (cyclicConjugacyEquiv hf_monic hf_irr hdeg ha)

/-- Over a finite field `K` with decidable equality, for a monic irreducible `f : K[X]` of degree
`d`, `(Fintype.card K ^ d - 1) * Fintype.card { T : Matrix (Fin d) (Fin d) K // T.charpoly = f } =
Fintype.card (GL (Fin d) K)`. -/
theorem card_charpoly_eq_of_irreducible {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hdeg : f.natDegree = d) :
    (Fintype.card K ^ d - 1) *
        Fintype.card { T : Matrix (Fin d) (Fin d) K // T.charpoly = f } =
      Fintype.card (GL (Fin d) K) := by
  simpa only [Nat.card_eq_fintype_card] using
    natCard_charpoly_eq_of_irreducible hf_monic hf_irr hdeg

/-- Over a finite field `K` with decidable equality, for a monic irreducible `f : K[X]` of degree
`d`, `Fintype.card { T : Matrix (Fin d) (Fin d) K // T.charpoly = f } =
∏ j ∈ Finset.Ico 1 d, (Fintype.card K ^ d - Fintype.card K ^ j)`. -/
theorem card_charpoly_eq_prod_of_irreducible {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hdeg : f.natDegree = d) :
    Fintype.card { T : Matrix (Fin d) (Fin d) K // T.charpoly = f } =
      ∏ j ∈ Finset.Ico 1 d, (Fintype.card K ^ d - Fintype.card K ^ j) := by
  simpa only [Nat.card_eq_fintype_card] using
    natCard_charpoly_eq_prod_of_irreducible hf_monic hf_irr hdeg

/-- `GL (Fin d) K` cardinality formula when `f.coeff 0 ≠ 0`:
`(|K| ^ d - 1) * Fintype.card { T : GL (Fin d) K // T.1.charpoly = f } =
Fintype.card (GL (Fin d) K)`. -/
theorem card_gl_charpoly_eq_of_irreducible {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hdeg : f.natDegree = d) (hf0 : f.coeff 0 ≠ 0) :
    (Fintype.card K ^ d - 1) *
        Fintype.card { T : GL (Fin d) K // (T : Matrix (Fin d) (Fin d) K).charpoly = f } =
      Fintype.card (GL (Fin d) K) := by
  rw [← Fintype.card_congr (charpolyEqEquivGL (d := d) hf0)]
  exact card_charpoly_eq_of_irreducible hf_monic hf_irr hdeg

/-- `GL (Fin d) K` cardinality formula for any monic irreducible `f : K[X]` of degree `d ≥ 2`. -/
theorem card_gl_charpoly_eq_of_irreducible_of_two_le {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hdeg : f.natDegree = d) (hd : 2 ≤ d) :
    (Fintype.card K ^ d - 1) *
        Fintype.card { T : GL (Fin d) K // (T : Matrix (Fin d) (Fin d) K).charpoly = f } =
      Fintype.card (GL (Fin d) K) :=
  card_gl_charpoly_eq_of_irreducible hf_monic hf_irr hdeg
    (coeff_zero_ne_zero_of_irreducible hf_irr (hdeg.symm ▸ hd))

end FiniteFieldFintypeCard

/-! ### 5. Concrete `ZMod 2` counting and sharpness witnesses -/

section ZModTwoWitnesses

private lemma zmodTwo_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma poly_zmodTwo_monic : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by
  rw [Monic, leadingCoeff, add_assoc]
  have hdeg : (X ^ 2 + (X + 1) : (ZMod 2)[X]).natDegree = 2 := by
    compute_degree!
  rw [hdeg]
  compute_degree!

private lemma poly_zmodTwo_natDegree : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  compute_degree!

/-- The polynomial `X ^ 2 + X + 1` is irreducible over `ZMod 2`. -/
theorem irreducible_X_sq_add_X_add_one_zmodTwo :
    Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
  · rw [poly_zmodTwo_natDegree]
    decide
  · rw [IsRoot, eval_add, eval_add, eval_pow, eval_X, eval_one] at hx
    rcases zmodTwo_cases x with rfl | rfl <;> norm_num at hx
    change (1 : ZMod 2) = 0 at hx
    exact one_ne_zero hx

private lemma seed_zmodTwo_ne_zero : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- Concrete count over `ZMod 2`: there are exactly `2` matrices in
`Matrix (Fin 2) (Fin 2) (ZMod 2)` with characteristic polynomial `X ^ 2 + X + 1`. -/
theorem card_charpoly_X_sq_add_X_add_one_zmodTwo :
    Fintype.card { T : Matrix (Fin 2) (Fin 2) (ZMod 2) // T.charpoly = X ^ 2 + X + 1 } = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [card_charpoly_eq_prod_of_irreducible poly_zmodTwo_monic
    irreducible_X_sq_add_X_add_one_zmodTwo poly_zmodTwo_natDegree]
  rw [ZMod.card, show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide, Finset.prod_singleton]
  norm_num

/-- Concrete `GL` count over `ZMod 2`: there are exactly `2` elements `T : GL (Fin 2) (ZMod 2)`
with characteristic polynomial `X ^ 2 + X + 1`. -/
theorem card_gl_charpoly_X_sq_add_X_add_one_zmodTwo :
    Fintype.card
        { T : GL (Fin 2) (ZMod 2) //
          (T : Matrix (Fin 2) (Fin 2) (ZMod 2)).charpoly = X ^ 2 + X + 1 } =
      2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf0 : (X ^ 2 + X + 1 : (ZMod 2)[X]).coeff 0 ≠ 0 :=
    coeff_zero_ne_zero_of_irreducible irreducible_X_sq_add_X_add_one_zmodTwo
      (by rw [poly_zmodTwo_natDegree])
  rw [← Fintype.card_congr (charpolyEqEquivGL (d := 2) hf0)]
  exact card_charpoly_X_sq_add_X_add_one_zmodTwo

/-- Concrete identity `(2 ^ 2 - 1) * 2 = 6 = |GL (Fin 2) (ZMod 2)|` instantiated directly via
`Matrix.card_charpoly_eq_of_irreducible` and `Matrix.card_GL_field`. -/
theorem card_charpoly_witness_zmodTwo_identity :
    (Fintype.card (ZMod 2) ^ 2 - 1) *
        Fintype.card { T : Matrix (Fin 2) (Fin 2) (ZMod 2) // T.charpoly = X ^ 2 + X + 1 } =
      Fintype.card (GL (Fin 2) (ZMod 2)) ∧
      Fintype.card (GL (Fin 2) (ZMod 2)) = 6 ∧
      Fintype.card
          { M : GL (Fin 2) (ZMod 2) // (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 = ![1, 0] } =
        2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := card_charpoly_eq_of_irreducible (d := 2) poly_zmodTwo_monic
    irreducible_X_sq_add_X_add_one_zmodTwo poly_zmodTwo_natDegree
  have hGL : Fintype.card (GL (Fin 2) (ZMod 2)) = 6 := by
    rw [← Nat.card_eq_fintype_card, card_GL_field, ZMod.card, Fin.prod_univ_two]
    norm_num
  have hrow :
      Fintype.card
          { M : GL (Fin 2) (ZMod 2) // (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 = ![1, 0] } =
        2 := by
    rw [← card_charpoly_eq_card_gl_row_zero poly_zmodTwo_monic
      irreducible_X_sq_add_X_add_one_zmodTwo poly_zmodTwo_natDegree seed_zmodTwo_ne_zero]
    exact card_charpoly_X_sq_add_X_add_one_zmodTwo
  exact ⟨h1, hGL, hrow⟩

/-- Sharpness witness for `a ≠ 0`: taking `a = 0` with `T = companion 2 (X ^ 2 + X + 1)` over
`ZMod 2` yields a singular cyclic-row matrix even though `T.charpoly` is irreducible. -/
theorem not_isUnit_det_cyclicRowMatrix_zero_zmodTwo :
    let T : Matrix (Fin 2) (Fin 2) (ZMod 2) := companion 2 (X ^ 2 + X + 1)
    Irreducible T.charpoly ∧ ¬ IsUnit (cyclicRowMatrix (0 : Fin 2 → ZMod 2) T).det := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hTchar : (companion 2 (X ^ 2 + X + 1 : (ZMod 2)[X])).charpoly = X ^ 2 + X + 1 :=
    charpoly_companion poly_zmodTwo_monic
      (by rw [degree_eq_natDegree poly_zmodTwo_monic.ne_zero, poly_zmodTwo_natDegree])
  refine ⟨?_, ?_⟩
  · rw [hTchar]
    exact irreducible_X_sq_add_X_add_one_zmodTwo
  · have hmat : cyclicRowMatrix (0 : Fin 2 → ZMod 2) (companion 2 (X ^ 2 + X + 1)) = 0 := by
      ext i j
      rw [cyclicRowMatrix_apply, mulVec_zero, Pi.zero_apply, Matrix.zero_apply]
    rw [hmat, det_zero (n := Fin 2)]
    exact not_isUnit_zero

/-- Sharpness witness for irreducibility: for `T = 1 : Matrix (Fin 2) (Fin 2) (ZMod 2)` and
`a = ![1, 0]`, `cyclicRowMatrix a T` has equal rows and is singular. -/
theorem not_isUnit_det_cyclicRowMatrix_one_zmodTwo :
    ¬ IsUnit
      (cyclicRowMatrix (![1, 0] : Fin 2 → ZMod 2) (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))).det := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdet : (cyclicRowMatrix (![1, 0] : Fin 2 → ZMod 2)
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))).det = 0 := by
    rw [det_fin_two]
    simp [cyclicRowMatrix_apply]
  rw [hdet]
  exact not_isUnit_zero

/-- Sharpness witness at `d = 1` for the `GL` restriction: `X` is monic irreducible of degree `1`
over `ZMod 2`, and `{ T : Matrix (Fin 1) (Fin 1) (ZMod 2) // T.charpoly = X }` has cardinality `1`.
-/
theorem card_charpoly_X_fin_one_zmodTwo :
    Fintype.card { T : Matrix (Fin 1) (Fin 1) (ZMod 2) // T.charpoly = X } = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [card_charpoly_eq_prod_of_irreducible (d := 1) monic_X
    (irreducible_of_degree_eq_one degree_X) natDegree_X]
  simp

/-- At `d = 1` with `f = X` (where `f.coeff 0 = 0`), no matrix in `GL (Fin 1) (ZMod 2)` has
characteristic polynomial `X`. -/
theorem card_gl_charpoly_X_fin_one_zmodTwo :
    Fintype.card { T : GL (Fin 1) (ZMod 2) // (T : Matrix (Fin 1) (Fin 1) (ZMod 2)).charpoly = X } =
      0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨T, hT⟩ ↦ ?_⟩
  have hdet : (T : Matrix (Fin 1) (Fin 1) (ZMod 2)).det = 0 := by
    rw [det_eq_sign_charpoly_coeff, Fintype.card_fin, hT, coeff_X_zero, mul_zero]
  exact T.det_ne_zero hdet

end ZModTwoWitnesses

end Matrix
