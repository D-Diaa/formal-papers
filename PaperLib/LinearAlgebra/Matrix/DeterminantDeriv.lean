/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Rank-One Perturbations, Bordered Determinants, Block Swaps, and Determinant Derivatives

This module develops classical determinantal identities over arbitrary commutative rings together
with the first-order derivative of the determinant over nontrivially normed fields. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Single- and multi-bordered determinants**: exact expansion of single-bordered
   `(n ⊕ Unit) × (n ⊕ Unit)` determinants in terms of the adjugate quadratic pairing
   `∑ i, ∑ j, A.adjugate j i * u i * v j = v ⬝ᵥ (A.adjugate *ᵥ u)`, general `k`-bordered
   determinant identities `det A ^ (|k| - 1) * det M_k = det (V * A.adjugate * U)`, and the
   doubly-bordered Desnanot–Jacobi / Plücker determinant identity over any commutative ring.
2. **Unconditional rank-one matrix determinant lemma**: expansion
   `det (A + vecMulVec u v) = det A + ∑ i, ∑ j, A.adjugate j i * u i * v j` without any
   invertibility hypothesis on `A`, together with its dot-product, scalar-multiple, and rank-one
   subtraction forms.
3. **Equal-size `2 × 2` block swap invariance**: invariance of `det (fromBlocks A B C D)` under
   simultaneous row and column block transposition `fromBlocks D C B A`.
4. **Derivative of the determinant (Jacobi's formula)**: derivative of `t ↦ (A t).det` along
   entrywise differentiable matrix curves over a nontrivially normed field, in both cofactor
   double-sum form and Jacobi's trace form `((A t₀).adjugate * A').trace`, plus specialization to
   linear matrix pencils `A₀ + t • B`.
5. **Non-vacuity and sharpness witnesses**: concrete singular `2 × 2` rank-one perturbation witness
   (where `IsUnit A` fails) and concrete nonsingular doubly-bordered `4 × 4` witness.

## Main results

* `Matrix.det_borderedMulti_mul_det_pow`, `Matrix.det_borderedSingle`,
  `Matrix.det_borderedSingle_eq_dotProduct_adjugate`, `Matrix.det_borderedDouble_mul_det`,
  `Matrix.det_borderedDouble_mul_det_eq_dotProduct`: single-, double-, and multi-bordered
  determinant identities via `Matrix.adjugate`.
* `Matrix.det_add_vecMulVec_eq_add_sum_adjugate`,
  `Matrix.det_add_vecMulVec_eq_add_dotProduct_adjugate`,
  `Matrix.det_add_smul_vecMulVec_eq_add_sum_adjugate`,
  `Matrix.det_sub_vecMulVec_eq_sub_sum_adjugate`: unconditional rank-one matrix determinant lemma
  and variants.
* `Matrix.det_blockSwap`, `Matrix.det_blockSwap_antiDiag`: equal-size `2 × 2` block swap
  invariance.
* `Matrix.hasDerivAt_det`, `Matrix.hasDerivAt_det_eq_trace`, `Matrix.differentiableAt_det`,
  `Matrix.deriv_det`, `Matrix.deriv_det_eq_trace`, `Matrix.hasDerivAt_det_add_smul`,
  `Matrix.deriv_det_add_smul_zero`: Jacobi's formula for the derivative of `det`.
* `Matrix.exists_singular_det_add_vecMulVec_witness`,
  `Matrix.exists_borderedDouble_nonsingular_witness`: concrete singular and doubly-bordered
  witnesses.

## References

* Jan R. Magnus and Heinz Neudecker, *Matrix Differential Calculus with Applications in Statistics
  and Econometrics* (2019), John Wiley & Sons, doi:10.1002/9781119541219.
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis* (2013), Cambridge University Press,
  doi:10.1017/cbo9781139020411.

## Tags

matrix, determinant, adjugate, bordered determinant, matrix determinant lemma, Jacobi formula
-/

public section

open Finset Equiv Equiv.Perm

namespace Matrix

/-! ### 1. Single- and multi-bordered determinants via adjugate -/

section BorderedDet

private lemma borderedMulti_mul_det_of_det_ne_zero {n k S : Type*} [CommRing S] [IsDomain S]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Nonempty n] [Nonempty k]
    {A : Matrix n n S} (hd : A.det ≠ 0) (U : Matrix n k S) (V : Matrix k n S) :
    A.det ^ (Fintype.card k - 1) * (fromBlocks A U (-V) 0).det = (V * A.adjugate * U).det := by
  set d : S := A.det
  -- Step 1: Left-multiply by `diag(adj A, I_k)` to turn the `(1, 1)` block into `d • I_n`.
  have hprod₁ :
      (fromBlocks A.adjugate 0 0 1 : Matrix (n ⊕ k) (n ⊕ k) S) *
        fromBlocks A U (-V) 0 =
      fromBlocks (d • (1 : Matrix n n S)) (A.adjugate * U) (-V) 0 := by
    simp only [fromBlocks_multiply, adjugate_mul, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, add_zero, zero_add, d]
  -- Step 2: Right-multiply by an upper block-triangular matrix to clear the `(1, 2)` block.
  have hprod₂ :
      fromBlocks (d • (1 : Matrix n n S)) (A.adjugate * U) (-V) 0 *
        fromBlocks (d • (1 : Matrix n n S)) (-(A.adjugate * U)) 0 (d • (1 : Matrix k k S)) =
      fromBlocks ((d ^ 2) • (1 : Matrix n n S)) 0 (-(d • V)) (V * A.adjugate * U) := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, add_zero, ← sq, smul_pow, one_pow,
      Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, neg_add_cancel,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_neg, smul_zero, Matrix.mul_assoc]
  have hmul :
      (fromBlocks A.adjugate 0 0 1 : Matrix (n ⊕ k) (n ⊕ k) S) *
          fromBlocks A U (-V) 0 *
          fromBlocks (d • (1 : Matrix n n S)) (-(A.adjugate * U)) 0 (d • (1 : Matrix k k S)) =
        fromBlocks ((d ^ 2) • (1 : Matrix n n S)) 0 (-(d • V)) (V * A.adjugate * U) := by
    rw [hprod₁, hprod₂]
  -- Step 3: Take determinants and cancel `d ^ (2 * |n|)` in the integral domain `S`.
  have hdet := congrArg Matrix.det hmul
  simp only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_adjugate, det_smul,
    det_one, mul_one, d] at hdet
  have hexp :
      (Fintype.card n - 1) + Fintype.card n + Fintype.card k =
        2 * Fintype.card n + (Fintype.card k - 1) := by
    have hn : 1 ≤ Fintype.card n := Fintype.card_pos
    have hk : 1 ≤ Fintype.card k := Fintype.card_pos
    omega
  have hlhs :
      d ^ (Fintype.card n - 1) * (fromBlocks A U (-V) 0).det *
          (d ^ Fintype.card n * d ^ Fintype.card k) =
        d ^ (2 * Fintype.card n) *
          (d ^ (Fintype.card k - 1) * (fromBlocks A U (-V) 0).det) := by
    calc d ^ (Fintype.card n - 1) * (fromBlocks A U (-V) 0).det *
            (d ^ Fintype.card n * d ^ Fintype.card k)
        = (d ^ (Fintype.card n - 1) * d ^ Fintype.card n * d ^ Fintype.card k) *
            (fromBlocks A U (-V) 0).det := by ring
      _ = d ^ ((Fintype.card n - 1) + Fintype.card n + Fintype.card k) *
            (fromBlocks A U (-V) 0).det := by rw [← pow_add, ← pow_add]
      _ = d ^ (2 * Fintype.card n + (Fintype.card k - 1)) *
            (fromBlocks A U (-V) 0).det := by rw [hexp]
      _ = d ^ (2 * Fintype.card n) *
            (d ^ (Fintype.card k - 1) * (fromBlocks A U (-V) 0).det) := by rw [pow_add, mul_assoc]
  have hrhs :
      (d ^ 2) ^ Fintype.card n * (V * A.adjugate * U).det =
        d ^ (2 * Fintype.card n) * (V * A.adjugate * U).det := by
    rw [← pow_mul]
  rw [hlhs, hrhs] at hdet
  exact mul_left_cancel₀ (pow_ne_zero _ hd) hdet

private lemma mul_adjugate_mul_apply {n k R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (U : Matrix n k R) (V : Matrix k n R) (a b : k) :
    (V * A.adjugate * U) a b = V a ⬝ᵥ (A.adjugate *ᵥ fun i ↦ U i b) := by
  rw [Matrix.mul_assoc]
  rfl

/-- **Multi-bordered determinant identity** over any commutative ring `R`: for `A : Matrix n n R`,
`U : Matrix n k R`, and `V : Matrix k n R` with `k` nonempty,
`det A ^ (|k| - 1) * det (fromBlocks A U (-V) 0) = det (V * A.adjugate * U)`. -/
theorem det_borderedMulti_mul_det_pow {n k R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Nonempty k]
    (A : Matrix n n R) (U : Matrix n k R) (V : Matrix k n R) :
    A.det ^ (Fintype.card k - 1) * (fromBlocks A U (-V) 0).det = (V * A.adjugate * U).det := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have hM : (fromBlocks A U (-V) 0 : Matrix (n ⊕ k) (n ⊕ k) R) = 0 := by
      ext (i | i) (j | j)
      · exact isEmptyElim i
      · exact isEmptyElim i
      · exact isEmptyElim j
      · rfl
    have hVAU : V * A.adjugate * U = 0 := by
      ext a b
      simp [Matrix.mul_apply]
    rw [hM, hVAU, det_zero, det_zero, mul_zero]
  · -- Step 1: Work over the generic polynomial integral domain `S = ℤ[X_{i,j}, Y_{i,a}, Z_{a,j}]`.
    let ι := (n × n) ⊕ (n × k) ⊕ (k × n)
    let S := MvPolynomial ι ℤ
    let A₀ : Matrix n n S := of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
    let U₀ : Matrix n k S := of fun i a ↦ MvPolynomial.X (Sum.inr (Sum.inl (i, a)))
    let V₀ : Matrix k n S := of fun a j ↦ MvPolynomial.X (Sum.inr (Sum.inr (a, j)))
    have hA₀_det : A₀.det ≠ 0 := by
      intro hzero
      let ev : S →+* ℤ :=
        MvPolynomial.eval (Sum.elim (fun p : n × n ↦ (1 : Matrix n n ℤ) p.1 p.2) (fun _ ↦ 0))
      have hevA : ev.mapMatrix A₀ = (1 : Matrix n n ℤ) := by
        ext i j
        exact MvPolynomial.eval₂_X _ _ _
      have h1 : (1 : ℤ) = 0 := by
        calc (1 : ℤ) = (1 : Matrix n n ℤ).det := det_one.symm
          _ = (ev.mapMatrix A₀).det := by rw [hevA]
          _ = ev A₀.det := (ev.map_det A₀).symm
          _ = 0 := by rw [hzero, map_zero]
      exact one_ne_zero h1
    have hpoly := borderedMulti_mul_det_of_det_ne_zero hA₀_det U₀ V₀
    -- Step 2: Specialize along the evaluation homomorphism `φ : S →+* R` sending `(A₀, U₀, V₀)` to
    -- `(A, U, V)`.
    let φ : S →+* R :=
      MvPolynomial.eval₂Hom (Int.castRingHom R)
        (Sum.elim (fun p : n × n ↦ A p.1 p.2)
          (Sum.elim (fun p : n × k ↦ U p.1 p.2) (fun p : k × n ↦ V p.1 p.2)))
    have hφA : A₀.map φ = A := by ext i j; exact MvPolynomial.eval₂_X _ _ _
    have hφU : U₀.map φ = U := by ext i a; exact MvPolynomial.eval₂_X _ _ _
    have hφV : V₀.map φ = V := by ext a j; exact MvPolynomial.eval₂_X _ _ _
    have hφVAU : (V₀ * A₀.adjugate * U₀).map φ = V * A.adjugate * U := by
      rw [Matrix.map_mul, Matrix.map_mul, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
        RingHom.mapMatrix_apply, hφA, hφU, hφV]
    have hblocks : (fromBlocks A₀ U₀ (-V₀) 0).map φ = fromBlocks A U (-V) 0 := by
      ext (i | i) (j | j)
      · exact congrFun (congrFun hφA i) j
      · exact congrFun (congrFun hφU i) j
      · simpa using congrArg Neg.neg (congrFun (congrFun hφV i) j)
      · exact map_zero φ
    have hmap := congrArg φ hpoly
    simp only [map_mul, map_pow] at hmap
    rw [RingHom.map_det φ A₀, RingHom.map_det φ (fromBlocks A₀ U₀ (-V₀) 0),
      RingHom.map_det φ (V₀ * A₀.adjugate * U₀)] at hmap
    change (A₀.map φ).det ^ (Fintype.card k - 1) * ((fromBlocks A₀ U₀ (-V₀) 0).map φ).det =
      ((V₀ * A₀.adjugate * U₀).map φ).det at hmap
    rw [hφA, hblocks, hφVAU] at hmap
    exact hmap

/-- **Single-bordered determinant formula (dot-product form)** over any commutative ring `R`:
the `(n ⊕ Unit) × (n ⊕ Unit)` bordered matrix
`fromBlocks A (replicateCol Unit u) (-replicateRow Unit v) 0` has determinant
`v ⬝ᵥ (A.adjugate *ᵥ u)`. -/
theorem det_borderedSingle_eq_dotProduct_adjugate {n R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (A : Matrix n n R) (u v : n → R) :
    (fromBlocks A (replicateCol Unit u) (-replicateRow Unit v) 0).det =
      v ⬝ᵥ (A.adjugate *ᵥ u) := by
  have h := det_borderedMulti_mul_det_pow A (replicateCol Unit u) (replicateRow Unit v)
  simp only [Fintype.card_unit, Nat.sub_self, pow_zero, one_mul, det_unique] at h
  rw [h, mul_adjugate_mul_apply]
  rfl

/-- **Single-bordered determinant formula** over any commutative ring `R`: the
`(n ⊕ Unit) × (n ⊕ Unit)` bordered matrix
`fromBlocks A (replicateCol Unit u) (-replicateRow Unit v) 0` has determinant
`∑ i, ∑ j, A.adjugate j i * u i * v j`. -/
theorem det_borderedSingle {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (u v : n → R) :
    (fromBlocks A (replicateCol Unit u) (-replicateRow Unit v) 0).det =
      ∑ i, ∑ j, A.adjugate j i * u i * v j := by
  rw [det_borderedSingle_eq_dotProduct_adjugate, dotProduct, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Doubly-bordered Desnanot–Jacobi / Plücker determinant identity (dot-product form)** over any
commutative ring `R`: for `A : Matrix n n R` and `u₁ u₂ v₁ v₂ : n → R`,
`det A * det M₂ = (v₁ ⬝ᵥ (A.adjugate *ᵥ u₁)) * (v₂ ⬝ᵥ (A.adjugate *ᵥ u₂)) -
(v₁ ⬝ᵥ (A.adjugate *ᵥ u₂)) * (v₂ ⬝ᵥ (A.adjugate *ᵥ u₁))`. -/
theorem det_borderedDouble_mul_det_eq_dotProduct {n R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (A : Matrix n n R) (u₁ u₂ v₁ v₂ : n → R) :
    A.det *
      (fromBlocks A
        (of fun i (k : Fin 2) ↦ if k = 0 then u₁ i else u₂ i)
        (of fun (k : Fin 2) j ↦ if k = 0 then -v₁ j else -v₂ j) 0).det =
      (v₁ ⬝ᵥ (A.adjugate *ᵥ u₁)) * (v₂ ⬝ᵥ (A.adjugate *ᵥ u₂)) -
        (v₁ ⬝ᵥ (A.adjugate *ᵥ u₂)) * (v₂ ⬝ᵥ (A.adjugate *ᵥ u₁)) := by
  let U : Matrix n (Fin 2) R := of fun i k ↦ if k = 0 then u₁ i else u₂ i
  let V : Matrix (Fin 2) n R := of fun k j ↦ if k = 0 then v₁ j else v₂ j
  have hnegV : -V = of fun (k : Fin 2) j ↦ if k = 0 then -v₁ j else -v₂ j := by
    ext k j
    fin_cases k <;> simp [V]
  have h := det_borderedMulti_mul_det_pow A U V
  simp only [Fintype.card_fin, Nat.reduceSub, pow_one, hnegV, det_fin_two] at h
  have hentry (a b : Fin 2) :
      (V * A.adjugate * U) a b =
        (if a = 0 then v₁ else v₂) ⬝ᵥ (A.adjugate *ᵥ (if b = 0 then u₁ else u₂)) := by
    rw [mul_adjugate_mul_apply]
    fin_cases a <;> fin_cases b <;> rfl
  rw [h, hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0]
  simp

/-- **Doubly-bordered Desnanot–Jacobi / Plücker determinant identity** over any commutative ring
`R`: for `A : Matrix n n R` and `u₁ u₂ v₁ v₂ : n → R`, writing
`B v u := ∑ i, ∑ j, A.adjugate j i * u i * v j`, the `(n ⊕ Fin 2) × (n ⊕ Fin 2)` doubly-bordered
matrix `M₂` satisfies `det A * det M₂ = B v₁ u₁ * B v₂ u₂ - B v₁ u₂ * B v₂ u₁`. -/
theorem det_borderedDouble_mul_det {n R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (A : Matrix n n R) (u₁ u₂ v₁ v₂ : n → R) :
    A.det *
      (fromBlocks A
        (of fun i (k : Fin 2) ↦ if k = 0 then u₁ i else u₂ i)
        (of fun (k : Fin 2) j ↦ if k = 0 then -v₁ j else -v₂ j) 0).det =
      (∑ i, ∑ j, A.adjugate j i * u₁ i * v₁ j) * (∑ i, ∑ j, A.adjugate j i * u₂ i * v₂ j) -
        (∑ i, ∑ j, A.adjugate j i * u₂ i * v₁ j) * (∑ i, ∑ j, A.adjugate j i * u₁ i * v₂ j) := by
  have hsum (u v : n → R) : v ⬝ᵥ (A.adjugate *ᵥ u) = ∑ i, ∑ j, A.adjugate j i * u i * v j := by
    rw [← det_borderedSingle_eq_dotProduct_adjugate, det_borderedSingle]
  rw [det_borderedDouble_mul_det_eq_dotProduct, hsum u₁ v₁, hsum u₂ v₂, hsum u₂ v₁, hsum u₁ v₂]

end BorderedDet

/-! ### 2. Unconditional rank-one matrix determinant lemma -/

section RankOneDet

/-- **Rank-one matrix determinant lemma** over any commutative ring `R` (without requiring
`IsUnit A`): `det (A + vecMulVec u v) = det A + ∑ i, ∑ j, A.adjugate j i * u i * v j`. -/
theorem det_add_vecMulVec_eq_add_sum_adjugate {n R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (A : Matrix n n R) (u v : n → R) :
    (A + vecMulVec u v).det = A.det + ∑ i, ∑ j, A.adjugate j i * u i * v j := by
  let N : Matrix (n ⊕ Unit) (n ⊕ Unit) R :=
    fromBlocks A (replicateCol Unit u) (-replicateRow Unit v) 1
  have hschur : N.det = (A + vecMulVec u v).det := by
    rw [det_fromBlocks_one₂₂, Matrix.mul_neg, sub_neg_eq_add, vecMulVec_eq Unit]
  let r₀ : n ⊕ Unit → R := Sum.elim (-v) (fun _ ↦ 0)
  let r₁ : n ⊕ Unit → R := Sum.elim 0 (fun _ ↦ 1)
  have hN_eq : N = N.updateRow (Sum.inr ()) (r₀ + r₁) := by
    ext (i | i) (j | j) <;> simp [N, r₀, r₁, updateRow_apply]
  have hupd₀ : N.updateRow (Sum.inr ()) r₀ =
      fromBlocks A (replicateCol Unit u) (-replicateRow Unit v) 0 := by
    ext (i | i) (j | j) <;> simp [N, r₀, updateRow_apply]
  have hupd₁ : N.updateRow (Sum.inr ()) r₁ =
      fromBlocks A (replicateCol Unit u) 0 1 := by
    ext (i | i) (j | j) <;> simp [N, r₁, updateRow_apply]
  rw [← hschur, hN_eq, det_updateRow_add, hupd₀, hupd₁, det_borderedSingle,
    det_fromBlocks_zero₂₁, det_one, mul_one, add_comm]

/-- **Rank-one matrix determinant lemma (dot-product form)** over any commutative ring `R`:
`det (A + vecMulVec u v) = det A + v ⬝ᵥ (A.adjugate *ᵥ u)`. -/
theorem det_add_vecMulVec_eq_add_dotProduct_adjugate {n R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (A : Matrix n n R) (u v : n → R) :
    (A + vecMulVec u v).det = A.det + v ⬝ᵥ (A.adjugate *ᵥ u) := by
  rw [det_add_vecMulVec_eq_add_sum_adjugate, ← det_borderedSingle,
    det_borderedSingle_eq_dotProduct_adjugate]

/-- **Scaled rank-one matrix determinant lemma** over any commutative ring `R`:
`det (A + c • vecMulVec u v) = det A + c * ∑ i, ∑ j, A.adjugate j i * u i * v j`. -/
theorem det_add_smul_vecMulVec_eq_add_sum_adjugate {n R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (A : Matrix n n R) (c : R) (u v : n → R) :
    (A + c • vecMulVec u v).det = A.det + c * ∑ i, ∑ j, A.adjugate j i * u i * v j := by
  have hsmul : c • vecMulVec u v = vecMulVec (c • u) v := by
    ext i j
    simp [vecMulVec_apply, mul_assoc]
  rw [hsmul, det_add_vecMulVec_eq_add_sum_adjugate]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Rank-one subtraction determinant lemma** over any commutative ring `R`:
`det (A - vecMulVec u v) = det A - ∑ i, ∑ j, A.adjugate j i * u i * v j`. -/
theorem det_sub_vecMulVec_eq_sub_sum_adjugate {n R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (A : Matrix n n R) (u v : n → R) :
    (A - vecMulVec u v).det = A.det - ∑ i, ∑ j, A.adjugate j i * u i * v j := by
  rw [sub_eq_add_neg, ← neg_one_smul R (vecMulVec u v),
    det_add_smul_vecMulVec_eq_add_sum_adjugate]
  ring

end RankOneDet

/-! ### 3. Equal-size block swap invariance -/

section BlockSwap

/-- **Equal-size `2 × 2` block swap invariance** over any commutative ring `R`: for
`A B C D : Matrix m m R`, swapping the top and bottom `m` rows and the left and right `m` columns
leaves the determinant invariant: `det (fromBlocks D C B A) = det (fromBlocks A B C D)`. -/
theorem det_blockSwap {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A B C D : Matrix m m R) :
    (fromBlocks D C B A).det = (fromBlocks A B C D).det := by
  have hsub : fromBlocks D C B A =
      (fromBlocks A B C D).submatrix (Equiv.sumComm m m) (Equiv.sumComm m m) := by
    ext (i | i) (j | j) <;> rfl
  rw [hsub, det_submatrix_equiv_self]

/-- Swapping off-diagonal square blocks in an anti-diagonal block matrix preserves the determinant:
`det (fromBlocks 0 B C 0) = det (fromBlocks 0 C B 0)`. -/
theorem det_blockSwap_antiDiag {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (B C : Matrix m m R) :
    (fromBlocks 0 B C 0).det = (fromBlocks 0 C B 0).det :=
  det_blockSwap 0 C B 0

end BlockSwap

/-! ### 4. Derivative of the determinant (Jacobi's formula) -/

section DeterminantDeriv

private lemma sum_adjugate_mul_eq_sum_perm {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (B A' : Matrix n n R) :
    (∑ i, ∑ j, B.adjugate j i * A' i j) =
      ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ •
        ∑ j : n, (∏ k ∈ Finset.univ.erase j, B (σ k) k) * A' (σ j) j := by
  -- Step 1: For fixed `(σ, j)`, only the `i = σ j` summand survives in the cofactor product.
  have hterm (σ : Equiv.Perm n) (j : n) :
      (∑ i : n, (∏ k : n, B.updateRow i (Pi.single j 1) (σ k) k) * A' i j) =
        (∏ k ∈ Finset.univ.erase j, B (σ k) k) * A' (σ j) j := by
    have hsingle (i : n) :
        (∏ k : n, B.updateRow i (Pi.single j 1) (σ k) k) * A' i j =
          if i = σ j then (∏ k ∈ Finset.univ.erase j, B (σ k) k) * A' (σ j) j else 0 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ⁻¹ i))]
      simp only [Perm.coe_inv, apply_symm_apply, updateRow_self]
      by_cases hi : i = σ j
      · subst hi
        simp only [symm_apply_apply, Pi.single_eq_same, one_mul, ite_true]
        congr 1
        exact Finset.prod_congr rfl fun k hk ↦
          congrFun (updateRow_ne fun h ↦ Finset.ne_of_mem_erase hk (σ.injective h)) k
      · have hne : (Equiv.symm σ) i ≠ j := fun h ↦ hi ((symm_apply_eq σ).mp h)
        simp only [Pi.single_eq_of_ne hne, zero_mul]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hi).symm
    simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- Step 2: Expand `adjugate` via Leibniz, interchange sums to pull `σ` outward, and apply `hterm`.
  calc (∑ i, ∑ j, B.adjugate j i * A' i j)
      = ∑ j, ∑ i, ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ •
          ((∏ k : n, B.updateRow i (Pi.single j 1) (σ k) k) * A' i j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [adjugate_apply, det_apply, Finset.sum_mul, smul_mul_assoc]
    _ = ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ •
          ∑ j, ∑ i, (∏ k : n, B.updateRow i (Pi.single j 1) (σ k) k) * A' i j := by
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp_rw [← Finset.smul_sum]
    _ = ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ •
          ∑ j : n, (∏ k ∈ Finset.univ.erase j, B (σ k) k) * A' (σ j) j := by
        refine Finset.sum_congr rfl fun σ _ ↦ congrArg (Equiv.Perm.sign σ • ·) ?_
        exact Finset.sum_congr rfl fun j _ ↦ hterm σ j

/-- **Derivative of the determinant (cofactor expansion form)** over any nontrivially normed
field `𝕜`: if each entry `t ↦ A t i j` has derivative `A' i j` at `t₀`, then `t ↦ (A t).det` has
derivative `∑ i, ∑ j, (A t₀).adjugate j i * A' i j` at `t₀`. -/
theorem hasDerivAt_det {n 𝕜 : Type*} [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
    {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {t₀ : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) :
    HasDerivAt (fun t ↦ (A t).det) (∑ i, ∑ j, (A t₀).adjugate j i * A' i j) t₀ := by
  have hperm (σ : Equiv.Perm n) :
      HasDerivAt (fun t ↦ Equiv.Perm.sign σ • ∏ j : n, A t (σ j) j)
        (Equiv.Perm.sign σ • ∑ j : n, (∏ k ∈ Finset.univ.erase j, A t₀ (σ k) k) * A' (σ j) j)
        t₀ := by
    have hprod :
        HasDerivAt (fun t ↦ ∏ j : n, A t (σ j) j)
          (∑ j : n, (∏ k ∈ Finset.univ.erase j, A t₀ (σ k) k) * A' (σ j) j) t₀ := by
      simpa only [smul_eq_mul] using
        HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun j t ↦ A t (σ j) j)
          (f' := fun j ↦ A' (σ j) j) (fun j _ ↦ hA (σ j) j)
    exact hprod.const_smul (Equiv.Perm.sign σ)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun σ _ ↦ hperm σ
  simp_rw [← det_apply] at hsum
  rwa [sum_adjugate_mul_eq_sum_perm (A t₀) A']

/-- **Jacobi's trace formula for the derivative of the determinant**: under entrywise
differentiability `hA`, `t ↦ (A t).det` has derivative `((A t₀).adjugate * A').trace` at `t₀`. -/
theorem hasDerivAt_det_eq_trace {n 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n] {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {t₀ : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) :
    HasDerivAt (fun t ↦ (A t).det) ((A t₀).adjugate * A').trace t₀ := by
  convert hasDerivAt_det hA using 1
  simp only [trace, diag, Matrix.mul_apply]
  rw [Finset.sum_comm]

/-- Entrywise differentiability at `t₀` implies differentiability of `t ↦ (A t).det` at `t₀`. -/
theorem differentiableAt_det {n 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n] {A : 𝕜 → Matrix n n 𝕜} {t₀ : 𝕜}
    (hA : ∀ i j, DifferentiableAt 𝕜 (fun t ↦ A t i j) t₀) :
    DifferentiableAt 𝕜 (fun t ↦ (A t).det) t₀ :=
  (hasDerivAt_det fun i j ↦ (hA i j).hasDerivAt).differentiableAt

/-- **`deriv` of the determinant (cofactor expansion form)** over any nontrivially normed field
`𝕜`: if each entry `t ↦ A t i j` has derivative `A' i j` at `t₀`, then
`deriv (fun t ↦ (A t).det) t₀ = ∑ i, ∑ j, (A t₀).adjugate j i * A' i j`. -/
theorem deriv_det {n 𝕜 : Type*} [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
    {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {t₀ : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) :
    deriv (fun t ↦ (A t).det) t₀ = ∑ i, ∑ j, (A t₀).adjugate j i * A' i j :=
  (hasDerivAt_det hA).deriv

/-- **`deriv` of the determinant (Jacobi trace form)** over any nontrivially normed field `𝕜`. -/
theorem deriv_det_eq_trace {n 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n] {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {t₀ : 𝕜}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) :
    deriv (fun t ↦ (A t).det) t₀ = ((A t₀).adjugate * A').trace :=
  (hasDerivAt_det_eq_trace hA).deriv

/-- Directional derivative of `det` along the affine matrix pencil `t ↦ A₀ + t • B` at `t₀ = 0`. -/
theorem hasDerivAt_det_add_smul {n 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n] (A₀ B : Matrix n n 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ (A₀ + t • B).det) (∑ i, ∑ j, A₀.adjugate j i * B i j) 0 := by
  have hA : ∀ i j, HasDerivAt (fun t : 𝕜 ↦ (A₀ + t • B) i j) (B i j) 0 := fun i j ↦ by
    simpa [add_apply, smul_apply] using
      ((hasDerivAt_id (0 : 𝕜)).mul_const (B i j)).const_add (A₀ i j)
  simpa using hasDerivAt_det hA

/-- `deriv` of `t ↦ (A₀ + t • B).det` at `0` equals `∑ i, ∑ j, A₀.adjugate j i * B i j`. -/
theorem deriv_det_add_smul_zero {n 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [Fintype n] [DecidableEq n] (A₀ B : Matrix n n 𝕜) :
    deriv (fun t : 𝕜 ↦ (A₀ + t • B).det) 0 = ∑ i, ∑ j, A₀.adjugate j i * B i j :=
  (hasDerivAt_det_add_smul A₀ B).deriv

end DeterminantDeriv

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete singular `2 × 2` witness over `ℤ` (`A = diag(1, 0)`, `det A = 0`, `¬ IsUnit A`)
showing that `Matrix.det_add_vecMulVec_eq_add_sum_adjugate` yields
`(A + vecMulVec u v).det = 1 ≠ 0` strictly outside the invertible locus. -/
theorem exists_singular_det_add_vecMulVec_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (u v : Fin 2 → ℤ),
      A.det = 0 ∧ ¬ IsUnit A ∧ (A + vecMulVec u v).det = 1 ∧
        (∑ i, ∑ j, A.adjugate j i * u i * v j) = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := diagonal ![1, 0]
  let u : Fin 2 → ℤ := ![0, 1]
  let v : Fin 2 → ℤ := ![0, 1]
  have hAdet : A.det = 0 := by simp [A]
  have hnotUnit : ¬ IsUnit A := by
    rw [isUnit_iff_isUnit_det, hAdet]
    exact not_isUnit_zero
  have hsum : (∑ i, ∑ j, A.adjugate j i * u i * v j) = 1 := by decide
  refine ⟨A, u, v, hAdet, hnotUnit, ?_, hsum⟩
  rw [det_add_vecMulVec_eq_add_sum_adjugate, hAdet, hsum, zero_add]

/-- Concrete nonsingular `2 × 2` witness over `ℤ` (`A = diag(2, 1)`, `det A = 2`) exhibiting a
non-vanishing doubly-bordered `(Fin 2 ⊕ Fin 2)` determinant `det M₂ = 1` and
`det A * det M₂ = 2 = B v₁ u₁ * B v₂ u₂ - B v₁ u₂ * B v₂ u₁`. -/
theorem exists_borderedDouble_nonsingular_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (u₁ u₂ v₁ v₂ : Fin 2 → ℤ),
      A.det = 2 ∧
        (fromBlocks A
          (of fun i (k : Fin 2) ↦ if k = 0 then u₁ i else u₂ i)
          (of fun (k : Fin 2) j ↦ if k = 0 then -v₁ j else -v₂ j) 0).det = 1 ∧
        (∑ i, ∑ j, A.adjugate j i * u₁ i * v₁ j) * (∑ i, ∑ j, A.adjugate j i * u₂ i * v₂ j) -
          (∑ i, ∑ j, A.adjugate j i * u₂ i * v₁ j) * (∑ i, ∑ j, A.adjugate j i * u₁ i * v₂ j) =
            2 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := diagonal ![2, 1]
  let u₁ : Fin 2 → ℤ := ![1, 0]
  let u₂ : Fin 2 → ℤ := ![0, 1]
  let v₁ : Fin 2 → ℤ := ![1, 0]
  let v₂ : Fin 2 → ℤ := ![0, 1]
  have hAdet : A.det = 2 := by simp [A]
  have hrhs :
      (∑ i, ∑ j, A.adjugate j i * u₁ i * v₁ j) * (∑ i, ∑ j, A.adjugate j i * u₂ i * v₂ j) -
        (∑ i, ∑ j, A.adjugate j i * u₂ i * v₁ j) * (∑ i, ∑ j, A.adjugate j i * u₁ i * v₂ j) =
          2 := by decide
  have hM :
      (fromBlocks A
        (of fun i (k : Fin 2) ↦ if k = 0 then u₁ i else u₂ i)
        (of fun (k : Fin 2) j ↦ if k = 0 then -v₁ j else -v₂ j) 0).det = 1 := by
    have hmul := det_borderedDouble_mul_det A u₁ u₂ v₁ v₂
    rw [hAdet, hrhs] at hmul
    linarith
  exact ⟨A, u₁, u₂, v₁, v₂, hAdet, hM, hrhs⟩

end Witnesses

end Matrix
