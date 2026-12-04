/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.LinearAlgebra.Trace

/-!
# Moore–Penrose Algebraic Identities, Bi-Orthogonal Sums, Normal Powers, and Projector Traces

This module develops structural algebraic identities for Moore–Penrose generalized inverses over
arbitrary star-semirings, fields, and star-ordered fields that complement
`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse` and
`PaperLib.LinearAlgebra.Matrix.MoorePenrose`, all proved unconditionally under standard Lean axioms:

1. **Star-semiring commutativity, powers, and bi-orthogonal sums**: over any star-semiring `R`, a
   square matrix commuting with its conjugate transpose commutes with any Moore–Penrose inverse
   (`Matrix.IsMoorePenroseInverse.mul_comm_of_commute_conjTranspose`), its powers inherit the
   corresponding powers of the Moore–Penrose inverse
   (`Matrix.IsMoorePenroseInverse.pow_of_commute_conjTranspose`), and finite sums of pairwise
   row- and column-bi-orthogonal matrices additively preserve Moore–Penrose inverses
   (`Matrix.IsMoorePenroseInverse.sum_of_biOrthogonal`).
2. **Idempotent matrix trace-rank identity**: over any field `K`, every idempotent square matrix
   `P` (`P * P = P`) has trace equal to its matrix rank cast into `K`
   (`Matrix.trace_eq_rank_of_mul_self_eq`).
3. **Canonical `Matrix.pinv` consequences over star-ordered fields**: dual Gram factorizations
   (`Matrix.pinv_mul_conjTranspose_self`,
   `Matrix.pinv_eq_conjTranspose_mul_pinv_mul_conjTranspose`), projector trace-rank formulas
   (`Matrix.trace_pinv_mul_self_eq_rank`, `Matrix.trace_self_mul_pinv_eq_rank`), additive
   pseudoinversion of bi-orthogonal sums (`Matrix.pinv_sum_of_biOrthogonal`), normal matrix
   commutativity and power laws (`Matrix.pinv_mul_self_eq_self_mul_pinv_of_isStarNormal`,
   `Matrix.pinv_pow_of_isStarNormal`), and a concrete counterexample showing that the reverse-order
   product law `(X * Y).pinv = Y.pinv * X.pinv` fails without rank assumptions
   (`Matrix.exists_pinv_mul_ne_mul_pinv_fin_two`).

## Main results

- `Matrix.IsMoorePenroseInverse.mul_comm_of_commute_conjTranspose`,
  `Matrix.IsMoorePenroseInverse.pow_of_commute_conjTranspose`,
  `Matrix.IsMoorePenroseInverse.sum_of_biOrthogonal`.
- `Matrix.trace_eq_rank_of_mul_self_eq`.
- `Matrix.pinv_mul_conjTranspose_self`,
  `Matrix.pinv_eq_conjTranspose_mul_pinv_mul_conjTranspose`,
  `Matrix.trace_pinv_mul_self_eq_rank`, `Matrix.trace_self_mul_pinv_eq_rank`,
  `Matrix.pinv_sum_of_biOrthogonal`,
  `Matrix.pinv_mul_self_eq_self_mul_pinv_of_isStarNormal`, `Matrix.pinv_pow_of_isStarNormal`,
  `Matrix.exists_pinv_mul_ne_mul_pinv_fin_two`.

## References

- Adi Ben-Israel and Thomas N. E. Greville, *Generalized Inverses: Theory and Applications*,
  2nd ed., Springer, 2003, doi:10.1007/b97366, ISBN 978-0-387-00293-4.
- Roger Penrose, *A generalized inverse for matrices*, Mathematical Proceedings of the Cambridge
  Philosophical Society **51** (1955), no. 3, 406–413, doi:10.1017/S0305004100030401.
- Stephen L. Campbell and Carl D. Meyer, *Generalized Inverses of Linear Transformations*, Society
  for Industrial and Applied Mathematics, 2009, doi:10.1137/1.9780898719048,
  ISBN 978-0-89871-671-9.

## Tags

Moore-Penrose inverse, pseudoinverse, normal matrix, bi-orthogonal sum, trace, rank
-/

public section

namespace Matrix

/-! ### 1. Star-semiring normal powers and bi-orthogonal sums -/

section StarSemiring

variable {R m n : Type*} [Semiring R] [StarRing R] [Fintype m] [Fintype n]

private lemma mul_conjTranspose_mul_pinv_right {A : Matrix n n R} {G : Matrix n n R}
    (hG : IsMoorePenroseInverse A G) (hcomm : A * Aᴴ = Aᴴ * A) :
    (A * G) * (G * A) = G * A := by
  rcases hG with ⟨hAGA, _, hAG_herm, hGA_herm⟩
  have h1 : A = Gᴴ * (A * Aᴴ) := by
    calc A = (A * G) * A := hAGA.symm
      _ = (A * G)ᴴ * A := by rw [hAG_herm.eq]
      _ = Gᴴ * (Aᴴ * A) := by rw [conjTranspose_mul, Matrix.mul_assoc]
      _ = Gᴴ * (A * Aᴴ) := by rw [hcomm]
  have h2 : Aᴴ = A * Aᴴ * G := by
    have hc := congrArg conjTranspose h1
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hc
  have h3 : A * G * Aᴴ = Aᴴ := by
    calc A * G * Aᴴ = A * G * (A * Aᴴ * G) := by conv_lhs => rhs; rw [h2]
      _ = (A * G * A) * Aᴴ * G := by simp only [Matrix.mul_assoc]
      _ = A * Aᴴ * G := by rw [hAGA]
      _ = Aᴴ := h2.symm
  calc (A * G) * (G * A) = (A * G) * (G * A)ᴴ := by rw [hGA_herm.eq]
    _ = (A * G * Aᴴ) * Gᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Aᴴ * Gᴴ := by rw [h3]
    _ = (G * A)ᴴ := (conjTranspose_mul G A).symm
    _ = G * A := hGA_herm.eq

private lemma mul_conjTranspose_mul_pinv_left {A : Matrix n n R} {G : Matrix n n R}
    (hG : IsMoorePenroseInverse A G) (hcomm : A * Aᴴ = Aᴴ * A) :
    (G * A) * (A * G) = A * G := by
  rcases hG with ⟨hAGA, _, _, hGA_herm⟩
  have h1 : A = Aᴴ * A * Gᴴ := by
    calc A = A * (G * A) := by rw [← Matrix.mul_assoc, hAGA]
      _ = A * (G * A)ᴴ := by rw [hGA_herm.eq]
      _ = (A * Aᴴ) * Gᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ * A * Gᴴ := by rw [hcomm]
  have hGAAh : G * A * Aᴴ = Aᴴ := by
    calc G * A * Aᴴ = (G * A)ᴴ * Aᴴ := by rw [hGA_herm.eq]
      _ = (A * G * A)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ := by rw [hAGA]
  have hGAA : G * A * A = A := by
    calc G * A * A = G * A * (Aᴴ * A * Gᴴ) := by conv_lhs => rhs; rw [h1]
      _ = (G * A * Aᴴ) * A * Gᴴ := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * A * Gᴴ := by rw [hGAAh]
      _ = A := h1.symm
  calc (G * A) * (A * G) = (G * A * A) * G := by simp only [Matrix.mul_assoc]
    _ = A * G := by rw [hGAA]

/-- Over any star-semiring, if `A` commutes with `Aᴴ`, then `A` commutes with every Moore–Penrose
inverse `G` of `A`. -/
theorem IsMoorePenroseInverse.mul_comm_of_commute_conjTranspose {A G : Matrix n n R}
    (hG : IsMoorePenroseInverse A G) (hcomm : A * Aᴴ = Aᴴ * A) :
    G * A = A * G := by
  have hR := mul_conjTranspose_mul_pinv_right hG hcomm
  have hL := mul_conjTranspose_mul_pinv_left hG hcomm
  rcases hG with ⟨_, _, hAG_herm, hGA_herm⟩
  calc G * A = (G * A)ᴴ := hGA_herm.eq.symm
    _ = ((A * G) * (G * A))ᴴ := by rw [hR]
    _ = (G * A)ᴴ * (A * G)ᴴ := conjTranspose_mul (A * G) (G * A)
    _ = (G * A) * (A * G) := by rw [hGA_herm.eq, hAG_herm.eq]
    _ = A * G := hL

/-- Over any star-semiring, if `A` commutes with `Aᴴ` and `G` is a Moore–Penrose inverse of `A`,
then `G ^ k` is a Moore–Penrose inverse of `A ^ k` for every `k : ℕ`. -/
theorem IsMoorePenroseInverse.pow_of_commute_conjTranspose [DecidableEq n] {A G : Matrix n n R}
    (hG : IsMoorePenroseInverse A G) (hcomm : A * Aᴴ = Aᴴ * A) :
    ∀ k : ℕ, IsMoorePenroseInverse (A ^ k) (G ^ k)
  | 0 => by simpa only [pow_zero] using isMoorePenroseInverse_one
  | k + 1 => by
      have hGA : G * A = A * G := hG.mul_comm_of_commute_conjTranspose hcomm
      have hc : Commute A G := hGA.symm
      have hP_idem : (A * G) ^ (k + 1) = A * G :=
        ((IsMoorePenroseInverse.isInnerInverse hG).isIdempotentElem_mul_left).pow_eq
          (Nat.succ_ne_zero k)
      rcases hG with ⟨hAGA, hGAG, hAG_herm, _⟩
      have hAkGk : A ^ (k + 1) * G ^ (k + 1) = A * G := by rw [← hc.mul_pow, hP_idem]
      have hGkAk : G ^ (k + 1) * A ^ (k + 1) = A * G := by rw [← hc.symm.mul_pow, hGA, hP_idem]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hAkGk, pow_succ', ← Matrix.mul_assoc, hAGA]
      · rw [hGkAk, ← hGA, pow_succ', ← Matrix.mul_assoc, hGAG]
      · rw [hAkGk]; exact hAG_herm
      · rw [hGkAk]; exact hAG_herm

/-- **Bi-orthogonal sum theorem for Moore–Penrose inverses.** If `{X i}_{i ∈ s}` is a finite family
of matrices satisfying `X i * (X j)ᴴ = 0` and `(X i)ᴴ * X j = 0` for distinct indices `i ≠ j` in
`s`, and `G i` is a Moore–Penrose inverse of `X i` for each `i ∈ s`, then `∑ i ∈ s, G i` is a
Moore–Penrose inverse of `∑ i ∈ s, X i`. -/
theorem IsMoorePenroseInverse.sum_of_biOrthogonal {ι : Type*} (s : Finset ι)
    {X : ι → Matrix m n R} {G : ι → Matrix n m R}
    (hG : ∀ i ∈ s, IsMoorePenroseInverse (X i) (G i))
    (hrow : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X i * (X j)ᴴ = 0)
    (hcol : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (X i)ᴴ * X j = 0) :
    IsMoorePenroseInverse (∑ i ∈ s, X i) (∑ i ∈ s, G i) := by
  classical
  have hXG : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X i * G j = 0 := by
    intro i hi j hj hij
    rcases hG j hj with ⟨_, hGjX, _, hGjXj_herm⟩
    have hGj : G j = (X j)ᴴ * (G j)ᴴ * G j := by
      calc G j = (G j * X j) * G j := hGjX.symm
        _ = (G j * X j)ᴴ * G j := by rw [hGjXj_herm.eq]
        _ = (X j)ᴴ * (G j)ᴴ * G j := by rw [conjTranspose_mul]
    rw [hGj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hrow i hi j hj hij,
      Matrix.zero_mul, Matrix.zero_mul]
  have hGX : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G i * X j = 0 := by
    intro i hi j hj hij
    rcases hG i hi with ⟨_, hGiX, hXiGi_herm, _⟩
    have hGi : G i = G i * (G i)ᴴ * (X i)ᴴ := by
      calc G i = G i * (X i * G i) := by rw [← Matrix.mul_assoc, hGiX]
        _ = G i * (X i * G i)ᴴ := by rw [hXiGi_herm.eq]
        _ = G i * (G i)ᴴ * (X i)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hGi, Matrix.mul_assoc, hcol i hi j hj hij, Matrix.mul_zero]
  have hsumXG : (∑ i ∈ s, X i) * (∑ j ∈ s, G j) = ∑ i ∈ s, X i * G i := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ hXG i hi j hj hji.symm
  have hsumGX : (∑ i ∈ s, G i) * (∑ j ∈ s, X j) = ∑ i ∈ s, G i * X i := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ hGX i hi j hj hji.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsumXG, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ ?_]
    · exact (hG i hi).1
    · rw [Matrix.mul_assoc, hGX i hi j hj hji.symm, Matrix.mul_zero]
  · rw [hsumGX, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ ?_]
    · exact (hG i hi).2.1
    · rw [Matrix.mul_assoc, hXG i hi j hj hji.symm, Matrix.mul_zero]
  · rw [hsumXG, IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (hG i hi).2.2.1.eq
  · rw [hsumGX, IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (hG i hi).2.2.2.eq

end StarSemiring

/-! ### 2. Trace-rank identity for idempotent matrices over arbitrary fields -/

section IdempotentTrace

/-- Over any field `K`, the trace of an idempotent square matrix `P` (`P * P = P`) equals its
matrix rank cast into `K`. -/
theorem trace_eq_rank_of_mul_self_eq {K n : Type*} [Field K] [Fintype n]
    {P : Matrix n n K} (hP : P * P = P) :
    P.trace = (P.rank : K) := by
  classical
  let f : (n → K) →ₗ[K] (n → K) := P.mulVecLin
  have hff : ∀ x : n → K, f (f x) = f x := fun x ↦ by
    change P *ᵥ (P *ᵥ x) = P *ᵥ x
    rw [mulVec_mulVec, hP]
  let e : (LinearMap.range f × LinearMap.ker f) ≃ₗ[K] (n → K) :=
    { toFun := fun p ↦ (p.1 : n → K) + (p.2 : n → K)
      map_add' := fun p q ↦ by dsimp; abel
      map_smul' := fun c p ↦ by simp [smul_add]
      invFun := fun x ↦
        (⟨f x, LinearMap.mem_range_self f x⟩,
         ⟨x - f x, by rw [LinearMap.mem_ker, map_sub, hff x, sub_self]⟩)
      left_inv := by
        rintro ⟨⟨_, ⟨z, rfl⟩⟩, ⟨w, hw⟩⟩
        have hw0 : f w = 0 := hw
        ext <;> simp [map_add, hff z, hw0]
      right_inv := fun x ↦ add_sub_cancel (f x) x }
  let b₁ := Module.finBasis K (LinearMap.range f)
  let b₂ := Module.finBasis K (LinearMap.ker f)
  let b := (b₁.prod b₂).map e
  have htr : LinearMap.trace K (n → K) f = (Module.finrank K (LinearMap.range f) : K) := by
    rw [LinearMap.trace_eq_matrix_trace K b]
    have hdiag : ∀ i : Fin (Module.finrank K (LinearMap.range f)) ⊕
        Fin (Module.finrank K (LinearMap.ker f)),
        LinearMap.toMatrix b b f i i = Sum.elim (fun _ ↦ (1 : K)) (fun _ ↦ (0 : K)) i := by
      rintro (i | j)
      · have hbi : b (Sum.inl i) = (b₁ i : n → K) := by simp [b, e]
        have hfbi : f (b (Sum.inl i)) = b (Sum.inl i) := by
          rw [hbi]
          rcases (b₁ i).2 with ⟨z, hz⟩
          rw [← hz, hff z]
        simp [LinearMap.toMatrix_apply, hfbi]
      · have hbj : b (Sum.inr j) = (b₂ j : n → K) := by simp [b, e]
        have hfbj : f (b (Sum.inr j)) = 0 := by
          rw [hbj]
          exact (b₂ j).2
        simp [LinearMap.toMatrix_apply, hfbj]
    simp [Matrix.trace, Matrix.diag, hdiag]
  have hmat : LinearMap.trace K (n → K) f = P.trace := by
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K n)]
    congr 1
    ext i j
    simp [f, mulVec, dotProduct, Pi.single_apply]
  rw [← hmat, htr]
  rfl

end IdempotentTrace

/-! ### 3. Canonical `Matrix.pinv` consequences over star-ordered fields -/

section StarOrderedField

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- Gram pseudoinverse identity `(A * Aᴴ).pinv = A.pinvᴴ * A.pinv` over any star-ordered field. -/
private theorem pinv_mul_conjTranspose_self (A : Matrix m n R) :
    (A * Aᴴ).pinv = A.pinvᴴ * A.pinv := by
  have h1 : A * Aᴴ * A.pinvᴴ = A := by
    simpa only [conjTranspose_conjTranspose, pinv_conjTranspose] using
      conjTranspose_mul_self_mul_pinv Aᴴ
  have hMP : IsMoorePenroseInverse (A * Aᴴ) (A.pinvᴴ * A.pinv) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (A * Aᴴ) * (A.pinvᴴ * A.pinv) * (A * Aᴴ)
          = (A * Aᴴ * A.pinvᴴ) * (A.pinv * A * Aᴴ) := by simp only [Matrix.mul_assoc]
        _ = A * (A.pinv * A * Aᴴ) := by rw [h1]
        _ = (A * A.pinv * A) * Aᴴ := by simp only [Matrix.mul_assoc]
        _ = A * Aᴴ := by rw [mul_pinv_mul_self]
    · calc (A.pinvᴴ * A.pinv) * (A * Aᴴ) * (A.pinvᴴ * A.pinv)
          = A.pinvᴴ * A.pinv * (A * Aᴴ * A.pinvᴴ) * A.pinv := by simp only [Matrix.mul_assoc]
        _ = A.pinvᴴ * (A.pinv * A * A.pinv) := by rw [h1]; simp only [Matrix.mul_assoc]
        _ = A.pinvᴴ * A.pinv := by rw [pinv_mul_self_mul_pinv]
    · have hEq : (A * Aᴴ) * (A.pinvᴴ * A.pinv) = A * A.pinv := by
        calc (A * Aᴴ) * (A.pinvᴴ * A.pinv)
            = (A * Aᴴ * A.pinvᴴ) * A.pinv := by simp only [Matrix.mul_assoc]
          _ = A * A.pinv := by rw [h1]
      rw [hEq]
      exact isHermitian_mul_pinv A
    · have hEq : (A.pinvᴴ * A.pinv) * (A * Aᴴ) = A * A.pinv := by
        calc (A.pinvᴴ * A.pinv) * (A * Aᴴ)
            = (A * A.pinv)ᴴ * (A * A.pinv)ᴴ := by
                have h2 : A.pinvᴴ * A.pinv * (A * Aᴴ) =
                    A.pinvᴴ * (A.pinv * A) * Aᴴ := by
                  simp only [Matrix.mul_assoc]
                rw [h2, ← (isHermitian_pinv_mul A).eq]
                simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = (A * A.pinv) * (A * A.pinv) := by rw [(isHermitian_mul_pinv A).eq]
          _ = A * A.pinv := by rw [← Matrix.mul_assoc, mul_pinv_mul_self]
      rw [hEq]
      exact isHermitian_mul_pinv A
  exact hMP.eq_pinv.symm

/-- Dual Gram formula `A.pinv = Aᴴ * (A * Aᴴ).pinv` for the Moore–Penrose pseudoinverse over any
star-ordered field. -/
theorem pinv_eq_conjTranspose_mul_pinv_mul_conjTranspose (A : Matrix m n R) :
    A.pinv = Aᴴ * (A * Aᴴ).pinv := by
  rw [pinv_mul_conjTranspose_self, ← Matrix.mul_assoc, ← conjTranspose_mul,
    (isHermitian_pinv_mul A).eq, pinv_mul_self_mul_pinv]

/-- Over any star-ordered field, the trace of `A.pinv * A` equals `(A.rank : R)`. -/
theorem trace_pinv_mul_self_eq_rank (A : Matrix m n R) :
    (A.pinv * A).trace = (A.rank : R) := by
  classical
  have hidem : (A.pinv * A) * (A.pinv * A) = A.pinv * A := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A A.pinv A, mul_pinv_mul_self]
  rw [trace_eq_rank_of_mul_self_eq hidem]
  congr 1
  refine le_antisymm (rank_mul_le_right A.pinv A) ?_
  calc A.rank = (A * (A.pinv * A)).rank := by rw [← Matrix.mul_assoc, mul_pinv_mul_self]
    _ ≤ (A.pinv * A).rank := rank_mul_le_right A (A.pinv * A)

/-- Over any star-ordered field, the trace of `A * A.pinv` equals `(A.rank : R)`. -/
theorem trace_self_mul_pinv_eq_rank (A : Matrix m n R) :
    (A * A.pinv).trace = (A.rank : R) := by
  simpa only [pinv_pinv, rank_pinv] using trace_pinv_mul_self_eq_rank A.pinv

/-- **Bi-orthogonal sum formula for `Matrix.pinv`.** If `{X i}_{i ∈ s}` satisfies
`X i * (X j)ᴴ = 0` and `(X i)ᴴ * X j = 0` for all distinct `i ≠ j` in `s`, then
`(∑ i ∈ s, X i).pinv = ∑ i ∈ s, (X i).pinv`. -/
theorem pinv_sum_of_biOrthogonal {ι : Type*} (s : Finset ι) {X : ι → Matrix m n R}
    (hrow : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X i * (X j)ᴴ = 0)
    (hcol : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (X i)ᴴ * X j = 0) :
    (∑ i ∈ s, X i).pinv = ∑ i ∈ s, (X i).pinv :=
  ((IsMoorePenroseInverse.sum_of_biOrthogonal s
    (fun i _ ↦ isMoorePenroseInverse_pinv (X i)) hrow hcol).eq_pinv).symm

/-- For a star-normal square matrix `A` (`[IsStarNormal A]`), `A.pinv` commutes with `A`. -/
theorem pinv_mul_self_eq_self_mul_pinv_of_isStarNormal {A : Matrix n n R} [IsStarNormal A] :
    A.pinv * A = A * A.pinv :=
  (isMoorePenroseInverse_pinv A).mul_comm_of_commute_conjTranspose (star_comm_self' A).symm

/-- For a star-normal square matrix `A` (`[IsStarNormal A]`), `(A ^ k).pinv = A.pinv ^ k` for all
`k : ℕ`. -/
theorem pinv_pow_of_isStarNormal [DecidableEq n] {A : Matrix n n R} [IsStarNormal A] (k : ℕ) :
    (A ^ k).pinv = A.pinv ^ k :=
  (((isMoorePenroseInverse_pinv A).pow_of_commute_conjTranspose
    (star_comm_self' A).symm k).eq_pinv).symm

/-- **Sharpness of Greville's rank condition for `(X * Y).pinv = Y.pinv * X.pinv`.** On `1 × 2`
and `2 × 1` star-ordered-field matrices `X = [1, 0]` and `Y = [1, 1]ᵀ`, `(X * Y).pinv ≠
Y.pinv * X.pinv`. -/
theorem exists_pinv_mul_ne_mul_pinv_fin_two :
    ∃ (X : Matrix (Fin 1) (Fin 2) R) (Y : Matrix (Fin 2) (Fin 1) R),
      (X * Y).pinv ≠ Y.pinv * X.pinv := by
  let X : Matrix (Fin 1) (Fin 2) R := Matrix.of ![![1, 0]]
  let Y : Matrix (Fin 2) (Fin 1) R := Matrix.of ![![1], ![1]]
  refine ⟨X, Y, ?_⟩
  have hXY : X * Y = (1 : Matrix (Fin 1) (Fin 1) R) := by
    ext i j
    fin_cases i; fin_cases j; simp [X, Y, Matrix.mul_apply]
  have hXpinv : X.pinv = Matrix.of ![![1], ![(0 : R)]] := by
    refine (IsMoorePenroseInverse.eq_pinv ?_).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j <;> simp [X, Matrix.mul_apply]
    · ext i j; fin_cases i <;> (fin_cases j; simp [X, Matrix.mul_apply])
    · ext i j; fin_cases i; fin_cases j; simp [X, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply]
  have hYpinv : Y.pinv = Matrix.of ![![(2 : R)⁻¹, (2 : R)⁻¹]] := by
    have h2 : (2 : R) ≠ 0 := two_ne_zero
    have half_add : (2 : R)⁻¹ + (2 : R)⁻¹ = 1 := by
      calc (2 : R)⁻¹ + (2 : R)⁻¹ = (2 : R)⁻¹ * 2 := by ring
        _ = 1 := inv_mul_cancel₀ h2
    refine (IsMoorePenroseInverse.eq_pinv ?_).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> (fin_cases j; simp [Y, Matrix.mul_apply, half_add])
    · ext i j; fin_cases i; fin_cases j <;> simp [Y, Matrix.mul_apply, half_add]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Y, Matrix.mul_apply, conjTranspose_apply, star_inv₀]
    · ext i j; fin_cases i; fin_cases j
      simp [Y, Matrix.mul_apply, conjTranspose_apply, star_inv₀]
  intro hEq
  rw [hXY, pinv_one, hXpinv, hYpinv] at hEq
  have h00 : (1 : R) = (2 : R)⁻¹ := by
    simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin 1) (Fin 1) R ↦ M 0 0) hEq
  have h21 : (2 : R) = 1 := by
    calc (2 : R) = 1 * 2 := (one_mul 2).symm
      _ = (2 : R)⁻¹ * 2 := by rw [← h00]
      _ = 1 := inv_mul_cancel₀ two_ne_zero
  have h10 : (1 : R) = 0 :=
    add_left_cancel (by rw [one_add_one_eq_two, h21, add_zero] : (1 : R) + 1 = 1 + 0)
  exact one_ne_zero h10

end StarOrderedField

end Matrix
