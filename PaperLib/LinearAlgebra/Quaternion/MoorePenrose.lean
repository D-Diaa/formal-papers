module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
public import PaperLib.LinearAlgebra.Quaternion.EckartYoung
public import PaperLib.LinearAlgebra.Quaternion.Pseudoinverse

/-!
# Quaternionic Matrix Moore–Penrose Pseudoinverse and Full-Rank Factorization

This module develops the star-ring algebraic calculus and affine parameterizations of Penrose
generalized inverses, extends `Matrix.quatPinv` (from
`PaperLib.LinearAlgebra.Quaternion.Pseudoinverse`) with Gram/normal-equation identities, unitary
congruence, and rectangular diagonal formulas, bridges `Matrix.quatRank` with the
division-ring column/row rank `Matrix.divRingRank`, establishes full-rank quaternion
factorizations and one-sided inverse criteria, and exhibits a `2 × 3` quaternion matrix whose
ordinary transpose violates `(Aᵀ)⁺ = (A⁺)ᵀ`.

## Main declarations

- `Matrix.IsMoorePenroseInverse.unique_of_starRing`: algebraic Penrose uniqueness of the
  Moore–Penrose `{1,2,3,4}`-inverse over any star-semiring.
- `Matrix.IsMoorePenroseInverse.mul_unitary_conj`, `Matrix.IsMoorePenroseInverse.mul_unitary`:
  isometric and unitary congruence invariance of Moore–Penrose inverses over star-semirings.
- `Matrix.exists_mul_eq_iff_of_isInnerInverse`, `Matrix.mul_eq_iff_exists_of_isInnerInverse`:
  consistency criterion and affine solution parameterization for bilateral matrix equations
  `A * X * B = C`.
- `Matrix.isLeastSquaresInverse_iff_mul_eq`, `Matrix.isMinNormInverse_iff_mul_eq`,
  `Matrix.isInnerInverse_iff_exists_add_sub`,
  `Matrix.isLeastSquaresInverse_iff_exists_add_one_sub_mul`,
  `Matrix.isMinNormInverse_iff_exists_add_mul_one_sub`: projector characterizations and affine
  parameterizations of `{1}`-, `{1,3}`-, and `{1,4}`-inverses.
- `Matrix.quatPinv_conjTranspose_mul_self`, `Matrix.quatPinv_mul_conjTranspose_self`,
  `Matrix.quatPinv_eq_quatPinv_conjTranspose_mul_self`,
  `Matrix.quatPinv_eq_conjTranspose_mul_quatPinv_mul_conjTranspose`,
  `Matrix.quatPinv_unitary_mul_conjTranspose`, `Matrix.quatPinv_rectDiagonal`: Gram/normal
  equations, unitary congruence, and rectangular diagonal inversion for `Matrix.quatPinv`.
- `Matrix.quatRank_eq_divRingRank`, `Matrix.two_mul_divRingRank_eq_rank_quatToComplex`,
  `Matrix.quatRank_quatPinv`, `Matrix.quatPinv_mul_self_eq_one_of_divRingRank_eq`,
  `Matrix.mul_quatPinv_eq_one_of_divRingRank_eq`, `Matrix.exists_full_divRingRank_mul`,
  `Matrix.exists_full_quatRank_mul`, `Matrix.quatPinv_mul_of_divRingRank_eq`: rank bridge,
  one-sided inverse criteria, full-rank quaternion factorizations, and MacDuffee reverse-order
  law.
- `Matrix.exists_fin_two_three_quatPinv_transpose_ne`: existence of a rank-`2` `2 × 3`
  quaternion matrix with `(Aᵀ).quatPinv ≠ (A.quatPinv)ᵀ`.
-/

public section

namespace Matrix

open scoped Quaternion Matrix

/-! ### 1. Star-ring Moore–Penrose calculus and affine generalized-inverse parameterizations -/

section StarSemiringPenrose

variable {m n p q R : Type*} [Semiring R] [StarRing R] [Fintype m] [Fintype n]

private lemma mul_eq_of_isLeastSquaresInverse {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : IsLeastSquaresInverse A G₁) (h₂ : IsLeastSquaresInverse A G₂) :
    A * G₁ = A * G₂ := by
  have hprod : A * G₁ = (A * G₂) * (A * G₁) := by
    calc A * G₁ = (A * G₂ * A) * G₁ := by rw [h₂.isInnerInverse.mul_mul_eq_self]
      _ = (A * G₂) * (A * G₁) := Matrix.mul_assoc _ _ _
  calc A * G₁ = (A * G₁)ᴴ := h₁.isHermitian_mul_left.eq.symm
    _ = ((A * G₂) * (A * G₁))ᴴ := by rw [← hprod]
    _ = (A * G₁)ᴴ * (A * G₂)ᴴ := conjTranspose_mul _ _
    _ = (A * G₁) * (A * G₂) := by rw [h₁.isHermitian_mul_left.eq, h₂.isHermitian_mul_left.eq]
    _ = A * G₁ * A * G₂ := (Matrix.mul_assoc _ _ _).symm
    _ = A * G₂ := by rw [h₁.isInnerInverse.mul_mul_eq_self]

private lemma mul_eq_of_isMinNormInverse {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : IsMinNormInverse A G₁) (h₂ : IsMinNormInverse A G₂) :
    G₁ * A = G₂ * A := by
  have h := mul_eq_of_isLeastSquaresInverse
    (isLeastSquaresInverse_conjTranspose_iff.mpr h₁)
    (isLeastSquaresInverse_conjTranspose_iff.mpr h₂)
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose h

/-- Given a least-squares `{1,3}`-inverse `G₀` of `A` over a star-semiring, `X` is a
least-squares `{1,3}`-inverse of `A` if and only if `A * X = A * G₀`. -/
theorem isLeastSquaresInverse_iff_mul_eq {A : Matrix m n R} {G₀ X : Matrix n m R}
    (h₀ : IsLeastSquaresInverse A G₀) :
    IsLeastSquaresInverse A X ↔ A * X = A * G₀ := by
  refine ⟨fun hX ↦ mul_eq_of_isLeastSquaresInverse hX h₀, fun h ↦ ?_⟩
  rw [isLeastSquaresInverse_iff, h]
  exact ⟨h₀.1, h₀.2⟩

/-- Given a minimum-norm `{1,4}`-inverse `G₀` of `A` over a star-semiring, `X` is a
minimum-norm `{1,4}`-inverse of `A` if and only if `X * A = G₀ * A`. -/
theorem isMinNormInverse_iff_mul_eq {A : Matrix m n R} {G₀ X : Matrix n m R}
    (h₀ : IsMinNormInverse A G₀) :
    IsMinNormInverse A X ↔ X * A = G₀ * A := by
  refine ⟨fun hX ↦ mul_eq_of_isMinNormInverse hX h₀, fun h ↦ ?_⟩
  rw [isMinNormInverse_iff, Matrix.mul_assoc, h, ← Matrix.mul_assoc]
  exact ⟨h₀.1, h₀.2⟩

/-- **Penrose's star-ring uniqueness theorem**: over any star-semiring `R`, every rectangular
matrix `A : Matrix m n R` admits at most one Moore–Penrose `{1,2,3,4}`-inverse. -/
theorem IsMoorePenroseInverse.unique_of_starRing {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : IsMoorePenroseInverse A G₁) (h₂ : IsMoorePenroseInverse A G₂) :
    G₁ = G₂ :=
  calc G₁ = G₁ * A * G₁ := h₁.isOuterInverse.mul_mul_eq_right.symm
    _ = (G₂ * A) * G₁ := by
        rw [mul_eq_of_isMinNormInverse h₁.isMinNormInverse h₂.isMinNormInverse]
    _ = G₂ * (A * G₁) := Matrix.mul_assoc _ _ _
    _ = G₂ * (A * G₂) := by
        rw [mul_eq_of_isLeastSquaresInverse h₁.isLeastSquaresInverse h₂.isLeastSquaresInverse]
    _ = G₂ * A * G₂ := (Matrix.mul_assoc _ _ _).symm
    _ = G₂ := h₂.isOuterInverse.mul_mul_eq_right

/-- Isometric / unitary congruence invariance of Moore–Penrose inverses: if `Uᴴ * U = 1`,
`Vᴴ * V = 1`, and `G` is a Moore–Penrose inverse of `A`, then `V * G * Uᴴ` is a Moore–Penrose
inverse of `U * A * Vᴴ`. -/
theorem IsMoorePenroseInverse.mul_unitary_conj [Fintype p] [Fintype q]
    [DecidableEq m] [DecidableEq n] {A : Matrix m n R} {G : Matrix n m R}
    {U : Matrix p m R} {V : Matrix q n R}
    (h : IsMoorePenroseInverse A G) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    IsMoorePenroseInverse (U * A * Vᴴ) (V * G * Uᴴ) := by
  have hAG : (U * A * Vᴴ) * (V * G * Uᴴ) = U * (A * G) * Uᴴ := by
    calc (U * A * Vᴴ) * (V * G * Uᴴ)
        = U * A * (Vᴴ * V) * G * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (A * G) * Uᴴ := by rw [hV, Matrix.mul_one, Matrix.mul_assoc U A G]
  have hGA : (V * G * Uᴴ) * (U * A * Vᴴ) = V * (G * A) * Vᴴ := by
    calc (V * G * Uᴴ) * (U * A * Vᴴ)
        = V * G * (Uᴴ * U) * A * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (G * A) * Vᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc V G A]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (U * A * Vᴴ) * (V * G * Uᴴ) * (U * A * Vᴴ)
        = U * (A * G) * (Uᴴ * U) * A * Vᴴ := by rw [hAG]; simp only [Matrix.mul_assoc]
      _ = U * (A * G * A) * Vᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * A * Vᴴ := by rw [h.1]
  · calc (V * G * Uᴴ) * (U * A * Vᴴ) * (V * G * Uᴴ)
        = V * (G * A) * (Vᴴ * V) * G * Uᴴ := by rw [hGA]; simp only [Matrix.mul_assoc]
      _ = V * (G * A * G) * Uᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * G * Uᴴ := by rw [h.2.1]
  · rw [hAG, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      h.2.2.1.eq, ← Matrix.mul_assoc]
  · rw [hGA, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      h.2.2.2.eq, ← Matrix.mul_assoc]

/-- Two-sided isometric / unitary equivalence invariance of Moore–Penrose inverses: if
`Uᴴ * U = 1`, `V * Vᴴ = 1`, and `G` is a Moore–Penrose inverse of `A`, then `Vᴴ * G * Uᴴ` is a
Moore–Penrose inverse of `U * A * V`. -/
theorem IsMoorePenroseInverse.mul_unitary [Fintype p] [Fintype q]
    [DecidableEq m] [DecidableEq n] {A : Matrix m n R} {G : Matrix n m R}
    {U : Matrix p m R} {V : Matrix n q R}
    (h : IsMoorePenroseInverse A G) (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) :
    IsMoorePenroseInverse (U * A * V) (Vᴴ * G * Uᴴ) := by
  simpa only [conjTranspose_conjTranspose] using
    h.mul_unitary_conj hU (V := Vᴴ) (by simpa only [conjTranspose_conjTranspose] using hV)

end StarSemiringPenrose

section BilateralAndAffineParam

variable {l m n q R : Type*} [Ring R] [Fintype m] [Fintype n]

/-- **Bilateral linear matrix equation consistency**: given inner `{1}`-inverses `A₁` of `A` and
`B₁` of `B`, the equation `A * X * B = C` is solvable if and only if
`A * A₁ * C * B₁ * B = C`. -/
theorem exists_mul_eq_iff_of_isInnerInverse [Fintype l] [Fintype q]
    {A : Matrix l m R} {A₁ : Matrix m l R} {B : Matrix n q R} {B₁ : Matrix q n R}
    (hA : IsInnerInverse A A₁) (hB : IsInnerInverse B B₁) (C : Matrix l q R) :
    (∃ X : Matrix m n R, A * X * B = C) ↔ A * A₁ * C * B₁ * B = C := by
  refine ⟨?_, fun hC ↦ ⟨A₁ * C * B₁, by simpa only [Matrix.mul_assoc] using hC⟩⟩
  rintro ⟨X, rfl⟩
  calc A * A₁ * (A * X * B) * B₁ * B
      = (A * A₁ * A) * X * (B * B₁ * B) := by simp only [Matrix.mul_assoc]
    _ = A * X * B := by rw [hA.mul_mul_eq_self, hB.mul_mul_eq_self]

/-- **Bilateral linear matrix equation general solution**: under `IsInnerInverse A A₁`,
`IsInnerInverse B B₁`, and consistency `A * A₁ * C * B₁ * B = C`, a matrix `X` solves
`A * X * B = C` if and only if `X = A₁ * C * B₁ + W - A₁ * A * W * B * B₁` for some `W`. -/
theorem mul_eq_iff_exists_of_isInnerInverse [Fintype l] [Fintype q]
    {A : Matrix l m R} {A₁ : Matrix m l R} {B : Matrix n q R} {B₁ : Matrix q n R}
    {C : Matrix l q R} {X : Matrix m n R}
    (hA : IsInnerInverse A A₁) (hB : IsInnerInverse B B₁) (hC : A * A₁ * C * B₁ * B = C) :
    A * X * B = C ↔ ∃ W : Matrix m n R, X = A₁ * C * B₁ + W - A₁ * A * W * B * B₁ := by
  refine ⟨fun hX ↦ ⟨X, ?_⟩, ?_⟩
  · have hAXB : A₁ * A * X * B * B₁ = A₁ * C * B₁ := by
      calc A₁ * A * X * B * B₁ = A₁ * (A * X * B) * B₁ := by simp only [Matrix.mul_assoc]
        _ = A₁ * C * B₁ := by rw [hX]
    rw [hAXB, add_sub_cancel_left]
  · rintro ⟨W, rfl⟩
    have hkill : A * (A₁ * A * W * B * B₁) * B = A * W * B := by
      calc A * (A₁ * A * W * B * B₁) * B
          = (A * A₁ * A) * W * (B * B₁ * B) := by simp only [Matrix.mul_assoc]
        _ = A * W * B := by rw [hA.mul_mul_eq_self, hB.mul_mul_eq_self]
    have hpart : A * (A₁ * C * B₁) * B = C := by
      simpa only [Matrix.mul_assoc] using hC
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, hpart, hkill,
      add_sub_cancel_right]

/-- **Affine parameterization of `{1}`-inverses**: given an inner `{1}`-inverse `G₀` of `A`,
`X` is an inner `{1}`-inverse of `A` if and only if `X = G₀ + Z - G₀ * A * Z * A * G₀` for some
`Z : Matrix n m R`. -/
theorem isInnerInverse_iff_exists_add_sub {A : Matrix m n R} {G₀ X : Matrix n m R}
    (h₀ : IsInnerInverse A G₀) :
    IsInnerInverse A X ↔ ∃ Z : Matrix n m R, X = G₀ + Z - G₀ * A * Z * A * G₀ := by
  refine ⟨fun hX ↦ ⟨X - G₀, ?_⟩, ?_⟩
  · have hzero : A * (X - G₀) * A = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hX.mul_mul_eq_self, h₀.mul_mul_eq_self, sub_self]
    have hkill : G₀ * A * (X - G₀) * A * G₀ = 0 := by
      calc G₀ * A * (X - G₀) * A * G₀
          = G₀ * (A * (X - G₀) * A) * G₀ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
    rw [hkill, sub_zero, add_sub_cancel]
  · rintro ⟨Z, rfl⟩
    rw [isInnerInverse_iff]
    have hkill : A * (G₀ * A * Z * A * G₀) * A = A * Z * A := by
      calc A * (G₀ * A * Z * A * G₀) * A
          = (A * G₀ * A) * Z * (A * G₀ * A) := by simp only [Matrix.mul_assoc]
        _ = A * Z * A := by rw [h₀.mul_mul_eq_self]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, h₀.mul_mul_eq_self,
      hkill, add_sub_cancel_right]

/-- **Affine parameterization of `{1,3}`-inverses**: given a least-squares `{1,3}`-inverse `G₀`
of `A`, `X` is a least-squares `{1,3}`-inverse of `A` if and only if
`X = G₀ + (1 - G₀ * A) * Z` for some `Z : Matrix n m R`. -/
theorem isLeastSquaresInverse_iff_exists_add_one_sub_mul [StarRing R] [DecidableEq n]
    {A : Matrix m n R} {G₀ X : Matrix n m R} (h₀ : IsLeastSquaresInverse A G₀) :
    IsLeastSquaresInverse A X ↔ ∃ Z : Matrix n m R, X = G₀ + (1 - G₀ * A) * Z := by
  rw [isLeastSquaresInverse_iff_mul_eq h₀]
  refine ⟨fun hX ↦ ⟨X - G₀, ?_⟩, ?_⟩
  · have hzero : (1 - G₀ * A) * (X - G₀) = X - G₀ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc,
        hX, sub_self, sub_zero]
    rw [hzero, add_sub_cancel]
  · rintro ⟨Z, rfl⟩
    have hA1 : A * ((1 - G₀ * A) * Z) = 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        h₀.isInnerInverse.mul_mul_eq_self, sub_self, Matrix.zero_mul]
    rw [Matrix.mul_add, hA1, add_zero]

/-- **Affine parameterization of `{1,4}`-inverses**: given a minimum-norm `{1,4}`-inverse `G₀`
of `A`, `X` is a minimum-norm `{1,4}`-inverse of `A` if and only if
`X = G₀ + Z * (1 - A * G₀)` for some `Z : Matrix n m R`. -/
theorem isMinNormInverse_iff_exists_add_mul_one_sub [StarRing R] [DecidableEq m]
    {A : Matrix m n R} {G₀ X : Matrix n m R} (h₀ : IsMinNormInverse A G₀) :
    IsMinNormInverse A X ↔ ∃ Z : Matrix n m R, X = G₀ + Z * (1 - A * G₀) := by
  rw [isMinNormInverse_iff_mul_eq h₀]
  refine ⟨fun hX ↦ ⟨X - G₀, ?_⟩, ?_⟩
  · have hzero : (X - G₀) * (1 - A * G₀) = X - G₀ := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hX, sub_self, sub_zero]
    rw [hzero, add_sub_cancel]
  · rintro ⟨Z, rfl⟩
    have h1A : Z * (1 - A * G₀) * A = 0 := by
      rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, h₀.isInnerInverse.mul_mul_eq_self,
        sub_self, Matrix.mul_zero]
    rw [Matrix.add_mul, h1A, add_zero]

end BilateralAndAffineParam

/-! ### 2. Additional quaternionic Moore–Penrose pseudoinverse calculus -/

section QuatPinv

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Alias of `Matrix.mul_quatPinv_mul`: the first Moore–Penrose identity
`A * A.quatPinv * A = A`. -/
theorem mul_quatPinv_mul_self (A : Matrix m n ℍ[ℝ]) :
    A * A.quatPinv * A = A :=
  mul_quatPinv_mul A

/-- Alias of `Matrix.quatPinv_mul_self_mul`: the second Moore–Penrose identity
`A.quatPinv * A * A.quatPinv = A.quatPinv`. -/
theorem quatPinv_mul_self_mul_quatPinv (A : Matrix m n ℍ[ℝ]) :
    A.quatPinv * A * A.quatPinv = A.quatPinv :=
  quatPinv_mul_self_mul A

/-- For a two-sided invertible quaternion matrix `A`, `A.quatPinv` coincides with its unit
inverse `↑hA.unit⁻¹`. -/
theorem IsUnit.quatPinv_eq_inv [DecidableEq n] {A : Matrix n n ℍ[ℝ]} (hA : IsUnit A) :
    A.quatPinv = (↑hA.unit⁻¹ : Matrix n n ℍ[ℝ]) := by
  refine quatPinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hmul : A * (↑hA.unit⁻¹ : Matrix n n ℍ[ℝ]) = 1 := hA.mul_val_inv
  have hinv : (↑hA.unit⁻¹ : Matrix n n ℍ[ℝ]) * A = 1 := hA.val_inv_mul
  exact ⟨by rw [hmul, Matrix.one_mul], by rw [hinv, Matrix.one_mul],
    hmul ▸ isHermitian_one, hinv ▸ isHermitian_one⟩

/-- Absorption identity `A.quatPinv * A * Aᴴ = Aᴴ`. -/
@[simp] theorem quatPinv_mul_self_mul_conjTranspose (A : Matrix m n ℍ[ℝ]) :
    A.quatPinv * A * Aᴴ = Aᴴ := by
  calc A.quatPinv * A * Aᴴ = (A.quatPinv * A)ᴴ * Aᴴ := by rw [(isHermitian_quatPinv_mul A).eq]
    _ = (A * (A.quatPinv * A))ᴴ := (conjTranspose_mul _ _).symm
    _ = (A * A.quatPinv * A)ᴴ := by rw [Matrix.mul_assoc]
    _ = Aᴴ := by rw [mul_quatPinv_mul]

/-- **Gram pseudoinverse identity**: `(Aᴴ * A).quatPinv = A.quatPinv * Aᴴ.quatPinv`. -/
theorem quatPinv_conjTranspose_mul_self (A : Matrix m n ℍ[ℝ]) :
    (Aᴴ * A).quatPinv = A.quatPinv * Aᴴ.quatPinv := by
  rw [quatPinv_conjTranspose]
  refine quatPinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hL : (Aᴴ * A) * (A.quatPinv * A.quatPinvᴴ) = A.quatPinv * A := by
    calc (Aᴴ * A) * (A.quatPinv * A.quatPinvᴴ)
        = (Aᴴ * A * A.quatPinv) * A.quatPinvᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = Aᴴ * A.quatPinvᴴ := by rw [conjTranspose_mul_self_mul_quatPinv]
      _ = (A.quatPinv * A)ᴴ := (conjTranspose_mul _ _).symm
      _ = A.quatPinv * A := (isHermitian_quatPinv_mul A).eq
  have hR : (A.quatPinv * A.quatPinvᴴ) * (Aᴴ * A) = A.quatPinv * A := by
    calc (A.quatPinv * A.quatPinvᴴ) * (Aᴴ * A)
        = A.quatPinv * (A.quatPinvᴴ * Aᴴ) * A := by simp only [Matrix.mul_assoc]
      _ = A.quatPinv * (A * A.quatPinv)ᴴ * A := by rw [conjTranspose_mul]
      _ = (A.quatPinv * A * A.quatPinv) * A := by
          rw [(isHermitian_mul_quatPinv A).eq]; simp only [Matrix.mul_assoc]
      _ = A.quatPinv * A := by rw [quatPinv_mul_self_mul_quatPinv]
  refine ⟨?_, ?_, hL ▸ isHermitian_quatPinv_mul A, hR ▸ isHermitian_quatPinv_mul A⟩
  · rw [hL, ← Matrix.mul_assoc, quatPinv_mul_self_mul_conjTranspose]
  · calc (A.quatPinv * A.quatPinvᴴ) * (Aᴴ * A) * (A.quatPinv * A.quatPinvᴴ)
        = (A.quatPinv * A) * (A.quatPinv * A.quatPinvᴴ) := by rw [hR]
      _ = (A.quatPinv * A * A.quatPinv) * A.quatPinvᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = A.quatPinv * A.quatPinvᴴ := by rw [quatPinv_mul_self_mul_quatPinv]

/-- **Dual Gram pseudoinverse identity**: `(A * Aᴴ).quatPinv = Aᴴ.quatPinv * A.quatPinv`. -/
theorem quatPinv_mul_conjTranspose_self (A : Matrix m n ℍ[ℝ]) :
    (A * Aᴴ).quatPinv = Aᴴ.quatPinv * A.quatPinv := by
  simpa only [conjTranspose_conjTranspose] using quatPinv_conjTranspose_mul_self Aᴴ

/-- Normal-equation representation `A.quatPinv = (Aᴴ * A).quatPinv * Aᴴ`. -/
theorem quatPinv_eq_quatPinv_conjTranspose_mul_self (A : Matrix m n ℍ[ℝ]) :
    A.quatPinv = (Aᴴ * A).quatPinv * Aᴴ := by
  rw [quatPinv_conjTranspose_mul_self, quatPinv_conjTranspose, Matrix.mul_assoc,
    ← conjTranspose_mul, (isHermitian_mul_quatPinv A).eq, ← Matrix.mul_assoc,
    quatPinv_mul_self_mul_quatPinv]

/-- Dual normal-equation representation `A.quatPinv = Aᴴ * (A * Aᴴ).quatPinv`. -/
theorem quatPinv_eq_conjTranspose_mul_quatPinv_mul_conjTranspose (A : Matrix m n ℍ[ℝ]) :
    A.quatPinv = Aᴴ * (A * Aᴴ).quatPinv := by
  rw [quatPinv_mul_conjTranspose_self, quatPinv_conjTranspose, ← Matrix.mul_assoc,
    ← conjTranspose_mul, (isHermitian_quatPinv_mul A).eq, quatPinv_mul_self_mul_quatPinv]

/-- **Quaternionic unitary / SVD congruence for `Matrix.quatPinv`**: for unitary quaternion
matrices `U` and `V`, `(U * S * Vᴴ).quatPinv = V * S.quatPinv * Uᴴ`. -/
theorem quatPinv_unitary_mul_conjTranspose [DecidableEq m] [DecidableEq n]
    {U : Matrix m m ℍ[ℝ]} {V : Matrix n n ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix m m ℍ[ℝ])) (hV : V ∈ unitary (Matrix n n ℍ[ℝ]))
    (S : Matrix m n ℍ[ℝ]) :
    (U * S * Vᴴ).quatPinv = V * S.quatPinv * Uᴴ := by
  have hU₁ : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  have hV₁ : Vᴴ * V = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hV
  exact quatPinv_eq_iff_isMoorePenroseInverse.mpr
    ((isMoorePenroseInverse_quatPinv S).mul_unitary_conj hU₁ hV₁)

end QuatPinv

section RectDiagonalQuatPinv

private lemma coe_inv_real_quat (x : ℝ) : ((x⁻¹ : ℝ) : ℍ[ℝ]) = (x : ℍ[ℝ])⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp
  · apply mul_left_cancel₀ (a := (x : ℍ[ℝ])) (Quaternion.coe_injective.ne hx)
    rw [← Quaternion.coe_mul, mul_inv_cancel₀ hx, Quaternion.coe_one,
      mul_inv_cancel₀ (Quaternion.coe_injective.ne hx)]

private lemma rectDiagonal_coe_mul_inv_eq_diagonal (p q r : ℕ) (f : Fin r → ℝ) :
    rectDiagonal p q (fun i ↦ (f i : ℍ[ℝ])) *
      rectDiagonal q p (fun i ↦ ((f i)⁻¹ : ℍ[ℝ])) =
      diagonal fun i : Fin p ↦
        if h : (i : ℕ) < q ∧ (i : ℕ) < r then
          ((f ⟨i, h.2⟩ * (f ⟨i, h.2⟩)⁻¹ : ℝ) : ℍ[ℝ])
        else 0 := by
  refine Matrix.ext fun i k ↦ ?_
  rw [rectDiagonal_mul_apply]
  by_cases hik : i = k
  · subst hik
    rw [diagonal_apply_eq]
    split_ifs with h
    · rw [rectDiagonal_apply_same q p _ ⟨i, h.1⟩ i rfl h.2, ← coe_inv_real_quat,
        ← Quaternion.coe_mul]
    · rfl
  · rw [diagonal_apply_ne _ hik]
    split_ifs with h
    · rw [rectDiagonal_apply_ne q p _ (Fin.val_ne_of_ne hik), mul_zero]
    · rfl

private lemma isHermitian_rectDiagonal_coe_mul_inv (p q r : ℕ) (f : Fin r → ℝ) :
    (rectDiagonal p q (fun i ↦ (f i : ℍ[ℝ])) *
      rectDiagonal q p (fun i ↦ ((f i)⁻¹ : ℍ[ℝ]))).IsHermitian := by
  rw [rectDiagonal_coe_mul_inv_eq_diagonal, IsHermitian, diagonal_conjTranspose]
  congr 1
  funext i
  change star (if h : (i : ℕ) < q ∧ (i : ℕ) < r then
      ((f ⟨i, h.2⟩ * (f ⟨i, h.2⟩)⁻¹ : ℝ) : ℍ[ℝ]) else 0) = _
  split_ifs with h
  · exact Quaternion.star_coe _
  · exact star_zero _

private lemma rectDiagonal_coe_mul_inv_mul_self (p q r : ℕ) (f : Fin r → ℝ) :
    rectDiagonal p q (fun i ↦ (f i : ℍ[ℝ])) *
      rectDiagonal q p (fun i ↦ ((f i)⁻¹ : ℍ[ℝ])) *
      rectDiagonal p q (fun i ↦ (f i : ℍ[ℝ])) =
      rectDiagonal p q (fun i ↦ (f i : ℍ[ℝ])) := by
  rw [rectDiagonal_coe_mul_inv_eq_diagonal]
  refine Matrix.ext fun i j ↦ ?_
  rw [diagonal_mul]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · by_cases hir : (i : ℕ) < r
    · have hiq : (i : ℕ) < q := hij ▸ j.2
      split_ifs with h
      · rw [rectDiagonal_apply_same p q _ i j hij hir, ← Quaternion.coe_mul]
        congr 1
        by_cases hf : f ⟨i, hir⟩ = 0 <;> simp [hf]
      · exact (h ⟨hiq, hir⟩).elim
    · split_ifs with h
      · exact (hir h.2).elim
      · rw [zero_mul, rectDiagonal_apply_of_ge p q _ (not_lt.mp hir)]
  · rw [rectDiagonal_apply_ne p q _ hij, mul_zero]

/-- **Moore–Penrose pseudoinverse of a real rectangular diagonal quaternion matrix**:
`(rectDiagonal m n (d · : ℍ[ℝ])).quatPinv = rectDiagonal n m ((d ·)⁻¹ : ℍ[ℝ])`. -/
@[simp] theorem quatPinv_rectDiagonal {m n r : ℕ} (d : Fin r → ℝ) :
    (rectDiagonal m n (fun i ↦ (d i : ℍ[ℝ]))).quatPinv =
      rectDiagonal n m (fun i ↦ ((d i)⁻¹ : ℍ[ℝ])) := by
  have hcast : (fun i : Fin r ↦ ((d i : ℍ[ℝ]))⁻¹) = fun i : Fin r ↦ (((d i)⁻¹ : ℝ) : ℍ[ℝ]) := by
    funext i; exact (coe_inv_real_quat (d i)).symm
  refine quatPinv_eq_iff_isMoorePenroseInverse.mpr ⟨rectDiagonal_coe_mul_inv_mul_self m n r d, ?_,
    isHermitian_rectDiagonal_coe_mul_inv m n r d, ?_⟩
  · have h1 := rectDiagonal_coe_mul_inv_mul_self n m r (fun i ↦ (d i)⁻¹)
    simpa only [inv_inv, ← coe_inv_real_quat, hcast] using h1
  · have h2 := isHermitian_rectDiagonal_coe_mul_inv n m r (fun i ↦ (d i)⁻¹)
    simpa only [inv_inv, ← coe_inv_real_quat, hcast] using h2

end RectDiagonalQuatPinv

/-! ### 3. Quaternionic rank bridge, one-sided inverses, and full-rank factorizations -/

section QuatRankBridge

/-- **Equivalence of `Matrix.quatRank` and `Matrix.divRingRank`**: for every `m × n` quaternion
matrix `A`, the minimal inner factorization dimension `A.quatRank` equals the right column /
left row rank `A.divRingRank`. -/
theorem quatRank_eq_divRingRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    A.quatRank = A.divRingRank := by
  apply le_antisymm
  · obtain ⟨U, V, hUV⟩ := exists_eq_mul_fin_divRingRank A
    exact quatRank_le_of_eq_mul U V hUV
  · obtain ⟨P, Q, hPQ⟩ := exists_mul_eq_of_quatRank A
    calc A.divRingRank = (P * Q).divRingRank := congrArg divRingRank hPQ
      _ ≤ P.divRingRank := divRingRank_mul_le_left P Q
      _ ≤ Fintype.card (Fin A.quatRank) := divRingRank_le_card_cols P
      _ = A.quatRank := Fintype.card_fin _

/-- **Complex rank doubling for `Matrix.divRingRank`**: for any finite index types `m` and `n`
and `A : Matrix m n ℍ[ℝ]`, `2 * A.divRingRank = A.quatToComplex.rank`. -/
theorem two_mul_divRingRank_eq_rank_quatToComplex {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) :
    2 * A.divRingRank = A.quatToComplex.rank := by
  cases nonempty_fintype m
  let e₁ := Fintype.equivFin m
  let e₂ := Fintype.equivFin n
  calc 2 * A.divRingRank = 2 * (A.reindex e₁ e₂).divRingRank := by rw [divRingRank_reindex]
    _ = 2 * (A.reindex e₁ e₂).quatRank := by rw [quatRank_eq_divRingRank]
    _ = (A.reindex e₁ e₂).quatToComplex.rank := two_mul_quatRank_eq_rank_quatToComplex _
    _ = (reindex (e₁.sumCongr e₁) (e₂.sumCongr e₂) A.quatToComplex).rank := by
        rw [quatToComplex_reindex]
    _ = A.quatToComplex.rank := rank_reindex _ _ _

/-- The quaternionic Moore–Penrose pseudoinverse preserves `Matrix.quatRank`. -/
@[simp, grind =] theorem quatRank_quatPinv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    A.quatPinv.quatRank = A.quatRank := by
  rw [quatRank_eq_divRingRank, quatRank_eq_divRingRank, divRingRank_quatPinv]

private lemma eq_one_of_isUnit_of_mul_self {α : Type*} [Monoid α] {e : α}
    (hu : IsUnit e) (he : e * e = e) : e = 1 := by
  obtain ⟨u, rfl⟩ := hu
  calc (u : α) = 1 * (u : α) := (one_mul _).symm
    _ = ↑u⁻¹ * (u : α) * (u : α) := by rw [Units.inv_mul]
    _ = ↑u⁻¹ * ((u : α) * (u : α)) := mul_assoc _ _ _
    _ = ↑u⁻¹ * (u : α) := by rw [he]
    _ = 1 := Units.inv_mul u

/-- **Full-column-rank left-inverse property**: if `A : Matrix m n ℍ[ℝ]` has full column rank
`A.divRingRank = Fintype.card n`, then `A.quatPinv * A = 1`. -/
theorem quatPinv_mul_self_eq_one_of_divRingRank_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℍ[ℝ]} (hA : A.divRingRank = Fintype.card n) :
    A.quatPinv * A = 1 := by
  have hrk : (A.quatPinv * A).divRingRank = Fintype.card n := by
    apply le_antisymm (divRingRank_le_card_cols _)
    calc Fintype.card n = A.divRingRank := hA.symm
      _ = (A * (A.quatPinv * A)).divRingRank := by
          rw [← Matrix.mul_assoc, mul_quatPinv_mul_self]
      _ ≤ (A.quatPinv * A).divRingRank := divRingRank_mul_le_right _ _
  refine eq_one_of_isUnit_of_mul_self ((isUnit_iff_divRingRank_eq _).mpr hrk) ?_
  rw [← Matrix.mul_assoc, quatPinv_mul_self_mul_quatPinv]

/-- **Full-row-rank right-inverse property**: if `A : Matrix m n ℍ[ℝ]` has full row rank
`A.divRingRank = Fintype.card m`, then `A * A.quatPinv = 1`. -/
theorem mul_quatPinv_eq_one_of_divRingRank_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {A : Matrix m n ℍ[ℝ]} (hA : A.divRingRank = Fintype.card m) :
    A * A.quatPinv = 1 := by
  have hrk : (A * A.quatPinv).divRingRank = Fintype.card m := by
    apply le_antisymm (divRingRank_le_card_cols _)
    calc Fintype.card m = A.divRingRank := hA.symm
      _ = ((A * A.quatPinv) * A).divRingRank := by rw [mul_quatPinv_mul_self]
      _ ≤ (A * A.quatPinv).divRingRank := divRingRank_mul_le_left _ _
  refine eq_one_of_isUnit_of_mul_self ((isUnit_iff_divRingRank_eq _).mpr hrk) ?_
  rw [← Matrix.mul_assoc, mul_quatPinv_mul_self]

/-- The right-linear column map `A.rightMulVecLin` of `A : Matrix m n ℍ[ℝ]` is injective if and
only if `A` has full column rank `A.divRingRank = Fintype.card n`. -/
theorem injective_rightMulVecLin_iff_divRingRank_eq {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) :
    Function.Injective A.rightMulVecLin ↔ A.divRingRank = Fintype.card n := by
  cases nonempty_fintype m
  refine ⟨fun hinj ↦ ?_, fun hA x y hxy ↦ ?_⟩
  · have hker : LinearMap.ker A.rightMulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hsum := finrank_ker_rightMulVecLin_add_divRingRank A
    rw [hker, finrank_bot, zero_add] at hsum
    exact hsum
  · classical
    have hleft : A.quatPinv * A = 1 := quatPinv_mul_self_eq_one_of_divRingRank_eq hA
    have h := congrArg (fun v ↦ A.quatPinv *ᵥ v) hxy
    simpa only [rightMulVecLin_apply, mulVec_mulVec, hleft, one_mulVec] using h

/-- The right-linear column map `A.rightMulVecLin` of `A : Matrix m n ℍ[ℝ]` is surjective if and
only if `A` has full row rank `A.divRingRank = Fintype.card m`. -/
theorem surjective_rightMulVecLin_iff_divRingRank_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ[ℝ]) :
    Function.Surjective A.rightMulVecLin ↔ A.divRingRank = Fintype.card m := by
  classical
  refine ⟨fun hsurj ↦ ?_, fun hA y ↦ ⟨A.quatPinv *ᵥ y, ?_⟩⟩
  · choose f hf using hsurj
    let B : Matrix n m ℍ[ℝ] := Matrix.of fun k j ↦ f (Pi.single j 1) k
    have hAB : A * B = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      have hj := congrFun (hf (Pi.single j 1)) i
      simpa [B, Matrix.mul_apply, rightMulVecLin_apply, mulVec, dotProduct, Matrix.one_apply,
        Pi.single_apply, eq_comm] using hj
    apply le_antisymm (divRingRank_le_card_rows A)
    calc Fintype.card m = (1 : Matrix m m ℍ[ℝ]).divRingRank := (divRingRank_one).symm
      _ = (A * B).divRingRank := by rw [hAB]
      _ ≤ A.divRingRank := divRingRank_mul_le_left A B
  · rw [rightMulVecLin_apply, mulVec_mulVec, mul_quatPinv_eq_one_of_divRingRank_eq hA, one_mulVec]

/-- **Full-rank quaternion factorization (`divRingRank` form)**: every rectangular quaternion
matrix `A : Matrix m n ℍ[ℝ]` factors as `A = F * G` through `Fin A.divRingRank` with both `F`
and `G` of full division-ring rank `A.divRingRank`. -/
theorem exists_full_divRingRank_mul {m n : Type*} [Fintype n] (A : Matrix m n ℍ[ℝ]) :
    ∃ (F : Matrix m (Fin A.divRingRank) ℍ[ℝ]) (G : Matrix (Fin A.divRingRank) n ℍ[ℝ]),
      A = F * G ∧ F.divRingRank = A.divRingRank ∧ G.divRingRank = A.divRingRank := by
  obtain ⟨F, G, hFG⟩ := exists_eq_mul_fin_divRingRank A
  refine ⟨F, G, hFG, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact (divRingRank_le_card_cols F).trans_eq (Fintype.card_fin _)
  · exact (congrArg divRingRank hFG).trans_le (divRingRank_mul_le_left F G)
  · exact (divRingRank_le_card_rows G).trans_eq (Fintype.card_fin _)
  · exact (congrArg divRingRank hFG).trans_le (divRingRank_mul_le_right F G)

/-- **Full-rank quaternion factorization (`quatRank` form)**: every `m × n` quaternion matrix
`A : Matrix (Fin m) (Fin n) ℍ[ℝ]` factors as `A = F * G` through `Fin A.quatRank` with
`F.quatRank = A.quatRank` and `G.quatRank = A.quatRank`. -/
theorem exists_full_quatRank_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ]) :
    ∃ (F : Matrix (Fin m) (Fin A.quatRank) ℍ[ℝ]) (G : Matrix (Fin A.quatRank) (Fin n) ℍ[ℝ]),
      A = F * G ∧ F.quatRank = A.quatRank ∧ G.quatRank = A.quatRank := by
  obtain ⟨F, G, hFG⟩ := exists_mul_eq_of_quatRank A
  have hr : A.quatRank = A.divRingRank := quatRank_eq_divRingRank A
  refine ⟨F, G, hFG, ?_, ?_⟩
  · rw [quatRank_eq_divRingRank]
    refine le_antisymm ((divRingRank_le_card_cols F).trans_eq (Fintype.card_fin _)) ?_
    exact hr.trans_le ((congrArg divRingRank hFG).trans_le (divRingRank_mul_le_left F G))
  · rw [quatRank_eq_divRingRank]
    refine le_antisymm ((divRingRank_le_card_rows G).trans_eq (Fintype.card_fin _)) ?_
    exact hr.trans_le ((congrArg divRingRank hFG).trans_le (divRingRank_mul_le_right F G))

/-- **MacDuffee reverse-order law for full-rank quaternion factorizations**: if
`F : Matrix m k ℍ[ℝ]` has full column rank `Fintype.card k` and `G : Matrix k n ℍ[ℝ]` has full
row rank `Fintype.card k`, then `(F * G).quatPinv = G.quatPinv * F.quatPinv`. -/
theorem quatPinv_mul_of_divRingRank_eq {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    {F : Matrix m k ℍ[ℝ]} {G : Matrix k n ℍ[ℝ]}
    (hF : F.divRingRank = Fintype.card k) (hG : G.divRingRank = Fintype.card k) :
    (F * G).quatPinv = G.quatPinv * F.quatPinv := by
  classical
  have hF₁ : F.quatPinv * F = 1 := quatPinv_mul_self_eq_one_of_divRingRank_eq hF
  have hG₁ : G * G.quatPinv = 1 := mul_quatPinv_eq_one_of_divRingRank_eq hG
  have hL : (F * G) * (G.quatPinv * F.quatPinv) = F * F.quatPinv := by
    calc (F * G) * (G.quatPinv * F.quatPinv)
        = F * (G * G.quatPinv) * F.quatPinv := by simp only [Matrix.mul_assoc]
      _ = F * F.quatPinv := by rw [hG₁, Matrix.mul_one]
  have hR : (G.quatPinv * F.quatPinv) * (F * G) = G.quatPinv * G := by
    calc (G.quatPinv * F.quatPinv) * (F * G)
        = G.quatPinv * (F.quatPinv * F) * G := by simp only [Matrix.mul_assoc]
      _ = G.quatPinv * G := by rw [hF₁, Matrix.mul_one]
  refine quatPinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨?_, ?_, hL ▸ isHermitian_mul_quatPinv F, hR ▸ isHermitian_quatPinv_mul G⟩
  · rw [hL, ← Matrix.mul_assoc, mul_quatPinv_mul_self]
  · rw [hR, ← Matrix.mul_assoc, quatPinv_mul_self_mul_quatPinv]

end QuatRankBridge

/-! ### 4. Noncommutativity counterexample for ordinary transposition -/

section Witness

private def witnessQuatA : Matrix (Fin 2) (Fin 3) ℍ[ℝ] :=
  Matrix.of ![![(1 : ℍ[ℝ]), ⟨0, 1, 0, 0⟩, 0], ![0, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]]

private noncomputable def witnessQuatG : Matrix (Fin 3) (Fin 2) ℍ[ℝ] :=
  (3⁻¹ : ℝ) • Matrix.of
    ![![(⟨2, 0, 0, 0⟩ : ℍ[ℝ]), ⟨0, 0, 0, 1⟩],
      ![⟨0, -1, 0, 0⟩, ⟨0, 0, -1, 0⟩],
      ![(⟨-1, 0, 0, 0⟩ : ℍ[ℝ]), ⟨0, 0, 0, -2⟩]]

private lemma witnessQuatA_mul_witnessQuatG : witnessQuatA * witnessQuatG = 1 := by
  refine Matrix.ext fun a b ↦ ?_
  fin_cases a <;> fin_cases b <;>
    · simp only [witnessQuatA, witnessQuatG, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.one_apply]
      ext <;> norm_num [Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
        Quaternion.imK_one]

private lemma isHermitian_witnessQuatG_mul_witnessQuatA :
    (witnessQuatG * witnessQuatA).IsHermitian := by
  refine Matrix.ext fun a b ↦ ?_
  fin_cases a <;> fin_cases b <;>
    · simp only [witnessQuatA, witnessQuatG, conjTranspose_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ext <;> norm_num [Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
        Quaternion.imK_one]

private lemma quatPinv_witnessQuatA : witnessQuatA.quatPinv = witnessQuatG := by
  refine quatPinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_,
    isHermitian_witnessQuatG_mul_witnessQuatA⟩
  · rw [witnessQuatA_mul_witnessQuatG, Matrix.one_mul]
  · rw [Matrix.mul_assoc, witnessQuatA_mul_witnessQuatG, Matrix.mul_one]
  · rw [witnessQuatA_mul_witnessQuatG]
    exact isHermitian_one

private lemma quatPinv_fin_two_three_witness :
    let A : Matrix (Fin 2) (Fin 3) ℍ[ℝ] :=
      Matrix.of ![![(1 : ℍ[ℝ]), ⟨0, 1, 0, 0⟩, 0], ![0, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]]
    A * A.quatPinv * A = A ∧
      A * A.quatPinv = 1 ∧
      A.divRingRank = 2 ∧
      A.quatPinv ≠ 0 ∧
      A 0 1 * A 1 1 ≠ A 1 1 * A 0 1 ∧
      (Aᵀ).quatPinv ≠ (A.quatPinv)ᵀ := by
  change witnessQuatA * witnessQuatA.quatPinv * witnessQuatA = witnessQuatA ∧
    witnessQuatA * witnessQuatA.quatPinv = 1 ∧
    witnessQuatA.divRingRank = 2 ∧
    witnessQuatA.quatPinv ≠ 0 ∧
    witnessQuatA 0 1 * witnessQuatA 1 1 ≠ witnessQuatA 1 1 * witnessQuatA 0 1 ∧
    (witnessQuatAᵀ).quatPinv ≠ (witnessQuatA.quatPinv)ᵀ
  refine ⟨mul_quatPinv_mul_self witnessQuatA, ?_, ?_, ?_, ?_, ?_⟩
  · rw [quatPinv_witnessQuatA]
    exact witnessQuatA_mul_witnessQuatG
  · apply le_antisymm ((divRingRank_le_card_rows witnessQuatA).trans_eq (Fintype.card_fin 2))
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]).divRingRank := by
          rw [divRingRank_one, Fintype.card_fin]
      _ = (witnessQuatA * witnessQuatG).divRingRank := by rw [witnessQuatA_mul_witnessQuatG]
      _ ≤ witnessQuatA.divRingRank := divRingRank_mul_le_left _ _
  · intro h0
    have h1 : (0 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = 1 := by
      have hmul := witnessQuatA_mul_witnessQuatG
      rw [← quatPinv_witnessQuatA, h0, Matrix.mul_zero] at hmul
      exact hmul
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℍ[ℝ] ↦ (M 0 0).re) h1
    norm_num at h00
  · intro hcomm
    have hk := congrArg QuaternionAlgebra.imK hcomm
    simp [witnessQuatA] at hk
    linarith
  · intro hT
    have hp1 := mul_quatPinv_mul_self (witnessQuatAᵀ)
    rw [hT, quatPinv_witnessQuatA] at hp1
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℍ[ℝ] ↦ (M 0 1).imK) hp1
    simp [witnessQuatA, witnessQuatG, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
      at h01

/-- Over `ℍ[ℝ]`, there exists a full-row-rank `2 × 3` matrix `A` whose Moore–Penrose
pseudoinverse does not commute with ordinary matrix transposition:
`(Aᵀ).quatPinv ≠ (A.quatPinv)ᵀ`. -/
theorem exists_fin_two_three_quatPinv_transpose_ne :
    ∃ A : Matrix (Fin 2) (Fin 3) ℍ[ℝ],
      A.divRingRank = 2 ∧ A.quatPinv ≠ 0 ∧ (Aᵀ).quatPinv ≠ (A.quatPinv)ᵀ := by
  have ⟨_, _, hrk, hne, _, hT⟩ := quatPinv_fin_two_three_witness
  exact ⟨witnessQuatA, hrk, hne, hT⟩

end Witness

end Matrix
