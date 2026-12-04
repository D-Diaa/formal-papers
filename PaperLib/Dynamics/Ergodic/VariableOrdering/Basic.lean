/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Finite Empirical Means, Uniform Mean-Field Projectors, and Variable Orderings

This module develops algebraic foundations for finite-state empirical averaging, full-rank
(trivial) idempotent matrix projectors, the rank-one uniform mean-field projector, and
permutation-weighted variable orderings for non-commutative ordered matrix monomials. All
results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.meanVal`, `PaperLib.Dynamics.meanValLinearMap`: finite empirical arithmetic
  mean on an arbitrary finite index type over a division semiring (or semifield).
- `PaperLib.Dynamics.IsTrivialProjector`: predicate for full-rank idempotent matrices.
- `PaperLib.Dynamics.uniformMeanFieldProj`: rank-one uniform mean-field projector with constant
  entries `(Fintype.card ι : R)⁻¹`.
- `PaperLib.Dynamics.VariableOrdering`, `PaperLib.Dynamics.matrixFactorProduct`,
  `PaperLib.Dynamics.orderedMatrixMonomial`, `PaperLib.Dynamics.standardOrdering`,
  `PaperLib.Dynamics.balancedOrdering`, `PaperLib.Dynamics.twoVarOrdering`: permutation-weighted
  variable orderings and ordered matrix monomials.

## Main results

- `PaperLib.Dynamics.isTrivialProjector_iff_range_eq_top`,
  `PaperLib.Dynamics.isTrivialProjector_iff_eq_one`,
  `PaperLib.Dynamics.eq_one_of_isIdempotentElem_of_rank_eq_card`: characterization of full-rank
  idempotent matrices as the identity matrix.
- `PaperLib.Dynamics.isIdempotentElem_uniformMeanFieldProj`,
  `PaperLib.Dynamics.uniformMeanFieldProj_mul_diagonal_mul_self`,
  `PaperLib.Dynamics.pow_succ_uniformMeanFieldProj_mul_diagonal`,
  `PaperLib.Dynamics.pow_uniformMeanFieldProj_mul_diagonal_mulVec_one`,
  `PaperLib.Dynamics.rank_uniformMeanFieldProj`,
  `PaperLib.Dynamics.not_isTrivialProjector_uniformMeanFieldProj`: idempotency, rank, sandwich,
  and power-collapse identities for the uniform mean-field projector against diagonal matrices.
- `PaperLib.Dynamics.sum_weights_perm_invariant`,
  `PaperLib.Dynamics.orderedMatrixMonomial_one`,
  `PaperLib.Dynamics.orderedMatrixMonomial_eq_diagonal_iff_eq_one`,
  `PaperLib.Dynamics.orderedMatrixMonomial_uniformMeanFieldProj_mulVec_one`,
  `PaperLib.Dynamics.orderedMatrixMonomial_uniformMeanFieldProj_mulVec_one_invariant`,
  `PaperLib.Dynamics.exists_orderedMatrixMonomial_ne_of_uniformMeanFieldProj`: diagonal collapse
  characterizing the identity projector, ordering invariance on the all-ones vector under the
  uniform mean-field projector, and operator-level ordering sensitivity.

## References

- R. A. Horn and C. R. Johnson (1985), *Matrix Analysis*, Cambridge University Press,
  doi:10.1017/cbo9780511810817.
- S. Lang (2002), *Algebra*, Springer-Verlag, New York, doi:10.1007/978-1-4613-0041-0.
-/

public section

namespace PaperLib.Dynamics

open Matrix
open scoped BigOperators

/-! ### Arithmetic mean on finite index types -/

/-- The arithmetic mean `(card ι)⁻¹ * ∑ j, X j` of a finitely indexed family `X : ι → R`. -/
noncomputable def meanVal {ι R : Type*} [Fintype ι] [DivisionSemiring R] (X : ι → R) : R :=
  (Fintype.card ι : R)⁻¹ * ∑ j : ι, X j

/-- Definitional formula for `meanVal`. -/
theorem meanVal_def {ι R : Type*} [Fintype ι] [DivisionSemiring R] (X : ι → R) :
    meanVal X = (Fintype.card ι : R)⁻¹ * ∑ j : ι, X j := by rfl

/-- The arithmetic mean of the zero function is zero. -/
@[simp]
theorem meanVal_zero {ι R : Type*} [Fintype ι] [DivisionSemiring R] :
    meanVal (0 : ι → R) = 0 := by
  simp [meanVal]

/-- The arithmetic mean of a constant family equals that constant whenever `(card ι : R) ≠ 0`. -/
theorem meanVal_const_of_ne_zero {ι R : Type*} [Fintype ι] [DivisionSemiring R]
    (hcard : (Fintype.card ι : R) ≠ 0) (c : R) :
    meanVal (fun _ : ι ↦ c) = c := by
  rw [meanVal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard]

/-- The arithmetic mean of a constant family on a nonempty finite index type over a
characteristic-zero division semiring equals that constant. -/
@[simp]
theorem meanVal_const {ι R : Type*} [Fintype ι] [Nonempty ι] [DivisionSemiring R] [CharZero R]
    (c : R) : meanVal (fun _ : ι ↦ c) = c :=
  meanVal_const_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) c

/-- The arithmetic mean of the all-ones function is `1`. -/
@[simp]
theorem meanVal_one {ι R : Type*} [Fintype ι] [Nonempty ι] [DivisionSemiring R] [CharZero R] :
    meanVal (1 : ι → R) = 1 :=
  meanVal_const 1

/-- The arithmetic mean of `c • 1` equals `c` whenever `(Fintype.card ι : R) ≠ 0`. -/
theorem meanVal_smul_one_of_ne_zero {ι R : Type*} [Fintype ι] [DivisionSemiring R]
    (hcard : (Fintype.card ι : R) ≠ 0) (c : R) :
    meanVal (c • (1 : ι → R)) = c := by
  have h : c • (1 : ι → R) = fun _ ↦ c := by
    ext i
    simp
  rw [h, meanVal_const_of_ne_zero hcard]

/-- The arithmetic mean of `c • 1` equals `c`. -/
theorem meanVal_smul_one {ι R : Type*} [Fintype ι] [Nonempty ι] [DivisionSemiring R] [CharZero R]
    (c : R) : meanVal (c • (1 : ι → R)) = c :=
  meanVal_smul_one_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) c

/-- Additivity of the finite arithmetic mean. -/
theorem meanVal_add {ι R : Type*} [Fintype ι] [DivisionSemiring R] (X Y : ι → R) :
    meanVal (X + Y) = meanVal X + meanVal Y := by
  simp [meanVal, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of the finite arithmetic mean over a division ring. -/
theorem meanVal_sub {ι R : Type*} [Fintype ι] [DivisionRing R] (X Y : ι → R) :
    meanVal (X - Y) = meanVal X - meanVal Y := by
  simp [meanVal, Finset.sum_sub_distrib, mul_sub]

/-- Compatibility of the finite arithmetic mean with negation over a division ring. -/
theorem meanVal_neg {ι R : Type*} [Fintype ι] [DivisionRing R] (X : ι → R) :
    meanVal (-X) = -meanVal X := by
  simp [meanVal, Finset.sum_neg_distrib]

/-- Scalar homogeneity of the finite arithmetic mean over a semifield. -/
theorem meanVal_smul {ι R : Type*} [Fintype ι] [Semifield R] (c : R) (X : ι → R) :
    meanVal (c • X) = c * meanVal X := by
  simp [meanVal, ← Finset.mul_sum, mul_left_comm]

/-- Bundled `R`-linear map form of the finite arithmetic mean `meanVal`. -/
noncomputable def meanValLinearMap (ι R : Type*) [Fintype ι] [Semifield R] :
    (ι → R) →ₗ[R] R where
  toFun := meanVal
  map_add' := meanVal_add
  map_smul' c X := by simp [meanVal_smul]

/-- Underlying function of `meanValLinearMap`. -/
theorem meanValLinearMap_def (ι R : Type*) [Fintype ι] [Semifield R] :
    (meanValLinearMap ι R : (ι → R) → R) = meanVal := by rfl

/-- Evaluation of `meanValLinearMap` on a vector `X`. -/
@[simp, grind =]
theorem meanValLinearMap_apply {ι R : Type*} [Fintype ι] [Semifield R] (X : ι → R) :
    meanValLinearMap ι R X = meanVal X := by rfl

/-! ### Trivial idempotent projectors and the uniform mean-field projector -/

/-- A square matrix `Ω` over a field `K` is a *trivial projector* if it is idempotent and has
full rank equal to `Fintype.card ι`. -/
def IsTrivialProjector {ι K : Type*} [Fintype ι] [Field K] (Ω : Matrix ι ι K) : Prop :=
  IsIdempotentElem Ω ∧ Ω.rank = Fintype.card ι

/-- Definitional characterization of `IsTrivialProjector`. -/
theorem isTrivialProjector_def {ι K : Type*} [Fintype ι] [Field K] (Ω : Matrix ι ι K) :
    IsTrivialProjector Ω ↔ IsIdempotentElem Ω ∧ Ω.rank = Fintype.card ι := by rfl

/-- A matrix is a trivial projector if and only if it is idempotent and its column space is the
entire space `ι → K`. -/
theorem isTrivialProjector_iff_range_eq_top {ι K : Type*} [Fintype ι] [Field K]
    (Ω : Matrix ι ι K) :
    IsTrivialProjector Ω ↔ IsIdempotentElem Ω ∧ LinearMap.range Ω.mulVecLin = ⊤ := by
  rw [IsTrivialProjector, Matrix.rank]
  refine and_congr_right fun _ ↦ ?_
  have hfin : Module.finrank K (ι → K) = Fintype.card ι := Module.finrank_fintype_fun_eq_card K
  constructor
  · intro hr
    exact Submodule.eq_top_of_finrank_eq (hr.trans hfin.symm)
  · intro htop
    rw [htop, finrank_top, hfin]

/-- The identity matrix is the unique full-rank idempotent matrix. -/
theorem isTrivialProjector_iff_eq_one {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (Ω : Matrix ι ι K) : IsTrivialProjector Ω ↔ Ω = 1 := by
  rw [isTrivialProjector_iff_range_eq_top]
  constructor
  · rintro ⟨hΩ, htop⟩
    ext i j
    have hj : (Pi.single j 1 : ι → K) ∈ LinearMap.range Ω.mulVecLin := by
      rw [htop]
      trivial
    rcases hj with ⟨v, hv⟩
    have hv_eq : Ω *ᵥ v = Pi.single j 1 := hv
    have hv' : Ω *ᵥ (Pi.single j 1) = Pi.single j 1 := by
      calc Ω *ᵥ (Pi.single j 1)
          = Ω *ᵥ (Ω *ᵥ v) := by rw [hv_eq]
        _ = (Ω * Ω) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = Ω *ᵥ v := by rw [hΩ.eq]
        _ = Pi.single j 1 := hv_eq
    have hij := congr_fun hv' i
    simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm] using hij
  · rintro rfl
    refine ⟨IsIdempotentElem.one, ?_⟩
    rw [Matrix.mulVecLin_one, LinearMap.range_id]

/-- An idempotent matrix over a field whose rank equals `Fintype.card ι` is the identity. -/
theorem eq_one_of_isIdempotentElem_of_rank_eq_card {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] {Ω : Matrix ι ι K} (hΩ : IsIdempotentElem Ω)
    (hrank : Ω.rank = Fintype.card ι) : Ω = 1 :=
  (isTrivialProjector_iff_eq_one Ω).mp ⟨hΩ, hrank⟩

/-- The *uniform mean-field projector* on `ι` over `R`, whose entries are all equal to
`(Fintype.card ι : R)⁻¹`. -/
noncomputable def uniformMeanFieldProj (ι R : Type*) [Fintype ι] [DivisionSemiring R] :
    Matrix ι ι R :=
  Matrix.of fun _ _ ↦ (Fintype.card ι : R)⁻¹

/-- Definitional formula for `uniformMeanFieldProj`. -/
theorem uniformMeanFieldProj_def (ι R : Type*) [Fintype ι] [DivisionSemiring R] :
    uniformMeanFieldProj ι R = Matrix.of fun _ _ ↦ (Fintype.card ι : R)⁻¹ := by rfl

/-- Entrywise evaluation of `uniformMeanFieldProj`. -/
@[simp, grind =]
theorem uniformMeanFieldProj_apply {ι R : Type*} [Fintype ι] [DivisionSemiring R] (i j : ι) :
    uniformMeanFieldProj ι R i j = (Fintype.card ι : R)⁻¹ := by rfl

/-- The uniform mean-field projector is symmetric. -/
theorem isSymm_uniformMeanFieldProj (ι R : Type*) [Fintype ι] [DivisionSemiring R] :
    (uniformMeanFieldProj ι R).IsSymm := by
  ext i j
  simp

/-- The transpose of `uniformMeanFieldProj` equals itself. -/
@[simp]
theorem transpose_uniformMeanFieldProj (ι R : Type*) [Fintype ι] [DivisionSemiring R] :
    (uniformMeanFieldProj ι R)ᵀ = uniformMeanFieldProj ι R :=
  isSymm_uniformMeanFieldProj ι R

/-- Whenever `(Fintype.card ι : R) ≠ 0`, the uniform mean-field projector is idempotent. -/
theorem isIdempotentElem_uniformMeanFieldProj_of_ne_zero {ι R : Type*} [Fintype ι]
    [DivisionSemiring R] (hcard : (Fintype.card ι : R) ≠ 0) :
    IsIdempotentElem (uniformMeanFieldProj ι R) := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [uniformMeanFieldProj_apply]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hcard, one_mul]

/-- On a nonempty finite index type over a characteristic-zero division semiring, the uniform
mean-field projector is idempotent. -/
theorem isIdempotentElem_uniformMeanFieldProj (ι R : Type*) [Fintype ι] [Nonempty ι]
    [DivisionSemiring R] [CharZero R] :
    IsIdempotentElem (uniformMeanFieldProj ι R) :=
  isIdempotentElem_uniformMeanFieldProj_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Multiplying `uniformMeanFieldProj` by itself yields itself. -/
@[simp]
theorem uniformMeanFieldProj_mul_self (ι R : Type*) [Fintype ι] [Nonempty ι]
    [DivisionSemiring R] [CharZero R] :
    uniformMeanFieldProj ι R * uniformMeanFieldProj ι R = uniformMeanFieldProj ι R :=
  (isIdempotentElem_uniformMeanFieldProj ι R).eq

/-- Whenever `(Fintype.card ι : R) ≠ 0`, positive powers of the uniform mean-field projector
coincide with itself. -/
theorem uniformMeanFieldProj_pow_succ_of_ne_zero {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [DivisionSemiring R] (hcard : (Fintype.card ι : R) ≠ 0) (k : ℕ) :
    uniformMeanFieldProj ι R ^ (k + 1) = uniformMeanFieldProj ι R :=
  (isIdempotentElem_uniformMeanFieldProj_of_ne_zero hcard).pow_succ_eq k

/-- Positive powers of the uniform mean-field projector coincide with itself. -/
theorem uniformMeanFieldProj_pow_succ (ι R : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [DivisionSemiring R] [CharZero R] (k : ℕ) :
    uniformMeanFieldProj ι R ^ (k + 1) = uniformMeanFieldProj ι R :=
  uniformMeanFieldProj_pow_succ_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) k

/-- The uniform mean-field projector maps any vector `X` to the constant vector `meanVal X • 1`.
-/
@[simp, grind =]
theorem uniformMeanFieldProj_mulVec {ι R : Type*} [Fintype ι] [DivisionSemiring R] (X : ι → R) :
    uniformMeanFieldProj ι R *ᵥ X = meanVal X • (1 : ι → R) := by
  ext i
  simp [Matrix.mulVec, dotProduct, meanVal, Finset.mul_sum]

/-- Whenever `(Fintype.card ι : R) ≠ 0`, the all-ones vector is fixed by the uniform mean-field
projector. -/
theorem uniformMeanFieldProj_mulVec_one_of_ne_zero {ι R : Type*} [Fintype ι] [DivisionSemiring R]
    (hcard : (Fintype.card ι : R) ≠ 0) :
    uniformMeanFieldProj ι R *ᵥ (1 : ι → R) = 1 := by
  rw [uniformMeanFieldProj_mulVec]
  have h1 : meanVal (1 : ι → R) = 1 := meanVal_const_of_ne_zero hcard 1
  rw [h1, one_smul]

/-- The all-ones vector is fixed by the uniform mean-field projector. -/
theorem uniformMeanFieldProj_mulVec_one (ι R : Type*) [Fintype ι] [Nonempty ι]
    [DivisionSemiring R] [CharZero R] :
    uniformMeanFieldProj ι R *ᵥ (1 : ι → R) = 1 :=
  uniformMeanFieldProj_mulVec_one_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The complementary projector `1 - uniformMeanFieldProj ι R` annihilates the all-ones vector.
-/
@[simp]
theorem one_sub_uniformMeanFieldProj_mulVec_one (ι R : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [DivisionRing R] [CharZero R] :
    (1 - uniformMeanFieldProj ι R) *ᵥ (1 : ι → R) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, uniformMeanFieldProj_mulVec_one, sub_self]

/-- Action of the complementary projector `1 - uniformMeanFieldProj ι R` on any vector `X`. -/
theorem one_sub_uniformMeanFieldProj_mulVec {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [DivisionRing R] (X : ι → R) :
    (1 - uniformMeanFieldProj ι R) *ᵥ X = X - meanVal X • (1 : ι → R) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, uniformMeanFieldProj_mulVec]

/-- Whenever `(Fintype.card ι : R) ≠ 0`, applying the uniform mean-field projector preserves the
arithmetic mean. -/
theorem meanVal_uniformMeanFieldProj_mulVec_of_ne_zero {ι R : Type*} [Fintype ι]
    [DivisionSemiring R] (hcard : (Fintype.card ι : R) ≠ 0) (X : ι → R) :
    meanVal (uniformMeanFieldProj ι R *ᵥ X) = meanVal X := by
  rw [uniformMeanFieldProj_mulVec, meanVal_smul_one_of_ne_zero hcard]

/-- Applying the uniform mean-field projector preserves the arithmetic mean. -/
theorem meanVal_uniformMeanFieldProj_mulVec {ι R : Type*} [Fintype ι] [Nonempty ι]
    [DivisionSemiring R] [CharZero R] (X : ι → R) :
    meanVal (uniformMeanFieldProj ι R *ᵥ X) = meanVal X :=
  meanVal_uniformMeanFieldProj_mulVec_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) X

/-- Entrywise formula for multiplying the uniform mean-field projector on the right by a
diagonal matrix. -/
theorem uniformMeanFieldProj_mul_diagonal_apply {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [DivisionSemiring R] (X : ι → R) (i j : ι) :
    (uniformMeanFieldProj ι R * Matrix.diagonal X) i j = (Fintype.card ι : R)⁻¹ * X j := by
  rw [Matrix.mul_diagonal, uniformMeanFieldProj_apply]

/-- Sandwich identity `Ω₁ * diag(X) * Ω₁ = meanVal X • Ω₁` for the uniform mean-field
projector. -/
theorem uniformMeanFieldProj_mul_diagonal_mul_self {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semifield R] (X : ι → R) :
    uniformMeanFieldProj ι R * Matrix.diagonal X * uniformMeanFieldProj ι R =
      meanVal X • uniformMeanFieldProj ι R := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, uniformMeanFieldProj_apply, meanVal_def]
  simp_rw [uniformMeanFieldProj_mul_diagonal_apply, uniformMeanFieldProj_apply]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Power-collapse identity `(Ω₁ * diag(X))^{k+1} = meanVal X ^ k • (Ω₁ * diag(X))`. -/
theorem pow_succ_uniformMeanFieldProj_mul_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semifield R] (X : ι → R) (k : ℕ) :
    (uniformMeanFieldProj ι R * Matrix.diagonal X) ^ (k + 1) =
      meanVal X ^ k • (uniformMeanFieldProj ι R * Matrix.diagonal X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (uniformMeanFieldProj ι R * Matrix.diagonal X) ^ (k + 2)
        = (uniformMeanFieldProj ι R * Matrix.diagonal X) ^ (k + 1) *
            (uniformMeanFieldProj ι R * Matrix.diagonal X) := pow_succ _ (k + 1)
      _ = meanVal X ^ k •
            ((uniformMeanFieldProj ι R * Matrix.diagonal X * uniformMeanFieldProj ι R) *
              Matrix.diagonal X) := by
          rw [ih, smul_mul_assoc]
          congr 1
          simp only [Matrix.mul_assoc]
      _ = meanVal X ^ (k + 1) • (uniformMeanFieldProj ι R * Matrix.diagonal X) := by
          rw [uniformMeanFieldProj_mul_diagonal_mul_self, smul_mul_assoc, smul_smul, pow_succ]

/-- Action of `(Ω₁ * diag(X))^k` on the all-ones vector equals `meanVal X ^ k • 1`. -/
theorem pow_uniformMeanFieldProj_mul_diagonal_mulVec_one {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semifield R] (X : ι → R) (k : ℕ) :
    ((uniformMeanFieldProj ι R * Matrix.diagonal X) ^ k) *ᵥ (1 : ι → R) =
      meanVal X ^ k • (1 : ι → R) := by
  cases k with
  | zero => simp
  | succ k =>
    have hdiag : Matrix.diagonal X *ᵥ (1 : ι → R) = X := by
      ext i
      simp [Matrix.mulVec_diagonal]
    rw [pow_succ_uniformMeanFieldProj_mul_diagonal, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      hdiag, uniformMeanFieldProj_mulVec, smul_smul, pow_succ]

/-- Whenever `ι` is nonempty and `(Fintype.card ι : K) ≠ 0`, the uniform mean-field projector
has rank `1`. -/
theorem rank_uniformMeanFieldProj_of_ne_zero {ι K : Type*} [Fintype ι] [Nonempty ι] [Field K]
    (hcard : (Fintype.card ι : K) ≠ 0) :
    (uniformMeanFieldProj ι K).rank = 1 := by
  rw [Matrix.rank]
  have hrange : LinearMap.range (uniformMeanFieldProj ι K).mulVecLin =
      Submodule.span K {(1 : ι → K)} := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨X, rfl⟩
      change uniformMeanFieldProj ι K *ᵥ X ∈ Submodule.span K {(1 : ι → K)}
      rw [uniformMeanFieldProj_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨(1 : ι → K), uniformMeanFieldProj_mulVec_one_of_ne_zero hcard⟩
  rw [hrange]
  have hone_ne : (1 : ι → K) ≠ 0 := by
    intro h
    have h0 := congr_fun h (Classical.arbitrary ι)
    simp at h0
  exact finrank_span_singleton hone_ne

/-- On a nonempty finite index type over a characteristic-zero field, the uniform mean-field
projector has rank `1`. -/
theorem rank_uniformMeanFieldProj (ι K : Type*) [Fintype ι] [Nonempty ι] [Field K] [CharZero K] :
    (uniformMeanFieldProj ι K).rank = 1 :=
  rank_uniformMeanFieldProj_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- For `Fintype.card ι ≥ 2` over a characteristic-zero field, the uniform mean-field projector
is not a trivial projector. -/
theorem not_isTrivialProjector_uniformMeanFieldProj {ι K : Type*} [Fintype ι]
    [Field K] [CharZero K] (hcard : 2 ≤ Fintype.card ι) :
    ¬ IsTrivialProjector (uniformMeanFieldProj ι K) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  intro h
  have hr := h.2
  rw [rank_uniformMeanFieldProj] at hr
  omega

/-! ### Variable orderings and ordered matrix monomials -/

/-- A *variable ordering* on `m` variables over `R` is a family of weights indexed by the
symmetric group `Equiv.Perm (Fin m)` summing to `1`. -/
@[ext]
structure VariableOrdering (m : ℕ) (R : Type*) [AddCommMonoid R] [One R] where
  /-- Weight assigned to each permutation `σ ∈ Equiv.Perm (Fin m)`. -/
  weights : Equiv.Perm (Fin m) → R
  /-- Normalization condition `∑ σ, weights σ = 1`. -/
  sum_weights : ∑ σ : Equiv.Perm (Fin m), weights σ = 1

/-- Ordered matrix product `(Ω * diag(X_{σ(0)}))^{α_{σ(0)}} ⋯ (Ω * diag(X_{σ(m-1)}))^{α_{σ(m-1)}}`
associated with a single permutation `σ`. -/
def matrixFactorProduct {m : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (Ω : Matrix ι ι R) (X : Fin m → ι → R) (α : Fin m → ℕ)
    (σ : Equiv.Perm (Fin m)) : Matrix ι ι R :=
  (List.ofFn fun r : Fin m ↦ (Ω * Matrix.diagonal (X (σ r))) ^ α (σ r)).prod

/-- Definitional formula for `matrixFactorProduct`. -/
theorem matrixFactorProduct_def {m : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (Ω : Matrix ι ι R) (X : Fin m → ι → R) (α : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    matrixFactorProduct Ω X α σ =
      (List.ofFn fun r : Fin m ↦ (Ω * Matrix.diagonal (X (σ r))) ^ α (σ r)).prod := by rfl

/-- When all exponents are zero, every ordered matrix factor product equals the identity. -/
@[simp]
theorem matrixFactorProduct_zero_exp {m : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] (Ω : Matrix ι ι R) (X : Fin m → ι → R) (σ : Equiv.Perm (Fin m)) :
    matrixFactorProduct Ω X (fun _ ↦ 0) σ = 1 := by
  simp [matrixFactorProduct]

/-- Permutation-weighted ordered matrix monomial `∑ σ, S.weights σ • matrixFactorProduct Ω X α σ`.
-/
def orderedMatrixMonomial {m : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (S : VariableOrdering m R) (Ω : Matrix ι ι R) (X : Fin m → ι → R)
    (α : Fin m → ℕ) : Matrix ι ι R :=
  ∑ σ : Equiv.Perm (Fin m), S.weights σ • matrixFactorProduct Ω X α σ

/-- Definitional formula for `orderedMatrixMonomial`. -/
theorem orderedMatrixMonomial_def {m : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (S : VariableOrdering m R) (Ω : Matrix ι ι R) (X : Fin m → ι → R) (α : Fin m → ℕ) :
    orderedMatrixMonomial S Ω X α =
      ∑ σ : Equiv.Perm (Fin m), S.weights σ • matrixFactorProduct Ω X α σ := by rfl

/-- When all exponents are zero, every ordered matrix monomial equals the identity. -/
@[simp]
theorem orderedMatrixMonomial_zero_exp {m : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] (S : VariableOrdering m R) (Ω : Matrix ι ι R) (X : Fin m → ι → R) :
    orderedMatrixMonomial S Ω X (fun _ ↦ 0) = 1 := by
  simp [orderedMatrixMonomial, ← Finset.sum_smul, S.sum_weights]

/-- The *standard ordering* assigns weight `1` to the identity permutation and `0` to all other
permutations. -/
def standardOrdering (m : ℕ) (R : Type*) [Semiring R] : VariableOrdering m R where
  weights σ := if σ = 1 then 1 else 0
  sum_weights := by simp

/-- Weight assigned by `standardOrdering` to a permutation `σ`. -/
@[simp, grind =]
theorem standardOrdering_weights {m : ℕ} {R : Type*} [Semiring R] (σ : Equiv.Perm (Fin m)) :
    (standardOrdering m R).weights σ = if σ = 1 then 1 else 0 := by rfl

/-- Under the standard ordering, the ordered matrix monomial reduces to the unpermuted factor
product. -/
@[simp]
theorem orderedMatrixMonomial_standardOrdering {m : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] (Ω : Matrix ι ι R) (X : Fin m → ι → R) (α : Fin m → ℕ) :
    orderedMatrixMonomial (standardOrdering m R) Ω X α =
      (List.ofFn fun r : Fin m ↦ (Ω * Matrix.diagonal (X r)) ^ α r).prod := by
  simp [orderedMatrixMonomial, standardOrdering, matrixFactorProduct]

/-- Normalization `(m!)⁻¹ * |S_m| = 1` for the balanced ordering weights. -/
theorem sum_balanced_weights (m : ℕ) (R : Type*) [DivisionSemiring R] [CharZero R] :
    ∑ _σ : Equiv.Perm (Fin m), ((m.factorial : R))⁻¹ = 1 := by
  have hfac : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hfac]

/-- The *balanced ordering* assigns uniform weight `(m!)⁻¹` to every permutation in
`Equiv.Perm (Fin m)`. -/
noncomputable def balancedOrdering (m : ℕ) (R : Type*) [DivisionSemiring R] [CharZero R] :
    VariableOrdering m R where
  weights _ := ((m.factorial : R))⁻¹
  sum_weights := sum_balanced_weights m R

/-- Weight assigned by `balancedOrdering` to a permutation `σ`. -/
@[simp, grind =]
theorem balancedOrdering_weights {m : ℕ} {R : Type*} [DivisionSemiring R] [CharZero R]
    (σ : Equiv.Perm (Fin m)) :
    (balancedOrdering m R).weights σ = ((m.factorial : R))⁻¹ := by rfl

/-- Explicit sum formula for an ordered matrix monomial under the balanced ordering. -/
theorem orderedMatrixMonomial_balancedOrdering {m : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [DivisionSemiring R] [CharZero R] (Ω : Matrix ι ι R) (X : Fin m → ι → R) (α : Fin m → ℕ) :
    orderedMatrixMonomial (balancedOrdering m R) Ω X α =
      ((m.factorial : R))⁻¹ •
        ∑ σ : Equiv.Perm (Fin m), matrixFactorProduct Ω X α σ := by
  simp [orderedMatrixMonomial, Finset.smul_sum]

/-- Any permutation-invariant evaluation `M` satisfies `∑ σ, S.weights σ • M (a ∘ σ) = M a` for
every variable ordering `S`. -/
theorem sum_weights_perm_invariant {R α_val V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] {m : ℕ} (S : VariableOrdering m R) (M : (Fin m → α_val) → V)
    (a : Fin m → α_val) (hM : ∀ σ : Equiv.Perm (Fin m), M (a ∘ σ) = M a) :
    ∑ σ : Equiv.Perm (Fin m), S.weights σ • M (a ∘ σ) = M a := by
  simp_rw [hM, ← Finset.sum_smul, S.sum_weights, one_smul]

private lemma sum_perm_fin_two {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2) → M) :
    ∑ σ : Equiv.Perm (Fin 2), f σ = f 1 + f (Equiv.swap 0 1) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [huniv, Finset.sum_pair hne]

/-- Two-variable ordering with weights `a` on the identity permutation and `b` on the swap,
where `a + b = 1`. -/
def twoVarOrdering {R : Type*} [AddCommMonoid R] [One R] (a b : R) (hab : a + b = 1) :
    VariableOrdering 2 R where
  weights σ := if σ = 1 then a else b
  sum_weights := by
    have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
    rw [sum_perm_fin_two]
    simpa [hne] using hab

/-- Weight assigned by `twoVarOrdering` to a permutation `σ`. -/
@[simp, grind =]
theorem twoVarOrdering_weights {R : Type*} [AddCommMonoid R] [One R] (a b : R) (hab : a + b = 1)
    (σ : Equiv.Perm (Fin 2)) :
    (twoVarOrdering a b hab).weights σ = if σ = 1 then a else b := by rfl

/-- Explicit two-variable expansion of an ordered matrix monomial under `twoVarOrdering`. -/
theorem orderedMatrixMonomial_twoVarOrdering {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] (a b : R) (hab : a + b = 1) (Ω : Matrix ι ι R) (X : Fin 2 → ι → R)
    (α : Fin 2 → ℕ) :
    orderedMatrixMonomial (twoVarOrdering a b hab) Ω X α =
      a • ((Ω * Matrix.diagonal (X 0)) ^ α 0 * (Ω * Matrix.diagonal (X 1)) ^ α 1) +
        b • ((Ω * Matrix.diagonal (X 1)) ^ α 1 * (Ω * Matrix.diagonal (X 0)) ^ α 0) := by
  have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
  rw [orderedMatrixMonomial_def, sum_perm_fin_two]
  simp [twoVarOrdering, hne, matrixFactorProduct, List.ofFn_succ]

private lemma list_prod_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    {α : Type*} (l : List α) (f : α → ι → R) :
    (l.map fun r ↦ Matrix.diagonal (f r)).prod =
      Matrix.diagonal (fun s ↦ (l.map fun r ↦ f r s).prod) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
    rfl

/-- For the identity matrix `Ω = 1` over a commutative semiring, every ordered matrix monomial
collapses to the diagonal product `diag(s ↦ ∏ r, X r s ^ α r)` independently of `S`. -/
theorem orderedMatrixMonomial_one {m : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (S : VariableOrdering m R) (X : Fin m → ι → R) (α : Fin m → ℕ) :
    orderedMatrixMonomial S 1 X α = Matrix.diagonal (fun s ↦ ∏ r : Fin m, X r s ^ α r) := by
  have hfac : ∀ σ : Equiv.Perm (Fin m),
      matrixFactorProduct 1 X α σ = Matrix.diagonal (fun s ↦ ∏ r : Fin m, X r s ^ α r) := by
    intro σ
    rw [matrixFactorProduct]
    have hmap : (List.ofFn fun r : Fin m ↦ ((1 : Matrix ι ι R) *
          Matrix.diagonal (X (σ r))) ^ α (σ r)) =
        (List.finRange m).map (fun r ↦ Matrix.diagonal (fun s ↦ X (σ r) s ^ α (σ r))) := by
      rw [List.ofFn_eq_map]
      refine List.map_congr_left fun r _ ↦ ?_
      rw [one_mul, Matrix.diagonal_pow]
      rfl
    rw [hmap, list_prod_diagonal]
    congr 1
    ext s
    have hfn : List.map (fun r : Fin m ↦ X (σ r) s ^ α (σ r)) (List.finRange m) =
        List.ofFn (fun r : Fin m ↦ X (σ r) s ^ α (σ r)) := (List.ofFn_eq_map).symm
    rw [hfn, List.prod_ofFn]
    exact Equiv.prod_comp σ (fun r ↦ X r s ^ α r)
  simp_rw [orderedMatrixMonomial, hfac, ← Finset.sum_smul, S.sum_weights, one_smul]

private lemma list_prod_eq_single_of_forall_ne_one {M : Type*} [Monoid M] {α : Type*}
    (l : List α) (hl : l.Nodup) (r₀ : α) (hr₀ : r₀ ∈ l) (f : α → M)
    (hf : ∀ r, r ≠ r₀ → f r = 1) : (l.map f).prod = f r₀ := by
  induction l with
  | nil => cases hr₀
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hr₀ with rfl | hmem
    · have htl : (tl.map f).prod = 1 := List.prod_eq_one fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        exact hf r fun h ↦ hl.1 (h ▸ hr)
      rw [htl, mul_one]
    · rw [hf a (fun h ↦ hl.1 (h ▸ hmem)), one_mul, ih hl.2 hmem]

/-- When `m ≠ 0`, every ordered matrix monomial collapses to the diagonal product for all `X` and
`α` if and only if `Ω = 1`. -/
theorem orderedMatrixMonomial_eq_diagonal_iff_eq_one {m : ℕ} [NeZero m] {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommSemiring R] (S : VariableOrdering m R) (Ω : Matrix ι ι R) :
    (∀ (X : Fin m → ι → R) (α : Fin m → ℕ),
      orderedMatrixMonomial S Ω X α = Matrix.diagonal (fun s ↦ ∏ r : Fin m, X r s ^ α r)) ↔
      Ω = 1 := by
  refine ⟨fun h ↦ ?_, fun h X α ↦ h ▸ orderedMatrixMonomial_one S X α⟩
  let r₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have hspec := h (fun _ ↦ (1 : ι → R)) (Pi.single r₀ 1)
  have hfac : ∀ σ : Equiv.Perm (Fin m),
      matrixFactorProduct Ω (fun _ ↦ (1 : ι → R)) (Pi.single r₀ 1) σ = Ω := fun σ ↦ by
    rw [matrixFactorProduct_def, List.ofFn_eq_map]
    have hmem : σ.symm r₀ ∈ List.finRange m := List.mem_finRange _
    rw [list_prod_eq_single_of_forall_ne_one (List.finRange m) (List.nodup_finRange m)
      (σ.symm r₀) hmem _ fun r hr ↦ by
        have hne : σ r ≠ r₀ := fun heq ↦ hr (σ.symm_apply_apply r ▸ heq ▸ rfl)
        simp [Pi.single_eq_of_ne hne]]
    simp
  rw [orderedMatrixMonomial_def] at hspec
  simp_rw [hfac, ← Finset.sum_smul, S.sum_weights, one_smul, Pi.one_apply, one_pow,
    Finset.prod_const_one] at hspec
  simpa using hspec

private lemma list_prod_uniformMeanFieldProj_mulVec_one {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semifield R] {β : Type*} (l : List β) (X : β → ι → R) (α : β → ℕ) :
    (l.map fun r ↦ (uniformMeanFieldProj ι R * Matrix.diagonal (X r)) ^ α r).prod *ᵥ
        (1 : ι → R) =
      (l.map fun r ↦ meanVal (X r) ^ α r).prod • (1 : ι → R) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul, pow_uniformMeanFieldProj_mul_diagonal_mulVec_one, smul_smul, mul_comm]

/-- Under the uniform mean-field projector, every single-permutation factor product acts on the
all-ones vector as scalar multiplication by `∏ r, meanVal (X r) ^ α r`, independently of `σ`. -/
theorem matrixFactorProduct_uniformMeanFieldProj_mulVec_one {m : ℕ} {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [Semifield R] (X : Fin m → ι → R) (α : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    matrixFactorProduct (uniformMeanFieldProj ι R) X α σ *ᵥ (1 : ι → R) =
      (∏ r : Fin m, meanVal (X r) ^ α r) • (1 : ι → R) := by
  rw [matrixFactorProduct_def, List.ofFn_eq_map]
  have h := list_prod_uniformMeanFieldProj_mulVec_one (List.finRange m) (fun r ↦ X (σ r))
    (fun r ↦ α (σ r))
  rw [h]
  congr 1
  have hfn : (List.finRange m).map (fun r : Fin m ↦ meanVal (X (σ r)) ^ α (σ r)) =
      List.ofFn (fun r : Fin m ↦ meanVal (X (σ r)) ^ α (σ r)) := (List.ofFn_eq_map).symm
  rw [hfn, List.prod_ofFn]
  exact Equiv.prod_comp σ (fun r ↦ meanVal (X r) ^ α r)

/-- Under the uniform mean-field projector, every ordered matrix monomial acts on the all-ones
vector as scalar multiplication by `∏ r, meanVal (X r) ^ α r`. -/
theorem orderedMatrixMonomial_uniformMeanFieldProj_mulVec_one {m : ℕ} {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [Semifield R] (S : VariableOrdering m R) (X : Fin m → ι → R) (α : Fin m → ℕ) :
    orderedMatrixMonomial S (uniformMeanFieldProj ι R) X α *ᵥ (1 : ι → R) =
      (∏ r : Fin m, meanVal (X r) ^ α r) • (1 : ι → R) := by
  rw [orderedMatrixMonomial_def, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, matrixFactorProduct_uniformMeanFieldProj_mulVec_one,
    ← Finset.sum_smul, S.sum_weights, one_smul]

/-- Under the uniform mean-field projector, the action of an ordered matrix monomial on the
all-ones vector is independent of the choice of variable ordering. -/
theorem orderedMatrixMonomial_uniformMeanFieldProj_mulVec_one_invariant {m : ℕ} {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [Semifield R] (S₁ S₂ : VariableOrdering m R) (X : Fin m → ι → R)
    (α : Fin m → ℕ) :
    orderedMatrixMonomial S₁ (uniformMeanFieldProj ι R) X α *ᵥ (1 : ι → R) =
      orderedMatrixMonomial S₂ (uniformMeanFieldProj ι R) X α *ᵥ (1 : ι → R) := by
  rw [orderedMatrixMonomial_uniformMeanFieldProj_mulVec_one,
    orderedMatrixMonomial_uniformMeanFieldProj_mulVec_one]

/-- Non-degeneracy witness: even though the action on `1` is ordering-independent under the
uniform mean-field projector, the matrix operators themselves depend nontrivially on the
variable ordering for `m = 2` and `ι = Fin 2` over `ℝ`. -/
theorem exists_orderedMatrixMonomial_ne_of_uniformMeanFieldProj :
    ∃ (X : Fin 2 → Fin 2 → ℝ) (α : Fin 2 → ℕ),
      orderedMatrixMonomial (standardOrdering 2 ℝ) (uniformMeanFieldProj (Fin 2) ℝ) X α ≠
        orderedMatrixMonomial (balancedOrdering 2 ℝ) (uniformMeanFieldProj (Fin 2) ℝ) X α := by
  let X : Fin 2 → Fin 2 → ℝ := fun r i ↦ if r = i then 1 else 0
  let α : Fin 2 → ℕ := fun _ ↦ 1
  refine ⟨X, α, fun heq ↦ ?_⟩
  have h00 := congr_fun (congr_fun heq 0) 0
  rw [orderedMatrixMonomial_standardOrdering, orderedMatrixMonomial_balancedOrdering,
    sum_perm_fin_two] at h00
  simp only [matrixFactorProduct_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, pow_one, Equiv.Perm.one_apply, Equiv.swap_apply_left,
    Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.diagonal_apply, uniformMeanFieldProj_apply, Fintype.card_fin,
    Nat.cast_ofNat, Nat.factorial_two, smul_eq_mul, X, α] at h00
  norm_num at h00

end PaperLib.Dynamics
