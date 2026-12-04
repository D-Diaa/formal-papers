/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.HankelSingularValues.Quadrature
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Finite Hankel Lifting Space and Uniform Anti-Diagonal Projection

This module develops the finite-dimensional Hankel lifting operator, the structural subspace of
rectangular Hankel matrices, and the uniform anti-diagonal averaging projector over `[RCLike 𝕜]`,
all proved unconditionally under standard Lean axioms:

1. **Finite Hankel lifting linear map and Hankel subspace** (`Matrix.hankelLiftLin`,
   `Matrix.hankelSubspace`, `Matrix.hankelLiftEquiv`): `hankelLiftLin R q K` embeds `R^(q + K - 1)`
   as `q × K` Hankel matrices via `(i, j) ↦ z (i + j)`, agrees entrywise with `Matrix.hankelOfSeq`,
   is injective whenever `0 < q` and `0 < K`, has range `hankelSubspace R q K` equal to
   `{Z | Z.IsHankelMatrix}` unconditionally for all `q, K : ℕ`, and gives a linear equivalence
   `(Fin (q + K - 1) → R) ≃ₗ[R] hankelSubspace R q K` of `finrank` `q + K - 1` over division rings.
2. **Anti-diagonal index sets, multiplicity, and uniform averaging** (`Matrix.antiDiagIndexSet`,
   `Matrix.antiDiagAvg`, `Matrix.antiDiagAvgLin`): exact cardinality formula
   `(antiDiagIndexSet q K ℓ).card = min (ℓ + 1) (min q (min K (q + K - 1 - ℓ)))` for `0 < q` and
   `0 < K` (nonempty when `ℓ < q + K - 1`), left-inverse property
   `antiDiagAvg (hankelLiftLin 𝕜 q K z) = z`, and Hankel consistency
   `hankelLiftLin 𝕜 q K (antiDiagAvg Z) = Z` for `Z.IsHankelMatrix`.
3. **Frobenius orthogonality, Pythagorean splitting, and least-squares optimality**
   (`Matrix.frobenius_inner_sub_hankelLiftLin_antiDiagAvg`,
   `Matrix.frobenius_norm_sub_hankelLiftLin_sq`, `Matrix.frobenius_norm_sub_antiDiagAvg_le`,
   `Matrix.isLeast_antiDiagAvg_frobenius`, `Matrix.existsUnique_isMin_frobenius_hankelSubspace`,
   `Matrix.hankelFrobeniusSubspace`, `Matrix.starProjection_hankelSubspace_eq`):
   `M - hankelLiftLin 𝕜 q K (antiDiagAvg M)` is Frobenius-orthogonal to `hankelSubspace 𝕜 q K`,
   yielding Pythagorean squared-norm splitting, unique global Frobenius minimization over
   `hankelSubspace 𝕜 q K`, and identification with
   `(hankelFrobeniusSubspace 𝕜 q K).starProjection M`.
4. **Concrete and sharpness witnesses** (`Matrix.exists_antiDiagAvg_fin_two_three`,
   `Matrix.not_injective_hankelLiftLin_zero_left`): explicit `2 × 3` anti-diagonal averaging witness
   and degenerate-dimension counterexample showing `0 < q` and `0 < K` cannot be dropped.

## Main definitions

* `Matrix.hankelLiftLin`, `Matrix.hankelSubspace`, `Matrix.hankelLiftEquiv`: finite Hankel lifting
  linear map `(Fin (q + K - 1) → R) →ₗ[R] Matrix (Fin q) (Fin K) R`, the `R`-submodule of
  `q × K` Hankel matrices, and the induced linear equivalence for `0 < q` and `0 < K`.
* `Matrix.antiDiagIndexSet`, `Matrix.antiDiagAvg`, `Matrix.antiDiagAvgLin`: the `ℓ`-th
  anti-diagonal index set, uniform anti-diagonal averaging operator, and its bundled `𝕜`-linear map
  over `[RCLike 𝕜]`.
* `Matrix.hankelFrobeniusSubspace`,
  `Matrix.Norms.Frobenius.instHasOrthogonalProjectionHankelFrobeniusSubspace`: the
  Frobenius-inner-product Hankel submodule and its scoped orthogonal projection instance.

## Main results

* `Matrix.hankelLiftLin_eq_hankelOfSeq`, `Matrix.isHankelMatrix_hankelLiftLin`,
  `Matrix.hankelLiftLin_injective`, `Matrix.ker_hankelLiftLin_eq_bot`,
  `Matrix.mem_hankelSubspace_iff`, `Matrix.finrank_hankelSubspace`: sequence-Hankel
  identification, injectivity and trivial kernel for positive dimensions, unconditional
  characterization as `{Z | Z.IsHankelMatrix}`, and dimension `q + K - 1` over division rings.
* `Matrix.antiDiagIndexSet_nonempty`, `Matrix.antiDiagIndexSet_card_pos`,
  `Matrix.antiDiagIndexSet_card`, `Matrix.antiDiagAvg_hankelLiftLin`,
  `Matrix.antiDiagAvg_isHankelMatrix`: exact anti-diagonal multiplicity formula, nonemptiness for
  `ℓ < q + K - 1`, left-inverse law, and Hankel consistency.
* `Matrix.frobenius_inner_hankelLiftLin`, `Matrix.frobenius_inner_sub_hankelLiftLin_antiDiagAvg`,
  `Matrix.frobenius_norm_sub_hankelLiftLin_sq`, `Matrix.frobenius_norm_sub_antiDiagAvg_le`,
  `Matrix.frobenius_norm_sub_hankelLiftLin_eq_iff`, `Matrix.isLeast_antiDiagAvg_frobenius`,
  `Matrix.isMin_frobenius_hankelSubspace_iff`,
  `Matrix.existsUnique_isMin_frobenius_hankelSubspace`, `Matrix.starProjection_hankelSubspace_eq`:
  fiberwise Frobenius pairing, residual orthogonality, Pythagorean splitting, unique least-squares
  Frobenius minimization, and identification with `Submodule.starProjection`.
* `Matrix.exists_antiDiagAvg_fin_two_three`, `Matrix.not_injective_hankelLiftLin_zero_left`:
  concrete `2 × 3` averaging witness and degenerate-dimension sharpness counterexample.

## References

* B. Beckermann and A. Townsend, *On the Singular Values of Matrices with Displacement Structure*,
  SIAM J. Matrix Anal. Appl. **38** (2017), no. 4, 1227–1248, DOI `10.1137/16M1096426`.
* J. A. Cadzow, *Signal enhancement—a composite property mapping algorithm*, IEEE Trans. Acoust.,
  Speech, Signal Process. **36** (1988), no. 1, 49–62.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, ISBN `978-1-4214-0794-4`, DOI `10.56021/9781421407944`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI `10.1017/CBO9781139020411`.

## Tags

Hankel matrix, Hankel lifting, anti-diagonal averaging, Frobenius projection, least squares
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Finite Hankel lifting linear map and Hankel subspace -/

section HankelLifting

/-- The finite Hankel lifting linear map `(Fin (q + K - 1) → R) →ₗ[R] Matrix (Fin q) (Fin K) R`
sending a vector `z` of length `q + K - 1` to the `q × K` Hankel matrix with `(i, j)`-entry
`z (i.val + j.val)`. -/
@[expose] def hankelLiftLin (R : Type*) [Semiring R] (q K : ℕ) :
    (Fin (q + K - 1) → R) →ₗ[R] Matrix (Fin q) (Fin K) R where
  toFun z := Matrix.of fun (i : Fin q) (j : Fin K) ↦ z ⟨i.val + j.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `Matrix.hankelLiftLin`. -/
theorem hankelLiftLin_def (R : Type*) [Semiring R] (q K : ℕ) (z : Fin (q + K - 1) → R) :
    hankelLiftLin R q K z =
      Matrix.of fun (i : Fin q) (j : Fin K) ↦ z ⟨i.val + j.val, by omega⟩ :=
  rfl

/-- Entry formula for `Matrix.hankelLiftLin`. -/
@[simp, grind =]
theorem hankelLiftLin_apply (R : Type*) [Semiring R] (q K : ℕ) (z : Fin (q + K - 1) → R)
    (i : Fin q) (j : Fin K) :
    hankelLiftLin R q K z i j = z ⟨i.val + j.val, by omega⟩ :=
  rfl

/-- `Matrix.hankelLiftLin R q K` maps `0` to `0`. -/
@[simp]
theorem hankelLiftLin_zero (R : Type*) [Semiring R] (q K : ℕ) :
    hankelLiftLin R q K 0 = 0 :=
  map_zero _

/-- `Matrix.hankelLiftLin R q K z` agrees entrywise with `Matrix.hankelOfSeq` applied to the
zero-padded sequence extending `z`. -/
theorem hankelLiftLin_eq_hankelOfSeq (R : Type*) [Semiring R] (q K : ℕ)
    (z : Fin (q + K - 1) → R) :
    hankelLiftLin R q K z =
      hankelOfSeq q K (fun k ↦ if h : k < q + K - 1 then z ⟨k, h⟩ else 0) := by
  ext i j
  have hij : i.val + j.val < q + K - 1 := by omega
  simp [hankelLiftLin_apply, hankelOfSeq_apply, hij]

/-- Every matrix in the image of `Matrix.hankelLiftLin` is a Hankel matrix. -/
@[simp]
theorem isHankelMatrix_hankelLiftLin {R : Type*} [Semiring R] {q K : ℕ}
    (z : Fin (q + K - 1) → R) :
    (hankelLiftLin R q K z).IsHankelMatrix := by
  rw [hankelLiftLin_eq_hankelOfSeq]
  exact isHankelMatrix_hankelOfSeq q K _

/-- For `0 < q` and `0 < K`, `Matrix.hankelLiftLin R q K` is injective. -/
theorem hankelLiftLin_injective {R : Type*} [Semiring R] {q K : ℕ}
    (hq : 0 < q) (hK : 0 < K) :
    Function.Injective (hankelLiftLin R q K) := by
  intro z₁ z₂ h
  ext ⟨ℓ, hℓ⟩
  by_cases hℓK : ℓ < K
  · have hij := congrFun (congrFun h ⟨0, hq⟩) ⟨ℓ, hℓK⟩
    simpa [hankelLiftLin_apply] using hij
  · have hij := congrFun (congrFun h ⟨ℓ - (K - 1), by omega⟩) ⟨K - 1, by omega⟩
    have hsum : ℓ - (K - 1) + (K - 1) = ℓ := by omega
    simpa [hankelLiftLin_apply, hsum] using hij

/-- For `0 < q` and `0 < K`, the kernel of `Matrix.hankelLiftLin R q K` is trivial (`⊥`). -/
theorem ker_hankelLiftLin_eq_bot {R : Type*} [Semiring R] {q K : ℕ}
    (hq : 0 < q) (hK : 0 < K) :
    LinearMap.ker (hankelLiftLin R q K) = ⊥ :=
  LinearMap.ker_eq_bot_of_injective (hankelLiftLin_injective hq hK)

/-- The `R`-submodule of `q × K` Hankel matrices over `R`, defined as the range of
`Matrix.hankelLiftLin R q K`. -/
@[expose] def hankelSubspace (R : Type*) [Semiring R] (q K : ℕ) :
    Submodule R (Matrix (Fin q) (Fin K) R) :=
  LinearMap.range (hankelLiftLin R q K)

/-- Definitional formula for `Matrix.hankelSubspace`. -/
theorem hankelSubspace_def (R : Type*) [Semiring R] (q K : ℕ) :
    hankelSubspace R q K = LinearMap.range (hankelLiftLin R q K) :=
  rfl

/-- Unconditionally for all `q, K : ℕ` and every semiring `R`, a `q × K` matrix lies in
`Matrix.hankelSubspace R q K` if and only if it satisfies `Matrix.IsHankelMatrix`. -/
@[simp, grind =]
theorem mem_hankelSubspace_iff {R : Type*} [Semiring R] {q K : ℕ}
    (Z : Matrix (Fin q) (Fin K) R) :
    Z ∈ hankelSubspace R q K ↔ Z.IsHankelMatrix := by
  constructor
  · rintro ⟨z, rfl⟩
    exact isHankelMatrix_hankelLiftLin z
  · intro hZ
    by_cases hq : q = 0
    · subst hq
      exact ⟨0, by ext i; exact i.elim0⟩
    by_cases hK : K = 0
    · subst hK
      exact ⟨0, by ext _ j; exact j.elim0⟩
    have hq0 : 0 < q := Nat.pos_of_ne_zero hq
    have hK0 : 0 < K := Nat.pos_of_ne_zero hK
    refine ⟨fun ℓ ↦
      if hℓK : ℓ.val < K then Z ⟨0, hq0⟩ ⟨ℓ.val, hℓK⟩
      else Z ⟨ℓ.val - (K - 1), by omega⟩ ⟨K - 1, by omega⟩, ?_⟩
    ext i j
    simp only [hankelLiftLin_apply]
    split_ifs with h1
    · exact isHankelMatrix_iff.mp hZ ⟨0, hq0⟩ i ⟨i.val + j.val, h1⟩ j (by simp)
    · exact isHankelMatrix_iff.mp hZ
        ⟨i.val + j.val - (K - 1), by omega⟩ i ⟨K - 1, by omega⟩ j (by dsimp only; omega)

/-- For `0 < q` and `0 < K`, the bundled `R`-linear equivalence between `Fin (q + K - 1) → R` and
`Matrix.hankelSubspace R q K` induced by `Matrix.hankelLiftLin R q K`. -/
@[expose] noncomputable def hankelLiftEquiv (R : Type*) [Semiring R] {q K : ℕ}
    (hq : 0 < q) (hK : 0 < K) :
    (Fin (q + K - 1) → R) ≃ₗ[R] hankelSubspace R q K :=
  LinearEquiv.ofInjective (hankelLiftLin R q K) (hankelLiftLin_injective hq hK)

/-- Definitional formula for `Matrix.hankelLiftEquiv`. -/
theorem hankelLiftEquiv_def (R : Type*) [Semiring R] {q K : ℕ} (hq : 0 < q) (hK : 0 < K) :
    hankelLiftEquiv R hq hK =
      LinearEquiv.ofInjective (hankelLiftLin R q K) (hankelLiftLin_injective hq hK) :=
  rfl

/-- Underlying matrix of `Matrix.hankelLiftEquiv R hq hK z`. -/
@[simp]
theorem hankelLiftEquiv_apply (R : Type*) [Semiring R] {q K : ℕ} (hq : 0 < q) (hK : 0 < K)
    (z : Fin (q + K - 1) → R) :
    ((hankelLiftEquiv R hq hK z : hankelSubspace R q K) : Matrix (Fin q) (Fin K) R) =
      hankelLiftLin R q K z :=
  rfl

/-- Right-inverse identity for `Matrix.hankelLiftEquiv`. -/
@[simp]
theorem hankelLiftLin_hankelLiftEquiv_symm (R : Type*) [Semiring R] {q K : ℕ}
    (hq : 0 < q) (hK : 0 < K) (Z : hankelSubspace R q K) :
    hankelLiftLin R q K ((hankelLiftEquiv R hq hK).symm Z) = Z := by
  simpa only [hankelLiftEquiv_apply] using
    congrArg Subtype.val ((hankelLiftEquiv R hq hK).apply_symm_apply Z)

/-- For `0 < q` and `0 < K` over a division ring `𝕜`, the Hankel subspace
`Matrix.hankelSubspace 𝕜 q K` has dimension `q + K - 1`. -/
theorem finrank_hankelSubspace {𝕜 : Type*} [DivisionRing 𝕜] {q K : ℕ}
    (hq : 0 < q) (hK : 0 < K) :
    Module.finrank 𝕜 (hankelSubspace 𝕜 q K) = q + K - 1 := by
  rw [← (hankelLiftEquiv 𝕜 hq hK).finrank_eq, Module.finrank_fin_fun]

end HankelLifting

/-! ### 2. Anti-diagonal index sets, multiplicity, and uniform averaging -/

section AntiDiagAveraging

/-- The finite set of matrix index pairs `(i, j) : Fin q × Fin K` lying on the `ℓ`-th
anti-diagonal `i.val + j.val = ℓ`. -/
@[expose] def antiDiagIndexSet (q K ℓ : ℕ) : Finset (Fin q × Fin K) :=
  Finset.univ.filter fun p ↦ p.1.val + p.2.val = ℓ

/-- Definitional formula for `Matrix.antiDiagIndexSet`. -/
theorem antiDiagIndexSet_def (q K ℓ : ℕ) :
    antiDiagIndexSet q K ℓ =
      Finset.univ.filter fun p : Fin q × Fin K ↦ p.1.val + p.2.val = ℓ :=
  rfl

/-- Membership characterization for `Matrix.antiDiagIndexSet`. -/
@[simp, grind =]
theorem mem_antiDiagIndexSet_iff {q K ℓ : ℕ} {p : Fin q × Fin K} :
    p ∈ antiDiagIndexSet q K ℓ ↔ p.1.val + p.2.val = ℓ := by
  simp [antiDiagIndexSet_def]

/-- For `0 < q`, `0 < K`, and `ℓ < q + K - 1`, the `ℓ`-th anti-diagonal index set is nonempty. -/
theorem antiDiagIndexSet_nonempty {q K ℓ : ℕ} (hq : 0 < q) (hK : 0 < K)
    (hℓ : ℓ < q + K - 1) :
    (antiDiagIndexSet q K ℓ).Nonempty := by
  by_cases hℓK : ℓ < K
  · exact ⟨(⟨0, hq⟩, ⟨ℓ, hℓK⟩), mem_antiDiagIndexSet_iff.mpr (by simp)⟩
  · exact ⟨(⟨ℓ - (K - 1), by omega⟩, ⟨K - 1, by omega⟩),
      mem_antiDiagIndexSet_iff.mpr (by dsimp only; omega)⟩

/-- For `0 < q`, `0 < K`, and `ℓ < q + K - 1`, the `ℓ`-th anti-diagonal has strictly positive
cardinality. -/
theorem antiDiagIndexSet_card_pos {q K ℓ : ℕ} (hq : 0 < q) (hK : 0 < K)
    (hℓ : ℓ < q + K - 1) :
    0 < (antiDiagIndexSet q K ℓ).card :=
  (antiDiagIndexSet_nonempty hq hK hℓ).card_pos

/-- Exact anti-diagonal multiplicity formula: for `0 < q` and `0 < K`,
`(antiDiagIndexSet q K ℓ).card = min (ℓ + 1) (min q (min K (q + K - 1 - ℓ)))`. -/
theorem antiDiagIndexSet_card {q K ℓ : ℕ} (hq : 0 < q) (hK : 0 < K) :
    (antiDiagIndexSet q K ℓ).card = min (ℓ + 1) (min q (min K (q + K - 1 - ℓ))) := by
  have hbij : (antiDiagIndexSet q K ℓ).card =
      (Finset.Icc (ℓ + 1 - q) (min ℓ (K - 1))).card := by
    refine Finset.card_bij (fun p _ ↦ p.2.val) ?_ ?_ ?_
    · intro p hp
      rw [mem_antiDiagIndexSet_iff] at hp
      exact Finset.mem_Icc.mpr (by omega)
    · intro p₁ hp₁ p₂ hp₂ hval
      rw [mem_antiDiagIndexSet_iff] at hp₁ hp₂
      ext <;> [omega; exact hval]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨(⟨ℓ - j, by omega⟩, ⟨j, by omega⟩), ?_, rfl⟩
      rw [mem_antiDiagIndexSet_iff]
      dsimp only
      omega
  rw [hbij, Nat.card_Icc]
  omega

/-- Uniform anti-diagonal averaging map sending `Z : Matrix (Fin q) (Fin K) 𝕜` to the vector
`ℓ ↦ (1 / |(antiDiagIndexSet q K ℓ)|) * ∑_{(i,j) : i + j = ℓ} Z i j` of length `q + K - 1`. -/
@[expose] noncomputable def antiDiagAvg {𝕜 : Type*} [RCLike 𝕜] {q K : ℕ}
    (Z : Matrix (Fin q) (Fin K) 𝕜) : Fin (q + K - 1) → 𝕜 :=
  fun ℓ ↦ (1 / (((antiDiagIndexSet q K ℓ.val).card : ℝ) : 𝕜)) *
    ∑ p ∈ antiDiagIndexSet q K ℓ.val, Z p.1 p.2

/-- Definitional formula for `Matrix.antiDiagAvg`. -/
theorem antiDiagAvg_def {𝕜 : Type*} [RCLike 𝕜] {q K : ℕ} (Z : Matrix (Fin q) (Fin K) 𝕜) :
    antiDiagAvg Z = fun ℓ ↦
      (1 / (((antiDiagIndexSet q K ℓ.val).card : ℝ) : 𝕜)) *
        ∑ p ∈ antiDiagIndexSet q K ℓ.val, Z p.1 p.2 :=
  rfl

/-- Coordinate formula for `Matrix.antiDiagAvg`. -/
@[simp, grind =]
theorem antiDiagAvg_apply {𝕜 : Type*} [RCLike 𝕜] {q K : ℕ} (Z : Matrix (Fin q) (Fin K) 𝕜)
    (ℓ : Fin (q + K - 1)) :
    antiDiagAvg Z ℓ =
      (1 / (((antiDiagIndexSet q K ℓ.val).card : ℝ) : 𝕜)) *
        ∑ p ∈ antiDiagIndexSet q K ℓ.val, Z p.1 p.2 :=
  rfl

/-- `Matrix.antiDiagAvg` maps the zero matrix to `0`. -/
@[simp]
theorem antiDiagAvg_zero {𝕜 : Type*} [RCLike 𝕜] {q K : ℕ} :
    antiDiagAvg (0 : Matrix (Fin q) (Fin K) 𝕜) = 0 := by
  ext ℓ
  simp [antiDiagAvg_apply]

/-- Bundled `𝕜`-linear map for uniform anti-diagonal averaging `Matrix.antiDiagAvg`. -/
@[expose] noncomputable def antiDiagAvgLin (𝕜 : Type*) [RCLike 𝕜] (q K : ℕ) :
    Matrix (Fin q) (Fin K) 𝕜 →ₗ[𝕜] (Fin (q + K - 1) → 𝕜) where
  toFun := antiDiagAvg
  map_add' A B := by
    ext ℓ
    simp only [antiDiagAvg_apply, Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c A := by
    ext ℓ
    simp only [antiDiagAvg_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      RingHom.id_apply]
    ring

/-- Application formula for `Matrix.antiDiagAvgLin`. -/
@[simp]
theorem antiDiagAvgLin_apply (𝕜 : Type*) [RCLike 𝕜] (q K : ℕ)
    (Z : Matrix (Fin q) (Fin K) 𝕜) :
    antiDiagAvgLin 𝕜 q K Z = antiDiagAvg Z :=
  rfl

private lemma antiDiagIndexSet_card_cast_ne_zero {𝕜 : Type*} [RCLike 𝕜] {q K : ℕ}
    (hq : 0 < q) (hK : 0 < K) (ℓ : Fin (q + K - 1)) :
    (((antiDiagIndexSet q K ℓ.val).card : ℝ) : 𝕜) ≠ 0 := by
  have hpos : (0 : ℝ) < ((antiDiagIndexSet q K ℓ.val).card : ℝ) :=
    Nat.cast_pos.mpr (antiDiagIndexSet_card_pos hq hK ℓ.isLt)
  exact_mod_cast hpos.ne'

/-- For `0 < q` and `0 < K`, `Matrix.antiDiagAvg` is a left inverse of `Matrix.hankelLiftLin`. -/
theorem antiDiagAvg_hankelLiftLin {𝕜 : Type*} [RCLike 𝕜] {q K : ℕ}
    (hq : 0 < q) (hK : 0 < K) (z : Fin (q + K - 1) → 𝕜) :
    antiDiagAvg (hankelLiftLin 𝕜 q K z) = z := by
  ext ℓ
  rw [antiDiagAvg_apply]
  have hsum : ∑ p ∈ antiDiagIndexSet q K ℓ.val, hankelLiftLin 𝕜 q K z p.1 p.2 =
      (((antiDiagIndexSet q K ℓ.val).card : ℝ) : 𝕜) * z ℓ := by
    have hcongr : ∑ p ∈ antiDiagIndexSet q K ℓ.val, hankelLiftLin 𝕜 q K z p.1 p.2 =
        ∑ _ ∈ antiDiagIndexSet q K ℓ.val, z ℓ := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [mem_antiDiagIndexSet_iff] at hp
      simp only [hankelLiftLin_apply]
      congr 1
      exact Fin.ext hp
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    simp
  rw [hsum, one_div, inv_mul_cancel_left₀ (antiDiagIndexSet_card_cast_ne_zero hq hK ℓ)]

/-- **Hankel consistency / idempotence**: for `0 < q` and `0 < K`, every Hankel matrix `Z` is
fixed by `hankelLiftLin 𝕜 q K ∘ antiDiagAvg`. -/
theorem antiDiagAvg_isHankelMatrix {𝕜 : Type*} [RCLike 𝕜] {q K : ℕ}
    (hq : 0 < q) (hK : 0 < K) {Z : Matrix (Fin q) (Fin K) 𝕜} (hZ : Z.IsHankelMatrix) :
    hankelLiftLin 𝕜 q K (antiDiagAvg Z) = Z := by
  obtain ⟨z, hz⟩ := (mem_hankelSubspace_iff Z).mpr hZ
  rw [← hz, antiDiagAvg_hankelLiftLin hq hK z]

end AntiDiagAveraging

/-! ### 3. Frobenius orthogonality, Pythagorean splitting, and least-squares optimality -/

section FrobeniusProjection

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Fiberwise Frobenius inner product with a lifted Hankel matrix:
`⟪Z, hankelLiftLin 𝕜 q K z⟫_𝕜` pairs each `z ℓ` against the conjugate sum of `Z` along the
`ℓ`-th anti-diagonal. -/
theorem frobenius_inner_hankelLiftLin {q K : ℕ} (Z : Matrix (Fin q) (Fin K) 𝕜)
    (z : Fin (q + K - 1) → 𝕜) :
    ⟪Z, hankelLiftLin 𝕜 q K z⟫_𝕜 =
      ∑ ℓ : Fin (q + K - 1),
        (∑ p ∈ antiDiagIndexSet q K ℓ.val, starRingEnd 𝕜 (Z p.1 p.2)) * z ℓ := by
  rw [frobenius_inner_eq_sum_conj_mul, ← Fintype.sum_prod_type']
  let f : Fin q × Fin K → Fin (q + K - 1) := fun p ↦ ⟨p.1.val + p.2.val, by omega⟩
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin q × Fin K)) f
    (fun p ↦ starRingEnd 𝕜 (Z p.1 p.2) * hankelLiftLin 𝕜 q K z p.1 p.2)
  rw [← hfib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hfilter : (Finset.univ : Finset (Fin q × Fin K)).filter (fun p ↦ f p = ℓ) =
      antiDiagIndexSet q K ℓ.val := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_antiDiagIndexSet_iff, f,
      Fin.ext_iff]
  rw [hfilter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [mem_antiDiagIndexSet_iff] at hp
  simp only [hankelLiftLin_apply]
  congr 2
  exact Fin.ext hp

/-- **Frobenius orthogonality of the Hankel projection residual**: for `0 < q` and `0 < K`,
`M - hankelLiftLin 𝕜 q K (antiDiagAvg M)` is Frobenius-orthogonal to `hankelSubspace 𝕜 q K`. -/
theorem frobenius_inner_sub_hankelLiftLin_antiDiagAvg {q K : ℕ} (hq : 0 < q) (hK : 0 < K)
    (M : Matrix (Fin q) (Fin K) 𝕜) (z : Fin (q + K - 1) → 𝕜) :
    ⟪M - hankelLiftLin 𝕜 q K (antiDiagAvg M), hankelLiftLin 𝕜 q K z⟫_𝕜 = 0 := by
  rw [frobenius_inner_hankelLiftLin]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  have hdiff : ∑ p ∈ antiDiagIndexSet q K ℓ.val,
      starRingEnd 𝕜 ((M - hankelLiftLin 𝕜 q K (antiDiagAvg M)) p.1 p.2) = 0 := by
    have hcongr : ∑ p ∈ antiDiagIndexSet q K ℓ.val,
        starRingEnd 𝕜 ((M - hankelLiftLin 𝕜 q K (antiDiagAvg M)) p.1 p.2) =
        ∑ p ∈ antiDiagIndexSet q K ℓ.val,
          (starRingEnd 𝕜 (M p.1 p.2) - starRingEnd 𝕜 (antiDiagAvg M ℓ)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [mem_antiDiagIndexSet_iff] at hp
      have hfin : (⟨p.1.val + p.2.val, by omega⟩ : Fin (q + K - 1)) = ℓ := Fin.ext hp
      simp only [Matrix.sub_apply, hankelLiftLin_apply, map_sub, hfin]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have havg : ((antiDiagIndexSet q K ℓ.val).card : 𝕜) * starRingEnd 𝕜 (antiDiagAvg M ℓ) =
        ∑ p ∈ antiDiagIndexSet q K ℓ.val, starRingEnd 𝕜 (M p.1 p.2) := by
      rw [antiDiagAvg_apply, map_mul, map_div₀, map_one, RCLike.conj_ofReal, map_sum]
      have hcast : ((antiDiagIndexSet q K ℓ.val).card : 𝕜) =
          (((antiDiagIndexSet q K ℓ.val).card : ℝ) : 𝕜) := by norm_cast
      rw [hcast, one_div, mul_inv_cancel_left₀ (antiDiagIndexSet_card_cast_ne_zero hq hK ℓ)]
    rw [havg, sub_self]
  rw [hdiff, zero_mul]

/-- **Pythagorean Frobenius norm splitting**: for `0 < q` and `0 < K`, every candidate
`hankelLiftLin 𝕜 q K z` satisfies
`‖M - hankelLiftLin 𝕜 q K z‖ ^ 2 = ‖M - hankelLiftLin 𝕜 q K (antiDiagAvg M)‖ ^ 2 +
  ‖hankelLiftLin 𝕜 q K (antiDiagAvg M - z)‖ ^ 2`. -/
theorem frobenius_norm_sub_hankelLiftLin_sq {q K : ℕ} (hq : 0 < q) (hK : 0 < K)
    (M : Matrix (Fin q) (Fin K) 𝕜) (z : Fin (q + K - 1) → 𝕜) :
    ‖M - hankelLiftLin 𝕜 q K z‖ ^ 2 =
      ‖M - hankelLiftLin 𝕜 q K (antiDiagAvg M)‖ ^ 2 +
        ‖hankelLiftLin 𝕜 q K (antiDiagAvg M - z)‖ ^ 2 := by
  have hsplit : M - hankelLiftLin 𝕜 q K z =
      (M - hankelLiftLin 𝕜 q K (antiDiagAvg M)) +
        hankelLiftLin 𝕜 q K (antiDiagAvg M - z) := by
    rw [map_sub]
    abel
  rw [hsplit, norm_add_sq (𝕜 := 𝕜),
    frobenius_inner_sub_hankelLiftLin_antiDiagAvg hq hK M (antiDiagAvg M - z),
    map_zero, mul_zero, add_zero]

/-- **Uniform anti-diagonal averaging minimizes Frobenius distance**: for `0 < q` and `0 < K`,
`‖M - hankelLiftLin 𝕜 q K (antiDiagAvg M)‖ ≤ ‖M - hankelLiftLin 𝕜 q K z‖` for all `z`. -/
theorem frobenius_norm_sub_antiDiagAvg_le {q K : ℕ} (hq : 0 < q) (hK : 0 < K)
    (M : Matrix (Fin q) (Fin K) 𝕜) (z : Fin (q + K - 1) → 𝕜) :
    ‖M - hankelLiftLin 𝕜 q K (antiDiagAvg M)‖ ≤ ‖M - hankelLiftLin 𝕜 q K z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_hankelLiftLin_sq hq hK M z]
  linarith [sq_nonneg ‖hankelLiftLin 𝕜 q K (antiDiagAvg M - z)‖]

/-- **Strictness / equality characterization for lifted Frobenius minimization**: for `0 < q` and
`0 < K`, `‖M - hankelLiftLin 𝕜 q K z‖ = ‖M - hankelLiftLin 𝕜 q K (antiDiagAvg M)‖` holds if and
only if `z = antiDiagAvg M`. -/
theorem frobenius_norm_sub_hankelLiftLin_eq_iff {q K : ℕ} (hq : 0 < q) (hK : 0 < K)
    (M : Matrix (Fin q) (Fin K) 𝕜) (z : Fin (q + K - 1) → 𝕜) :
    ‖M - hankelLiftLin 𝕜 q K z‖ = ‖M - hankelLiftLin 𝕜 q K (antiDiagAvg M)‖ ↔
      z = antiDiagAvg M := by
  constructor
  · intro heq
    have hsq := frobenius_norm_sub_hankelLiftLin_sq hq hK M z
    rw [heq] at hsq
    have hnorm0 : ‖hankelLiftLin 𝕜 q K (antiDiagAvg M - z)‖ = 0 := by
      have hsq0 : ‖hankelLiftLin 𝕜 q K (antiDiagAvg M - z)‖ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq0
    have hmat0 : hankelLiftLin 𝕜 q K (antiDiagAvg M - z) = 0 := norm_eq_zero.mp hnorm0
    rw [← hankelLiftLin_zero 𝕜 q K] at hmat0
    exact (sub_eq_zero.mp (hankelLiftLin_injective hq hK hmat0)).symm
  · rintro rfl
    rfl

/-- `‖M - hankelLiftLin 𝕜 q K (antiDiagAvg M)‖` is the least Frobenius distance from `M` to the
range of `Matrix.hankelLiftLin 𝕜 q K`. -/
theorem isLeast_antiDiagAvg_frobenius {q K : ℕ} (hq : 0 < q) (hK : 0 < K)
    (M : Matrix (Fin q) (Fin K) 𝕜) :
    IsLeast {x : ℝ | ∃ z : Fin (q + K - 1) → 𝕜, x = ‖M - hankelLiftLin 𝕜 q K z‖}
      ‖M - hankelLiftLin 𝕜 q K (antiDiagAvg M)‖ := by
  refine ⟨⟨antiDiagAvg M, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact frobenius_norm_sub_antiDiagAvg_le hq hK M z

/-- Characterization of the Frobenius minimizer in `Matrix.hankelSubspace 𝕜 q K`: for `0 < q`,
`0 < K`, and `Z ∈ hankelSubspace 𝕜 q K`, `Z` minimizes `‖M - Z‖` over `hankelSubspace 𝕜 q K` if
and only if `Z = hankelLiftLin 𝕜 q K (antiDiagAvg M)`. -/
theorem isMin_frobenius_hankelSubspace_iff {q K : ℕ} (hq : 0 < q) (hK : 0 < K)
    (M : Matrix (Fin q) (Fin K) 𝕜) {Z : Matrix (Fin q) (Fin K) 𝕜}
    (hZ : Z ∈ hankelSubspace 𝕜 q K) :
    (∀ W ∈ hankelSubspace 𝕜 q K, ‖M - Z‖ ≤ ‖M - W‖) ↔
      Z = hankelLiftLin 𝕜 q K (antiDiagAvg M) := by
  constructor
  · intro hmin
    obtain ⟨z, rfl⟩ := hZ
    have hle1 : ‖M - hankelLiftLin 𝕜 q K z‖ ≤ ‖M - hankelLiftLin 𝕜 q K (antiDiagAvg M)‖ :=
      hmin _ ⟨antiDiagAvg M, rfl⟩
    have hle2 : ‖M - hankelLiftLin 𝕜 q K (antiDiagAvg M)‖ ≤ ‖M - hankelLiftLin 𝕜 q K z‖ :=
      frobenius_norm_sub_antiDiagAvg_le hq hK M z
    have heq := (frobenius_norm_sub_hankelLiftLin_eq_iff hq hK M z).mp (le_antisymm hle1 hle2)
    rw [heq]
  · rintro rfl W ⟨z, rfl⟩
    exact frobenius_norm_sub_antiDiagAvg_le hq hK M z

/-- **Existence and uniqueness of the best Frobenius Hankel approximation**: for `0 < q`, `0 < K`,
and any `M : Matrix (Fin q) (Fin K) 𝕜`, there exists a unique `Z ∈ hankelSubspace 𝕜 q K`
minimizing `‖M - Z‖` (namely `Z = hankelLiftLin 𝕜 q K (antiDiagAvg M)`). -/
theorem existsUnique_isMin_frobenius_hankelSubspace {q K : ℕ} (hq : 0 < q) (hK : 0 < K)
    (M : Matrix (Fin q) (Fin K) 𝕜) :
    ∃! Z : Matrix (Fin q) (Fin K) 𝕜,
      Z ∈ hankelSubspace 𝕜 q K ∧ ∀ W ∈ hankelSubspace 𝕜 q K, ‖M - Z‖ ≤ ‖M - W‖ := by
  refine ⟨hankelLiftLin 𝕜 q K (antiDiagAvg M), ⟨⟨antiDiagAvg M, rfl⟩, ?_⟩, ?_⟩
  · exact (isMin_frobenius_hankelSubspace_iff hq hK M ⟨antiDiagAvg M, rfl⟩).mpr rfl
  · rintro Z ⟨hZ, hmin⟩
    exact (isMin_frobenius_hankelSubspace_iff hq hK M hZ).mp hmin

end FrobeniusProjection

section FrobeniusStarProjection

open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma frobenius_smul_eq {𝕜 : Type*} [RCLike 𝕜] {q K : ℕ} (c : 𝕜)
    (Z : Matrix (Fin q) (Fin K) 𝕜) :
    @HSMul.hSMul 𝕜 (Matrix (Fin q) (Fin K) 𝕜) (Matrix (Fin q) (Fin K) 𝕜)
      (@instHSMul _ _ Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul)
      c Z = c • Z := by
  let smulF : 𝕜 → Matrix (Fin q) (Fin K) 𝕜 → Matrix (Fin q) (Fin K) 𝕜 :=
    @HSMul.hSMul 𝕜 (Matrix (Fin q) (Fin K) 𝕜) (Matrix (Fin q) (Fin K) 𝕜)
      (@instHSMul _ _ Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul)
  change smulF c Z = c • Z
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := 𝕜), inner_sub_left]
  have h1 : ⟪smulF c Z, smulF c Z - c • Z⟫_𝕜 =
      starRingEnd 𝕜 c * ⟪Z, smulF c Z - c • Z⟫_𝕜 :=
    Matrix.frobeniusInnerProductSpace.smul_left Z (smulF c Z - c • Z) c
  have h2 : ⟪c • Z, smulF c Z - c • Z⟫_𝕜 =
      starRingEnd 𝕜 c * ⟪Z, smulF c Z - c • Z⟫_𝕜 :=
    frobenius_inner_smul_left c Z (smulF c Z - c • Z)
  rw [h1, h2, sub_self]

/-- The Hankel subspace `Matrix.hankelSubspace 𝕜 q K` viewed as a `Submodule 𝕜` with respect to
the `InnerProductSpace 𝕜` module instance of `Matrix.Norms.Frobenius`. -/
@[expose] def hankelFrobeniusSubspace (𝕜 : Type*) [RCLike 𝕜] (q K : ℕ) :
    @Submodule 𝕜 (Matrix (Fin q) (Fin K) 𝕜) _
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule :=
  @Submodule.mk 𝕜 (Matrix (Fin q) (Fin K) 𝕜) _
    Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    (hankelSubspace 𝕜 q K).toAddSubmonoid
    (fun c {Z} hZ ↦ by
      change @HSMul.hSMul 𝕜 (Matrix (Fin q) (Fin K) 𝕜) (Matrix (Fin q) (Fin K) 𝕜)
        (@instHSMul _ _ Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul)
        c Z ∈ hankelSubspace 𝕜 q K
      rw [frobenius_smul_eq]
      exact (hankelSubspace 𝕜 q K).smul_mem c hZ)

/-- Set-level equality between `Matrix.hankelFrobeniusSubspace` and `Matrix.hankelSubspace`. -/
theorem coe_hankelFrobeniusSubspace {𝕜 : Type*} [RCLike 𝕜] {q K : ℕ} :
    (hankelFrobeniusSubspace 𝕜 q K : Set (Matrix (Fin q) (Fin K) 𝕜)) =
      (hankelSubspace 𝕜 q K : Set (Matrix (Fin q) (Fin K) 𝕜)) :=
  rfl

/-- Membership characterization for `Matrix.hankelFrobeniusSubspace`. -/
@[simp, grind =]
theorem mem_hankelFrobeniusSubspace_iff {𝕜 : Type*} [RCLike 𝕜] {q K : ℕ}
    (Z : Matrix (Fin q) (Fin K) 𝕜) :
    Z ∈ hankelFrobeniusSubspace 𝕜 q K ↔ Z.IsHankelMatrix :=
  mem_hankelSubspace_iff Z

namespace Norms.Frobenius

/-- Scoped `Submodule.HasOrthogonalProjection` instance for `Matrix.hankelFrobeniusSubspace 𝕜 q K`
under `open scoped Matrix.Norms.Frobenius`. -/
scoped instance instHasOrthogonalProjectionHankelFrobeniusSubspace
    {𝕜 : Type*} [RCLike 𝕜] (q K : ℕ) :
    (hankelFrobeniusSubspace 𝕜 q K).HasOrthogonalProjection := by
  refine ⟨fun M ↦ ?_⟩
  by_cases hq : q = 0
  · subst hq
    refine ⟨0, (hankelFrobeniusSubspace 𝕜 0 K).zero_mem, fun W _ ↦ ?_⟩
    have hM0 : M = 0 := by ext i; exact i.elim0
    rw [hM0, sub_zero, inner_zero_right]
  by_cases hK : K = 0
  · subst hK
    refine ⟨0, (hankelFrobeniusSubspace 𝕜 q 0).zero_mem, fun W _ ↦ ?_⟩
    have hM0 : M = 0 := by ext _ j; exact j.elim0
    rw [hM0, sub_zero, inner_zero_right]
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq
  have hK0 : 0 < K := Nat.pos_of_ne_zero hK
  refine ⟨hankelLiftLin 𝕜 q K (antiDiagAvg M),
    (mem_hankelFrobeniusSubspace_iff _).mpr (isHankelMatrix_hankelLiftLin _), fun W hW ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (mem_hankelSubspace_iff W).mpr ((mem_hankelFrobeniusSubspace_iff W).mp hW)
  rw [inner_eq_zero_symm]
  exact frobenius_inner_sub_hankelLiftLin_antiDiagAvg hq0 hK0 M z

end Norms.Frobenius

/-- **Identification with the orthogonal projection**: under the Frobenius inner product, for
`0 < q` and `0 < K`, `(hankelFrobeniusSubspace 𝕜 q K).starProjection M` equals
`hankelLiftLin 𝕜 q K (antiDiagAvg M)`. -/
theorem starProjection_hankelSubspace_eq {𝕜 : Type*} [RCLike 𝕜] {q K : ℕ}
    (hq : 0 < q) (hK : 0 < K) (M : Matrix (Fin q) (Fin K) 𝕜) :
    (hankelFrobeniusSubspace 𝕜 q K).starProjection M = hankelLiftLin 𝕜 q K (antiDiagAvg M) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((mem_hankelFrobeniusSubspace_iff _).mpr (isHankelMatrix_hankelLiftLin _)) fun W hW ↦ ?_
  obtain ⟨z, rfl⟩ := (mem_hankelSubspace_iff W).mpr ((mem_hankelFrobeniusSubspace_iff W).mp hW)
  exact frobenius_inner_sub_hankelLiftLin_antiDiagAvg hq hK M z

end FrobeniusStarProjection

/-! ### 4. Concrete `2 × 3` averaging witness and degenerate-dimension sharpness -/

section LiftingWitnesses

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Concrete `2 × 3` real witness for `Matrix.antiDiagAvg` and Frobenius least-squares projection:
for `M = [[1, 3, 5], [5, 7, 10]]`, `antiDiagAvg M = [1, 4, 6, 10]`, the lifted matrix
`hankelLiftLin ℝ 2 3 (antiDiagAvg M)` differs from `M`, strictly outperforms every other
`z : Fin 4 → ℝ`, and leaves an orthogonal residual. -/
theorem exists_antiDiagAvg_fin_two_three :
    ∃ M : Matrix (Fin 2) (Fin 3) ℝ,
      antiDiagAvg M = ![1, 4, 6, 10] ∧
      hankelLiftLin ℝ 2 3 (antiDiagAvg M) ≠ M ∧
      (∀ z : Fin 4 → ℝ, z ≠ antiDiagAvg M →
        ‖M - hankelLiftLin ℝ 2 3 (antiDiagAvg M)‖ < ‖M - hankelLiftLin ℝ 2 3 z‖) ∧
      (∀ z : Fin 4 → ℝ,
        ⟪M - hankelLiftLin ℝ 2 3 (antiDiagAvg M), hankelLiftLin ℝ 2 3 z⟫_ℝ = 0) := by
  let M : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 3, 5], ![5, 7, 10]]
  have havg : antiDiagAvg M = ![1, 4, 6, 10] := by
    ext ℓ
    rw [antiDiagAvg_apply, antiDiagIndexSet_card (by decide) (by decide),
      antiDiagIndexSet_def, Finset.sum_filter, Fintype.sum_prod_type]
    fin_cases ℓ <;>
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, of_apply, cons_val_zero,
        cons_val_one, cons_val_two, RCLike.ofReal_real_eq_id, id_eq, M] <;>
      norm_num
  refine ⟨M, havg, ?_, ?_, ?_⟩
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp only [hankelLiftLin_apply, havg] at h01
    norm_num [M] at h01
  · intro z hz
    have hsq := frobenius_norm_sub_hankelLiftLin_sq (𝕜 := ℝ) (by decide) (by decide) M z
    have hpos : 0 < ‖hankelLiftLin ℝ 2 3 (antiDiagAvg M - z)‖ ^ 2 := by
      refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
      intro h0
      rw [← hankelLiftLin_zero ℝ 2 3] at h0
      exact hz (sub_eq_zero.mp (hankelLiftLin_injective (by decide) (by decide) h0)).symm
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  · intro z
    exact frobenius_inner_sub_hankelLiftLin_antiDiagAvg (by decide) (by decide) M z

/-- Sharpness of the positivity guard `0 < q ∧ 0 < K`: `Matrix.hankelLiftLin ℝ 0 2` maps all
`Fin 1 → ℝ` vectors to the unique empty `0 × 2` matrix and is therefore not injective. -/
theorem not_injective_hankelLiftLin_zero_left :
    ¬ Function.Injective (hankelLiftLin ℝ 0 2) := by
  intro hinj
  have heq : hankelLiftLin ℝ 0 2 (fun _ ↦ (0 : ℝ)) =
      hankelLiftLin ℝ 0 2 (fun _ ↦ (1 : ℝ)) := by
    ext i
    exact i.elim0
  have h01 := congrFun (hinj heq) 0
  norm_num at h01

end LiftingWitnesses

end Matrix
