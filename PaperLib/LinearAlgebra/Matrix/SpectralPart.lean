/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Spectral positive and negative parts and Frobenius energy bounds

For a real symmetric (`IsHermitian`) matrix `Q : Matrix n n ℝ`, the continuous functional calculus
decomposes `Q = hQ.posPart - hQ.negPart` into orthogonal positive-semidefinite matrices
`hQ.posPart = cfc (fun x ↦ max x 0) Q` and `hQ.negPart = cfc (fun x ↦ max (-x) 0) Q`, with
squared Frobenius energies `hQ.posSquareEnergy = ∑ i, (max (hQ.eigenvalues i) 0) ^ 2` and
`hQ.negSquareEnergy = ∑ i, (max (-hQ.eigenvalues i) 0) ^ 2`.

## Main declarations

* `Matrix.IsHermitian.posPart`, `Matrix.IsHermitian.negPart`,
  `Matrix.IsHermitian.posSquareEnergy`, `Matrix.IsHermitian.negSquareEnergy`: spectral positive and
  negative parts and square energies.
* `Matrix.trace_transpose_mul_nonneg_of_posSemidef`, `Matrix.trace_mul_nonneg_of_posSemidef`,
  `Matrix.IsHermitian.posPart_eq_half_add_sqrt_sq`: PSD trace pairing and square-root formula.
* `Matrix.IsHermitian.two_mul_trace_sub_le_posSquareEnergy`,
  `Matrix.IsHermitian.isGreatest_posSquareEnergy_psd`,
  `Matrix.IsHermitian.sq_trace_div_le_posSquareEnergy`,
  `Matrix.IsHermitian.posSquareEnergy_add_le`,
  `Matrix.IsHermitian.abs_sqrt_posSquareEnergy_sub_le`: variational characterization and Frobenius
  perturbation bounds for `posSquareEnergy`.
* `Matrix.sum_eq_of_gram_partition`, `Matrix.sum_eq_of_posSemidef_partition`,
  `Matrix.partition_gram_deficit_of_gram`, `Matrix.partition_gram_deficit_of_posSemidef`,
  `Matrix.sum_ne_le_of_posSemidef`: partition Gram deficit identity and PSD partition bound.
* `Matrix.IsHermitian.posSquareEnergy_eq_sq_of_negSemidef_on_ker`,
  `Matrix.IsHermitian.posPart_eq_smul_vecMulVec_of_negSemidef_on_ker`: rank-one positive part
  under codimension-one negative semidefiniteness.
* `Matrix.isHermitian_fromBlocks_zero_offDiag`, `Matrix.posPart_fromBlocks_zero_offDiag`,
  `Matrix.posSquareEnergy_fromBlocks_zero_offDiag`,
  `Matrix.PosSemidef.trace_sq_sqrt_sub_inv_smul_le`,
  `Matrix.exists_top_singularValue_of_sum_sq_pos`: off-diagonal block formulas and singular-value
  remainder and average-entry bounds.
-/

public section

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Matrix

/-! ### Auxiliary trace and Frobenius identities -/

private lemma isHermitian_transpose_eq {n : Type*} {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) :
    Qᵀ = Q := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.eq

section TraceFrobenius

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma trace_transpose_mul_self_eq_sum_sq (A : Matrix m n ℝ) :
    (Aᵀ * A).trace = ∑ i, ∑ j, (A i j) ^ 2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]; exact Finset.sum_comm

private lemma trace_mul_transpose_self_eq_sum_sq (A : Matrix m n ℝ) :
    (A * Aᵀ).trace = ∑ i, ∑ j, (A i j) ^ 2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]

private lemma trace_transpose_mul_self_nonneg (A : Matrix m n ℝ) : 0 ≤ (Aᵀ * A).trace := by
  rw [trace_transpose_mul_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma mulVec_dotProduct_mulVec (A : Matrix m n ℝ) (x y : n → ℝ) :
    dotProduct (A *ᵥ x) (A *ᵥ y) = dotProduct x ((Aᵀ * A) *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]

private lemma trace_sq_add_symm {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A + B)ᵀ * (A + B)).trace = (Aᵀ * A).trace + 2 * (Aᵀ * B).trace + (Bᵀ * B).trace := by
  rw [transpose_add, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add]
  have hcomm : (Bᵀ * A).trace = (Aᵀ * B).trace := by
    rw [isHermitian_transpose_eq hB, isHermitian_transpose_eq hA, trace_mul_comm]
  linarith

private lemma trace_transpose_mul_le_sqrt_mul_sqrt (A B : Matrix m n ℝ) :
    (Aᵀ * B).trace ≤ Real.sqrt (Aᵀ * A).trace * Real.sqrt (Bᵀ * B).trace := by
  have hnorm (C : Matrix m n ℝ) : ‖C‖ = Real.sqrt (Cᵀ * C).trace := by
    have hsq : ‖C‖ ^ 2 = (Cᵀ * C).trace := by
      rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial]
    rw [← hsq, Real.sqrt_sq (norm_nonneg C)]
  rw [← hnorm A, ← hnorm B, ← conjTranspose_eq_transpose_of_trivial,
    ← frobenius_inner_eq_trace_conjTranspose_mul]
  exact real_inner_le_norm A B

private lemma sqrt_transpose_eq (M : Matrix n n ℝ) :
    have : DecidableEq n := Classical.decEq n
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  classical exact isHermitian_transpose_eq (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).1

private lemma sqrt_transpose_mul_self {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    have : DecidableEq n := Classical.decEq n
    (CFC.sqrt M)ᵀ * CFC.sqrt M = M := by
  classical
  dsimp only
  have ht := sqrt_transpose_eq M; dsimp only at ht
  rw [ht, CFC.sqrt_mul_sqrt_self M hM.nonneg]

/-- The trace of the product of two real positive-semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  have hS : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
    have hsymm : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).1.eq
    simpa only [hsymm] using hB.conjTranspose_mul_mul_same (CFC.sqrt A)
  rw [← trace_mul_comm B A, ← hA.trace_sqrt_mul_mul_sqrt B]
  exact hS.trace_nonneg

/-- The trace of `Aᵀ * B` is nonnegative for real positive-semidefinite matrices `A` and `B`. -/
theorem trace_transpose_mul_nonneg_of_posSemidef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (Aᵀ * B).trace := by
  rw [isHermitian_transpose_eq hA.1]; exact trace_mul_nonneg_of_posSemidef hA hB

/-- A real Hermitian matrix `Q` has positive-semidefinite square `Q * Q`. -/
theorem IsHermitian.posSemidef_mul_self {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) :
    (Q * Q).PosSemidef := by
  simpa only [hQ.eq] using posSemidef_conjTranspose_mul_self Q

end TraceFrobenius

/-! ### Positive and negative spectral parts and square energies -/

section SpectralPartBasic

variable {n : Type*} [Fintype n] [DecidableEq n] {Q R : Matrix n n ℝ}

/-- The positive spectral part `cfc (fun x ↦ max x 0) Q` of a real Hermitian matrix `Q`. -/
def IsHermitian.posPart (hQ : Q.IsHermitian) : Matrix n n ℝ := hQ.cfc (fun x : ℝ ↦ max x 0)

/-- The negative spectral part `cfc (fun x ↦ max (-x) 0) Q` of a real Hermitian matrix `Q`. -/
def IsHermitian.negPart (hQ : Q.IsHermitian) : Matrix n n ℝ := hQ.cfc (fun x : ℝ ↦ max (-x) 0)

/-- Positive square energy `∑ i, (max (hQ.eigenvalues i) 0) ^ 2` of a real Hermitian matrix `Q`. -/
def IsHermitian.posSquareEnergy (hQ : Q.IsHermitian) : ℝ := ∑ i, (max (hQ.eigenvalues i) 0) ^ 2

/-- Negative square energy `∑ i, (max (-hQ.eigenvalues i) 0) ^ 2` of a real Hermitian matrix `Q`. -/
def IsHermitian.negSquareEnergy (hQ : Q.IsHermitian) : ℝ := ∑ i, (max (-hQ.eigenvalues i) 0) ^ 2

/-- Definitional characterization of `posPart` via the continuous functional calculus. -/
theorem IsHermitian.posPart_def (hQ : Q.IsHermitian) :
    hQ.posPart = cfc (fun x : ℝ ↦ max x 0) Q := (hQ.cfc_eq _).symm

/-- Definitional characterization of `negPart` via the continuous functional calculus. -/
theorem IsHermitian.negPart_def (hQ : Q.IsHermitian) :
    hQ.negPart = cfc (fun x : ℝ ↦ max (-x) 0) Q := (hQ.cfc_eq _).symm

/-- Definitional unfolding of `posSquareEnergy`. -/
theorem IsHermitian.posSquareEnergy_def (hQ : Q.IsHermitian) :
    hQ.posSquareEnergy = ∑ i, (max (hQ.eigenvalues i) 0) ^ 2 := by rfl

/-- Definitional unfolding of `negSquareEnergy`. -/
theorem IsHermitian.negSquareEnergy_def (hQ : Q.IsHermitian) :
    hQ.negSquareEnergy = ∑ i, (max (-hQ.eigenvalues i) 0) ^ 2 := by rfl

private lemma IsHermitian.posPart_eq_cfc_posPart (hQ : Q.IsHermitian) : hQ.posPart = Q⁺ := by
  rw [hQ.posPart_def, CFC.posPart_def, cfcₙ_eq_cfc]; exact cfc_congr fun _ _ ↦ rfl

private lemma IsHermitian.negPart_eq_cfc_negPart (hQ : Q.IsHermitian) : hQ.negPart = Q⁻ := by
  rw [hQ.negPart_def, CFC.negPart_def, cfcₙ_eq_cfc]; exact cfc_congr fun _ _ ↦ rfl

/-- The positive spectral part is positive semidefinite. -/
theorem IsHermitian.posPart_posSemidef (hQ : Q.IsHermitian) : hQ.posPart.PosSemidef := by
  rw [hQ.posPart_eq_cfc_posPart]; exact Matrix.LE.le.posSemidef (CFC.posPart_nonneg Q)

/-- The negative spectral part is positive semidefinite. -/
theorem IsHermitian.negPart_posSemidef (hQ : Q.IsHermitian) : hQ.negPart.PosSemidef := by
  rw [hQ.negPart_eq_cfc_negPart]; exact Matrix.LE.le.posSemidef (CFC.negPart_nonneg Q)

/-- The positive spectral part is Hermitian (symmetric). -/
theorem IsHermitian.posPart_isHermitian (hQ : Q.IsHermitian) : hQ.posPart.IsHermitian :=
  hQ.posPart_posSemidef.1

/-- The negative spectral part is Hermitian (symmetric). -/
theorem IsHermitian.negPart_isHermitian (hQ : Q.IsHermitian) : hQ.negPart.IsHermitian :=
  hQ.negPart_posSemidef.1

@[simp] theorem IsHermitian.posPart_transpose (hQ : Q.IsHermitian) : hQ.posPartᵀ = hQ.posPart :=
  isHermitian_transpose_eq hQ.posPart_isHermitian

@[simp] theorem IsHermitian.negPart_transpose (hQ : Q.IsHermitian) : hQ.negPartᵀ = hQ.negPart :=
  isHermitian_transpose_eq hQ.negPart_isHermitian

/-- Jordan decomposition of a real Hermitian matrix: `Q = Q₊ - Q₋`. -/
theorem IsHermitian.posPart_sub_negPart (hQ : Q.IsHermitian) : hQ.posPart - hQ.negPart = Q := by
  rw [hQ.posPart_eq_cfc_posPart, hQ.negPart_eq_cfc_negPart]
  exact CFC.posPart_sub_negPart Q hQ.isSelfAdjoint

/-- Orthogonality of the positive and negative spectral parts: `Q₊ Q₋ = 0`. -/
@[simp] theorem IsHermitian.posPart_mul_negPart (hQ : Q.IsHermitian) :
    hQ.posPart * hQ.negPart = 0 := by
  rw [hQ.posPart_eq_cfc_posPart, hQ.negPart_eq_cfc_negPart]; exact CFC.posPart_mul_negPart Q

/-- Orthogonality of the negative and positive spectral parts: `Q₋ Q₊ = 0`. -/
@[simp] theorem IsHermitian.negPart_mul_posPart (hQ : Q.IsHermitian) :
    hQ.negPart * hQ.posPart = 0 := by
  rw [hQ.posPart_eq_cfc_posPart, hQ.negPart_eq_cfc_negPart]; exact CFC.negPart_mul_posPart Q

/-- Multiplying `Q` on the left by `Q₊` equals `Q₊²`. -/
theorem IsHermitian.mul_posPart_eq_posPart_sq (hQ : Q.IsHermitian) :
    Q * hQ.posPart = hQ.posPart * hQ.posPart := by
  calc Q * hQ.posPart = (hQ.posPart - hQ.negPart) * hQ.posPart := by rw [hQ.posPart_sub_negPart]
    _ = hQ.posPart * hQ.posPart := by rw [sub_mul, hQ.negPart_mul_posPart, sub_zero]

/-- Multiplying `Q` on the right by `Q₊` equals `Q₊²`. -/
theorem IsHermitian.posPart_mul_eq_posPart_sq (hQ : Q.IsHermitian) :
    hQ.posPart * Q = hQ.posPart * hQ.posPart := by
  calc hQ.posPart * Q = hQ.posPart * (hQ.posPart - hQ.negPart) := by rw [hQ.posPart_sub_negPart]
    _ = hQ.posPart * hQ.posPart := by rw [mul_sub, hQ.posPart_mul_negPart, sub_zero]

/-- The positive spectral part of `-Q` is the negative spectral part of `Q`. -/
theorem IsHermitian.posPart_neg (hQ : Q.IsHermitian) : hQ.neg.posPart = hQ.negPart := by
  rw [hQ.neg.posPart_eq_cfc_posPart, hQ.negPart_eq_cfc_negPart, CFC.posPart_neg]

/-- The negative spectral part of `-Q` is the positive spectral part of `Q`. -/
theorem IsHermitian.negPart_neg (hQ : Q.IsHermitian) : hQ.neg.negPart = hQ.posPart := by
  rw [hQ.neg.negPart_eq_cfc_negPart, hQ.posPart_eq_cfc_posPart, CFC.negPart_neg]

@[simp] theorem IsHermitian.posPart_zero : (isHermitian_zero (n := n) (α := ℝ)).posPart = 0 := by
  rw [IsHermitian.posPart_eq_cfc_posPart, CFC.posPart_zero]

@[simp] theorem IsHermitian.negPart_zero : (isHermitian_zero (n := n) (α := ℝ)).negPart = 0 := by
  rw [IsHermitian.negPart_eq_cfc_negPart, CFC.negPart_zero]

/-- The positive square energy is nonnegative. -/
theorem IsHermitian.posSquareEnergy_nonneg (hQ : Q.IsHermitian) : 0 ≤ hQ.posSquareEnergy :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The negative square energy is nonnegative. -/
theorem IsHermitian.negSquareEnergy_nonneg (hQ : Q.IsHermitian) : 0 ≤ hQ.negSquareEnergy :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma IsHermitian.trace_cfc_mul_self (hQ : Q.IsHermitian) (f : ℝ → ℝ) :
    (cfc f Q * cfc f Q).trace = ∑ i, (f (hQ.eigenvalues i)) ^ 2 := by
  rw [← _root_.cfc_mul _ _ Q (Q.finite_real_spectrum.continuousOn _)
    (Q.finite_real_spectrum.continuousOn _), hQ.trace_cfc]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-- The positive square energy equals the squared Frobenius norm `(Q₊ᵀ Q₊).trace`. -/
theorem IsHermitian.posSquareEnergy_eq_trace_posPart_sq (hQ : Q.IsHermitian) :
    hQ.posSquareEnergy = (hQ.posPartᵀ * hQ.posPart).trace := by
  rw [hQ.posPart_transpose, hQ.posPart_def, hQ.trace_cfc_mul_self, hQ.posSquareEnergy_def]

/-- The negative square energy equals the squared Frobenius norm `(Q₋ᵀ Q₋).trace`. -/
theorem IsHermitian.negSquareEnergy_eq_trace_negPart_sq (hQ : Q.IsHermitian) :
    hQ.negSquareEnergy = (hQ.negPartᵀ * hQ.negPart).trace := by
  rw [hQ.negPart_transpose, hQ.negPart_def, hQ.trace_cfc_mul_self, hQ.negSquareEnergy_def]

/-- The positive square energy of `-Q` equals the negative square energy of `Q`. -/
theorem IsHermitian.posSquareEnergy_neg (hQ : Q.IsHermitian) :
    hQ.neg.posSquareEnergy = hQ.negSquareEnergy := by
  rw [hQ.neg.posSquareEnergy_eq_trace_posPart_sq, hQ.posPart_neg,
    ← hQ.negSquareEnergy_eq_trace_negPart_sq]

/-- The negative square energy of `-Q` equals the positive square energy of `Q`. -/
theorem IsHermitian.negSquareEnergy_neg (hQ : Q.IsHermitian) :
    hQ.neg.negSquareEnergy = hQ.posSquareEnergy := by
  rw [hQ.neg.negSquareEnergy_eq_trace_negPart_sq, hQ.negPart_neg,
    ← hQ.posSquareEnergy_eq_trace_posPart_sq]

@[simp] theorem IsHermitian.posSquareEnergy_zero :
    (isHermitian_zero (n := n) (α := ℝ)).posSquareEnergy = 0 := by
  rw [IsHermitian.posSquareEnergy_eq_trace_posPart_sq, IsHermitian.posPart_zero]; simp

@[simp] theorem IsHermitian.negSquareEnergy_zero :
    (isHermitian_zero (n := n) (α := ℝ)).negSquareEnergy = 0 := by
  rw [IsHermitian.negSquareEnergy_eq_trace_negPart_sq, IsHermitian.negPart_zero]; simp

/-- The positive square energy equals `(Qᵀ Q₊).trace`. -/
theorem IsHermitian.posSquareEnergy_eq_trace_mul_posPart (hQ : Q.IsHermitian) :
    hQ.posSquareEnergy = (Qᵀ * hQ.posPart).trace := by
  rw [hQ.posSquareEnergy_eq_trace_posPart_sq, hQ.posPart_transpose, isHermitian_transpose_eq hQ,
    hQ.mul_posPart_eq_posPart_sq]

/-- Pythagorean decomposition of the squared Frobenius norm into positive and negative square
energies: `E₊(Q) + E₋(Q) = (Qᵀ Q).trace`. -/
theorem IsHermitian.posSquareEnergy_add_negSquareEnergy (hQ : Q.IsHermitian) :
    hQ.posSquareEnergy + hQ.negSquareEnergy = (Qᵀ * Q).trace := by
  rw [hQ.posSquareEnergy_eq_trace_posPart_sq, hQ.negSquareEnergy_eq_trace_negPart_sq,
    hQ.posPart_transpose, hQ.negPart_transpose, isHermitian_transpose_eq hQ]
  have hsq : Q * Q = hQ.posPart * hQ.posPart + hQ.negPart * hQ.negPart := by
    calc Q * Q = (hQ.posPart - hQ.negPart) * (hQ.posPart - hQ.negPart) := by
          rw [hQ.posPart_sub_negPart]
      _ = hQ.posPart * hQ.posPart + hQ.negPart * hQ.negPart := by
          rw [sub_mul, mul_sub, mul_sub, hQ.posPart_mul_negPart, hQ.negPart_mul_posPart,
            sub_zero, zero_sub, sub_neg_eq_add]
  rw [hsq, trace_add]

/-- Every squared nonnegative eigenvalue is bounded above by the positive square energy. -/
theorem IsHermitian.sq_eigenvalues_le_posSquareEnergy (hQ : Q.IsHermitian) {i : n}
    (hi : 0 ≤ hQ.eigenvalues i) : (hQ.eigenvalues i) ^ 2 ≤ hQ.posSquareEnergy := by
  rw [hQ.posSquareEnergy_def]
  have hsingle := Finset.single_le_sum (f := fun j ↦ (max (hQ.eigenvalues j) 0) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa only [max_eq_left hi] using hsingle

/-- Positive square energy is invariant under simultaneous row-and-column reindexing. -/
theorem IsHermitian.posSquareEnergy_reindex {m : Type*} [Fintype m] [DecidableEq m]
    (e : n ≃ m) (hQ : Q.IsHermitian) : (hQ.reindex e).posSquareEnergy = hQ.posSquareEnergy := by
  rw [IsHermitian.posSquareEnergy_def, hQ.posSquareEnergy_def]
  have hcp : (Matrix.reindex e e Q).charpoly = Polynomial.X ^ 0 * Q.charpoly := by
    rw [pow_zero, one_mul, Matrix.charpoly_reindex]
  simpa only [zero_smul, zero_add] using
    (hQ.reindex e).sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hQ hcp
      (fun x : ℝ ↦ (max x 0) ^ 2)

/-- Expressing the positive spectral part via the positive-semidefinite square root of `Q * Q`:
`Q₊ = (1 / 2) • (Q + CFC.sqrt (Q * Q))`. -/
theorem IsHermitian.posPart_eq_half_add_sqrt_sq (hQ : Q.IsHermitian) :
    hQ.posPart = (1 / 2 : ℝ) • (Q + CFC.sqrt (Q * Q)) := by
  have habs : CFC.sqrt (Q * Q) = cfc (fun x : ℝ ↦ |x|) Q := by
    have h1 : CFC.sqrt (Q * Q) = CFC.abs Q := by rw [CFC.abs, star_eq_conjTranspose, hQ.eq]
    rw [h1, CFC.abs_eq_cfc_norm Q hQ.isSelfAdjoint]
    exact cfc_congr fun x _ ↦ Real.norm_eq_abs x
  rw [hQ.posPart_def, habs]
  have hadd : Q + cfc (fun x : ℝ ↦ |x|) Q = cfc (fun x : ℝ ↦ x + |x|) Q := by
    calc Q + cfc (fun x : ℝ ↦ |x|) Q = cfc (fun x : ℝ ↦ x) Q + cfc (fun x : ℝ ↦ |x|) Q := by
          rw [cfc_id' ℝ Q hQ.isSelfAdjoint]
      _ = cfc (fun x : ℝ ↦ x + |x|) Q :=
          (_root_.cfc_add (a := Q) (fun x : ℝ ↦ x) (fun x : ℝ ↦ |x|)
            (Q.finite_real_spectrum.continuousOn _) (Q.finite_real_spectrum.continuousOn _)).symm
  rw [hadd, ← cfc_smul (1 / 2 : ℝ) (fun x : ℝ ↦ x + |x|) Q
    (Q.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  simp only [smul_eq_mul]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, abs_of_nonpos hx]; ring
  · rw [max_eq_left hx, abs_of_nonneg hx]; ring

end SpectralPartBasic

/-! ### Variational characterization and Frobenius perturbation bounds -/

section VariationalFrobenius

variable {n : Type*} [Fintype n] [DecidableEq n] {Q R Z : Matrix n n ℝ}

/-- Variational upper bound for positive square energy over the positive-semidefinite cone:
for every positive-semidefinite `Z`, `2 tr(Qᵀ Z) - tr(Zᵀ Z) ≤ E₊(Q)`. -/
theorem IsHermitian.two_mul_trace_sub_le_posSquareEnergy (hQ : Q.IsHermitian)
    (hZ : Z.PosSemidef) : 2 * (Qᵀ * Z).trace - (Zᵀ * Z).trace ≤ hQ.posSquareEnergy := by
  have hD := trace_transpose_mul_self_nonneg (hQ.posPart - Z)
  have hD_expand : ((hQ.posPart - Z)ᵀ * (hQ.posPart - Z)).trace =
      hQ.posSquareEnergy - 2 * (hQ.posPartᵀ * Z).trace + (Zᵀ * Z).trace := by
    rw [sub_eq_add_neg, trace_sq_add_symm hQ.posPart_isHermitian hZ.1.neg,
      ← hQ.posSquareEnergy_eq_trace_posPart_sq, transpose_neg, mul_neg, neg_mul, mul_neg,
      neg_neg, trace_neg]
    ring
  have hneg := trace_transpose_mul_nonneg_of_posSemidef hQ.negPart_posSemidef hZ
  have hQZ : (Qᵀ * Z).trace = (hQ.posPartᵀ * Z).trace - (hQ.negPartᵀ * Z).trace := by
    rw [isHermitian_transpose_eq hQ, hQ.posPart_transpose, hQ.negPart_transpose]
    calc (Q * Z).trace = ((hQ.posPart - hQ.negPart) * Z).trace := by rw [hQ.posPart_sub_negPart]
      _ = (hQ.posPart * Z).trace - (hQ.negPart * Z).trace := by rw [sub_mul, trace_sub]
  linarith

/-- Variational attainment: `E₊(Q)` is the greatest value of `2 tr(Qᵀ Z) - tr(Zᵀ Z)` over all
real positive-semidefinite matrices `Z`, attained at `Z = hQ.posPart`. -/
theorem IsHermitian.isGreatest_posSquareEnergy_psd (hQ : Q.IsHermitian) :
    IsGreatest
      {r : ℝ | ∃ Z : Matrix n n ℝ, Z.PosSemidef ∧ r = 2 * (Qᵀ * Z).trace - (Zᵀ * Z).trace}
      hQ.posSquareEnergy := by
  refine ⟨⟨hQ.posPart, hQ.posPart_posSemidef, ?_⟩, ?_⟩
  · rw [← hQ.posSquareEnergy_eq_trace_mul_posPart, ← hQ.posSquareEnergy_eq_trace_posPart_sq]; ring
  · rintro r ⟨Z, hZ, rfl⟩; exact hQ.two_mul_trace_sub_le_posSquareEnergy hZ

/-- Rayleigh-type quotient bound: for positive-semidefinite `Z` with nonnegative trace pairing
`0 ≤ (Qᵀ * Z).trace` and positive squared Frobenius norm `0 < (Zᵀ * Z).trace`,
`((Qᵀ * Z).trace) ^ 2 / (Zᵀ * Z).trace ≤ E₊(Q)`. -/
theorem IsHermitian.sq_trace_div_le_posSquareEnergy (hQ : Q.IsHermitian) (hZ : Z.PosSemidef)
    (hQZ : 0 ≤ (Qᵀ * Z).trace) (hZpos : 0 < (Zᵀ * Z).trace) :
    ((Qᵀ * Z).trace) ^ 2 / (Zᵀ * Z).trace ≤ hQ.posSquareEnergy := by
  set t : ℝ := (Qᵀ * Z).trace / (Zᵀ * Z).trace
  have h := hQ.two_mul_trace_sub_le_posSquareEnergy (hZ.smul (div_nonneg hQZ hZpos.le))
  rw [Matrix.mul_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  have hEq : 2 * (t * (Qᵀ * Z).trace) - t * (t * (Zᵀ * Z).trace) =
      ((Qᵀ * Z).trace) ^ 2 / (Zᵀ * Z).trace := by
    simp only [t]; field_simp [hZpos.ne']; ring
  rwa [hEq] at h

/-- Quadratic perturbation upper bound for positive square energy under Hermitian addition:
`E₊(Q + R) ≤ E₊(Q) + 2 tr(Q₊ᵀ R) + tr(Rᵀ R)`. -/
theorem IsHermitian.posSquareEnergy_add_le (hQ : Q.IsHermitian) (hR : R.IsHermitian) :
    (hQ.add hR).posSquareEnergy ≤
      hQ.posSquareEnergy + 2 * (hQ.posPartᵀ * R).trace + (Rᵀ * R).trace := by
  set P := (hQ.add hR).posPart
  set M := (hQ.add hR).negPart
  have hsplit : hQ.posPart + R = P + (hQ.negPart - M) := by
    have h1 : Q + R = P - M := (hQ.add hR).posPart_sub_negPart.symm
    rw [← hQ.posPart_sub_negPart] at h1
    ext i j; have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢; linarith
  have hlhs := trace_sq_add_symm hQ.posPart_isHermitian hR
  rw [← hQ.posSquareEnergy_eq_trace_posPart_sq] at hlhs
  have hrhs := trace_sq_add_symm (hQ.add hR).posPart_isHermitian
    (hQ.negPart_isHermitian.sub (hQ.add hR).negPart_isHermitian)
  rw [← (hQ.add hR).posSquareEnergy_eq_trace_posPart_sq] at hrhs
  have hPM : (Pᵀ * M).trace = 0 := by
    rw [(hQ.add hR).posPart_transpose, (hQ.add hR).posPart_mul_negPart, trace_zero]
  have hPsub : (Pᵀ * (hQ.negPart - M)).trace = (Pᵀ * hQ.negPart).trace := by
    rw [mul_sub, trace_sub, hPM, sub_zero]
  have hPN := trace_transpose_mul_nonneg_of_posSemidef
    (hQ.add hR).posPart_posSemidef hQ.negPart_posSemidef
  have hNM := trace_transpose_mul_self_nonneg (hQ.negPart - M)
  have heq : ((hQ.posPart + R)ᵀ * (hQ.posPart + R)).trace =
      ((P + (hQ.negPart - M))ᵀ * (P + (hQ.negPart - M))).trace := by rw [hsplit]
  linarith

/-- Frobenius 1-Lipschitz bound for the square root of positive square energy:
`|√E₊(Q) - √E₊(R)| ≤ ‖Q - R‖_F`. -/
theorem IsHermitian.abs_sqrt_posSquareEnergy_sub_le (hQ : Q.IsHermitian) (hR : R.IsHermitian) :
    |Real.sqrt hQ.posSquareEnergy - Real.sqrt hR.posSquareEnergy| ≤
      Real.sqrt (((Q - R)ᵀ * (Q - R)).trace) := by
  have hstep : ∀ {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian),
      Real.sqrt hA.posSquareEnergy - Real.sqrt hB.posSquareEnergy ≤
        Real.sqrt (((A - B)ᵀ * (A - B)).trace) := by
    intro A B hA hB
    have hD : (A - B).IsHermitian := hA.sub hB
    have hadd := hB.posSquareEnergy_add_le hD
    have hEq : (hB.add hD).posSquareEnergy = hA.posSquareEnergy := by
      have : B + (A - B) = A := add_sub_cancel B A; congr 1
    rw [hEq] at hadd
    have hcs : (hB.posPartᵀ * (A - B)).trace ≤
        Real.sqrt hB.posSquareEnergy * Real.sqrt (((A - B)ᵀ * (A - B)).trace) := by
      rw [hB.posSquareEnergy_eq_trace_posPart_sq]
      exact trace_transpose_mul_le_sqrt_mul_sqrt hB.posPart (A - B)
    have hsq : hA.posSquareEnergy ≤
        (Real.sqrt hB.posSquareEnergy + Real.sqrt (((A - B)ᵀ * (A - B)).trace)) ^ 2 := by
      have hBsq := Real.sq_sqrt hB.posSquareEnergy_nonneg
      have hDsq := Real.sq_sqrt (trace_transpose_mul_self_nonneg (A - B))
      nlinarith
    linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩]
  rw [abs_sub_le_iff]
  refine ⟨hstep hQ hR, ?_⟩
  have hsymm : ((R - Q)ᵀ * (R - Q)).trace = ((Q - R)ᵀ * (Q - R)).trace := by
    rw [← neg_sub Q R, transpose_neg, neg_mul, mul_neg, neg_neg]
  rw [← hsymm]; exact hstep hR hQ

end VariationalFrobenius

/-! ### Partition Gram deficit identity for positive-semidefinite matrices -/

section PartitionGram

variable {V : Type*} [Fintype V]

private lemma dotProduct_mulVec_indicator {W : Type*} [Fintype W] (R : Matrix W V ℝ)
    {k : ℕ} (c : V → Fin k) (i j : Fin k) :
    dotProduct (R *ᵥ fun v ↦ if c v = i then (1 : ℝ) else 0)
      (R *ᵥ fun v ↦ if c v = j then (1 : ℝ) else 0) =
      ∑ u, ∑ v, if c u = i ∧ c v = j then (Rᵀ * R) u v else 0 := by
  rw [mulVec_dotProduct_mulVec]
  simp only [dotProduct, mulVec]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hu : c u = i <;> by_cases hv : c v = j <;> simp [hu, hv]

/-- For a Gram matrix `M = Rᵀ * R` and any partition `c : V → Fin k`, the sum of within-class
entries equals the sum of squared Euclidean norms of the class Gram vectors `R *ᵥ 1_{c = i}`. -/
theorem sum_eq_of_gram_partition {W : Type*} [Fintype W] (R : Matrix W V ℝ)
    {k : ℕ} (c : V → Fin k) :
    ∑ u, ∑ v, (if c u = c v then (Rᵀ * R) u v else 0) =
      ∑ i : Fin k,
        dotProduct (R *ᵥ fun v ↦ if c v = i then (1 : ℝ) else 0)
          (R *ᵥ fun v ↦ if c v = i then (1 : ℝ) else 0) := by
  simp_rw [dotProduct_mulVec_indicator R c]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : c u = c v
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    have hne : ¬(c u = i ∧ c v = i) := fun ⟨h1, h2⟩ ↦ huv (h1.trans h2.symm)
    simp [hne]

/-- For a real positive-semidefinite matrix `M` and partition `c : V → Fin k`, the within-class
sum equals `∑ i, (g i) ⬝ᵥ (g i)` where `g i = CFC.sqrt M *ᵥ 1_{c = i}`. -/
theorem sum_eq_of_posSemidef_partition {M : Matrix V V ℝ} (hM : M.PosSemidef)
    {k : ℕ} (c : V → Fin k) :
    have : DecidableEq V := Classical.decEq V
    ∑ u, ∑ v, (if c u = c v then M u v else 0) =
      ∑ i : Fin k,
        dotProduct (CFC.sqrt M *ᵥ fun v ↦ if c v = i then (1 : ℝ) else 0)
          (CFC.sqrt M *ᵥ fun v ↦ if c v = i then (1 : ℝ) else 0) := by
  classical
  have hRsq := sqrt_transpose_mul_self hM; dsimp only at hRsq
  simpa only [hRsq] using sum_eq_of_gram_partition (CFC.sqrt M) c

/-- Exact Gram deficit identity for a Gram matrix `M = Rᵀ * R` and partition `c : V → Fin k`
(`0 < k`): `(1 - 1 / k) ∑_{u,v} M u v - ∑_{c u ≠ c v} M u v = (1 / (2 k)) ∑_{i,j} ‖g i - g j‖²`. -/
theorem partition_gram_deficit_of_gram {W : Type*} [Fintype W] (R : Matrix W V ℝ)
    {k : ℕ} (hk : 0 < k) (c : V → Fin k) :
    let g : Fin k → W → ℝ := fun i ↦ R *ᵥ fun v ↦ if c v = i then (1 : ℝ) else 0
    (1 - 1 / (k : ℝ)) * (∑ u, ∑ v, (Rᵀ * R) u v) -
        (∑ u, ∑ v, if c u ≠ c v then (Rᵀ * R) u v else 0) =
      (1 / (2 * (k : ℝ))) * ∑ i : Fin k, ∑ j : Fin k, dotProduct (g i - g j) (g i - g j) := by
  intro g
  have hdiag := (sum_eq_of_gram_partition R c).symm
  have htotal : ∑ i : Fin k, ∑ j : Fin k, dotProduct (g i) (g j) = ∑ u, ∑ v, (Rᵀ * R) u v := by
    simp_rw [g, dotProduct_mulVec_indicator R c]
    have hinner (i : Fin k) :
        (∑ j : Fin k, ∑ u, ∑ v, if c u = i ∧ c v = j then (Rᵀ * R) u v else 0) =
          ∑ u, ∑ v, if c u = i then (Rᵀ * R) u v else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ by
        by_cases hu : c u = i <;> simp [hu]
    simp_rw [hinner]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ by simp
  have hsplit : (∑ u, ∑ v, if c u = c v then (Rᵀ * R) u v else 0) +
      (∑ u, ∑ v, if c u ≠ c v then (Rᵀ * R) u v else 0) = ∑ u, ∑ v, (Rᵀ * R) u v := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ by
      by_cases h : c u = c v <;> simp [h]
  have hexpand : ∑ i : Fin k, ∑ j : Fin k, dotProduct (g i - g j) (g i - g j) =
      2 * (k : ℝ) * (∑ i : Fin k, dotProduct (g i) (g i)) -
        2 * ∑ i : Fin k, ∑ j : Fin k, dotProduct (g i) (g j) := by
    have hterm (i j : Fin k) : dotProduct (g i - g j) (g i - g j) =
        dotProduct (g i) (g i) - 2 * dotProduct (g i) (g j) + dotProduct (g j) (g j) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (g j) (g i)]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hexpand, hdiag, htotal]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hk_ne]; nlinarith

/-- Exact Gram deficit identity for a partition `c : V → Fin k` (`0 < k`) of a real
positive-semidefinite matrix `M` with class Gram vectors `g i = CFC.sqrt M *ᵥ 1_{c = i}`. -/
theorem partition_gram_deficit_of_posSemidef {M : Matrix V V ℝ} (hM : M.PosSemidef)
    {k : ℕ} (hk : 0 < k) (c : V → Fin k) :
    have : DecidableEq V := Classical.decEq V
    let g : Fin k → V → ℝ := fun i ↦ CFC.sqrt M *ᵥ fun v ↦ if c v = i then (1 : ℝ) else 0
    (1 - 1 / (k : ℝ)) * (∑ u, ∑ v, M u v) -
        (∑ u, ∑ v, if c u ≠ c v then M u v else 0) =
      (1 / (2 * (k : ℝ))) * ∑ i : Fin k, ∑ j : Fin k, dotProduct (g i - g j) (g i - g j) := by
  classical
  have hRsq := sqrt_transpose_mul_self hM; dsimp only at hRsq
  simpa only [hRsq] using partition_gram_deficit_of_gram (CFC.sqrt M) hk c

/-- Partition bound for real positive-semidefinite matrices: for any `c : V → Fin k` (`0 < k`),
the sum of cross-class entries is at most `(1 - 1 / k)` times the total entry sum. -/
theorem sum_ne_le_of_posSemidef {M : Matrix V V ℝ} (hM : M.PosSemidef)
    {k : ℕ} (hk : 0 < k) (c : V → Fin k) :
    ∑ u, ∑ v, (if c u ≠ c v then M u v else 0) ≤ (1 - 1 / (k : ℝ)) * ∑ u, ∑ v, M u v := by
  classical
  have hid := partition_gram_deficit_of_posSemidef hM hk c; dsimp only at hid
  set g : Fin k → V → ℝ := fun i ↦ CFC.sqrt M *ᵥ fun v ↦ if c v = i then (1 : ℝ) else 0
  have hnonneg : 0 ≤ (1 / (2 * (k : ℝ))) *
      ∑ i : Fin k, ∑ j : Fin k, dotProduct (g i - g j) (g i - g j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  linarith

end PartitionGram

/-! ### Rank-one positive part under codimension-one negative semidefiniteness -/

section RankOnePositivePart

variable {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}

private lemma IsHermitian.unique_pos_eigenvalue_of_negSemidef_on_ker (hQ : Q.IsHermitian)
    {w : n → ℝ} (hw : ∀ y, dotProduct w y = 0 → dotProduct y (Q *ᵥ y) ≤ 0)
    {i j : n} (hi : 0 < hQ.eigenvalues i) (hj : 0 < hQ.eigenvalues j) : i = j := by
  by_contra hij
  set vi : n → ℝ := ⇑(hQ.eigenvectorBasis i); set vj : n → ℝ := ⇑(hQ.eigenvectorBasis j)
  have hnorm (k : n) : dotProduct ⇑(hQ.eigenvectorBasis k) ⇑(hQ.eigenvectorBasis k) = 1 := by
    have h1 := hQ.eigenvectorBasis.inner_eq_one k
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  have hvij : dotProduct vi vj = 0 := by
    have horth := hQ.eigenvectorBasis.orthonormal.2 hij; dsimp only at horth
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
  have hQvi : Q *ᵥ vi = hQ.eigenvalues i • vi := hQ.mulVec_eigenvectorBasis i
  have hQvj : Q *ᵥ vj = hQ.eigenvalues j • vj := hQ.mulVec_eigenvectorBasis j
  by_cases hwi : dotProduct w vi = 0
  · have hle := hw vi hwi
    rw [hQvi, dotProduct_smul, smul_eq_mul, hnorm i, mul_one] at hle; linarith
  · set a := dotProduct w vj; set b := dotProduct w vi; set y : n → ℝ := a • vi - b • vj
    have hwy : dotProduct w y = 0 := by
      simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, a, b]; ring
    have hle := hw y hwy
    have hQy : Q *ᵥ y = (a * hQ.eigenvalues i) • vi - (b * hQ.eigenvalues j) • vj := by
      simp only [y, mulVec_sub, mulVec_smul, hQvi, hQvj, smul_smul]
    have hquad : dotProduct y (Q *ᵥ y) =
        a ^ 2 * hQ.eigenvalues i + b ^ 2 * hQ.eigenvalues j := by
      rw [hQy]; have hvi_n : dotProduct vi vi = 1 := hnorm i
      have hvj_n : dotProduct vj vj = 1 := hnorm j
      simp only [y, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hvi_n, hvj_n, hvij, dotProduct_comm vj vi]
      ring
    nlinarith [mul_nonneg (sq_nonneg a) hi.le, mul_pos (sq_pos_of_ne_zero hwi) hj]

private lemma IsHermitian.exists_unique_pos_eigenvector_of_negSemidef_on_ker (hQ : Q.IsHermitian)
    {w x : n → ℝ} {μ : ℝ} (hw : ∀ y, dotProduct w y = 0 → dotProduct y (Q *ᵥ y) ≤ 0)
    (hμ : 0 < μ) (hx : dotProduct x x = 1) (hQx : Q *ᵥ x = μ • x) :
    ∃ i₀ : n, hQ.eigenvalues i₀ = μ ∧ (∀ i, i ≠ i₀ → hQ.eigenvalues i ≤ 0) ∧
      ∃ c : ℝ, c ^ 2 = 1 ∧ x = c • ⇑(hQ.eigenvectorBasis i₀) := by
  set X : EuclideanSpace ℝ n := WithLp.toLp 2 x
  set c : n → ℝ := fun i ↦ ⟪hQ.eigenvectorBasis i, X⟫_ℝ
  have hX_norm : ∑ i, (c i) ^ 2 = 1 := by
    have hnorm : ‖X‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simpa [X] using hx
    simpa only [c, Real.norm_eq_abs, sq_abs, hnorm] using
      hQ.eigenvectorBasis.sum_sq_norm_inner_right X
  have hmul : ∀ i, (hQ.eigenvalues i - μ) * c i = 0 := by
    intro i
    have hsymm := isSymmetric_toEuclideanLin_iff.mpr hQ (hQ.eigenvectorBasis i) X
    have h2 : Q.toEuclideanLin X = μ • X := by
      ext j; simpa [X, toEuclideanLin, toLpLin_apply] using congrFun hQx j
    rw [hQ.toEuclideanLin_eigenvectorBasis i, h2, inner_smul_left, inner_smul_right] at hsymm
    simp only [conj_trivial, RCLike.ofReal_real_eq_id, id_eq] at hsymm
    change (hQ.eigenvalues i - μ) * ⟪hQ.eigenvectorBasis i, X⟫_ℝ = 0; linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, c i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : ∑ i, (c i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    linarith
  have heig : hQ.eigenvalues i₀ = μ := by
    rcases mul_eq_zero.mp (hmul i₀) with hsub | hc0
    · linarith
    · exact absurd hc0 hi₀
  have hother : ∀ i, i ≠ i₀ → hQ.eigenvalues i ≤ 0 := fun i hi ↦ by
    by_contra hpos; push Not at hpos
    exact hi (hQ.unique_pos_eigenvalue_of_negSemidef_on_ker hw hpos (heig ▸ hμ))
  have hc_other : ∀ i, i ≠ i₀ → c i = 0 := fun i hi ↦ by
    rcases mul_eq_zero.mp (hmul i) with hsub | hc0
    · linarith [hother i hi]
    · exact hc0
  have hc_sq : (c i₀) ^ 2 = 1 := by
    rw [← hX_norm]; symm; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hc_other i (Finset.ne_of_mem_erase hi)]
    linarith
  have hX_eq : X = c i₀ • hQ.eigenvectorBasis i₀ := by
    rw [← hQ.eigenvectorBasis.sum_repr' X, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, c i • hQ.eigenvectorBasis i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hc_other i (Finset.ne_of_mem_erase hi)]
    simp only [c, hrest, add_zero]
  refine ⟨i₀, heig, hother, c i₀, hc_sq, ?_⟩
  ext j; simpa [X] using congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp j) hX_eq

/-- If a real Hermitian matrix `Q` is negative semidefinite on a hyperplane `{y | w ⬝ᵥ y = 0}` and
admits a unit eigenvector `x` with positive eigenvalue `μ > 0`, then `E₊(Q) = μ²`. -/
theorem IsHermitian.posSquareEnergy_eq_sq_of_negSemidef_on_ker (hQ : Q.IsHermitian)
    {w x : n → ℝ} {μ : ℝ} (hw : ∀ y, dotProduct w y = 0 → dotProduct y (Q *ᵥ y) ≤ 0)
    (hμ : 0 < μ) (hx : dotProduct x x = 1) (hQx : Q *ᵥ x = μ • x) :
    hQ.posSquareEnergy = μ ^ 2 := by
  obtain ⟨i₀, heig, hother, -, -, -⟩ :=
    hQ.exists_unique_pos_eigenvector_of_negSemidef_on_ker hw hμ hx hQx
  rw [hQ.posSquareEnergy_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, (max (hQ.eigenvalues i) 0) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [max_eq_right (hother i (Finset.ne_of_mem_erase hi))]; simp
  rw [hrest, add_zero, heig, max_eq_left hμ.le]

/-- If a real Hermitian matrix `Q` is negative semidefinite on a hyperplane `{y | w ⬝ᵥ y = 0}` and
admits a unit eigenvector `x` with positive eigenvalue `μ > 0`, then its positive spectral part is
rank one: `Q₊ = μ • vecMulVec x x`. -/
theorem IsHermitian.posPart_eq_smul_vecMulVec_of_negSemidef_on_ker (hQ : Q.IsHermitian)
    {w x : n → ℝ} {μ : ℝ} (hw : ∀ y, dotProduct w y = 0 → dotProduct y (Q *ᵥ y) ≤ 0)
    (hμ : 0 < μ) (hx : dotProduct x x = 1) (hQx : Q *ᵥ x = μ • x) :
    hQ.posPart = μ • Matrix.vecMulVec x x := by
  obtain ⟨i₀, heig, hother, c, hc_sq, hx_eq⟩ :=
    hQ.exists_unique_pos_eigenvector_of_negSemidef_on_ker hw hμ hx hQx
  ext a b
  rw [IsHermitian.posPart, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  simp only [mul_diagonal, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, star_apply,
    star_trivial, hx_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hrest : ∑ i ∈ Finset.univ.erase i₀,
      ((hQ.eigenvectorUnitary : Matrix n n ℝ) a i * max (hQ.eigenvalues i) 0) *
        (hQ.eigenvectorUnitary : Matrix n n ℝ) b i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [max_eq_right (hother i (Finset.ne_of_mem_erase hi))]; ring
  rw [hrest, add_zero, heig, max_eq_left hμ.le,
    hQ.eigenvectorUnitary_apply a i₀, hQ.eigenvectorUnitary_apply b i₀]
  calc (hQ.eigenvectorBasis i₀ a * μ) * hQ.eigenvectorBasis i₀ b
      = μ * 1 * hQ.eigenvectorBasis i₀ a * hQ.eigenvectorBasis i₀ b := by ring
    _ = μ * c ^ 2 * hQ.eigenvectorBasis i₀ a * hQ.eigenvectorBasis i₀ b := by rw [hc_sq]
    _ = μ * (c * hQ.eigenvectorBasis i₀ a * (c * hQ.eigenvectorBasis i₀ b)) := by ring

end RankOnePositivePart

/-! ### Off-diagonal block symmetric matrices and top singular value bounds -/

section OffDiagonalBlockBasic

variable {m n : Type*}

/-- A real off-diagonal symmetric block matrix `fromBlocks 0 B Bᵀ 0` is Hermitian. -/
theorem isHermitian_fromBlocks_zero_offDiag (B : Matrix m n ℝ) :
    (Matrix.fromBlocks (0 : Matrix m m ℝ) B Bᵀ (0 : Matrix n n ℝ)).IsHermitian := by
  ext (i | i) (j | j) <;> simp

private lemma posSemidef_fromBlocks_diag [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) D).PosSemidef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  have hH : (Matrix.fromBlocks A 0 0 D).IsHermitian := by
    simp [IsHermitian, fromBlocks_transpose, isHermitian_transpose_eq hA.1,
      isHermitian_transpose_eq hD.1]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  have h1 : star x ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ x =
      dotProduct (x ∘ Sum.inl) (A *ᵥ (x ∘ Sum.inl)) +
        dotProduct (x ∘ Sum.inr) (D *ᵥ (x ∘ Sum.inr)) := by
    simp only [star_trivial, dotProduct, Fintype.sum_sum_type, mulVec,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, Function.comp_apply]
  rw [h1]
  exact add_nonneg (by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
    (by simpa [star_trivial] using hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

end OffDiagonalBlockBasic

section OffDiagonalBlock

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Explicit positive spectral part of `A₀ = fromBlocks 0 B Bᵀ 0`:
`(A₀)₊ = (1 / 2) • fromBlocks (CFC.sqrt (B * Bᵀ)) B Bᵀ (CFC.sqrt (Bᵀ * B))`. -/
theorem posPart_fromBlocks_zero_offDiag (B : Matrix m n ℝ) :
    (isHermitian_fromBlocks_zero_offDiag B).posPart =
      (1 / 2 : ℝ) • Matrix.fromBlocks (CFC.sqrt (B * Bᵀ)) B Bᵀ (CFC.sqrt (Bᵀ * B)) := by
  set A₀ := Matrix.fromBlocks (0 : Matrix m m ℝ) B Bᵀ (0 : Matrix n n ℝ)
  set S := Matrix.fromBlocks (CFC.sqrt (B * Bᵀ)) (0 : Matrix m n ℝ)
    (0 : Matrix n m ℝ) (CFC.sqrt (Bᵀ * B))
  have hBBt : (B * Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B
  have hBtB : (Bᵀ * B).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  have hS_psd : S.PosSemidef :=
    posSemidef_fromBlocks_diag (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _))
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _))
  have hS_sq : S * S = A₀ * A₀ := by
    simp [S, A₀, fromBlocks_multiply, CFC.sqrt_mul_sqrt_self (B * Bᵀ) hBBt.nonneg,
      CFC.sqrt_mul_sqrt_self (Bᵀ * B) hBtB.nonneg]
  have hsqrt : CFC.sqrt (A₀ * A₀) = S :=
    (CFC.sqrt_eq_iff (A₀ * A₀) S
      (isHermitian_fromBlocks_zero_offDiag B).posSemidef_mul_self.nonneg hS_psd.nonneg).mpr hS_sq
  rw [(isHermitian_fromBlocks_zero_offDiag B).posPart_eq_half_add_sqrt_sq, hsqrt]
  congr 1; simp [S, fromBlocks_add]

/-- The positive square energy of `fromBlocks 0 B Bᵀ 0` equals the squared Frobenius norm
`∑ i, ∑ j, (B i j) ^ 2` of `B`. -/
theorem posSquareEnergy_fromBlocks_zero_offDiag (B : Matrix m n ℝ) :
    (isHermitian_fromBlocks_zero_offDiag B).posSquareEnergy = ∑ i, ∑ j, (B i j) ^ 2 := by
  set A₀ := Matrix.fromBlocks (0 : Matrix m m ℝ) B Bᵀ (0 : Matrix n n ℝ)
  have hA₀ := isHermitian_fromBlocks_zero_offDiag B
  rw [hA₀.posSquareEnergy_eq_trace_mul_posPart, isHermitian_transpose_eq hA₀,
    posPart_fromBlocks_zero_offDiag, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have hmul : A₀ * Matrix.fromBlocks (CFC.sqrt (B * Bᵀ)) B Bᵀ (CFC.sqrt (Bᵀ * B)) =
      Matrix.fromBlocks (B * Bᵀ) (B * CFC.sqrt (Bᵀ * B))
        (Bᵀ * CFC.sqrt (B * Bᵀ)) (Bᵀ * B) := by simp [A₀, fromBlocks_multiply]
  have htr : (Matrix.fromBlocks (B * Bᵀ) (B * CFC.sqrt (Bᵀ * B))
      (Bᵀ * CFC.sqrt (B * Bᵀ)) (Bᵀ * B)).trace = (B * Bᵀ).trace + (Bᵀ * B).trace := by
    simp [trace, diag_apply, Fintype.sum_sum_type]
  rw [hmul, htr, trace_mul_transpose_self_eq_sum_sq, trace_transpose_mul_self_eq_sum_sq]; ring

/-- Spectral remainder bound for `CFC.sqrt M - σ⁻¹ • M`: if `M` is real positive semidefinite
with top eigenvalue `σ ^ 2` (`σ > 0`), then
`((CFC.sqrt M - σ⁻¹ • M)ᵀ * (CFC.sqrt M - σ⁻¹ • M)).trace ≤ M.trace - σ ^ 2`. -/
theorem PosSemidef.trace_sq_sqrt_sub_inv_smul_le {M : Matrix m m ℝ} (hM : M.PosSemidef)
    {σ : ℝ} (hσ : 0 < σ)
    (hle : ∀ i, hM.1.eigenvalues i ≤ σ ^ 2) (hex : ∃ i₀, hM.1.eigenvalues i₀ = σ ^ 2) :
    ((CFC.sqrt M - σ⁻¹ • M)ᵀ * (CFC.sqrt M - σ⁻¹ • M)).trace ≤ M.trace - σ ^ 2 := by
  have hsqrt_cfc : CFC.sqrt M = cfc Real.sqrt M := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ M hM.nonneg]
    refine cfc_congr fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := (Set.ext_iff.mp hM.1.spectrum_real_eq_range_eigenvalues x).mp hx
    simp [Real.coe_toNNReal _ (hM.eigenvalues_nonneg i)]
  have hR_cfc : CFC.sqrt M - σ⁻¹ • M = cfc (fun x : ℝ ↦ Real.sqrt x - σ⁻¹ * x) M := by
    have hsm : σ⁻¹ • M = cfc (fun x : ℝ ↦ σ⁻¹ * x) M := by
      conv_lhs => rw [← cfc_id' ℝ M hM.1.isSelfAdjoint]
      rw [← cfc_smul σ⁻¹ (fun x : ℝ ↦ x) M (M.finite_real_spectrum.continuousOn _)]; rfl
    rw [hsqrt_cfc, hsm, ← _root_.cfc_sub (a := M) _ _ (M.finite_real_spectrum.continuousOn _)
      (M.finite_real_spectrum.continuousOn _)]
  have hRt : (CFC.sqrt M - σ⁻¹ • M)ᵀ = CFC.sqrt M - σ⁻¹ • M := by
    have h1 := sqrt_transpose_eq M; dsimp only at h1
    rw [transpose_sub, transpose_smul, h1, isHermitian_transpose_eq hM.1]
  rw [hRt, hR_cfc, ← _root_.cfc_mul _ _ M (M.finite_real_spectrum.continuousOn _)
    (M.finite_real_spectrum.continuousOn _), hM.1.trace_cfc, hM.1.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  obtain ⟨i₀, hi₀⟩ := hex
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hi₀_term : (Real.sqrt (hM.1.eigenvalues i₀) - σ⁻¹ * hM.1.eigenvalues i₀) *
      (Real.sqrt (hM.1.eigenvalues i₀) - σ⁻¹ * hM.1.eigenvalues i₀) = 0 := by
    rw [hi₀, Real.sqrt_sq hσ.le]; field_simp [hσ.ne']; ring
  rw [hi₀_term, zero_add, hi₀, add_sub_cancel_left]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set s := Real.sqrt (hM.1.eigenvalues i)
  have hs_sq : s ^ 2 = hM.1.eigenvalues i := Real.sq_sqrt (hM.eigenvalues_nonneg i)
  have hs_le : s ≤ σ := by rw [← Real.sqrt_sq hσ.le]; exact Real.sqrt_le_sqrt (hle i)
  have hfac : (s - σ⁻¹ * s ^ 2) * (s - σ⁻¹ * s ^ 2) = s ^ 2 * (1 - s / σ) ^ 2 := by
    field_simp [hσ.ne']
  rw [← hs_sq, hfac]
  have h1 : 0 ≤ s / σ := div_nonneg (Real.sqrt_nonneg _) hσ.le
  have h2 : s / σ ≤ 1 := (div_le_one hσ).mpr hs_le
  have hsq : (1 - s / σ) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg s]

private lemma IsHermitian.dotProduct_mulVec_le_mul_dotProduct {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {C : ℝ} (hC : ∀ i, hA.eigenvalues i ≤ C) (v : n → ℝ) :
    dotProduct v (A *ᵥ v) ≤ C * dotProduct v v := by
  set V : EuclideanSpace ℝ n := WithLp.toLp 2 v
  set c : n → ℝ := fun i ↦ ⟪hA.eigenvectorBasis i, V⟫_ℝ
  have hquad : dotProduct v (A *ᵥ v) = ∑ i, hA.eigenvalues i * (c i) ^ 2 := by
    have h1 : dotProduct v (A *ᵥ v) = ⟪V, A.toEuclideanLin V⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    rw [h1]; conv_lhs => rw [← hA.eigenvectorBasis.sum_repr' V]
    simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using
      hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  have hnorm : dotProduct v v = ∑ i, (c i) ^ 2 := by
    have h1 : ‖V‖ ^ 2 = dotProduct v v := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; rfl
    simpa only [c, Real.norm_eq_abs, sq_abs, h1] using
      (hA.eigenvectorBasis.sum_sq_norm_inner_right V).symm
  rw [hquad, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hC i) (sq_nonneg _)

/-- Top singular value existence and average-entry lower bound for a nonzero real rectangular
matrix: if `0 < ∑ i, ∑ j, (B i j) ^ 2`, then there exists `σ > 0` whose square is the common
maximum eigenvalue of `B * Bᴴ` and `Bᴴ * B` and which bounds the normalized entry sum
`(∑ i, ∑ j, B i j) / √(|m| · |n|) ≤ σ`. -/
theorem exists_top_singularValue_of_sum_sq_pos (B : Matrix m n ℝ)
    (hB : 0 < ∑ i, ∑ j, (B i j) ^ 2) :
    ∃ σ : ℝ, 0 < σ ∧
      (∀ i, (posSemidef_self_mul_conjTranspose B).1.eigenvalues i ≤ σ ^ 2) ∧
      (∃ i₀, (posSemidef_self_mul_conjTranspose B).1.eigenvalues i₀ = σ ^ 2) ∧
      (∀ j, (posSemidef_conjTranspose_mul_self B).1.eigenvalues j ≤ σ ^ 2) ∧
      (∃ j₀, (posSemidef_conjTranspose_mul_self B).1.eigenvalues j₀ = σ ^ 2) ∧
      (∑ i, ∑ j, B i j) / Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) ≤ σ := by
  have hm_ne : Nonempty m := by by_contra h; have : IsEmpty m := not_nonempty_iff.mp h; simp at hB
  have hn_ne : Nonempty n := by by_contra h; have : IsEmpty n := not_nonempty_iff.mp h; simp at hB
  set hM₁ := posSemidef_self_mul_conjTranspose B; set hM₂ := posSemidef_conjTranspose_mul_self B
  obtain ⟨i₀, -, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ hM₁.1.eigenvalues Finset.univ_nonempty
  set μ : ℝ := hM₁.1.eigenvalues i₀
  have hμ_pos : 0 < μ := by
    by_contra hle; push Not at hle
    have hsum_le : ∑ i, hM₁.1.eigenvalues i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ (hi₀_max i (Finset.mem_univ i)).trans hle
    have htr := hM₁.1.trace_eq_sum_eigenvalues; simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    rw [← htr, conjTranspose_eq_transpose_of_trivial, trace_mul_transpose_self_eq_sum_sq] at hsum_le
    linarith
  set σ : ℝ := Real.sqrt μ; have hσ_sq : σ ^ 2 = μ := Real.sq_sqrt hμ_pos.le
  have hspec := filter_map_eigenvalues_conjTranspose_mul_self B
  have hle₁ : ∀ i, hM₁.1.eigenvalues i ≤ σ ^ 2 := fun i ↦ hσ_sq ▸ hi₀_max i (Finset.mem_univ i)
  have hex₂ : ∃ j₀, hM₂.1.eigenvalues j₀ = σ ^ 2 := by
    have hmem₁ : μ ∈
        (Finset.univ.val.map (isHermitian_mul_conjTranspose_self B).eigenvalues).filter (· ≠ 0) :=
      Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩, hμ_pos.ne'⟩
    rw [← hspec, Multiset.mem_filter, Multiset.mem_map] at hmem₁
    obtain ⟨⟨j₀, -, hj₀⟩, -⟩ := hmem₁; exact ⟨j₀, hj₀.trans hσ_sq.symm⟩
  have hle₂ : ∀ j, hM₂.1.eigenvalues j ≤ σ ^ 2 := fun j ↦ by
    by_cases hj : hM₂.1.eigenvalues j = 0
    · rw [hj]; exact sq_nonneg σ
    · have hmem₂ : hM₂.1.eigenvalues j ∈
          (Finset.univ.val.map (isHermitian_conjTranspose_mul_self B).eigenvalues).filter (· ≠ 0) :=
        Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩, hj⟩
      rw [hspec, Multiset.mem_filter, Multiset.mem_map] at hmem₂
      obtain ⟨⟨i, -, hi⟩, -⟩ := hmem₂; rw [← hi]; exact hle₁ i
  have havg :
      (∑ i, ∑ j, B i j) / Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) ≤ σ := by
    set u : m → ℝ := fun _ ↦ 1; set v : n → ℝ := fun _ ↦ 1
    have hsum_eq : ∑ i, ∑ j, B i j = dotProduct u (B *ᵥ v) := by simp [u, v, dotProduct, mulVec]
    have hcs : (dotProduct u (B *ᵥ v)) ^ 2 ≤ dotProduct u u * dotProduct (B *ᵥ v) (B *ᵥ v) := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (B *ᵥ v)
    have hBv : dotProduct (B *ᵥ v) (B *ᵥ v) ≤ σ ^ 2 * (Fintype.card n : ℝ) := by
      have hvv : dotProduct v v = (Fintype.card n : ℝ) := by simp [v, dotProduct]
      rw [mulVec_dotProduct_mulVec, ← conjTranspose_eq_transpose_of_trivial, ← hvv]
      exact hM₂.1.dotProduct_mulVec_le_mul_dotProduct hle₂ v
    have hcard_pos : 0 < (Fintype.card m : ℝ) * (Fintype.card n : ℝ) :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    have hsq_bound : (∑ i, ∑ j, B i j) ^ 2 ≤
        (σ * Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))) ^ 2 := by
      have huu : dotProduct u u = (Fintype.card m : ℝ) := by simp [u, dotProduct]
      rw [hsum_eq, mul_pow, Real.sq_sqrt hcard_pos.le]; rw [huu] at hcs
      nlinarith [mul_le_mul_of_nonneg_left hBv (Nat.cast_nonneg (α := ℝ) (Fintype.card m))]
    refine (div_le_iff₀ (Real.sqrt_pos.mpr hcard_pos)).mpr ((le_abs_self _).trans ?_)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq_bound⟩
  exact ⟨σ, Real.sqrt_pos.mpr hμ_pos, hle₁, ⟨i₀, hσ_sq.symm⟩, hle₂, hex₂, havg⟩

end OffDiagonalBlock

/-! ### Non-vacuity witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `Fin 2` witness: `Q = diag(1, -2)` is symmetric with `Q₊ = diag(1, 0)`,
`Q₋ = diag(0, 2)`, `E₊(Q) = 1`, and `E₋(Q) = 4`. -/
theorem spectralPart_witness_finTwo :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.IsHermitian),
      hQ.posPart = Matrix.diagonal ![1, 0] ∧ hQ.negPart = Matrix.diagonal ![0, 2] ∧
      hQ.posSquareEnergy = 1 ∧ hQ.negSquareEnergy = 4 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -2]
  have hQ : Q.IsHermitian := by simp [Q]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 2]
  have hP : P.PosSemidef := by rw [posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hN : N.PosSemidef := by rw [posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hsub : Q = P - N := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q, P, N]
  have hmul : P * N = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [P, N]
  have huniq := CFC.posPart_negPart_unique hsub hmul hP.nonneg hN.nonneg
  have hpos : hQ.posPart = P := by rw [hQ.posPart_eq_cfc_posPart, huniq.1]
  have hneg : hQ.negPart = N := by rw [hQ.negPart_eq_cfc_negPart, huniq.2]
  refine ⟨Q, hQ, hpos, hneg, ?_, ?_⟩
  · rw [hQ.posSquareEnergy_eq_trace_posPart_sq, hpos]; simp [P, trace, Fin.sum_univ_two]
  · rw [hQ.negSquareEnergy_eq_trace_negPart_sq, hneg]; simp [N, trace, Fin.sum_univ_two]; norm_num

/-- Concrete `Fin 2` witness for the rank-one positive part theorem: `Q = diag(1, -2)` is negative
semidefinite on `{y | e₀ ⬝ᵥ y = 0}` with unit eigenvector `e₀` of eigenvalue `1`, so
`Q₊ = 1 • vecMulVec e₀ e₀` and `E₊(Q) = 1`. -/
theorem spectralPart_rankOne_witness_finTwo :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.IsHermitian) (x : Fin 2 → ℝ),
      dotProduct x x = 1 ∧ Q *ᵥ x = (1 : ℝ) • x ∧
      (∀ y, dotProduct x y = 0 → dotProduct y (Q *ᵥ y) ≤ 0) ∧
      hQ.posSquareEnergy = 1 ∧ hQ.posPart = (1 : ℝ) • Matrix.vecMulVec x x := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -2]
  have hQ : Q.IsHermitian := by simp [Q]
  let x : Fin 2 → ℝ := ![1, 0]
  have hx : dotProduct x x = 1 := by simp [x, dotProduct, Fin.sum_univ_two]
  have hQx : Q *ᵥ x = (1 : ℝ) • x := by
    ext i; fin_cases i <;> simp [Q, x, mulVec, dotProduct, Fin.sum_univ_two]
  have hw : ∀ y : Fin 2 → ℝ, dotProduct x y = 0 → dotProduct y (Q *ᵥ y) ≤ 0 := fun y hy ↦ by
    simp only [x, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero] at hy
    have hval : dotProduct y (Q *ᵥ y) = -2 * (y 1) ^ 2 := by
      simp only [Q, dotProduct, mulVec, Fin.sum_univ_two, Matrix.diagonal_apply, hy, zero_mul,
        zero_add, Matrix.cons_val_one, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
        Matrix.cons_val_zero]; ring
    rw [hval]; nlinarith [sq_nonneg (y 1)]
  exact ⟨Q, hQ, x, hx, hQx, hw,
    by simpa using hQ.posSquareEnergy_eq_sq_of_negSemidef_on_ker hw zero_lt_one hx hQx,
    hQ.posPart_eq_smul_vecMulVec_of_negSemidef_on_ker hw zero_lt_one hx hQx⟩

end Witnesses

end Matrix
