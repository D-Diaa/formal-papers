/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Block-Tridiagonal Linear Systems and Block-Thomas Elimination

Reusable theory of block-tridiagonal linear systems of `M + 1` blocks of size `ι × ι` over an
arbitrary commutative ring `R`, together with the Block-Thomas (block tridiagonal matrix algorithm)
forward sweep, backward substitution, reduced-system equivalence, unique solvability under unit
pivots, full block-matrix invertibility equivalence, and concrete `Fin 2` active and singular-pivot
sharpness witnesses. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `Matrix.blockTridiagMatrix`: assembled `(M + 1) × (M + 1)` block-tridiagonal matrix of `ι × ι`
  blocks over `R`.
- `Matrix.IsBlockTridiagSol`: predicate characterizing a block vector solving the `(M + 1)`-block
  tridiagonal system with blocks `B`, `A`, `C` and right-hand side `d`.
- `Matrix.blockThomasPivot`, `Matrix.blockThomasR`, `Matrix.blockThomasY`: forward-sweep Schur
  pivots `P_m`, elimination multipliers `R_m = -P_m⁻¹ * C_m`, and modified right-hand sides `y_m`.
- `Matrix.blockThomasBack`, `Matrix.blockThomasSolve`: backward substitution from a terminal block
  and the complete Block-Thomas solver.

## Main results

- **Matrix realization & linearity**: `Matrix.isBlockTridiagSol_iff_blockTridiagMatrix_mulVec`,
  `Matrix.isBlockTridiagSol_congr`, `Matrix.isBlockTridiagSol_zero`,
  `Matrix.IsBlockTridiagSol.add`, `Matrix.IsBlockTridiagSol.smul`, `Matrix.IsBlockTridiagSol.neg`,
  `Matrix.IsBlockTridiagSol.sub`.
- **Sweep recurrences & linearity**: `Matrix.blockThomasPivot_zero`,
  `Matrix.blockThomasPivot_succ`, `Matrix.blockThomasPivot_of_pos`,
  `Matrix.blockThomasR_zero_right`, `Matrix.blockThomasY_eq_zero_of_eq_zero`,
  `Matrix.blockThomasY_add_rhs`, `Matrix.blockThomasY_smul_rhs`, `Matrix.blockThomasY_neg_rhs`,
  `Matrix.blockThomasY_sub_rhs`, `Matrix.blockThomasBack_add`, `Matrix.blockThomasBack_smul`,
  `Matrix.blockThomasSolve_zero_rhs`, `Matrix.blockThomasSolve_add_rhs`,
  `Matrix.blockThomasSolve_smul_rhs`, `Matrix.blockThomasSolve_sub_rhs`,
  `Matrix.eq_blockThomasBack_iff_reduced`.
- **Equivalence, uniqueness & invertibility**: `Matrix.isBlockTridiagSol_iff_back_and_reduced`,
  `Matrix.isBlockTridiagSol_zero_iff_reduced`,
  `Matrix.isBlockTridiagSol_iff_eq_blockThomasSolve`, `Matrix.isBlockTridiagSol_blockThomasSolve`,
  `Matrix.eq_blockThomasSolve_of_isBlockTridiagSol`,
  `Matrix.existsUnique_isBlockTridiagSol_of_isUnit`,
  `Matrix.existsUnique_isBlockTridiagSol_fin_of_isUnit`, `Matrix.isUnit_blockTridiagMatrix_iff`,
  `Matrix.isUnit_blockTridiagMatrix_of_isUnit`.
- **Concrete `Fin 2` witnesses**: `Matrix.blockThomas_fin_two_active_witness`,
  `Matrix.blockThomas_singular_pivot_sharpness_witness`.

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th edition, Johns Hopkins University
  Press, Baltimore, MD, 2013, §4.5, ISBN `978-1-4214-0794-4`,
  DOI `10.56021/9781421407944`.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd edition, SIAM, Philadelphia,
  PA, 2002, ISBN `978-0-89871-521-7`, DOI `10.1137/1.9780898718027`.
* D. S. Watkins, *Fundamentals of Matrix Computations*, 2nd edition, John Wiley & Sons, New York,
  2002, ISBN `978-0-471-21394-9`, DOI `10.1002/0471249718`.

## Tags

block-tridiagonal matrix, Block-Thomas algorithm, Schur complement, linear systems
-/

public section

namespace Matrix

/-! ### Private Induction and Matrix Helpers -/

section Helpers

private lemma nat_le_downward_rec {M : ℕ} (P : ℕ → Prop) (m : ℕ) (hm : m ≤ M)
    (hM : P M) (hstep : ∀ k < M, P (k + 1) → P k) : P m :=
  Nat.decreasingInduction (fun k hk hsucc ↦ hstep k hk hsucc) hM hm

private def finTwoMat {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private def finTwoVec {R : Type*} (a b : R) : Fin 2 → R :=
  fun i ↦ if i = 0 then a else b

private lemma isUnit_finTwoMat_of_det_eq_one {R : Type*} [CommRing R] {a b c d : R}
    (hdet : a * d - b * c = 1) : IsUnit (finTwoMat a b c d) := by
  rw [isUnit_iff_isUnit_det, det_fin_two]
  have hval : finTwoMat a b c d 0 0 * finTwoMat a b c d 1 1 -
      finTwoMat a b c d 0 1 * finTwoMat a b c d 1 0 = 1 := by
    simpa [finTwoMat] using hdet
  rw [hval]
  exact isUnit_one

end Helpers

/-! ### 1. Block-Tridiagonal Linear Systems and Matrix Realization -/

section BlockTridiagMatrixDef

variable {ι R : Type*} [Zero R]

/-- Explicit assembled `(M + 1) × (M + 1)` block-tridiagonal matrix of `ι × ι` blocks over `R`. -/
@[expose] def blockTridiagMatrix (B A C : ℕ → Matrix ι ι R) (M : ℕ) :
    Matrix (Fin (M + 1) × ι) (Fin (M + 1) × ι) R :=
  of fun p q ↦
    if (p.1 : ℕ) = q.1 then A p.1 p.2 q.2
    else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then B p.1 p.2 q.2
    else if (q.1 : ℕ) = (p.1 : ℕ) + 1 then C p.1 p.2 q.2
    else 0

/-- Definitional expansion of `Matrix.blockTridiagMatrix`. -/
theorem blockTridiagMatrix_def (B A C : ℕ → Matrix ι ι R) (M : ℕ) :
    blockTridiagMatrix B A C M =
      of fun p q ↦
        if (p.1 : ℕ) = q.1 then A p.1 p.2 q.2
        else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then B p.1 p.2 q.2
        else if (q.1 : ℕ) = (p.1 : ℕ) + 1 then C p.1 p.2 q.2
        else 0 := rfl

/-- Entry evaluation of `Matrix.blockTridiagMatrix`. -/
@[simp, grind =]
theorem blockTridiagMatrix_apply (B A C : ℕ → Matrix ι ι R) (M : ℕ)
    (p q : Fin (M + 1) × ι) :
    blockTridiagMatrix B A C M p q =
      if (p.1 : ℕ) = q.1 then A p.1 p.2 q.2
      else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then B p.1 p.2 q.2
      else if (q.1 : ℕ) = (p.1 : ℕ) + 1 then C p.1 p.2 q.2
      else 0 := rfl

end BlockTridiagMatrixDef

section BlockTridiagSystem

variable {ι R : Type*} [Fintype ι]

/-- Predicate expressing that a block vector `x : ℕ → (ι → R)` solves the `(M + 1)`-block
tridiagonal linear system with subdiagonal blocks `B`, diagonal blocks `A`, superdiagonal blocks
`C`, and right-hand side `d` over `{0, ..., M}`. -/
@[expose] def IsBlockTridiagSol [NonUnitalNonAssocSemiring R]
    (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R)) (M : ℕ) (x : ℕ → (ι → R)) : Prop :=
  (M = 0 → A 0 *ᵥ x 0 = d 0) ∧
  (0 < M → A 0 *ᵥ x 0 + C 0 *ᵥ x 1 = d 0) ∧
  (∀ m, 1 ≤ m → m < M → B m *ᵥ x (m - 1) + A m *ᵥ x m + C m *ᵥ x (m + 1) = d m) ∧
  (0 < M → B M *ᵥ x (M - 1) + A M *ᵥ x M = d M)

/-- Definitional expansion of `Matrix.IsBlockTridiagSol`. -/
theorem isBlockTridiagSol_def [NonUnitalNonAssocSemiring R]
    (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R)) (M : ℕ) (x : ℕ → (ι → R)) :
    IsBlockTridiagSol B A C d M x ↔
      (M = 0 → A 0 *ᵥ x 0 = d 0) ∧
      (0 < M → A 0 *ᵥ x 0 + C 0 *ᵥ x 1 = d 0) ∧
      (∀ m, 1 ≤ m → m < M → B m *ᵥ x (m - 1) + A m *ᵥ x m + C m *ᵥ x (m + 1) = d m) ∧
      (0 < M → B M *ᵥ x (M - 1) + A M *ᵥ x M = d M) := Iff.rfl

/-- Pointwise equation characterization of `Matrix.IsBlockTridiagSol`. -/
@[simp, grind =]
theorem isBlockTridiagSol_iff [NonUnitalNonAssocSemiring R]
    (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R)) (M : ℕ) (x : ℕ → (ι → R)) :
    IsBlockTridiagSol B A C d M x ↔
      (M = 0 → A 0 *ᵥ x 0 = d 0) ∧
      (0 < M → A 0 *ᵥ x 0 + C 0 *ᵥ x 1 = d 0) ∧
      (∀ m, 1 ≤ m → m < M → B m *ᵥ x (m - 1) + A m *ᵥ x m + C m *ᵥ x (m + 1) = d m) ∧
      (0 < M → B M *ᵥ x (M - 1) + A M *ᵥ x M = d M) := Iff.rfl

/-- Single-block (`M = 0`) specialization of `Matrix.IsBlockTridiagSol`. -/
theorem isBlockTridiagSol_zero_blocks_iff [NonUnitalNonAssocSemiring R]
    (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R)) (x : ℕ → (ι → R)) :
    IsBlockTridiagSol B A C d 0 x ↔ A 0 *ᵥ x 0 = d 0 :=
  ⟨fun h ↦ h.1 rfl, fun h ↦ ⟨fun _ ↦ h, fun h0 ↦ absurd h0 (Nat.not_lt_zero 0),
    fun _ _ h0 ↦ absurd h0 (Nat.not_lt_zero _), fun h0 ↦ absurd h0 (Nat.not_lt_zero 0)⟩⟩

/-- Multi-block (`0 < M`) specialization of `Matrix.IsBlockTridiagSol`. -/
theorem isBlockTridiagSol_succ_blocks_iff [NonUnitalNonAssocSemiring R]
    (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R)) {M : ℕ} (hM : 0 < M) (x : ℕ → (ι → R)) :
    IsBlockTridiagSol B A C d M x ↔
      (A 0 *ᵥ x 0 + C 0 *ᵥ x 1 = d 0) ∧
      (∀ m, 1 ≤ m → m < M → B m *ᵥ x (m - 1) + A m *ᵥ x m + C m *ᵥ x (m + 1) = d m) ∧
      (B M *ᵥ x (M - 1) + A M *ᵥ x M = d M) := by
  simp only [isBlockTridiagSol_iff, hM.ne', false_implies, true_and, hM, forall_true_left]

/-- Homogeneous (`d = 0`) specialization of `Matrix.IsBlockTridiagSol`. -/
theorem isBlockTridiagSol_zero_rhs_iff [NonUnitalNonAssocSemiring R]
    (B A C : ℕ → Matrix ι ι R) (M : ℕ) (x : ℕ → (ι → R)) :
    IsBlockTridiagSol B A C 0 M x ↔
      (M = 0 → A 0 *ᵥ x 0 = 0) ∧
      (0 < M → A 0 *ᵥ x 0 + C 0 *ᵥ x 1 = 0) ∧
      (∀ m, 1 ≤ m → m < M → B m *ᵥ x (m - 1) + A m *ᵥ x m + C m *ᵥ x (m + 1) = 0) ∧
      (0 < M → B M *ᵥ x (M - 1) + A M *ᵥ x M = 0) := by
  simp only [isBlockTridiagSol_iff, Pi.zero_apply]

/-- The zero block vector solves the homogeneous (`d = 0`) block-tridiagonal system. -/
theorem isBlockTridiagSol_zero [NonUnitalNonAssocSemiring R]
    (B A C : ℕ → Matrix ι ι R) (M : ℕ) :
    IsBlockTridiagSol B A C 0 M 0 := by
  simp only [isBlockTridiagSol_zero_rhs_iff, Pi.zero_apply, mulVec_zero, add_zero, implies_true,
    and_self]

/-- Sum of two solutions solves the block-tridiagonal system with summed right-hand side. -/
theorem IsBlockTridiagSol.add [NonUnitalNonAssocSemiring R]
    {B A C : ℕ → Matrix ι ι R} {d₁ d₂ : ℕ → (ι → R)} {M : ℕ} {x₁ x₂ : ℕ → (ι → R)}
    (hx₁ : IsBlockTridiagSol B A C d₁ M x₁) (hx₂ : IsBlockTridiagSol B A C d₂ M x₂) :
    IsBlockTridiagSol B A C (d₁ + d₂) M (x₁ + x₂) := by
  rw [isBlockTridiagSol_iff] at hx₁ hx₂ ⊢
  refine ⟨fun h0 ↦ ?_, fun hpos ↦ ?_, fun m hm1 hmM ↦ ?_, fun hpos ↦ ?_⟩
  · simp only [Pi.add_apply, mulVec_add, hx₁.1 h0, hx₂.1 h0]
  · simp only [Pi.add_apply, mulVec_add, ← hx₁.2.1 hpos, ← hx₂.2.1 hpos]; abel
  · simp only [Pi.add_apply, mulVec_add, ← hx₁.2.2.1 m hm1 hmM, ← hx₂.2.2.1 m hm1 hmM]; abel
  · simp only [Pi.add_apply, mulVec_add, ← hx₁.2.2.2 hpos, ← hx₂.2.2.2 hpos]; abel

/-- Scalar multiple of a solution solves the scalar-scaled block-tridiagonal system. -/
theorem IsBlockTridiagSol.smul [NonUnitalNonAssocSemiring R] {S : Type*}
    [DistribSMul S R] [SMulCommClass S R R]
    {B A C : ℕ → Matrix ι ι R} {d : ℕ → (ι → R)} {M : ℕ} {x : ℕ → (ι → R)}
    (c : S) (hx : IsBlockTridiagSol B A C d M x) :
    IsBlockTridiagSol B A C (c • d) M (c • x) := by
  rw [isBlockTridiagSol_iff] at hx ⊢
  refine ⟨fun h0 ↦ ?_, fun hpos ↦ ?_, fun m hm1 hmM ↦ ?_, fun hpos ↦ ?_⟩
  · simp only [Pi.smul_apply, mulVec_smul, hx.1 h0]
  · simp only [Pi.smul_apply, mulVec_smul, ← smul_add, hx.2.1 hpos]
  · simp only [Pi.smul_apply, mulVec_smul, ← smul_add, hx.2.2.1 m hm1 hmM]
  · simp only [Pi.smul_apply, mulVec_smul, ← smul_add, hx.2.2.2 hpos]

/-- Negation of a solution solves the negated block-tridiagonal system. -/
theorem IsBlockTridiagSol.neg [NonUnitalNonAssocRing R]
    {B A C : ℕ → Matrix ι ι R} {d : ℕ → (ι → R)} {M : ℕ} {x : ℕ → (ι → R)}
    (hx : IsBlockTridiagSol B A C d M x) :
    IsBlockTridiagSol B A C (-d) M (-x) := by
  rw [isBlockTridiagSol_iff] at hx ⊢
  refine ⟨fun h0 ↦ ?_, fun hpos ↦ ?_, fun m hm1 hmM ↦ ?_, fun hpos ↦ ?_⟩
  · simp only [Pi.neg_apply, mulVec_neg, hx.1 h0]
  · simp only [Pi.neg_apply, mulVec_neg, ← neg_add, hx.2.1 hpos]
  · simp only [Pi.neg_apply, mulVec_neg, ← neg_add, hx.2.2.1 m hm1 hmM]
  · simp only [Pi.neg_apply, mulVec_neg, ← neg_add, hx.2.2.2 hpos]

/-- Difference of two solutions solves the block-tridiagonal system with subtracted right-hand
side. -/
theorem IsBlockTridiagSol.sub [NonUnitalNonAssocRing R]
    {B A C : ℕ → Matrix ι ι R} {d₁ d₂ : ℕ → (ι → R)} {M : ℕ} {x₁ x₂ : ℕ → (ι → R)}
    (hx₁ : IsBlockTridiagSol B A C d₁ M x₁) (hx₂ : IsBlockTridiagSol B A C d₂ M x₂) :
    IsBlockTridiagSol B A C (d₁ - d₂) M (x₁ - x₂) := by
  simpa only [sub_eq_add_neg] using hx₁.add hx₂.neg

/-- `Matrix.IsBlockTridiagSol` depends on `x` and `d` only through indices `m ≤ M`. -/
theorem isBlockTridiagSol_congr [NonUnitalNonAssocSemiring R]
    {B A C : ℕ → Matrix ι ι R} {d d' : ℕ → (ι → R)} {M : ℕ} {x y : ℕ → (ι → R)}
    (hd : ∀ m ≤ M, d m = d' m) (hx : ∀ m ≤ M, x m = y m) :
    IsBlockTridiagSol B A C d M x ↔ IsBlockTridiagSol B A C d' M y := by
  simp only [isBlockTridiagSol_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · exact forall_congr' fun _ ↦ by rw [hx 0 (Nat.zero_le M), hd 0 (Nat.zero_le M)]
  · exact forall_congr' fun hpos ↦ by
      rw [hx 0 (Nat.zero_le M), hx 1 hpos, hd 0 (Nat.zero_le M)]
  · refine forall₃_congr fun m _ hmM ↦ ?_
    rw [hx (m - 1) (by omega), hx m hmM.le, hx (m + 1) hmM, hd m hmM.le]
  · exact forall_congr' fun _ ↦ by
      rw [hx (M - 1) (Nat.sub_le M 1), hx M le_rfl, hd M le_rfl]

private lemma blockTridiagMatrix_mulVec_apply [NonUnitalNonAssocSemiring R]
    (B A C : ℕ → Matrix ι ι R) (M : ℕ) (x : ℕ → (ι → R)) (m : Fin (M + 1)) (i : ι) :
    (blockTridiagMatrix B A C M *ᵥ (fun p ↦ x p.1 p.2)) (m, i) =
      (if 0 < (m : ℕ) then (B m *ᵥ x (m - 1)) i else 0) + (A m *ᵥ x m) i +
        (if (m : ℕ) < M then (C m *ᵥ x (m + 1)) i else 0) := by
  classical
  -- Step 1: Decompose the `(M + 1) × ι` matrix-vector sum by block index `n`.
  rw [mulVec_apply_eq_sum, Fintype.sum_prod_type]
  have hterm : ∀ n : Fin (M + 1),
      (∑ j : ι, blockTridiagMatrix B A C M (m, i) (n, j) * x n j) =
        (if (n : ℕ) = m then (A m *ᵥ x m) i else 0) +
        (if (m : ℕ) = (n : ℕ) + 1 then (B m *ᵥ x (m - 1)) i else 0) +
        (if (n : ℕ) = (m : ℕ) + 1 then (C m *ᵥ x (m + 1)) i else 0) := by
    intro n
    simp only [blockTridiagMatrix_apply, mulVec_apply_eq_sum]
    by_cases hnm : (n : ℕ) = m
    · have hnm' : (m : ℕ) = n := hnm.symm
      have hm1 : (m : ℕ) ≠ (n : ℕ) + 1 := by omega
      have hn1 : (n : ℕ) ≠ (m : ℕ) + 1 := by omega
      simp only [ite_eq_left_iff.mpr fun h ↦ absurd hnm' h,
        ite_eq_left_iff.mpr fun h ↦ absurd hnm h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn1, add_zero]
      rw [hnm]
    · have hnm' : (m : ℕ) ≠ (n : ℕ) := Ne.symm hnm
      by_cases hmn : (m : ℕ) = (n : ℕ) + 1
      · have hn1 : (n : ℕ) ≠ (m : ℕ) + 1 := by omega
        have hnval : (n : ℕ) = (m : ℕ) - 1 := by omega
        simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hnm',
          ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
          ite_eq_left_iff.mpr fun h ↦ absurd hmn h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn1, zero_add, add_zero]
        rw [hnval]
      · by_cases hnm1 : (n : ℕ) = (m : ℕ) + 1
        · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hnm',
            ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
            ite_eq_right_iff.mpr fun h ↦ absurd h hmn,
            ite_eq_left_iff.mpr fun h ↦ absurd hnm1 h, zero_add]
          rw [hnm1]
        · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hnm',
            ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
            ite_eq_right_iff.mpr fun h ↦ absurd h hmn,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnm1, add_zero, zero_mul,
            Finset.sum_const_zero]
  -- Step 2: Collapse each Kronecker-delta sum over `Fin (M + 1)` to its unique block contribution.
  simp_rw [hterm, Finset.sum_add_distrib]
  have hA : (∑ n : Fin (M + 1), if (n : ℕ) = m then (A m *ᵥ x m) i else 0) = (A m *ᵥ x m) i := by
    simp [Fin.val_inj, Finset.sum_ite_eq']
  have hB : (∑ n : Fin (M + 1), if (m : ℕ) = (n : ℕ) + 1 then (B m *ᵥ x (m - 1)) i else 0) =
      if 0 < (m : ℕ) then (B m *ᵥ x (m - 1)) i else 0 := by
    by_cases hm0 : 0 < (m : ℕ)
    · let prev : Fin (M + 1) := ⟨(m : ℕ) - 1, by omega⟩
      have hiff : ∀ n : Fin (M + 1), ((m : ℕ) = (n : ℕ) + 1) ↔ n = prev := fun n ↦ by
        rw [Fin.ext_iff]; simp only [prev]; omega
      simp [hiff, Finset.sum_ite_eq', hm0]
    · have hfalse : ∀ n : Fin (M + 1), ¬ (m : ℕ) = (n : ℕ) + 1 := fun n ↦ by omega
      simp [hm0, hfalse]
  have hC : (∑ n : Fin (M + 1), if (n : ℕ) = (m : ℕ) + 1 then (C m *ᵥ x (m + 1)) i else 0) =
      if (m : ℕ) < M then (C m *ᵥ x (m + 1)) i else 0 := by
    by_cases hmM : (m : ℕ) < M
    · let nxt : Fin (M + 1) := ⟨(m : ℕ) + 1, by omega⟩
      have hiff : ∀ n : Fin (M + 1), ((n : ℕ) = (m : ℕ) + 1) ↔ n = nxt := fun n ↦ by
        rw [Fin.ext_iff]
      simp [hiff, Finset.sum_ite_eq', hmM]
    · have hfalse : ∀ n : Fin (M + 1), ¬ (n : ℕ) = (m : ℕ) + 1 := fun n ↦ by omega
      simp [hmM, hfalse]
  rw [hA, hB, hC]; abel

/-- Equivalence between `Matrix.IsBlockTridiagSol` and the assembled `(M + 1) × (M + 1)`
block-tridiagonal matrix equation `blockTridiagMatrix B A C M *ᵥ x = d`. -/
theorem isBlockTridiagSol_iff_blockTridiagMatrix_mulVec [NonUnitalNonAssocSemiring R]
    (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R)) (M : ℕ) (x : ℕ → (ι → R)) :
    IsBlockTridiagSol B A C d M x ↔
      blockTridiagMatrix B A C M *ᵥ (fun p ↦ x p.1 p.2) = (fun p ↦ d p.1 p.2) := by
  constructor
  · -- Step 1: Forward direction (`IsBlockTridiagSol → mulVec = d`), splitting on block position.
    intro hx
    rw [isBlockTridiagSol_iff] at hx
    ext ⟨m, i⟩
    rw [blockTridiagMatrix_mulVec_apply]
    by_cases hM0 : M = 0
    · have hm0 : (m : ℕ) = 0 := by omega
      simp only [hm0, hM0, Nat.lt_irrefl, ↓reduceIte, zero_add, add_zero]
      exact congrFun (hx.1 hM0) i
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
      by_cases hm0 : (m : ℕ) = 0
      · simp only [hm0, Nat.lt_irrefl, ↓reduceIte, zero_add, hMpos]
        exact congrFun (hx.2.1 hMpos) i
      · have hmpos : 0 < (m : ℕ) := Nat.pos_of_ne_zero hm0
        by_cases hmM : (m : ℕ) < M
        · simp only [hmpos, hmM, ↓reduceIte]
          exact congrFun (hx.2.2.1 m hmpos hmM) i
        · have hmEq : (m : ℕ) = M := by omega
          simp only [hmEq, hMpos, Nat.lt_irrefl, ↓reduceIte, add_zero]
          exact congrFun (hx.2.2.2 hMpos) i
  · -- Step 2: Reverse direction (`mulVec = d → IsBlockTridiagSol`), testing rows `0`, `m`, and `M`.
    intro hmul
    rw [isBlockTridiagSol_iff]
    refine ⟨fun h0 ↦ ?_, fun hpos ↦ ?_, fun m hm1 hmM ↦ ?_, fun hpos ↦ ?_⟩
    · ext i
      have h := congrFun hmul (⟨0, Nat.zero_lt_succ M⟩, i)
      rw [blockTridiagMatrix_mulVec_apply] at h; simpa [h0] using h
    · ext i
      have h := congrFun hmul (⟨0, Nat.zero_lt_succ M⟩, i)
      rw [blockTridiagMatrix_mulVec_apply] at h; simpa [hpos] using h
    · ext i
      have h := congrFun hmul (⟨m, Nat.lt_succ_of_lt hmM⟩, i)
      rw [blockTridiagMatrix_mulVec_apply] at h; simpa [show 0 < m by omega, hmM] using h
    · ext i
      have h := congrFun hmul (⟨M, Nat.lt_succ_self M⟩, i)
      rw [blockTridiagMatrix_mulVec_apply] at h; simpa [hpos] using h

end BlockTridiagSystem

/-! ### 2. Block-Thomas Forward Sweep and Backward Substitution -/

section BlockThomasSweep

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Forward-sweep pivot block `P_m` in Block-Thomas elimination, defined recursively by
`P_0 = A_0` and `P_{m + 1} = A_{m + 1} + B_{m + 1} * (-P_m⁻¹ * C_m)`. -/
@[expose] noncomputable def blockThomasPivot (B A C : ℕ → Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => A 0
  | m + 1 => A (m + 1) + B (m + 1) * (-(blockThomasPivot B A C m)⁻¹ * C m)

/-- Forward-sweep elimination multiplier `R_m = -P_m⁻¹ * C_m` in Block-Thomas elimination. -/
@[expose] noncomputable def blockThomasR (B A C : ℕ → Matrix ι ι R) (m : ℕ) : Matrix ι ι R :=
  -(blockThomasPivot B A C m)⁻¹ * C m

@[simp, grind =]
theorem blockThomasPivot_zero (B A C : ℕ → Matrix ι ι R) :
    blockThomasPivot B A C 0 = A 0 := rfl

@[simp, grind =]
theorem blockThomasPivot_succ (B A C : ℕ → Matrix ι ι R) (m : ℕ) :
    blockThomasPivot B A C (m + 1) = A (m + 1) + B (m + 1) * blockThomasR B A C m := rfl

/-- Positive-index recurrence for `Matrix.blockThomasPivot`. -/
theorem blockThomasPivot_of_pos (B A C : ℕ → Matrix ι ι R) {M : ℕ} (hM : 0 < M) :
    blockThomasPivot B A C M = A M + B M * blockThomasR B A C (M - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'; rfl

/-- Definitional expansion of `Matrix.blockThomasR`. -/
theorem blockThomasR_def (B A C : ℕ → Matrix ι ι R) (m : ℕ) :
    blockThomasR B A C m = -(blockThomasPivot B A C m)⁻¹ * C m := rfl

@[simp, grind =]
theorem blockThomasR_zero_right (B A : ℕ → Matrix ι ι R) (m : ℕ) :
    blockThomasR B A 0 m = 0 := by
  simp [blockThomasR_def]

/-- Forward-sweep modified right-hand side `y_m` in Block-Thomas elimination, satisfying
`y_0 = A_0⁻¹ *ᵥ d_0` and `y_{m + 1} = P_{m + 1}⁻¹ *ᵥ (d_{m + 1} - B_{m + 1} *ᵥ y_m)`. -/
@[expose] noncomputable def blockThomasY (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R)) :
    ℕ → (ι → R)
  | 0 => (A 0)⁻¹ *ᵥ d 0
  | m + 1 =>
    (blockThomasPivot B A C (m + 1))⁻¹ *ᵥ
      (d (m + 1) - B (m + 1) *ᵥ blockThomasY B A C d m)

@[simp, grind =]
theorem blockThomasY_zero (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R)) :
    blockThomasY B A C d 0 = (A 0)⁻¹ *ᵥ d 0 := rfl

@[simp, grind =]
theorem blockThomasY_succ (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R)) (m : ℕ) :
    blockThomasY B A C d (m + 1) =
      (blockThomasPivot B A C (m + 1))⁻¹ *ᵥ
        (d (m + 1) - B (m + 1) *ᵥ blockThomasY B A C d m) := rfl

/-- Positive-index recurrence for `Matrix.blockThomasY`. -/
theorem blockThomasY_of_pos (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R))
    {M : ℕ} (hM : 0 < M) :
    blockThomasY B A C d M =
      (blockThomasPivot B A C M)⁻¹ *ᵥ (d M - B M *ᵥ blockThomasY B A C d (M - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'; rfl

@[simp, grind =]
theorem blockThomasY_zero_rhs (B A C : ℕ → Matrix ι ι R) (m : ℕ) :
    blockThomasY B A C 0 m = 0 := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih]

/-- Prefix vanishing of the right-hand side `d` forces `Matrix.blockThomasY` to vanish. -/
theorem blockThomasY_eq_zero_of_eq_zero (B A C : ℕ → Matrix ι ι R) {d : ℕ → (ι → R)}
    {m : ℕ} (hd : ∀ k ≤ m, d k = 0) :
    blockThomasY B A C d m = 0 := by
  induction m with
  | zero => simp [hd 0 le_rfl]
  | succ m ih =>
    have hm : blockThomasY B A C d m = 0 := ih fun k hk ↦ hd k (Nat.le_succ_of_le hk)
    simp [hm, hd (m + 1) le_rfl]

/-- Additivity of `Matrix.blockThomasY` in the right-hand side `d`. -/
theorem blockThomasY_add_rhs (B A C : ℕ → Matrix ι ι R) (d₁ d₂ : ℕ → (ι → R)) (m : ℕ) :
    blockThomasY B A C (d₁ + d₂) m =
      blockThomasY B A C d₁ m + blockThomasY B A C d₂ m := by
  induction m with
  | zero => simp [mulVec_add]
  | succ m ih =>
    simp only [blockThomasY_succ, Pi.add_apply, ih, mulVec_add, mulVec_sub]; abel

/-- Scalar homogeneity of `Matrix.blockThomasY` in the right-hand side `d`. -/
theorem blockThomasY_smul_rhs {S : Type*} [DistribSMul S R] [SMulCommClass S R R]
    (B A C : ℕ → Matrix ι ι R) (c : S) (d : ℕ → (ι → R)) (m : ℕ) :
    blockThomasY B A C (c • d) m = c • blockThomasY B A C d m := by
  induction m with
  | zero => simp [mulVec_smul]
  | succ m ih =>
    simp only [blockThomasY_succ, Pi.smul_apply, ih, mulVec_smul, ← smul_sub]

/-- Negation equivariance of `Matrix.blockThomasY` in the right-hand side `d`. -/
theorem blockThomasY_neg_rhs (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R)) (m : ℕ) :
    blockThomasY B A C (-d) m = -blockThomasY B A C d m := by
  induction m with
  | zero => simp [mulVec_neg]
  | succ m ih =>
    rw [blockThomasY_succ, Pi.neg_apply, ih, mulVec_neg,
      show -d (m + 1) - -(B (m + 1) *ᵥ blockThomasY B A C d m) =
        -(d (m + 1) - B (m + 1) *ᵥ blockThomasY B A C d m) by abel,
      mulVec_neg, blockThomasY_succ]

/-- Subtractivity of `Matrix.blockThomasY` in the right-hand side `d`. -/
theorem blockThomasY_sub_rhs (B A C : ℕ → Matrix ι ι R) (d₁ d₂ : ℕ → (ι → R)) (m : ℕ) :
    blockThomasY B A C (d₁ - d₂) m =
      blockThomasY B A C d₁ m - blockThomasY B A C d₂ m := by
  simpa only [sub_eq_add_neg] using
    (blockThomasY_add_rhs B A C d₁ (-d₂) m).trans (by rw [blockThomasY_neg_rhs])

/-- Block-Thomas backward substitution starting from a terminal block `xM` at index `M`:
`x_m = R_m *ᵥ x_{m + 1} + y_m` for `m < M`, `x_M = xM`, and `0` for `M < m`. -/
@[expose] noncomputable def blockThomasBack (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R))
    (M : ℕ) (xM : ι → R) (m : ℕ) : ι → R :=
  if m < M then
    blockThomasR B A C m *ᵥ blockThomasBack B A C d M xM (m + 1) + blockThomasY B A C d m
  else if m = M then xM else 0
termination_by M - m

/-- Definitional expansion of `Matrix.blockThomasBack`. -/
theorem blockThomasBack_def (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R))
    (M : ℕ) (xM : ι → R) (m : ℕ) :
    blockThomasBack B A C d M xM m =
      if m < M then
        blockThomasR B A C m *ᵥ blockThomasBack B A C d M xM (m + 1) + blockThomasY B A C d m
      else if m = M then xM else 0 := by
  conv_lhs => rw [blockThomasBack]

@[simp, grind =]
theorem blockThomasBack_self (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R))
    (M : ℕ) (xM : ι → R) :
    blockThomasBack B A C d M xM M = xM := by
  rw [blockThomasBack_def]; simp

/-- Backward-sweep recurrence for `Matrix.blockThomasBack` at indices `m < M`. -/
theorem blockThomasBack_of_lt {B A C : ℕ → Matrix ι ι R} {d : ℕ → (ι → R)}
    {M : ℕ} {xM : ι → R} {m : ℕ} (hm : m < M) :
    blockThomasBack B A C d M xM m =
      blockThomasR B A C m *ᵥ blockThomasBack B A C d M xM (m + 1) +
        blockThomasY B A C d m := by
  rw [blockThomasBack_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

@[simp, grind =]
theorem blockThomasBack_of_gt {B A C : ℕ → Matrix ι ι R} {d : ℕ → (ι → R)}
    {M : ℕ} {xM : ι → R} {m : ℕ} (hm : M < m) :
    blockThomasBack B A C d M xM m = 0 := by
  rw [blockThomasBack_def]; split_ifs <;> first | rfl | omega

/-- Additivity of `Matrix.blockThomasBack` in `(d, xM)`. -/
theorem blockThomasBack_add (B A C : ℕ → Matrix ι ι R) (d₁ d₂ : ℕ → (ι → R))
    (M : ℕ) (xM₁ xM₂ : ι → R) (m : ℕ) :
    blockThomasBack B A C (d₁ + d₂) M (xM₁ + xM₂) m =
      blockThomasBack B A C d₁ M xM₁ m + blockThomasBack B A C d₂ M xM₂ m := by
  by_cases hmM : m ≤ M
  · refine nat_le_downward_rec
      (fun n ↦ blockThomasBack B A C (d₁ + d₂) M (xM₁ + xM₂) n =
        blockThomasBack B A C d₁ M xM₁ n + blockThomasBack B A C d₂ M xM₂ n)
      m hmM (by simp) (fun k hk ih ↦ ?_)
    rw [blockThomasBack_of_lt hk, blockThomasBack_of_lt hk, blockThomasBack_of_lt hk,
      ih, blockThomasY_add_rhs, mulVec_add]
    abel
  · simp [Nat.lt_of_not_ge hmM]

/-- Scalar homogeneity of `Matrix.blockThomasBack` in `(d, xM)`. -/
theorem blockThomasBack_smul {S : Type*} [DistribSMul S R] [SMulCommClass S R R]
    (B A C : ℕ → Matrix ι ι R) (c : S) (d : ℕ → (ι → R)) (M : ℕ) (xM : ι → R) (m : ℕ) :
    blockThomasBack B A C (c • d) M (c • xM) m = c • blockThomasBack B A C d M xM m := by
  by_cases hmM : m ≤ M
  · refine nat_le_downward_rec
      (fun n ↦ blockThomasBack B A C (c • d) M (c • xM) n =
        c • blockThomasBack B A C d M xM n)
      m hmM (by simp) (fun k hk ih ↦ ?_)
    rw [blockThomasBack_of_lt hk, blockThomasBack_of_lt hk, ih, blockThomasY_smul_rhs,
      mulVec_smul, smul_add]
  · simp [Nat.lt_of_not_ge hmM]

/-- Complete Block-Thomas solver for the `(M + 1)`-block tridiagonal system, taking terminal block
`x_M = A_0⁻¹ *ᵥ d_0` when `M = 0` and `x_M = P_M⁻¹ *ᵥ (d_M - B_M *ᵥ y_{M - 1})` when `0 < M`,
followed by backward substitution. -/
@[expose] noncomputable def blockThomasSolve (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R))
    (M : ℕ) : ℕ → (ι → R) :=
  let xM := if M = 0 then (A 0)⁻¹ *ᵥ d 0
    else (blockThomasPivot B A C M)⁻¹ *ᵥ (d M - B M *ᵥ blockThomasY B A C d (M - 1))
  blockThomasBack B A C d M xM

/-- Definitional expansion of `Matrix.blockThomasSolve`. -/
theorem blockThomasSolve_def (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R)) (M : ℕ) :
    blockThomasSolve B A C d M =
      blockThomasBack B A C d M
        (if M = 0 then (A 0)⁻¹ *ᵥ d 0
         else (blockThomasPivot B A C M)⁻¹ *ᵥ (d M - B M *ᵥ blockThomasY B A C d (M - 1))) := rfl

@[simp, grind =]
theorem blockThomasSolve_zero (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R)) :
    blockThomasSolve B A C d 0 0 = (A 0)⁻¹ *ᵥ d 0 := by
  simp [blockThomasSolve_def]

/-- Terminal block value of `Matrix.blockThomasSolve` when `0 < M`. -/
theorem blockThomasSolve_self_of_pos (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R))
    {M : ℕ} (hM : 0 < M) :
    blockThomasSolve B A C d M M =
      (blockThomasPivot B A C M)⁻¹ *ᵥ (d M - B M *ᵥ blockThomasY B A C d (M - 1)) := by
  rw [blockThomasSolve_def, blockThomasBack_self, ite_eq_right_iff.mpr fun h ↦ absurd h hM.ne']

/-- Backward-sweep recurrence for `Matrix.blockThomasSolve` at indices `m < M`. -/
theorem blockThomasSolve_of_lt {B A C : ℕ → Matrix ι ι R} {d : ℕ → (ι → R)}
    {M m : ℕ} (hm : m < M) :
    blockThomasSolve B A C d M m =
      blockThomasR B A C m *ᵥ blockThomasSolve B A C d M (m + 1) + blockThomasY B A C d m := by
  rw [blockThomasSolve_def, blockThomasBack_of_lt hm]

@[simp, grind =]
theorem blockThomasSolve_of_gt {B A C : ℕ → Matrix ι ι R} {d : ℕ → (ι → R)}
    {M m : ℕ} (hm : M < m) :
    blockThomasSolve B A C d M m = 0 := by
  rw [blockThomasSolve_def, blockThomasBack_of_gt hm]

@[simp, grind =]
theorem blockThomasSolve_zero_rhs (B A C : ℕ → Matrix ι ι R) (M : ℕ) :
    blockThomasSolve B A C 0 M = 0 := by
  funext m
  by_cases hmM : m ≤ M
  · refine nat_le_downward_rec (fun n ↦ blockThomasSolve B A C 0 M n = 0) m hmM ?_
      (fun k hk ih ↦ ?_)
    · by_cases hM0 : M = 0
      · subst hM0; simp
      · simp [blockThomasSolve_self_of_pos _ _ _ _ (Nat.pos_of_ne_zero hM0)]
    · rw [blockThomasSolve_of_lt hk, ih, mulVec_zero, blockThomasY_zero_rhs, add_zero]
  · simp [blockThomasSolve_of_gt (Nat.lt_of_not_ge hmM)]

/-- Additivity of `Matrix.blockThomasSolve` in the right-hand side `d`. -/
theorem blockThomasSolve_add_rhs (B A C : ℕ → Matrix ι ι R) (d₁ d₂ : ℕ → (ι → R)) (M : ℕ) :
    blockThomasSolve B A C (d₁ + d₂) M =
      blockThomasSolve B A C d₁ M + blockThomasSolve B A C d₂ M := by
  ext m i
  rw [blockThomasSolve_def, blockThomasSolve_def, blockThomasSolve_def, Pi.add_apply]
  by_cases hM0 : M = 0
  · subst hM0
    simp only [↓reduceIte, Pi.add_apply, mulVec_add]
    rw [blockThomasBack_add]; rfl
  · simp only [hM0, ↓reduceIte]
    have hxM : (blockThomasPivot B A C M)⁻¹ *ᵥ
        ((d₁ + d₂) M - B M *ᵥ blockThomasY B A C (d₁ + d₂) (M - 1)) =
      (blockThomasPivot B A C M)⁻¹ *ᵥ (d₁ M - B M *ᵥ blockThomasY B A C d₁ (M - 1)) +
      (blockThomasPivot B A C M)⁻¹ *ᵥ (d₂ M - B M *ᵥ blockThomasY B A C d₂ (M - 1)) := by
      rw [Pi.add_apply, blockThomasY_add_rhs, mulVec_add,
        show d₁ M + d₂ M - (B M *ᵥ blockThomasY B A C d₁ (M - 1) +
            B M *ᵥ blockThomasY B A C d₂ (M - 1)) =
          (d₁ M - B M *ᵥ blockThomasY B A C d₁ (M - 1)) +
            (d₂ M - B M *ᵥ blockThomasY B A C d₂ (M - 1)) by abel,
        mulVec_add]
    rw [hxM, blockThomasBack_add]; rfl

/-- Scalar homogeneity of `Matrix.blockThomasSolve` in the right-hand side `d`. -/
theorem blockThomasSolve_smul_rhs {S : Type*} [DistribSMul S R] [SMulCommClass S R R]
    (B A C : ℕ → Matrix ι ι R) (c : S) (d : ℕ → (ι → R)) (M : ℕ) :
    blockThomasSolve B A C (c • d) M = c • blockThomasSolve B A C d M := by
  ext m i
  rw [blockThomasSolve_def, blockThomasSolve_def, Pi.smul_apply]
  by_cases hM0 : M = 0
  · subst hM0
    simp only [↓reduceIte, Pi.smul_apply, mulVec_smul]
    rw [blockThomasBack_smul]; rfl
  · simp only [hM0, ↓reduceIte]
    have hxM : (blockThomasPivot B A C M)⁻¹ *ᵥ
        ((c • d) M - B M *ᵥ blockThomasY B A C (c • d) (M - 1)) =
      c • ((blockThomasPivot B A C M)⁻¹ *ᵥ (d M - B M *ᵥ blockThomasY B A C d (M - 1))) := by
      rw [Pi.smul_apply, blockThomasY_smul_rhs, mulVec_smul, ← smul_sub, mulVec_smul]
    rw [hxM, blockThomasBack_smul]; rfl

/-- Subtractivity of `Matrix.blockThomasSolve` in the right-hand side `d`. -/
theorem blockThomasSolve_sub_rhs (B A C : ℕ → Matrix ι ι R) (d₁ d₂ : ℕ → (ι → R)) (M : ℕ) :
    blockThomasSolve B A C (d₁ - d₂) M =
      blockThomasSolve B A C d₁ M - blockThomasSolve B A C d₂ M := by
  ext m i
  have hadd := blockThomasSolve_add_rhs B A C (d₁ - d₂) d₂ M
  rw [sub_add_cancel] at hadd
  have h := congrFun (congrFun hadd m) i
  have h1 := eq_sub_of_add_eq h.symm
  simpa using h1

end BlockThomasSweep

/-! ### 3. Equivalence, Uniqueness, and Invertibility Theorems -/

section BlockThomasTheorems

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private lemma mulVec_eq_iff_eq_inv_mulVec {P : Matrix ι ι R} (hP : IsUnit P) (u v : ι → R) :
    P *ᵥ u = v ↔ u = P⁻¹ *ᵥ v := by
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  constructor
  · intro h; rw [← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  · intro h; rw [h, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

private lemma blockThomas_step_zero_iff {B A C : ℕ → Matrix ι ι R} {d : ℕ → (ι → R)}
    (hP0 : IsUnit (blockThomasPivot B A C 0)) (x₀ x₁ : ι → R) :
    A 0 *ᵥ x₀ + C 0 *ᵥ x₁ = d 0 ↔
      x₀ = blockThomasR B A C 0 *ᵥ x₁ + blockThomasY B A C d 0 := by
  have hA0 : IsUnit (A 0) := by simpa [blockThomasPivot_zero] using hP0
  rw [← eq_sub_iff_add_eq, mulVec_eq_iff_eq_inv_mulVec hA0, blockThomasR_def,
    blockThomasPivot_zero, blockThomasY_zero, Matrix.neg_mul, neg_mulVec, mulVec_sub,
    ← mulVec_mulVec, sub_eq_add_neg, add_comm]

private lemma blockThomas_step_succ_iff {B A C : ℕ → Matrix ι ι R} {d : ℕ → (ι → R)}
    {m : ℕ} (hPm : IsUnit (blockThomasPivot B A C (m + 1))) {x₀ x₁ x₂ : ι → R}
    (hx₀ : x₀ = blockThomasR B A C m *ᵥ x₁ + blockThomasY B A C d m) :
    B (m + 1) *ᵥ x₀ + A (m + 1) *ᵥ x₁ + C (m + 1) *ᵥ x₂ = d (m + 1) ↔
      x₁ = blockThomasR B A C (m + 1) *ᵥ x₂ + blockThomasY B A C d (m + 1) := by
  have hlhs : B (m + 1) *ᵥ x₀ + A (m + 1) *ᵥ x₁ =
      blockThomasPivot B A C (m + 1) *ᵥ x₁ + B (m + 1) *ᵥ blockThomasY B A C d m := by
    rw [hx₀, mulVec_add, mulVec_mulVec, blockThomasPivot_succ, add_mulVec]; abel
  rw [hlhs, add_assoc, add_comm (B (m + 1) *ᵥ blockThomasY B A C d m), ← add_assoc,
    ← eq_sub_iff_add_eq, ← eq_sub_iff_add_eq, mulVec_eq_iff_eq_inv_mulVec hPm,
    blockThomasR_def, blockThomasY_succ, Matrix.neg_mul, neg_mulVec, mulVec_sub,
    ← mulVec_mulVec, sub_eq_add_neg, add_comm]

private lemma blockThomas_step_last_iff {B A C : ℕ → Matrix ι ι R} {d : ℕ → (ι → R)}
    {M : ℕ} (hM : 0 < M) {xprev xM : ι → R}
    (hxprev : xprev = blockThomasR B A C (M - 1) *ᵥ xM + blockThomasY B A C d (M - 1)) :
    B M *ᵥ xprev + A M *ᵥ xM = d M ↔
      blockThomasPivot B A C M *ᵥ xM = d M - B M *ᵥ blockThomasY B A C d (M - 1) := by
  have hlhs : B M *ᵥ xprev + A M *ᵥ xM =
      blockThomasPivot B A C M *ᵥ xM + B M *ᵥ blockThomasY B A C d (M - 1) := by
    rw [hxprev, mulVec_add, mulVec_mulVec, blockThomasPivot_of_pos B A C hM, add_mulVec]; abel
  rw [hlhs, eq_sub_iff_add_eq]

/-- Characterization of the reduced backward recurrence `∀ m < M, x_m = R_m *ᵥ x_{m + 1} + y_m`
on `{0, ..., M}` as agreement with `Matrix.blockThomasBack` seeded at `x M`. -/
theorem eq_blockThomasBack_iff_reduced (B A C : ℕ → Matrix ι ι R) (d : ℕ → (ι → R))
    (M : ℕ) (x : ℕ → (ι → R)) :
    (∀ m < M, x m = blockThomasR B A C m *ᵥ x (m + 1) + blockThomasY B A C d m) ↔
      ∀ m ≤ M, x m = blockThomasBack B A C d M (x M) m := by
  constructor
  · intro hred m hmM
    refine nat_le_downward_rec (fun n ↦ x n = blockThomasBack B A C d M (x M) n) m hmM
      (by rw [blockThomasBack_self]) (fun k hk ih ↦ ?_)
    rw [hred k hk, blockThomasBack_of_lt hk, ih]
  · intro hback m hm
    rw [hback m hm.le, blockThomasBack_of_lt hm, hback (m + 1) hm]

/-- **Block-Thomas Forward-Elimination Equivalence Theorem**: for `0 < M`, provided every strict
prefix pivot `blockThomasPivot B A C m` (`m < M`) is a unit in `Matrix ι ι R`, a block vector `x`
solves the `(M + 1)`-block tridiagonal system if and only if its terminal block `x M` satisfies the
reduced equation `P_M *ᵥ x_M = d_M - B_M *ᵥ y_{M - 1}` and all preceding blocks satisfy the
backward recurrence `x_m = R_m *ᵥ x_{m + 1} + y_m`. -/
theorem isBlockTridiagSol_iff_back_and_reduced
    {B A C : ℕ → Matrix ι ι R} {d : ℕ → (ι → R)} {M : ℕ} (hM : 0 < M)
    (hP : ∀ m < M, IsUnit (blockThomasPivot B A C m)) (x : ℕ → (ι → R)) :
    IsBlockTridiagSol B A C d M x ↔
      (blockThomasPivot B A C M *ᵥ x M = d M - B M *ᵥ blockThomasY B A C d (M - 1)) ∧
      (∀ m < M, x m = blockThomasR B A C m *ᵥ x (m + 1) + blockThomasY B A C d m) := by
  rw [isBlockTridiagSol_succ_blocks_iff B A C d hM]
  constructor
  · -- Step 1: Forward sweep by induction on `m < M`, then reduce the terminal equation at `M`.
    rintro ⟨h0, hmid, hlast⟩
    have hred : ∀ m < M, x m = blockThomasR B A C m *ᵥ x (m + 1) + blockThomasY B A C d m := by
      intro m hm
      induction m with
      | zero => exact (blockThomas_step_zero_iff (hP 0 hM) (x 0) (x 1)).mp h0
      | succ m ih =>
        have ih' := ih (Nat.lt_of_succ_lt hm)
        exact (blockThomas_step_succ_iff (hP (m + 1) hm) ih').mp
          (hmid (m + 1) (Nat.succ_pos m) hm)
    have hsub : M - 1 + 1 = M := Nat.sub_add_cancel hM
    have hprev := hred (M - 1) (Nat.sub_lt hM zero_lt_one)
    rw [hsub] at hprev
    exact ⟨(blockThomas_step_last_iff hM hprev).mp hlast, hred⟩
  · -- Step 2: Reconstruct the initial, interior, and terminal block equations from the reduction.
    rintro ⟨hlast, hred⟩
    have hsub : M - 1 + 1 = M := Nat.sub_add_cancel hM
    have hprev := hred (M - 1) (Nat.sub_lt hM zero_lt_one)
    rw [hsub] at hprev
    refine ⟨(blockThomas_step_zero_iff (hP 0 hM) (x 0) (x 1)).mpr (hred 0 hM), ?_,
      (blockThomas_step_last_iff hM hprev).mpr hlast⟩
    intro m hm1 hmM
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact (blockThomas_step_succ_iff (hP (k + 1) hmM) (hred k (Nat.lt_of_succ_lt hmM))).mpr
      (hred (k + 1) hmM)

/-- **Homogeneous Block-Thomas Reduction Theorem**: for any `M : ℕ` (including `M = 0`), provided
every strict prefix pivot `blockThomasPivot B A C m` (`m < M`) is a unit, a block vector `x` solves
the homogeneous system (`d = 0`) if and only if `P_M *ᵥ x_M = 0` and
`x_m = R_m *ᵥ x_{m + 1}` for all `m < M`. -/
theorem isBlockTridiagSol_zero_iff_reduced
    {B A C : ℕ → Matrix ι ι R} {M : ℕ}
    (hP : ∀ m < M, IsUnit (blockThomasPivot B A C m)) (x : ℕ → (ι → R)) :
    IsBlockTridiagSol B A C 0 M x ↔
      blockThomasPivot B A C M *ᵥ x M = 0 ∧
      ∀ m < M, x m = blockThomasR B A C m *ᵥ x (m + 1) := by
  by_cases hM : M = 0
  · subst hM
    simp only [isBlockTridiagSol_zero_blocks_iff, Pi.zero_apply, blockThomasPivot_zero,
      Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    rw [isBlockTridiagSol_iff_back_and_reduced hMpos hP]
    simp only [Pi.zero_apply, blockThomasY_zero_rhs, mulVec_zero, sub_zero, add_zero]

/-- **Block-Thomas Exact Solution Equivalence**: if every pivot `blockThomasPivot B A C m`
(`m ≤ M`) is a unit, then `x` solves `IsBlockTridiagSol B A C d M x` if and only if `x` agrees
with `Matrix.blockThomasSolve B A C d M` on `{0, ..., M}`. -/
theorem isBlockTridiagSol_iff_eq_blockThomasSolve
    {B A C : ℕ → Matrix ι ι R} (d : ℕ → (ι → R)) {M : ℕ}
    (hP : ∀ m ≤ M, IsUnit (blockThomasPivot B A C m)) (x : ℕ → (ι → R)) :
    IsBlockTridiagSol B A C d M x ↔ ∀ m ≤ M, x m = blockThomasSolve B A C d M m := by
  by_cases hM : M = 0
  · subst hM
    have hA0 : IsUnit (A 0) := by simpa [blockThomasPivot_zero] using hP 0 le_rfl
    rw [isBlockTridiagSol_zero_blocks_iff, mulVec_eq_iff_eq_inv_mulVec hA0, ← blockThomasSolve_zero]
    exact ⟨fun hx m hm ↦ by rw [Nat.eq_zero_of_le_zero hm]; exact hx, fun hx ↦ hx 0 le_rfl⟩
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    rw [isBlockTridiagSol_iff_back_and_reduced hMpos (fun m hm ↦ hP m hm.le),
      mulVec_eq_iff_eq_inv_mulVec (hP M le_rfl), ← blockThomasSolve_self_of_pos B A C d hMpos]
    constructor
    · rintro ⟨hxM, hred⟩ m hmM
      refine nat_le_downward_rec (fun n ↦ x n = blockThomasSolve B A C d M n) m hmM hxM
        (fun k hk ih ↦ ?_)
      rw [hred k hk, blockThomasSolve_of_lt hk, ih]
    · intro hsol
      refine ⟨hsol M le_rfl, fun m hm ↦ ?_⟩
      rw [hsol m hm.le, blockThomasSolve_of_lt hm, hsol (m + 1) hm]

/-- Under unit pivots `∀ m ≤ M, IsUnit (blockThomasPivot B A C m)`, `Matrix.blockThomasSolve`
solves the block-tridiagonal system. -/
theorem isBlockTridiagSol_blockThomasSolve
    {B A C : ℕ → Matrix ι ι R} (d : ℕ → (ι → R)) {M : ℕ}
    (hP : ∀ m ≤ M, IsUnit (blockThomasPivot B A C m)) :
    IsBlockTridiagSol B A C d M (blockThomasSolve B A C d M) :=
  (isBlockTridiagSol_iff_eq_blockThomasSolve d hP _).mpr fun _ _ ↦ rfl

/-- Under unit pivots `∀ m ≤ M, IsUnit (blockThomasPivot B A C m)`, any solution `x` agrees with
`Matrix.blockThomasSolve B A C d M` at every block index `m ≤ M`. -/
theorem eq_blockThomasSolve_of_isBlockTridiagSol
    {B A C : ℕ → Matrix ι ι R} {d : ℕ → (ι → R)} {M : ℕ}
    (hP : ∀ m ≤ M, IsUnit (blockThomasPivot B A C m)) {x : ℕ → (ι → R)}
    (hx : IsBlockTridiagSol B A C d M x) :
    ∀ m ≤ M, x m = blockThomasSolve B A C d M m :=
  (isBlockTridiagSol_iff_eq_blockThomasSolve d hP x).mp hx

/-- **Unique Solvability (Zero-Extended Sequence Form)**: under unit pivots
`∀ m ≤ M, IsUnit (blockThomasPivot B A C m)`, there exists a unique sequence `x : ℕ → (ι → R)`
solving `IsBlockTridiagSol B A C d M x` and vanishing above `M` (namely `blockThomasSolve`). -/
theorem existsUnique_isBlockTridiagSol_of_isUnit
    {B A C : ℕ → Matrix ι ι R} (d : ℕ → (ι → R)) {M : ℕ}
    (hP : ∀ m ≤ M, IsUnit (blockThomasPivot B A C m)) :
    ∃! x : ℕ → (ι → R), IsBlockTridiagSol B A C d M x ∧ ∀ m, M < m → x m = 0 := by
  refine ⟨blockThomasSolve B A C d M,
    ⟨isBlockTridiagSol_blockThomasSolve d hP, fun _ hm ↦ blockThomasSolve_of_gt hm⟩,
    fun x ⟨hx, hgt⟩ ↦ ?_⟩
  ext m i
  by_cases hm : m ≤ M
  · exact congrFun (eq_blockThomasSolve_of_isBlockTridiagSol hP hx m hm) i
  · rw [hgt m (Nat.lt_of_not_ge hm), blockThomasSolve_of_gt (Nat.lt_of_not_ge hm)]

/-- **Unique Solvability on `{0, ..., M}` (`Fin (M + 1)` Form)**: under unit pivots
`∀ m ≤ M, IsUnit (blockThomasPivot B A C m)`, there exists a unique finite block vector
`x : Fin (M + 1) → (ι → R)` solving `IsBlockTridiagSol B A C d M`. -/
theorem existsUnique_isBlockTridiagSol_fin_of_isUnit
    {B A C : ℕ → Matrix ι ι R} (d : ℕ → (ι → R)) {M : ℕ}
    (hP : ∀ m ≤ M, IsUnit (blockThomasPivot B A C m)) :
    ∃! x : Fin (M + 1) → (ι → R),
      IsBlockTridiagSol B A C d M
        (fun m ↦ if h : m ≤ M then x ⟨m, Nat.lt_succ_of_le h⟩ else 0) := by
  let xFin : Fin (M + 1) → (ι → R) := fun m ↦ blockThomasSolve B A C d M m
  refine ⟨xFin, ?_, fun x hx ↦ ?_⟩
  · refine (isBlockTridiagSol_congr (fun _ _ ↦ rfl) fun m hm ↦ ?_).mpr
      (isBlockTridiagSol_blockThomasSolve d hP)
    simp [xFin, hm]
  · ext ⟨m, hm⟩ i
    have hsol := eq_blockThomasSolve_of_isBlockTridiagSol hP hx m (Nat.le_of_lt_succ hm)
    simp only [Nat.le_of_lt_succ hm, ↓reduceDIte] at hsol
    exact congrFun hsol i

/-- **Full Block-Matrix Invertibility Equivalence**: provided every strict prefix pivot
`blockThomasPivot B A C m` (`m < M`) is a unit, the assembled block-tridiagonal matrix
`blockTridiagMatrix B A C M` is a unit if and only if the final Schur pivot
`blockThomasPivot B A C M` is a unit. -/
theorem isUnit_blockTridiagMatrix_iff
    {B A C : ℕ → Matrix ι ι R} {M : ℕ}
    (hP : ∀ m < M, IsUnit (blockThomasPivot B A C m)) :
    IsUnit (blockTridiagMatrix B A C M) ↔ IsUnit (blockThomasPivot B A C M) := by
  constructor
  · -- Step 1: Invertibility of the full block matrix gives surjectivity of `P_M *ᵥ ·`.
    intro hmat
    have hsurj : Function.Surjective (blockTridiagMatrix B A C M).mulVec :=
      mulVec_surjective_iff_isUnit.mpr hmat
    refine mulVec_surjective_iff_isUnit.mp fun rhs ↦ ?_
    let w : Fin (M + 1) × ι → R := fun p ↦ if (p.1 : ℕ) = M then rhs p.2 else 0
    obtain ⟨v, hv⟩ := hsurj w
    let x : ℕ → (ι → R) :=
      fun m ↦ if h : m ≤ M then fun i ↦ v (⟨m, Nat.lt_succ_of_le h⟩, i) else 0
    let d : ℕ → (ι → R) := fun m ↦ if m = M then rhs else 0
    have hsol : IsBlockTridiagSol B A C d M x := by
      refine (isBlockTridiagSol_iff_blockTridiagMatrix_mulVec B A C d M x).mpr ?_
      have hx_eq : (fun p : Fin (M + 1) × ι ↦ x p.1 p.2) = v := by
        ext ⟨m, i⟩; simp [x, Nat.le_of_lt_succ m.isLt]
      have hd_eq : (fun p : Fin (M + 1) × ι ↦ d p.1 p.2) = w := by
        ext ⟨m, i⟩
        by_cases hm : (m : ℕ) = M <;> simp [d, w, hm]
      rw [hx_eq, hd_eq]; exact hv
    refine ⟨x M, ?_⟩
    by_cases hM0 : M = 0
    · subst hM0
      rw [blockThomasPivot_zero]
      have h0 := (isBlockTridiagSol_zero_blocks_iff B A C d x).mp hsol
      simpa [d] using h0
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
      have hred := ((isBlockTridiagSol_iff_back_and_reduced hMpos hP x).mp hsol).1
      have hy0 : blockThomasY B A C d (M - 1) = 0 :=
        blockThomasY_eq_zero_of_eq_zero B A C fun k hk ↦ by
          have hne : k ≠ M := by omega
          simp [d, hne]
      simpa [d, hy0] using hred
  · -- Step 2: Unit `P_M` plus unit prefix pivots yields surjectivity of `blockTridiagMatrix *ᵥ ·`.
    intro hPM
    refine mulVec_surjective_iff_isUnit.mp fun w ↦ ?_
    have hPall : ∀ m ≤ M, IsUnit (blockThomasPivot B A C m) := fun m hm ↦ by
      rcases lt_or_eq_of_le hm with hlt | rfl
      · exact hP m hlt
      · exact hPM
    let d : ℕ → (ι → R) :=
      fun m ↦ if h : m ≤ M then fun i ↦ w (⟨m, Nat.lt_succ_of_le h⟩, i) else 0
    refine ⟨fun p ↦ blockThomasSolve B A C d M p.1 p.2, ?_⟩
    have hsol := (isBlockTridiagSol_iff_blockTridiagMatrix_mulVec B A C d M
      (blockThomasSolve B A C d M)).mp (isBlockTridiagSol_blockThomasSolve d hPall)
    rw [hsol]
    ext ⟨m, i⟩
    simp [d, Nat.le_of_lt_succ m.isLt]

/-- Under unit pivots `∀ m ≤ M, IsUnit (blockThomasPivot B A C m)`, the assembled
block-tridiagonal matrix `Matrix.blockTridiagMatrix B A C M` is a unit. -/
theorem isUnit_blockTridiagMatrix_of_isUnit
    {B A C : ℕ → Matrix ι ι R} {M : ℕ}
    (hP : ∀ m ≤ M, IsUnit (blockThomasPivot B A C m)) :
    IsUnit (blockTridiagMatrix B A C M) :=
  (isUnit_blockTridiagMatrix_iff fun m hm ↦ hP m hm.le).mpr (hP M le_rfl)

end BlockThomasTheorems

/-! ### 4. Concrete `Fin 2` Active and Sharpness Witnesses -/

section BlockThomasWitnesses

/-- Concrete `Fin 2` active witness of length `M = 2` (`m = 0, 1, 2`) over `ℤ` with nontrivial
off-diagonal blocks `B 1, B 2, C 0, C 1` and non-diagonal blocks `A 0, A 1, A 2`: verifies
unimodular `IsUnit` pivots `P 0, P 1, P 2`, invertibility of `blockTridiagMatrix B A C 2`,
unique solvability, and exact recovery of the solution `xStar` by `blockThomasSolve`. -/
theorem blockThomas_fin_two_active_witness :
    let mat2 := fun (a b c d : ℤ) ↦ Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
    let vec2 := fun (a b : ℤ) ↦ fun i : Fin 2 ↦ if i = 0 then a else b
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℤ
      | 1 => mat2 1 0 1 1
      | 2 => mat2 1 1 0 1
      | _ => 0
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℤ
      | 0 => mat2 2 1 1 1
      | 1 => mat2 3 1 1 2
      | 2 => mat2 2 1 3 2
      | _ => 0
    let C : ℕ → Matrix (Fin 2) (Fin 2) ℤ
      | 0 => mat2 1 1 0 1
      | 1 => mat2 0 1 1 1
      | _ => 0
    let d : ℕ → (Fin 2 → ℤ)
      | 0 => vec2 3 2
      | 1 => vec2 1 3
      | 2 => vec2 2 2
      | _ => 0
    let xStar : ℕ → (Fin 2 → ℤ)
      | 0 => vec2 1 0
      | 1 => vec2 0 1
      | 2 => vec2 1 (-1)
      | _ => 0
    B 1 ≠ 0 ∧ B 2 ≠ 0 ∧ C 0 ≠ 0 ∧ C 1 ≠ 0 ∧
      (∀ m ≤ 2, IsUnit (blockThomasPivot B A C m)) ∧
      IsUnit (blockTridiagMatrix B A C 2) ∧
      (∃! x : ℕ → (Fin 2 → ℤ), IsBlockTridiagSol B A C d 2 x ∧ ∀ m, 2 < m → x m = 0) ∧
      IsBlockTridiagSol B A C d 2 xStar ∧
      blockThomasSolve B A C d 2 = xStar := by
  intro mat2 vec2 B A C d xStar
  -- Step 1: Verify nontriviality of the coupling blocks `B 1, B 2, C 0, C 1`.
  have hmat : mat2 = finTwoMat (R := ℤ) := rfl
  have hvec : vec2 = finTwoVec (R := ℤ) := rfl
  have hB1 : B 1 ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [B, mat2] at h00
  have hB2 : B 2 ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [B, mat2] at h00
  have hC0 : C 0 ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [C, mat2] at h00
  have hC1 : C 1 ≠ 0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [C, mat2] at h01
  -- Step 2: Compute the forward-sweep pivots `P 0, P 1, P 2`, multipliers `R 0, R 1`, and units.
  have hP0_eq : blockThomasPivot B A C 0 = finTwoMat 2 1 1 1 := rfl
  have hP0_inv : (blockThomasPivot B A C 0)⁻¹ = finTwoMat 1 (-1) (-1) 2 := by
    refine inv_eq_left_inv ?_
    rw [hP0_eq]; ext i j
    fin_cases i <;> fin_cases j <;> simp [finTwoMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hP0_unit : IsUnit (blockThomasPivot B A C 0) := by
    rw [hP0_eq]; exact isUnit_finTwoMat_of_det_eq_one (by decide)
  have hR0_eq : blockThomasR B A C 0 = finTwoMat (-1) 0 1 (-1) := by
    rw [blockThomasR_def, hP0_inv]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C, hmat, finTwoMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hP1_eq : blockThomasPivot B A C 1 = finTwoMat 2 1 1 1 := by
    rw [blockThomasPivot_succ, hR0_eq]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, hmat, finTwoMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hP1_inv : (blockThomasPivot B A C 1)⁻¹ = finTwoMat 1 (-1) (-1) 2 := by
    refine inv_eq_left_inv ?_
    rw [hP1_eq]; ext i j
    fin_cases i <;> fin_cases j <;> simp [finTwoMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hP1_unit : IsUnit (blockThomasPivot B A C 1) := by
    rw [hP1_eq]; exact isUnit_finTwoMat_of_det_eq_one (by decide)
  have hR1_eq : blockThomasR B A C 1 = finTwoMat 1 0 (-2) (-1) := by
    rw [blockThomasR_def, hP1_inv]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C, hmat, finTwoMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hP2_eq : blockThomasPivot B A C 2 = finTwoMat 1 0 1 1 := by
    rw [blockThomasPivot_succ, hR1_eq]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, hmat, finTwoMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hP2_unit : IsUnit (blockThomasPivot B A C 2) := by
    rw [hP2_eq]; exact isUnit_finTwoMat_of_det_eq_one (by decide)
  have hPall : ∀ m ≤ 2, IsUnit (blockThomasPivot B A C m) := fun m hm ↦ by
    rcases m with _ | _ | _ | k
    · exact hP0_unit
    · exact hP1_unit
    · exact hP2_unit
    · omega
  -- Step 3: Verify `xStar` solves the system and matches `blockThomasSolve B A C d 2`.
  have hsol : IsBlockTridiagSol B A C d 2 xStar := by
    rw [isBlockTridiagSol_succ_blocks_iff B A C d (by decide : 0 < 2)]
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [A, C, d, xStar, hmat, hvec, finTwoMat, finTwoVec, mulVec_apply_eq_sum,
          Fin.sum_univ_two]
    · intro m hm1 hm2
      have hm : m = 1 := by omega
      subst hm
      ext i; fin_cases i <;>
        simp [B, A, C, d, xStar, hmat, hvec, finTwoMat, finTwoVec, mulVec_apply_eq_sum,
          Fin.sum_univ_two]
    · ext i; fin_cases i <;>
        simp [B, A, d, xStar, hmat, hvec, finTwoMat, finTwoVec, mulVec_apply_eq_sum,
          Fin.sum_univ_two]
  have hsolve : blockThomasSolve B A C d 2 = xStar := by
    ext m i
    by_cases hm : m ≤ 2
    · exact congrFun (eq_blockThomasSolve_of_isBlockTridiagSol hPall hsol m hm).symm i
    · have hgt : 2 < m := Nat.lt_of_not_ge hm
      rw [blockThomasSolve_of_gt hgt]
      rcases m with _ | _ | _ | k
      · omega
      · omega
      · omega
      · simp [xStar]
  exact ⟨hB1, hB2, hC0, hC1, hPall, isUnit_blockTridiagMatrix_of_isUnit hPall,
    existsUnique_isBlockTridiagSol_of_isUnit d hPall, hsol, hsolve⟩

/-- Singular-pivot sharpness witness on `Fin 2` over any nontrivial commutative ring `R`:
for `M = 1` with `A 0 = I_2`, `C 0 = I_2`, `B 1 = I_2`, and shear `A 1 = [[1, 1], [0, 1]]`,
all block entries `A 0, A 1, B 1, C 0` and the prefix pivot `P 0` are units, yet the terminal pivot
`P 1 = [[0, 1], [0, 0]]` is nonzero and singular (`¬ IsUnit (P 1)`), causing `blockTridiagMatrix`
to fail invertibility, the homogeneous system to admit multiple solutions, and an inhomogeneous
system to admit no solution. -/
theorem blockThomas_singular_pivot_sharpness_witness {R : Type*} [CommRing R] [Nontrivial R] :
    let mat2 := fun (a b c d : R) ↦ Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
    let vec2 := fun (a b : R) ↦ fun i : Fin 2 ↦ if i = 0 then a else b
    let B : ℕ → Matrix (Fin 2) (Fin 2) R
      | 1 => 1
      | _ => 0
    let A : ℕ → Matrix (Fin 2) (Fin 2) R
      | 0 => 1
      | 1 => mat2 1 1 0 1
      | _ => 0
    let C : ℕ → Matrix (Fin 2) (Fin 2) R
      | 0 => 1
      | _ => 0
    let dBad : ℕ → (Fin 2 → R)
      | 1 => vec2 0 1
      | _ => 0
    IsUnit (A 0) ∧ IsUnit (A 1) ∧ IsUnit (B 1) ∧ IsUnit (C 0) ∧
      (∀ m < 1, IsUnit (blockThomasPivot B A C m)) ∧
      blockThomasPivot B A C 1 ≠ 0 ∧
      ¬ IsUnit (blockThomasPivot B A C 1) ∧
      ¬ IsUnit (blockTridiagMatrix B A C 1) ∧
      (∃ x₁ x₂ : ℕ → (Fin 2 → R),
        IsBlockTridiagSol B A C 0 1 x₁ ∧ IsBlockTridiagSol B A C 0 1 x₂ ∧
        x₁ 0 ≠ x₂ 0 ∧ x₁ 1 ≠ x₂ 1) ∧
      ¬ ∃ x : ℕ → (Fin 2 → R), IsBlockTridiagSol B A C dBad 1 x := by
  intro mat2 vec2 B A C dBad
  -- Step 1: Verify unitness of all individual blocks and the prefix pivot `P 0`.
  have hmat : mat2 = finTwoMat (R := R) := rfl
  have hA0 : IsUnit (A 0) := by simp [A]
  have hA1 : IsUnit (A 1) := by
    change IsUnit (finTwoMat (1 : R) 1 0 1)
    exact isUnit_finTwoMat_of_det_eq_one (by simp)
  have hB1 : IsUnit (B 1) := by simp [B]
  have hC0 : IsUnit (C 0) := by simp [C]
  have hP0 : ∀ m < 1, IsUnit (blockThomasPivot B A C m) := fun m hm ↦ by
    have hm0 : m = 0 := Nat.lt_one_iff.mp hm
    subst hm0; simpa [blockThomasPivot_zero] using hA0
  -- Step 2: Evaluate `P 1 = [[0, 1], [0, 0]]` and deduce singularity of `P 1` and the block matrix.
  have hP1_eq : blockThomasPivot B A C 1 = finTwoMat 0 1 0 0 := by
    rw [blockThomasPivot_succ, blockThomasR_def, blockThomasPivot_zero]
    have hA0_eq : A 0 = 1 := rfl
    have hB1_eq : B 1 = 1 := rfl
    have hC0_eq : C 0 = 1 := rfl
    rw [hA0_eq, hB1_eq, hC0_eq, inv_one, Matrix.neg_mul, Matrix.one_mul, Matrix.one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, hmat, finTwoMat]
  have hP1_ne : blockThomasPivot B A C 1 ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [hP1_eq] at h01
    simp [finTwoMat] at h01
  have hP1_not_unit : ¬ IsUnit (blockThomasPivot B A C 1) := by
    intro h
    have hdet : IsUnit (blockThomasPivot B A C 1).det := (isUnit_iff_isUnit_det _).mp h
    have hzero : (blockThomasPivot B A C 1).det = 0 := by
      rw [hP1_eq, det_fin_two]; simp [finTwoMat]
    rw [hzero] at hdet
    exact not_isUnit_zero hdet
  have hmat_not_unit : ¬ IsUnit (blockTridiagMatrix B A C 1) := by
    rw [isUnit_blockTridiagMatrix_iff hP0]
    exact hP1_not_unit
  -- Step 3: Exhibit two distinct homogeneous solutions and an unsolvable inhomogeneous RHS.
  have hnonuniq : ∃ x₁ x₂ : ℕ → (Fin 2 → R),
      IsBlockTridiagSol B A C 0 1 x₁ ∧ IsBlockTridiagSol B A C 0 1 x₂ ∧
      x₁ 0 ≠ x₂ 0 ∧ x₁ 1 ≠ x₂ 1 := by
    let x₂ : ℕ → (Fin 2 → R)
      | 0 => vec2 (-1) 0
      | 1 => vec2 1 0
      | _ => 0
    refine ⟨0, x₂, isBlockTridiagSol_zero B A C 1, ?_, ?_, ?_⟩
    · rw [isBlockTridiagSol_zero_iff_reduced hP0]
      refine ⟨?_, fun m hm ↦ ?_⟩
      · rw [hP1_eq]
        ext i; fin_cases i <;> simp [x₂, finTwoMat, vec2, mulVec_apply_eq_sum]
      · have hm0 : m = 0 := Nat.lt_one_iff.mp hm
        subst hm0
        rw [blockThomasR_def, blockThomasPivot_zero]
        have hA0_eq : A 0 = 1 := rfl
        have hC0_eq : C 0 = 1 := rfl
        rw [hA0_eq, hC0_eq, inv_one, Matrix.neg_mul, Matrix.one_mul, neg_mulVec, one_mulVec]
        ext i; fin_cases i <;> simp [x₂, vec2]
    · intro h
      have h00 := congrFun h 0
      simp [x₂, vec2] at h00
    · intro h
      have h10 := congrFun h 0
      simp [x₂, vec2] at h10
  have hnonsol : ¬ ∃ x : ℕ → (Fin 2 → R), IsBlockTridiagSol B A C dBad 1 x := by
    rintro ⟨x, hx⟩
    have hred := ((isBlockTridiagSol_iff_back_and_reduced (by decide : 0 < 1) hP0 x).mp hx).1
    have hy0 : blockThomasY B A C dBad 0 = 0 := by
      simp [blockThomasY_zero, dBad]
    rw [Nat.sub_self, hy0, mulVec_zero, sub_zero, hP1_eq] at hred
    have h1 := congrFun hred 1
    simp [dBad, finTwoMat, vec2, mulVec_apply_eq_sum] at h1
  exact ⟨hA0, hA1, hB1, hC0, hP0, hP1_ne, hP1_not_unit, hmat_not_unit, hnonuniq, hnonsol⟩

end BlockThomasWitnesses

end Matrix
