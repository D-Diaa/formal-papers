/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.PrincipalSubmatrix.Basic

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import Mathlib.Tactic.Linarith

/-!
# Sylvester's Criterion and Principal-Minor Characterizations over `RCLike` Fields

This module establishes Sylvester's leading-principal-minor criterion for positive definiteness
and the complete principal-minor criterion for positive semidefiniteness of Hermitian matrices
over any `RCLike` field (in particular `ℝ` and `ℂ`), together with arbitrary finite-index and
real symmetric specializations, alternating-sign criteria for negative (semi)definiteness,
a sharpness counterexample showing that nonnegative leading principal minors do not suffice
for positive semidefiniteness, and concrete complex Hermitian witnesses.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.leadingNonnegNotPosSemidefWitness`: the `2 × 2` real symmetric matrix
  `diag(0, -1)` whose leading principal minors are nonnegative yet which is not positive
  semidefinite.
* `PaperLib.Matrix.witnessTwoComplexPosDef`: a non-real `2 × 2` complex Hermitian positive
  definite matrix with positive leading principal minors.
* `PaperLib.Matrix.witnessTwoComplexPosSemidef`: a non-real rank-one `2 × 2` complex Hermitian
  positive semidefinite singular matrix.

## Main results

* Sylvester's criterion for positive definiteness:
  `PaperLib.Matrix.IsHermitian.posDef_iff_re_leadingPrincipalMinor_pos`,
  `PaperLib.Matrix.IsHermitian.posDef_iff_re_leadingPrincipalMinor_pos_le`,
  `PaperLib.Matrix.IsHermitian.posDef_iff_leadingPrincipalMinor_pos_rclike`,
  `PaperLib.Matrix.IsSymm.posDef_iff_leadingPrincipalMinor_pos`,
  `PaperLib.Matrix.IsSymm.posDef_iff_leadingPrincipalMinor_pos_le`,
  `PaperLib.Matrix.IsHermitian.posDef_iff_re_principalMinor_pos`,
  `PaperLib.Matrix.IsHermitian.posDef_iff_re_det_principalSubmatrix_pos`
* Complete principal-minor criterion for positive semidefiniteness:
  `PaperLib.Matrix.IsHermitian.posSemidef_iff_re_principalMinor_nonneg`,
  `PaperLib.Matrix.IsHermitian.posSemidef_iff_principalMinor_nonneg_rclike`,
  `PaperLib.Matrix.IsHermitian.posSemidef_iff_re_det_principalSubmatrix_nonneg`,
  `PaperLib.Matrix.IsSymm.posSemidef_iff_principalMinor_nonneg`,
  `PaperLib.Matrix.IsSymm.posSemidef_iff_det_principalSubmatrix_nonneg`
* Negative (semi)definite alternating-sign criteria:
  `PaperLib.Matrix.IsHermitian.neg_posDef_iff_re_leadingPrincipalMinor_alternating`,
  `PaperLib.Matrix.IsHermitian.neg_posSemidef_iff_re_principalMinor_alternating`
* Sharpness counterexample:
  `PaperLib.Matrix.exists_isSymm_leadingPrincipalMinor_nonneg_not_posSemidef`

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, Cambridge,
  2013, Chapter 7, doi:10.1017/cbo9781139020411.
* G. T. Gilbert, *Positive Definite Matrices and Sylvester's Criterion*, American Mathematical
  Monthly **98** (1991), 44–46, doi:10.1080/00029890.1991.11995702.
* K. N. Swamy, *On Sylvester's criterion for positive-semidefinite matrices*, IEEE Transactions on
  Automatic Control **18** (1973), 306, doi:10.1109/tac.1973.1100319.

## Tags

Sylvester criterion, positive definite, positive semidefinite, principal minor, Hermitian matrix
-/

public section

open _root_.Matrix
open scoped Matrix ComplexOrder

namespace PaperLib.Matrix

/-! ### 1. Sylvester's criterion for positive definiteness over `RCLike` fields -/

section PosDefSylvester

/-- A `1 × 1` Hermitian matrix over an `RCLike` field with positive real part of its determinant
is positive definite. -/
private theorem posDef_fin_one_of_re_det_pos {𝕜 : Type*} [RCLike 𝕜]
    {S : Matrix (Fin 1) (Fin 1) 𝕜} (hS : S.IsHermitian) (hdet : 0 < RCLike.re S.det) :
    S.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hS fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := by
    intro h0
    apply hx
    ext i
    fin_cases i
    exact h0
  have hS_im : RCLike.im (S 0 0) = 0 := by
    have := hS.im_det_eq_zero
    rwa [det_fin_one] at this
  have hS_re : S 0 0 = (RCLike.re S.det : 𝕜) := by
    rw [det_fin_one]
    exact (RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr hS_im)).symm
  have hstar : star (x 0) * x 0 = ((‖x 0‖ ^ 2 : ℝ) : 𝕜) := by
    simpa [RCLike.star_def, RCLike.ofReal_pow] using RCLike.conj_mul (x 0)
  have hquad : star x ⬝ᵥ S *ᵥ x = ((RCLike.re S.det * ‖x 0‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.star_apply, hS_re]
    rw [show star (x 0) * ((RCLike.re S.det : 𝕜) * x 0) =
        (RCLike.re S.det : 𝕜) * (star (x 0) * x 0) by ring, hstar, RCLike.ofReal_mul]
  rw [hquad]
  have hnorm : 0 < ‖x 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  exact RCLike.pos_iff.mpr ⟨by rw [RCLike.ofReal_re]; exact mul_pos hdet hnorm,
    RCLike.ofReal_im _⟩

/-- Every leading principal minor of a Hermitian matrix over an `RCLike` field has zero
imaginary part. -/
private theorem IsHermitian.im_leadingPrincipalMinor_eq_zero {n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hp : p ≤ n) :
    RCLike.im (A.leadingPrincipalMinor hp) = 0 := by
  rw [leadingPrincipalMinor_eq_principalMinor]
  exact hA.im_principalMinor_eq_zero _

/-- Multiplying two real-valued scalars in an `RCLike` field commutes with `RCLike.re`. -/
private theorem rclike_re_mul_of_im_zero {𝕜 : Type*} [RCLike 𝕜] {a b : 𝕜}
    (ha : RCLike.im a = 0) (hb : RCLike.im b = 0) :
    RCLike.re (a * b) = RCLike.re a * RCLike.re b := by
  rw [RCLike.mul_re, ha, hb, mul_zero, sub_zero]

/-- Sylvester's criterion over any `RCLike` field: a Hermitian matrix `A : Matrix (Fin n) (Fin n) 𝕜`
is positive definite if and only if every leading principal minor `Δ₁(A), …, Δₙ(A)` has strictly
positive real part. -/
theorem IsHermitian.posDef_iff_re_leadingPrincipalMinor_pos {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    A.PosDef ↔
      ∀ k : Fin n, 0 < RCLike.re (A.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt)) := by
  constructor
  · intro hP k
    rw [leadingPrincipalMinor_eq_principalMinor]
    exact hP.re_principalMinor_pos _
  · induction n with
    | zero =>
      intro _
      exact PosDef.of_dotProduct_mulVec_pos hA fun x hx ↦ absurd (Subsingleton.elim x 0) hx
    | succ m ih =>
      intro hmin
      -- Step 1: Apply the induction hypothesis to the leading `m × m` principal submatrix `B`.
      let B : Matrix (Fin m) (Fin m) 𝕜 := A.leadingPrincipalSubmatrix (Nat.le_succ m)
      have hB_herm : B.IsHermitian := hA.submatrix (Fin.castLE (Nat.le_succ m))
      have hB_min :
          ∀ k : Fin m, 0 < RCLike.re (B.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt)) := by
        intro k
        have hsub :
            B.leadingPrincipalSubmatrix (Nat.succ_le_of_lt k.isLt) =
              A.leadingPrincipalSubmatrix (Nat.succ_le_of_lt k.castSucc.isLt) := by
          ext i j
          simp [B, leadingPrincipalSubmatrix_apply]
        have hdet :
            B.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) =
              A.leadingPrincipalMinor (Nat.succ_le_of_lt k.castSucc.isLt) := by
          rw [leadingPrincipalMinor_def, leadingPrincipalMinor_def, hsub]
        rw [hdet]
        exact hmin k.castSucc
      have hB_pos : B.PosDef := ih hB_herm hB_min
      -- Step 2: Reduce to positive definiteness of the `1 × 1` principal Schur complement.
      let s : Finset (Fin (m + 1)) :=
        Finset.univ.map ⟨Fin.castLE (Nat.le_succ m), Fin.castLE_injective (Nat.le_succ m)⟩
      let e := finCastLEMemEquiv (Nat.le_succ m)
      have hAs_eq : A.finsetPrincipalSubmatrix s = B.submatrix e e := by
        have hre :=
          reindex_finsetPrincipalSubmatrix_castLE_eq_leadingPrincipalSubmatrix A (Nat.le_succ m)
        change (A.finsetPrincipalSubmatrix s).reindex e e = B at hre
        rw [← hre, reindex_apply, submatrix_submatrix]
        ext i j
        simp
      have hAs_pos : (A.finsetPrincipalSubmatrix s).PosDef := by
        rw [hAs_eq]
        exact hB_pos.submatrix e.injective
      rw [hA.posDef_iff_principalSchurComplement hAs_pos]
      have hlast_mem : Fin.last m ∈ sᶜ := by
        rw [Finset.mem_compl, Finset.mem_map]
        rintro ⟨j, _, hj⟩
        change Fin.castLE (Nat.le_succ m) j = Fin.last m at hj
        have hval := congrArg Fin.val hj
        simp only [Fin.val_castLE, Fin.val_last] at hval
        omega
      let e1 : ↥sᶜ ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨Fin.last m, hlast_mem⟩
          left_inv := by
            rintro ⟨i, hi⟩
            ext
            rw [Finset.mem_compl, Finset.mem_map] at hi
            by_contra hne
            have hi_le : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
            have hlt : i.val < m := lt_of_le_of_ne hi_le (Ne.symm hne)
            exact hi ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          right_inv := fun i ↦ by fin_cases i; rfl }
      -- Step 3: Deduce positive determinant of the Schur complement via Schur factorization.
      have hunit : IsUnit (A.principalMinor s) := by
        rw [← det_finsetPrincipalSubmatrix_eq_principalMinor]
        exact (isUnit_iff_isUnit_det _).mp hAs_pos.isUnit
      have hfac := det_eq_principalMinor_mul_det_principalSchurComplement A s hunit
      have hA_det_pos : 0 < RCLike.re A.det := by
        have hself : A.leadingPrincipalMinor (Nat.succ_le_of_lt (Fin.last m).isLt) = A.det :=
          leadingPrincipalMinor_self A (le_rfl : m + 1 ≤ m + 1)
        simpa [hself] using hmin (Fin.last m)
      have hs_det_pos : 0 < RCLike.re (A.principalMinor s) := by
        have h1 := hAs_pos.re_principalMinor_pos Finset.univ
        rwa [principalMinor_univ, det_finsetPrincipalSubmatrix_eq_principalMinor] at h1
      have hS_herm : (A.principalSchurComplement s).IsHermitian := hA.principalSchurComplement s
      have hre_fac :
          RCLike.re A.det =
            RCLike.re (A.principalMinor s) * RCLike.re (A.principalSchurComplement s).det := by
        rw [hfac]
        exact rclike_re_mul_of_im_zero (hA.im_principalMinor_eq_zero s) hS_herm.im_det_eq_zero
      have hS_re_pos : 0 < RCLike.re (A.principalSchurComplement s).det := by
        by_contra hle
        push Not at hle
        have : RCLike.re (A.principalMinor s) * RCLike.re (A.principalSchurComplement s).det ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hs_det_pos.le hle
        linarith
      let S1 : Matrix (Fin 1) (Fin 1) 𝕜 := (A.principalSchurComplement s).submatrix e1.symm e1.symm
      have hS1_det : S1.det = (A.principalSchurComplement s).det :=
        det_submatrix_equiv_self e1.symm _
      have hS1_pos : S1.PosDef :=
        posDef_fin_one_of_re_det_pos (hS_herm.submatrix e1.symm) (by rwa [hS1_det])
      have hS_eq : A.principalSchurComplement s = S1.submatrix e1 e1 := by
        ext i j
        simp [S1]
      rw [hS_eq]
      exact hS1_pos.submatrix e1.injective

/-- Sylvester's criterion in `p ≤ n` form over any `RCLike` field. -/
theorem IsHermitian.posDef_iff_re_leadingPrincipalMinor_pos_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ (p : ℕ) (hp : p ≤ n), 0 < RCLike.re (A.leadingPrincipalMinor hp) := by
  rw [IsHermitian.posDef_iff_re_leadingPrincipalMinor_pos hA]
  constructor
  · intro h p hp
    cases p with
    | zero =>
      rw [leadingPrincipalMinor_zero]
      simp
    | succ k =>
      exact h ⟨k, Nat.lt_of_succ_le hp⟩
  · intro h k
    exact h (k.val + 1) (Nat.succ_le_of_lt k.isLt)

/-- Sylvester's criterion over any `RCLike` field expressed using the `ComplexOrder` strict order
`0 < A.leadingPrincipalMinor _`. -/
theorem IsHermitian.posDef_iff_leadingPrincipalMinor_pos_rclike {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ k : Fin n, 0 < A.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) := by
  rw [IsHermitian.posDef_iff_re_leadingPrincipalMinor_pos hA]
  refine forall_congr' fun k ↦ ?_
  conv_rhs =>
    rw [RCLike.pos_iff, and_iff_left (IsHermitian.im_leadingPrincipalMinor_eq_zero hA _)]

/-- Sylvester's criterion for a real symmetric matrix indexed by `Fin n`. -/
theorem IsSymm.posDef_iff_leadingPrincipalMinor_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    A.PosDef ↔ ∀ k : Fin n, 0 < A.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) := by
  simpa using IsHermitian.posDef_iff_re_leadingPrincipalMinor_pos (isHermitian_iff_isSymm.mpr hA)

/-- Sylvester's criterion in `p ≤ n` form for a real symmetric matrix indexed by `Fin n`. -/
theorem IsSymm.posDef_iff_leadingPrincipalMinor_pos_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    A.PosDef ↔ ∀ (p : ℕ) (hp : p ≤ n), 0 < A.leadingPrincipalMinor hp := by
  simpa using
    IsHermitian.posDef_iff_re_leadingPrincipalMinor_pos_le (isHermitian_iff_isSymm.mpr hA)

/-- Unordered finite-index positive-definiteness criterion over any `RCLike` field: a Hermitian
matrix is positive definite if and only if every principal minor has strictly positive real part. -/
theorem IsHermitian.posDef_iff_re_principalMinor_pos {n 𝕜 : Type*} [Finite n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ s : Finset n, 0 < RCLike.re (A.principalMinor s) := by
  have := Fintype.ofFinite n
  constructor
  · intro hP s
    exact hP.re_principalMinor_pos s
  · intro hmin
    let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
    let B : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) 𝕜 := A.submatrix e e
    have hB_herm : B.IsHermitian := hA.submatrix e
    have hB_pos : B.PosDef := by
      rw [IsHermitian.posDef_iff_re_leadingPrincipalMinor_pos hB_herm]
      intro k
      rw [leadingPrincipalMinor_eq_principalMinor]
      change 0 < RCLike.re ((A.submatrix e.toEmbedding e.toEmbedding).principalMinor _)
      rw [principalMinor_submatrix A e.toEmbedding _]
      exact hmin _
    have hA_eq : A = B.submatrix e.symm e.symm := by
      ext i j
      simp [B]
    rw [hA_eq]
    exact hB_pos.submatrix e.symm.injective

/-- Set-indexed positive-definiteness criterion over any `RCLike` field: a Hermitian matrix is
positive definite if and only if every set-indexed principal submatrix has determinant with
strictly positive real part. -/
theorem IsHermitian.posDef_iff_re_det_principalSubmatrix_pos {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.PosDef ↔
      ∀ (s : Set n) [DecidablePred (· ∈ s)], 0 < RCLike.re (A.principalSubmatrix s).det := by
  rw [IsHermitian.posDef_iff_re_principalMinor_pos hA]
  constructor
  · intro h s _
    rw [det_principalSubmatrix_eq_principalMinor_toFinset]
    exact h s.toFinset
  · intro h s
    have hdec : DecidablePred (· ∈ (s : Set n)) := fun x ↦ inferInstanceAs (Decidable (x ∈ s))
    have hs := @h (s : Set n) hdec
    rwa [det_principalSubmatrix_eq_principalMinor_toFinset, Finset.toFinset_coe] at hs

end PosDefSylvester

/-! ### 2. Complete principal-minor criterion for positive semidefiniteness -/

section PosSemidefCriterion

/-- For a Hermitian matrix `A` over an `RCLike` field, the Rayleigh form `star x ⬝ᵥ A *ᵥ x` has
zero imaginary part. -/
private theorem IsHermitian.im_star_dotProduct_mulVec_eq_zero {n 𝕜 : Type*} [Fintype n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (x : n → 𝕜) :
    RCLike.im (star x ⬝ᵥ A *ᵥ x) = 0 := by
  refine RCLike.conj_eq_iff_im.mp ?_
  rw [← RCLike.star_def]
  exact hA.star_dotProduct_mulVec_comm x x

/-- Complete principal-minor criterion for positive semidefiniteness over any `RCLike` field and
any finite index type: a Hermitian matrix is positive semidefinite if and only if every principal
minor has nonnegative real part. -/
theorem IsHermitian.posSemidef_iff_re_principalMinor_nonneg {n 𝕜 : Type*} [Finite n]
    [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ s : Finset n, 0 ≤ RCLike.re (A.principalMinor s) := by
  have := Fintype.ofFinite n
  constructor
  · intro hP s
    exact hP.re_principalMinor_nonneg s
  · intro hmin
    -- Step 1: Show every diagonal shift `A + ε I` (`ε > 0`) is positive definite.
    have hshift :
        ∀ ε : ℝ, 0 < ε → (A + diagonal (fun _ : n ↦ (ε : 𝕜))).PosDef := by
      intro ε hε
      have hAε_herm : (A + diagonal (fun _ : n ↦ (ε : 𝕜))).IsHermitian := by
        refine hA.add (isHermitian_diagonal_iff.mpr fun _ ↦ ?_)
        rw [IsSelfAdjoint, RCLike.star_def, RCLike.conj_ofReal]
      rw [IsHermitian.posDef_iff_re_principalMinor_pos hAε_herm]
      intro s
      have hdiag :
          (A + diagonal (fun _ : n ↦ (ε : 𝕜))).finsetPrincipalSubmatrix s =
            A.finsetPrincipalSubmatrix s + diagonal (fun _ : ↥s ↦ (ε : 𝕜)) := by
        simp [Function.comp_def]
      rw [← det_finsetPrincipalSubmatrix_eq_principalMinor, hdiag,
        det_add_diagonal_eq_sum_principalMinor]
      have hterm :
          ∀ t : Finset ↥s,
            RCLike.re
                ((∏ _i ∈ tᶜ, (ε : 𝕜)) * (A.finsetPrincipalSubmatrix s).principalMinor t) =
              ε ^ tᶜ.card *
                RCLike.re (A.principalMinor (t.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
        intro t
        have hprod : (∏ _i ∈ tᶜ, (ε : 𝕜)) = ((ε ^ tᶜ.card : ℝ) : 𝕜) := by
          rw [Finset.prod_const, RCLike.ofReal_pow]
        have hpm :
            (A.finsetPrincipalSubmatrix s).principalMinor t =
              A.principalMinor (t.map ⟨Subtype.val, Subtype.val_injective⟩) := by
          rw [finsetPrincipalSubmatrix_def]
          exact principalMinor_submatrix A ⟨Subtype.val, Subtype.val_injective⟩ t
        rw [hprod, hpm, RCLike.re_ofReal_mul]
      rw [map_sum]
      simp_rw [hterm]
      have hnonneg :
          ∀ t ∈ (Finset.univ : Finset (Finset ↥s)),
            0 ≤ ε ^ tᶜ.card *
              RCLike.re (A.principalMinor (t.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
        intro t _
        exact mul_nonneg (pow_nonneg hε.le _) (hmin _)
      have hempty_pos :
          0 < ε ^ (∅ : Finset ↥s)ᶜ.card *
            RCLike.re
              (A.principalMinor ((∅ : Finset ↥s).map ⟨Subtype.val, Subtype.val_injective⟩)) := by
        rw [Finset.map_empty, principalMinor_empty, RCLike.one_re, mul_one]
        exact pow_pos hε _
      exact Finset.sum_pos' hnonneg ⟨∅, Finset.mem_univ _, hempty_pos⟩
    -- Step 2: Conclude nonnegativity of the Rayleigh form by letting `ε → 0⁺`.
    refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun x ↦ ?_
    rw [RCLike.nonneg_iff]
    refine ⟨?_, IsHermitian.im_star_dotProduct_mulVec_eq_zero hA x⟩
    by_contra hlt
    push Not at hlt
    have hxx_nonneg : 0 ≤ RCLike.re (star x ⬝ᵥ x) := by
      have h1 : (1 : Matrix n n 𝕜).PosSemidef := PosSemidef.one
      simpa using h1.re_dotProduct_nonneg x
    let ε : ℝ := (-RCLike.re (star x ⬝ᵥ A *ᵥ x)) / (2 * (RCLike.re (star x ⬝ᵥ x) + 1))
    have hdenom : 0 < 2 * (RCLike.re (star x ⬝ᵥ x) + 1) := by linarith
    have hε : 0 < ε := div_pos (neg_pos.mpr hlt) hdenom
    have hpos := (hshift ε hε).posSemidef.re_dotProduct_nonneg x
    have hdiag_mulVec : diagonal (fun _ : n ↦ (ε : 𝕜)) *ᵥ x = (ε : 𝕜) • x := by
      ext i
      simp [mulVec_diagonal]
    have hexpand :
        RCLike.re (star x ⬝ᵥ (A + diagonal (fun _ : n ↦ (ε : 𝕜))) *ᵥ x) =
          RCLike.re (star x ⬝ᵥ A *ᵥ x) + ε * RCLike.re (star x ⬝ᵥ x) := by
      rw [add_mulVec, hdiag_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        map_add, RCLike.re_ofReal_mul]
    rw [hexpand] at hpos
    have hmul :
        ε * (2 * (RCLike.re (star x ⬝ᵥ x) + 1)) = -RCLike.re (star x ⬝ᵥ A *ᵥ x) :=
      div_mul_cancel₀ _ hdenom.ne'
    nlinarith

/-- Complete principal-minor criterion for positive semidefiniteness over any `RCLike` field
expressed using the `ComplexOrder` partial order `0 ≤ A.principalMinor s`. -/
theorem IsHermitian.posSemidef_iff_principalMinor_nonneg_rclike {n 𝕜 : Type*} [Finite n]
    [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ s : Finset n, 0 ≤ A.principalMinor s := by
  rw [IsHermitian.posSemidef_iff_re_principalMinor_nonneg hA]
  refine forall_congr' fun s ↦ ?_
  conv_rhs =>
    rw [RCLike.nonneg_iff, and_iff_left (hA.im_principalMinor_eq_zero s)]

/-- Set-indexed complete principal-minor criterion for positive semidefiniteness over any
`RCLike` field and any finite index type. -/
theorem IsHermitian.posSemidef_iff_re_det_principalSubmatrix_nonneg {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.PosSemidef ↔
      ∀ (s : Set n) [DecidablePred (· ∈ s)], 0 ≤ RCLike.re (A.principalSubmatrix s).det := by
  rw [IsHermitian.posSemidef_iff_re_principalMinor_nonneg hA]
  constructor
  · intro h s _
    rw [det_principalSubmatrix_eq_principalMinor_toFinset]
    exact h s.toFinset
  · intro h s
    have hdec : DecidablePred (· ∈ (s : Set n)) := fun x ↦ inferInstanceAs (Decidable (x ∈ s))
    have hs := @h (s : Set n) hdec
    rwa [det_principalSubmatrix_eq_principalMinor_toFinset, Finset.toFinset_coe] at hs

/-- Complete principal-minor criterion for positive semidefiniteness of a real symmetric matrix
on an arbitrary finite index type. -/
theorem IsSymm.posSemidef_iff_principalMinor_nonneg {n : Type*} [Finite n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.PosSemidef ↔ ∀ s : Finset n, 0 ≤ A.principalMinor s := by
  simpa using IsHermitian.posSemidef_iff_re_principalMinor_nonneg (isHermitian_iff_isSymm.mpr hA)

/-- Set-indexed principal-minor criterion for positive semidefiniteness of a real symmetric matrix
on an arbitrary finite index type. -/
theorem IsSymm.posSemidef_iff_det_principalSubmatrix_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.PosSemidef ↔ ∀ (s : Set n) [DecidablePred (· ∈ s)], 0 ≤ (A.principalSubmatrix s).det := by
  simpa using
    IsHermitian.posSemidef_iff_re_det_principalSubmatrix_nonneg (isHermitian_iff_isSymm.mpr hA)

end PosSemidefCriterion

/-! ### 3. Negative definite and negative semidefinite alternating-sign criteria -/

section NegDefCriteria

/-- Alternating-sign Sylvester criterion for negative definiteness over any `RCLike` field:
`(-A).PosDef` if and only if `(-1) ^ (k + 1) * re (Δ_{k+1}(A)) > 0` for all `k : Fin n`. -/
theorem IsHermitian.neg_posDef_iff_re_leadingPrincipalMinor_alternating {n : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    (-A).PosDef ↔
      ∀ k : Fin n,
        0 < (-1 : ℝ) ^ (k.val + 1) *
          RCLike.re (A.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt)) := by
  rw [IsHermitian.posDef_iff_re_leadingPrincipalMinor_pos hA.neg]
  refine forall_congr' fun k ↦ ?_
  have hneg :
      (-A).leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) =
        (((-1 : ℝ) ^ (k.val + 1) : ℝ) : 𝕜) *
          A.leadingPrincipalMinor (Nat.succ_le_of_lt k.isLt) := by
    rw [show -A = (-1 : 𝕜) • A by simp, leadingPrincipalMinor_smul]
    simp
  rw [hneg, RCLike.re_ofReal_mul]

/-- Alternating-sign principal-minor criterion for negative semidefiniteness over any `RCLike`
field and any finite index type: `(-A).PosSemidef` if and only if
`(-1) ^ s.card * re (A.principalMinor s) ≥ 0` for all `s : Finset n`. -/
theorem IsHermitian.neg_posSemidef_iff_re_principalMinor_alternating {n 𝕜 : Type*} [Finite n]
    [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (-A).PosSemidef ↔
      ∀ s : Finset n, 0 ≤ (-1 : ℝ) ^ s.card * RCLike.re (A.principalMinor s) := by
  rw [IsHermitian.posSemidef_iff_re_principalMinor_nonneg hA.neg]
  refine forall_congr' fun s ↦ ?_
  have hneg :
      (-A).principalMinor s = (((-1 : ℝ) ^ s.card : ℝ) : 𝕜) * A.principalMinor s := by
    rw [show -A = (-1 : 𝕜) • A by simp, principalMinor_smul]
    simp
  rw [hneg, RCLike.re_ofReal_mul]

end NegDefCriteria

/-! ### 4. Sharpness counterexample and non-degenerate complex Hermitian witnesses -/

section Witnesses

/-- The `2 × 2` real symmetric matrix `diag(0, -1)`, whose leading principal minors are all
nonnegative (`1, 0, 0`) while its `{1}` principal minor is `-1` and it is not positive
semidefinite. -/
def leadingNonnegNotPosSemidefWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 0

/-- Entrywise formula for `PaperLib.Matrix.leadingNonnegNotPosSemidefWitness`. -/
@[simp]
theorem leadingNonnegNotPosSemidefWitness_apply (i j : Fin 2) :
    leadingNonnegNotPosSemidefWitness i j = if i = 1 ∧ j = 1 then -1 else 0 := by
  rfl

/-- `PaperLib.Matrix.leadingNonnegNotPosSemidefWitness` is symmetric. -/
theorem leadingNonnegNotPosSemidefWitness_isSymm :
    leadingNonnegNotPosSemidefWitness.IsSymm := by
  rw [IsSymm.ext_iff]
  intro i j
  simp [and_comm]

/-- Every leading principal minor of `PaperLib.Matrix.leadingNonnegNotPosSemidefWitness` is
nonnegative. -/
theorem leadingNonnegNotPosSemidefWitness_leadingPrincipalMinor_nonneg (p : ℕ) (hp : p ≤ 2) :
    0 ≤ leadingNonnegNotPosSemidefWitness.leadingPrincipalMinor hp := by
  match p with
  | 0 =>
    rw [leadingPrincipalMinor_zero]
    norm_num
  | 1 =>
    rw [leadingPrincipalMinor_def, det_fin_one]
    simp [leadingPrincipalSubmatrix_apply]
  | 2 =>
    rw [leadingPrincipalMinor_self, det_fin_two]
    simp

/-- The non-leading principal minor of `PaperLib.Matrix.leadingNonnegNotPosSemidefWitness` on `{1}`
equals `-1`. -/
theorem leadingNonnegNotPosSemidefWitness_principalMinor_singleton :
    leadingNonnegNotPosSemidefWitness.principalMinor ({1} : Finset (Fin 2)) = -1 := by
  rw [principalMinor_singleton]
  simp

/-- `PaperLib.Matrix.leadingNonnegNotPosSemidefWitness` is not positive semidefinite. -/
theorem leadingNonnegNotPosSemidefWitness_not_posSemidef :
    ¬ leadingNonnegNotPosSemidefWitness.PosSemidef := by
  intro h
  have h1 : 0 ≤ leadingNonnegNotPosSemidefWitness 1 1 := h.diag_nonneg
  norm_num [leadingNonnegNotPosSemidefWitness_apply] at h1

/-- Sharpness of the positive-semidefinite principal-minor criterion: nonnegative leading
principal minors do not imply positive semidefiniteness for real symmetric matrices. -/
theorem exists_isSymm_leadingPrincipalMinor_nonneg_not_posSemidef :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ (∀ (p : ℕ) (hp : p ≤ 2), 0 ≤ A.leadingPrincipalMinor hp) ∧ ¬ A.PosSemidef :=
  ⟨leadingNonnegNotPosSemidefWitness,
    leadingNonnegNotPosSemidefWitness_isSymm,
    leadingNonnegNotPosSemidefWitness_leadingPrincipalMinor_nonneg,
    leadingNonnegNotPosSemidefWitness_not_posSemidef⟩

/-- A concrete non-real complex Hermitian positive definite `2 × 2` matrix with diagonal `2` and
off-diagonal entries `I` and `-I`. -/
def witnessTwoComplexPosDef : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 2 else if i = 0 then Complex.I else -Complex.I

/-- Entrywise formula for `PaperLib.Matrix.witnessTwoComplexPosDef`. -/
@[simp]
theorem witnessTwoComplexPosDef_apply (i j : Fin 2) :
    witnessTwoComplexPosDef i j =
      if i = j then 2 else if i = 0 then Complex.I else -Complex.I := by
  rfl

/-- `PaperLib.Matrix.witnessTwoComplexPosDef` is Hermitian. -/
theorem witnessTwoComplexPosDef_isHermitian : witnessTwoComplexPosDef.IsHermitian := by
  rw [IsHermitian.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- The leading `1 × 1` principal minor of `PaperLib.Matrix.witnessTwoComplexPosDef` is `2`. -/
theorem witnessTwoComplexPosDef_leadingPrincipalMinor_one :
    witnessTwoComplexPosDef.leadingPrincipalMinor (show 1 ≤ 2 by decide) = 2 := by
  rw [leadingPrincipalMinor_def, det_fin_one]
  simp [leadingPrincipalSubmatrix_apply]

/-- The leading `2 × 2` principal minor of `PaperLib.Matrix.witnessTwoComplexPosDef` is `3`. -/
theorem witnessTwoComplexPosDef_leadingPrincipalMinor_two :
    witnessTwoComplexPosDef.leadingPrincipalMinor (show 2 ≤ 2 by decide) = 3 := by
  rw [leadingPrincipalMinor_self, det_fin_two]
  simp only [witnessTwoComplexPosDef_apply, ↓reduceIte, Fin.reduceEq, mul_neg, Complex.I_mul_I,
    neg_neg]
  norm_num

/-- `PaperLib.Matrix.witnessTwoComplexPosDef` is positive definite, proved directly via Sylvester's
criterion `PaperLib.Matrix.IsHermitian.posDef_iff_re_leadingPrincipalMinor_pos`. -/
theorem witnessTwoComplexPosDef_posDef : witnessTwoComplexPosDef.PosDef := by
  rw [IsHermitian.posDef_iff_re_leadingPrincipalMinor_pos witnessTwoComplexPosDef_isHermitian]
  intro k
  fin_cases k
  · rw [witnessTwoComplexPosDef_leadingPrincipalMinor_one]
    norm_num
  · rw [witnessTwoComplexPosDef_leadingPrincipalMinor_two]
    norm_num

/-- A concrete non-real rank-one singular complex Hermitian positive semidefinite `2 × 2` matrix
with diagonal `1` and off-diagonal entries `I` and `-I`. -/
def witnessTwoComplexPosSemidef : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then Complex.I else -Complex.I

/-- Entrywise formula for `PaperLib.Matrix.witnessTwoComplexPosSemidef`. -/
@[simp]
theorem witnessTwoComplexPosSemidef_apply (i j : Fin 2) :
    witnessTwoComplexPosSemidef i j =
      if i = j then 1 else if i = 0 then Complex.I else -Complex.I := by
  rfl

/-- `PaperLib.Matrix.witnessTwoComplexPosSemidef` is Hermitian. -/
theorem witnessTwoComplexPosSemidef_isHermitian : witnessTwoComplexPosSemidef.IsHermitian := by
  rw [IsHermitian.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- The principal minors of `PaperLib.Matrix.witnessTwoComplexPosSemidef` are `1, 1, 1, 0`. -/
theorem witnessTwoComplexPosSemidef_principalMinors :
    witnessTwoComplexPosSemidef.principalMinor (∅ : Finset (Fin 2)) = 1 ∧
      witnessTwoComplexPosSemidef.principalMinor ({0} : Finset (Fin 2)) = 1 ∧
      witnessTwoComplexPosSemidef.principalMinor ({1} : Finset (Fin 2)) = 1 ∧
      witnessTwoComplexPosSemidef.principalMinor (Finset.univ : Finset (Fin 2)) = 0 := by
  refine ⟨principalMinor_empty _, ?_, ?_, ?_⟩
  · rw [principalMinor_singleton]
    simp
  · rw [principalMinor_singleton]
    simp
  · rw [principalMinor_univ, det_fin_two]
    simp

/-- `PaperLib.Matrix.witnessTwoComplexPosSemidef` is positive semidefinite, proved directly via
`PaperLib.Matrix.IsHermitian.posSemidef_iff_re_principalMinor_nonneg`. -/
theorem witnessTwoComplexPosSemidef_posSemidef : witnessTwoComplexPosSemidef.PosSemidef := by
  rw [IsHermitian.posSemidef_iff_re_principalMinor_nonneg witnessTwoComplexPosSemidef_isHermitian]
  intro s
  have hcases : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · right; right; right
      ext i
      fin_cases i <;> simp [h0, h1]
    · right; left
      ext i
      fin_cases i <;> simp [h0, h1]
    · right; right; left
      ext i
      fin_cases i <;> simp [h0, h1]
    · left
      ext i
      fin_cases i <;> simp [h0, h1]
  rcases witnessTwoComplexPosSemidef_principalMinors with ⟨hE, h0, h1, hU⟩
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [hE]; norm_num
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [hU]; norm_num

/-- `PaperLib.Matrix.witnessTwoComplexPosSemidef` is not positive definite (it is singular). -/
theorem witnessTwoComplexPosSemidef_not_posDef : ¬ witnessTwoComplexPosSemidef.PosDef := by
  intro h
  have hpos := h.re_principalMinor_pos Finset.univ
  rw [witnessTwoComplexPosSemidef_principalMinors.2.2.2] at hpos
  simp at hpos

end Witnesses

end PaperLib.Matrix
