/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Brauer's Rank-One Spectral Perturbation Theorem

This module formalizes Brauer's theorem (Duke Math. J. 19 (1952), 75–91) on rank-one
perturbations `A + vecMulVec w v` and `A - vecMulVec w v` along an eigenvector `w` of `A`:
changing `A` by `w vᵀ` shifts the single eigenvalue `lam` corresponding to `w` to `lam + v ⬝ᵥ w`
while preserving all remaining characteristic roots and algebraic multiplicities.

## Main declarations

- `Matrix.exists_charpoly_add_vecMulVec_eq`, `Matrix.exists_charpoly_sub_vecMulVec_eq`:
  common-quotient characteristic polynomial factorizations for `A ± vecMulVec w v`.
- `Matrix.charpoly_add_vecMulVec_mul`, `Matrix.charpoly_sub_vecMulVec_mul`,
  `Matrix.charpoly_add_vecMulVec_eq_of_dotProduct_eq_zero`: exact polynomial identities relating
  the characteristic polynomials of `A` and `A ± vecMulVec w v`.
- `Matrix.rootMultiplicity_charpoly_add_vecMulVec_add`,
  `Matrix.rootMultiplicity_charpoly_add_vecMulVec`,
  `Matrix.rootMultiplicity_charpoly_sub_vecMulVec_add`,
  `Matrix.rootMultiplicity_charpoly_sub_vecMulVec`,
  `Matrix.rootMultiplicity_charpoly_add_vecMulVec_of_ne`,
  `Matrix.rootMultiplicity_charpoly_add_vecMulVec_of_dotProduct_eq_zero`: root-multiplicity
  formulas across all cases.
- `Matrix.isRoot_charpoly_add_vecMulVec_of_ne`, `Matrix.isRoot_charpoly_of_add_vecMulVec_of_ne`,
  `Matrix.isRoot_charpoly_add_vecMulVec_iff_of_ne`,
  `Matrix.isRoot_charpoly_sub_vecMulVec_of_ne`, `Matrix.isRoot_charpoly_of_sub_vecMulVec_of_ne`,
  `Matrix.isRoot_charpoly_sub_vecMulVec_iff_of_ne`,
  `Matrix.isRoot_charpoly_add_vecMulVec_self`: preservation and reflection of characteristic
  roots away from the shifted eigenvalue.
- `Matrix.rootMultiplicity_charpoly_map`, `Matrix.forall_mem_spectrum_mem_of_add_vecMulVec`,
  `Matrix.forall_mem_spectrum_mem_of_sub_vecMulVec`,
  `Matrix.forall_mem_spectrum_norm_lt_one_of_add_vecMulVec`,
  `Matrix.forall_mem_spectrum_norm_lt_one_of_sub_vecMulVec`,
  `Matrix.forall_mem_spectrum_norm_lt_one_sub_vecMulVec_of_simple_one`: spectral enclosure and
  complex unit-disk deflation for stochastic matrices with simple eigenvalue `1`.
- `Matrix.exists_brauer_markov_deflation_witness_fin_two`,
  `Matrix.not_charpoly_add_vecMulVec_of_non_eigenvector_witness_fin_two`,
  `Matrix.not_forall_mem_spectrum_norm_lt_one_of_nonsimple_one_witness_fin_two`: positive and
  negative `Fin 2` witnesses.
-/

public section

open scoped Matrix Polynomial

namespace Matrix

open Polynomial

private lemma mulVec_vecMulVec_eq {R m n : Type*} [CommSemiring R] [Fintype n]
    (w : m → R) (v x : n → R) :
    (vecMulVec w v) *ᵥ x = (v ⬝ᵥ x) • w := by
  ext i
  simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma charpoly_toSquareBlock_zero_of_entry {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) K) (c : K)
    (hc : M (Sum.inl ()) (Sum.inl ()) = c) :
    (M.toSquareBlock (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) 0).charpoly = X - C c := by
  let blk : Unit ⊕ ι → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let e : {a : Unit ⊕ ι // blk a = 0} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨Sum.inl (), rfl⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        cases a with
        | inl u => cases u; rfl
        | inr _ => simp [blk] at ha
      right_inv := fun u ↦ by cases u; rfl }
  rw [← charpoly_reindex e (M.toSquareBlock blk 0), charpoly, det_unique,
    charmatrix_apply_eq, reindex_apply, submatrix_apply, toSquareBlock_def, of_apply]
  change X - C (M (e.symm default).1 (e.symm default).1) = X - C c
  have hdef : (e.symm default).1 = Sum.inl () := rfl
  rw [hdef, hc]

private lemma prod_image_finTwo {K ι : Type*} [Field K] [Fintype ι]
    (blk : Unit ⊕ ι → Fin 2) (h0 : blk (Sum.inl ()) = 0)
    (h1 : ∀ i : ι, blk (Sum.inr i) = 1) (f : Fin 2 → K[X])
    (hempty : IsEmpty ι → f 1 = 1) :
    (∏ a ∈ Finset.image blk Finset.univ, f a) = f 0 * f 1 := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have himg : Finset.image blk Finset.univ = Finset.univ := by
      ext a
      fin_cases a
      · exact iff_of_true (Finset.mem_image.mpr ⟨Sum.inl (), Finset.mem_univ _, h0⟩)
          (Finset.mem_univ _)
      · exact iff_of_true (Finset.mem_image.mpr ⟨Sum.inr i₀, Finset.mem_univ _, h1 i₀⟩)
          (Finset.mem_univ _)
    rw [himg, Fin.prod_univ_two]
  · have his : IsEmpty ι := not_nonempty_iff.mp hne
    have himg : Finset.image blk Finset.univ = {0} := by
      ext a
      fin_cases a
      · simp [h0]
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨?_, fun h ↦ absurd h (by decide)⟩
        rintro ⟨x, hx⟩
        cases x with
        | inl _ => simp [h0] at hx
        | inr i => exact (his.false i).elim
    rw [himg, Finset.prod_singleton, hempty his, mul_one]

section CoreFactorization

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- **Brauer's theorem (characteristic polynomial factorization for addition)**:
if `w ≠ 0` is an eigenvector of `A : Matrix n n K` with eigenvalue `lam`, then there exists a
polynomial `Q : K[X]` such that `A.charpoly = (X - C lam) * Q` and
`(A + vecMulVec w v).charpoly = (X - C (lam + v ⬝ᵥ w)) * Q`. -/
theorem exists_charpoly_add_vecMulVec_eq (A : Matrix n n K) (w v : n → K) (lam : K)
    (hw : w ≠ 0) (hAw : A *ᵥ w = lam • w) :
    ∃ Q : K[X],
      A.charpoly = (X - C lam) * Q ∧
        (A + vecMulVec w v).charpoly = (X - C (lam + v ⬝ᵥ w)) * Q := by
  classical
  let u : Unit → (n → K) := fun _ ↦ w
  let U : Submodule K (n → K) := Submodule.span K (Set.range u)
  have hu_li : LinearIndependent K u := linearIndependent_unique_iff.mpr hw
  let bU : Module.Basis Unit K U := Module.Basis.span hu_li
  obtain ⟨V, hUV⟩ := U.exists_isCompl
  let ι := Fin (Module.finrank K V)
  let bV : Module.Basis ι K V := Module.finBasis K V
  let b : Module.Basis (Unit ⊕ ι) K (n → K) :=
    (bU.prod bV).map (U.prodEquivOfIsCompl V hUV)
  have hb_inl : b (Sum.inl ()) = w := by
    have hcoe : (U.prodEquivOfIsCompl V hUV) (bU (), 0) = (bU () : n → K) := by simp
    rw [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply, hcoe]
    exact Module.Basis.coe_span_apply hu_li ()
  let M₁ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) K := LinearMap.toMatrix b b A.toLin'
  let M₂ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) K :=
    LinearMap.toMatrix b b (A + vecMulVec w v).toLin'
  let blk : Unit ⊕ ι → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hM₁_inl : ∀ x, M₁ x (Sum.inl ()) = b.repr (lam • b (Sum.inl ())) x := fun x ↦ by
    simp only [M₁, LinearMap.toMatrix_apply, toLin'_apply, hb_inl, hAw]
  have hM₂_inl : ∀ x, M₂ x (Sum.inl ()) =
      b.repr ((lam + v ⬝ᵥ w) • b (Sum.inl ())) x := fun x ↦ by
    simp only [M₂, LinearMap.toMatrix_apply, toLin'_apply, add_mulVec, mulVec_vecMulVec_eq,
      hb_inl, hAw, add_smul]
  have hM₁_tri : M₁.BlockTriangular blk := by
    intro i j hij
    cases i with
    | inl ui =>
      cases j with
      | inl uj => simp [blk] at hij
      | inr ij => simp [blk] at hij
    | inr ii =>
      cases j with
      | inl uj =>
        cases uj
        rw [hM₁_inl, map_smul, b.repr_self]
        simp
      | inr ij => simp [blk] at hij
  have hM₂_tri : M₂.BlockTriangular blk := by
    intro i j hij
    cases i with
    | inl ui =>
      cases j with
      | inl uj => simp [blk] at hij
      | inr ij => simp [blk] at hij
    | inr ii =>
      cases j with
      | inl uj =>
        cases uj
        rw [hM₂_inl, map_smul, b.repr_self]
        simp
      | inr ij => simp [blk] at hij
  have hM₁_00 : M₁ (Sum.inl ()) (Sum.inl ()) = lam := by
    rw [hM₁_inl, map_smul, b.repr_self]
    simp
  have hM₂_00 : M₂ (Sum.inl ()) (Sum.inl ()) = lam + v ⬝ᵥ w := by
    rw [hM₂_inl, map_smul, b.repr_self]
    simp
  have hblk1_eq : M₁.toSquareBlock blk 1 = M₂.toSquareBlock blk 1 := by
    rw [toSquareBlock_def, toSquareBlock_def]
    ext ⟨i, hi⟩ ⟨j, hj⟩
    cases i with
    | inl _ => simp [blk] at hi
    | inr ii =>
      cases j with
      | inl _ => simp [blk] at hj
      | inr ij =>
        dsimp only [M₁, M₂, of_apply]
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, toLin'_apply, toLin'_apply,
          add_mulVec, mulVec_vecMulVec_eq, ← hb_inl, map_add, map_smul, b.repr_self]
        simp
  refine ⟨(M₁.toSquareBlock blk 1).charpoly, ?_, ?_⟩
  · have hempty : IsEmpty ι → (M₁.toSquareBlock blk 1).charpoly = 1 := fun _ ↦ by
      have : IsEmpty {a : Unit ⊕ ι // blk a = 1} := ⟨fun ⟨a, ha⟩ ↦ by
        cases a with
        | inl _ => simp [blk] at ha
        | inr i => exact IsEmpty.false i⟩
      exact charpoly_isEmpty
    rw [← charpoly_toLin' A, ← LinearMap.charpoly_toMatrix A.toLin' b, hM₁_tri.charpoly,
      prod_image_finTwo blk rfl (fun _ ↦ rfl)
        (fun a ↦ (M₁.toSquareBlock blk a).charpoly) hempty,
      charpoly_toSquareBlock_zero_of_entry M₁ lam hM₁_00]
  · have hempty : IsEmpty ι → (M₂.toSquareBlock blk 1).charpoly = 1 := fun _ ↦ by
      have : IsEmpty {a : Unit ⊕ ι // blk a = 1} := ⟨fun ⟨a, ha⟩ ↦ by
        cases a with
        | inl _ => simp [blk] at ha
        | inr i => exact IsEmpty.false i⟩
      exact charpoly_isEmpty
    rw [← charpoly_toLin' (A + vecMulVec w v),
      ← LinearMap.charpoly_toMatrix (A + vecMulVec w v).toLin' b, hM₂_tri.charpoly,
      prod_image_finTwo blk rfl (fun _ ↦ rfl)
        (fun a ↦ (M₂.toSquareBlock blk a).charpoly) hempty,
      charpoly_toSquareBlock_zero_of_entry M₂ (lam + v ⬝ᵥ w) hM₂_00, hblk1_eq]

/-- **Brauer's theorem (characteristic polynomial factorization for subtraction)**:
if `w ≠ 0` is an eigenvector of `A : Matrix n n K` with eigenvalue `lam`, then there exists a
polynomial `Q : K[X]` such that `A.charpoly = (X - C lam) * Q` and
`(A - vecMulVec w v).charpoly = (X - C (lam - v ⬝ᵥ w)) * Q`. -/
theorem exists_charpoly_sub_vecMulVec_eq (A : Matrix n n K) (w v : n → K) (lam : K)
    (hw : w ≠ 0) (hAw : A *ᵥ w = lam • w) :
    ∃ Q : K[X],
      A.charpoly = (X - C lam) * Q ∧
        (A - vecMulVec w v).charpoly = (X - C (lam - v ⬝ᵥ w)) * Q := by
  obtain ⟨Q, hA, hB⟩ := exists_charpoly_add_vecMulVec_eq A w (-v) lam hw hAw
  refine ⟨Q, hA, ?_⟩
  simpa [sub_eq_add_neg, neg_dotProduct] using hB

/-- **Brauer's polynomial identity (addition)**:
for any eigenvector `w` of `A` with `A *ᵥ w = lam • w`,
`(A + vecMulVec w v).charpoly * (X - C lam) = A.charpoly * (X - C (lam + v ⬝ᵥ w))`. -/
theorem charpoly_add_vecMulVec_mul (A : Matrix n n K) (w v : n → K) (lam : K)
    (hAw : A *ᵥ w = lam • w) :
    (A + vecMulVec w v).charpoly * (X - C lam) =
      A.charpoly * (X - C (lam + v ⬝ᵥ w)) := by
  by_cases hw : w = 0
  · simp [hw]
  · obtain ⟨Q, hA, hB⟩ := exists_charpoly_add_vecMulVec_eq A w v lam hw hAw
    rw [hA, hB]
    ring

/-- **Brauer's polynomial identity (subtraction)**:
for any eigenvector `w` of `A` with `A *ᵥ w = lam • w`,
`(A - vecMulVec w v).charpoly * (X - C lam) = A.charpoly * (X - C (lam - v ⬝ᵥ w))`. -/
theorem charpoly_sub_vecMulVec_mul (A : Matrix n n K) (w v : n → K) (lam : K)
    (hAw : A *ᵥ w = lam • w) :
    (A - vecMulVec w v).charpoly * (X - C lam) =
      A.charpoly * (X - C (lam - v ⬝ᵥ w)) := by
  simpa [sub_eq_add_neg, neg_dotProduct] using charpoly_add_vecMulVec_mul A w (-v) lam hAw

/-- When `v` is orthogonal to the eigenvector `w` (`v ⬝ᵥ w = 0`), adding `vecMulVec w v` leaves
the characteristic polynomial of `A` unchanged. -/
theorem charpoly_add_vecMulVec_eq_of_dotProduct_eq_zero (A : Matrix n n K) (w v : n → K)
    (lam : K) (hAw : A *ᵥ w = lam • w) (hvw : v ⬝ᵥ w = 0) :
    (A + vecMulVec w v).charpoly = A.charpoly := by
  have h := charpoly_add_vecMulVec_mul A w v lam hAw
  rw [hvw, add_zero] at h
  exact mul_right_cancel₀ (Polynomial.monic_X_sub_C lam).ne_zero h

end CoreFactorization

section MultiplicityAndRoots

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Additive root-multiplicity identity for `(A + vecMulVec w v).charpoly` vs `A.charpoly`. -/
theorem rootMultiplicity_charpoly_add_vecMulVec_add [DecidableEq K] (A : Matrix n n K)
    (w v : n → K) (lam : K) (hAw : A *ᵥ w = lam • w) (μ : K) :
    (A + vecMulVec w v).charpoly.rootMultiplicity μ + (if μ = lam then 1 else 0) =
      A.charpoly.rootMultiplicity μ + (if μ = lam + v ⬝ᵥ w then 1 else 0) := by
  have h := congr_arg (Polynomial.rootMultiplicity μ)
    (charpoly_add_vecMulVec_mul A w v lam hAw)
  have hL : (A + vecMulVec w v).charpoly * (X - C lam) ≠ 0 :=
    mul_ne_zero (A + vecMulVec w v).charpoly_monic.ne_zero
      (Polynomial.monic_X_sub_C lam).ne_zero
  have hR : A.charpoly * (X - C (lam + v ⬝ᵥ w)) ≠ 0 :=
    mul_ne_zero A.charpoly_monic.ne_zero
      (Polynomial.monic_X_sub_C (lam + v ⬝ᵥ w)).ne_zero
  rwa [Polynomial.rootMultiplicity_mul hL, Polynomial.rootMultiplicity_mul hR,
    Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C] at h

/-- Exact algebraic multiplicity formula for `(A + vecMulVec w v).charpoly.rootMultiplicity μ`
in terms of `A.charpoly.rootMultiplicity μ`. -/
theorem rootMultiplicity_charpoly_add_vecMulVec [DecidableEq K] (A : Matrix n n K)
    (w v : n → K) (lam : K) (hAw : A *ᵥ w = lam • w) (μ : K) :
    (A + vecMulVec w v).charpoly.rootMultiplicity μ =
      A.charpoly.rootMultiplicity μ + (if μ = lam + v ⬝ᵥ w then 1 else 0) -
        (if μ = lam then 1 else 0) := by
  have h := rootMultiplicity_charpoly_add_vecMulVec_add A w v lam hAw μ
  split_ifs at h ⊢ <;> omega

/-- Additive root-multiplicity identity for `(A - vecMulVec w v).charpoly` vs `A.charpoly`. -/
theorem rootMultiplicity_charpoly_sub_vecMulVec_add [DecidableEq K] (A : Matrix n n K)
    (w v : n → K) (lam : K) (hAw : A *ᵥ w = lam • w) (μ : K) :
    (A - vecMulVec w v).charpoly.rootMultiplicity μ + (if μ = lam then 1 else 0) =
      A.charpoly.rootMultiplicity μ + (if μ = lam - v ⬝ᵥ w then 1 else 0) := by
  simpa [sub_eq_add_neg, neg_dotProduct] using
    rootMultiplicity_charpoly_add_vecMulVec_add A w (-v) lam hAw μ

/-- Exact algebraic multiplicity formula for `(A - vecMulVec w v).charpoly.rootMultiplicity μ`
in terms of `A.charpoly.rootMultiplicity μ`. -/
theorem rootMultiplicity_charpoly_sub_vecMulVec [DecidableEq K] (A : Matrix n n K)
    (w v : n → K) (lam : K) (hAw : A *ᵥ w = lam • w) (μ : K) :
    (A - vecMulVec w v).charpoly.rootMultiplicity μ =
      A.charpoly.rootMultiplicity μ + (if μ = lam - v ⬝ᵥ w then 1 else 0) -
        (if μ = lam then 1 else 0) := by
  have h := rootMultiplicity_charpoly_sub_vecMulVec_add A w v lam hAw μ
  split_ifs at h ⊢ <;> omega

/-- Away from `lam` and `lam + v ⬝ᵥ w`, algebraic multiplicities of roots are preserved by
`A + vecMulVec w v`. -/
theorem rootMultiplicity_charpoly_add_vecMulVec_of_ne (A : Matrix n n K)
    (w v : n → K) (lam : K) (hAw : A *ᵥ w = lam • w) {μ : K}
    (hμ₁ : μ ≠ lam) (hμ₂ : μ ≠ lam + v ⬝ᵥ w) :
    (A + vecMulVec w v).charpoly.rootMultiplicity μ = A.charpoly.rootMultiplicity μ := by
  classical
  have h := rootMultiplicity_charpoly_add_vecMulVec_add A w v lam hAw μ
  simpa [hμ₁, hμ₂] using h

/-- When `v ⬝ᵥ w = 0`, all root multiplicities of `A + vecMulVec w v` agree with those of `A`. -/
theorem rootMultiplicity_charpoly_add_vecMulVec_of_dotProduct_eq_zero (A : Matrix n n K)
    (w v : n → K) (lam : K) (hAw : A *ᵥ w = lam • w) (hvw : v ⬝ᵥ w = 0) (μ : K) :
    (A + vecMulVec w v).charpoly.rootMultiplicity μ = A.charpoly.rootMultiplicity μ := by
  rw [charpoly_add_vecMulVec_eq_of_dotProduct_eq_zero A w v lam hAw hvw]

/-- Every characteristic root `μ ≠ lam` of `A` remains a characteristic root of
`A + vecMulVec w v`. -/
theorem isRoot_charpoly_add_vecMulVec_of_ne (A : Matrix n n K) (w v : n → K) (lam : K)
    (hAw : A *ᵥ w = lam • w) {μ : K} (hμ : μ ≠ lam) (hroot : A.charpoly.IsRoot μ) :
    (A + vecMulVec w v).charpoly.IsRoot μ := by
  have h := congr_arg (Polynomial.eval μ) (charpoly_add_vecMulVec_mul A w v lam hAw)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    hroot.eq_zero, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hμ)

/-- Conversely, every characteristic root `μ ≠ lam + v ⬝ᵥ w` of `A + vecMulVec w v` is a
characteristic root of `A`. -/
theorem isRoot_charpoly_of_add_vecMulVec_of_ne (A : Matrix n n K) (w v : n → K) (lam : K)
    (hAw : A *ᵥ w = lam • w) {μ : K} (hμ : μ ≠ lam + v ⬝ᵥ w)
    (hroot : (A + vecMulVec w v).charpoly.IsRoot μ) :
    A.charpoly.IsRoot μ := by
  have h := congr_arg (Polynomial.eval μ) (charpoly_add_vecMulVec_mul A w v lam hAw)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    hroot.eq_zero, zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (sub_ne_zero.mpr hμ)

/-- Away from `lam` and `lam + v ⬝ᵥ w`, `μ` is a characteristic root of `A + vecMulVec w v` if
and only if it is a characteristic root of `A`. -/
theorem isRoot_charpoly_add_vecMulVec_iff_of_ne (A : Matrix n n K) (w v : n → K) (lam : K)
    (hAw : A *ᵥ w = lam • w) {μ : K} (hμ₁ : μ ≠ lam) (hμ₂ : μ ≠ lam + v ⬝ᵥ w) :
    (A + vecMulVec w v).charpoly.IsRoot μ ↔ A.charpoly.IsRoot μ :=
  ⟨isRoot_charpoly_of_add_vecMulVec_of_ne A w v lam hAw hμ₂,
    isRoot_charpoly_add_vecMulVec_of_ne A w v lam hAw hμ₁⟩

/-- Every characteristic root `μ ≠ lam` of `A` remains a characteristic root of
`A - vecMulVec w v`. -/
theorem isRoot_charpoly_sub_vecMulVec_of_ne (A : Matrix n n K) (w v : n → K) (lam : K)
    (hAw : A *ᵥ w = lam • w) {μ : K} (hμ : μ ≠ lam) (hroot : A.charpoly.IsRoot μ) :
    (A - vecMulVec w v).charpoly.IsRoot μ := by
  simpa [sub_eq_add_neg] using isRoot_charpoly_add_vecMulVec_of_ne A w (-v) lam hAw hμ hroot

/-- Conversely, every characteristic root `μ ≠ lam - v ⬝ᵥ w` of `A - vecMulVec w v` is a
characteristic root of `A`. -/
theorem isRoot_charpoly_of_sub_vecMulVec_of_ne (A : Matrix n n K) (w v : n → K) (lam : K)
    (hAw : A *ᵥ w = lam • w) {μ : K} (hμ : μ ≠ lam - v ⬝ᵥ w)
    (hroot : (A - vecMulVec w v).charpoly.IsRoot μ) :
    A.charpoly.IsRoot μ := by
  have hμ' : μ ≠ lam + (-v) ⬝ᵥ w := by simpa [neg_dotProduct, sub_eq_add_neg] using hμ
  exact isRoot_charpoly_of_add_vecMulVec_of_ne A w (-v) lam hAw hμ'
    (by simpa [sub_eq_add_neg] using hroot)

/-- Away from `lam` and `lam - v ⬝ᵥ w`, `μ` is a characteristic root of `A - vecMulVec w v` if
and only if it is a characteristic root of `A`. -/
theorem isRoot_charpoly_sub_vecMulVec_iff_of_ne (A : Matrix n n K) (w v : n → K) (lam : K)
    (hAw : A *ᵥ w = lam • w) {μ : K} (hμ₁ : μ ≠ lam) (hμ₂ : μ ≠ lam - v ⬝ᵥ w) :
    (A - vecMulVec w v).charpoly.IsRoot μ ↔ A.charpoly.IsRoot μ :=
  ⟨isRoot_charpoly_of_sub_vecMulVec_of_ne A w v lam hAw hμ₂,
    isRoot_charpoly_sub_vecMulVec_of_ne A w v lam hAw hμ₁⟩

/-- For any nonzero eigenvector `w` of `A` with `A *ᵥ w = lam • w`, the shifted value
`lam + v ⬝ᵥ w` is always a characteristic root of `A + vecMulVec w v`. -/
theorem isRoot_charpoly_add_vecMulVec_self (A : Matrix n n K) (w v : n → K) (lam : K)
    (hw : w ≠ 0) (hAw : A *ᵥ w = lam • w) :
    (A + vecMulVec w v).charpoly.IsRoot (lam + v ⬝ᵥ w) := by
  obtain ⟨Q, _, hB⟩ := exists_charpoly_add_vecMulVec_eq A w v lam hw hAw
  rw [Polynomial.IsRoot.def, hB, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul]

end MultiplicityAndRoots

section SpectrumAndComplex

variable {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]

/-- Root multiplicities of `A.charpoly` are preserved under any field homomorphism `f : K →+* L`
applied entrywise to `A`. -/
theorem rootMultiplicity_charpoly_map (f : K →+* L) (A : Matrix n n K) (μ : K) :
    (A.map f).charpoly.rootMultiplicity (f μ) = A.charpoly.rootMultiplicity μ := by
  rw [Matrix.charpoly_map, Polynomial.eq_rootMultiplicity_map f.injective]

/-- **Spectral enclosure under rank-one perturbation**: if `lam` is a simple characteristic root
of `A` associated with eigenvector `w`, all other eigenvalues of `A` lie in `S : Set K`, and
`lam + v ⬝ᵥ w ∈ S`, then the entire spectrum of `A + vecMulVec w v` lies in `S`. -/
theorem forall_mem_spectrum_mem_of_add_vecMulVec (A : Matrix n n K) (w v : n → K) (lam : K)
    (hAw : A *ᵥ w = lam • w) (hsimple : A.charpoly.rootMultiplicity lam = 1) {S : Set K}
    (hnew : lam + v ⬝ᵥ w ∈ S) (hspec : ∀ μ ∈ spectrum K A, μ ≠ lam → μ ∈ S) :
    ∀ μ ∈ spectrum K (A + vecMulVec w v), μ ∈ S := by
  classical
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ
  by_cases hlam : μ = lam
  · by_cases hvw : v ⬝ᵥ w = 0
    · simpa [hlam, hvw] using hnew
    · have hm := rootMultiplicity_charpoly_add_vecMulVec_add A w v lam hAw lam
      have hne : lam ≠ lam + v ⬝ᵥ w := fun h ↦ hvw (by simpa using h.symm)
      simp only [↓reduceIte, hne, hsimple, add_zero] at hm
      have hm0 : (A + vecMulVec w v).charpoly.rootMultiplicity lam = 0 := by omega
      have hpos : 0 < (A + vecMulVec w v).charpoly.rootMultiplicity lam :=
        (Polynomial.rootMultiplicity_pos (A + vecMulVec w v).charpoly_monic.ne_zero).mpr
          (hlam ▸ hμ)
      omega
  · by_cases hshift : μ = lam + v ⬝ᵥ w
    · exact hshift ▸ hnew
    · have hrootA : A.charpoly.IsRoot μ :=
        isRoot_charpoly_of_add_vecMulVec_of_ne A w v lam hAw hshift hμ
      exact hspec μ (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootA) hlam

/-- **Spectral enclosure under rank-one subtraction**: if `lam` is a simple characteristic root
of `A` associated with eigenvector `w`, all other eigenvalues of `A` lie in `S : Set K`, and
`lam - v ⬝ᵥ w ∈ S`, then the entire spectrum of `A - vecMulVec w v` lies in `S`. -/
theorem forall_mem_spectrum_mem_of_sub_vecMulVec (A : Matrix n n K) (w v : n → K) (lam : K)
    (hAw : A *ᵥ w = lam • w) (hsimple : A.charpoly.rootMultiplicity lam = 1) {S : Set K}
    (hnew : lam - v ⬝ᵥ w ∈ S) (hspec : ∀ μ ∈ spectrum K A, μ ≠ lam → μ ∈ S) :
    ∀ μ ∈ spectrum K (A - vecMulVec w v), μ ∈ S := by
  have hnew' : lam + (-v) ⬝ᵥ w ∈ S := by simpa [neg_dotProduct, sub_eq_add_neg] using hnew
  simpa [sub_eq_add_neg] using
    forall_mem_spectrum_mem_of_add_vecMulVec A w (-v) lam hAw hsimple hnew' hspec

private lemma map_ofReal_mulVec {m : Type*} [Fintype m]
    (A : Matrix m m ℝ) (w : m → ℝ) :
    (A.map Complex.ofRealHom) *ᵥ (Complex.ofRealHom ∘ w) =
      Complex.ofRealHom ∘ (A *ᵥ w) := by
  ext i
  simp [mulVec, dotProduct]

private lemma ofReal_dotProduct {m : Type*} [Fintype m] (v w : m → ℝ) :
    (Complex.ofRealHom ∘ v) ⬝ᵥ (Complex.ofRealHom ∘ w) = ((v ⬝ᵥ w : ℝ) : ℂ) := by
  simp only [dotProduct, Function.comp_apply, ← map_mul, ← map_sum]
  rfl

/-- **Complex unit-disk spectral enclosure (addition)**: if `A : Matrix n n ℝ` has eigenvector
`w` with eigenvalue `lam : ℝ` that is a simple root of `(A.map Complex.ofRealHom).charpoly`,
all other complex eigenvalues of `A` satisfy `‖μ‖ < 1`, and `|lam + v ⬝ᵥ w| < 1`, then every
complex eigenvalue of `A + vecMulVec w v` satisfies `‖μ‖ < 1`. -/
theorem forall_mem_spectrum_norm_lt_one_of_add_vecMulVec {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (w v : m → ℝ) (lam : ℝ) (hAw : A *ᵥ w = lam • w)
    (hsimple : (A.map Complex.ofRealHom).charpoly.rootMultiplicity (lam : ℂ) = 1)
    (hnew : |lam + v ⬝ᵥ w| < 1)
    (hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ ≠ (lam : ℂ) → ‖μ‖ < 1) :
    ∀ μ ∈ spectrum ℂ ((A + vecMulVec w v).map Complex.ofRealHom), ‖μ‖ < 1 := by
  have hAwC : (A.map Complex.ofRealHom) *ᵥ (Complex.ofRealHom ∘ w) =
      (lam : ℂ) • (Complex.ofRealHom ∘ w) := by
    rw [map_ofReal_mulVec, hAw]
    ext i
    simp
  have hnewC : (lam : ℂ) + (Complex.ofRealHom ∘ v) ⬝ᵥ (Complex.ofRealHom ∘ w) ∈
      {z : ℂ | ‖z‖ < 1} := by
    rw [ofReal_dotProduct, Set.mem_ofPred_eq, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs]
    exact hnew
  have hmap : (A + vecMulVec w v).map Complex.ofRealHom =
      A.map Complex.ofRealHom +
        vecMulVec (Complex.ofRealHom ∘ w) (Complex.ofRealHom ∘ v) := by
    ext i j
    simp [vecMulVec_apply]
  rw [hmap]
  exact forall_mem_spectrum_mem_of_add_vecMulVec (A.map Complex.ofRealHom)
    (Complex.ofRealHom ∘ w) (Complex.ofRealHom ∘ v) (lam : ℂ) hAwC hsimple hnewC hspec

/-- **Complex unit-disk spectral enclosure (subtraction)**: if `A : Matrix n n ℝ` has eigenvector
`w` with eigenvalue `lam : ℝ` that is a simple root of `(A.map Complex.ofRealHom).charpoly`,
all other complex eigenvalues of `A` satisfy `‖μ‖ < 1`, and `|lam - v ⬝ᵥ w| < 1`, then every
complex eigenvalue of `A - vecMulVec w v` satisfies `‖μ‖ < 1`. -/
theorem forall_mem_spectrum_norm_lt_one_of_sub_vecMulVec {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (w v : m → ℝ) (lam : ℝ) (hAw : A *ᵥ w = lam • w)
    (hsimple : (A.map Complex.ofRealHom).charpoly.rootMultiplicity (lam : ℂ) = 1)
    (hnew : |lam - v ⬝ᵥ w| < 1)
    (hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ ≠ (lam : ℂ) → ‖μ‖ < 1) :
    ∀ μ ∈ spectrum ℂ ((A - vecMulVec w v).map Complex.ofRealHom), ‖μ‖ < 1 := by
  have hnew' : |lam + (-v) ⬝ᵥ w| < 1 := by simpa [neg_dotProduct, sub_eq_add_neg] using hnew
  simpa [sub_eq_add_neg] using
    forall_mem_spectrum_norm_lt_one_of_add_vecMulVec A w (-v) lam hAw hsimple hnew' hspec

/-- **Markov deflation / Google-type spectrum shift**: if `P : Matrix n n ℝ` fixes the all-ones
vector `P *ᵥ (fun _ ↦ 1) = 1`, `1` is a simple root of `(P.map Complex.ofRealHom).charpoly`,
all other complex eigenvalues of `P` lie in the open unit disk `‖μ‖ < 1`, and
`v ⬝ᵥ (fun _ ↦ 1) = 1`, then every complex eigenvalue of `P - vecMulVec (fun _ ↦ 1) v`
satisfies `‖μ‖ < 1`. -/
theorem forall_mem_spectrum_norm_lt_one_sub_vecMulVec_of_simple_one {m : Type*}
    [Fintype m] [DecidableEq m] (P : Matrix m m ℝ) (v : m → ℝ)
    (hP1 : P *ᵥ (fun _ ↦ 1) = 1) (hv1 : v ⬝ᵥ (fun _ ↦ 1) = 1)
    (hsimple : (P.map Complex.ofRealHom).charpoly.rootMultiplicity 1 = 1)
    (hspec : ∀ μ ∈ spectrum ℂ (P.map Complex.ofRealHom), μ ≠ 1 → ‖μ‖ < 1) :
    ∀ μ ∈ spectrum ℂ ((P - vecMulVec (fun _ ↦ 1) v).map Complex.ofRealHom), ‖μ‖ < 1 :=
  forall_mem_spectrum_norm_lt_one_of_sub_vecMulVec P (fun _ ↦ 1) v 1
    (by rw [hP1]; ext; simp) (by simpa using hsimple) (by simp [hv1]) hspec

end SpectrumAndComplex

section Witnesses

/-- **Positive `Fin 2` witness (non-symmetric Markov deflation)**: for
`P = !![3 / 4, 1 / 4; 1 / 2, 1 / 2]` and its stationary distribution `v = ![2 / 3, 1 / 3]`,
`P` satisfies `P *ᵥ 1 = 1`, simple eigenvalue `1`, remaining eigenvalue `1 / 4`, and every complex
eigenvalue of `P - vecMulVec (fun _ ↦ 1) v` has `‖μ‖ < 1`. -/
theorem exists_brauer_markov_deflation_witness_fin_two :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      P ≠ Pᵀ ∧ P *ᵥ (fun _ ↦ 1) = 1 ∧ v ⬝ᵥ (fun _ ↦ 1) = 1 ∧
        (P.map Complex.ofRealHom).charpoly.rootMultiplicity 1 = 1 ∧
        (∀ μ ∈ spectrum ℂ ((P - vecMulVec (fun _ ↦ 1) v).map Complex.ofRealHom),
          ‖μ‖ < 1) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 3 / 4 else 1 / 4) else 1 / 2
  let v : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then 2 / 3 else 1 / 3
  have hP_nsym : P ≠ Pᵀ := by
    intro h
    have h01 : P 0 1 = Pᵀ 0 1 := congr_fun (congr_fun h 0) 1
    norm_num [P] at h01
  have hP1 : P *ᵥ (fun _ ↦ 1) = 1 := by
    ext i
    fin_cases i <;> norm_num [P, mulVec, dotProduct]
  have hv1 : v ⬝ᵥ (fun _ ↦ 1) = 1 := by
    norm_num [v, dotProduct, Fin.sum_univ_two]
  have hchar : (P.map Complex.ofRealHom).charpoly = (X - C (1 : ℂ)) * (X - C (1 / 4 : ℂ)) := by
    rw [Matrix.charpoly_fin_two]
    have htr : (P.map Complex.ofRealHom).trace = (5 / 4 : ℂ) := by
      simp [P, trace, Fin.sum_univ_two]
      norm_num
    have hdet : (P.map Complex.ofRealHom).det = (1 / 4 : ℂ) := by
      simp [P, det_fin_two]
      norm_num
    have h54 : C (5 / 4 : ℂ) = C 1 + C (1 / 4 : ℂ) := by
      rw [← map_add]
      norm_num
    rw [htr, hdet, h54, map_one]
    ring
  have hsimple : (P.map Complex.ofRealHom).charpoly.rootMultiplicity 1 = 1 := by
    rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.monic_X_sub_C 1).ne_zero
        (Polynomial.monic_X_sub_C (1 / 4 : ℂ)).ne_zero),
      Polynomial.rootMultiplicity_X_sub_C_self, Polynomial.rootMultiplicity_X_sub_C]
    simp
  have hspec : ∀ μ ∈ spectrum ℂ (P.map Complex.ofRealHom), μ ≠ 1 → ‖μ‖ < 1 := by
    intro μ hμ hne
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hμ
    rcases mul_eq_zero.mp hμ with h1 | h2
    · exact False.elim (hne (sub_eq_zero.mp h1))
    · have hmu : μ = ((1 / 4 : ℝ) : ℂ) := by
        rw [sub_eq_zero.mp h2]
        push_cast
        rfl
      rw [hmu, Complex.norm_real, Real.norm_eq_abs]
      norm_num
  exact ⟨P, v, hP_nsym, hP1, hv1, hsimple,
    forall_mem_spectrum_norm_lt_one_sub_vecMulVec_of_simple_one P v hP1 hv1 hsimple hspec⟩

/-- **Negative `Fin 2` witness (eigenvector hypothesis is essential)**: for
`A = !![1, 0; 0, 2]`, `w = ![1, 1]`, and `v = ![0, 1]`, `w` is not an eigenvector of `A` for any
scalar `lam`, and Brauer's characteristic polynomial relation fails at `lam = 1`. -/
theorem not_charpoly_add_vecMulVec_of_non_eigenvector_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (w v : Fin 2 → ℝ),
      w ≠ 0 ∧ (∀ lam : ℝ, A *ᵥ w ≠ lam • w) ∧
        (A + vecMulVec w v).charpoly * (X - C 1) ≠
          A.charpoly * (X - C (1 + v ⬝ᵥ w)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else 2) else 0
  let w : Fin 2 → ℝ := fun _ : Fin 2 ↦ 1
  let v : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then 0 else 1
  refine ⟨A, w, v, ?_, ?_, ?_⟩
  · intro hw
    have h0 : w 0 = 0 := congr_fun hw 0
    norm_num [w] at h0
  · intro lam hlam
    have h0 : (A *ᵥ w) 0 = (lam • w) 0 := congr_fun hlam 0
    have h1 : (A *ᵥ w) 1 = (lam • w) 1 := congr_fun hlam 1
    norm_num [A, w, mulVec, dotProduct] at h0 h1
    linarith
  · intro hpoly
    have hvw : v ⬝ᵥ w = 1 := by norm_num [v, w, dotProduct, Fin.sum_univ_two]
    have hA : A.charpoly = (X - C 1) * (X - C 2) := by
      rw [Matrix.charpoly_fin_two]
      have htr : A.trace = 3 := by simp [A, trace, Fin.sum_univ_two]; norm_num
      have hdet : A.det = 2 := by simp [A, det_fin_two]
      rw [htr, hdet]
      simp only [map_one, map_ofNat]
      ring
    have hB : (A + vecMulVec w v).charpoly = (X - C 1) * (X - C 3) := by
      rw [Matrix.charpoly_fin_two]
      have htr : (A + vecMulVec w v).trace = 4 := by
        simp only [Matrix.add_apply, vecMulVec_apply, trace, diag_apply, Fin.sum_univ_two]
        norm_num [A, w, v]
      have hdet : (A + vecMulVec w v).det = 3 := by
        simp only [det_fin_two, Matrix.add_apply, vecMulVec_apply]
        norm_num [A, w, v]
      rw [htr, hdet]
      simp only [map_one, map_ofNat]
      ring
    have hev := congr_arg (Polynomial.eval 2) hpoly
    rw [hvw, hA, hB] at hev
    norm_num at hev

/-- **Negative `Fin 2` witness (simple-root hypothesis is essential)**: for `P = 1` on `Fin 2`
and `v = ![1, 0]`, `P *ᵥ 1 = 1`, `v ⬝ᵥ 1 = 1`, and vacuously all eigenvalues `μ ≠ 1` have
`‖μ‖ < 1`, yet `1` has multiplicity `2` and `P - vecMulVec (fun _ ↦ 1) v` retains `1` in its
complex spectrum. -/
theorem not_forall_mem_spectrum_norm_lt_one_of_nonsimple_one_witness_fin_two :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      P *ᵥ (fun _ ↦ 1) = 1 ∧ v ⬝ᵥ (fun _ ↦ 1) = 1 ∧
        (∀ μ ∈ spectrum ℂ (P.map Complex.ofRealHom), μ ≠ 1 → ‖μ‖ < 1) ∧
        (P.map Complex.ofRealHom).charpoly.rootMultiplicity 1 = 2 ∧
        ¬ ∀ μ ∈ spectrum ℂ ((P - vecMulVec (fun _ ↦ 1) v).map Complex.ofRealHom), ‖μ‖ < 1 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let v : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then 1 else 0
  have hP1 : P *ᵥ (fun _ ↦ 1) = 1 := by
    simp [P]
    rfl
  have hv1 : v ⬝ᵥ (fun _ ↦ 1) = 1 := by norm_num [v, dotProduct, Fin.sum_univ_two]
  have hPmap : P.map Complex.ofRealHom = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hspec : ∀ μ ∈ spectrum ℂ (P.map Complex.ofRealHom), μ ≠ 1 → ‖μ‖ < 1 := by
    intro μ hμ hne
    rw [hPmap, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_one,
      Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one] at hμ
    exact False.elim (hne (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hμ)))
  have hmult : (P.map Complex.ofRealHom).charpoly.rootMultiplicity 1 = 2 := by
    rw [hPmap, Matrix.charpoly_one, Fintype.card_fin]
    simpa [Polynomial.C_1] using Polynomial.rootMultiplicity_X_sub_C_pow (1 : ℂ) 2
  have hmem : (1 : ℂ) ∈ spectrum ℂ ((P - vecMulVec (fun _ ↦ 1) v).map Complex.ofRealHom) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_fin_two]
    have htr : ((P - vecMulVec (fun _ ↦ 1) v).map Complex.ofRealHom).trace = 1 := by
      simp [P, v, vecMulVec_apply, trace, Fin.sum_univ_two]
      norm_num
    have hdet : ((P - vecMulVec (fun _ ↦ 1) v).map Complex.ofRealHom).det = 0 := by
      simp [P, v, vecMulVec_apply, det_fin_two]
    rw [htr, hdet]
    norm_num
  refine ⟨P, v, hP1, hv1, hspec, hmult, fun hall ↦ ?_⟩
  have hlt := hall 1 hmem
  rw [← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs] at hlt
  norm_num at hlt

end Witnesses

end Matrix
