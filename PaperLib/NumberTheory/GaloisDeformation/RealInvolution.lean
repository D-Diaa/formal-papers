/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic-2 Involution Centralizers, Balanced Lifts, and Rank Reduction

This module develops the linear-algebraic foundations for framed deformation rings of involutions
at real places in residue characteristic `2`:

1. **Square-zero endomorphisms and characteristic-`2` involutions**: over any field `k`, a
   square-zero matrix `N : Matrix (Fin n) (Fin n) k` (`N ^ 2 = 0`) satisfies `2 * N.rank ≤ n` and
   is conjugate under `GL_n(k)` to `stdSquareZeroMatrix k n N.rank`, with centralizer dimension
   `(n - s) ^ 2 + s ^ 2 = n ^ 2 - 2 * s * (n - s)` (`s = N.rank`). When `CharP k 2`, an involution
   `C ^ 2 = 1` satisfies `(C - 1) ^ 2 = 0`, is conjugate to `stdCharTwoInvolution k n s`, and has
   centralizer dimension `(n - s) ^ 2 + s ^ 2`.
2. **Balanced characteristic-`0` involution lifts**: using `involutionBlockH R`, every residual
   involution over a local ring mapping surjectively onto `k` (in particular `WittVector 2 k`)
   lifts to an involution with balanced generic eigenspace dimensions `n / 2` and `(n + 1) / 2`.
3. **Rank semicontinuity and involution lift defect**: specialization does not increase matrix rank
   (`rank_map_le_rank_algebraMap`), so any characteristic-`0` involution lift satisfies
   `s ≤ min a b`, centralizer jump `2 * (a - s) * (b - s)`, and imbalance identity
   `n ^ 2 / 2 - 2 * a * b = (Int.natAbs ((a : ℤ) - b)) ^ 2 / 2`.
-/

@[expose] public section

namespace GaloisDeformation

open Matrix Module

/-! ### Internal combinatorial and matrix helpers -/

private theorem card_fin_even_lt {n s : ℕ} (h2s : 2 * s ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < 2 * s ∧ i.val % 2 = 0).card = s := by
  classical
  let f : Fin s → Fin n := fun r ↦ ⟨2 * r.val, by omega⟩
  have hf : Function.Injective f := fun r₁ r₂ h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp [f] at this; omega)
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun i : Fin n ↦ i.val < 2 * s ∧ i.val % 2 = 0) := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
    exact ⟨fun ⟨r, hr⟩ ↦ by subst hr; dsimp; omega,
      fun ⟨h1, h2⟩ ↦ ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
  rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

private theorem card_fin_Ico {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b).card = b - a := by
  classical
  let f : Fin (b - a) → Fin n := fun t ↦ ⟨a + t.val, by omega⟩
  have hf : Function.Injective f := fun t₁ t₂ h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp [f] at this; omega)
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < b) := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
    exact ⟨fun ⟨t, ht⟩ ↦ by subst ht; dsimp; omega,
      fun ⟨h1, h2⟩ ↦ ⟨⟨i.val - a, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
  rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

private theorem exists_gl_col_eq {k : Type*} [Field k] {n : ℕ} {v : Fin n → (Fin n → k)}
    (hv : LinearIndependent k v) :
    ∃ Q : Matrix.GeneralLinearGroup (Fin n) k, ∀ j : Fin n, Q.val.col j = v j := by
  let Q : Matrix (Fin n) (Fin n) k := Matrix.of fun i j ↦ v j i
  have hcol : Q.col = v := by ext j i; rfl
  have hunit : IsUnit Q := Matrix.linearIndependent_col_iff_isUnit.mp (hcol ▸ hv)
  exact ⟨hunit.unit, fun j ↦ by rw [hunit.unit_spec]; exact congrFun hcol j⟩

private theorem neg_one_eq_one_of_charTwo {k : Type*} [CommRing k] [CharP k 2] :
    (-1 : k) = 1 := by
  have h11 : (1 : k) + 1 = 0 := by
    calc (1 : k) + 1 = (2 : ℕ) := by norm_num
      _ = 0 := CharP.cast_eq_zero k 2
  exact (neg_eq_iff_add_eq_zero.mpr h11).symm ▸ rfl

/-! ### Centralizer submodule of a square matrix -/

section CentralizerSubmodule

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `R`-submodule of matrices in `Matrix ι ι R` commuting with `C`. -/
def centralizerSubmodule (C : Matrix ι ι R) : Submodule R (Matrix ι ι R) where
  carrier := {X | C * X = X * C}
  add_mem' {X Y} hX hY := by change C * (X + Y) = (X + Y) * C; rw [mul_add, add_mul, hX, hY]
  zero_mem' := by change C * 0 = 0 * C; simp
  smul_mem' r {X} hX := by
    change C * (r • X) = (r • X) * C; rw [Matrix.mul_smul, Matrix.smul_mul, hX]

theorem centralizerSubmodule_def (C : Matrix ι ι R) :
    (centralizerSubmodule C : Set (Matrix ι ι R)) = {X | C * X = X * C} := by rfl

@[simp, grind =]
theorem mem_centralizerSubmodule_iff (C X : Matrix ι ι R) :
    X ∈ centralizerSubmodule C ↔ C * X = X * C := Iff.rfl

theorem one_mem_centralizerSubmodule (C : Matrix ι ι R) :
    (1 : Matrix ι ι R) ∈ centralizerSubmodule C := by
  rw [mem_centralizerSubmodule_iff, Matrix.mul_one, Matrix.one_mul]

theorem self_mem_centralizerSubmodule (C : Matrix ι ι R) :
    C ∈ centralizerSubmodule C := by rw [mem_centralizerSubmodule_iff]

theorem mul_mem_centralizerSubmodule {C X Y : Matrix ι ι R}
    (hX : X ∈ centralizerSubmodule C) (hY : Y ∈ centralizerSubmodule C) :
    X * Y ∈ centralizerSubmodule C := by
  rw [mem_centralizerSubmodule_iff] at hX hY ⊢
  rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, ← Matrix.mul_assoc]

/-- Adding a scalar multiple of the identity does not change the centralizer submodule. -/
theorem centralizerSubmodule_add_scalar (C : Matrix ι ι R) (r : R) :
    centralizerSubmodule (C + r • (1 : Matrix ι ι R)) = centralizerSubmodule C := by
  ext X
  simp only [mem_centralizerSubmodule_iff, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  exact add_left_inj (r • X)

/-- Subtracting the identity does not change the centralizer submodule. -/
@[simp]
theorem centralizerSubmodule_sub_one (C : Matrix ι ι R) :
    centralizerSubmodule (C - 1) = centralizerSubmodule C := by
  rw [show C - 1 = C + (-1 : R) • (1 : Matrix ι ι R) by simp [sub_eq_add_neg],
    centralizerSubmodule_add_scalar]

/-- Adding the identity does not change the centralizer submodule. -/
@[simp]
theorem centralizerSubmodule_one_add (N : Matrix ι ι R) :
    centralizerSubmodule (1 + N) = centralizerSubmodule N := by
  rw [add_comm, show N + 1 = N + (1 : R) • (1 : Matrix ι ι R) by simp,
    centralizerSubmodule_add_scalar]

/-- Conjugation by `P ∈ GL(ι, R)` induces an `R`-linear equivalence between centralizer
submodules. -/
def centralizerSubmoduleConjEquiv (P : Matrix.GeneralLinearGroup ι R) (C : Matrix ι ι R) :
    centralizerSubmodule C ≃ₗ[R] centralizerSubmodule (P.val * C * P⁻¹.val) where
  toFun X :=
    ⟨P.val * X.1 * P⁻¹.val, by
      have hPP : P⁻¹.val * P.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [mem_centralizerSubmodule_iff]
      calc P.val * C * P⁻¹.val * (P.val * X.1 * P⁻¹.val)
          = P.val * (C * X.1) * P⁻¹.val := by
              rw [show P.val * C * P⁻¹.val * (P.val * X.1 * P⁻¹.val) =
                P.val * C * (P⁻¹.val * P.val) * X.1 * P⁻¹.val by simp only [Matrix.mul_assoc],
                hPP, Matrix.mul_one, Matrix.mul_assoc P.val C X.1]
        _ = P.val * X.1 * (P⁻¹.val * P.val) * C * P⁻¹.val := by
              rw [show C * X.1 = X.1 * C from X.2, hPP, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = P.val * X.1 * P⁻¹.val * (P.val * C * P⁻¹.val) := by
              simp only [Matrix.mul_assoc]⟩
  invFun Y :=
    ⟨P⁻¹.val * Y.1 * P.val, by
      have hPP : P⁻¹.val * P.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [mem_centralizerSubmodule_iff]
      calc C * (P⁻¹.val * Y.1 * P.val)
          = P⁻¹.val * (P.val * C * P⁻¹.val * Y.1) * P.val := by
              rw [← Matrix.one_mul (C * _), ← hPP]; simp only [Matrix.mul_assoc]
        _ = P⁻¹.val * Y.1 * P.val * C := by
              rw [show P.val * C * P⁻¹.val * Y.1 = Y.1 * (P.val * C * P⁻¹.val) from Y.2,
                show P⁻¹.val * (Y.1 * (P.val * C * P⁻¹.val)) * P.val =
                  P⁻¹.val * Y.1 * P.val * C * (P⁻¹.val * P.val) by
                    simp only [Matrix.mul_assoc],
                hPP, Matrix.mul_one]⟩
  map_add' _ _ := by ext; simp [mul_add, add_mul]
  map_smul' _ _ := by ext; simp
  left_inv X := Subtype.ext <| by
    have hPP : P⁻¹.val * P.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc P⁻¹.val * (P.val * X.1 * P⁻¹.val) * P.val
        = (P⁻¹.val * P.val) * X.1 * (P⁻¹.val * P.val) := by simp only [Matrix.mul_assoc]
      _ = X.1 := by rw [hPP, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := Subtype.ext <| by
    have hPP : P.val * P⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc P.val * (P⁻¹.val * Y.1 * P.val) * P⁻¹.val
        = (P.val * P⁻¹.val) * Y.1 * (P.val * P⁻¹.val) := by simp only [Matrix.mul_assoc]
      _ = Y.1 := by rw [hPP, Matrix.one_mul, Matrix.mul_one]

@[simp]
theorem centralizerSubmoduleConjEquiv_apply (P : Matrix.GeneralLinearGroup ι R)
    (C : Matrix ι ι R) (X : centralizerSubmodule C) :
    ((centralizerSubmoduleConjEquiv P C X : centralizerSubmodule (P.val * C * P⁻¹.val)) :
      Matrix ι ι R) = P.val * X.1 * P⁻¹.val := by rfl

@[simp]
theorem centralizerSubmoduleConjEquiv_symm_apply (P : Matrix.GeneralLinearGroup ι R)
    (C : Matrix ι ι R) (Y : centralizerSubmodule (P.val * C * P⁻¹.val)) :
    (((centralizerSubmoduleConjEquiv P C).symm Y : centralizerSubmodule C) : Matrix ι ι R) =
      P⁻¹.val * Y.1 * P.val := by rfl

/-- Conjugation preserves the `R`-finrank of the centralizer submodule. -/
theorem finrank_centralizerSubmodule_conj (P : Matrix.GeneralLinearGroup ι R)
    (C : Matrix ι ι R) :
    finrank R (centralizerSubmodule (P.val * C * P⁻¹.val)) =
      finrank R (centralizerSubmodule C) :=
  (centralizerSubmoduleConjEquiv P C).finrank_eq.symm

end CentralizerSubmodule

/-! ### Standard Jordan normal forms for square-zero matrices and characteristic-2 involutions -/

section StandardSquareZero

variable (R : Type*) [Semiring R]

/-- The standard `n × n` square-zero matrix in Jordan normal form with `s` size-`2` nilpotent
blocks on indices `(2k, 2k + 1)` for `k < s`, and zeros elsewhere. -/
def stdSquareZeroMatrix (n s : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val < 2 * s then 1 else 0

/-- The standard `n × n` characteristic-`2` involution `I_n + stdSquareZeroMatrix R n s` with `s`
Jordan blocks of size `2` and `n - 2 * s` Jordan blocks of size `1`. -/
def stdCharTwoInvolution (n s : ℕ) : Matrix (Fin n) (Fin n) R :=
  1 + stdSquareZeroMatrix R n s

theorem stdSquareZeroMatrix_def (n s : ℕ) :
    stdSquareZeroMatrix R n s = Matrix.of fun i j ↦
      if i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val < 2 * s then 1 else 0 := by rfl

@[simp, grind =]
theorem stdSquareZeroMatrix_apply (n s : ℕ) (i j : Fin n) :
    stdSquareZeroMatrix R n s i j =
      if i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val < 2 * s then 1 else 0 := by rfl

theorem stdCharTwoInvolution_def (n s : ℕ) :
    stdCharTwoInvolution R n s = 1 + stdSquareZeroMatrix R n s := by rfl

@[simp, grind =]
theorem stdCharTwoInvolution_apply (n s : ℕ) (i j : Fin n) :
    stdCharTwoInvolution R n s i j =
      (if i = j then 1 else 0) +
        (if i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val < 2 * s then 1 else 0) := by
  simp [stdCharTwoInvolution, Matrix.one_apply]

/-- Every standard Jordan square-zero matrix has square zero. -/
@[simp]
theorem stdSquareZeroMatrix_sq (n s : ℕ) : (stdSquareZeroMatrix R n s) ^ 2 = 0 := by
  rw [sq]; ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply, stdSquareZeroMatrix_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h1 : i.val % 2 = 0 ∧ k.val = i.val + 1 ∧ i.val < 2 * s
  · have h2 : ¬ (k.val % 2 = 0 ∧ j.val = k.val + 1 ∧ k.val < 2 * s) := by omega
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h2 hc).elim, mul_zero]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h1 hc).elim, zero_mul]

/-- Over a ring of characteristic `2`, `stdCharTwoInvolution R n s` is an involution. -/
@[simp]
theorem stdCharTwoInvolution_sq [CharP R 2] (n s : ℕ) :
    (stdCharTwoInvolution R n s) ^ 2 = 1 := by
  set J := stdSquareZeroMatrix R n s
  have hsq : J * J = 0 := by simpa [sq] using stdSquareZeroMatrix_sq R n s
  have h2R : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  have h2 : J + J = 0 := by ext i j; simp [← two_mul, h2R]
  calc (1 + J) ^ 2 = 1 * 1 + J * 1 + (1 * J + J * J) := by rw [sq, mul_add, add_mul, add_mul]
    _ = 1 + (J + J) + J * J := by
        rw [Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]; simp only [add_assoc]
    _ = 1 := by rw [h2, hsq, add_zero, add_zero]

/-- Applying any ring homomorphism preserves `stdSquareZeroMatrix`. -/
@[simp]
theorem map_stdSquareZeroMatrix {S : Type*} [Semiring S] (f : R →+* S) (n s : ℕ) :
    (stdSquareZeroMatrix R n s).map f = stdSquareZeroMatrix S n s := by
  ext i j; by_cases h : i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val < 2 * s <;>
    simp [Matrix.map_apply, h]

/-- Applying any ring homomorphism preserves `stdCharTwoInvolution`. -/
@[simp]
theorem map_stdCharTwoInvolution {S : Type*} [Semiring S] (f : R →+* S) (n s : ℕ) :
    (stdCharTwoInvolution R n s).map f = stdCharTwoInvolution S n s := by
  ext i j
  rw [Matrix.map_apply, stdCharTwoInvolution_apply, stdCharTwoInvolution_apply, map_add]
  congr 1
  · by_cases hij : i = j <;> simp [hij]
  · by_cases h : i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val < 2 * s <;> simp [h]

end StandardSquareZero

/-! ### Square-zero Jordan normal form and centralizer dimension over a field -/

section SquareZeroField

variable {k : Type*} [Field k]

/-- For a square-zero `n × n` matrix `N` over a field `k`, `2 * N.rank ≤ n`. -/
theorem two_mul_rank_le_of_sq_eq_zero {n : ℕ} {N : Matrix (Fin n) (Fin n) k} (hN : N ^ 2 = 0) :
    2 * N.rank ≤ n := by
  have hle : LinearMap.range N.mulVecLin ≤ LinearMap.ker N.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, ← sq, hN,
      Matrix.mulVecLin_zero, LinearMap.zero_apply]
  have hdim := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hsub := Submodule.finrank_mono hle
  rw [Matrix.rank]
  omega

/-- Over a field of characteristic `2`, every involution `C` satisfies `(C - 1) ^ 2 = 0`. -/
theorem sub_one_sq_eq_zero_of_sq_eq_one [CharP k 2] {n : ℕ} {C : Matrix (Fin n) (Fin n) k}
    (hC : C ^ 2 = 1) : (C - 1) ^ 2 = 0 := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hsub : (C - 1) ^ 2 = C ^ 2 - (2 : k) • C + 1 := by
    rw [sq, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, ← sq,
      two_smul]
    abel
  rw [hsub, h2, zero_smul, sub_zero, hC]
  ext i j
  simp [← two_mul, h2]

/-- Over a field of characteristic `2`, an involution `C` satisfies `2 * (C - 1).rank ≤ n`. -/
theorem two_mul_rank_sub_one_le_of_sq_eq_one [CharP k 2] {n : ℕ} {C : Matrix (Fin n) (Fin n) k}
    (hC : C ^ 2 = 1) : 2 * (C - 1).rank ≤ n :=
  two_mul_rank_le_of_sq_eq_zero (sub_one_sq_eq_zero_of_sq_eq_one hC)

/-- Helper: reindex `Fin n` as `Fin s ⊕ Fin s ⊕ Fin (n - 2 * s)`. -/
private def jordanIndexEquiv {n s : ℕ} (h2s : 2 * s ≤ n) :
    Fin s ⊕ (Fin s ⊕ Fin (n - 2 * s)) ≃ Fin n where
  toFun
    | Sum.inl r => ⟨2 * r.val, by omega⟩
    | Sum.inr (Sum.inl r) => ⟨2 * r.val + 1, by omega⟩
    | Sum.inr (Sum.inr t) => ⟨2 * s + t.val, by omega⟩
  invFun j :=
    if h1 : j.val < 2 * s then
      if j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩
      else Sum.inr (Sum.inl ⟨j.val / 2, by omega⟩)
    else Sum.inr (Sum.inr ⟨j.val - 2 * s, by omega⟩)
  left_inv x := by
    rcases x with r | (r | t)
    · have h1 : 2 * r.val < 2 * s := by omega
      have h2 : (2 * r.val) % 2 = 0 := by omega
      simp only [h1, h2, dite_true, ite_true]; congr 1; ext; dsimp; omega
    · have h1 : 2 * r.val + 1 < 2 * s := by omega
      have h2 : ¬ (2 * r.val + 1) % 2 = 0 := by omega
      simp only [h1, h2, dite_true, ite_false]; congr 2; ext; dsimp; omega
    · have h1 : ¬ 2 * s + t.val < 2 * s := by omega
      simp only [h1, dite_false]; congr 2; ext; dsimp; omega
  right_inv j := by
    by_cases h1 : j.val < 2 * s
    · by_cases h2 : j.val % 2 = 0
      · simp only [h1, h2, dite_true, ite_true]; ext; dsimp; omega
      · simp only [h1, h2, dite_true, ite_false]; ext; dsimp; omega
    · simp only [h1, dite_false]; ext; dsimp; omega

/-- Every square-zero `n × n` matrix `N` over a field `k` is conjugate under `GL_n(k)` to
`stdSquareZeroMatrix k n N.rank`. -/
theorem exists_conj_stdSquareZeroMatrix {n : ℕ} (N : Matrix (Fin n) (Fin n) k) (hN : N ^ 2 = 0) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) k,
      P.val * N * P⁻¹.val = stdSquareZeroMatrix k n N.rank := by
  classical
  set s := N.rank
  have h2s : 2 * s ≤ n := two_mul_rank_le_of_sq_eq_zero hN
  set T : (Fin n → k) →ₗ[k] (Fin n → k) := N.mulVecLin
  have hrange_le_ker : LinearMap.range T ≤ LinearMap.ker T := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, ← sq, hN,
      Matrix.mulVecLin_zero, LinearMap.zero_apply]
  have hs_eq : finrank k (LinearMap.range T) = s := rfl
  have hker_dim : finrank k (LinearMap.ker T) = n - s := by
    have hdim := T.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hs_eq] at hdim; omega
  let bRange : Basis (Fin s) k (LinearMap.range T) :=
    (Module.finBasis k (LinearMap.range T)).reindex (finCongr hs_eq)
  choose w hw using fun r : Fin s ↦ (bRange r).2
  obtain ⟨K', hK'_compl⟩ := Submodule.exists_isCompl
    (Submodule.comap (LinearMap.ker T).subtype (LinearMap.range T))
  set K : Submodule k (Fin n → k) := K'.map (LinearMap.ker T).subtype
  have hK_le_ker : K ≤ LinearMap.ker T := Submodule.map_subtype_le _ _
  have hrange_disj_K : Disjoint (LinearMap.range T) K := by
    rw [Submodule.disjoint_def]
    intro x hxR hxK
    rcases hxK with ⟨⟨y, hyker⟩, hyK', rfl⟩
    exact congrArg Subtype.val (Submodule.disjoint_def.mp hK'_compl.disjoint _ hxR hyK')
  have hrange_sup_K : LinearMap.range T ⊔ K = LinearMap.ker T := by
    apply le_antisymm (sup_le hrange_le_ker hK_le_ker)
    intro x hxker
    have hxmem : (⟨x, hxker⟩ : LinearMap.ker T) ∈
        Submodule.comap (LinearMap.ker T).subtype (LinearMap.range T) ⊔ K' := by
      rw [hK'_compl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hxmem with ⟨y, hyR, z, hzK', hyz⟩
    rw [show x = (y : Fin n → k) + (z : Fin n → k) from congrArg Subtype.val hyz.symm]
    exact Submodule.add_mem_sup hyR ⟨z, hzK', rfl⟩
  have hK_dim : finrank k K = n - 2 * s := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T) K
    rw [hrange_sup_K, hrange_disj_K.eq_bot, finrank_bot, add_zero, hker_dim, hs_eq] at hsum; omega
  let bK : Basis (Fin (n - 2 * s)) k K := (Module.finBasis k K).reindex (finCongr hK_dim)
  let eIdx := jordanIndexEquiv h2s
  let vSum : Fin s ⊕ (Fin s ⊕ Fin (n - 2 * s)) → (Fin n → k)
    | Sum.inl r => (bRange r : Fin n → k)
    | Sum.inr (Sum.inl r) => w r
    | Sum.inr (Sum.inr t) => (bK t : Fin n → k)
  let v : Fin n → (Fin n → k) := vSum ∘ eIdx.symm
  have hvSum_indep : LinearIndependent k vSum := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hc
    have hTc : T (∑ r : Fin s, c (Sum.inr (Sum.inl r)) • w r) = 0 := by
      have h0 : T ((∑ r : Fin s, c (Sum.inl r) • (bRange r : Fin n → k)) +
          ((∑ r : Fin s, c (Sum.inr (Sum.inl r)) • w r) +
          ∑ t : Fin (n - 2 * s), c (Sum.inr (Sum.inr t)) • (bK t : Fin n → k))) = 0 := by
        simpa [vSum] using congrArg T hc
      have h1 : T (∑ r : Fin s, c (Sum.inl r) • (bRange r : Fin n → k)) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [map_smul, hrange_le_ker (bRange r).2, smul_zero]
      have h2 :
          T (∑ t : Fin (n - 2 * s), c (Sum.inr (Sum.inr t)) • (bK t : Fin n → k)) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun t _ ↦ by rw [map_smul, hK_le_ker (bK t).2, smul_zero]
      simpa [map_add, h1, h2] using h0
    have hodd : ∀ r : Fin s, c (Sum.inr (Sum.inl r)) = 0 := by
      rw [map_sum] at hTc
      have hTc' : ∑ r : Fin s, c (Sum.inr (Sum.inl r)) • (bRange r : Fin n → k) = 0 := by
        simpa [map_smul, hw] using hTc
      exact Fintype.linearIndependent_iff.mp
        (bRange.linearIndependent.map' (LinearMap.range T).subtype (Submodule.ker_subtype _))
        _ hTc'
    have hc' : (∑ r : Fin s, c (Sum.inl r) • (bRange r : Fin n → k)) +
        (∑ t : Fin (n - 2 * s), c (Sum.inr (Sum.inr t)) • (bK t : Fin n → k)) = 0 := by
      simpa [vSum, hodd] using hc
    have hRmem :
        (∑ r : Fin s, c (Sum.inl r) • (bRange r : Fin n → k)) ∈ LinearMap.range T :=
      Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (bRange r).2
    have hKmem :
        (∑ t : Fin (n - 2 * s), c (Sum.inr (Sum.inr t)) • (bK t : Fin n → k)) ∈ K :=
      Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (bK t).2
    have hRz : ∑ r : Fin s, c (Sum.inl r) • (bRange r : Fin n → k) = 0 :=
      Submodule.disjoint_def.mp hrange_disj_K _ hRmem
        (eq_neg_of_add_eq_zero_left hc' ▸ Submodule.neg_mem _ hKmem)
    have hKz : ∑ t : Fin (n - 2 * s), c (Sum.inr (Sum.inr t)) • (bK t : Fin n → k) = 0 := by
      rwa [hRz, zero_add] at hc'
    rintro (r | (r | t))
    · exact Fintype.linearIndependent_iff.mp
        (bRange.linearIndependent.map' (LinearMap.range T).subtype (Submodule.ker_subtype _))
        _ hRz r
    · exact hodd r
    · exact Fintype.linearIndependent_iff.mp
        (bK.linearIndependent.map' K.subtype (Submodule.ker_subtype _)) _ hKz t
  obtain ⟨Qu, hQ_col⟩ := exists_gl_col_eq (hvSum_indep.comp eIdx.symm eIdx.symm.injective)
  have hNQ : N * Qu.val = Qu.val * stdSquareZeroMatrix k n s := by
    ext i j
    have hleft : (N * Qu.val) i j = T (v j) i := by
      have : (N * Qu.val).col j = N.mulVec (Qu.val.col j) := by
        ext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]
      have hi := congrFun this i; rw [hQ_col j] at hi; exact hi
    have hright : (Qu.val * stdSquareZeroMatrix k n s) i j =
        ∑ l : Fin n, v l i * stdSquareZeroMatrix k n s l j := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [show Qu.val i l = v l i from congrFun (hQ_col l) i]
    rw [hleft, hright]; obtain ⟨idx, rfl⟩ := eIdx.surjective j
    rcases idx with r | (r | t)
    · have hTv : T (v (eIdx (Sum.inl r))) = 0 := by
        simpa [v, vSum] using hrange_le_ker (bRange r).2
      rw [hTv, Pi.zero_apply]; symm; refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : ¬ (l.val % 2 = 0 ∧ (eIdx (Sum.inl r)).val = l.val + 1 ∧ l.val < 2 * s) := by
        dsimp [eIdx, jordanIndexEquiv]; omega
      simp [stdSquareZeroMatrix_apply, hne]
    · have hTv : T (v (eIdx (Sum.inr (Sum.inl r)))) = (bRange r : Fin n → k) := by
        simpa [v, vSum] using hw r
      rw [hTv]
      let l₀ : Fin n := eIdx (Sum.inl r)
      rw [Finset.sum_eq_single l₀]
      · have hl₀ : l₀.val % 2 = 0 ∧ (eIdx (Sum.inr (Sum.inl r))).val = l₀.val + 1 ∧
            l₀.val < 2 * s := by dsimp [l₀, eIdx, jordanIndexEquiv]; omega
        simp only [stdSquareZeroMatrix_apply, hl₀, and_self, ite_true, mul_one]
        simp [l₀, v, vSum]
      · intro l _ hne
        have hcond : ¬ (l.val % 2 = 0 ∧ (eIdx (Sum.inr (Sum.inl r))).val = l.val + 1 ∧
            l.val < 2 * s) := by
          intro hc; apply hne; ext; dsimp [l₀, eIdx, jordanIndexEquiv] at hc ⊢; omega
        simp [stdSquareZeroMatrix_apply, hcond]
      · intro hm; exact (hm (Finset.mem_univ l₀)).elim
    · have hTv : T (v (eIdx (Sum.inr (Sum.inr t)))) = 0 := by
        simpa [v, vSum] using hK_le_ker (bK t).2
      rw [hTv, Pi.zero_apply]; symm; refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : ¬ (l.val % 2 = 0 ∧ (eIdx (Sum.inr (Sum.inr t))).val = l.val + 1 ∧
          l.val < 2 * s) := by dsimp [eIdx, jordanIndexEquiv]; omega
      simp [stdSquareZeroMatrix_apply, hne]
  refine ⟨Qu⁻¹, ?_⟩
  calc (Qu⁻¹).val * N * (Qu⁻¹)⁻¹.val
      = ((Qu⁻¹).val * Qu.val) * stdSquareZeroMatrix k n s := by
          rw [inv_inv, Matrix.mul_assoc, hNQ, Matrix.mul_assoc]
    _ = stdSquareZeroMatrix k n s := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

/-- Over a field `k` of characteristic `2`, every involution `C` (`C ^ 2 = 1`) is conjugate under
`GL_n(k)` to `stdCharTwoInvolution k n (C - 1).rank`. -/
theorem exists_conj_stdCharTwoInvolution [CharP k 2] {n : ℕ}
    (C : Matrix (Fin n) (Fin n) k) (hC : C ^ 2 = 1) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) k,
      P.val * C * P⁻¹.val = stdCharTwoInvolution k n (C - 1).rank := by
  obtain ⟨P, hP⟩ := exists_conj_stdSquareZeroMatrix (C - 1) (sub_one_sq_eq_zero_of_sq_eq_one hC)
  refine ⟨P, ?_⟩
  calc P.val * C * P⁻¹.val
      = P.val * (1 + (C - 1)) * P⁻¹.val := by rw [add_sub_cancel]
    _ = P.val * 1 * P⁻¹.val + P.val * (C - 1) * P⁻¹.val := by rw [mul_add, add_mul]
    _ = 1 + stdSquareZeroMatrix k n (C - 1).rank := by
          rw [Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one, hP]

/-- The centralizer of `stdSquareZeroMatrix k n s` (with `2 * s ≤ n`) has dimension
`(n - s) ^ 2 + s ^ 2`. -/
theorem finrank_centralizerSubmodule_stdSquareZeroMatrix {n s : ℕ} (h2s : 2 * s ≤ n) :
    finrank k (centralizerSubmodule (stdSquareZeroMatrix k n s)) = (n - s) ^ 2 + s ^ 2 := by
  classical
  set e := jordanIndexEquiv h2s
  set J := stdSquareZeroMatrix k n s
  have hJe : ∀ a b, J (e a) (e b) =
      match a, b with
      | Sum.inl r, Sum.inr (Sum.inl r') => if r = r' then 1 else 0
      | _, _ => 0 := by
    rintro (r | (r | t)) (r' | (r' | t')) <;> simp only [J, e, jordanIndexEquiv,
      stdSquareZeroMatrix_apply, Equiv.coe_fn_mk]
    · rw [ite_eq_right_iff]; intro h; omega
    · by_cases h : r = r'
      · subst h
        have hc : (2 * r.val) % 2 = 0 ∧ 2 * r.val + 1 = 2 * r.val + 1 ∧ 2 * r.val < 2 * s :=
          ⟨by omega, rfl, by omega⟩
        simp [hc]
      · rw [ite_eq_right_iff.mpr fun hc ↦ (h (Fin.ext (by omega))).elim,
          ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    all_goals rw [ite_eq_right_iff]; intro h; omega
  have hJX : ∀ (X : Matrix (Fin n) (Fin n) k) a b, (J * X) (e a) (e b) =
      match a with
      | Sum.inl r => X (e (Sum.inr (Sum.inl r))) (e b)
      | _ => 0 := by
    intro X a b; rw [Matrix.mul_apply, ← e.sum_comp]
    rcases a with r | (r | t)
    · rw [Finset.sum_eq_single (Sum.inr (Sum.inl r))]
      · simp [hJe]
      · rintro (r' | (r' | t')) _ hne
        · simp [hJe]
        · simp [hJe, show r ≠ r' from fun h ↦ hne (h ▸ rfl)]
        · simp [hJe]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    all_goals exact Finset.sum_eq_zero fun x _ ↦ by simp [hJe]
  have hXJ : ∀ (X : Matrix (Fin n) (Fin n) k) a b, (X * J) (e a) (e b) =
      match b with
      | Sum.inr (Sum.inl r) => X (e a) (e (Sum.inl r))
      | _ => 0 := by
    intro X a b; rw [Matrix.mul_apply, ← e.sum_comp]
    rcases b with r | (r | t)
    · exact Finset.sum_eq_zero fun x _ ↦ by rcases x with _ | (_ | _) <;> simp [hJe]
    · rw [Finset.sum_eq_single (Sum.inl r)]
      · simp [hJe]
      · rintro (r' | (r' | t')) _ hne
        · simp [hJe, show r' ≠ r from fun h ↦ hne (h ▸ rfl)]
        · simp [hJe]
        · simp [hJe]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun x _ ↦ by rcases x with _ | (_ | _) <;> simp [hJe]
  let Param := Matrix (Fin s) (Fin s) k × Matrix (Fin s) (Fin s) k ×
    Matrix (Fin s) (Fin (n - 2 * s)) k × Matrix (Fin (n - 2 * s)) (Fin s) k ×
    Matrix (Fin (n - 2 * s)) (Fin (n - 2 * s)) k
  let mkMat : Param → Matrix (Fin n) (Fin n) k := fun ⟨A, B, C, D, E⟩ ↦
    Matrix.of fun i j ↦
      match e.symm i, e.symm j with
      | Sum.inl r, Sum.inl r' => A r r'
      | Sum.inl r, Sum.inr (Sum.inl r') => B r r'
      | Sum.inl r, Sum.inr (Sum.inr t') => C r t'
      | Sum.inr (Sum.inl r), Sum.inr (Sum.inl r') => A r r'
      | Sum.inr (Sum.inr t), Sum.inr (Sum.inl r') => D t r'
      | Sum.inr (Sum.inr t), Sum.inr (Sum.inr t') => E t t'
      | _, _ => 0
  let φ : centralizerSubmodule J ≃ₗ[k] Param :=
    { toFun := fun X ↦
        (Matrix.of fun r r' ↦ X.1 (e (Sum.inl r)) (e (Sum.inl r')),
         Matrix.of fun r r' ↦ X.1 (e (Sum.inl r)) (e (Sum.inr (Sum.inl r'))),
         Matrix.of fun r t' ↦ X.1 (e (Sum.inl r)) (e (Sum.inr (Sum.inr t'))),
         Matrix.of fun t r' ↦ X.1 (e (Sum.inr (Sum.inr t))) (e (Sum.inr (Sum.inl r'))),
         Matrix.of fun t t' ↦ X.1 (e (Sum.inr (Sum.inr t))) (e (Sum.inr (Sum.inr t'))))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦
        ⟨mkMat p, by
          rcases p with ⟨A, B, C, D, E⟩; rw [mem_centralizerSubmodule_iff]; ext i j
          obtain ⟨a, rfl⟩ := e.surjective i; obtain ⟨b, rfl⟩ := e.surjective j
          rw [hJX, hXJ]
          rcases a with r | (r | t) <;> rcases b with r' | (r' | t') <;> simp [mkMat]⟩
      left_inv := fun X ↦ by
        have hEq : ∀ a b, (J * X.1) (e a) (e b) = (X.1 * J) (e a) (e b) :=
          fun a b ↦ congrFun (congrFun X.2 (e a)) (e b)
        ext i j; obtain ⟨a, rfl⟩ := e.surjective i; obtain ⟨b, rfl⟩ := e.surjective j
        rcases a with r | (r | t) <;> rcases b with r' | (r' | t')
        · simp [mkMat]
        · simp [mkMat]
        · simp [mkMat]
        · simpa [hJX, hXJ, mkMat] using (hEq (Sum.inl r) (Sum.inl r')).symm
        · simpa [hJX, hXJ, mkMat] using (hEq (Sum.inl r) (Sum.inr (Sum.inl r'))).symm
        · simpa [hJX, hXJ, mkMat] using (hEq (Sum.inl r) (Sum.inr (Sum.inr t'))).symm
        · simpa [hJX, hXJ, mkMat] using hEq (Sum.inr (Sum.inr t)) (Sum.inr (Sum.inl r'))
        · simp [mkMat]
        · simp [mkMat]
      right_inv := fun ⟨A, B, C, D, E⟩ ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
          (ext i j; simp [mkMat]) }
  rw [φ.finrank_eq]
  simp only [Param, Module.finrank_prod, Module.finrank_matrix, Module.finrank_self,
    Fintype.card_fin, mul_one]
  zify [h2s, show s ≤ n by omega]; ring

/-- For any square-zero matrix `N : Matrix (Fin n) (Fin n) k` over a field `k`, the centralizer
submodule has dimension `(n - N.rank) ^ 2 + N.rank ^ 2`. -/
theorem finrank_centralizerSubmodule_eq_of_sq_eq_zero {n : ℕ}
    {N : Matrix (Fin n) (Fin n) k} (hN : N ^ 2 = 0) :
    finrank k (centralizerSubmodule N) = (n - N.rank) ^ 2 + N.rank ^ 2 := by
  obtain ⟨P, hP⟩ := exists_conj_stdSquareZeroMatrix N hN
  rw [← finrank_centralizerSubmodule_conj P N, hP,
    finrank_centralizerSubmodule_stdSquareZeroMatrix (two_mul_rank_le_of_sq_eq_zero hN)]

/-- Over a field `k` of characteristic `2`, the centralizer of an involution `C` (`C ^ 2 = 1`)
has dimension `(n - s) ^ 2 + s ^ 2` where `s = (C - 1).rank`. -/
theorem finrank_centralizerSubmodule_eq_of_sq_eq_one [CharP k 2] {n : ℕ}
    {C : Matrix (Fin n) (Fin n) k} (hC : C ^ 2 = 1) :
    finrank k (centralizerSubmodule C) = (n - (C - 1).rank) ^ 2 + (C - 1).rank ^ 2 := by
  rw [← centralizerSubmodule_sub_one C]
  exact finrank_centralizerSubmodule_eq_of_sq_eq_zero (sub_one_sq_eq_zero_of_sq_eq_one hC)

/-- Alternative form of the characteristic-`2` centralizer dimension:
`finrank k (centralizerSubmodule C) = n ^ 2 - 2 * s * (n - s)` where `s = (C - 1).rank`. -/
theorem finrank_centralizerSubmodule_eq_sub_of_sq_eq_one [CharP k 2] {n : ℕ}
    {C : Matrix (Fin n) (Fin n) k} (hC : C ^ 2 = 1) :
    finrank k (centralizerSubmodule C) = n ^ 2 - 2 * (C - 1).rank * (n - (C - 1).rank) := by
  have hs : 2 * (C - 1).rank ≤ n := two_mul_rank_sub_one_le_of_sq_eq_one hC
  rw [finrank_centralizerSubmodule_eq_of_sq_eq_one hC]
  set s := (C - 1).rank
  have hsn : s ≤ n := by omega
  have hle : 2 * s * (n - s) ≤ n ^ 2 := by zify [hsn]; nlinarith
  zify [hsn, hle]; ring

/-- For `2 * s ≤ n`, `2 * s * (n - s) ≤ n ^ 2 / 2` and the residual centralizer defect satisfies
`n ^ 2 / 2 - 2 * s * (n - s) = (n - 2 * s) ^ 2 / 2`. -/
theorem sq_div_two_sub_two_mul_rank_eq {n s : ℕ} (h2s : 2 * s ≤ n) :
    n ^ 2 / 2 - 2 * s * (n - s) = (n - 2 * s) ^ 2 / 2 := by
  have hsq : n ^ 2 = (n - 2 * s) ^ 2 + 4 * s * (n - s) := by
    zify [h2s, show s ≤ n by omega]; ring
  rw [hsq, show 4 * s * (n - s) = 2 * (2 * s * (n - s)) by ring,
    Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.add_sub_cancel]

end SquareZeroField

/-! ### Balanced characteristic-0 involution lifts -/

section BalancedLift

/-- The `2 × 2` involutive block `[[1, 1], [0, -1]]` lifting the size-`2` characteristic-`2`
Jordan involution block `[[1, 1], [0, 1]]`. -/
def involutionBlockH (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else -1

theorem involutionBlockH_def (R : Type*) [CommRing R] :
    involutionBlockH R =
      Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else -1 := by rfl

@[simp, grind =]
theorem involutionBlockH_apply (R : Type*) [CommRing R] (i j : Fin 2) :
    involutionBlockH R i j = if i = 0 then 1 else if j = 0 then 0 else -1 := by rfl

@[simp]
theorem involutionBlockH_sq (R : Type*) [CommRing R] : (involutionBlockH R) ^ 2 = 1 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, involutionBlockH_apply]

@[simp]
theorem trace_involutionBlockH (R : Type*) [CommRing R] :
    Matrix.trace (involutionBlockH R) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, involutionBlockH_apply]

@[simp]
theorem det_involutionBlockH (R : Type*) [CommRing R] :
    Matrix.det (involutionBlockH R) = -1 := by
  simp [Matrix.det_fin_two, involutionBlockH_apply]

/-- Modulo `2`, `involutionBlockH R` reduces to `stdCharTwoInvolution k 2 1`. -/
theorem map_involutionBlockH_charTwo {R k : Type*} [CommRing R] [CommRing k] [CharP k 2]
    (π : R →+* k) : (involutionBlockH R).map π = stdCharTwoInvolution k 2 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.map_apply, involutionBlockH_apply, stdCharTwoInvolution_apply,
      neg_one_eq_one_of_charTwo]

/-- Standard block-diagonal involution lift `H^{⊕ s} ⊕ I_{a - s} ⊕ (-I_{n - a - s})` of size
`n × n`, valid for `s ≤ a` and `a + s ≤ n`. -/
def stdLiftInvolution (R : Type*) [CommRing R] (n s a : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i.val < 2 * s then
      if i.val % 2 = 0 then if j = i ∨ j.val = i.val + 1 then 1 else 0
      else if j = i then -1 else 0
    else if i.val < a + s then if j = i then 1 else 0
    else if j = i then -1 else 0

theorem stdLiftInvolution_def (R : Type*) [CommRing R] (n s a : ℕ) :
    stdLiftInvolution R n s a =
      Matrix.of fun i j ↦
        if i.val < 2 * s then
          if i.val % 2 = 0 then if j = i ∨ j.val = i.val + 1 then 1 else 0
          else if j = i then -1 else 0
        else if i.val < a + s then if j = i then 1 else 0
        else if j = i then -1 else 0 := by rfl

@[simp, grind =]
theorem stdLiftInvolution_apply (R : Type*) [CommRing R] (n s a : ℕ) (i j : Fin n) :
    stdLiftInvolution R n s a i j =
      if i.val < 2 * s then
        if i.val % 2 = 0 then if j = i ∨ j.val = i.val + 1 then 1 else 0
        else if j = i then -1 else 0
      else if i.val < a + s then if j = i then 1 else 0
      else if j = i then -1 else 0 := by rfl

/-- Applying any ring homomorphism commutes with `stdLiftInvolution`. -/
@[simp]
theorem map_stdLiftInvolution {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n s a : ℕ) : (stdLiftInvolution R n s a).map f = stdLiftInvolution S n s a := by
  ext i j; simp only [Matrix.map_apply, stdLiftInvolution_apply]; split_ifs <;> simp

/-- For `2 * s ≤ n`, `stdLiftInvolution R n s a` is an involution over any commutative ring `R`.
-/
theorem stdLiftInvolution_sq (R : Type*) [CommRing R] {n s a : ℕ} (h2s : 2 * s ≤ n) :
    (stdLiftInvolution R n s a) ^ 2 = 1 := by
  rw [sq]; ext i j; simp only [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.val < 2 * s
  · by_cases hev : i.val % 2 = 0
    · let i1 : Fin n := ⟨i.val + 1, by omega⟩
      have hne_ii1 : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_ii1.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase i1,
          stdLiftInvolution R n s a i x * stdLiftInvolution R n s a x j = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
          have hx0 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hcond : ¬ (x = i ∨ x.val = i.val + 1) :=
            fun h ↦ h.elim hx0 (fun hv ↦ hx1 (Fin.ext hv))
          simp [stdLiftInvolution_apply, hi, hev, hcond]
      rw [hrest, add_zero]
      have hi1_lt : i1.val < 2 * s := by dsimp [i1]; omega
      have hi1_odd : ¬ i1.val % 2 = 0 := by dsimp [i1]; omega
      simp only [stdLiftInvolution_apply, hi, hev, hi1_lt, hi1_odd, ite_true, ite_false,
        true_or, one_mul]
      by_cases hji : j = i
      · subst hji; simp [hne_ii1]
      · by_cases hji1 : j = i1
        · subst hji1; simp [show i1.val = i.val + 1 from rfl, hne_ii1]
        · simp [hji, show j.val ≠ i.val + 1 from fun hv ↦ hji1 (Fin.ext hv), hji1, Ne.symm hji]
    · rw [Finset.sum_eq_single i]
      · by_cases hji : j = i <;> simp [stdLiftInvolution_apply, hi, hev, hji, Ne.symm]
      · intro l _ hli; simp [stdLiftInvolution_apply, hi, hev, hli]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
  · rw [Finset.sum_eq_single i]
    · by_cases ha : i.val < a + s <;> by_cases hji : j = i <;>
        simp [stdLiftInvolution_apply, hi, ha, hji, Ne.symm]
    · intro l _ hli; by_cases ha : i.val < a + s <;> simp [stdLiftInvolution_apply, hi, ha, hli]
    · intro hm; exact (hm (Finset.mem_univ i)).elim

/-- Modulo any characteristic-`2` ring homomorphism `π : R →+* k`, `stdLiftInvolution R n s a`
reduces to `stdCharTwoInvolution k n s`. -/
theorem map_stdLiftInvolution_charTwo {R k : Type*} [CommRing R] [CommRing k] [CharP k 2]
    (π : R →+* k) (n s a : ℕ) :
    (stdLiftInvolution R n s a).map π = stdCharTwoInvolution k n s := by
  have hneg1 : (-1 : k) = 1 := neg_one_eq_one_of_charTwo
  ext i j; rw [map_stdLiftInvolution, stdLiftInvolution_apply, stdCharTwoInvolution_apply]
  by_cases hi : i.val < 2 * s
  · by_cases hev : i.val % 2 = 0
    · by_cases hji : j = i
      · subst hji; simp [hi, hev]
      · by_cases hval : j.val = i.val + 1 <;> simp [hi, hev, hji, hval, Ne.symm hji]
    · by_cases hji : j = i <;> simp [hi, hev, hji, Ne.symm, hneg1]
  · by_cases ha : i.val < a + s <;> by_cases hji : j = i <;>
      simp [hi, ha, hji, Ne.symm, hneg1]

/-- Over a field `F` of characteristic `≠ 2`, the `+1`-eigenspace of `stdLiftInvolution F n s a`
has dimension `a` (for `s ≤ a` and `a + s ≤ n`). -/
theorem finrank_eigenspace_one_stdLiftInvolution {F : Type*} [Field F] [NeZero (2 : F)]
    {n s a : ℕ} (hsa : s ≤ a) (has : a + s ≤ n) :
    finrank F (Module.End.eigenspace (stdLiftInvolution F n s a).mulVecLin 1) = a := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  set M := stdLiftInvolution F n s a
  have hneg_coord (v : Fin n → F) (hv : M.mulVecLin v = v) (i : Fin n)
      (hM : (M.mulVec v) i = -v i) : v i = 0 := by
    have hvi := congrFun hv i; rw [Matrix.mulVecLin_apply, hM] at hvi
    exact (mul_eq_zero.mp (by linear_combination -hvi : (2 : F) * v i = 0)).resolve_left h2
  have hmem (v : Fin n → F) :
      v ∈ Module.End.eigenspace M.mulVecLin 1 ↔
        (∀ i : Fin n, i.val < 2 * s → i.val % 2 = 1 → v i = 0) ∧
        (∀ i : Fin n, a + s ≤ i.val → v i = 0) := by
    rw [Module.End.mem_eigenspace_iff, one_smul]
    refine ⟨fun hv ↦ ⟨fun i hi hodd ↦ hneg_coord v hv i ?_,
      fun i hi ↦ hneg_coord v hv i ?_⟩, ?_⟩
    · simp only [Matrix.mulVec, dotProduct, M]; rw [Finset.sum_eq_single i]
      · simp [stdLiftInvolution_apply, hi, show ¬ i.val % 2 = 0 by omega]
      · intro j _ hji; simp [stdLiftInvolution_apply, hi, show ¬ i.val % 2 = 0 by omega, hji]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    · simp only [Matrix.mulVec, dotProduct, M]; rw [Finset.sum_eq_single i]
      · simp [stdLiftInvolution_apply, show ¬ i.val < 2 * s by omega,
          show ¬ i.val < a + s by omega]
      · intro j _ hji; simp [stdLiftInvolution_apply, show ¬ i.val < 2 * s by omega,
          show ¬ i.val < a + s by omega, hji]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    · rintro ⟨hodd, htail⟩; ext i; rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      by_cases hi : i.val < 2 * s
      · by_cases hev : i.val % 2 = 0
        · let i1 : Fin n := ⟨i.val + 1, by omega⟩
          have hne : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
          have hrest : ∑ x ∈ (Finset.univ.erase i).erase i1, M i x * v x = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hx1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
              have hx0 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              have hcond : ¬ (x = i ∨ x.val = i.val + 1) :=
                fun h ↦ h.elim hx0 (fun hv ↦ hx1 (Fin.ext hv))
              simp [M, stdLiftInvolution_apply, hi, hev, hcond]
          rw [hrest, add_zero, hodd i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega),
            mul_zero, add_zero]
          simp [M, stdLiftInvolution_apply, hi, hev]
        · rw [Finset.sum_eq_single i]
          · simp [M, stdLiftInvolution_apply, hi, hev, hodd i hi (by omega)]
          · intro j _ hji; simp [M, stdLiftInvolution_apply, hi, hev, hji]
          · intro hm; exact (hm (Finset.mem_univ i)).elim
      · rw [Finset.sum_eq_single i]
        · by_cases ha : i.val < a + s
          · simp [M, stdLiftInvolution_apply, hi, ha]
          · simp [M, stdLiftInvolution_apply, hi, ha, htail i (by omega)]
        · intro j _ hji
          by_cases ha : i.val < a + s <;> simp [M, stdLiftInvolution_apply, hi, ha, hji]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
  classical
  let good : Finset (Fin n) := Finset.univ.filter fun i ↦
    (i.val < 2 * s ∧ i.val % 2 = 0) ∨ (2 * s ≤ i.val ∧ i.val < a + s)
  let e : Module.End.eigenspace M.mulVecLin 1 ≃ₗ[F] (good → F) :=
    { toFun := fun v i ↦ v.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨fun i ↦ if hi : i ∈ good then f ⟨i, hi⟩ else 0, (hmem _).mpr
          ⟨fun i hi hodd ↦ by simp [show i ∉ good by simp [good]; omega],
            fun i hi ↦ by simp [show i ∉ good by simp [good]; omega]⟩⟩
      left_inv := fun v ↦ by
        obtain ⟨hodd, htail⟩ := (hmem v.1).mp v.2
        ext i; by_cases hi : i ∈ good
        · simp [hi]
        · simp only [hi, dite_false]
          simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact if hlt : i.val < 2 * s then (hodd i hlt (by omega)).symm
            else (htail i (by omega)).symm
      right_inv := fun f ↦ by ext ⟨i, hi⟩; simp [hi] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  let g1 : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val < 2 * s ∧ i.val % 2 = 0
  let g2 : Finset (Fin n) := Finset.univ.filter fun i ↦ 2 * s ≤ i.val ∧ i.val < a + s
  have hgood_eq : good = g1 ∪ g2 := by ext i; simp [good, g1, g2]
  have hdisj : Disjoint g1 g2 := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [g1, g2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [hgood_eq, Finset.card_union_of_disjoint hdisj,
    card_fin_even_lt (by omega : 2 * s ≤ n), card_fin_Ico (by omega : 2 * s ≤ a + s) has]
  omega

/-- Over a field `F` of characteristic `≠ 2`, the `+1`- and `-1`-eigenspaces of an involution
`C : Matrix (Fin n) (Fin n) F` (`C ^ 2 = 1`) decompose `Fin n → F` as a direct sum, so their
dimensions sum to `n`. -/
theorem finrank_eigenspace_add_of_sq_eq_one {F : Type*} [Field F] [NeZero (2 : F)] {n : ℕ}
    {C : Matrix (Fin n) (Fin n) F} (hC : C ^ 2 = 1) :
    finrank F (Module.End.eigenspace C.mulVecLin 1) +
      finrank F (Module.End.eigenspace C.mulVecLin (-1)) = n := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  set E1 := Module.End.eigenspace C.mulVecLin 1
  set E2 := Module.End.eigenspace C.mulVecLin (-1)
  have hCsq (v : Fin n → F) : C.mulVecLin (C.mulVecLin v) = v := by
    simpa using LinearMap.congr_fun (by rw [← Matrix.mulVecLin_mul, ← sq, hC,
      Matrix.mulVecLin_one] : C.mulVecLin.comp C.mulVecLin = LinearMap.id) v
  have hdisj : Disjoint E1 E2 := Submodule.disjoint_def.mpr fun v hv1 hv2 ↦ by
    rw [Module.End.mem_eigenspace_iff, one_smul] at hv1
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hv2
    have h0 : (2 : F) • v = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp (hv1.symm.trans hv2)
    exact (smul_eq_zero.mp h0).resolve_left h2
  have hsup : E1 ⊔ E2 = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have hv1 : (2 : F)⁻¹ • (v + C.mulVecLin v) ∈ E1 := by
      rw [Module.End.mem_eigenspace_iff, one_smul, map_smul, map_add, hCsq v, add_comm]
    have hv2 : (2 : F)⁻¹ • (v - C.mulVecLin v) ∈ E2 := by
      rw [Module.End.mem_eigenspace_iff, neg_one_smul, map_smul, map_sub, hCsq v, ← smul_neg,
        neg_sub]
    have hv : v = (2 : F)⁻¹ • (v + C.mulVecLin v) + (2 : F)⁻¹ • (v - C.mulVecLin v) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [h2]; ring
    rw [hv]; exact Submodule.add_mem_sup hv1 hv2
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq E1 E2
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hdim
  exact hdim.symm

/-- Over a field `F` of characteristic `≠ 2`, the `-1`-eigenspace of `stdLiftInvolution F n s a`
has dimension `n - a` (for `s ≤ a` and `a + s ≤ n`). -/
theorem finrank_eigenspace_neg_one_stdLiftInvolution {F : Type*} [Field F] [NeZero (2 : F)]
    {n s a : ℕ} (hsa : s ≤ a) (has : a + s ≤ n) :
    finrank F (Module.End.eigenspace (stdLiftInvolution F n s a).mulVecLin (-1)) = n - a := by
  have hsum := finrank_eigenspace_add_of_sq_eq_one
    (stdLiftInvolution_sq F (n := n) (s := s) (a := a) (by omega))
  rw [finrank_eigenspace_one_stdLiftInvolution hsa has] at hsum; omega

/-- Conjugation by `P ∈ GL_n(F)` preserves the dimension of each eigenspace. -/
theorem finrank_eigenspace_conj {F : Type*} [Field F] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) F) (C : Matrix (Fin n) (Fin n) F) (μ : F) :
    finrank F (Module.End.eigenspace (P.val * C * P⁻¹.val).mulVecLin μ) =
      finrank F (Module.End.eigenspace C.mulVecLin μ) := by
  let e : Module.End.eigenspace C.mulVecLin μ ≃ₗ[F]
      Module.End.eigenspace (P.val * C * P⁻¹.val).mulVecLin μ :=
    { toFun := fun v ↦ ⟨P.val.mulVecLin v.1, Module.End.mem_eigenspace_iff.mpr <| by
        have hv := Module.End.mem_eigenspace_iff.mp v.2
        have h1 : (P.val * C * P⁻¹.val).mulVecLin (P.val.mulVecLin v.1) =
            P.val.mulVecLin (C.mulVecLin v.1) := by
          simp only [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, Matrix.mul_assoc,
            ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
        rw [h1, hv, map_smul]⟩
      invFun := fun w ↦ ⟨P⁻¹.val.mulVecLin w.1, Module.End.mem_eigenspace_iff.mpr <| by
        have hw := Module.End.mem_eigenspace_iff.mp w.2
        have h1 : C.mulVecLin (P⁻¹.val.mulVecLin w.1) =
            P⁻¹.val.mulVecLin ((P.val * C * P⁻¹.val).mulVecLin w.1) := by
          simp only [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, ← Matrix.mul_assoc,
            ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
        rw [h1, hw, map_smul]⟩
      map_add' := fun _ _ ↦ by ext; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun v ↦ Subtype.ext <| by
        simp only [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, Matrix.mulVecLin_one, LinearMap.id_apply]
      right_inv := fun w ↦ Subtype.ext <| by
        simp only [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, Matrix.mulVecLin_one, LinearMap.id_apply] }
  exact e.finrank_eq.symm

/-- Lifting an invertible matrix along a surjective homomorphism from a local ring onto a field:
any matrix over `R` whose image under `π : R →+* k` is invertible is already invertible in
`GL_n(R)`. -/
theorem gl_map_surjective_of_isLocalRing {R k : Type*} [CommRing R] [IsLocalRing R] [Field k]
    {n : ℕ} (π : R →+* k) (hπ : Function.Surjective π) :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := Fin n) π) := by
  intro P
  choose Qfun hQ using fun i j ↦ hπ (P.val i j)
  let Q : Matrix (Fin n) (Fin n) R := Matrix.of Qfun
  have hQmap : π.mapMatrix Q = P.val := by ext i j; exact hQ i j
  have hdet_ne : π Q.det ≠ 0 := by
    have hdet : π Q.det = P.val.det := by
      have := RingHom.map_det π Q
      rwa [hQmap] at this
    rw [hdet]
    exact ((Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit).ne_zero
  have hdet_unit : IsUnit Q.det := by
    by_contra hnu
    have hmem : Q.det ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hker : RingHom.ker π ≤ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top π)
    have hker_max : (RingHom.ker π).IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      exact (RingHom.quotientKerEquivOfSurjective hπ).toMulEquiv.isField (Field.toIsField k)
    have heq : RingHom.ker π = IsLocalRing.maximalIdeal R :=
      hker_max.eq_of_le (IsLocalRing.maximalIdeal.isMaximal R).ne_top hker
    rw [← heq, RingHom.mem_ker] at hmem
    exact hdet_ne hmem
  let Qu : Matrix.GeneralLinearGroup (Fin n) R :=
    ((Matrix.isUnit_iff_isUnit_det Q).mpr hdet_unit).unit
  refine ⟨Qu, ?_⟩
  ext i j
  have hQu : Qu.val = Q := ((Matrix.isUnit_iff_isUnit_det Q).mpr hdet_unit).unit_spec
  simpa [Matrix.GeneralLinearGroup.map, hQu, Q] using hQ i j

/-- **Balanced involution lift over a local ring**: given a local ring
`R` with a surjective ring homomorphism `π : R →+* k` onto a characteristic-`2` field `k`, every
involution `C : Matrix (Fin n) (Fin n) k` lifts to an involution `C̃ : Matrix (Fin n) (Fin n) R`
such that for any field `F` with `2 ≠ 0` and any ring homomorphism `ι : R →+* F`, the `+1`- and
`-1`-eigenspaces of `C̃.map ι` have dimensions `n / 2` and `(n + 1) / 2`. -/
theorem exists_balanced_involution_lift {R k : Type*} [CommRing R] [IsLocalRing R]
    [Field k] [CharP k 2] {n : ℕ} (π : R →+* k) (hπ : Function.Surjective π)
    (C : Matrix (Fin n) (Fin n) k) (hC : C ^ 2 = 1) :
    ∃ C_lift : Matrix (Fin n) (Fin n) R,
      C_lift ^ 2 = 1 ∧
      C_lift.map π = C ∧
      ∀ (F : Type*) [Field F] [NeZero (2 : F)] (ι : R →+* F),
        finrank F (Module.End.eigenspace (C_lift.map ι).mulVecLin 1) = n / 2 ∧
        finrank F (Module.End.eigenspace (C_lift.map ι).mulVecLin (-1)) = (n + 1) / 2 := by
  set s := (C - 1).rank
  have h2s : 2 * s ≤ n := two_mul_rank_sub_one_le_of_sq_eq_one hC
  have hsa : s ≤ n / 2 := by omega
  have has : n / 2 + s ≤ n := by omega
  obtain ⟨P, hP⟩ := exists_conj_stdCharTwoInvolution C hC
  obtain ⟨P_lift, hP_lift⟩ := gl_map_surjective_of_isLocalRing π hπ P
  let L : Matrix (Fin n) (Fin n) R := stdLiftInvolution R n s (n / 2)
  let C_lift : Matrix (Fin n) (Fin n) R := P_lift⁻¹.val * L * P_lift.val
  have hL_sq : L ^ 2 = 1 := stdLiftInvolution_sq R h2s
  refine ⟨C_lift, ?_, ?_, ?_⟩
  · rw [sq]
    calc C_lift * C_lift
        = P_lift⁻¹.val * L * (P_lift.val * P_lift⁻¹.val) * L * P_lift.val := by
            simp only [C_lift, Matrix.mul_assoc]
      _ = P_lift⁻¹.val * (L * L) * P_lift.val := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = P_lift⁻¹.val * 1 * P_lift.val := by rw [← sq, hL_sq]
      _ = 1 := by rw [Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  · have hP_val : P_lift.val.map π = P.val := by
      simpa [Matrix.GeneralLinearGroup.map] using congrArg Units.val hP_lift
    have hPinv_val : P_lift⁻¹.val.map π = P⁻¹.val := by
      simpa [Matrix.GeneralLinearGroup.map] using
        congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) k ↦ g⁻¹.val) hP_lift
    calc C_lift.map π
        = P_lift⁻¹.val.map π * L.map π * P_lift.val.map π := by simp [C_lift, Matrix.map_mul]
      _ = P⁻¹.val * stdCharTwoInvolution k n s * P.val := by
            rw [hPinv_val, hP_val, map_stdLiftInvolution_charTwo π n s (n / 2)]
      _ = P⁻¹.val * (P.val * C * P⁻¹.val) * P.val := by rw [hP]
      _ = (P⁻¹.val * P.val) * C * (P⁻¹.val * P.val) := by simp only [Matrix.mul_assoc]
      _ = C := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  · intro F _ _ ι
    let P_F : Matrix.GeneralLinearGroup (Fin n) F := Matrix.GeneralLinearGroup.map ι P_lift⁻¹
    have hC_F : C_lift.map ι = P_F.val * stdLiftInvolution F n s (n / 2) * P_F⁻¹.val := by
      simp [C_lift, P_F, L, Matrix.GeneralLinearGroup.map, Matrix.map_mul, map_stdLiftInvolution]
    rw [hC_F, finrank_eigenspace_conj P_F, finrank_eigenspace_conj P_F,
      finrank_eigenspace_one_stdLiftInvolution hsa has,
      finrank_eigenspace_neg_one_stdLiftInvolution hsa has]
    exact ⟨rfl, by omega⟩

/-- Specialization of `exists_balanced_involution_lift` to the Witt vector ring `WittVector 2 k`
over a perfect field `k` of characteristic `2`. -/
theorem exists_balanced_involution_lift_wittVector {k : Type*} [Field k] [CharP k 2]
    [PerfectRing k 2] {n : ℕ} (C : Matrix (Fin n) (Fin n) k) (hC : C ^ 2 = 1) :
    ∃ C_lift : Matrix (Fin n) (Fin n) (WittVector 2 k),
      C_lift ^ 2 = 1 ∧
      C_lift.map (WittVector.constantCoeff (p := 2) (R := k)) = C ∧
      ∀ (F : Type*) [Field F] [NeZero (2 : F)] (ι : WittVector 2 k →+* F),
        finrank F (Module.End.eigenspace (C_lift.map ι).mulVecLin 1) = n / 2 ∧
        finrank F (Module.End.eigenspace (C_lift.map ι).mulVecLin (-1)) = (n + 1) / 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact exists_balanced_involution_lift (WittVector.constantCoeff (p := 2) (R := k))
    (WittVector.constantCoeff_surjective 2) C hC

end BalancedLift

/-! ### Rank semicontinuity and involution lift reduction inequalities -/

section RankSemicontinuity

/-- Every matrix `A : Matrix (Fin m) (Fin n) k` over a field `k` of rank `r` contains an
invertible `r × r` submatrix (i.e. a nonzero `r × r` minor). -/
theorem exists_submatrix_det_ne_zero_of_rank {k : Type*} [Field k] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) k) :
    ∃ (rows : Fin A.rank → Fin m) (cols : Fin A.rank → Fin n),
      (A.submatrix rows cols).det ≠ 0 := by
  classical
  have hcol_sel {p q : ℕ} (M : Matrix (Fin p) (Fin q) k) :
      ∃ sel : Fin M.rank → Fin q, LinearIndependent k (M.submatrix id sel).col := by
    obtain ⟨sC, hsC_sub, hsC_span, hsC_ind⟩ := exists_linearIndependent k (Set.range M.col)
    have : Fintype sC := Set.Finite.fintype ((Set.finite_range M.col).subset hsC_sub)
    have hcard : Fintype.card sC = M.rank := by
      have hsp : Submodule.span k (Set.range ((↑) : sC → Fin p → k)) =
          Submodule.span k (Set.range M.col) := by simpa [Subtype.range_coe] using hsC_span
      exact (Module.finrank_eq_card_basis
        ((Basis.span hsC_ind).map (LinearEquiv.ofEq _ _ hsp))).symm.trans
        M.rank_eq_finrank_span_cols.symm
    choose idxOf hidxOf using fun c : sC ↦ hsC_sub c.2
    let eC : Fin M.rank ≃ sC := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨fun t ↦ idxOf (eC t), ?_⟩
    have hcol : (M.submatrix id fun t ↦ idxOf (eC t)).col = fun t ↦ (eC t : Fin p → k) := by
      ext t i; exact congrFun (hidxOf (eC t)) i
    rw [hcol]; exact hsC_ind.comp eC eC.injective
  obtain ⟨cols, hB_ind⟩ := hcol_sel A
  let B : Matrix (Fin m) (Fin A.rank) k := A.submatrix id cols
  have hBt_rank : Bᵀ.rank = A.rank := by
    rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card hB_ind, Fintype.card_fin]
  obtain ⟨rows', hR_ind⟩ := hcol_sel Bᵀ
  let rows : Fin A.rank → Fin m := rows' ∘ finCongr hBt_rank.symm
  refine ⟨rows, cols, ?_⟩
  have hM_rows : LinearIndependent k (A.submatrix rows cols).row := by
    have hrow_eq : (A.submatrix rows cols).row =
        (Bᵀ.submatrix id rows').col ∘ finCongr hBt_rank.symm := by ext t j; rfl
    rw [hrow_eq]; exact hR_ind.comp _ (finCongr hBt_rank.symm).injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hM_rows)).ne_zero

/-- **Lower semicontinuity of matrix rank under specialization**: for any matrix `M` over an
integral domain `O` with fraction field `F` and any ring homomorphism `π : O →+* k` into a field
`k`, `Matrix.rank (M.map π) ≤ Matrix.rank (M.map (algebraMap O F))`. -/
theorem rank_map_le_rank_algebraMap {O F k : Type*} [CommRing O] [IsDomain O]
    [Field F] [Algebra O F] [IsFractionRing O F] [Field k]
    {m n : ℕ} (π : O →+* k) (M : Matrix (Fin m) (Fin n) O) :
    (M.map π).rank ≤ (M.map (algebraMap O F)).rank := by
  obtain ⟨rows, cols, hdet_k⟩ := exists_submatrix_det_ne_zero_of_rank (M.map π)
  have hdet_O : (M.submatrix rows cols).det ≠ 0 := fun h0 ↦ hdet_k <| by
    rw [show (M.map π).submatrix rows cols = π.mapMatrix (M.submatrix rows cols) from rfl,
      ← RingHom.map_det, h0, map_zero]
  have hdet_F : ((M.map (algebraMap O F)).submatrix rows cols).det ≠ 0 := by
    rw [show (M.map (algebraMap O F)).submatrix rows cols =
      (algebraMap O F).mapMatrix (M.submatrix rows cols) from rfl, ← RingHom.map_det]
    exact fun h0 ↦ hdet_O (IsFractionRing.injective O F (by simpa using h0))
  calc (M.map π).rank
      = Fintype.card (Fin (M.map π).rank) := (Fintype.card_fin _).symm
    _ = ((M.map (algebraMap O F)).submatrix rows cols).rank :=
        (Matrix.rank_of_det_ne_zero hdet_F).symm
    _ ≤ (M.map (algebraMap O F)).rank :=
        Matrix.rank_submatrix_le (M.map (algebraMap O F)) rows cols

/-- Over a field `F` with `2 ≠ 0`, an involution `C` (`C ^ 2 = 1`) satisfies
`rank (C - 1) = finrank F (eigenspace C (-1))` and `rank (C + 1) = finrank F (eigenspace C 1)`. -/
theorem rank_sub_one_and_add_one_of_sq_eq_one {F : Type*} [Field F] [NeZero (2 : F)] {n : ℕ}
    {C : Matrix (Fin n) (Fin n) F} (hC : C ^ 2 = 1) :
    (C - 1).rank = finrank F (Module.End.eigenspace C.mulVecLin (-1)) ∧
    (C + 1).rank = finrank F (Module.End.eigenspace C.mulVecLin 1) := by
  have hsum := finrank_eigenspace_add_of_sq_eq_one hC
  have hker_sub : LinearMap.ker (C - 1).mulVecLin = Module.End.eigenspace C.mulVecLin 1 := by
    ext v; rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff, one_smul]
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hker_add : LinearMap.ker (C + 1).mulVecLin = Module.End.eigenspace C.mulVecLin (-1) := by
    ext v; rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff, neg_one_smul]
    simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.one_mulVec,
      add_eq_zero_iff_eq_neg]
  have hdim_sub := (C - 1).mulVecLin.finrank_range_add_finrank_ker
  have hdim_add := (C + 1).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hker_sub] at hdim_sub
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hker_add] at hdim_add
  rw [Matrix.rank, Matrix.rank]
  omega

/-- Over a field `F` with `2 ≠ 0`, any involution `C : Matrix (Fin n) (Fin n) F` (`C ^ 2 = 1`)
with `+1`-eigenspace dimension `a` and `a + b = n` is `GL_n(F)`-conjugate to the block-diagonal
signature matrix `reindex (finSumFinEquiv.trans (finCongr hab)) ... (fromBlocks 1 0 0 (-1))`. -/
theorem exists_gl_conj_reindex_fromBlocks_one_neg_one {F : Type*} [Field F] [NeZero (2 : F)]
    {n a b : ℕ} {C : Matrix (Fin n) (Fin n) F} (hC : C ^ 2 = 1)
    (ha : finrank F (Module.End.eigenspace C.mulVecLin 1) = a) (hab : a + b = n) :
    ∃ Q : Matrix.GeneralLinearGroup (Fin n) F,
      Q.val * C * Q⁻¹.val =
        Matrix.reindex (finSumFinEquiv.trans (finCongr hab))
          (finSumFinEquiv.trans (finCongr hab))
          (Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) F) 0 0 (-1)) := by
  classical
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have hb : finrank F (Module.End.eigenspace C.mulVecLin (-1)) = b := by
    have hsum := finrank_eigenspace_add_of_sq_eq_one hC; omega
  set E1 := Module.End.eigenspace C.mulVecLin 1
  set E2 := Module.End.eigenspace C.mulVecLin (-1)
  have hdisj : Disjoint E1 E2 := Submodule.disjoint_def.mpr fun v hv1 hv2 ↦ by
    rw [Module.End.mem_eigenspace_iff, one_smul] at hv1
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hv2
    have h0 : (2 : F) • v = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp (hv1.symm.trans hv2)
    exact (smul_eq_zero.mp h0).resolve_left h2
  let b1 : Basis (Fin a) F E1 := (Module.finBasis F E1).reindex (finCongr ha)
  let b2 : Basis (Fin b) F E2 := (Module.finBasis F E2).reindex (finCongr hb)
  let eIdx : Fin a ⊕ Fin b ≃ Fin n := finSumFinEquiv.trans (finCongr hab)
  let vSum : Fin a ⊕ Fin b → (Fin n → F)
    | Sum.inl r => (b1 r : Fin n → F)
    | Sum.inr t => (b2 t : Fin n → F)
  have hvSum_indep : LinearIndependent F vSum := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fintype.sum_sum_type] at hc
    have hm1 : (∑ r : Fin a, c (Sum.inl r) • (b1 r : Fin n → F)) ∈ E1 :=
      Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (b1 r).2
    have hm2 : (∑ t : Fin b, c (Sum.inr t) • (b2 t : Fin n → F)) ∈ E2 :=
      Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (b2 t).2
    have h1z : ∑ r : Fin a, c (Sum.inl r) • (b1 r : Fin n → F) = 0 :=
      Submodule.disjoint_def.mp hdisj _ hm1
        (eq_neg_of_add_eq_zero_left hc ▸ Submodule.neg_mem _ hm2)
    have h2z : ∑ t : Fin b, c (Sum.inr t) • (b2 t : Fin n → F) = 0 := by
      rwa [h1z, zero_add] at hc
    rintro (r | t)
    · exact Fintype.linearIndependent_iff.mp
        (b1.linearIndependent.map' E1.subtype (Submodule.ker_subtype _)) _ h1z r
    · exact Fintype.linearIndependent_iff.mp
        (b2.linearIndependent.map' E2.subtype (Submodule.ker_subtype _)) _ h2z t
  obtain ⟨Qu, hQ_col⟩ := exists_gl_col_eq (hvSum_indep.comp eIdx.symm eIdx.symm.injective)
  let D0 : Matrix (Fin n) (Fin n) F :=
    Matrix.reindex eIdx eIdx (Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) F) 0 0 (-1))
  have hCQ : C * Qu.val = Qu.val * D0 := by
    ext i j
    have hleft : (C * Qu.val) i j = C.mulVec (vSum (eIdx.symm j)) i := by
      have hcol : (C * Qu.val).col j = C.mulVec (Qu.val.col j) := by
        ext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]
      have hi := congrFun hcol i; rw [hQ_col j] at hi; exact hi
    obtain ⟨idx, rfl⟩ := eIdx.surjective j
    rw [hleft, Equiv.symm_apply_apply]
    rcases idx with r | t
    · have hvj : C.mulVec (vSum (Sum.inl r)) = vSum (Sum.inl r) := by
        have hm := (b1 r).2; rw [Module.End.mem_eigenspace_iff, one_smul] at hm; exact hm
      have hright : (Qu.val * D0) i (eIdx (Sum.inl r)) = vSum (Sum.inl r) i := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (eIdx (Sum.inl r))]
        · simpa [D0, Matrix.col_apply] using congrFun (hQ_col (eIdx (Sum.inl r))) i
        · intro l _ hne; obtain ⟨idx', rfl⟩ := eIdx.surjective l
          rcases idx' with r' | t'
          · simp [D0, show r' ≠ r from fun h ↦ hne (h ▸ rfl)]
          · simp [D0]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hvj, hright]
    · have hvj : C.mulVec (vSum (Sum.inr t)) = -vSum (Sum.inr t) := by
        have hm := (b2 t).2; rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hm; exact hm
      have hright : (Qu.val * D0) i (eIdx (Sum.inr t)) = -vSum (Sum.inr t) i := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (eIdx (Sum.inr t))]
        · simpa [D0, Matrix.col_apply] using
            congrArg Neg.neg (congrFun (hQ_col (eIdx (Sum.inr t))) i)
        · intro l _ hne; obtain ⟨idx', rfl⟩ := eIdx.surjective l
          rcases idx' with r' | t'
          · simp [D0]
          · simp [D0, show t' ≠ t from fun h ↦ hne (h ▸ rfl)]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hvj, Pi.neg_apply, hright]
  refine ⟨Qu⁻¹, ?_⟩
  calc Qu⁻¹.val * C * (Qu⁻¹)⁻¹.val = (Qu⁻¹.val * Qu.val) * D0 := by
        rw [inv_inv, Matrix.mul_assoc, hCQ, Matrix.mul_assoc]
    _ = D0 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

/-- Over a field `F` with `2 ≠ 0`, the centralizer of an involution `C` (`C ^ 2 = 1`) has
dimension `a ^ 2 + b ^ 2`, where `a` and `b` are the `+1`- and `-1`-eigenspace dimensions. -/
theorem finrank_centralizerSubmodule_eq_of_sq_eq_one_ne_charTwo {F : Type*} [Field F]
    [NeZero (2 : F)] {n : ℕ} {C : Matrix (Fin n) (Fin n) F} (hC : C ^ 2 = 1) :
    finrank F (centralizerSubmodule C) =
      (finrank F (Module.End.eigenspace C.mulVecLin 1)) ^ 2 +
        (finrank F (Module.End.eigenspace C.mulVecLin (-1))) ^ 2 := by
  classical
  set a := finrank F (Module.End.eigenspace C.mulVecLin 1)
  set b := finrank F (Module.End.eigenspace C.mulVecLin (-1))
  have hab : a + b = n := finrank_eigenspace_add_of_sq_eq_one hC
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  let eIdx : Fin a ⊕ Fin b ≃ Fin n := finSumFinEquiv.trans (finCongr hab)
  obtain ⟨Q, hQ⟩ := exists_gl_conj_reindex_fromBlocks_one_neg_one hC rfl hab
  let d : Fin n → F := fun i ↦ match eIdx.symm i with | Sum.inl _ => 1 | Sum.inr _ => -1
  have hD_eq : Matrix.reindex eIdx eIdx
      (Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) F) 0 0 (-1)) = Matrix.diagonal d := by
    ext i j; obtain ⟨p, rfl⟩ := eIdx.surjective i; obtain ⟨q, rfl⟩ := eIdx.surjective j
    rcases p with r | t <;> rcases q with r' | t'
    · simp [d, Matrix.diagonal_apply, Matrix.one_apply]
    · simp [d]
    · simp [d]
    · by_cases ht : t = t'
      · subst ht; simp [d]
      · simp [d, ht]
  rw [← finrank_centralizerSubmodule_conj Q C, hQ, hD_eq]
  let mkBlk : Matrix (Fin a) (Fin a) F × Matrix (Fin b) (Fin b) F → Matrix (Fin n) (Fin n) F :=
    fun ⟨A, B⟩ ↦ Matrix.of fun i j ↦
      match eIdx.symm i, eIdx.symm j with
      | Sum.inl r, Sum.inl r' => A r r'
      | Sum.inr t, Sum.inr t' => B t t'
      | _, _ => 0
  let φ : centralizerSubmodule (Matrix.diagonal d) ≃ₗ[F]
      (Matrix (Fin a) (Fin a) F × Matrix (Fin b) (Fin b) F) :=
    { toFun := fun X ↦
        (Matrix.of fun r r' ↦ X.1 (eIdx (Sum.inl r)) (eIdx (Sum.inl r')),
         Matrix.of fun t t' ↦ X.1 (eIdx (Sum.inr t)) (eIdx (Sum.inr t')))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨A, B⟩ ↦
        ⟨mkBlk (A, B), by
          rw [mem_centralizerSubmodule_iff]; ext i j
          rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
          obtain ⟨p, rfl⟩ := eIdx.surjective i; obtain ⟨q, rfl⟩ := eIdx.surjective j
          rcases p with _ | _ <;> rcases q with _ | _ <;> simp [d, mkBlk]⟩
      left_inv := fun X ↦ by
        ext i j; obtain ⟨p, rfl⟩ := eIdx.surjective i; obtain ⟨q, rfl⟩ := eIdx.surjective j
        have hij : d (eIdx p) * X.1 (eIdx p) (eIdx q) = X.1 (eIdx p) (eIdx q) * d (eIdx q) := by
          simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using
            congrFun (congrFun X.2 (eIdx p)) (eIdx q)
        rcases p with r | t <;> rcases q with r' | t'
        · simp [mkBlk]
        · simp only [d, Equiv.symm_apply_apply, one_mul, mul_neg, mul_one] at hij
          have h0 := (mul_eq_zero.mp (by linear_combination hij : (2 : F) * _ = 0)).resolve_left h2
          simp [mkBlk, h0]
        · simp only [d, Equiv.symm_apply_apply, neg_mul, one_mul, mul_one] at hij
          have h0 := (mul_eq_zero.mp (by linear_combination -hij : (2 : F) * _ = 0)).resolve_left h2
          simp [mkBlk, h0]
        · simp [mkBlk]
      right_inv := fun ⟨A, B⟩ ↦
        Prod.ext (by ext i j; simp [mkBlk]) (by ext i j; simp [mkBlk]) }
  rw [φ.finrank_eq, Module.finrank_prod, Module.finrank_matrix, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, Fintype.card_fin, mul_one, mul_one, sq, sq]

/-- **Rank reduction inequality**: for an involution `C̃` over an integral
domain `O` with fraction field `F` (`2 ≠ 0` in `F`) and reduction `π : O →+* k` into a
characteristic-`2` field `k`, the residual rank `s = (C̃.map π - 1).rank` satisfies
`s ≤ min a b`, where `a` and `b` are the `+1`- and `-1`-eigenspace dimensions over `F`. -/
theorem rank_sub_one_le_min_eigenspace_finrank {O F k : Type*} [CommRing O] [IsDomain O]
    [Field F] [Algebra O F] [IsFractionRing O F] [NeZero (2 : F)]
    [Field k] [CharP k 2] {n : ℕ} (π : O →+* k)
    {C_lift : Matrix (Fin n) (Fin n) O} (hC : C_lift ^ 2 = 1) :
    ((C_lift.map π) - 1).rank ≤
      min (finrank F (Module.End.eigenspace (C_lift.map (algebraMap O F)).mulVecLin 1))
        (finrank F (Module.End.eigenspace (C_lift.map (algebraMap O F)).mulVecLin (-1))) := by
  have hCF_sq : (C_lift.map (algebraMap O F)) ^ 2 = 1 := by
    rw [sq, ← Matrix.map_mul, ← sq, hC,
      Matrix.map_one (algebraMap O F) (map_zero _) (map_one _)]
  obtain ⟨hrank_sub, hrank_add⟩ := rank_sub_one_and_add_one_of_sq_eq_one hCF_sq
  have hsub_map_k : (C_lift - 1).map π = C_lift.map π - 1 := by
    simp [Matrix.map_sub, Matrix.map_one]
  have hadd_map_k : (C_lift + 1).map π = C_lift.map π - 1 := by
    ext i j; by_cases hij : i = j <;>
      simp [Matrix.map_apply, sub_eq_add_neg, hij, neg_one_eq_one_of_charTwo]
  have hsub_map_F : (C_lift - 1).map (algebraMap O F) = C_lift.map (algebraMap O F) - 1 := by
    simp [Matrix.map_sub, Matrix.map_one]
  have hadd_map_F : (C_lift + 1).map (algebraMap O F) = C_lift.map (algebraMap O F) + 1 := by
    simp [Matrix.map_add, Matrix.map_one]
  refine le_min ?_ ?_
  · calc ((C_lift.map π) - 1).rank
        = ((C_lift + 1).map π).rank := by rw [hadd_map_k]
      _ ≤ ((C_lift + 1).map (algebraMap O F)).rank := rank_map_le_rank_algebraMap π (C_lift + 1)
      _ = finrank F (Module.End.eigenspace (C_lift.map (algebraMap O F)).mulVecLin 1) := by
          rw [hadd_map_F, hrank_add]
  · calc ((C_lift.map π) - 1).rank
        = ((C_lift - 1).map π).rank := by rw [hsub_map_k]
      _ ≤ ((C_lift - 1).map (algebraMap O F)).rank := rank_map_le_rank_algebraMap π (C_lift - 1)
      _ = finrank F (Module.End.eigenspace (C_lift.map (algebraMap O F)).mulVecLin (-1)) := by
          rw [hsub_map_F, hrank_sub]

/-- Integer version of the centralizer dimension defect identity. -/
theorem finrank_centralizerSubmodule_sub_eq_int {O F k : Type*} [CommRing O] [IsDomain O]
    [Field F] [Algebra O F] [IsFractionRing O F] [NeZero (2 : F)]
    [Field k] [CharP k 2] {n : ℕ} (π : O →+* k)
    {C_lift : Matrix (Fin n) (Fin n) O} (hC : C_lift ^ 2 = 1) :
    (finrank k (centralizerSubmodule (C_lift.map π)) : ℤ) -
        (finrank F (centralizerSubmodule (C_lift.map (algebraMap O F))) : ℤ) =
      2 * ((finrank F (Module.End.eigenspace (C_lift.map (algebraMap O F)).mulVecLin 1) : ℤ) -
            ((C_lift.map π) - 1).rank) *
          ((finrank F (Module.End.eigenspace (C_lift.map (algebraMap O F)).mulVecLin (-1)) : ℤ) -
            ((C_lift.map π) - 1).rank) := by
  have hCk_sq : (C_lift.map π) ^ 2 = 1 := by
    rw [sq, ← Matrix.map_mul, ← sq, hC, Matrix.map_one π (map_zero _) (map_one _)]
  have hCF_sq : (C_lift.map (algebraMap O F)) ^ 2 = 1 := by
    rw [sq, ← Matrix.map_mul, ← sq, hC,
      Matrix.map_one (algebraMap O F) (map_zero _) (map_one _)]
  have hab := finrank_eigenspace_add_of_sq_eq_one hCF_sq
  have hs_le := rank_sub_one_le_min_eigenspace_finrank (F := F) π hC
  rw [finrank_centralizerSubmodule_eq_of_sq_eq_one hCk_sq,
    finrank_centralizerSubmodule_eq_of_sq_eq_one_ne_charTwo hCF_sq]
  set a := finrank F (Module.End.eigenspace (C_lift.map (algebraMap O F)).mulVecLin 1)
  set b := finrank F (Module.End.eigenspace (C_lift.map (algebraMap O F)).mulVecLin (-1))
  set s := ((C_lift.map π) - 1).rank
  have hsn : s ≤ n := by have := le_trans hs_le (min_le_left a b); omega
  have habZ : (a : ℤ) + b = n := by exact_mod_cast hab
  have hns : ((n - s : ℕ) : ℤ) = (n : ℤ) - s := Nat.cast_sub hsn
  push_cast [hns]
  nlinarith

/-- **Centralizer dimension defect**: for an involution
`C̃` over an integral domain `O` with fraction field `F` (`2 ≠ 0` in `F`) and reduction
`π : O →+* k` into a characteristic-`2` field `k`,
`dim_k Z(C) - dim_F Z(C_F) = 2 * (a - s) * (b - s)`. -/
theorem finrank_centralizerSubmodule_sub_eq {O F k : Type*} [CommRing O] [IsDomain O]
    [Field F] [Algebra O F] [IsFractionRing O F] [NeZero (2 : F)]
    [Field k] [CharP k 2] {n : ℕ} (π : O →+* k)
    {C_lift : Matrix (Fin n) (Fin n) O} (hC : C_lift ^ 2 = 1) :
    finrank k (centralizerSubmodule (C_lift.map π)) -
        finrank F (centralizerSubmodule (C_lift.map (algebraMap O F))) =
      2 * (finrank F (Module.End.eigenspace (C_lift.map (algebraMap O F)).mulVecLin 1) -
            ((C_lift.map π) - 1).rank) *
          (finrank F (Module.End.eigenspace (C_lift.map (algebraMap O F)).mulVecLin (-1)) -
            ((C_lift.map π) - 1).rank) := by
  have hZ := finrank_centralizerSubmodule_sub_eq_int (F := F) π hC
  have hs_le := rank_sub_one_le_min_eigenspace_finrank (F := F) π hC
  set a := finrank F (Module.End.eigenspace (C_lift.map (algebraMap O F)).mulVecLin 1)
  set b := finrank F (Module.End.eigenspace (C_lift.map (algebraMap O F)).mulVecLin (-1))
  set s := ((C_lift.map π) - 1).rank
  have hsa : s ≤ a := le_trans hs_le (min_le_left a b)
  have hsb : s ≤ b := le_trans hs_le (min_le_right a b)
  have hnonneg : (0 : ℤ) ≤ 2 * ((a : ℤ) - s) * ((b : ℤ) - s) := by
    have ha0 : (0 : ℤ) ≤ (a : ℤ) - s := by omega
    have hb0 : (0 : ℤ) ≤ (b : ℤ) - s := by omega
    positivity
  have hle : finrank F (centralizerSubmodule (C_lift.map (algebraMap O F))) ≤
      finrank k (centralizerSubmodule (C_lift.map π)) := by omega
  zify [hle, hsa, hsb]
  exact hZ

/-- **Imbalance defect identity**: for `a + b = n`,
`n ^ 2 / 2 - 2 * a * b = (Int.natAbs ((a : ℤ) - b)) ^ 2 / 2`. -/
theorem sq_div_two_sub_two_mul_eq_sq_div_two {n a b : ℕ} (hab : a + b = n) :
    n ^ 2 / 2 - 2 * a * b = (Int.natAbs ((a : ℤ) - b)) ^ 2 / 2 := by
  have hsq : n ^ 2 = (Int.natAbs ((a : ℤ) - b)) ^ 2 + 4 * a * b := by
    have hZ : ((n ^ 2 : ℕ) : ℤ) =
        (((Int.natAbs ((a : ℤ) - b)) ^ 2 + 4 * a * b : ℕ) : ℤ) := by
      have habZ : (a : ℤ) + b = n := by exact_mod_cast hab
      have hsq_abs : ((Int.natAbs ((a : ℤ) - b) : ℤ)) ^ 2 = ((a : ℤ) - b) ^ 2 :=
        Int.natAbs_sq _
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, hsq_abs]; push_cast; nlinarith
    exact_mod_cast hZ
  rw [hsq, show 4 * a * b = 2 * (2 * a * b) by ring,
    Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.add_sub_cancel]

end RankSemicontinuity

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Over `ZMod 2`, the `2 × 2` identity matrix is an involution with `s = 0` and centralizer
dimension `4`, whereas `stdCharTwoInvolution (ZMod 2) 2 1` is an involution with `s = 1` and
centralizer dimension `2`. -/
theorem witness_charTwo_involution_rank_two :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ 2 = 1 ∧
      finrank (ZMod 2) (centralizerSubmodule (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 4 ∧
      (stdCharTwoInvolution (ZMod 2) 2 1) ^ 2 = 1 ∧
      finrank (ZMod 2) (centralizerSubmodule (stdCharTwoInvolution (ZMod 2) 2 1)) = 2 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ 2 = 1 := one_pow 2
  have h1_dim :
      finrank (ZMod 2) (centralizerSubmodule (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 4 := by
    rw [finrank_centralizerSubmodule_eq_of_sq_eq_one h1, sub_self, Matrix.rank_zero]; norm_num
  have h2 : (stdCharTwoInvolution (ZMod 2) 2 1) ^ 2 = 1 := stdCharTwoInvolution_sq (ZMod 2) 2 1
  have h2_dim :
      finrank (ZMod 2) (centralizerSubmodule (stdCharTwoInvolution (ZMod 2) 2 1)) = 2 := by
    rw [stdCharTwoInvolution, centralizerSubmodule_one_add,
      finrank_centralizerSubmodule_stdSquareZeroMatrix (by omega : 2 * 1 ≤ 2)]; norm_num
  exact ⟨h1, h1_dim, h2, h2_dim⟩

/-- Over `ZMod 2`, `stdCharTwoInvolution (ZMod 2) 3 1` is a `3 × 3` involution with `s = 1` and
centralizer dimension `5`, while the balanced lift `stdLiftInvolution ℚ 3 1 1` over `ℚ` has
`+1`-eigenspace of dimension `1`, `-1`-eigenspace of dimension `2`, and centralizer dimension `5`.
-/
theorem witness_charTwo_involution_rank_three :
    finrank (ZMod 2) (centralizerSubmodule (stdCharTwoInvolution (ZMod 2) 3 1)) = 5 ∧
      finrank ℚ (Module.End.eigenspace (stdLiftInvolution ℚ 3 1 1).mulVecLin 1) = 1 ∧
      finrank ℚ (Module.End.eigenspace (stdLiftInvolution ℚ 3 1 1).mulVecLin (-1)) = 2 ∧
      finrank ℚ (centralizerSubmodule (stdLiftInvolution ℚ 3 1 1)) = 5 := by
  have hdim2 :
      finrank (ZMod 2) (centralizerSubmodule (stdCharTwoInvolution (ZMod 2) 3 1)) = 5 := by
    rw [stdCharTwoInvolution, centralizerSubmodule_one_add,
      finrank_centralizerSubmodule_stdSquareZeroMatrix (by omega : 2 * 1 ≤ 3)]; norm_num
  have ha : finrank ℚ (Module.End.eigenspace (stdLiftInvolution ℚ 3 1 1).mulVecLin 1) = 1 :=
    finrank_eigenspace_one_stdLiftInvolution (by omega) (by omega)
  have hb : finrank ℚ (Module.End.eigenspace (stdLiftInvolution ℚ 3 1 1).mulVecLin (-1)) = 2 :=
    finrank_eigenspace_neg_one_stdLiftInvolution (by omega) (by omega)
  have hdimQ : finrank ℚ (centralizerSubmodule (stdLiftInvolution ℚ 3 1 1)) = 5 := by
    rw [finrank_centralizerSubmodule_eq_of_sq_eq_one_ne_charTwo
      (stdLiftInvolution_sq ℚ (n := 3) (s := 1) (a := 1) (by omega)), ha, hb]; norm_num
  exact ⟨hdim2, ha, hb, hdimQ⟩

/-- Strict rank drop witness: the `2 × 2` diagonal involution `diag(1, -1)` over `ℤ` has
`+1`- and `-1`-eigenspace dimensions `1, 1` over `ℚ`, reduces mod `2` to `I_2` (`s = 0`), and
exhibits centralizer dimension jump `4 - 2 = 2`. -/
theorem witness_strict_rank_drop_int :
    let C_int : Matrix (Fin 2) (Fin 2) ℤ := stdLiftInvolution ℤ 2 0 1
    C_int ^ 2 = 1 ∧
      ((C_int.map (Int.castRingHom (ZMod 2))) - 1).rank = 0 ∧
      finrank ℚ (Module.End.eigenspace (C_int.map (algebraMap ℤ ℚ)).mulVecLin 1) = 1 ∧
      finrank ℚ (Module.End.eigenspace (C_int.map (algebraMap ℤ ℚ)).mulVecLin (-1)) = 1 ∧
      finrank (ZMod 2) (centralizerSubmodule (C_int.map (Int.castRingHom (ZMod 2)))) -
        finrank ℚ (centralizerSubmodule (C_int.map (algebraMap ℤ ℚ))) = 2 := by
  intro C_int
  have hsq : C_int ^ 2 = 1 := stdLiftInvolution_sq ℤ (n := 2) (s := 0) (a := 1) (by omega)
  have hmod : C_int.map (Int.castRingHom (ZMod 2)) = 1 := by
    rw [map_stdLiftInvolution_charTwo, stdCharTwoInvolution]
    ext i j; simp [stdSquareZeroMatrix_apply]
  have hs0 : ((C_int.map (Int.castRingHom (ZMod 2))) - 1).rank = 0 := by
    rw [hmod, sub_self, Matrix.rank_zero]
  have ha :
      finrank ℚ (Module.End.eigenspace (C_int.map (algebraMap ℤ ℚ)).mulVecLin 1) = 1 := by
    rw [show C_int.map (algebraMap ℤ ℚ) = stdLiftInvolution ℚ 2 0 1 from
      map_stdLiftInvolution _ 2 0 1]
    exact finrank_eigenspace_one_stdLiftInvolution (by omega) (by omega)
  have hb :
      finrank ℚ (Module.End.eigenspace (C_int.map (algebraMap ℤ ℚ)).mulVecLin (-1)) = 1 := by
    rw [show C_int.map (algebraMap ℤ ℚ) = stdLiftInvolution ℚ 2 0 1 from
      map_stdLiftInvolution _ 2 0 1]
    exact finrank_eigenspace_neg_one_stdLiftInvolution (by omega) (by omega)
  have hdiff := finrank_centralizerSubmodule_sub_eq (F := ℚ) (Int.castRingHom (ZMod 2)) hsq
  rw [ha, hb, hs0] at hdiff
  exact ⟨hsq, hs0, ha, hb, by simpa using hdiff⟩

end Witnesses

end GaloisDeformation
