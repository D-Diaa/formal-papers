/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Four-Column Grassmann–Plücker Relations and Cofactor Derivative Identities

Determinantal identities over commutative rings and smooth matrix paths:

1. **Four-column Grassmann–Plücker identity (`Matrix.pluckerAugment`, `Matrix.det_plucker_four`)**:
   `|M, a, b| * |M, c, d| - |M, a, c| * |M, b, d| + |M, a, d| * |M, b, c| = 0` for `n ≥ 2` over any
   commutative unital ring `R`, proved via a `2n × 2n` block determinant over `MvPolynomial`.
2. **Row-sum and column-sum cofactor derivative identities (`Matrix.cofactorEntry`)**:
   Equating row-wise and column-wise `iteratedDeriv` determinant expansions via cofactors.

## Main declarations

* `Matrix.pluckerAugment`, `Matrix.pluckerAugment_def`, `Matrix.pluckerAugment_apply`,
  `Matrix.det_pluckerAugment_swap`, `Matrix.det_pluckerAugment_self`,
  `Matrix.det_plucker_four_succ`, `Matrix.det_plucker_four`.
* `Matrix.cofactorEntry`, `Matrix.cofactorEntry_def`, `Matrix.cofactorEntry_transpose`,
  `Matrix.sum_det_updateRow_eq_sum_det_updateCol`, `Matrix.sum_det_updateRow_eq_sum_cofactor`,
  `Matrix.sum_det_updateCol_eq_sum_cofactor`, `Matrix.sum_det_updateRow_iteratedDeriv`,
  `Matrix.sum_det_updateCol_iteratedDeriv`, `Matrix.sum_det_updateRow_iteratedDeriv_eq_updateCol`.
-/

@[expose] public section

noncomputable section

namespace Matrix

open Equiv

/-- Augment an `n × (n - 2)` matrix `M` (`2 ≤ n`) by appending two columns `u, v : Fin n → R`. -/
def pluckerAugment {R : Type*} (n : ℕ) (M : Matrix (Fin n) (Fin (n - 2)) R)
    (u v : Fin n → R) (hn : 2 ≤ n := by omega) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ Fin.append (fun k ↦ M i k) ![u i, v i] ((finCongr (by omega)).symm j)

/-- Definitional formula for `Matrix.pluckerAugment`. -/
theorem pluckerAugment_def {R : Type*} (n : ℕ) (M : Matrix (Fin n) (Fin (n - 2)) R)
    (u v : Fin n → R) (hn : 2 ≤ n := by omega) :
    pluckerAugment n M u v hn = Matrix.of fun i j ↦
      Fin.append (fun k ↦ M i k) ![u i, v i] ((finCongr (by omega)).symm j) := rfl

/-- Entrywise evaluation of `Matrix.pluckerAugment`. -/
@[simp, grind =]
theorem pluckerAugment_apply {R : Type*} (n : ℕ) (M : Matrix (Fin n) (Fin (n - 2)) R)
    (u v : Fin n → R) (hn : 2 ≤ n := by omega) (i j : Fin n) :
    pluckerAugment n M u v hn i j =
      Fin.append (fun k ↦ M i k) ![u i, v i] ((finCongr (by omega)).symm j) := rfl

private lemma pluckerAugment_succ_eq {R : Type*} (n : ℕ) (M : Matrix (Fin (n + 2)) (Fin n) R)
    (u v : Fin (n + 2) → R) (i : Fin (n + 2)) (x : Fin n ⊕ Fin 2) :
    pluckerAugment (n + 2) M u v (by omega) i (finSumFinEquiv x) =
      Sum.elim (fun j ↦ M i j) ![u i, v i] x := by
  rw [pluckerAugment_apply (hn := by omega)]; rcases x with j | k
  · have h : (finCongr (by omega : (n + 2) - 2 + 2 = n + 2)).symm
        (finSumFinEquiv (Sum.inl j)) = Fin.castAdd 2 j := rfl
    rw [h, Fin.append_left]; rfl
  · have h : (finCongr (by omega : (n + 2) - 2 + 2 = n + 2)).symm
        (finSumFinEquiv (Sum.inr k)) = Fin.natAdd ((n + 2) - 2) k := rfl
    rw [h, Fin.append_right]; rfl

/-- Swapping the two appended columns of `Matrix.pluckerAugment` negates the determinant. -/
theorem det_pluckerAugment_swap {R : Type*} [CommRing R] (n : ℕ)
    (M : Matrix (Fin n) (Fin (n - 2)) R) (u v : Fin n → R) (hn : 2 ≤ n := by omega) :
    (pluckerAugment n M u v hn).det = -(pluckerAugment n M v u hn).det := by
  let j₁ : Fin n := ⟨n - 2, by omega⟩; let j₂ : Fin n := ⟨n - 1, by omega⟩
  have hj : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
  have hsub : pluckerAugment n M u v hn =
      (pluckerAugment n M v u hn).submatrix id (Equiv.swap j₁ j₂) := by
    ext i j; have hjlt := j.isLt; simp only [submatrix_apply, id_eq, pluckerAugment_apply]
    have h0 : ((finCongr (by omega : n - 2 + 2 = n)).symm j₁) = Fin.natAdd (n - 2) 0 := Fin.ext rfl
    have h1 : ((finCongr (by omega : n - 2 + 2 = n)).symm j₂) = Fin.natAdd (n - 2) 1 :=
      Fin.ext (by dsimp [j₂]; omega)
    by_cases hj1 : j = j₁
    · subst hj1; rw [Equiv.swap_apply_left, h0, h1]; simp
    · by_cases hj2 : j = j₂
      · subst hj2; rw [Equiv.swap_apply_right, h0, h1]; simp
      · have hjm : j.val < n - 2 := by
          have : j.val ≠ n - 2 := fun h ↦ hj1 (Fin.ext h)
          have : j.val ≠ n - 1 := fun h ↦ hj2 (Fin.ext h); omega
        have hcast : ((finCongr (by omega : n - 2 + 2 = n)).symm j) =
            Fin.castAdd 2 ⟨j.val, hjm⟩ := Fin.ext rfl
        rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2, hcast, Fin.append_left, Fin.append_left]
  rw [hsub, Matrix.det_permute', Equiv.Perm.sign_swap hj]; simp

/-- Appending two identical columns to `Matrix.pluckerAugment` yields determinant zero. -/
theorem det_pluckerAugment_self {R : Type*} [CommRing R] (n : ℕ)
    (M : Matrix (Fin n) (Fin (n - 2)) R) (u : Fin n → R) (hn : 2 ≤ n := by omega) :
    (pluckerAugment n M u u hn).det = 0 := by
  let j₁ : Fin n := ⟨n - 2, by omega⟩; let j₂ : Fin n := ⟨n - 1, by omega⟩
  have hj : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
  refine Matrix.det_zero_of_column_eq hj fun i ↦ ?_
  have h0 : ((finCongr (by omega : n - 2 + 2 = n)).symm j₁) = Fin.natAdd (n - 2) 0 := Fin.ext rfl
  have h1 : ((finCongr (by omega : n - 2 + 2 = n)).symm j₂) = Fin.natAdd (n - 2) 1 :=
    Fin.ext (by dsimp [j₂]; omega)
  simp only [pluckerAugment_apply, h0, h1, Fin.append_right]; rfl

section PluckerBlockProof

private def pluckerColEquiv (n : ℕ) : Fin (n + 2) ⊕ Fin (n + 2) ≃ (Fin n ⊕ Fin n) ⊕ Fin 4 :=
  (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans
    ((Equiv.sumSumSumComm (Fin n) (Fin 2) (Fin n) (Fin 2)).trans
      ((Equiv.refl (Fin n ⊕ Fin n)).sumCongr finSumFinEquiv))

private lemma pluckerColEquiv_symm_inl_inl {n : ℕ} (j : Fin n) :
    (pluckerColEquiv n).symm (Sum.inl (Sum.inl j)) = Sum.inl (finSumFinEquiv (Sum.inl j)) :=
  (pluckerColEquiv n).symm_apply_eq.mpr (by simp [pluckerColEquiv])

private lemma pluckerColEquiv_symm_inl_inr {n : ℕ} (j : Fin n) :
    (pluckerColEquiv n).symm (Sum.inl (Sum.inr j)) = Sum.inr (finSumFinEquiv (Sum.inl j)) :=
  (pluckerColEquiv n).symm_apply_eq.mpr (by simp [pluckerColEquiv])

private lemma pluckerColEquiv_symm_inr_castAdd {n : ℕ} (k : Fin 2) :
    (pluckerColEquiv n).symm (Sum.inr (Fin.castAdd 2 k)) = Sum.inl (finSumFinEquiv (Sum.inr k)) :=
  (pluckerColEquiv n).symm_apply_eq.mpr (by simp [pluckerColEquiv]; rfl)

private lemma pluckerColEquiv_symm_inr_natAdd {n : ℕ} (k : Fin 2) :
    (pluckerColEquiv n).symm (Sum.inr (Fin.natAdd 2 k)) = Sum.inr (finSumFinEquiv (Sum.inr k)) := by
  rw [(pluckerColEquiv n).symm_apply_eq]
  simp only [pluckerColEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.symm_apply_apply, Equiv.sumSumSumComm_apply, Equiv.coe_refl]
  exact congrArg Sum.inr (Fin.ext rfl)

private def pluckerRawMatrix {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin n) R) (v : Fin 4 → Fin (n + 2) → R) :
    Matrix (Fin (n + 2) ⊕ Fin (n + 2)) ((Fin n ⊕ Fin n) ⊕ Fin 4) R
  | Sum.inl i, Sum.inl (Sum.inl j) => M i j | Sum.inl _, Sum.inl (Sum.inr _) => 0
  | Sum.inl i, Sum.inr m => v m i | Sum.inr _, Sum.inl (Sum.inl _) => 0
  | Sum.inr i, Sum.inl (Sum.inr j) => M i j | Sum.inr i, Sum.inr m => v m i

private def pluckerReducedRaw {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin n) R) (v : Fin 4 → Fin (n + 2) → R) :
    Matrix (Fin (n + 2) ⊕ Fin (n + 2)) ((Fin n ⊕ Fin n) ⊕ Fin 4) R
  | Sum.inl i, Sum.inl (Sum.inl j) => M i j | Sum.inl i, Sum.inl (Sum.inr j) => M i j
  | Sum.inl i, Sum.inr m => v m i | Sum.inr i, Sum.inl (Sum.inl j) => -M i j
  | Sum.inr _, Sum.inl (Sum.inr _) => 0 | Sum.inr _, Sum.inr _ => 0

private lemma det_pluckerBlock_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin n) R) (v : Fin 4 → Fin (n + 2) → R) :
    ((pluckerRawMatrix M v).submatrix (Equiv.refl _) (pluckerColEquiv n)).det = 0 := by
  let C := pluckerColEquiv n; let P := (pluckerRawMatrix M v).submatrix (Equiv.refl _) C
  let Q := (pluckerReducedRaw M v).submatrix (Equiv.refl _) C
  let L : Matrix (Fin (n + 2) ⊕ Fin (n + 2)) (Fin (n + 2) ⊕ Fin (n + 2)) R :=
    Matrix.fromBlocks 1 0 (-1) 1
  let U₀ : Matrix ((Fin n ⊕ Fin n) ⊕ Fin 4) ((Fin n ⊕ Fin n) ⊕ Fin 4) R :=
    Matrix.fromBlocks (Matrix.fromBlocks 1 1 0 1) 0 0 1
  let U := U₀.submatrix C C
  have hL : L.det = 1 := by simp [L]
  have hU : U.det = 1 := by rw [Matrix.det_submatrix_equiv_self C U₀]; simp [U₀]
  have hQ : (L * P) * U = Q := by
    ext r c; rw [Matrix.mul_apply, ← Equiv.sum_comp C.symm]
    have hLP : ∀ r' x, (L * P) r' x = match r' with
        | Sum.inl i => P (Sum.inl i) x | Sum.inr i => P (Sum.inr i) x - P (Sum.inl i) x := by
      rintro (i | i) x <;> simp [L, Matrix.mul_apply, Matrix.one_apply, sub_eq_neg_add]
    have hCc : ∀ y₀, U (C.symm y₀) c = U₀ y₀ (C c) := fun y₀ ↦ by simp [U]
    simp_rw [hCc]; rcases hc : C c with (j | j) | m
    · have hcol : ∀ y₀, U₀ y₀ (Sum.inl (Sum.inl j)) =
          if y₀ = Sum.inl (Sum.inl j) then 1 else 0 := by
        rintro ((y | y) | y) <;> simp [U₀, Matrix.one_apply, eq_comm]
      simp_rw [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hLP]; rcases r with i | i <;> simp [P, Q, hc, pluckerRawMatrix, pluckerReducedRaw]
    · have hcol : ∀ y₀, U₀ y₀ (Sum.inl (Sum.inr j)) =
          (if y₀ = Sum.inl (Sum.inl j) then 1 else 0) +
            (if y₀ = Sum.inl (Sum.inr j) then 1 else 0) := by
        rintro ((y | y) | y) <;> simp [U₀, Matrix.one_apply, eq_comm]
      simp_rw [hcol, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hLP, hLP]; rcases r with i | i <;> simp [P, Q, hc, pluckerRawMatrix, pluckerReducedRaw]
    · have hcol : ∀ y₀, U₀ y₀ (Sum.inr m) = if y₀ = Sum.inr m then 1 else 0 := by
        rintro ((y | y) | y) <;> simp [U₀, Matrix.one_apply, eq_comm]
      simp_rw [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hLP]; rcases r with i | i <;> simp [P, Q, hc, pluckerRawMatrix, pluckerReducedRaw]
  have hdetPQ : P.det = Q.det := by
    rw [← hQ, Matrix.det_mul, Matrix.det_mul, hL, hU, one_mul, mul_one]
  change P.det = 0; rw [hdetPQ, Matrix.det_apply']; refine Finset.sum_eq_zero fun σ _ ↦ ?_
  let S := Finset.univ.image fun i : Fin (n + 2) ↦ σ.symm (Sum.inr i)
  let T := Finset.univ.image fun j : Fin n ↦ C.symm (Sum.inl (Sum.inl j))
  have hScard : S.card = n + 2 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Sum.inr.inj (σ.symm.injective h))]; simp
  have hTcard : T.card ≤ n := (Finset.card_image_le).trans (by simp)
  obtain ⟨c, hcS, hcT⟩ := Finset.not_subset.mp fun hsub ↦ by
    have hle : S.card ≤ T.card := Finset.card_le_card hsub
    rw [hScard] at hle; exact absurd (hle.trans hTcard) (by omega)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hcS
  have hzero : Q (σ c) c = 0 := by
    have hσc : σ c = Sum.inr i := by rw [← hi, σ.apply_symm_apply]
    simp only [Q, submatrix_apply, hσc]; rcases hC : C c with (j | j) | m
    · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by rw [← hC, C.symm_apply_apply]⟩)
        hcT
    · rfl
    · rfl
  rw [Finset.prod_eq_zero (f := fun x ↦ Q (σ x) x) (Finset.mem_univ c) hzero, mul_zero]

private def shufflesFin4 : Finset (Perm (Fin 4)) :=
  Finset.univ.filter fun τ : Perm (Fin 4) ↦ τ 0 < τ 1 ∧ τ 2 < τ 3

private lemma sum_shufflesFin4 {R : Type*} [CommRing R] (ω : Fin 4 → Fin 4 → R) :
    ∑ τ ∈ shufflesFin4, (Equiv.Perm.sign τ : R) * (ω (τ 0) (τ 1) * ω (τ 2) (τ 3)) =
      ω 0 1 * ω 2 3 + ω 2 3 * ω 0 1 - ω 0 2 * ω 1 3 - ω 1 3 * ω 0 2 +
        ω 0 3 * ω 1 2 + ω 1 2 * ω 0 3 := by
  let τ₀₁ : Perm (Fin 4) := 1; let τ₂₃ : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let τ₀₂ : Perm (Fin 4) := Equiv.swap 1 2
  let τ₁₃ : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2
  let τ₀₃ : Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 2
  let τ₁₂ : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hS : shufflesFin4 = {τ₀₁, τ₂₃, τ₀₂, τ₁₃, τ₀₃, τ₁₂} := by decide
  have hdisj : τ₀₁ ∉ ({τ₂₃, τ₀₂, τ₁₃, τ₀₃, τ₁₂} : Finset (Perm (Fin 4))) ∧
      τ₂₃ ∉ ({τ₀₂, τ₁₃, τ₀₃, τ₁₂} : Finset (Perm (Fin 4))) ∧
      τ₀₂ ∉ ({τ₁₃, τ₀₃, τ₁₂} : Finset (Perm (Fin 4))) ∧
      τ₁₃ ∉ ({τ₀₃, τ₁₂} : Finset (Perm (Fin 4))) ∧
      τ₀₃ ∉ ({τ₁₂} : Finset (Perm (Fin 4))) := by decide
  have hs : Equiv.Perm.sign τ₀₁ = 1 ∧ Equiv.Perm.sign τ₂₃ = 1 ∧ Equiv.Perm.sign τ₀₂ = -1 ∧
      Equiv.Perm.sign τ₁₃ = -1 ∧ Equiv.Perm.sign τ₀₃ = 1 ∧ Equiv.Perm.sign τ₁₂ = 1 := by decide
  have hv : (τ₀₁ 0, τ₀₁ 1, τ₀₁ 2, τ₀₁ 3) = (0, 1, 2, 3) ∧
      (τ₂₃ 0, τ₂₃ 1, τ₂₃ 2, τ₂₃ 3) = (2, 3, 0, 1) ∧
      (τ₀₂ 0, τ₀₂ 1, τ₀₂ 2, τ₀₂ 3) = (0, 2, 1, 3) ∧
      (τ₁₃ 0, τ₁₃ 1, τ₁₃ 2, τ₁₃ 3) = (1, 3, 0, 2) ∧
      (τ₀₃ 0, τ₀₃ 1, τ₀₃ 2, τ₀₃ 3) = (0, 3, 1, 2) ∧
      (τ₁₂ 0, τ₁₂ 1, τ₁₂ 2, τ₁₂ 3) = (1, 2, 0, 3) := by decide
  rw [hS, Finset.sum_insert hdisj.1, Finset.sum_insert hdisj.2.1, Finset.sum_insert hdisj.2.2.1,
    Finset.sum_insert hdisj.2.2.2.1, Finset.sum_insert hdisj.2.2.2.2, Finset.sum_singleton]
  rcases hs with ⟨s1, s2, s3, s4, s5, s6⟩; rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
  simp only [Prod.mk.injEq] at h1 h2 h3 h4 h5 h6
  rw [s1, s2, s3, s4, s5, s6, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
    h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2,
    h5.1, h5.2.1, h5.2.2.1, h5.2.2.2, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2]
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul]; ring

private def pluckerPhi (n : ℕ) :
    Perm (Fin 4) × Perm (Fin (n + 2)) × Perm (Fin (n + 2)) → Perm (Fin (n + 2) ⊕ Fin (n + 2))
  | (τ, σ₁, σ₂) => (σ₁.sumCongr σ₂) *
      ((pluckerColEquiv n).symm.permCongr ((1 : Perm (Fin n ⊕ Fin n)).sumCongr τ⁻¹))

private lemma pluckerPhi_apply (n : ℕ) (τ : Perm (Fin 4)) (σ₁ σ₂ : Perm (Fin (n + 2)))
    (c : Fin (n + 2) ⊕ Fin (n + 2)) :
    pluckerPhi n (τ, σ₁, σ₂) c = match pluckerColEquiv n c with
      | Sum.inl (Sum.inl j) => Sum.inl (σ₁ (finSumFinEquiv (Sum.inl j)))
      | Sum.inl (Sum.inr j) => Sum.inr (σ₂ (finSumFinEquiv (Sum.inl j)))
      | Sum.inr m => match (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm (τ⁻¹ m) with
        | Sum.inl k => Sum.inl (σ₁ (finSumFinEquiv (Sum.inr k)))
        | Sum.inr k => Sum.inr (σ₂ (finSumFinEquiv (Sum.inr k))) := by
  let C := pluckerColEquiv n
  change ((σ₁.sumCongr σ₂) (C.symm (((1 : Perm (Fin n ⊕ Fin n)).sumCongr τ⁻¹) (C c)))) = _
  rcases C c with (j | j) | m
  · simp [C, pluckerColEquiv_symm_inl_inl]
  · simp [C, pluckerColEquiv_symm_inl_inr]
  · simp only [Perm.sumCongr_apply, Sum.map_inr]
    obtain ⟨k | k, hk⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).surjective (τ⁻¹ m)
    · have hcast : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inl k) = Fin.castAdd 2 k := rfl
      rw [← hk, hcast, pluckerColEquiv_symm_inr_castAdd, ← hcast,
        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm_apply_apply]; rfl
    · have hcast : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inr k) = Fin.natAdd 2 k := rfl
      rw [← hk, hcast, pluckerColEquiv_symm_inr_natAdd, ← hcast,
        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm_apply_apply]; rfl

private lemma pluckerPhi_isLeft_iff (n : ℕ) (τ : Perm (Fin 4)) (σ₁ σ₂ : Perm (Fin (n + 2)))
    (m : Fin 4) :
    (pluckerPhi n (τ, σ₁, σ₂) ((pluckerColEquiv n).symm (Sum.inr m))).isLeft ↔
      m = τ 0 ∨ m = τ 1 := by
  rw [pluckerPhi_apply, (pluckerColEquiv n).apply_symm_apply]; dsimp only
  obtain ⟨k | k, hk⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).surjective (τ⁻¹ m)
  · have hm : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm (τ⁻¹ m) = Sum.inl k :=
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm_apply_eq.mpr hk.symm
    have h2 : m = τ ((finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inl k)) :=
      (τ.symm_apply_eq).mp hk.symm
    rw [hm]; fin_cases k
    · change m = τ 0 at h2; simp [h2]
    · change m = τ 1 at h2; simp [h2]
  · have hm : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm (τ⁻¹ m) = Sum.inr k :=
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm_apply_eq.mpr hk.symm
    have h2 : m = τ ((finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inr k)) :=
      (τ.symm_apply_eq).mp hk.symm
    rw [hm]; simp only [Sum.isLeft_inr, Bool.false_eq_true, false_iff, not_or]; fin_cases k
    · change m = τ 2 at h2; exact ⟨fun h ↦ absurd (τ.injective (h2.symm.trans h)) (by decide),
        fun h ↦ absurd (τ.injective (h2.symm.trans h)) (by decide)⟩
    · change m = τ 3 at h2; exact ⟨fun h ↦ absurd (τ.injective (h2.symm.trans h)) (by decide),
        fun h ↦ absurd (τ.injective (h2.symm.trans h)) (by decide)⟩

private def permOfSumBlocks {α β : Type*} [Fintype α] [Fintype β]
    (ψ : Perm (α ⊕ β)) (hL : ∀ a, (ψ (Sum.inl a)).isLeft) (hR : ∀ b, (ψ (Sum.inr b)).isRight) :
    { p : Perm α × Perm β // ψ = p.1.sumCongr p.2 } := by
  let f₁ : α → α := fun a ↦ Sum.elim id (fun _ ↦ a) (ψ (Sum.inl a))
  have hf₁ : ∀ a, Sum.inl (f₁ a) = ψ (Sum.inl a) := fun a ↦ by
    rcases h : ψ (Sum.inl a) with y | y
    · simp [f₁, h]
    · have := hL a; simp [h] at this
  let σ₁ := Equiv.ofBijective f₁ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun a₁ a₂ h ↦ Sum.inl.inj (ψ.injective (by rw [← hf₁, ← hf₁, h])), rfl⟩)
  let f₂ : β → β := fun b ↦ Sum.elim (fun _ ↦ b) id (ψ (Sum.inr b))
  have hf₂ : ∀ b, Sum.inr (f₂ b) = ψ (Sum.inr b) := fun b ↦ by
    rcases h : ψ (Sum.inr b) with y | y
    · have := hR b; simp [h] at this
    · simp [f₂, h]
  let σ₂ := Equiv.ofBijective f₂ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun b₁ b₂ h ↦ Sum.inr.inj (ψ.injective (by rw [← hf₂, ← hf₂, h])), rfl⟩)
  refine ⟨(σ₁, σ₂), ?_⟩; ext (a | b) <;> [exact (hf₁ a).symm; exact (hf₂ b).symm]

private lemma prod_pluckerAugment_succ {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin n) R) (u₀ u₁ : Fin (n + 2) → R) (σ : Perm (Fin (n + 2))) :
    (∏ r : Fin (n + 2), (pluckerAugment (n + 2) M u₀ u₁) (σ r) r) =
      (∏ j : Fin n, M (σ (finSumFinEquiv (Sum.inl j))) j) *
        (u₀ (σ (finSumFinEquiv (Sum.inr 0))) * u₁ (σ (finSumFinEquiv (Sum.inr 1)))) := by
  rw [Fintype.prod_equiv finSumFinEquiv.symm _ (fun x ↦ pluckerAugment (n + 2) M u₀ u₁ (by omega)
    (σ (finSumFinEquiv x)) (finSumFinEquiv x)) (fun r ↦ by simp), Fintype.prod_sum_type]
  simp_rw [pluckerAugment_succ_eq]; simp [Fin.prod_univ_two]

private lemma det_pluckerBlock_eq_two_mul {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin n) R) (v : Fin 4 → Fin (n + 2) → R) :
    ((pluckerRawMatrix M v).submatrix (Equiv.refl _) (pluckerColEquiv n)).det =
      2 * ((pluckerAugment (n + 2) M (v 0) (v 1)).det *
          (pluckerAugment (n + 2) M (v 2) (v 3)).det -
        (pluckerAugment (n + 2) M (v 0) (v 2)).det *
          (pluckerAugment (n + 2) M (v 1) (v 3)).det +
        (pluckerAugment (n + 2) M (v 0) (v 3)).det *
          (pluckerAugment (n + 2) M (v 1) (v 2)).det) := by
  classical
  let C := pluckerColEquiv n; let P := (pluckerRawMatrix M v).submatrix (Equiv.refl _) C
  let Good : Perm (Fin (n + 2) ⊕ Fin (n + 2)) → Prop := fun σ ↦
    (∀ j : Fin n, (σ (C.symm (Sum.inl (Sum.inl j)))).isLeft) ∧
      (∀ j : Fin n, (σ (C.symm (Sum.inl (Sum.inr j)))).isRight)
  have hfilter : P.det = ∑ σ ∈ Finset.univ.filter Good,
      (Equiv.Perm.sign σ : R) * ∏ c, P (σ c) c := by
    rw [Matrix.det_apply']; refine (Finset.sum_filter_of_ne fun σ _ hne ↦ ?_).symm
    by_contra hnot; rcases not_and_or.mp hnot with h | h
    · obtain ⟨j, hj⟩ := not_forall.mp h; let c := C.symm (Sum.inl (Sum.inl j))
      cases hσc : σ c with
      | inl i => simp [c, hσc] at hj
      | inr i => exact hne (by rw [Finset.prod_eq_zero (f := fun x ↦ P (σ x) x)
          (Finset.mem_univ c) (by simp [P, c, hσc, pluckerRawMatrix]), mul_zero])
    · obtain ⟨j, hj⟩ := not_forall.mp h; let c := C.symm (Sum.inl (Sum.inr j))
      cases hσc : σ c with
      | inr i => simp [c, hσc] at hj
      | inl i => exact hne (by rw [Finset.prod_eq_zero (f := fun x ↦ P (σ x) x)
          (Finset.mem_univ c) (by simp [P, c, hσc, pluckerRawMatrix]), mul_zero])
  have hΦ_good : ∀ x ∈ shufflesFin4 ×ˢ (Finset.univ ×ˢ Finset.univ), Good (pluckerPhi n x) := by
    rintro ⟨τ, σ₁, σ₂⟩ _
    exact ⟨fun j ↦ by rw [pluckerPhi_apply, C.apply_symm_apply]; rfl,
      fun j ↦ by rw [pluckerPhi_apply, C.apply_symm_apply]; rfl⟩
  have hΦ_inj : ∀ x ∈ shufflesFin4 ×ˢ (Finset.univ ×ˢ Finset.univ),
      ∀ y ∈ shufflesFin4 ×ˢ (Finset.univ ×ˢ Finset.univ),
      pluckerPhi n x = pluckerPhi n y → x = y := by
    rintro ⟨τ, σ₁, σ₂⟩ hx ⟨τ', σ₁', σ₂'⟩ hy heq
    simp only [Finset.mem_product, Finset.mem_univ, and_true, shufflesFin4,
      Finset.mem_filter, true_and] at hx hy
    have h01 : τ 0 = τ' 0 ∧ τ 1 = τ' 1 := by
      have ha := (pluckerPhi_isLeft_iff n τ' σ₁' σ₂' (τ 0)).mp
        (heq ▸ (pluckerPhi_isLeft_iff n τ σ₁ σ₂ (τ 0)).mpr (Or.inl rfl))
      have hb := (pluckerPhi_isLeft_iff n τ' σ₁' σ₂' (τ 1)).mp
        (heq ▸ (pluckerPhi_isLeft_iff n τ σ₁ σ₂ (τ 1)).mpr (Or.inr rfl))
      omega
    have h23 : τ 2 = τ' 2 ∧ τ 3 = τ' 3 := by
      have hne01' : ∀ x : Fin 4, x ≠ τ' 0 → x ≠ τ' 1 → x = τ' 2 ∨ x = τ' 3 := fun x h0 h1 ↦ by
        obtain ⟨k, rfl⟩ := τ'.surjective x; fin_cases k <;> simp_all
      have ha := hne01' (τ 2) (fun h ↦ absurd (τ.injective (h.trans h01.1.symm)) (by decide))
        (fun h ↦ absurd (τ.injective (h.trans h01.2.symm)) (by decide))
      have hb := hne01' (τ 3) (fun h ↦ absurd (τ.injective (h.trans h01.1.symm)) (by decide))
        (fun h ↦ absurd (τ.injective (h.trans h01.2.symm)) (by decide))
      omega
    have hτ : τ = τ' := by ext m; fin_cases m <;> simp [h01.1, h01.2, h23.1, h23.2]
    subst hτ; have hsum : σ₁.sumCongr σ₂ = σ₁'.sumCongr σ₂' := mul_right_cancel heq
    have hσ₁ : σ₁ = σ₁' := Perm.ext fun i ↦ by
      have hi := DFunLike.congr_fun hsum (Sum.inl i)
      simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at hi; exact hi
    have hσ₂ : σ₂ = σ₂' := Perm.ext fun i ↦ by
      have hi := DFunLike.congr_fun hsum (Sum.inr i)
      simp only [Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at hi; exact hi
    simp [hσ₁, hσ₂]
  have hΦ_surj : ∀ σ ∈ Finset.univ.filter Good,
      ∃ x ∈ shufflesFin4 ×ˢ (Finset.univ ×ˢ Finset.univ), pluckerPhi n x = σ := by
    intro σ hσ; obtain ⟨hL, hR⟩ := (Finset.mem_filter.mp hσ).2
    let A : Finset (Fin 4) := Finset.univ.filter fun m : Fin 4 ↦ (σ (C.symm (Sum.inr m))).isLeft
    have hAcard : A.card = 2 := by
      have htot : (∑ x : Fin (n + 2) ⊕ Fin (n + 2), if (σ x).isLeft then 1 else 0) = n + 2 := by
        rw [Fintype.sum_equiv σ _ (fun y ↦ if y.isLeft then 1 else 0) (fun _ ↦ rfl),
          Fintype.sum_sum_type]; simp
      have hdecomp :
          (∑ x : Fin (n + 2) ⊕ Fin (n + 2), if (σ x).isLeft then 1 else 0) = n + A.card := by
        rw [Fintype.sum_equiv C _ (fun y₀ ↦ if (σ (C.symm y₀)).isLeft then 1 else 0)
          (fun x ↦ by simp), Fintype.sum_sum_type, Fintype.sum_sum_type]
        have s2 : ∀ j : Fin n, (σ (C.symm (Sum.inl (Sum.inr j)))).isLeft = false := fun j ↦ by
          have := hR j; cases h : σ (C.symm (Sum.inl (Sum.inr j))) <;> simp_all
        simp [hL, s2, A]
      omega
    have hAc_card : (Finset.univ \ A : Finset (Fin 4)).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAcard]
    let eA := A.orderIsoOfFin hAcard; let eAc := (Finset.univ \ A).orderIsoOfFin hAc_card
    let e22 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
    let τFun : Fin 4 → Fin 4 :=
      fun m ↦ Sum.elim (fun k ↦ (eA k).1) (fun k ↦ (eAc k).1) (e22.symm m)
    have hτInj : Function.Injective τFun := by
      intro x y hxy; apply e22.symm.injective
      rcases hx : e22.symm x with k₁ | k₁ <;> rcases hy : e22.symm y with k₂ | k₂ <;>
        simp only [τFun, hx, hy, Sum.elim_inl, Sum.elim_inr] at hxy
      · exact congrArg Sum.inl (eA.injective (Subtype.ext hxy))
      · exact absurd (hxy ▸ (eA k₁).2 : (eAc k₂).1 ∈ A) (Finset.mem_sdiff.mp (eAc k₂).2).2
      · exact absurd (eA k₂).2 (Finset.mem_sdiff.mp (hxy.symm ▸ (eAc k₁).2 :
          (eA k₂).1 ∈ Finset.univ \ A)).2
      · exact congrArg Sum.inr (eAc.injective (Subtype.ext hxy))
    let τ : Perm (Fin 4) := Equiv.ofBijective τFun
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hτInj, rfl⟩)
    have hτ_mem : τ ∈ shufflesFin4 := by
      rw [shufflesFin4, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · change τFun 0 < τFun 1
        have h0 : e22.symm (0 : Fin 4) = Sum.inl 0 := by decide
        have h1 : e22.symm (1 : Fin 4) = Sum.inl 1 := by decide
        simp only [τFun, h0, h1, Sum.elim_inl]; exact eA.strictMono (by decide)
      · change τFun 2 < τFun 3
        have h2 : e22.symm (2 : Fin 4) = Sum.inr 0 := by decide
        have h3 : e22.symm (3 : Fin 4) = Sum.inr 1 := by decide
        simp only [τFun, h2, h3, Sum.elim_inr]; exact eAc.strictMono (by decide)
    let ψ₀ : Perm (Fin (n + 2) ⊕ Fin (n + 2)) :=
      σ * (C.symm.permCongr ((1 : Perm (Fin n ⊕ Fin n)).sumCongr τ))
    have hψL : ∀ x : Fin (n + 2), (ψ₀ (Sum.inl x)).isLeft := by
      intro x; obtain ⟨j | k, rfl⟩ := finSumFinEquiv.surjective x
      · simp only [ψ₀, Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm]
        rw [← pluckerColEquiv_symm_inl_inl, C.apply_symm_apply]; simpa [C] using hL j
      · simp only [ψ₀, Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm]
        rw [← pluckerColEquiv_symm_inr_castAdd, C.apply_symm_apply]
        simp only [Perm.sumCongr_apply, Sum.map_inr]
        have hτk : τ (Fin.castAdd 2 k) = (eA k).1 := by
          change τFun (e22 (Sum.inl k)) = (eA k).1; simp [τFun]
        rw [hτk]; exact (Finset.mem_filter.mp (eA k).2).2
    have hψR : ∀ x : Fin (n + 2), (ψ₀ (Sum.inr x)).isRight := by
      intro x; obtain ⟨j | k, rfl⟩ := finSumFinEquiv.surjective x
      · simp only [ψ₀, Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm]
        rw [← pluckerColEquiv_symm_inl_inr, C.apply_symm_apply]; simpa [C] using hR j
      · simp only [ψ₀, Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm]
        rw [← pluckerColEquiv_symm_inr_natAdd, C.apply_symm_apply]
        simp only [Perm.sumCongr_apply, Sum.map_inr]
        have hτk : τ (Fin.natAdd 2 k) = (eAc k).1 := by
          change τFun (e22 (Sum.inr k)) = (eAc k).1; simp [τFun]
        rw [hτk]
        have hnotL : ¬ (σ (C.symm (Sum.inr (eAc k).1))).isLeft := fun hl ↦
          (Finset.mem_sdiff.mp (eAc k).2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
        rcases hσm : σ (C.symm (Sum.inr (eAc k).1)) with i | i
        · exact absurd (by simp [hσm]) hnotL
        · rfl
    obtain ⟨⟨σ₁, σ₂⟩, hψ_eq⟩ := permOfSumBlocks ψ₀ hψL hψR
    refine ⟨(τ, σ₁, σ₂), Finset.mk_mem_product hτ_mem (Finset.mk_mem_product
      (Finset.mem_univ _) (Finset.mem_univ _)), ?_⟩
    simp only [pluckerPhi, ← hψ_eq, ψ₀, mul_assoc]
    have hinv : (C.symm.permCongr ((1 : Perm (Fin n ⊕ Fin n)).sumCongr τ)) *
        (C.symm.permCongr ((1 : Perm (Fin n ⊕ Fin n)).sumCongr τ⁻¹)) = 1 := by ext x; simp
    rw [hinv, mul_one]
  change P.det = _
  rw [hfilter, (Finset.sum_nbij (fun x ↦ pluckerPhi n x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦ_good x hx⟩)
    hΦ_inj hΦ_surj (fun _ _ ↦ rfl)).symm]
  have hterm : ∀ x ∈ shufflesFin4 ×ˢ (Finset.univ ×ˢ Finset.univ),
      (Equiv.Perm.sign (pluckerPhi n x) : R) * ∏ c, P (pluckerPhi n x c) c =
        (Equiv.Perm.sign x.1 : R) * (Equiv.Perm.sign x.2.1 : R) * (Equiv.Perm.sign x.2.2 : R) *
          ((∏ r : Fin (n + 2), (pluckerAugment (n + 2) M (v (x.1 0)) (v (x.1 1))) (x.2.1 r) r) *
            (∏ r : Fin (n + 2),
              (pluckerAugment (n + 2) M (v (x.1 2)) (v (x.1 3))) (x.2.2 r) r)) := by
    rintro ⟨τ, σ₁, σ₂⟩ _
    have hsign : (Equiv.Perm.sign (pluckerPhi n (τ, σ₁, σ₂)) : R) =
        (Equiv.Perm.sign τ : R) * (Equiv.Perm.sign σ₁ : R) * (Equiv.Perm.sign σ₂ : R) := by
      simp only [pluckerPhi, Perm.sign_mul, Perm.sign_sumCongr, Perm.sign_permCongr, Perm.sign_one,
        Perm.sign_inv, one_mul, Units.val_mul, Int.cast_mul]; ring
    have hprod : (∏ c, P (pluckerPhi n (τ, σ₁, σ₂) c) c) =
        (∏ r : Fin (n + 2), (pluckerAugment (n + 2) M (v (τ 0)) (v (τ 1))) (σ₁ r) r) *
        (∏ r : Fin (n + 2), (pluckerAugment (n + 2) M (v (τ 2)) (v (τ 3))) (σ₂ r) r) := by
      rw [Fintype.prod_equiv C _ (fun y₀ ↦ P (pluckerPhi n (τ, σ₁, σ₂) (C.symm y₀)) (C.symm y₀))
        (fun c ↦ by simp), Fintype.prod_sum_type, Fintype.prod_sum_type]
      have p1 : (∏ j : Fin n, P (pluckerPhi n (τ, σ₁, σ₂) (C.symm (Sum.inl (Sum.inl j))))
          (C.symm (Sum.inl (Sum.inl j)))) =
          ∏ j : Fin n, M (σ₁ (finSumFinEquiv (Sum.inl j))) j :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [pluckerPhi_apply, C.apply_symm_apply]; simp [P, pluckerRawMatrix]
      have p2 : (∏ j : Fin n, P (pluckerPhi n (τ, σ₁, σ₂) (C.symm (Sum.inl (Sum.inr j))))
          (C.symm (Sum.inl (Sum.inr j)))) =
          ∏ j : Fin n, M (σ₂ (finSumFinEquiv (Sum.inl j))) j :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [pluckerPhi_apply, C.apply_symm_apply]; simp [P, pluckerRawMatrix]
      have p4 : (∏ m : Fin 4,
          P (pluckerPhi n (τ, σ₁, σ₂) (C.symm (Sum.inr m))) (C.symm (Sum.inr m))) =
          (v (τ 0) (σ₁ (finSumFinEquiv (Sum.inr 0))) *
            v (τ 1) (σ₁ (finSumFinEquiv (Sum.inr 1)))) *
          (v (τ 2) (σ₂ (finSumFinEquiv (Sum.inr 0))) *
            v (τ 3) (σ₂ (finSumFinEquiv (Sum.inr 1)))) := by
        let q : Fin 4 → R := fun m ↦
          P (pluckerPhi n (τ, σ₁, σ₂) (C.symm (Sum.inr (τ m)))) (C.symm (Sum.inr (τ m)))
        have hq : (∏ m : Fin 4,
            P (pluckerPhi n (τ, σ₁, σ₂) (C.symm (Sum.inr m))) (C.symm (Sum.inr m))) =
            (q 0 * q 1) * (q 2 * q 3) := by
          rw [Fintype.prod_equiv τ.symm _ q (fun m ↦ by simp [q]), Fin.prod_univ_four]; ring
        have hl : ∀ k : Fin 2, q ((finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inl k)) =
            v (τ ((finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inl k)))
              (σ₁ (finSumFinEquiv (Sum.inr k))) := by
          intro k; dsimp [q]; rw [pluckerPhi_apply, C.apply_symm_apply]
          have hs : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm
              (τ⁻¹ (τ ((finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inl k)))) = Sum.inl k := by
            rw [Perm.inv_def, τ.symm_apply_apply]; exact Equiv.symm_apply_apply _ _
          dsimp only; rw [hs]; simp [P, pluckerRawMatrix]
        have hr : ∀ k : Fin 2, q ((finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inr k)) =
            v (τ ((finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inr k)))
              (σ₂ (finSumFinEquiv (Sum.inr k))) := by
          intro k; dsimp [q]; rw [pluckerPhi_apply, C.apply_symm_apply]
          have hs : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm
              (τ⁻¹ (τ ((finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inr k)))) = Sum.inr k := by
            rw [Perm.inv_def, τ.symm_apply_apply]; exact Equiv.symm_apply_apply _ _
          dsimp only; rw [hs]; simp [P, pluckerRawMatrix]
        have h0 := hl 0; have h1 := hl 1; have h2 := hr 0; have h3 := hr 1
        have i0 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inl 0) = 0 := rfl
        have i1 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inl 1) = 1 := rfl
        have i2 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inr 0) = 2 := rfl
        have i3 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (Sum.inr 1) = 3 := rfl
        rw [i0] at h0; rw [i1] at h1; rw [i2] at h2; rw [i3] at h3; rw [hq, h0, h1, h2, h3]
      rw [p1, p2, p4, prod_pluckerAugment_succ, prod_pluckerAugment_succ]; ring
    rw [hsign, hprod]
  rw [Finset.sum_congr rfl hterm]; simp_rw [Finset.sum_product]
  have hfactor : ∀ τ ∈ shufflesFin4,
      (∑ σ₁ : Perm (Fin (n + 2)), ∑ σ₂ : Perm (Fin (n + 2)),
        (Equiv.Perm.sign τ : R) * (Equiv.Perm.sign σ₁ : R) * (Equiv.Perm.sign σ₂ : R) *
        ((∏ r : Fin (n + 2), (pluckerAugment (n + 2) M (v (τ 0)) (v (τ 1))) (σ₁ r) r) *
          (∏ r : Fin (n + 2), (pluckerAugment (n + 2) M (v (τ 2)) (v (τ 3))) (σ₂ r) r))) =
      (Equiv.Perm.sign τ : R) * ((pluckerAugment (n + 2) M (v (τ 0)) (v (τ 1))).det *
        (pluckerAugment (n + 2) M (v (τ 2)) (v (τ 3))).det) := by
    intro τ _; simp_rw [Matrix.det_apply', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_; ring
  rw [Finset.sum_congr rfl hfactor,
    sum_shufflesFin4 (fun i j ↦ (pluckerAugment (n + 2) M (v i) (v j)).det)]
  ring

end PluckerBlockProof

/-- **Four-column Grassmann–Plücker determinant identity (`Fin (n + 2)` form).**
`|M, a, b| * |M, c, d| - |M, a, c| * |M, b, d| + |M, a, d| * |M, b, c| = 0`. -/
theorem det_plucker_four_succ {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin n) R) (a b c d : Fin (n + 2) → R) :
    (pluckerAugment (n + 2) M a b).det * (pluckerAugment (n + 2) M c d).det -
      (pluckerAugment (n + 2) M a c).det * (pluckerAugment (n + 2) M b d).det +
      (pluckerAugment (n + 2) M a d).det * (pluckerAugment (n + 2) M b c).det = 0 := by
  let Var := Fin (n + 2) × Fin n ⊕ Fin 4 × Fin (n + 2); let R₀ := MvPolynomial Var ℤ
  let M₀ : Matrix (Fin (n + 2)) (Fin n) R₀ := fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
  let v₀ : Fin 4 → Fin (n + 2) → R₀ := fun m i ↦ MvPolynomial.X (Sum.inr (m, i))
  have hzero := det_pluckerBlock_eq_zero M₀ v₀; have htwo := det_pluckerBlock_eq_two_mul M₀ v₀
  have hrel₀ : (pluckerAugment (n + 2) M₀ (v₀ 0) (v₀ 1)).det *
        (pluckerAugment (n + 2) M₀ (v₀ 2) (v₀ 3)).det -
      (pluckerAugment (n + 2) M₀ (v₀ 0) (v₀ 2)).det *
        (pluckerAugment (n + 2) M₀ (v₀ 1) (v₀ 3)).det +
      (pluckerAugment (n + 2) M₀ (v₀ 0) (v₀ 3)).det *
        (pluckerAugment (n + 2) M₀ (v₀ 1) (v₀ 2)).det = 0 := by
    have h2 : (2 : R₀) ≠ 0 := MvPolynomial.C_ne_zero.mpr (by norm_num : (2 : ℤ) ≠ 0)
    exact mul_left_cancel₀ h2 (by rw [← htwo, hzero, mul_zero])
  let v : Fin 4 → Fin (n + 2) → R := ![a, b, c, d]
  let φ : Var → R := Sum.elim (fun p ↦ M p.1 p.2) (fun p ↦ v p.1 p.2)
  let ev : R₀ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) φ
  have hmap : ∀ u₁ u₂ : Fin 4,
      ev (pluckerAugment (n + 2) M₀ (v₀ u₁) (v₀ u₂)).det =
        (pluckerAugment (n + 2) M (v u₁) (v u₂)).det := by
    intro u₁ u₂; rw [RingHom.map_det]; congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, pluckerAugment_apply]
    rcases hk : finSumFinEquiv.symm
        ((finCongr (by omega : (n + 2) - 2 + 2 = n + 2)).symm j) with k | k
    · have hk' : (finCongr (by omega : (n + 2) - 2 + 2 = n + 2)).symm j = Fin.castAdd 2 k := by
        simpa [finSumFinEquiv_apply_left] using (finSumFinEquiv.symm_apply_eq).mp hk
      rw [hk', Fin.append_left, Fin.append_left]
      exact MvPolynomial.eval₂_X (Int.castRingHom R) φ (Sum.inl (i, k))
    · have hk' : (finCongr (by omega : (n + 2) - 2 + 2 = n + 2)).symm j =
          Fin.natAdd (n + 2 - 2) k := by
        simpa [finSumFinEquiv_apply_right] using (finSumFinEquiv.symm_apply_eq).mp hk
      rw [hk', Fin.append_right, Fin.append_right]
      fin_cases k
      · exact MvPolynomial.eval₂_X (Int.castRingHom R) φ (Sum.inr (u₁, i))
      · exact MvPolynomial.eval₂_X (Int.castRingHom R) φ (Sum.inr (u₂, i))
  have heval := congrArg ev hrel₀
  simp only [map_add, map_sub, map_mul, map_zero, hmap] at heval; simpa [v] using heval

/-- **Four-column Grassmann–Plücker determinant identity.**
`|M, a, b| * |M, c, d| - |M, a, c| * |M, b, d| + |M, a, d| * |M, b, c| = 0` for `2 ≤ n`. -/
theorem det_plucker_four {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin (n - 2)) R) (a b c d : Fin n → R) :
    (pluckerAugment n M a b).det * (pluckerAugment n M c d).det -
      (pluckerAugment n M a c).det * (pluckerAugment n M b d).det +
      (pluckerAugment n M a d).det * (pluckerAugment n M b c).det = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact det_plucker_four_succ M a b c d

/-- The `(i, j)`-cofactor entry of a square matrix `A`, equal to `A.adjugate j i`. -/
def cofactorEntry {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (i j : n) : R := A.adjugate j i

/-- Definitional formula for `Matrix.cofactorEntry`. -/
@[grind =]
theorem cofactorEntry_def {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (i j : n) : cofactorEntry A i j = A.adjugate j i := rfl

/-- The `(i, j)`-cofactor entry of `Aᵀ` is the `(j, i)`-cofactor entry of `A`. -/
@[simp]
theorem cofactorEntry_transpose {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (i j : n) : cofactorEntry Aᵀ i j = cofactorEntry A j i := by
  rw [cofactorEntry_def, cofactorEntry_def, ← Matrix.adjugate_transpose, Matrix.transpose_apply]

/-- Row-replacement determinant sum equals column-replacement determinant sum. -/
theorem sum_det_updateRow_eq_sum_det_updateCol {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A B : Matrix n n R) :
    ∑ k, (A.updateRow k (B k)).det = ∑ k, (A.updateCol k fun i ↦ B i k).det := by
  rw [sum_det_updateRow_eq_trace_adjugate_mul, sum_det_updateCol_eq_trace_adjugate_mul]

/-- The row-replacement determinant sum equals the cofactor-weighted entrywise product sum. -/
theorem sum_det_updateRow_eq_sum_cofactor {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A B : Matrix n n R) :
    ∑ k, (A.updateRow k (B k)).det = ∑ i, ∑ j, cofactorEntry A i j * B i j := by
  rw [sum_det_updateRow_eq_trace_adjugate_mul, Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, cofactorEntry_def]; exact Finset.sum_comm

/-- The column-replacement determinant sum equals the cofactor-weighted entrywise product sum. -/
theorem sum_det_updateCol_eq_sum_cofactor {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A B : Matrix n n R) :
    ∑ k, (A.updateCol k fun i ↦ B i k).det = ∑ i, ∑ j, cofactorEntry A i j * B i j := by
  rw [← sum_det_updateRow_eq_sum_det_updateCol]; exact sum_det_updateRow_eq_sum_cofactor A B

/-- Row-wise `l`-th iterated derivative determinant sum expressed via cofactors. -/
theorem sum_det_updateRow_iteratedDeriv {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℝ) (l : ℕ) (x : ℝ) :
    ∑ k, ((A x).updateRow k fun j ↦ iteratedDeriv l (fun y ↦ A y k j) x).det =
      ∑ i, ∑ j, cofactorEntry (A x) i j * iteratedDeriv l (fun y ↦ A y i j) x :=
  sum_det_updateRow_eq_sum_cofactor (A x)
    (Matrix.of fun i j ↦ iteratedDeriv l (fun y ↦ A y i j) x)

/-- Column-wise `l`-th iterated derivative determinant sum expressed via cofactors. -/
theorem sum_det_updateCol_iteratedDeriv {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℝ) (l : ℕ) (x : ℝ) :
    ∑ k, ((A x).updateCol k fun i ↦ iteratedDeriv l (fun y ↦ A y i k) x).det =
      ∑ i, ∑ j, cofactorEntry (A x) i j * iteratedDeriv l (fun y ↦ A y i j) x :=
  sum_det_updateCol_eq_sum_cofactor (A x)
    (Matrix.of fun i j ↦ iteratedDeriv l (fun y ↦ A y i j) x)

/-- Equality between row-wise and column-wise `l`-th iterated derivative determinant sums. -/
theorem sum_det_updateRow_iteratedDeriv_eq_updateCol {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℝ) (l : ℕ) (x : ℝ) :
    ∑ k, ((A x).updateRow k fun j ↦ iteratedDeriv l (fun y ↦ A y k j) x).det =
      ∑ k, ((A x).updateCol k fun i ↦ iteratedDeriv l (fun y ↦ A y i k) x).det :=
  sum_det_updateRow_eq_sum_det_updateCol (A x)
    (Matrix.of fun i j ↦ iteratedDeriv l (fun y ↦ A y i j) x)

end Matrix
