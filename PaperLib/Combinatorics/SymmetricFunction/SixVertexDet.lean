/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.SixVertexUniqueness
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Izergin Determinant Formula for the Six-Vertex Domain-Wall Partition Function

This module defines the `N × N` Izergin--Cauchy matrix and determinant representation for the
stochastic six-vertex domain-wall partition function `Combinatorics.sixVertexDWPF` over any field
`K`, and proves their equality via Korepin's uniqueness characterization
(`Combinatorics.sixVertexUniqueness`).

## Main declarations

* `Combinatorics.izerginCauchyMatrix`, `Combinatorics.izerginCauchyMatrix_def`: the `N × N`
  rational matrix `M_{i,j} = (1 - q) * z_j / ((x_i - z_j) * (x_i - q * z_j))`.
* `Combinatorics.izerginDetFormula`, `Combinatorics.izerginDetFormula_def`: Izergin's
  determinant expression for the domain-wall partition function.
* `Combinatorics.sixVertexDWPF_eq_izerginDet`: proof that `sixVertexDWPF q x z` equals
  `izerginDetFormula q x z` under pairwise distinctness and non-vanishing denominator conditions.
* `Combinatorics.izerginDet_rat_witness`: concrete `N = 2` non-degenerate rational witness.

All declarations depend only on standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Combinatorics

/-! ### 1. Izergin--Cauchy matrix and determinant formula -/

section Definitions

variable {K : Type*} [Field K]

/-- The `N × N` Izergin--Cauchy matrix with `(i, j)` entry
`(1 - q) * z j / ((x i - z j) * (x i - q * z j))`. -/
noncomputable def izerginCauchyMatrix {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K) :
    Matrix (Fin N) (Fin N) K :=
  fun i j ↦ (1 - q) * z j / ((x i - z j) * (x i - q * z j))

/-- Definitional unfolding of `izerginCauchyMatrix`. -/
theorem izerginCauchyMatrix_def {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K) :
    izerginCauchyMatrix q x z =
      fun (i j : Fin N) ↦ (1 - q) * z j / ((x i - z j) * (x i - q * z j)) := by
  rfl

/-- Entrywise evaluation of `izerginCauchyMatrix`. -/
@[simp]
theorem izerginCauchyMatrix_apply {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K)
    (i j : Fin N) :
    izerginCauchyMatrix q x z i j = (1 - q) * z j / ((x i - z j) * (x i - q * z j)) := by
  rfl

/-- Izergin's `N × N` determinant formula for the stochastic six-vertex domain-wall partition
function. -/
noncomputable def izerginDetFormula {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K) : K :=
  ((∏ i : Fin N, ∏ j : Fin N, (x i - z j)) /
    ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (x i - x j)) *
      (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (z j - z i)))) *
    (izerginCauchyMatrix q x z).det

/-- Definitional unfolding of `izerginDetFormula`. -/
theorem izerginDetFormula_def {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K) :
    izerginDetFormula q x z =
      ((∏ i : Fin N, ∏ j : Fin N, (x i - z j)) /
        ((∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (x i - x j)) *
          (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (z j - z i)))) *
        (izerginCauchyMatrix q x z).det := by
  rfl

end Definitions

/-! ### 2. Vandermonde permutation sign and column-zero determinant expansion -/

section DetHelpers

private noncomputable def vandermondeProd {K : Type*} [CommRing K] {N : ℕ} (x : Fin N → K) : K :=
  ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (x i - x j)

private noncomputable def vandermondeRevProd {K : Type*} [CommRing K] {N : ℕ}
    (z : ℕ → K) : K :=
  ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (z j - z i)

private theorem vandermondeProd_eq_prod_lt {K : Type*} [CommRing K] {N : ℕ} (x : Fin N → K) :
    vandermondeProd x =
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (x p.1 - x p.2) := by
  rw [vandermondeProd, Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_product,
      true_and] at hp ⊢
    exact hp
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  · intro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    exact ⟨⟨i, j⟩, by simp [hp], rfl⟩
  · intro ⟨i, j⟩ _
    rfl

private theorem vandermondeProd_swap_adj {K : Type*} [CommRing K] {N : ℕ}
    (x : Fin (N + 1) → K) (a : Fin N) :
    vandermondeProd (x ∘ Equiv.swap a.castSucc a.succ) = -vandermondeProd x := by
  rw [vandermondeProd_eq_prod_lt, vandermondeProd_eq_prod_lt]
  let π := Equiv.swap a.castSucc a.succ
  let S : Finset (Fin (N + 1) × Fin (N + 1)) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin (N + 1) × Fin (N + 1) ↦ p.1 < p.2)
  have hS : ∀ p : Fin (N + 1) × Fin (N + 1), p ∈ S ↔ p.1 < p.2 := fun p ↦ by simp [S]
  have hab_mem : (a.castSucc, a.succ) ∈ S := (hS _).mpr Fin.castSucc_lt_succ
  rw [← Finset.mul_prod_erase S _ hab_mem, ← Finset.mul_prod_erase S _ hab_mem]
  have hhead : x (π a.castSucc) - x (π a.succ) = -(x a.castSucc - x a.succ) := by
    simp [π, Equiv.swap_apply_left, Equiv.swap_apply_right]
  change (x (π a.castSucc) - x (π a.succ)) * _ = -((x a.castSucc - x a.succ) * _)
  rw [hhead, neg_mul]
  congr 2
  have hπ_lt : ∀ p ∈ S.erase (a.castSucc, a.succ), π p.1 < π p.2 := by
    intro ⟨i, j⟩ hp
    rw [Finset.mem_erase, hS] at hp
    rcases hp with ⟨hne, hij⟩
    have hne' : ¬(i = a.castSucc ∧ j = a.succ) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
    change (π i : ℕ) < (π j : ℕ)
    have hij' : (i : ℕ) < (j : ℕ) := hij
    simp only [π, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  have hσ_mem : ∀ p ∈ S.erase (a.castSucc, a.succ),
      (π p.1, π p.2) ∈ S.erase (a.castSucc, a.succ) := by
    intro ⟨i, j⟩ hp
    refine Finset.mem_erase.mpr ⟨?_, (hS _).mpr (hπ_lt ⟨i, j⟩ hp)⟩
    intro h0
    obtain ⟨hi, hj⟩ := Prod.mk.inj h0
    have h1 : i = π a.castSucc := by rw [← hi]; simp [π]
    have h2 : j = π a.succ := by rw [← hj]; simp [π]
    have hij : i < j := (hS _).mp (Finset.mem_erase.mp hp).2
    rw [h1, h2] at hij
    simp only [π, Equiv.swap_apply_left, Equiv.swap_apply_right] at hij
    exact absurd hij (not_lt.mpr (le_of_lt Fin.castSucc_lt_succ))
  refine Finset.prod_bij (fun (p : Fin (N + 1) × Fin (N + 1)) _ ↦ (π p.1, π p.2)) hσ_mem ?_ ?_ ?_
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (π.injective h1) (π.injective h2)
  · intro ⟨i, j⟩ hp
    refine ⟨(π i, π j), hσ_mem ⟨i, j⟩ hp, ?_⟩
    simp [π]
  · intro ⟨i, j⟩ _
    rfl

private noncomputable def moveToZeroPerm {N : ℕ} (k : Fin (N + 1)) :
    Equiv.Perm (Fin (N + 1)) :=
  Equiv.ofBijective (Fin.cases k k.succAbove)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ by
      cases a using Fin.cases <;> cases b using Fin.cases
      · rfl
      · exact absurd hab.symm (Fin.succAbove_ne k _)
      · exact absurd hab (Fin.succAbove_ne k _)
      · exact congrArg Fin.succ (Fin.succAbove_right_injective hab), rfl⟩)

private theorem moveToZeroPerm_zero {N : ℕ} :
    moveToZeroPerm (0 : Fin (N + 1)) = 1 := by
  ext i; cases i using Fin.cases <;> rfl

private theorem moveToZeroPerm_succ {N : ℕ} (k : Fin N) :
    moveToZeroPerm k.succ = Equiv.swap k.castSucc k.succ * moveToZeroPerm k.castSucc := by
  ext i
  cases i using Fin.cases with
  | zero =>
    simp [moveToZeroPerm, Equiv.swap_apply_left]
  | succ r =>
    change (k.succ.succAbove r : ℕ) = (Equiv.swap k.castSucc k.succ (k.castSucc.succAbove r) : ℕ)
    rcases lt_trichotomy r k with hr | rfl | hr
    · have h1 : r.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hr
      have h2 : r.castSucc < k.succ := lt_trans h1 Fin.castSucc_lt_succ
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2,
        Equiv.swap_apply_of_ne_of_ne (ne_of_lt h1) (ne_of_lt h2)]
    · have h1 : r.castSucc ≤ r.castSucc := le_rfl
      have h2 : r.castSucc < r.succ := Fin.castSucc_lt_succ
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2,
        Equiv.swap_apply_right]
    · have h1 : k.castSucc ≤ r.castSucc := Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hr)
      have h2 : k.succ ≤ r.castSucc := Fin.succ_le_castSucc_iff.mpr hr
      have hk2 : k.succ < r.succ := lt_of_le_of_lt h2 Fin.castSucc_lt_succ
      have hk1 : k.castSucc < r.succ := lt_trans Fin.castSucc_lt_succ hk2
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2,
        Equiv.swap_apply_of_ne_of_ne (ne_of_gt hk1) (ne_of_gt hk2)]

private theorem sign_moveToZeroPerm {N : ℕ} (k : Fin (N + 1)) :
    Equiv.Perm.sign (moveToZeroPerm k) = (-1 : ℤˣ) ^ (k : ℕ) := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
    have hk0 : (⟨0, hm⟩ : Fin (N + 1)) = 0 := rfl
    rw [hk0, moveToZeroPerm_zero]
    simp
  | succ m ih =>
    cases N with
    | zero => omega
    | succ N' =>
      let k' : Fin (N' + 1) := ⟨m, by omega⟩
      have hk_eq : (⟨m + 1, hm⟩ : Fin (N' + 2)) = k'.succ := rfl
      have hcast : k'.castSucc = ⟨m, by omega⟩ := rfl
      rw [hk_eq, moveToZeroPerm_succ k', Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap (ne_of_lt Fin.castSucc_lt_succ), hcast, ih (by omega)]
      simp [k', pow_succ']

private theorem vandermondeProd_moveToZeroPerm {K : Type*} [CommRing K] {N : ℕ}
    (x : Fin (N + 1) → K) (k : Fin (N + 1)) :
    vandermondeProd (x ∘ moveToZeroPerm k) = (-1 : K) ^ (k : ℕ) * vandermondeProd x := by
  obtain ⟨m, hm⟩ := k
  induction m generalizing x with
  | zero =>
    have hk0 : (⟨0, hm⟩ : Fin (N + 1)) = 0 := rfl
    rw [hk0, moveToZeroPerm_zero]
    simp
  | succ m ih =>
    cases N with
    | zero => omega
    | succ N' =>
      let k' : Fin (N' + 1) := ⟨m, by omega⟩
      have hk_eq : (⟨m + 1, hm⟩ : Fin (N' + 2)) = k'.succ := rfl
      have hcast : k'.castSucc = ⟨m, by omega⟩ := rfl
      rw [hk_eq, moveToZeroPerm_succ k']
      have hcomp : x ∘ ⇑(Equiv.swap k'.castSucc k'.succ * moveToZeroPerm k'.castSucc) =
          (x ∘ Equiv.swap k'.castSucc k'.succ) ∘ moveToZeroPerm ⟨m, by omega⟩ := by
        rw [← hcast]; rfl
      rw [hcomp, ih (x ∘ Equiv.swap k'.castSucc k'.succ) (by omega), vandermondeProd_swap_adj x k']
      simp [k', pow_succ']

private theorem det_eq_colZero_of_ne_zero {K : Type*} [CommRing K] {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (k : Fin (N + 1))
    (h0 : ∀ i : Fin (N + 1), i ≠ k → A i 0 = 0) :
    A.det = (-1 : K) ^ (k : ℕ) * A k 0 * (A.submatrix k.succAbove Fin.succ).det := by
  let π := moveToZeroPerm k
  have hperm : (A.submatrix π id).det = (Equiv.Perm.sign π : K) * A.det :=
    Matrix.det_permute π A
  have hdet : (A.submatrix π id).det =
      A k 0 * (A.submatrix k.succAbove Fin.succ).det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin (N + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, id_eq]
      have hπ0 : π 0 = k := by simp [π, moveToZeroPerm]
      have hsub : (A.submatrix π id).submatrix (0 : Fin (N + 1)).succAbove Fin.succ =
          A.submatrix k.succAbove Fin.succ := by
        ext r s
        simp [π, moveToZeroPerm]
      rw [hπ0, hsub]
    · intro i _ hi0
      obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hi0
      have hπr : π r.succ = k.succAbove r := by simp [π, moveToZeroPerm]
      simp [hπr, h0 (k.succAbove r) (Fin.succAbove_ne k r)]
    · intro h
      exact absurd (Finset.mem_univ (0 : Fin (N + 1))) h
  have hsign : (Equiv.Perm.sign π : K) = (-1 : K) ^ (k : ℕ) := by
    rw [sign_moveToZeroPerm]
    simp
  have hinv : (-1 : K) ^ (k : ℕ) * (-1 : K) ^ (k : ℕ) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc A.det = (-1 : K) ^ (k : ℕ) * ((-1 : K) ^ (k : ℕ) * A.det) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = (-1 : K) ^ (k : ℕ) * (A.submatrix π id).det := by rw [← hsign, hperm]
    _ = (-1 : K) ^ (k : ℕ) * A k 0 * (A.submatrix k.succAbove Fin.succ).det := by
        rw [hdet, mul_assoc]

end DetHelpers

/-! ### 3. Verification of Korepin properties and uniqueness proof -/

section KorepinProof

private theorem natDegree_prod_le {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_mul_le)
      (add_le_add (hd a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))))

private theorem exists_quotient_of_roots {K : Type*} [Field K] :
    ∀ (M : ℕ) (z : Fin M → K), Function.Injective z →
      ∀ (f : Polynomial K) (D : ℕ), f.natDegree ≤ M + D →
        (∀ s : Fin M, f.eval (z s) = 0) →
        ∃ g : Polynomial K, g.natDegree ≤ D ∧
          f = (∏ s : Fin M, (Polynomial.C (z s) - Polynomial.X)) * g
  | 0, _, _, f, D, hdeg, _ => ⟨f, by simpa using hdeg, by simp⟩
  | M + 1, z, hz, f, D, hdeg, hroots => by
    have hroot0 : Polynomial.IsRoot f (z 0) := hroots 0
    obtain ⟨q₀, hq₀⟩ := Polynomial.dvd_iff_isRoot.mpr hroot0
    have hlin : Polynomial.X - Polynomial.C (z 0) = -(Polynomial.C (z 0) - Polynomial.X) := by
      ring
    let q₁ : Polynomial K := -q₀
    have hfq₁ : f = (Polynomial.C (z 0) - Polynomial.X) * q₁ := by
      rw [hq₀, hlin]; ring
    have hdeg_lin : (Polynomial.C (z 0) - Polynomial.X).natDegree = 1 := by
      rw [show Polynomial.C (z 0) - Polynomial.X = -(Polynomial.X - Polynomial.C (z 0)) by ring,
        Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    have hdeg_q₁ : q₁.natDegree ≤ M + D := by
      by_cases hq10 : q₁ = 0
      · simp [hq10]
      · have hne : Polynomial.C (z 0) - Polynomial.X ≠ 0 :=
          Polynomial.ne_zero_of_natDegree_gt (show 0 < _ by rw [hdeg_lin]; decide)
        have hmul := Polynomial.natDegree_mul hne hq10
        rw [← hfq₁, hdeg_lin] at hmul
        omega
    have hroots_q₁ : ∀ s : Fin M, q₁.eval (z s.succ) = 0 := by
      intro s
      have h0 := hroots s.succ
      rw [hfq₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        mul_eq_zero] at h0
      refine h0.resolve_left ?_
      intro hsub
      exact Fin.succ_ne_zero s (hz (sub_eq_zero.mp hsub).symm)
    obtain ⟨g, hg_deg, hq₁g⟩ := exists_quotient_of_roots M (z ∘ Fin.succ)
      (fun _ _ h ↦ Fin.succ_inj.mp (hz h)) q₁ D hdeg_q₁ hroots_q₁
    refine ⟨g, hg_deg, ?_⟩
    rw [hfq₁, hq₁g, Fin.prod_univ_succ, mul_assoc]
    rfl

private theorem vandermondeRevProd_update_zero {K : Type*} [CommRing K] {N : ℕ}
    (z : ℕ → K) (t : K) :
    vandermondeRevProd (N := N + 1) (Function.update z 0 t) =
      (∏ s : Fin N, (z (s + 1) - t)) * vandermondeRevProd (N := N) (fun m ↦ z (m + 1)) := by
  rw [vandermondeRevProd, Fin.prod_univ_succ]
  congr 1
  · symm
    refine Finset.prod_bij (fun s _ ↦ s.succ)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos s⟩)
      (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) ?_ ?_
    · intro j hj
      obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_gt (Finset.mem_filter.mp hj).2)
      exact ⟨s, Finset.mem_univ _, rfl⟩
    · intro s _
      simp [Function.update_self]
  · rw [vandermondeRevProd]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    symm
    refine Finset.prod_bij (fun s _ ↦ s.succ)
      (fun s hs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) ?_ ?_
    · intro j hj
      have h1 : r.succ < j := (Finset.mem_filter.mp hj).2
      obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_gt (lt_trans (Fin.succ_pos r) h1))
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mp h1⟩, rfl⟩
    · intro s _
      simp

private theorem vandermondeProd_succAbove {K : Type*} [CommRing K] {N : ℕ}
    (x : Fin (N + 1) → K) (k : Fin (N + 1)) :
    vandermondeProd x =
      (-1 : K) ^ (N - (k : ℕ)) * (∏ r : Fin N, (x (k.succAbove r) - x k)) *
        vandermondeProd (x ∘ k.succAbove) := by
  let π := moveToZeroPerm k
  have hperm : vandermondeProd (x ∘ π) = (-1 : K) ^ (k : ℕ) * vandermondeProd x :=
    vandermondeProd_moveToZeroPerm x k
  have h0 : vandermondeProd (x ∘ π) =
      (∏ r : Fin N, (x k - x (k.succAbove r))) * vandermondeProd (x ∘ k.succAbove) := by
    rw [vandermondeProd, Fin.prod_univ_succ]
    congr 1
    · symm
      refine Finset.prod_bij (fun r _ ↦ r.succ)
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos r⟩)
        (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) ?_ ?_
      · intro j hj
        obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_gt (Finset.mem_filter.mp hj).2)
        exact ⟨r, Finset.mem_univ _, rfl⟩
      · intro r _
        simp [π, moveToZeroPerm]
    · rw [vandermondeProd]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      symm
      refine Finset.prod_bij (fun s _ ↦ s.succ)
        (fun s hs ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) ?_ ?_
      · intro j hj
        have h1 : r.succ < j := (Finset.mem_filter.mp hj).2
        obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_gt (lt_trans (Fin.succ_pos r) h1))
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mp h1⟩, rfl⟩
      · intro s _
        simp [π, moveToZeroPerm]
  have hneg : (∏ r : Fin N, (x k - x (k.succAbove r))) =
      (-1 : K) ^ N * ∏ r : Fin N, (x (k.succAbove r) - x k) := by
    simp_rw [show ∀ r : Fin N, x k - x (k.succAbove r) = -(x (k.succAbove r) - x k) from
      fun r ↦ by ring, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hsign_eq : (-1 : K) ^ (k : ℕ) * (-1 : K) ^ N = (-1 : K) ^ (N - (k : ℕ)) := by
    have hkN : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.2
    rw [← pow_add]
    have hparity : (k : ℕ) + N = (N - (k : ℕ)) + 2 * (k : ℕ) := by omega
    rw [hparity, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hinv : (-1 : K) ^ (k : ℕ) * (-1 : K) ^ (k : ℕ) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc vandermondeProd x = (-1 : K) ^ (k : ℕ) * ((-1 : K) ^ (k : ℕ) * vandermondeProd x) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = (-1 : K) ^ (k : ℕ) * vandermondeProd (x ∘ π) := by rw [← hperm]
    _ = (-1 : K) ^ (k : ℕ) * ((∏ r : Fin N, (x k - x (k.succAbove r))) *
          vandermondeProd (x ∘ k.succAbove)) := by rw [h0]
    _ = (-1 : K) ^ (k : ℕ) * ((-1 : K) ^ N * ∏ r : Fin N, (x (k.succAbove r) - x k)) *
          vandermondeProd (x ∘ k.succAbove) := by rw [hneg]; ring
    _ = (-1 : K) ^ (N - (k : ℕ)) * (∏ r : Fin N, (x (k.succAbove r) - x k)) *
          vandermondeProd (x ∘ k.succAbove) := by rw [← mul_assoc, hsign_eq]

private theorem prod_erase_eq_prod_succAbove {M : Type*} [CommMonoid M] {N : ℕ}
    (k : Fin (N + 1)) (f : Fin (N + 1) → M) :
    (∏ r ∈ Finset.univ.erase k, f r) = ∏ r : Fin N, f (k.succAbove r) := by
  symm
  refine Finset.prod_bij (fun r _ ↦ k.succAbove r)
    (fun r _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne k r, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) ?_ (fun _ _ ↦ rfl)
  intro u hu
  rcases Fin.eq_self_or_eq_succAbove k u with rfl | ⟨r, rfl⟩
  · exact absurd rfl (Finset.mem_erase.mp hu).1
  · exact ⟨r, Finset.mem_univ _, rfl⟩

private theorem izerginDetFormula_poly_and_rec {K : Type*} [Field K] {N : ℕ} (q : K)
    (x : Fin (N + 2) → K) (z : ℕ → K)
    (hx_inj : Function.Injective x)
    (hz_inj : ∀ i j : Fin (N + 2), i ≠ j → z i ≠ z j)
    (hxz : ∀ i j : Fin (N + 2), x i - z j ≠ 0)
    (hqxz : ∀ i j : Fin (N + 2), x i - q * z j ≠ 0) :
    ∃ P : Polynomial K, P.natDegree ≤ N + 2 ∧
      P.eval (z 0) = (∏ i : Fin (N + 2), ∏ j : Fin (N + 2), (x i - q * z j)) *
        izerginDetFormula q x z ∧
      P.eval 0 = 0 ∧
      ∀ k : Fin (N + 2), P.eval (x k) =
        (∏ i : Fin (N + 2), ∏ j : Fin (N + 2),
          (x i - q * Function.update z 0 (x k) j)) *
        izerginDetFormula q (x ∘ k.succAbove) (fun m ↦ z (m + 1)) := by
  classical
  let n : ℕ := N + 2
  let C : Matrix (Fin n) (Fin n) (Polynomial K) := fun i j ↦
    Fin.cases
      (Polynomial.C (1 - q) * Polynomial.X *
        ∏ r ∈ Finset.univ.erase i,
          (Polynomial.C (x r) - Polynomial.X) * (Polynomial.C (x r) -
            Polynomial.C q * Polynomial.X))
      (fun s : Fin (N + 1) ↦
        Polynomial.C ((1 - q) * z (s + 1) *
          ∏ r ∈ Finset.univ.erase i, (x r - z (s + 1)) * (x r - q * z (s + 1)))) j
  have hC_deg : C.det.natDegree ≤ 2 * N + 3 := by
    rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
    refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
    rw [Fin.prod_univ_succ]
    have h0_deg : (C (σ 0) 0).natDegree ≤ 2 * N + 3 := by
      dsimp [C]
      have h1 : (Polynomial.C (1 - q) * Polynomial.X).natDegree ≤ 1 :=
        le_trans Polynomial.natDegree_mul_le (by simp)
      have h2 : (∏ r ∈ Finset.univ.erase (σ 0),
          (Polynomial.C (x r) - Polynomial.X) *
            (Polynomial.C (x r) - Polynomial.C q * Polynomial.X)).natDegree ≤
          ∑ _r ∈ Finset.univ.erase (σ 0), (1 + 1) := by
        refine natDegree_prod_le _ _ (fun _ ↦ 1 + 1) fun r _ ↦ ?_
        refine le_trans Polynomial.natDegree_mul_le (add_le_add ?_ ?_)
        · exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
        · exact le_trans (Polynomial.natDegree_sub_le _ _)
            (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
      have hcard : (Finset.univ.erase (σ 0) : Finset (Fin n)).card = N + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      rw [Finset.sum_const, smul_eq_mul, hcard] at h2
      exact le_trans Polynomial.natDegree_mul_le (by omega)
    have hs_deg : (∏ s : Fin (N + 1), C (σ s.succ) s.succ).natDegree ≤ 0 :=
      (natDegree_prod_le Finset.univ (fun s : Fin (N + 1) ↦ C (σ s.succ) s.succ) (fun _ ↦ 0)
        (fun s _ ↦ by dsimp [C]; rw [Polynomial.natDegree_C])).trans (by simp)
    exact le_trans Polynomial.natDegree_mul_le (by omega)
  have hC_eval : ∀ t : K, (C.det).eval t = (C.map (Polynomial.evalRingHom t)).det := fun t ↦ by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    rfl
  have hC_eval_eq : ∀ t : K, (∀ i : Fin n, x i - t ≠ 0) → (∀ i : Fin n, x i - q * t ≠ 0) →
      (C.det).eval t =
        (∏ i : Fin n, ∏ j : Fin n, (x i - Function.update z 0 t j)) *
        (∏ i : Fin n, ∏ j : Fin n, (x i - q * Function.update z 0 t j)) *
        (izerginCauchyMatrix q x (Function.update z 0 t)).det := by
    intro t hxt hqxt
    rw [hC_eval t]
    let z' := Function.update z 0 t
    let d : Fin n → K := fun j ↦
      (∏ r : Fin n, (x r - z' j)) * (∏ r : Fin n, (x r - q * z' j))
    have hmat : C.map (Polynomial.evalRingHom t) =
        izerginCauchyMatrix q x z' * Matrix.diagonal d := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.map_apply, Polynomial.coe_evalRingHom,
        izerginCauchyMatrix_apply]
      have hprod_split : ∀ f : Fin n → K,
          (∏ r : Fin n, f r) = f i * ∏ r ∈ Finset.univ.erase i, f r := fun f ↦
        (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
      cases j using Fin.cases with
      | zero =>
        have hxt_i : x i - t ≠ 0 := hxt i
        have hqxt_i : x i - q * t ≠ 0 := hqxt i
        dsimp [C, d, z']
        simp only [Function.update_self, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_prod, Polynomial.eval_sub, Finset.prod_mul_distrib]
        rw [hprod_split (fun r ↦ x r - t), hprod_split (fun r ↦ x r - q * t)]
        field_simp [hxt_i, hqxt_i]
      | succ s =>
        have hxz_i : x i - z (s + 1) ≠ 0 := hxz i s.succ
        have hqxz_i : x i - q * z (s + 1) ≠ 0 := hqxz i s.succ
        dsimp [C, d, z']
        simp only [Function.update_of_ne (Nat.succ_ne_zero _), Polynomial.eval_C,
          Finset.prod_mul_distrib]
        rw [hprod_split (fun r ↦ x r - z (s + 1)), hprod_split (fun r ↦ x r - q * z (s + 1))]
        field_simp [hxz_i, hqxz_i]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    have hd_prod : (∏ j : Fin n, d j) =
        (∏ i : Fin n, ∏ j : Fin n, (x i - z' j)) *
          (∏ i : Fin n, ∏ j : Fin n, (x i - q * z' j)) := by
      dsimp [d]
      rw [Finset.prod_mul_distrib]
      conv_lhs => congr <;> rw [Finset.prod_comm]
    rw [hd_prod]
    ring
  have hC_roots : ∀ s : Fin (N + 1), (C.det).eval (z (s + 1)) = 0 := by
    intro s
    rw [hC_eval]
    refine Matrix.det_zero_of_column_eq (Fin.succ_ne_zero s).symm fun i ↦ ?_
    change Polynomial.eval (z (s + 1)) (C i 0) = Polynomial.eval (z (s + 1)) (C i s.succ)
    dsimp [C]
    simp [Polynomial.eval_prod]
  obtain ⟨g, hg_deg, hCg⟩ := exists_quotient_of_roots (N + 1) (fun s : Fin (N + 1) ↦ z (s + 1))
    (fun s₁ s₂ h ↦ by
      by_contra hne
      exact hz_inj s₁.succ s₂.succ (fun hs ↦ hne (Fin.succ_inj.mp hs)) h)
    C.det (N + 2) (by omega) hC_roots
  let Vx := vandermondeProd x
  let Vz_tail := vandermondeRevProd (N := N + 1) (fun m ↦ z (m + 1))
  have hVx_ne : Vx ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    exact sub_ne_zero.mpr (hx_inj.ne (Fin.ne_of_lt (Finset.mem_filter.mp hj).2))
  have hVz_tail_ne : Vz_tail ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    exact sub_ne_zero.mpr (hz_inj j.succ i.succ (fun hs ↦
      (Fin.ne_of_gt (Finset.mem_filter.mp hj).2) (Fin.succ_inj.mp hs)))
  let P : Polynomial K := Polynomial.C ((Vx * Vz_tail)⁻¹) * g
  refine ⟨P, by dsimp [P]; exact le_trans (Polynomial.natDegree_C_mul_le _ _) hg_deg, ?_, ?_, ?_⟩
  · have hP_mul : Vx * vandermondeRevProd (N := N + 2) z * P.eval (z 0) = (C.det).eval (z 0) := by
      have hVz0 : vandermondeRevProd (N := N + 2) z =
          (∏ s : Fin (N + 1), (z (s + 1) - z 0)) * Vz_tail := by
        simpa [Function.update_eq_self] using vandermondeRevProd_update_zero (N := N + 1) z (z 0)
      dsimp [P]
      rw [hVz0, hCg]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X]
      have hvx : Vx ≠ 0 := hVx_ne
      have hvz : Vz_tail ≠ 0 := hVz_tail_ne
      field_simp [hvx, hvz]
    have hCe0 := hC_eval_eq (z 0) (fun i ↦ hxz i 0) (fun i ↦ hqxz i 0)
    simp only [Function.update_eq_self] at hCe0
    have hVz_ne : vandermondeRevProd (N := N + 2) z ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      exact sub_ne_zero.mpr (hz_inj j i (Fin.ne_of_gt (Finset.mem_filter.mp hj).2))
    rw [hCe0] at hP_mul
    rw [izerginDetFormula_def]
    change P.eval (z 0) =
      (∏ i : Fin n, ∏ j : Fin n, (x i - q * z j)) *
        (((∏ i : Fin n, ∏ j : Fin n, (x i - z j)) /
            (Vx * vandermondeRevProd (N := N + 2) z)) *
          (izerginCauchyMatrix q x z).det)
    have hvx : Vx ≠ 0 := hVx_ne
    have hvz : vandermondeRevProd (N := N + 2) z ≠ 0 := hVz_ne
    apply mul_left_cancel₀ (mul_ne_zero hvx hvz)
    rw [hP_mul]
    field_simp [hvx, hvz]
  · by_cases hz_zero : ∃ s : Fin (N + 1), z (s + 1) = 0
    · obtain ⟨s, hs⟩ := hz_zero
      have hC_zero : C.det = 0 := by
        refine Matrix.det_eq_zero_of_column_eq_zero s.succ fun i ↦ ?_
        dsimp [C]
        simp [hs]
      have hlin_ne : (∏ r : Fin (N + 1), (Polynomial.C (z (r + 1)) - Polynomial.X)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
        have hdeg1 : (Polynomial.C (z (r + 1)) - Polynomial.X).natDegree = 1 := by
          rw [show Polynomial.C (z (r + 1)) - Polynomial.X =
            -(Polynomial.X - Polynomial.C (z (r + 1))) by ring,
            Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
        exact Polynomial.ne_zero_of_natDegree_gt (show 0 < _ by rw [hdeg1]; decide)
      rw [hC_zero, eq_comm, mul_eq_zero] at hCg
      have hg0 : g = 0 := hCg.resolve_left hlin_ne
      simp [P, hg0]
    · push Not at hz_zero
      have hC0 : (C.det).eval 0 = 0 := by
        rw [hC_eval 0]
        refine Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ ?_
        change Polynomial.eval 0 (C i 0) = 0
        dsimp [C]
        simp
      have hCg0 := congrArg (Polynomial.eval 0) hCg
      rw [hC0, Polynomial.eval_mul, Polynomial.eval_prod] at hCg0
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_zero] at hCg0
      have hprod_ne : (∏ s : Fin (N + 1), z (s + 1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s _ ↦ hz_zero s
      have hg0 : g.eval 0 = 0 := (mul_eq_zero.mp hCg0.symm).resolve_left hprod_ne
      simp [P, hg0]
  · intro k
    let A := C.map (Polynomial.evalRingHom (x k))
    have hA_col0 : ∀ i : Fin n, i ≠ k → A i 0 = 0 := by
      intro i hik
      change Polynomial.eval (x k) (C i 0) = 0
      dsimp [C]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_prod, Polynomial.eval_sub]
      have hk_mem : k ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
      rw [Finset.prod_eq_zero hk_mem (show (x k - x k) * (x k - q * x k) = 0 by ring), mul_zero]
    have hA_det : A.det = (-1 : K) ^ (k : ℕ) * A k 0 *
        (A.submatrix k.succAbove Fin.succ).det :=
      det_eq_colZero_of_ne_zero A k hA_col0
    have hAk0 : A k 0 = (∏ r : Fin (N + 1), (x (k.succAbove r) - x k)) *
        (∏ i : Fin n, (x i - q * x k)) := by
      change Polynomial.eval (x k) (C k 0) = _
      dsimp [C]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_prod, Polynomial.eval_sub, Finset.prod_mul_distrib]
      rw [prod_erase_eq_prod_succAbove k (fun r ↦ x r - x k),
        prod_erase_eq_prod_succAbove k (fun r ↦ x r - q * x k),
        Fin.prod_univ_succAbove (fun i ↦ x i - q * x k) k]
      ring
    let d' : Fin (N + 1) → K := fun s ↦
      (∏ i : Fin n, (x i - z (s + 1))) * (∏ i : Fin n, (x i - q * z (s + 1)))
    have hA_sub : A.submatrix k.succAbove Fin.succ =
        izerginCauchyMatrix q (x ∘ k.succAbove) (fun m ↦ z (m + 1)) * Matrix.diagonal d' := by
      ext r s
      rw [Matrix.mul_diagonal, Matrix.submatrix_apply, izerginCauchyMatrix_apply]
      change Polynomial.eval (x k) (C (k.succAbove r) s.succ) = _
      dsimp [C, d']
      simp only [Polynomial.eval_C, Finset.prod_mul_distrib]
      have hxz_rs : x (k.succAbove r) - z (s + 1) ≠ 0 := hxz (k.succAbove r) s.succ
      have hqxz_rs : x (k.succAbove r) - q * z (s + 1) ≠ 0 := hqxz (k.succAbove r) s.succ
      have hsplit1 : (∏ i : Fin n, (x i - z (s + 1))) =
          (x (k.succAbove r) - z (s + 1)) *
            ∏ i ∈ Finset.univ.erase (k.succAbove r), (x i - z (s + 1)) :=
        (Finset.mul_prod_erase Finset.univ (fun i ↦ x i - z (s + 1)) (Finset.mem_univ _)).symm
      have hsplit2 : (∏ i : Fin n, (x i - q * z (s + 1))) =
          (x (k.succAbove r) - q * z (s + 1)) *
            ∏ i ∈ Finset.univ.erase (k.succAbove r), (x i - q * z (s + 1)) :=
        (Finset.mul_prod_erase Finset.univ (fun i ↦ x i - q * z (s + 1)) (Finset.mem_univ _)).symm
      rw [hsplit1, hsplit2]
      field_simp [hxz_rs, hqxz_rs]
      ring
    have hd'_prod : (∏ s : Fin (N + 1), d' s) =
        (∏ s : Fin (N + 1), (x k - z (s + 1))) *
          (∏ r : Fin (N + 1), ∏ s : Fin (N + 1), (x (k.succAbove r) - z (s + 1))) *
          (∏ i : Fin n, ∏ s : Fin (N + 1), (x i - q * z (s + 1))) := by
      dsimp [d']
      rw [Finset.prod_mul_distrib]
      have h1 : (∏ s : Fin (N + 1), ∏ i : Fin n, (x i - z (s + 1))) =
          (∏ s : Fin (N + 1), (x k - z (s + 1))) *
            (∏ r : Fin (N + 1), ∏ s : Fin (N + 1), (x (k.succAbove r) - z (s + 1))) := by
        have hs : (∏ s : Fin (N + 1), ∏ i : Fin n, (x i - z (s + 1))) =
            ∏ s : Fin (N + 1), ((x k - z (s + 1)) *
              ∏ r : Fin (N + 1), (x (k.succAbove r) - z (s + 1))) :=
          Finset.prod_congr rfl fun s _ ↦ Fin.prod_univ_succAbove (fun i ↦ x i - z (s + 1)) k
        rw [hs, Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_comm
      have h2 : (∏ s : Fin (N + 1), ∏ i : Fin n, (x i - q * z (s + 1))) =
          ∏ i : Fin n, ∏ s : Fin (N + 1), (x i - q * z (s + 1)) :=
        Finset.prod_comm
      rw [h1, h2]
    have hA_det_full : A.det = (-1 : K) ^ (k : ℕ) *
        (∏ r : Fin (N + 1), (x (k.succAbove r) - x k)) *
        (∏ s : Fin (N + 1), (x k - z (s + 1))) *
        (∏ i : Fin n, ∏ j : Fin n, (x i - q * Function.update z 0 (x k) j)) *
        (∏ r : Fin (N + 1), ∏ s : Fin (N + 1), (x (k.succAbove r) - z (s + 1))) *
        (izerginCauchyMatrix q (x ∘ k.succAbove) (fun m ↦ z (m + 1))).det := by
      rw [hA_det, hAk0, hA_sub, Matrix.det_mul, Matrix.det_diagonal, hd'_prod]
      have hq_merge : (∏ i : Fin n, (x i - q * x k)) *
          (∏ i : Fin n, ∏ s : Fin (N + 1), (x i - q * z (s + 1))) =
          ∏ i : Fin n, ∏ j : Fin n, (x i - q * Function.update z 0 (x k) j) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        symm
        rw [Fin.prod_univ_succ]
        simp [Function.update_self]
      calc (-1 : K) ^ (k : ℕ) *
            ((∏ r : Fin (N + 1), (x (k.succAbove r) - x k)) *
              (∏ i : Fin n, (x i - q * x k))) *
            ((izerginCauchyMatrix q (x ∘ k.succAbove) (fun m ↦ z (m + 1))).det *
              ((∏ s : Fin (N + 1), (x k - z (s + 1))) *
                (∏ r : Fin (N + 1), ∏ s : Fin (N + 1), (x (k.succAbove r) - z (s + 1))) *
                (∏ i : Fin n, ∏ s : Fin (N + 1), (x i - q * z (s + 1)))))
          = (-1 : K) ^ (k : ℕ) * (∏ r : Fin (N + 1), (x (k.succAbove r) - x k)) *
              (∏ s : Fin (N + 1), (x k - z (s + 1))) *
              ((∏ i : Fin n, (x i - q * x k)) *
                (∏ i : Fin n, ∏ s : Fin (N + 1), (x i - q * z (s + 1)))) *
              (∏ r : Fin (N + 1), ∏ s : Fin (N + 1), (x (k.succAbove r) - z (s + 1))) *
              (izerginCauchyMatrix q (x ∘ k.succAbove) (fun m ↦ z (m + 1))).det := by ring
        _ = _ := by rw [hq_merge]
    have hCg_xk : (C.det).eval (x k) =
        (-1 : K) ^ (N + 1) * (∏ s : Fin (N + 1), (x k - z (s + 1))) *
          (Vx * Vz_tail) * P.eval (x k) := by
      rw [hCg, Polynomial.eval_mul, Polynomial.eval_prod]
      dsimp [P]
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      have hneg_z : (∏ s : Fin (N + 1), (z (s + 1) - x k)) =
          (-1 : K) ^ (N + 1) * ∏ s : Fin (N + 1), (x k - z (s + 1)) := by
        simp_rw [show ∀ s : Fin (N + 1), z (s + 1) - x k = -(x k - z (s + 1)) from
          fun s ↦ by ring, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      rw [hneg_z]
      have hvx : Vx ≠ 0 := hVx_ne
      have hvz : Vz_tail ≠ 0 := hVz_tail_ne
      field_simp [hvx, hvz]
    let Vx' := vandermondeProd (x ∘ k.succAbove)
    have hVx' : Vx = (-1 : K) ^ (N + 1 - (k : ℕ)) *
        (∏ r : Fin (N + 1), (x (k.succAbove r) - x k)) * Vx' :=
      vandermondeProd_succAbove x k
    have hVx'_ne : Vx' ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      exact sub_ne_zero.mpr (hx_inj.ne (Fin.succAbove_right_injective.ne
        (Fin.ne_of_lt (Finset.mem_filter.mp hj).2)))
    have hsign_cancel : (-1 : K) ^ (N + 1) * (-1 : K) ^ (N + 1 - (k : ℕ)) =
        (-1 : K) ^ (k : ℕ) := by
      have hk_le : (k : ℕ) ≤ N + 1 := Nat.le_of_lt_succ k.2
      rw [← pow_add]
      have hpar : N + 1 + (N + 1 - (k : ℕ)) = (k : ℕ) + 2 * (N + 1 - (k : ℕ)) := by omega
      rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have hxz_k_ne : (∏ s : Fin (N + 1), (x k - z (s + 1))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ hxz k s.succ
    have hxx_k_ne : (∏ r : Fin (N + 1), (x (k.succAbove r) - x k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦
        sub_ne_zero.mpr (hx_inj.ne (Fin.succAbove_ne k r))
    have hEq : (-1 : K) ^ (k : ℕ) * (∏ r : Fin (N + 1), (x (k.succAbove r) - x k)) *
        (∏ s : Fin (N + 1), (x k - z (s + 1))) * (Vx' * Vz_tail) * P.eval (x k) =
        (-1 : K) ^ (k : ℕ) * (∏ r : Fin (N + 1), (x (k.succAbove r) - x k)) *
        (∏ s : Fin (N + 1), (x k - z (s + 1))) *
        ((∏ i : Fin n, ∏ j : Fin n, (x i - q * Function.update z 0 (x k) j)) *
          ((∏ r : Fin (N + 1), ∏ s : Fin (N + 1), (x (k.succAbove r) - z (s + 1))) *
            (izerginCauchyMatrix q (x ∘ k.succAbove) (fun m ↦ z (m + 1))).det)) := by
      have hCe_eq := hC_eval (x k)
      change (C.det).eval (x k) = A.det at hCe_eq
      rw [hCg_xk, hVx', hA_det_full] at hCe_eq
      calc (-1 : K) ^ (k : ℕ) * (∏ r : Fin (N + 1), (x (k.succAbove r) - x k)) *
            (∏ s : Fin (N + 1), (x k - z (s + 1))) * (Vx' * Vz_tail) * P.eval (x k)
          = (-1 : K) ^ (N + 1) * (∏ s : Fin (N + 1), (x k - z (s + 1))) *
              ((-1 : K) ^ (N + 1 - (k : ℕ)) *
                (∏ r : Fin (N + 1), (x (k.succAbove r) - x k)) * Vx' * Vz_tail) *
              P.eval (x k) := by
            rw [← hsign_cancel]; ring
        _ = _ := by rw [hCe_eq]; ring
    have hP_xk := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero (k : ℕ)
      (by simp : (-1 : K) ≠ 0)) hxx_k_ne) hxz_k_ne) (by
      simpa only [mul_assoc] using hEq)
    rw [izerginDetFormula_def]
    change P.eval (x k) =
      (∏ i : Fin n, ∏ j : Fin n, (x i - q * Function.update z 0 (x k) j)) *
        (((∏ r : Fin (N + 1), ∏ s : Fin (N + 1), (x (k.succAbove r) - z (s + 1))) /
          (Vx' * Vz_tail)) *
          (izerginCauchyMatrix q (x ∘ k.succAbove) (fun m ↦ z (m + 1))).det)
    have hvx' : Vx' ≠ 0 := hVx'_ne
    have hvz' : Vz_tail ≠ 0 := hVz_tail_ne
    apply mul_left_cancel₀ (mul_ne_zero hvx' hvz')
    rw [← mul_assoc] at hP_xk
    rw [hP_xk]
    field_simp [hvx', hvz']

private theorem izerginDetFormula_zero {K : Type*} [Field K] (q : K)
    (x : Fin 0 → K) (z : ℕ → K) :
    izerginDetFormula q x z = 1 := by
  rw [izerginDetFormula_def]
  simp [Matrix.det_isEmpty]

private theorem izerginDetFormula_one {K : Type*} [Field K] (q : K)
    (x : Fin 1 → K) (z : ℕ → K) (hxz : x 0 - z 0 ≠ 0) :
    izerginDetFormula q x z = (1 - q) * z 0 / (x 0 - q * z 0) := by
  rw [izerginDetFormula_def]
  have hv1 : (∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (fun j : Fin 1 ↦ i < j),
      (x i - x j)) = 1 := by
    simp [Fin.eq_zero]
  have hv2 : (∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (fun j : Fin 1 ↦ i < j),
      (z j - z i)) = 1 := by
    simp [Fin.eq_zero]
  rw [hv1, hv2, one_mul, div_one, Matrix.det_fin_one, izerginCauchyMatrix_apply]
  simp only [Fintype.prod_unique, Fin.default_eq_zero, Fin.val_zero]
  field_simp [hxz]

private theorem izerginDet_eq_dwpf_of_admissible {K : Type*} [Field K] (q : K) :
    ∀ {N : ℕ} (x : Fin (N + 1) → K) (z : ℕ → K),
      (∀ i : Fin (N + 1), x i ≠ 0) →
      Function.Injective x →
      (∀ i j : Fin (N + 1), i ≠ j → z i ≠ z j) →
      (∀ i j : Fin (N + 1), x i - q * x j ≠ 0) →
      (∀ i j : Fin (N + 1), x i - z j ≠ 0) →
      (∀ i j : Fin (N + 1), x i - q * z j ≠ 0) →
      izerginDetFormula q x z = sixVertexDWPF q x z
  | 0, x, z, _, _, _, _, hxz, _ => by
    rw [izerginDetFormula_one q x z (hxz 0 0), sixVertexDWPF_one]
  | N + 1, x, z, hx0, hx_inj, hz_inj, hxqx, hxz, hqxz => by
    classical
    obtain ⟨PZ, hPZ_deg, hPZ_z0, hPZ_zero, hPZ_xk⟩ :=
      izerginDetFormula_poly_and_rec q x z hx_inj hz_inj hxz hqxz
    obtain ⟨PF, hPF_deg, hPF_eval⟩ := sixVertexDWPFNorm_isPoly_z0 q x z
    let Δ : Polynomial K := PZ - PF
    let pts : Finset K := insert 0 (Finset.image x Finset.univ)
    have h0_not_mem : (0 : K) ∉ Finset.image x Finset.univ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hx0
    have hcard : pts.card = N + 3 := by
      rw [Finset.card_insert_of_notMem h0_not_mem,
        Finset.card_image_of_injective _ hx_inj,
        Finset.card_univ, Fintype.card_fin]
    have heval : ∀ r ∈ pts, Δ.eval r = 0 := fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr_img
      · rw [Polynomial.eval_sub, hPZ_zero, hPF_eval 0 (fun i ↦ by simpa using hx0 i),
          sixVertexDWPFNorm_def, sixVertexDWPF_eval_zero, mul_zero, sub_self]
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr_img
        have hPFk : PF.eval (x k) = (∏ i : Fin (N + 2), ∏ j : Fin (N + 2),
              (x i - q * Function.update z 0 (x k) j)) *
            sixVertexDWPF q (x ∘ k.succAbove) (fun m ↦ z (m + 1)) := by
          rw [hPF_eval (x k) (fun i ↦ hxqx i k), sixVertexDWPFNorm_def,
            sixVertexDWPF_rec_at q x z k (fun i j _ ↦ hxqx i j)
              (fun i ↦ hxqx i k) (fun i j ↦ hqxz i j.succ)]
        have ih_k := izerginDet_eq_dwpf_of_admissible q (x ∘ k.succAbove) (fun m ↦ z (m + 1))
          (fun i ↦ hx0 _) (hx_inj.comp Fin.succAbove_right_injective)
          (fun i j hij ↦ hz_inj i.succ j.succ (fun h ↦ hij (Fin.succ_inj.mp h)))
          (fun i j ↦ hxqx _ _) (fun i j ↦ hxz _ j.succ) (fun i j ↦ hqxz _ j.succ)
        simp [Δ, hPZ_xk k, hPFk, ih_k]
    have hΔ0 : Δ = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Δ pts heval
      (lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans (max_le hPZ_deg hPF_deg))
        (by omega))
    have hz0_eq := congrArg (Polynomial.eval (z 0)) (sub_eq_zero.mp hΔ0)
    rw [hPZ_z0, hPF_eval (z 0) (fun i ↦ hqxz i 0), Function.update_eq_self 0 z,
      sixVertexDWPFNorm_def] at hz0_eq
    exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr
      fun j _ ↦ hqxz i j) hz0_eq

/-- Izergin determinant formula for the six-vertex domain-wall partition function (`N ≥ 0`). -/
theorem sixVertexDWPF_eq_izerginDet {K : Type*} [Field K] {N : ℕ} (q : K)
    (x : Fin N → K) (z : ℕ → K)
    (hx0 : ∀ i : Fin N, x i ≠ 0)
    (hx_inj : Function.Injective x)
    (hz_inj : ∀ i j : Fin N, i ≠ j → z i ≠ z j)
    (hxqx : ∀ i j : Fin N, x i - q * x j ≠ 0)
    (hxz : ∀ i j : Fin N, x i - z j ≠ 0)
    (hqxz : ∀ i j : Fin N, x i - q * z j ≠ 0) :
    sixVertexDWPF q x z = izerginDetFormula q x z := by
  cases N with
  | zero => rw [sixVertexDWPF_zero, izerginDetFormula_zero]
  | succ M =>
    exact (izerginDet_eq_dwpf_of_admissible q x z hx0 hx_inj hz_inj hxqx hxz hqxz).symm

end KorepinProof

/-! ### 4. Concrete rational witness -/

section Witnesses

/-- Concrete non-degenerate `N = 2` rational witness verifying the admissibility hypotheses and
non-vanishing equality `sixVertexDWPF q x z = izerginDetFormula q x z` at `q = 1 / 3`,
`x = ![5, 7]`, and `z k = 2 ^ k`. -/
theorem izerginDet_rat_witness :
    let q : ℚ := 1 / 3
    let x : Fin 2 → ℚ := ![5, 7]
    let z : ℕ → ℚ := fun k ↦ (2 : ℚ) ^ k
    (∀ i : Fin 2, x i ≠ 0) ∧
      Function.Injective x ∧
      (∀ i j : Fin 2, i ≠ j → z i ≠ z j) ∧
      (∀ i j : Fin 2, x i - q * x j ≠ 0) ∧
      (∀ i j : Fin 2, x i - z j ≠ 0) ∧
      (∀ i j : Fin 2, x i - q * z j ≠ 0) ∧
      sixVertexDWPF q x z = izerginDetFormula q x z ∧
      izerginDetFormula q x z ≠ 0 := by
  dsimp only
  have hx0 : ∀ i : Fin 2, (![5, 7] : Fin 2 → ℚ) i ≠ 0 := by
    intro i; fin_cases i <;> norm_num
  have hx_inj : Function.Injective (![5, 7] : Fin 2 → ℚ) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢
  have hz_inj : ∀ i j : Fin 2, i ≠ j → (2 : ℚ) ^ (i : ℕ) ≠ (2 : ℚ) ^ (j : ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hxqx : ∀ i j : Fin 2,
      (![5, 7] : Fin 2 → ℚ) i - (1 / 3 : ℚ) * (![5, 7] : Fin 2 → ℚ) j ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hxz : ∀ i j : Fin 2, (![5, 7] : Fin 2 → ℚ) i - (2 : ℚ) ^ (j : ℕ) ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  have hqxz : ∀ i j : Fin 2,
      (![5, 7] : Fin 2 → ℚ) i - (1 / 3 : ℚ) * (2 : ℚ) ^ (j : ℕ) ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨hx0, hx_inj, hz_inj, hxqx, hxz, hqxz,
    sixVertexDWPF_eq_izerginDet (1 / 3 : ℚ) ![5, 7] (fun k ↦ (2 : ℚ) ^ k)
      hx0 hx_inj hz_inj hxqx hxz hqxz, ?_⟩
  rw [izerginDetFormula_def, Matrix.det_fin_two]
  have hflt0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
  have hflt1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
  simp only [izerginCauchyMatrix_apply, Fin.prod_univ_two, hflt0, hflt1, Finset.prod_singleton,
    Finset.prod_empty, Fin.val_zero, Fin.val_one]
  norm_num

end Witnesses

end Combinatorics
