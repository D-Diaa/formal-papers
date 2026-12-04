/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classification of Elliptic and Twisted Endoscopic Groups for Unitary Groups

Elliptic & twisted endoscopic groups, parity $L$-embeddings, $\mathrm{Out}_G(H)$, weights
$\iota(G,H)$, Satake functoriality, transitivity, Kottwitz signs, low-rank cases, and sharpness
counterexamples for $\mathrm{U}_n$ under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) (Rogawski 1990; Kottwitz–Shelstad 1999; Labesse 1999, 2011; Mok 2015; Kottwitz 1983).
-/

public noncomputable section
open Complex Matrix Polynomial
open scoped BigOperators MatrixGroups
namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
private lemma ueg_uCases (u : ℤˣ) : u = 1 ∨ u = -1 :=
  (Int.isUnit_iff.mp u.isUnit).imp Units.ext Units.ext
private lemma ueg_uMulSelf (u : ℤˣ) : u * u = 1 := by rcases ueg_uCases u with rfl | rfl <;> simp
private lemma ueg_uNegNeOne : (-1 : ℤˣ) ≠ 1 := fun h ↦ absurd (congrArg Units.val h) (by norm_num)
private lemma ueg_uCastSq (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases ueg_uCases u with rfl | rfl <;> norm_num
private lemma ueg_negPowSq (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
private lemma ueg_negPowSub {m k : ℕ} (h : k ≤ m) :
    (-1 : ℂ) ^ (m - k) = (-1 : ℂ) ^ m * (-1 : ℂ) ^ k :=
  calc (-1 : ℂ) ^ (m - k) = (-1 : ℂ) ^ (m - k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by
        rw [ueg_negPowSq, mul_one]
    _ = (-1 : ℂ) ^ m * (-1 : ℂ) ^ k := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
/-- Canonical inclusion $\mathbb{Z}^\times \hookrightarrow \mathbb{C}^\times$. -/
@[expose] def intSignUnit (u : ℤˣ) : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom u
private lemma ueg_signMul (u v : ℤˣ) : intSignUnit (u * v) = intSignUnit u * intSignUnit v :=
  Units.ext (by simp [intSignUnit])
private lemma ueg_coeSignPow (u : ℤˣ) (k : ℕ) :
    ((intSignUnit (u ^ k) : ℂˣ) : ℂ) = (((u : ℤ) : ℂ)) ^ k := by
  change (((u ^ k : ℤˣ) : ℤ) : ℂ) = _
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, Int.cast_mul, ih]

/-! ### §1. Elliptic Endoscopic Splits & Dual Semisimple Elements $s \in \widehat{\mathrm{U}}_n$ -/
/-- Diagonal sign matrix $\mathrm{diag}(\varepsilon) \in M_n(\mathbb{C})$. -/
@[expose] def diagSignMatrix {n : ℕ} (ε : Fin n → ℤˣ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦ ((ε i : ℤ) : ℂ)
/-- Involutive diagonal element $s_\varepsilon \in \widehat{\mathrm{U}}_n$. -/
def diagSignGL {n : ℕ} (ε : Fin n → ℤˣ) : GL (Fin n) ℂ :=
  have hsq : diagSignMatrix ε * diagSignMatrix ε = 1 := by
    rw [diagSignMatrix, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i; exact ueg_uCastSq (ε i)
  ⟨diagSignMatrix ε, diagSignMatrix ε, hsq, hsq⟩
/-- Multiplicity $n_1(\varepsilon) = \#\{i \mid \varepsilon_i = +1\}$. -/
@[expose] def posSignCount {n : ℕ} (ε : Fin n → ℤˣ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ ε i = 1).card
/-- Multiplicity $n_2(\varepsilon) = \#\{i \mid \varepsilon_i = -1\}$. -/
@[expose] def negSignCount {n : ℕ} (ε : Fin n → ℤˣ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ ε i = -1).card
private lemma ueg_filtNeg {n : ℕ} (ε : Fin n → ℤˣ) :
    (Finset.univ.filter fun i : Fin n ↦ ε i = -1) = Finset.univ.filter (fun i ↦ ¬ (ε i = 1)) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases ueg_uCases (ε i) with h | h <;> simp [h, ueg_uNegNeOne.symm]
/-- Eigenvalue multiplicity partition $n_1(\varepsilon) + n_2(\varepsilon) = n$. -/
theorem posSignCount_add_negSignCount {n : ℕ} (ε : Fin n → ℤˣ) :
    posSignCount ε + negSignCount ε = n := by
  unfold posSignCount negSignCount
  rw [ueg_filtNeg, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
/-- Involutivity, self-inverse property, determinant, and trace of `diagSignGL ε`. -/
theorem diagSignGL_sq_and_det {n : ℕ} (ε : Fin n → ℤˣ) :
    diagSignGL ε * diagSignGL ε = 1 ∧ (diagSignGL ε)⁻¹ = diagSignGL ε ∧
      (diagSignGL ε : Matrix (Fin n) (Fin n) ℂ).det = (-1 : ℂ) ^ negSignCount ε ∧
      (diagSignGL ε : Matrix (Fin n) (Fin n) ℂ).trace =
        (posSignCount ε : ℂ) - (negSignCount ε : ℂ) :=
  have hsq : diagSignGL ε * diagSignGL ε = 1 := Units.ext (diagSignGL ε).val_inv
  ⟨hsq, inv_eq_of_mul_eq_one_right hsq, by
    change (diagSignMatrix ε).det = _; rw [diagSignMatrix, Matrix.det_diagonal,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ ε i = -1),
      Finset.prod_congr rfl (fun i hi ↦ show ((ε i : ℤ) : ℂ) = -1 by
        rw [(Finset.mem_filter.mp hi).2]; norm_num), Finset.prod_const,
      Finset.prod_eq_one fun i hi ↦ by
        rw [(ueg_uCases (ε i)).resolve_right (Finset.mem_filter.mp hi).2]; norm_num, mul_one]; rfl,
   by change (diagSignMatrix ε).trace = _; rw [diagSignMatrix, Matrix.trace_diagonal,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ ε i = 1), ← ueg_filtNeg,
      Finset.sum_congr rfl fun i hi ↦ show ((ε i : ℤ) : ℂ) = 1 by
        rw [(Finset.mem_filter.mp hi).2]; norm_num,
      Finset.sum_congr rfl fun i hi ↦ show ((ε i : ℤ) : ℂ) = -1 by
        rw [(Finset.mem_filter.mp hi).2]; norm_num, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, posSignCount, negSignCount]; ring⟩
/-- Weyl $S_n$-action: $(\sigma \cdot \varepsilon)_i = \varepsilon_{\sigma^{-1} i}$. -/
@[expose] def weylConjSign {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ) : Fin n → ℤˣ :=
  fun i ↦ ε (σ⁻¹ i)
/-- Central involution $-I_n \in Z(\widehat{\mathrm{U}}_n)^\Gamma$ on sign vectors. -/
@[expose] def centralNegSign {n : ℕ} (ε : Fin n → ℤˣ) : Fin n → ℤˣ := fun i ↦ -ε i
private def ueg_pMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if σ j = i then 1 else 0
private lemma ueg_pMatMul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    ueg_pMat σ * ueg_pMat τ = ueg_pMat (σ * τ) := by
  ext i k; simp only [Matrix.mul_apply, ueg_pMat, Matrix.of_apply, Equiv.Perm.coe_mul,
    Function.comp_apply]
  rw [Finset.sum_eq_single (τ k) (fun _ _ hj ↦ by simp [Ne.symm hj]) (by simp)]
  simp only [↓reduceIte, mul_one]; rfl
/-- Permutation matrix $P_\sigma \in \mathrm{GL}_n(\mathbb{C})$. -/
def permMatrixGL {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) ℂ :=
  have h1 : ueg_pMat (1 : Equiv.Perm (Fin n)) = 1 := by
    ext i j; simp [ueg_pMat, Matrix.one_apply, eq_comm]
  ⟨ueg_pMat σ, ueg_pMat σ⁻¹, by rw [ueg_pMatMul, mul_inv_cancel, h1],
    by rw [ueg_pMatMul, inv_mul_cancel, h1]⟩
/-- Weyl conjugation: $P_\sigma s_\varepsilon P_\sigma^{-1} = s_{\sigma\varepsilon}$. -/
theorem diagSignMatrix_permConj {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ) :
    permMatrixGL σ * diagSignGL ε * (permMatrixGL σ)⁻¹ = diagSignGL (weylConjSign σ ε) := by
  apply Units.ext
  change ueg_pMat σ * diagSignMatrix ε * ueg_pMat σ⁻¹ = diagSignMatrix (weylConjSign σ ε)
  ext i k; simp only [Matrix.mul_apply, ueg_pMat, diagSignMatrix, Matrix.diagonal_apply,
    Matrix.of_apply, weylConjSign]
  rw [Finset.sum_eq_single (σ⁻¹ k)
      (fun _ _ hj ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj), mul_zero]) (by simp),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one,
    Finset.sum_eq_single (σ⁻¹ k)
      (fun _ _ hj ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), mul_zero]) (by simp),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  by_cases hik : i = k <;> simp [hik, eq_comm]
/-- Two sign vectors lie in the same $S_n$-orbit iff they have equal $+1$ multiplicity. -/
theorem exists_perm_eq_iff_posSignCount_eq {n : ℕ} (ε₁ ε₂ : Fin n → ℤˣ) :
    (∃ σ : Equiv.Perm (Fin n), weylConjSign σ ε₁ = ε₂) ↔ posSignCount ε₁ = posSignCount ε₂ := by
  classical
  refine ⟨fun ⟨σ, hσ⟩ ↦ Finset.card_bij (fun i _ ↦ σ i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hσ, weylConjSign, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        exact (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ σ.injective h) (fun j hj ↦ ⟨σ⁻¹ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have := (Finset.mem_filter.mp hj).2; rwa [← hσ, weylConjSign] at this⟩,
        Equiv.apply_symm_apply σ j⟩), fun hcard ↦ ?_⟩
  have hP : Fintype.card {i : Fin n // ε₁ i = 1} = Fintype.card {i : Fin n // ε₂ i = 1} := by
    simpa only [Fintype.card_subtype, posSignCount] using hcard
  have hN : Fintype.card {i : Fin n // ε₁ i ≠ 1} = Fintype.card {i : Fin n // ε₂ i ≠ 1} := by
    have hs : ∀ ε : Fin n → ℤˣ, Fintype.card {i // ε i = 1} + Fintype.card {i // ε i ≠ 1} = n :=
      fun ε ↦ by simpa only [Fintype.card_subtype] using
        (Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun i : Fin n ↦ ε i = 1)).trans (by simp)
    have := hs ε₁; have := hs ε₂; omega
  let eP := Fintype.equivOfCardEq hP; let eN := Fintype.equivOfCardEq hN
  refine ⟨(Equiv.sumCompl (fun i : Fin n ↦ ε₁ i = 1)).symm.trans
      ((Equiv.sumCongr eP eN).trans (Equiv.sumCompl (fun i : Fin n ↦ ε₂ i = 1))), funext fun j ↦ ?_⟩
  change ε₁ (Equiv.sumCompl _ (Sum.map eP.symm eN.symm ((Equiv.sumCompl _).symm j))) = _
  by_cases hj : ε₂ j = 1
  · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin n ↦ ε₂ i = 1) hj]
    exact (eP.symm ⟨j, hj⟩).2.trans hj.symm
  · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin n ↦ ε₂ i = 1) hj]
    exact ((ueg_uCases _).resolve_left (eN.symm ⟨j, hj⟩).2).trans
      ((ueg_uCases (ε₂ j)).resolve_left hj).symm
/-- Central negation $-I_n$ negates `diagSignMatrix` and swaps $(n_1, n_2)$. -/
theorem diagSignMatrix_centralNeg {n : ℕ} (ε : Fin n → ℤˣ) :
    diagSignMatrix (centralNegSign ε) = (-1 : ℂ) • diagSignMatrix ε ∧
      posSignCount (centralNegSign ε) = negSignCount ε ∧
      negSignCount (centralNegSign ε) = posSignCount ε :=
  ⟨by ext i j; by_cases h : i = j <;> simp [diagSignMatrix, centralNegSign, h],
   by unfold posSignCount negSignCount centralNegSign; congr 1; ext i; simp [neg_eq_iff_eq_neg],
   by unfold posSignCount negSignCount centralNegSign; congr 1; ext i; simp [neg_eq_iff_eq_neg]⟩
/-- Canonical sign vector $(+1^{n_1}, -1^{n_2})$. -/
@[expose] def canonicalSignVec (n₁ n₂ : ℕ) : Fin (n₁ + n₂) → ℤˣ :=
  fun i ↦ match finSumFinEquiv.symm i with | Sum.inl _ => 1 | Sum.inr _ => -1
/-- Canonical dual semisimple element $s_{n_1, n_2} = \mathrm{diag}(I_{n_1}, -I_{n_2})$. -/
def canonicalDualSemisimple (n₁ n₂ : ℕ) : GL (Fin (n₁ + n₂)) ℂ :=
  diagSignGL (canonicalSignVec n₁ n₂)
/-- Eigenspace multiplicities of `canonicalSignVec n₁ n₂` are $(n_1, n_2)$. -/
theorem posSignCount_canonicalSignVec (n₁ n₂ : ℕ) :
    posSignCount (canonicalSignVec n₁ n₂) = n₁ ∧ negSignCount (canonicalSignVec n₁ n₂) = n₂ := by
  have hp : posSignCount (canonicalSignVec n₁ n₂) = n₁ :=
    ((Finset.card_bij (fun (a : Fin n₁) _ ↦ Fin.castAdd n₂ a)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change canonicalSignVec n₁ n₂ (finSumFinEquiv (Sum.inl a)) = 1; simp [canonicalSignVec]⟩)
      (fun _ _ _ _ h ↦ Fin.castAdd_injective n₁ n₂ h) (fun j hj ↦ by
        obtain ⟨a | _, rfl⟩ := finSumFinEquiv.surjective j
        · exact ⟨a, Finset.mem_univ _, rfl⟩
        · exact absurd (by simpa [canonicalSignVec] using (Finset.mem_filter.mp hj).2)
            ueg_uNegNeOne)).symm).trans (by simp)
  have := posSignCount_add_negSignCount (canonicalSignVec n₁ n₂); exact ⟨hp, by omega⟩
/-- Block-diagonal matrix embedding $M_{n_1} \times M_{n_2} \to M_{n_1 + n_2}$. -/
@[expose] def blockDiagMat {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₁) ℂ)
    (B : Matrix (Fin n₂) (Fin n₂) ℂ) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)
private lemma ueg_bdMul {n₁ n₂ : ℕ} (A₁ A₂ : Matrix (Fin n₁) (Fin n₁) ℂ)
    (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) ℂ) :
    blockDiagMat A₁ B₁ * blockDiagMat A₂ B₂ = blockDiagMat (A₁ * A₂) (B₁ * B₂) := by
  dsimp only [blockDiagMat]; rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm _, Matrix.fromBlocks_multiply]; simp
private lemma ueg_bdOne (n₁ n₂ : ℕ) :
    blockDiagMat (1 : Matrix (Fin n₁) (Fin n₁) ℂ) (1 : Matrix (Fin n₂) (Fin n₂) ℂ) = 1 := by
  rw [blockDiagMat, Matrix.fromBlocks_one]; ext i j; simp [Matrix.one_apply]
private lemma ueg_bdInj {n₁ n₂ : ℕ} {A₁ A₂ : Matrix (Fin n₁) (Fin n₁) ℂ}
    {B₁ B₂ : Matrix (Fin n₂) (Fin n₂) ℂ} (h : blockDiagMat A₁ B₁ = blockDiagMat A₂ B₂) :
    A₁ = A₂ ∧ B₁ = B₂ :=
  ⟨Matrix.ext fun i j ↦ by
      simpa [blockDiagMat] using congrFun (congrFun h (Fin.castAdd n₂ i)) (Fin.castAdd n₂ j),
   Matrix.ext fun i j ↦ by
      simpa [blockDiagMat] using congrFun (congrFun h (Fin.natAdd n₁ i)) (Fin.natAdd n₁ j)⟩
private lemma ueg_bdDiag {n₁ n₂ : ℕ} (d₁ : Fin n₁ → ℂ) (d₂ : Fin n₂ → ℂ) :
    blockDiagMat (Matrix.diagonal d₁) (Matrix.diagonal d₂) = Matrix.diagonal
      (fun i ↦ match finSumFinEquiv.symm i with | Sum.inl a => d₁ a | Sum.inr b => d₂ b) := by
  have hne : ∀ (a : Fin n₁) (b : Fin n₂), Fin.castAdd n₂ a ≠ Fin.natAdd n₁ b := fun _ _ h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  ext i j; obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j
  · simp [blockDiagMat, Matrix.diagonal_apply, (Fin.castAdd_injective n₁ n₂).eq_iff]
  · simp [blockDiagMat, hne i₁ j₂]
  · simp [blockDiagMat, (hne j₁ i₂).symm]
  · simp [blockDiagMat, Matrix.diagonal_apply, (Fin.natAdd_injective n₂ n₁).eq_iff]
/-- Block-diagonal homomorphism $\mathrm{GL}_{n_1}\times\mathrm{GL}_{n_2}\to\mathrm{GL}_n$. -/
def blockDiagGLPair (n₁ n₂ : ℕ) : GL (Fin n₁) ℂ × GL (Fin n₂) ℂ →* GL (Fin (n₁ + n₂)) ℂ :=
  ⟨⟨fun p ↦ ⟨blockDiagMat p.1.1 p.2.1, blockDiagMat p.1.2 p.2.2,
      by rw [ueg_bdMul, p.1.val_inv, p.2.val_inv, ueg_bdOne],
      by rw [ueg_bdMul, p.1.inv_val, p.2.inv_val, ueg_bdOne]⟩,
    Units.ext (ueg_bdOne n₁ n₂)⟩, fun p q ↦ Units.ext (ueg_bdMul p.1.1 q.1.1 p.2.1 q.2.1).symm⟩
/-- $A$ commutes with $s_{n_1, n_2}$ iff its off-diagonal blocks vanish. -/
theorem commute_canonicalDualSemisimple_iff {n₁ n₂ : ℕ}
    (A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) :
    A * (canonicalDualSemisimple n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) =
        (canonicalDualSemisimple n₁ n₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) * A ↔
      (∀ (i : Fin n₁) (j : Fin n₂), A (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0) ∧
      (∀ (i : Fin n₂) (j : Fin n₁), A (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0) := by
  have hz : ∀ z : ℂ, -z = z → z = 0 := fun z h ↦
    (mul_eq_zero.mp (by rw [show (2 : ℂ) * z = z - (-z) by ring, h, sub_self])).resolve_left
      (by norm_num)
  refine ⟨fun h ↦ ⟨fun i j ↦ hz _ (by
      simpa [canonicalDualSemisimple, diagSignGL, diagSignMatrix, Matrix.mul_diagonal,
        Matrix.diagonal_mul, canonicalSignVec] using
        congrFun (congrFun h (Fin.castAdd n₂ i)) (Fin.natAdd n₁ j)),
    fun i j ↦ hz _ (by
      simpa [canonicalDualSemisimple, diagSignGL, diagSignMatrix, Matrix.mul_diagonal,
        Matrix.diagonal_mul, canonicalSignVec] using
        (congrFun (congrFun h (Fin.natAdd n₁ i)) (Fin.castAdd n₂ j)).symm)⟩, fun ⟨h12, h21⟩ ↦ ?_⟩
  ext i j; obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [canonicalDualSemisimple, diagSignGL, diagSignMatrix, Matrix.mul_diagonal,
      Matrix.diagonal_mul, canonicalSignVec, h12, h21]
/-- **Exact Dual Centralizer Splitting**: $\mathrm{GL}_{n_1}\times\mathrm{GL}_{n_2} \simeq Z(s)$. -/
def centralizerBlockEquiv (n₁ n₂ : ℕ) : (GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) ≃*
    Subgroup.centralizer ({canonicalDualSemisimple n₁ n₂} : Set (GL (Fin (n₁ + n₂)) ℂ)) := by
  let s := canonicalDualSemisimple n₁ n₂
  let b₁ (M : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) : Matrix (Fin n₁) (Fin n₁) ℂ :=
    Matrix.of fun i j ↦ M (Fin.castAdd n₂ i) (Fin.castAdd n₂ j)
  let b₂ (M : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) : Matrix (Fin n₂) (Fin n₂) ℂ :=
    Matrix.of fun i j ↦ M (Fin.natAdd n₁ i) (Fin.natAdd n₁ j)
  have hblk : ∀ g ∈ Subgroup.centralizer ({s} : Set (GL (Fin (n₁ + n₂)) ℂ)),
      g.val = blockDiagMat (b₁ g.val) (b₂ g.val) := fun g hg ↦ by
    obtain ⟨h12, h21⟩ := (commute_canonicalDualSemisimple_iff g.val).mp
      (congrArg Units.val (hg s rfl)).symm
    ext i j; obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;> simp [b₁, b₂, blockDiagMat, h12, h21]
  have hinvM : ∀ (g : Subgroup.centralizer ({s} : Set (GL (Fin (n₁ + n₂)) ℂ))),
      (b₁ g.1.1 * b₁ (g.1⁻¹).1 = 1 ∧ b₂ g.1.1 * b₂ (g.1⁻¹).1 = 1) ∧
      (b₁ (g.1⁻¹).1 * b₁ g.1.1 = 1 ∧ b₂ (g.1⁻¹).1 * b₂ g.1.1 = 1) := fun g ↦
    have hgi := Subgroup.inv_mem (Subgroup.centralizer ({s} : Set _)) g.2
    ⟨ueg_bdInj (by
      rw [← ueg_bdMul, ← hblk g.1 g.2, ← hblk g.1⁻¹ hgi, ueg_bdOne]; exact g.1.val_inv),
     ueg_bdInj (by
      rw [← ueg_bdMul, ← hblk g.1⁻¹ hgi, ← hblk g.1 g.2, ueg_bdOne]; exact g.1.inv_val)⟩
  exact ⟨⟨fun p ↦ ⟨blockDiagGLPair n₁ n₂ p, fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst hy; apply Units.ext
      exact ((commute_canonicalDualSemisimple_iff (blockDiagMat p.1.1 p.2.1)).mpr
        ⟨fun _ _ ↦ by simp [blockDiagMat], fun _ _ ↦ by simp [blockDiagMat]⟩).symm⟩,
    fun g ↦ (⟨b₁ g.1.1, b₁ (g.1⁻¹).1, (hinvM g).1.1, (hinvM g).2.1⟩,
      ⟨b₂ g.1.1, b₂ (g.1⁻¹).1, (hinvM g).1.2, (hinvM g).2.2⟩),
    fun p ↦ Prod.ext (Units.ext (Matrix.ext fun _ _ ↦ by simp [b₁, blockDiagGLPair, blockDiagMat]))
      (Units.ext (Matrix.ext fun _ _ ↦ by simp [b₂, blockDiagGLPair, blockDiagMat])),
    fun g ↦ Subtype.ext (Units.ext (hblk g.1 g.2).symm)⟩,
    fun p q ↦ Subtype.ext (map_mul (blockDiagGLPair n₁ n₂) p q)⟩
/-- Equivalence of sign vectors modulo $S_n$ and $\{\pm I_n\}$. -/
@[expose] def EndoscopicSignEquiv (n : ℕ) (ε₁ ε₂ : Fin n → ℤˣ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (z : ℤˣ), ∀ i, ε₂ i = z * ε₁ (σ⁻¹ i)
/-- Setoid of involutive diagonal elements in $\widehat{\mathrm{U}}_n$ modulo $S_n, \{\pm I_n\}$. -/
@[expose] def endoscopicSignSetoid (n : ℕ) : Setoid (Fin n → ℤˣ) :=
  ⟨EndoscopicSignEquiv n, ⟨fun _ ↦ ⟨1, 1, fun _ ↦ by simp⟩,
    fun ⟨σ, z, h⟩ ↦ ⟨σ⁻¹, z, fun i ↦ by
      have hi := h (σ i); rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hi
      rw [inv_inv, hi, ← mul_assoc, ueg_uMulSelf, one_mul]⟩,
    fun ⟨σ, z₁, h₁⟩ ⟨τ, z₂, h₂⟩ ↦ ⟨τ * σ, z₂ * z₁, fun i ↦ by
      rw [h₂ i, h₁ (τ⁻¹ i), mul_assoc, _root_.mul_inv_rev, Equiv.Perm.coe_mul,
        Function.comp_apply]⟩⟩⟩
/-- **Elliptic Endoscopic Classes for $\mathrm{U}_n$**. -/
@[expose] def EllipticEndoscopicClass (n : ℕ) : Type := Quotient (endoscopicSignSetoid n)
/-- Ordered endoscopic rank splits $\{(n_1, n_2) \mid n_1 + n_2 = n\}$. -/
@[expose] def orderedEndoscopicSplits (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1)).image fun k ↦ (n - k, k)
/-- Unordered endoscopic rank representatives $\{(n_1, n_2) \mid n_1+n_2=n, n_2 \le n_1\}$. -/
@[expose] def unorderedEndoscopicReps (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n / 2 + 1)).image fun k ↦ (n - k, k)
/-- `EndoscopicSignEquiv` holds iff $\min(n_1, n_2) = \min(n_1', n_2')$. -/
theorem endoscopicSignEquiv_iff_min_eq {n : ℕ} (ε₁ ε₂ : Fin n → ℤˣ) :
    EndoscopicSignEquiv n ε₁ ε₂ ↔
      min (posSignCount ε₁) (negSignCount ε₁) = min (posSignCount ε₂) (negSignCount ε₂) := by
  have hs1 := posSignCount_add_negSignCount ε₁; have hs2 := posSignCount_add_negSignCount ε₂
  refine ⟨fun ⟨σ, z, h⟩ ↦ ?_, fun hmin ↦ ?_⟩
  · rcases ueg_uCases z with rfl | rfl
    · have := (exists_perm_eq_iff_posSignCount_eq ε₁ ε₂).mp
        ⟨σ, funext fun i ↦ by rw [h i, one_mul]; rfl⟩; omega
    · have hp := (exists_perm_eq_iff_posSignCount_eq (centralNegSign ε₁) ε₂).mp
        ⟨σ, funext fun i ↦ by rw [h i]; simp [weylConjSign, centralNegSign]⟩
      rw [(diagSignMatrix_centralNeg ε₁).2.1] at hp; omega
  · rcases (by omega : posSignCount ε₁ = posSignCount ε₂ ∨ negSignCount ε₁ = posSignCount ε₂) with
      hpos | hneg
    · obtain ⟨σ, hσ⟩ := (exists_perm_eq_iff_posSignCount_eq ε₁ ε₂).mpr hpos
      exact ⟨σ, 1, fun i ↦ by rw [one_mul, ← hσ]; rfl⟩
    · obtain ⟨σ, hσ⟩ := (exists_perm_eq_iff_posSignCount_eq (centralNegSign ε₁) ε₂).mpr
        (by rw [(diagSignMatrix_centralNeg ε₁).2.1, hneg])
      exact ⟨σ, -1, fun i ↦ by simpa [weylConjSign, centralNegSign] using (congrFun hσ i).symm⟩
private lemma ueg_posCast {n a b : ℕ} (hab : a + b = n) :
    posSignCount (fun i : Fin n ↦ canonicalSignVec a b (Fin.cast hab.symm i)) = a ∧
      negSignCount (fun i : Fin n ↦ canonicalSignVec a b (Fin.cast hab.symm i)) = b :=
  have hp : posSignCount (fun i : Fin n ↦ canonicalSignVec a b (Fin.cast hab.symm i)) = a :=
    (Finset.card_bij (fun i _ ↦ Fin.cast hab.symm i) (fun _ hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
      (fun j hj ↦ ⟨Fin.cast hab j, by simpa using hj, by simp⟩)).trans
      (posSignCount_canonicalSignVec a b).1
  ⟨hp, by have := posSignCount_add_negSignCount (fun i : Fin n ↦
    canonicalSignVec a b (Fin.cast hab.symm i)); omega⟩
/-- **Exact Classification Bijection**: elliptic endoscopic classes biject with unordered splits. -/
def ellipticClassEquivUnordered (n : ℕ) :
    EllipticEndoscopicClass n ≃ {p : ℕ × ℕ // p.1 + p.2 = n ∧ p.2 ≤ p.1} where
  toFun := Quotient.lift
    (fun ε ↦ ⟨(max (posSignCount ε) (negSignCount ε), min (posSignCount ε) (negSignCount ε)),
      by rw [max_add_min, posSignCount_add_negSignCount], min_le_max⟩)
    (fun ε₁ ε₂ h ↦ Subtype.ext <| by
      have hm := (endoscopicSignEquiv_iff_min_eq ε₁ ε₂).mp h
      have := posSignCount_add_negSignCount ε₁; have := posSignCount_add_negSignCount ε₂
      dsimp only; exact Prod.ext (by omega) hm)
  invFun p := Quotient.mk (endoscopicSignSetoid n)
    (fun i ↦ canonicalSignVec p.1.1 p.1.2 (Fin.cast p.2.1.symm i))
  left_inv q := Quotient.inductionOn q fun ε ↦ Quotient.sound <| by
    change EndoscopicSignEquiv n _ _; rw [endoscopicSignEquiv_iff_min_eq]
    have hc := ueg_posCast
      ((max_add_min (posSignCount ε) (negSignCount ε)).trans (posSignCount_add_negSignCount ε))
    dsimp only [Quotient.lift_mk]; rw [hc.1, hc.2]; exact min_eq_right min_le_max
  right_inv := fun ⟨⟨a, b⟩, hab, hba⟩ ↦ Subtype.ext <| by
    have hc := ueg_posCast hab
    change (max (posSignCount _) (negSignCount _), min (posSignCount _) (negSignCount _)) = (a, b)
    rw [hc.1, hc.2]; exact Prod.ext (max_eq_left hba) (min_eq_right hba)
/-- **Cardinality**: $|\mathcal{E}_{\mathrm{ell}}(\mathrm{U}_n)| = \lfloor n/2 \rfloor + 1$. -/
theorem card_ellipticEndoscopicClass (n : ℕ) :
    Nat.card (EllipticEndoscopicClass n) = n / 2 + 1 ∧
      (unorderedEndoscopicReps n).card = n / 2 + 1 ∧ (orderedEndoscopicSplits n).card = n + 1 :=
  have hc : ∀ m, ((Finset.range m).image fun k ↦ (n - k, k)).card = m := fun m ↦ by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), Finset.card_range]
  ⟨by rw [Nat.card_congr ((ellipticClassEquivUnordered n).trans
      ⟨fun p ↦ ⟨p.1.2, by have := p.2.1; have := p.2.2; omega⟩,
       fun (k : Fin (n / 2 + 1)) ↦ ⟨(n - k.1, k.1), by omega, by omega⟩,
       fun ⟨⟨_, _⟩, hab, _⟩ ↦ Subtype.ext (Prod.ext (by dsimp; omega) rfl),
       fun _ ↦ Fin.ext rfl⟩), Nat.card_fin], hc _, hc _⟩
/-- Principal elliptic endoscopic class $(n, 0)$ of $\mathrm{U}_n$, represented by $s = I_n$. -/
@[expose] def principalEndoscopicClass (n : ℕ) : EllipticEndoscopicClass n :=
  Quotient.mk (endoscopicSignSetoid n) (fun _ ↦ 1)
/-- $s_\varepsilon$ represents the principal class $(n, 0)$ iff $\varepsilon$ is constant. -/
theorem eq_principalEndoscopicClass_iff {n : ℕ} (ε : Fin n → ℤˣ) :
    Quotient.mk (endoscopicSignSetoid n) ε = principalEndoscopicClass n ↔
      (∀ i j : Fin n, ε i = ε j) := by
  rw [principalEndoscopicClass, Quotient.eq]; change EndoscopicSignEquiv n ε (fun _ ↦ 1) ↔ _
  rw [endoscopicSignEquiv_iff_min_eq]
  have h1 : posSignCount (fun _ : Fin n ↦ (1 : ℤˣ)) = n := by simp [posSignCount]
  have h2 : negSignCount (fun _ : Fin n ↦ (1 : ℤˣ)) = 0 := by
    have := posSignCount_add_negSignCount (fun _ : Fin n ↦ (1 : ℤˣ)); omega
  rw [h1, h2, min_eq_right (Nat.zero_le n)]
  have hz : ∀ u : ℤˣ, (Finset.univ.filter fun m : Fin n ↦ ε m = u).card = 0 →
      ∀ i j : Fin n, ε i = ε j := fun u hu i j ↦ by
    have hne : ∀ k, ε k ≠ u := fun k hk ↦ (Finset.filter_eq_empty_iff.mp
      (Finset.card_eq_zero.mp hu)) (Finset.mem_univ k) hk
    rcases ueg_uCases u with rfl | rfl
    · rw [(ueg_uCases (ε i)).resolve_left (hne i), (ueg_uCases (ε j)).resolve_left (hne j)]
    · rw [(ueg_uCases (ε i)).resolve_right (hne i), (ueg_uCases (ε j)).resolve_right (hne j)]
  refine ⟨fun hm ↦ (min_eq_iff.mp hm).elim (fun h ↦ hz 1 h.1) (fun h ↦ hz (-1) h.1), fun hc ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos; · simp [posSignCount]
  rcases ueg_uCases (ε ⟨0, hpos⟩) with hv | hv
  · have : negSignCount ε = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun i _ ↦ by rw [(hc i _).trans hv]; exact ueg_uNegNeOne.symm); omega
  · have : posSignCount ε = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun i _ ↦ by rw [(hc i _).trans hv]; exact ueg_uNegNeOne); omega
/-- Elliptic endoscopic split $(n_1, n_2, \kappa)$ for $\mathrm{U}_n$. -/
@[ext]
structure UnitaryEndoscopicSplit (n : ℕ) where
  /-- First block rank $n_1$. -/
  n₁ : ℕ
  /-- Second block rank $n_2$. -/
  n₂ : ℕ
  /-- Partition $n_1 + n_2 = n$. -/
  sum_eq : n₁ + n₂ = n
  /-- Ambient base-change sign $\kappa \in \{\pm 1\}$. -/
  kappa : ℤˣ
/-- First Labesse–Rogawski parity sign $\kappa_1 = \kappa (-1)^{n_2}$. -/
@[expose] def UnitaryEndoscopicSplit.κ₁ {n : ℕ} (S : UnitaryEndoscopicSplit n) : ℤˣ :=
  S.kappa * (-1 : ℤˣ) ^ S.n₂
/-- Second Labesse–Rogawski parity sign $\kappa_2 = \kappa (-1)^{n_1}$. -/
@[expose] def UnitaryEndoscopicSplit.κ₂ {n : ℕ} (S : UnitaryEndoscopicSplit n) : ℤˣ :=
  S.kappa * (-1 : ℤˣ) ^ S.n₁
/-- Canonical split from $(n_1, n_2)$ and ambient sign $\kappa$. -/
@[expose] def UnitaryEndoscopicSplit.mkCanonical (n₁ n₂ : ℕ) (κ : ℤˣ := 1) :
    UnitaryEndoscopicSplit (n₁ + n₂) := ⟨n₁, n₂, rfl, κ⟩
/-- Swapping $(n_1, n_2) \leftrightarrow (n_2, n_1)$ (multiplication of $s$ by $-I_n$). -/
@[expose] def UnitaryEndoscopicSplit.swap {n : ℕ} (S : UnitaryEndoscopicSplit n) :
    UnitaryEndoscopicSplit n := ⟨S.n₂, S.n₁, by rw [add_comm, S.sum_eq], S.kappa⟩
/-- Principal-split predicate ($n_1 = 0$ or $n_2 = 0$). -/
@[expose] def UnitaryEndoscopicSplit.IsPrincipal {n : ℕ} (S : UnitaryEndoscopicSplit n) : Prop :=
  S.n₁ = 0 ∨ S.n₂ = 0
/-- Parity product $\kappa_1 \kappa_2 = (-1)^n$, swap involutivity, and class invariance. -/
theorem UnitaryEndoscopicSplit.swap_and_parity {n : ℕ} (S : UnitaryEndoscopicSplit n) :
    S.κ₁ * S.κ₂ = (-1 : ℤˣ) ^ n ∧ S.swap.swap = S ∧ (S.swap = S ↔ S.n₁ = S.n₂) ∧
      Quotient.mk (endoscopicSignSetoid n) (fun i ↦ canonicalSignVec S.n₂ S.n₁
          (Fin.cast (by rw [add_comm]; exact S.sum_eq.symm) i)) =
        Quotient.mk (endoscopicSignSetoid n)
          (fun i ↦ canonicalSignVec S.n₁ S.n₂ (Fin.cast S.sum_eq.symm i)) :=
  ⟨by unfold UnitaryEndoscopicSplit.κ₁ UnitaryEndoscopicSplit.κ₂
      rw [mul_mul_mul_comm, ueg_uMulSelf, one_mul, ← pow_add, add_comm, S.sum_eq],
   by cases S; rfl,
   ⟨fun h ↦ (congrArg UnitaryEndoscopicSplit.n₁ h).symm,
    fun h ↦ UnitaryEndoscopicSplit.ext h.symm h rfl⟩,
   Quotient.sound <| by
     change EndoscopicSignEquiv n _ _; rw [endoscopicSignEquiv_iff_min_eq]
     have hc1 := ueg_posCast (show S.n₂ + S.n₁ = n by rw [add_comm]; exact S.sum_eq)
     have hc2 := ueg_posCast S.sum_eq; rw [hc1.1, hc1.2, hc2.1, hc2.2, min_comm]⟩
/-! ### §2. Twisted Endoscopy for $(\mathrm{GL}_n, \theta)$ & Parity-Character $L$-Embeddings -/
/-- Alternating anti-diagonal pinning matrix $(J_n)_{i,j} = (-1)^i \delta_{j, i^{\mathrm{rev}}}$. -/
@[expose] def altAntiDiagMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if j = i.rev then (-1 : ℂ) ^ i.val else 0
/-- Transpose, square, and orthogonality identities for $J_n$. -/
theorem altAntiDiagMat_transpose_and_sq (n : ℕ) :
    (altAntiDiagMat n)ᵀ = ((-1 : ℂ) ^ (n - 1)) • altAntiDiagMat n ∧
      altAntiDiagMat n * altAntiDiagMat n = ((-1 : ℂ) ^ (n - 1)) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      altAntiDiagMat n * (altAntiDiagMat n)ᵀ = 1 ∧ (altAntiDiagMat n)ᵀ * altAntiDiagMat n = 1 := by
  have htr : (altAntiDiagMat n)ᵀ = ((-1 : ℂ) ^ (n - 1)) • altAntiDiagMat n := by
    ext i j; by_cases h : j = i.rev
    · subst h; simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, altAntiDiagMat,
        Matrix.of_apply, Fin.rev_rev, ↓reduceIte, Fin.val_rev,
        show n - (i.val + 1) = n - 1 - i.val by omega]
      exact ueg_negPowSub (Nat.le_sub_one_of_lt i.isLt)
    · simp [altAntiDiagMat, h, show i ≠ j.rev from fun hi ↦ h (by rw [hi, Fin.rev_rev])]
  have hsq : altAntiDiagMat n * altAntiDiagMat n =
      ((-1 : ℂ) ^ (n - 1)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i k; simp only [Matrix.mul_apply, altAntiDiagMat, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    rw [Finset.sum_eq_single i.rev (fun _ _ hj ↦ by simp [hj]) (by simp)]
    simp only [↓reduceIte, Fin.rev_rev]
    by_cases hik : k = i
    · subst hik; simp [← pow_add, show k.val + (n - (k.val + 1)) = n - 1 by omega]
    · simp [hik, Ne.symm hik]
  exact ⟨htr, hsq, by rw [htr, Matrix.mul_smul, hsq, smul_smul, ueg_negPowSq, one_smul],
    by rw [htr, Matrix.smul_mul, hsq, smul_smul, ueg_negPowSq, one_smul]⟩
/-- Pinning matrix $J_n \in \mathrm{GL}_n(\mathbb{C})$ with $J_n^{-1} = J_n^{\mathsf{T}}$. -/
def altAntiDiagGL (n : ℕ) : GL (Fin n) ℂ := ⟨altAntiDiagMat n, (altAntiDiagMat n)ᵀ,
  (altAntiDiagMat_transpose_and_sq n).2.2.1, (altAntiDiagMat_transpose_and_sq n).2.2.2⟩
private def ueg_invTAut (n : ℕ) : MulAut (GL (Fin n) ℂ) :=
  let f (g : GL (Fin n) ℂ) : GL (Fin n) ℂ := ⟨g.invᵀ, g.valᵀ,
    by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]⟩
  ⟨⟨f, f, fun g ↦ Units.ext (Matrix.transpose_transpose g.val),
    fun g ↦ Units.ext (Matrix.transpose_transpose g.val)⟩, fun g₁ g₂ ↦ Units.ext <| by
      change ((g₁ * g₂)⁻¹ : GL (Fin n) ℂ).valᵀ = g₁.invᵀ * g₂.invᵀ
      rw [_root_.mul_inv_rev]; exact Matrix.transpose_mul g₂.inv g₁.inv⟩
/-- **Pinned Outer Involution** $\theta_n(g) = J_n (g^{-1})^{\mathsf{T}} J_n^{-1}$. -/
def dualOuterInvolution (n : ℕ) : MulAut (GL (Fin n) ℂ) :=
  (ueg_invTAut n).trans (MulAut.conj (altAntiDiagGL n))
/-- The pinned outer involution $\theta_n$ is involutive: $\theta_n(\theta_n(g)) = g$. -/
theorem dualOuterInvolution_involutive (n : ℕ) :
    Function.Involutive (dualOuterInvolution n) := fun g ↦ Units.ext <| by
  have hinv : ((dualOuterInvolution n g)⁻¹).val = altAntiDiagMat n * g.valᵀ * (altAntiDiagMat n)ᵀ :=
    congrArg Units.val (show (altAntiDiagGL n * ueg_invTAut n g * (altAntiDiagGL n)⁻¹)⁻¹ =
      altAntiDiagGL n * (ueg_invTAut n g)⁻¹ * (altAntiDiagGL n)⁻¹ by group)
  have hTT : (altAntiDiagMat n)ᵀ * (altAntiDiagMat n)ᵀ =
      ((-1 : ℂ) ^ (n - 1)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    nth_rw 1 [(altAntiDiagMat_transpose_and_sq n).1]
    rw [Matrix.smul_mul, (altAntiDiagMat_transpose_and_sq n).2.2.1]
  change altAntiDiagMat n * ((dualOuterInvolution n g)⁻¹).valᵀ * (altAntiDiagMat n)ᵀ = g.val
  rw [hinv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, show altAntiDiagMat n * (altAntiDiagMat n *
      (g.val * (altAntiDiagMat n)ᵀ)) * (altAntiDiagMat n)ᵀ =
      (altAntiDiagMat n * altAntiDiagMat n) * g.val * ((altAntiDiagMat n)ᵀ * (altAntiDiagMat n)ᵀ)
      by simp only [Matrix.mul_assoc], (altAntiDiagMat_transpose_and_sq n).2.1, hTT,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ueg_negPowSq,
    one_smul]
/-- Diagonal torus element $\mathrm{diag}(t_0, \dots, t_{n-1}) \in \mathrm{GL}_n(\mathbb{C})$. -/
def diagUnitsGL {n : ℕ} (t : Fin n → ℂˣ) : GL (Fin n) ℂ :=
  ⟨Matrix.diagonal fun i ↦ (t i : ℂ), Matrix.diagonal fun i ↦ (((t i)⁻¹ : ℂˣ) : ℂ),
    by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with i; simp,
    by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with i; simp⟩
/-- Diagonal action: $\theta_n(\mathrm{diag}(t)) = \mathrm{diag}(t_{i^{\mathrm{rev}}}^{-1})$. -/
theorem dualOuterInvolution_diagonal {n : ℕ} (t : Fin n → ℂˣ) :
    dualOuterInvolution n (diagUnitsGL t) = diagUnitsGL (fun i ↦ (t i.rev)⁻¹) := Units.ext <| by
  change altAntiDiagMat n * (Matrix.diagonal fun i ↦ (((t i)⁻¹ : ℂˣ) : ℂ))ᵀ *
      (altAntiDiagMat n)ᵀ = Matrix.diagonal fun i ↦ (((t i.rev)⁻¹ : ℂˣ) : ℂ)
  rw [Matrix.diagonal_transpose]; ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, altAntiDiagMat, Matrix.of_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j.rev (fun _ _ hl ↦ by simp [hl]) (by simp),
    Finset.sum_eq_single i.rev (fun _ _ hk ↦ by simp [hk]) (by simp)]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [mul_right_comm, ueg_negPowSq, one_mul]
  · simp [hij, show i.rev ≠ j.rev from fun h ↦ hij (Fin.rev_injective h)]
/-- Scalar matrix $c I_n \in \mathrm{GL}_n(\mathbb{C})$. -/
def dualScalarGL (n : ℕ) (c : ℂˣ) : GL (Fin n) ℂ :=
  ⟨(c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ), ((c⁻¹ : ℂˣ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ),
    by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; simp,
    by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; simp⟩
private lemma ueg_scMul (n : ℕ) (c₁ c₂ : ℂˣ) :
    dualScalarGL n (c₁ * c₂) = dualScalarGL n c₁ * dualScalarGL n c₂ := Units.ext <| by
  change ((c₁ * c₂ : ℂˣ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = ((c₁ : ℂ) • 1) * ((c₂ : ℂ) • 1)
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Units.val_mul]
private lemma ueg_scOne (n : ℕ) : dualScalarGL n 1 = 1 :=
  Units.ext (by change ((1 : ℂˣ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 1; simp)
private lemma ueg_scComm (n : ℕ) (c : ℂˣ) (g : GL (Fin n) ℂ) :
    dualScalarGL n c * g = g * dualScalarGL n c := Units.ext <| by
  change ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * g.val = g.val * ((c : ℂ) • 1); simp
private lemma ueg_outerSc (n : ℕ) (c : ℂˣ) :
    dualOuterInvolution n (dualScalarGL n c) = dualScalarGL n c⁻¹ := Units.ext <| by
  change altAntiDiagMat n * (((c⁻¹ : ℂˣ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))ᵀ *
      (altAntiDiagMat n)ᵀ = ((c⁻¹ : ℂˣ) : ℂ) • 1
  rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, (altAntiDiagMat_transpose_and_sq n).2.2.1]
private lemma ueg_hsc2 (k : ℕ) (c₁ c₂ : ℂˣ) (u v : GL (Fin k) ℂ) :
    dualScalarGL k (c₁ * c₂) * (u * v) = (dualScalarGL k c₁ * u) * (dualScalarGL k c₂ * v) := by
  rw [ueg_scMul, mul_assoc, ← mul_assoc (dualScalarGL k c₂) u, ueg_scComm k c₂ u, mul_assoc,
    ← mul_assoc (dualScalarGL k c₁)]
private lemma ueg_hsc3 (k : ℕ) (c₁ c₂ c₃ : ℂˣ) (u v : GL (Fin k) ℂ) :
    dualScalarGL k (c₁ * c₂ * c₃) * (u * v) = (dualScalarGL k c₁ * u) *
      (dualScalarGL k c₂ * v) * dualScalarGL k c₃ := by
  rw [ueg_scMul, mul_assoc, ueg_scComm k c₃ (u * v), ← mul_assoc, ueg_hsc2]
/-- **Block Endoscopic Intertwiner** $w_{n_1,n_2} = \mathrm{diag}(J_{n_1},J_{n_2}) J_n^{-1}$. -/
def blockEndoscopicIntertwiner (n₁ n₂ : ℕ) : GL (Fin (n₁ + n₂)) ℂ :=
  blockDiagGLPair n₁ n₂ (altAntiDiagGL n₁, altAntiDiagGL n₂) * (altAntiDiagGL (n₁ + n₂))⁻¹
/-- **Intertwining Law**: $w\theta_n(B(g_1,g_2))w^{-1} = B(\theta_{n_1}g_1,\theta_{n_2}g_2)$. -/
theorem blockEndoscopicIntertwiner_intertwines (n₁ n₂ : ℕ)
    (g₁ : GL (Fin n₁) ℂ) (g₂ : GL (Fin n₂) ℂ) :
    blockEndoscopicIntertwiner n₁ n₂ *
        dualOuterInvolution (n₁ + n₂) (blockDiagGLPair n₁ n₂ (g₁, g₂)) *
        (blockEndoscopicIntertwiner n₁ n₂)⁻¹ =
      blockDiagGLPair n₁ n₂ (dualOuterInvolution n₁ g₁, dualOuterInvolution n₂ g₂) := by
  let B := blockDiagGLPair n₁ n₂ (altAntiDiagGL n₁, altAntiDiagGL n₂)
  have hinvT : ueg_invTAut (n₁ + n₂) (blockDiagGLPair n₁ n₂ (g₁, g₂)) =
      blockDiagGLPair n₁ n₂ (ueg_invTAut n₁ g₁, ueg_invTAut n₂ g₂) := Units.ext <| by
    change (blockDiagMat g₁.inv g₂.inv)ᵀ = blockDiagMat g₁.invᵀ g₂.invᵀ
    ext i j; obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;> simp [blockDiagMat]
  rw [show blockEndoscopicIntertwiner n₁ n₂ *
      dualOuterInvolution (n₁ + n₂) (blockDiagGLPair n₁ n₂ (g₁, g₂)) *
      (blockEndoscopicIntertwiner n₁ n₂)⁻¹ = B * ueg_invTAut (n₁ + n₂)
        (blockDiagGLPair n₁ n₂ (g₁, g₂)) * B⁻¹ by
      simp only [B, blockEndoscopicIntertwiner, dualOuterInvolution, MulEquiv.trans_apply,
        MulAut.conj_apply]; group, hinvT, ← map_inv, ← map_mul, ← map_mul]; rfl
/-- **Parity-Shift Cocycle**: $w \theta_n(w) = \mathrm{diag}((-1)^{n_2} I, (-1)^{n_1} I)$. -/
theorem blockEndoscopicIntertwiner_mul_outer (n₁ n₂ : ℕ) :
    blockEndoscopicIntertwiner n₁ n₂ *
        dualOuterInvolution (n₁ + n₂) (blockEndoscopicIntertwiner n₁ n₂) =
      blockDiagGLPair n₁ n₂ (dualScalarGL n₁ (intSignUnit ((-1 : ℤˣ) ^ n₂)),
        dualScalarGL n₂ (intSignUnit ((-1 : ℤˣ) ^ n₁))) := by
  let B := blockDiagGLPair n₁ n₂ (altAntiDiagGL n₁, altAntiDiagGL n₂)
  let J := altAntiDiagGL (n₁ + n₂); let M := altAntiDiagMat
  have horth : ueg_invTAut (n₁ + n₂) (B * J⁻¹) = B * J⁻¹ := Units.ext <| by
    change ((B * J⁻¹)⁻¹).valᵀ = blockDiagMat (M n₁) (M n₂) * (M (n₁ + n₂))ᵀ
    rw [show ((B * J⁻¹)⁻¹).val = M (n₁ + n₂) * blockDiagMat (M n₁)ᵀ (M n₂)ᵀ by
      rw [_root_.mul_inv_rev, inv_inv]; rfl, Matrix.transpose_mul]; congr 1
    ext i j; obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;> simp [blockDiagMat]
  have hsq_inv : ((J * J)⁻¹ : GL (Fin (n₁ + n₂)) ℂ).val = ((-1 : ℂ) ^ (n₁ + n₂ - 1)) • 1 := by
    have hv : (J * J).val = ((-1 : ℂ) ^ (n₁ + n₂ - 1)) • 1 :=
      (altAntiDiagMat_transpose_and_sq _).2.1
    rw [inv_eq_of_mul_eq_one_right (Units.ext (by
      change (J * J).val * (J * J).val = 1; rw [hv, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, ueg_negPowSq, one_smul])), hv]
  apply Units.ext; rw [show blockEndoscopicIntertwiner n₁ n₂ *
      dualOuterInvolution (n₁ + n₂) (blockEndoscopicIntertwiner n₁ n₂) =
      blockDiagGLPair n₁ n₂ (altAntiDiagGL n₁ * altAntiDiagGL n₁,
        altAntiDiagGL n₂ * altAntiDiagGL n₂) * (J * J)⁻¹ by
    change (B * J⁻¹) * (J * ueg_invTAut (n₁ + n₂) (B * J⁻¹) * J⁻¹) = _
    rw [horth, show (B * J⁻¹) * (J * (B * J⁻¹) * J⁻¹) = (B * B) * (J⁻¹ * J⁻¹) by group,
      ← _root_.mul_inv_rev, ← map_mul]; rfl]
  change blockDiagMat (M n₁ * M n₁) (M n₂ * M n₂) * ((J * J)⁻¹).val =
    blockDiagMat (((intSignUnit ((-1 : ℤˣ) ^ n₂) : ℂˣ) : ℂ) • 1)
      (((intSignUnit ((-1 : ℤˣ) ^ n₁) : ℂˣ) : ℂ) • 1)
  rw [(altAntiDiagMat_transpose_and_sq n₁).2.1, (altAntiDiagMat_transpose_and_sq n₂).2.1, hsq_inv,
    Matrix.mul_smul, Matrix.mul_one]
  simp only [Matrix.smul_one_eq_diagonal, ueg_bdDiag, ← Matrix.diagonal_smul]
  have hexp : ∀ a b : ℕ, 0 < a → (-1 : ℂ) ^ (a + b - 1) * (-1 : ℂ) ^ (a - 1) = (-1 : ℂ) ^ b :=
    fun a b ha ↦ by rw [← pow_add, show (a + b - 1) + (a - 1) = 2 * (a - 1) + b by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  congr 1; funext i; simp only [Pi.smul_apply, smul_eq_mul, ueg_coeSignPow, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one]
  cases finSumFinEquiv.symm i with
  | inl a => exact hexp n₁ n₂ (Nat.pos_of_ne_zero (Fin.pos a).ne')
  | inr b => rw [add_comm n₁ n₂]; exact hexp n₂ n₁ (Nat.pos_of_ne_zero (Fin.pos b).ne')
/-- Quadratic involution $(A, \sigma, \delta_0)$ specifying a relative Weil group. -/
structure QuadWeilInvolution (A : Type*) [CommGroup A] where
  /-- Galois involution $\sigma \in \mathrm{Aut}(A)$. -/
  invAut : MulAut A
  /-- Involutivity $\sigma^2 = 1$. -/
  involutive : Function.Involutive invAut
  /-- Distinguished square $\delta_0 = w_c^2 \in A^\sigma$. -/
  nonNorm : A
  /-- Galois invariance $\sigma(\delta_0) = \delta_0$. -/
  nonNorm_fixed : invAut nonNorm = nonNorm
/-- Relative quadratic Weil group $W_{E/F} = A \cup A \cdot w_c$. -/
@[ext]
structure QuadWeilGroup {A : Type*} [CommGroup A] (I : QuadWeilInvolution A) where
  /-- Base component $a \in A$. -/
  base : A
  /-- Parity bit (`false` for $a$, `true` for $a \cdot w_c$). -/
  isNonTriv : Bool
/-- Multiplication operation on `QuadWeilGroup I`. -/
@[expose] def QuadWeilGroup.mulOp {A : Type*} [CommGroup A] {I : QuadWeilInvolution A}
    (x y : QuadWeilGroup I) : QuadWeilGroup I :=
  match x.isNonTriv, y.isNonTriv with
  | false, b => ⟨x.base * y.base, b⟩
  | true, false => ⟨x.base * I.invAut y.base, true⟩
  | true, true => ⟨x.base * I.invAut y.base * I.nonNorm, false⟩
/-- Group structure on `QuadWeilGroup I`. -/
instance instGroupQuadWeilGroup {A : Type*} [CommGroup A] (I : QuadWeilInvolution A) :
    Group (QuadWeilGroup I) where
  one := ⟨1, false⟩; mul := QuadWeilGroup.mulOp
  inv x := if x.isNonTriv then ⟨(I.invAut x.base)⁻¹ * I.nonNorm⁻¹, true⟩ else ⟨x.base⁻¹, false⟩
  mul_assoc := fun ⟨_, bx⟩ ⟨_, by_⟩ ⟨_, bz⟩ ↦ by
    cases bx <;> cases by_ <;> cases bz <;> exact QuadWeilGroup.ext
      (by change (QuadWeilGroup.mulOp (QuadWeilGroup.mulOp _ _) _).base =
            (QuadWeilGroup.mulOp _ (QuadWeilGroup.mulOp _ _)).base
          simp only [QuadWeilGroup.mulOp, map_mul, I.involutive _, I.nonNorm_fixed]; ac_rfl) rfl
  one_mul := fun ⟨a, bx⟩ ↦ by cases bx <;> exact QuadWeilGroup.ext (one_mul a) rfl
  mul_one := fun ⟨a, bx⟩ ↦ by
    cases bx; · exact QuadWeilGroup.ext (mul_one a) rfl
    exact QuadWeilGroup.ext (by change a * I.invAut 1 = a; simp) rfl
  inv_mul_cancel := fun ⟨a, bx⟩ ↦ by
    cases bx; · exact QuadWeilGroup.ext (inv_mul_cancel a) rfl
    exact QuadWeilGroup.ext (by
      change (I.invAut a)⁻¹ * I.nonNorm⁻¹ * I.invAut a * I.nonNorm = 1
      rw [mul_comm (I.invAut a)⁻¹ I.nonNorm⁻¹, mul_assoc I.nonNorm⁻¹, inv_mul_cancel,
        mul_one, inv_mul_cancel]) rfl
/-- Inclusion $A \hookrightarrow W_{E/F}$. -/
@[expose] def QuadWeilGroup.ofBase {A : Type*} [CommGroup A] (I : QuadWeilInvolution A) :
    A →* QuadWeilGroup I := ⟨⟨fun a ↦ ⟨a, false⟩, rfl⟩, fun _ _ ↦ rfl⟩
/-- Distinguished Frobenius / conjugation generator $w_c = (1, \mathrm{true})$. -/
@[expose] def QuadWeilGroup.frob {A : Type*} [CommGroup A] (I : QuadWeilInvolution A) :
    QuadWeilGroup I := ⟨1, true⟩
/-- Fundamental Weil-group relations: $w_c^2 = \delta_0$ and $w_c a w_c^{-1} = \sigma(a)$. -/
theorem QuadWeilGroup.frob_relations {A : Type*} [CommGroup A] (I : QuadWeilInvolution A) (a : A) :
    QuadWeilGroup.frob I * QuadWeilGroup.frob I = QuadWeilGroup.ofBase I I.nonNorm ∧
      QuadWeilGroup.frob I * QuadWeilGroup.ofBase I a * (QuadWeilGroup.frob I)⁻¹ =
        QuadWeilGroup.ofBase I (I.invAut a) :=
  ⟨QuadWeilGroup.ext (by change 1 * I.invAut 1 * I.nonNorm = I.nonNorm; simp) rfl,
   QuadWeilGroup.ext (by
     change 1 * I.invAut a * I.invAut ((I.invAut 1)⁻¹ * I.nonNorm⁻¹) * I.nonNorm = I.invAut a
     simp [map_inv, I.nonNorm_fixed]) rfl⟩
/-- Generic involutive semidirect product $G \rtimes_\alpha W_{E/F}$ for dual $L$-groups. -/
@[ext]
structure WeilLGroup {G : Type*} [Group G] (α : MulAut G) (hα : Function.Involutive α)
    {A : Type*} [CommGroup A] (I : QuadWeilInvolution A) where
  /-- Connected dual-group component $g \in G$. -/
  dual : G
  /-- Weil-group component $w \in W_{E/F}$. -/
  weil : QuadWeilGroup I
/-- Semidirect-product group structure on `WeilLGroup α hα I`. -/
instance instGroupWeilLGroup {G : Type*} [Group G] (α : MulAut G) (hα : Function.Involutive α)
    {A : Type*} [CommGroup A] (I : QuadWeilInvolution A) : Group (WeilLGroup α hα I) where
  one := ⟨1, 1⟩
  mul x y := ⟨x.dual * (if x.weil.isNonTriv then α y.dual else y.dual), x.weil * y.weil⟩
  inv x := ⟨if x.weil.isNonTriv then α x.dual⁻¹ else x.dual⁻¹, x.weil⁻¹⟩
  mul_assoc := fun ⟨g, ⟨_, bx⟩⟩ ⟨h, ⟨_, by_⟩⟩ ⟨k, ⟨_, _⟩⟩ ↦ by
    cases bx <;> cases by_
    · exact WeilLGroup.ext (mul_assoc g h k) (mul_assoc _ _ _)
    · exact WeilLGroup.ext (mul_assoc g h (α k)) (mul_assoc _ _ _)
    · exact WeilLGroup.ext (by change g * α h * α k = g * α (h * k); rw [map_mul, mul_assoc])
        (mul_assoc _ _ _)
    · exact WeilLGroup.ext (by change g * α h * k = g * α (h * α k); rw [map_mul, hα, mul_assoc])
        (mul_assoc _ _ _)
  one_mul x := WeilLGroup.ext (by change 1 * x.dual = _; exact one_mul _) (one_mul x.weil)
  mul_one x := WeilLGroup.ext (by
    change x.dual * (if x.weil.isNonTriv then α 1 else 1) = _; cases x.weil.isNonTriv <;> simp)
    (mul_one x.weil)
  inv_mul_cancel := fun ⟨g, ⟨a, bx⟩⟩ ↦ by
    cases bx
    · exact WeilLGroup.ext (inv_mul_cancel g) (inv_mul_cancel (⟨a, false⟩ : QuadWeilGroup I))
    · exact WeilLGroup.ext (by change α g⁻¹ * α g = 1; rw [← map_mul, inv_mul_cancel, map_one])
        (inv_mul_cancel (⟨a, true⟩ : QuadWeilGroup I))
/-- Product outer involution $\theta_{n_1} \times \theta_{n_2}$. -/
def prodOuterInvolution (n₁ n₂ : ℕ) : MulAut (GL (Fin n₁) ℂ × GL (Fin n₂) ℂ) :=
  MulEquiv.prodCongr (dualOuterInvolution n₁) (dualOuterInvolution n₂)
/-- Involutivity of `prodOuterInvolution`. -/
theorem prodOuterInvolution_involutive (n₁ n₂ : ℕ) :
    Function.Involutive (prodOuterInvolution n₁ n₂) := fun p ↦
  Prod.ext (dualOuterInvolution_involutive n₁ p.1) (dualOuterInvolution_involutive n₂ p.2)
/-- Factor-swap involution on $\mathrm{GL}_n(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$. -/
def swapOuterInvolution (n : ℕ) : MulAut (GL (Fin n) ℂ × GL (Fin n) ℂ) := MulEquiv.prodComm
/-- Involutivity of `swapOuterInvolution`. -/
theorem swapOuterInvolution_involutive (n : ℕ) :
    Function.Involutive (swapOuterInvolution n) := fun _ ↦ rfl
/-- Langlands dual group ${}^L\mathrm{U}_n = \mathrm{GL}_n(\mathbb{C}) \rtimes_{\theta_n} W$. -/
abbrev UnitaryDualLGroup (n : ℕ) {A : Type*} [CommGroup A] (I : QuadWeilInvolution A) :=
  WeilLGroup (dualOuterInvolution n) (dualOuterInvolution_involutive n) I
/-- Product dual $L$-group ${}^L(\mathrm{U}_{n_1} \times \mathrm{U}_{n_2})$. -/
abbrev UnitaryProdDualLGroup (n₁ n₂ : ℕ) {A : Type*} [CommGroup A] (I : QuadWeilInvolution A) :=
  WeilLGroup (prodOuterInvolution n₁ n₂) (prodOuterInvolution_involutive n₁ n₂) I
/-- Weil-restriction dual $L$-group ${}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)$. -/
abbrev ResGLDualLGroup (n : ℕ) {A : Type*} [CommGroup A] (I : QuadWeilInvolution A) :=
  WeilLGroup (swapOuterInvolution n) (swapOuterInvolution_involutive n) I
/-- **Parity Condition**: $\chi_i\circ\sigma=\chi_i^{-1}$ and $\chi_i(\delta_0)=(-1)^{n_{3-i}}$. -/
@[expose] def IsParityCharPair {A : Type*} [CommGroup A] (I : QuadWeilInvolution A)
    (n₁ n₂ : ℕ) (χ₁ χ₂ : A →* ℂˣ) : Prop :=
  (∀ z : A, χ₁ (I.invAut z) = (χ₁ z)⁻¹) ∧ (∀ z : A, χ₂ (I.invAut z) = (χ₂ z)⁻¹) ∧
    χ₁ I.nonNorm = intSignUnit ((-1 : ℤˣ) ^ n₂) ∧ χ₂ I.nonNorm = intSignUnit ((-1 : ℤˣ) ^ n₁)
/-- **Endoscopic $L$-Embedding** $\xi_{\chi_1,\chi_2}$ into ${}^L\mathrm{U}_{n_1+n_2}$. -/
def unitaryEndoscopicLHom {A : Type*} [CommGroup A] (I : QuadWeilInvolution A)
    (n₁ n₂ : ℕ) (χ₁ χ₂ : A →* ℂˣ) (hχ : IsParityCharPair I n₁ n₂ χ₁ χ₂) :
    UnitaryProdDualLGroup n₁ n₂ I →* UnitaryDualLGroup (n₁ + n₂) I where
  toFun x :=
    let bm := blockDiagGLPair n₁ n₂
      (dualScalarGL n₁ (χ₁ x.weil.base) * x.dual.1, dualScalarGL n₂ (χ₂ x.weil.base) * x.dual.2)
    ⟨if x.weil.isNonTriv then bm * blockEndoscopicIntertwiner n₁ n₂ else bm, x.weil⟩
  map_one' := WeilLGroup.ext (by
    change blockDiagGLPair n₁ n₂ (dualScalarGL n₁ (χ₁ 1) * 1, dualScalarGL n₂ (χ₂ 1) * 1) = 1
    rw [map_one, map_one, ueg_scOne, ueg_scOne, mul_one, mul_one]; exact map_one _) rfl
  map_mul' := fun ⟨⟨g₁, g₂⟩, ⟨a, bx⟩⟩ ⟨⟨h₁, h₂⟩, ⟨b, by_⟩⟩ ↦ by
    obtain ⟨hi₁, hi₂, hδ₁, hδ₂⟩ := hχ
    let S₁ u := dualScalarGL n₁ (χ₁ u); let S₂ u := dualScalarGL n₂ (χ₂ u)
    let B := blockDiagGLPair n₁ n₂; let W := blockEndoscopicIntertwiner n₁ n₂
    let θ := dualOuterInvolution
    have hint : ∀ u₁ u₂, W * θ (n₁ + n₂) (B (u₁, u₂)) = B (θ n₁ u₁, θ n₂ u₂) * W := fun u₁ u₂ ↦ by
      dsimp only [B, W, θ]; rw [← blockEndoscopicIntertwiner_intertwines]; group
    have hmul0 : B (S₁ (a * b) * (g₁ * h₁), S₂ (a * b) * (g₂ * h₂)) =
        B (S₁ a * g₁, S₂ a * g₂) * B (S₁ b * h₁, S₂ b * h₂) := by
      rw [← map_mul]; simp only [S₁, S₂, map_mul χ₁, map_mul χ₂]
      congr 1; exact Prod.ext (ueg_hsc2 _ _ _ _ _) (ueg_hsc2 _ _ _ _ _)
    cases bx <;> cases by_ <;> refine WeilLGroup.ext ?_ rfl
    · exact hmul0
    · exact (congrArg (· * W) hmul0).trans (mul_assoc _ _ _)
    · change B (S₁ (a * I.invAut b) * (g₁ * θ n₁ h₁), S₂ (a * I.invAut b) * (g₂ * θ n₂ h₂)) * W =
        (B (S₁ a * g₁, S₂ a * g₂) * W) * θ (n₁ + n₂) (B (S₁ b * h₁, S₂ b * h₂))
      conv_rhs => rw [mul_assoc, hint, ← mul_assoc, ← map_mul]
      simp only [S₁, S₂, θ, map_mul (dualOuterInvolution n₁), map_mul (dualOuterInvolution n₂),
        ueg_outerSc, map_mul χ₁, map_mul χ₂, hi₁, hi₂]
      congr 2; exact Prod.ext (ueg_hsc2 _ _ _ _ _) (ueg_hsc2 _ _ _ _ _)
    · change B (S₁ (a * I.invAut b * I.nonNorm) * (g₁ * θ n₁ h₁),
          S₂ (a * I.invAut b * I.nonNorm) * (g₂ * θ n₂ h₂)) =
        (B (S₁ a * g₁, S₂ a * g₂) * W) * θ (n₁ + n₂) (B (S₁ b * h₁, S₂ b * h₂) * W)
      rw [map_mul (θ (n₁ + n₂)), show B (S₁ (a * I.invAut b * I.nonNorm) * (g₁ * θ n₁ h₁),
            S₂ (a * I.invAut b * I.nonNorm) * (g₂ * θ n₂ h₂)) = B (S₁ a * g₁, S₂ a * g₂) *
          B (θ n₁ (S₁ b * h₁), θ n₂ (S₂ b * h₂)) * (W * θ (n₁ + n₂) W) by
        rw [show W * θ (n₁ + n₂) W = B _ from blockEndoscopicIntertwiner_mul_outer n₁ n₂,
          ← map_mul, ← map_mul]
        simp only [S₁, S₂, θ, map_mul (dualOuterInvolution n₁), map_mul (dualOuterInvolution n₂),
          ueg_outerSc, map_mul χ₁, map_mul χ₂, hi₁, hi₂, hδ₁, hδ₂]
        congr 1; exact Prod.ext (ueg_hsc3 _ _ _ _ _ _) (ueg_hsc3 _ _ _ _ _ _),
        ← mul_assoc, mul_assoc _ _ W, ← hint]; group
/-- Injectivity and Weil-projection compatibility of `unitaryEndoscopicLHom`. -/
theorem unitaryEndoscopicLHom_injective {A : Type*} [CommGroup A] (I : QuadWeilInvolution A)
    (n₁ n₂ : ℕ) (χ₁ χ₂ : A →* ℂˣ) (hχ : IsParityCharPair I n₁ n₂ χ₁ χ₂) :
    Function.Injective (unitaryEndoscopicLHom I n₁ n₂ χ₁ χ₂ hχ) ∧
      ∀ x, (unitaryEndoscopicLHom I n₁ n₂ χ₁ χ₂ hχ x).weil = x.weil :=
  ⟨fun x y hxy ↦ by
    have hw : x.weil = y.weil := congrArg (fun z : UnitaryDualLGroup (n₁ + n₂) I ↦ z.weil) hxy
    have hm := congrArg (fun z : UnitaryDualLGroup (n₁ + n₂) I ↦ z.dual) hxy
    dsimp only [unitaryEndoscopicLHom, MonoidHom.coe_mk, OneHom.coe_mk] at hm; rw [hw] at hm
    cases hy : y.weil.isNonTriv <;> simp only [hy, ↓reduceIte] at hm
    · obtain ⟨h1, h2⟩ := ueg_bdInj (congrArg Units.val hm)
      exact WeilLGroup.ext (Prod.ext (mul_left_cancel (Units.ext h1))
        (mul_left_cancel (Units.ext h2))) hw
    · obtain ⟨h1, h2⟩ := ueg_bdInj (congrArg Units.val (mul_right_cancel hm))
      exact WeilLGroup.ext (Prod.ext (mul_left_cancel (Units.ext h1))
        (mul_left_cancel (Units.ext h2))) hw, fun _ ↦ rfl⟩
/-- **Necessity of Labesse–Rogawski Parity**: any $L$-homomorphism ($n_1,n_2>0$) forces parity. -/
theorem unitaryEndoscopicLHom_parity_necessary {A : Type*} [CommGroup A]
    (I : QuadWeilInvolution A) {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (χ₁ χ₂ : A →* ℂˣ)
    (ξ : UnitaryProdDualLGroup n₁ n₂ I →* UnitaryDualLGroup (n₁ + n₂) I)
    (hBase : ∀ a : A, ξ ⟨(1, 1), QuadWeilGroup.ofBase I a⟩ =
      ⟨blockDiagGLPair n₁ n₂ (dualScalarGL n₁ (χ₁ a), dualScalarGL n₂ (χ₂ a)),
        QuadWeilGroup.ofBase I a⟩)
    (hFrob : ξ ⟨(1, 1), QuadWeilGroup.frob I⟩ =
      ⟨blockEndoscopicIntertwiner n₁ n₂, QuadWeilGroup.frob I⟩) :
    IsParityCharPair I n₁ n₂ χ₁ χ₂ := by
  let B := blockDiagGLPair n₁ n₂; let W := blockEndoscopicIntertwiner n₁ n₂
  let S₁ := dualScalarGL n₁; let S₂ := dualScalarGL n₂; let θ := dualOuterInvolution
  let f : UnitaryProdDualLGroup n₁ n₂ I := ⟨(1, 1), QuadWeilGroup.frob I⟩
  let o (a : A) : UnitaryProdDualLGroup n₁ n₂ I := ⟨(1, 1), QuadWeilGroup.ofBase I a⟩
  have extSc : ∀ c₁ c₂ d₁ d₂ : ℂˣ, B (S₁ c₁, S₂ c₂) = B (S₁ d₁, S₂ d₂) → c₁ = d₁ ∧ c₂ = d₂ :=
    fun _ _ _ _ heq ↦ let ⟨h1, h2⟩ := ueg_bdInj (congrArg Units.val heq)
      ⟨Units.ext (by simpa [S₁, dualScalarGL] using congrFun (congrFun h1 ⟨0, hn₁⟩) ⟨0, hn₁⟩),
       Units.ext (by simpa [S₂, dualScalarGL] using congrFun (congrFun h2 ⟨0, hn₂⟩) ⟨0, hn₂⟩)⟩
  have hsq := congrArg (fun x ↦ (ξ x).dual) (WeilLGroup.ext
    (by change (1, 1) * prodOuterInvolution n₁ n₂ (1, 1) = (1, 1); simp)
    (QuadWeilGroup.frob_relations I 1).1 : f * f = o I.nonNorm)
  rw [map_mul, hFrob, hBase] at hsq
  change W * θ (n₁ + n₂) W = B (S₁ _, S₂ _) at hsq
  rw [show W * θ (n₁ + n₂) W = B _ from blockEndoscopicIntertwiner_mul_outer n₁ n₂] at hsq
  obtain ⟨hδ₁, hδ₂⟩ := extSc _ _ _ _ hsq.symm
  have hconj : ∀ z : A, χ₁ (I.invAut z) = (χ₁ z)⁻¹ ∧ χ₂ (I.invAut z) = (χ₂ z)⁻¹ := fun z ↦ by
    have hm := congrArg (fun x ↦ (ξ x).dual) (WeilLGroup.ext
      (by change (1, 1) * prodOuterInvolution n₁ n₂ (1, 1) = (1, 1) * (1, 1); simp)
      (eq_mul_inv_iff_mul_eq.mp (QuadWeilGroup.frob_relations I z).2.symm).symm :
      f * o z = o (I.invAut z) * f)
    rw [map_mul, map_mul, hFrob, hBase, hBase] at hm
    change W * θ (n₁ + n₂) (B (S₁ (χ₁ z), S₂ (χ₂ z))) = B (S₁ _, S₂ _) * W at hm
    have hc : B (θ n₁ (S₁ (χ₁ z)), θ n₂ (S₂ (χ₂ z))) =
        B (S₁ (χ₁ (I.invAut z)), S₂ (χ₂ (I.invAut z))) := by
      rw [show B (θ n₁ _, θ n₂ _) = W * θ (n₁ + n₂) (B _) * W⁻¹ from
        (blockEndoscopicIntertwiner_intertwines n₁ n₂ _ _).symm, hm]; group
    rw [ueg_outerSc, ueg_outerSc] at hc; exact extSc _ _ _ _ hc.symm
  exact ⟨fun z ↦ (hconj z).1, fun z ↦ (hconj z).2, hδ₁, hδ₂⟩
/-- Base-change twist character: $\mu(\sigma(z)) = \mu(z)^{-1}$, $\mu(\delta_0) = \kappa$. -/
@[expose] def IsBaseChangeTwistChar {A : Type*} [CommGroup A] (I : QuadWeilInvolution A)
    (κ : ℤˣ) (μ : A →* ℂˣ) : Prop :=
  (∀ z : A, μ (I.invAut z) = (μ z)⁻¹) ∧ μ I.nonNorm = intSignUnit κ
/-- Base-change $L$-embedding $\eta_{\mu,\kappa}$ for $\mathrm{U}_n$. -/
def unitaryBaseChangeLHom {A : Type*} [CommGroup A] (I : QuadWeilInvolution A)
    (n : ℕ) (κ : ℤˣ) (μ : A →* ℂˣ) (hμ : IsBaseChangeTwistChar I κ μ) :
    UnitaryDualLGroup n I →* ResGLDualLGroup n I where
  toFun x := ⟨(dualScalarGL n (μ x.weil.base) * x.dual,
    (if x.weil.isNonTriv then dualScalarGL n (intSignUnit κ) else 1) *
      (dualScalarGL n (μ x.weil.base)⁻¹ * dualOuterInvolution n x.dual)), x.weil⟩
  map_one' := WeilLGroup.ext (Prod.ext
    (by change dualScalarGL n (μ 1) * 1 = 1; simp [ueg_scOne])
    (by change 1 * (dualScalarGL n (μ 1)⁻¹ * dualOuterInvolution n 1) = 1; simp [ueg_scOne])) rfl
  map_mul' := fun ⟨g, ⟨a, bx⟩⟩ ⟨h, ⟨b, by_⟩⟩ ↦ by
    obtain ⟨hinv, hδ⟩ := hμ; set κC := intSignUnit κ
    let S u := dualScalarGL n u; let θ := dualOuterInvolution n
    have hκ : κC⁻¹ = κC := inv_eq_of_mul_eq_one_right (Units.ext (ueg_uCastSq κ))
    have h1 : S (μ (a * b)) * (g * h) = (S (μ a) * g) * (S (μ b) * h) := by
      rw [map_mul μ]; exact ueg_hsc2 _ _ _ _ _
    cases bx <;> cases by_ <;> refine WeilLGroup.ext (Prod.ext ?_ ?_) rfl
    · exact h1
    · change 1 * (S (μ (a * b))⁻¹ * θ (g * h)) = (1 * (S (μ a)⁻¹ * θ g)) * (1 * (S (μ b)⁻¹ * θ h))
      rw [one_mul, one_mul, one_mul, map_mul μ, mul_inv, map_mul θ]; exact ueg_hsc2 _ _ _ _ _
    · exact h1
    · change S κC * (S (μ (a * b))⁻¹ * θ (g * h)) =
        (1 * (S (μ a)⁻¹ * θ g)) * (S κC * (S (μ b)⁻¹ * θ h))
      rw [one_mul, map_mul μ, mul_inv, map_mul θ, ueg_hsc2, ← mul_assoc (S κC), ueg_scComm n κC,
        mul_assoc]
    · change S (μ (a * I.invAut b)) * (g * θ h) = (S (μ a) * g) * (1 * (S (μ b)⁻¹ * θ h))
      rw [one_mul, map_mul μ, hinv]; exact ueg_hsc2 _ _ _ _ _
    · change S κC * (S (μ (a * I.invAut b))⁻¹ * θ (g * θ h)) =
        (S κC * (S (μ a)⁻¹ * θ g)) * (S (μ b) * h)
      rw [map_mul μ, hinv, mul_inv, inv_inv, map_mul θ, dualOuterInvolution_involutive n h,
        ueg_hsc2, ← mul_assoc]
    · change S (μ (a * I.invAut b * I.nonNorm)) * (g * θ h) =
        (S (μ a) * g) * (S κC * (S (μ b)⁻¹ * θ h))
      dsimp only [S]
      rw [map_mul μ, map_mul μ, hinv, hδ, mul_comm (μ a * (μ b)⁻¹) κC, ueg_scMul,
        mul_assoc (dualScalarGL n κC), ueg_hsc2, ← mul_assoc (dualScalarGL n κC),
        ueg_scComm n κC, mul_assoc]
    · change 1 * (S (μ (a * I.invAut b * I.nonNorm))⁻¹ * θ (g * θ h)) =
        (S κC * (S (μ a)⁻¹ * θ g)) * (S (μ b) * h)
      dsimp only [S]
      rw [one_mul, map_mul μ, map_mul μ, hinv, hδ, mul_inv, mul_inv, inv_inv, hκ, map_mul θ,
        dualOuterInvolution_involutive n h, mul_comm ((μ a)⁻¹ * μ b) κC, ueg_scMul, mul_assoc,
        ueg_hsc2, ← mul_assoc]
/-- **Composite Base-Change**: injectivity of $\eta_{\mu,\kappa}$ and shifted parity signs. -/
theorem baseChangeLHom_comp_endoscopicLHom {A : Type*} [CommGroup A]
    (I : QuadWeilInvolution A) (n₁ n₂ : ℕ) (κ : ℤˣ)
    (μ χ₁ χ₂ : A →* ℂˣ) (hμ : IsBaseChangeTwistChar I κ μ)
    (hχ : IsParityCharPair I n₁ n₂ χ₁ χ₂) :
    Function.Injective (unitaryBaseChangeLHom I (n₁ + n₂) κ μ hμ) ∧
    (∀ a : A, (unitaryBaseChangeLHom I (n₁ + n₂) κ μ hμ
        (unitaryEndoscopicLHom I n₁ n₂ χ₁ χ₂ hχ ⟨(1, 1), QuadWeilGroup.ofBase I a⟩)).dual.1 =
      blockDiagGLPair n₁ n₂ (dualScalarGL n₁ (μ a * χ₁ a), dualScalarGL n₂ (μ a * χ₂ a))) ∧
      μ I.nonNorm * χ₁ I.nonNorm = intSignUnit (κ * (-1 : ℤˣ) ^ n₂) ∧
      μ I.nonNorm * χ₂ I.nonNorm = intSignUnit (κ * (-1 : ℤˣ) ^ n₁) := by
  refine ⟨fun x y hxy ↦ ?_, fun a ↦ ?_, by rw [hμ.2, hχ.2.2.1, ueg_signMul],
    by rw [hμ.2, hχ.2.2.2, ueg_signMul]⟩
  · have hw : x.weil = y.weil := congrArg (fun z : ResGLDualLGroup (n₁ + n₂) I ↦ z.weil) hxy
    have hf := congrArg (fun z : ResGLDualLGroup (n₁ + n₂) I ↦ z.dual.1) hxy
    dsimp only [unitaryBaseChangeLHom, MonoidHom.coe_mk, OneHom.coe_mk] at hf
    rw [hw] at hf; exact WeilLGroup.ext (mul_left_cancel hf) hw
  · have hsc : dualScalarGL (n₁ + n₂) (μ a) =
        blockDiagGLPair n₁ n₂ (dualScalarGL n₁ (μ a), dualScalarGL n₂ (μ a)) := Units.ext <| by
      change ((μ a : ℂˣ) : ℂ) • (1 : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) =
        blockDiagMat (((μ a : ℂˣ) : ℂ) • 1) (((μ a : ℂˣ) : ℂ) • 1)
      simp only [Matrix.smul_one_eq_diagonal, ueg_bdDiag]
      congr 1; funext i; cases finSumFinEquiv.symm i <;> rfl
    change dualScalarGL (n₁ + n₂) (μ a) *
        blockDiagGLPair n₁ n₂ (dualScalarGL n₁ (χ₁ a) * 1, dualScalarGL n₂ (χ₂ a) * 1) = _
    rw [hsc, mul_one, mul_one, ← map_mul]; congr 1
    exact Prod.ext (ueg_scMul n₁ _ _).symm (ueg_scMul n₂ _ _).symm
/-- **Standard vs. Twisted Base-Change Equivalence**: twist bijection and Frobenius conjugacy. -/
theorem baseChangeLHom_std_twisted_equiv {A : Type*} [CommGroup A]
    (I : QuadWeilInvolution A) (n : ℕ) (μ₀ : A →* ℂˣ) (hμ₀ : IsBaseChangeTwistChar I (-1) μ₀) :
    (∀ κ μ, IsBaseChangeTwistChar I κ μ ↔ IsBaseChangeTwistChar I (-κ) (μ * μ₀)) ∧
      ∀ (a₁ a₂ b₁ b₂ : ℂˣ), a₁ * a₂ = b₁ * b₂ →
        ∃ (c : ℂˣ), (⟨(dualScalarGL n c, 1), 1⟩ : ResGLDualLGroup n I) *
            ⟨(dualScalarGL n a₁, dualScalarGL n a₂), QuadWeilGroup.frob I⟩ *
            (⟨(dualScalarGL n c, 1), 1⟩ : ResGLDualLGroup n I)⁻¹ =
          ⟨(dualScalarGL n b₁, dualScalarGL n b₂), QuadWeilGroup.frob I⟩ := by
  have hneg : ∀ κ : ℤˣ, intSignUnit (-κ) = intSignUnit κ * intSignUnit (-1) := fun κ ↦ by
    rw [show -κ = κ * (-1 : ℤˣ) by simp, ueg_signMul]
  refine ⟨fun κ μ ↦ ⟨fun ⟨hi, hd⟩ ↦ ⟨fun z ↦ by
        simp only [MonoidHom.mul_apply, hi z, hμ₀.1 z, _root_.mul_inv_rev, mul_comm],
      by simp only [MonoidHom.mul_apply, hd, hμ₀.2, hneg κ]⟩,
    fun ⟨hi, hd⟩ ↦ ⟨fun z ↦ mul_right_cancel (by
        have h := hi z; simp only [MonoidHom.mul_apply, hμ₀.1 z, _root_.mul_inv_rev, mul_comm] at h
        rwa [mul_comm (μ₀ z)⁻¹] at h), by simpa [hμ₀.2, hneg κ] using hd⟩⟩,
    fun a₁ a₂ b₁ b₂ hab ↦ ⟨b₁ * a₁⁻¹, WeilLGroup.ext (Prod.ext
      (by change dualScalarGL n (b₁ * a₁⁻¹) * dualScalarGL n a₁ * 1 = dualScalarGL n b₁
          rw [mul_one, ← ueg_scMul, inv_mul_cancel_right])
      (by change 1 * dualScalarGL n a₂ * (dualScalarGL n (b₁ * a₁⁻¹))⁻¹ = dualScalarGL n b₂
          rw [one_mul, inv_eq_of_mul_eq_one_right (by rw [← ueg_scMul, mul_inv_cancel, ueg_scOne]),
            ← ueg_scMul]; congr 1
          rw [_root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_comm a₂ a₁, hab, mul_comm b₁ b₂,
            mul_inv_cancel_right]))
      (by change (1 : QuadWeilGroup I) * QuadWeilGroup.frob I * 1⁻¹ = _; simp)⟩⟩
/-- Sign Weil involution on $\mathbb{Z}^\times = \{\pm 1\}$ ($\sigma=\mathrm{id},\delta_0=-1$). -/
@[expose] def signWeilInvolution : QuadWeilInvolution ℤˣ := ⟨MulEquiv.refl ℤˣ, fun _ ↦ rfl, -1, rfl⟩
/-- Sign parity character $\chi_k(u) = u^k$ on $\mathbb{Z}^\times$ (restriction of $(z/|z|)^k$). -/
@[expose] def signParityChar (k : ℕ) : ℤˣ →* ℂˣ :=
  ⟨⟨fun u ↦ (intSignUnit u) ^ k, by simp [intSignUnit]⟩,
   fun u v ↦ by dsimp only; rw [ueg_signMul, mul_pow]⟩
/-- `(signParityChar n₂, signParityChar n₁)` witnesses `IsParityCharPair signWeilInvolution`. -/
theorem isParityCharPair_signParityChar (n₁ n₂ : ℕ) :
    IsParityCharPair signWeilInvolution n₁ n₂ (signParityChar n₂) (signParityChar n₁) := by
  have hu : ∀ (k : ℕ) (z : ℤˣ), signParityChar k (signWeilInvolution.invAut z) =
      (signParityChar k z)⁻¹ := fun k z ↦ (inv_eq_of_mul_eq_one_right (by
    change (intSignUnit z) ^ k * (intSignUnit z) ^ k = 1
    rw [← mul_pow, ← ueg_signMul, ueg_uMulSelf]; simp [intSignUnit])).symm
  have hneg : ∀ k : ℕ, signParityChar k signWeilInvolution.nonNorm = intSignUnit ((-1 : ℤˣ) ^ k) :=
    fun k ↦ Units.ext (by
      change ((intSignUnit (-1) : ℂˣ) : ℂ) ^ k = _; rw [ueg_coeSignPow]; simp [intSignUnit])
  exact ⟨hu n₂, hu n₁, hneg n₂, hneg n₁⟩
/-! ### §3. Endoscopic Outer Automorphism Groups $\mathrm{Out}_G(H)$ & Stabilization Weights -/
/-- Negated dual semisimple element $-s_{n_1, n_2} = \mathrm{diag}(-I_{n_1}, I_{n_2})$. -/
def negDualSemisimple (n₁ n₂ : ℕ) : GL (Fin (n₁ + n₂)) ℂ :=
  diagSignGL (centralNegSign (canonicalSignVec n₁ n₂))
private lemma ueg_conjNeg {n₁ n₂ : ℕ} (g : GL (Fin (n₁ + n₂)) ℂ) :
    (g * canonicalDualSemisimple n₁ n₂ * g⁻¹ = canonicalDualSemisimple n₁ n₂ →
      g * negDualSemisimple n₁ n₂ * g⁻¹ = negDualSemisimple n₁ n₂) ∧
    (g * canonicalDualSemisimple n₁ n₂ * g⁻¹ = negDualSemisimple n₁ n₂ →
      g * negDualSemisimple n₁ n₂ * g⁻¹ = canonicalDualSemisimple n₁ n₂) := by
  have hns : (negDualSemisimple n₁ n₂).val = (-1 : ℂ) • (canonicalDualSemisimple n₁ n₂).val :=
    (diagSignMatrix_centralNeg (canonicalSignVec n₁ n₂)).1
  have hsm : ∀ a b : GL (Fin (n₁ + n₂)) ℂ, a.val = (-1 : ℂ) • b.val →
      (g * a * g⁻¹).val = (-1 : ℂ) • (g * b * g⁻¹).val := fun a b hab ↦ by
    change g.val * a.val * g.inv = (-1 : ℂ) • (g.val * b.val * g.inv)
    rw [hab, Matrix.mul_smul, Matrix.smul_mul]
  exact ⟨fun h ↦ Units.ext (by rw [hsm _ _ hns, h, ← hns]),
    fun h ↦ Units.ext (by rw [hsm _ _ hns, h, hns, smul_smul]; norm_num)⟩
/-- **Endoscopic Automorphism Group** $\mathrm{Aut}_G(H)$. -/
def endoscopicAutSubgroup (n₁ n₂ : ℕ) : Subgroup (GL (Fin (n₁ + n₂)) ℂ) where
  carrier := {g | g * canonicalDualSemisimple n₁ n₂ * g⁻¹ = canonicalDualSemisimple n₁ n₂ ∨
    g * canonicalDualSemisimple n₁ n₂ * g⁻¹ = negDualSemisimple n₁ n₂}
  one_mem' := Or.inl (by simp)
  mul_mem' {a b} ha hb := by
    change (a * b) * canonicalDualSemisimple n₁ n₂ * (a * b)⁻¹ = _ ∨ _
    rw [show (a * b) * canonicalDualSemisimple n₁ n₂ * (a * b)⁻¹ =
      a * (b * canonicalDualSemisimple n₁ n₂ * b⁻¹) * a⁻¹ by group]
    rcases hb with hb | hb
    · rw [hb]; exact ha
    · rw [hb]; exact ha.elim (fun h ↦ Or.inr ((ueg_conjNeg a).1 h))
        (fun h ↦ Or.inl ((ueg_conjNeg a).2 h))
  inv_mem' {a} ha := by
    change a⁻¹ * canonicalDualSemisimple n₁ n₂ * (a⁻¹)⁻¹ = _ ∨ _; rw [inv_inv]
    exact ha.elim (fun h ↦ Or.inl (by nth_rw 1 [← h]; group))
      (fun h ↦ Or.inr (by nth_rw 1 [← (ueg_conjNeg a).2 h]; group))
/-- Sign homomorphism $\mathrm{Aut}_G(H) \to \mathbb{Z}^\times$ with kernel $\mathrm{Int}(H)$. -/
def outSignHom (n₁ n₂ : ℕ) : endoscopicAutSubgroup n₁ n₂ →* ℤˣ where
  toFun g := if g.1 * canonicalDualSemisimple n₁ n₂ * g.1⁻¹ = canonicalDualSemisimple n₁ n₂
    then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    change (if (a.1 * b.1) * canonicalDualSemisimple n₁ n₂ * (a.1 * b.1)⁻¹ = _ then 1 else -1) = _
    rw [show (a.1 * b.1) * canonicalDualSemisimple n₁ n₂ * (a.1 * b.1)⁻¹ =
      a.1 * (b.1 * canonicalDualSemisimple n₁ n₂ * b.1⁻¹) * a.1⁻¹ by group]
    by_cases ha : a.1 * canonicalDualSemisimple n₁ n₂ * a.1⁻¹ = canonicalDualSemisimple n₁ n₂ <;>
      by_cases hb : b.1 * canonicalDualSemisimple n₁ n₂ * b.1⁻¹ = canonicalDualSemisimple n₁ n₂
    · simp [ha, hb]
    · have hb' := b.2.resolve_left hb
      simp [ha, hb', (ueg_conjNeg a.1).1 ha,
        show negDualSemisimple n₁ n₂ ≠ _ from fun h ↦ hb (hb'.trans h)]
    · simp [ha, hb]
    · have ha' := a.2.resolve_left ha; have hb' := b.2.resolve_left hb
      simp [ha, hb', (ueg_conjNeg a.1).2 ha',
        show negDualSemisimple n₁ n₂ ≠ _ from fun h ↦ ha (ha'.trans h)]
/-- Inner automorphism subgroup $\mathrm{Int}(H) = \ker(\mathrm{outSignHom})$. -/
@[expose] def endoscopicIntSubgroup (n₁ n₂ : ℕ) : Subgroup (endoscopicAutSubgroup n₁ n₂) :=
  MonoidHom.ker (outSignHom n₁ n₂)
/-- Characterization and normality of $\mathrm{Int}(H) \trianglelefteq \mathrm{Aut}_G(H)$. -/
theorem mem_endoscopicIntSubgroup_iff (n₁ n₂ : ℕ) (g : endoscopicAutSubgroup n₁ n₂) :
    (g ∈ endoscopicIntSubgroup n₁ n₂ ↔
      g.1 * canonicalDualSemisimple n₁ n₂ * g.1⁻¹ = canonicalDualSemisimple n₁ n₂) ∧
    (endoscopicIntSubgroup n₁ n₂).Normal := by
  refine ⟨?_, MonoidHom.normal_ker _⟩
  simp only [endoscopicIntSubgroup, MonoidHom.mem_ker, outSignHom, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hn ↦ absurd hn ueg_uNegNeOne, fun hg ↦ absurd hg h⟩
/-- **Outer Automorphism Group** $\mathrm{Out}_G(H) = \mathrm{Aut}_G(H)/\mathrm{Int}(H)$. -/
@[expose] def EndoscopicOutGroup (n₁ n₂ : ℕ) : Type :=
  endoscopicAutSubgroup n₁ n₂ ⧸ endoscopicIntSubgroup n₁ n₂
/-- Block-swap matrix $S_{m, m} \in \mathrm{GL}_{2m}(\mathbb{C})$. -/
def blockSwapGL (m : ℕ) : GL (Fin (m + m)) ℂ :=
  permMatrixGL (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin m)).trans finSumFinEquiv))
/-- $S_{m, m}$ conjugates $s_{m, m}$ to $-s_{m, m}$. -/
theorem blockSwapGL_conj_semisimple (m : ℕ) :
    blockSwapGL m * canonicalDualSemisimple m m * (blockSwapGL m)⁻¹ = negDualSemisimple m m := by
  unfold blockSwapGL canonicalDualSemisimple negDualSemisimple
  rw [diagSignMatrix_permConj]; congr 1; funext i
  obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp only [weylConjSign, centralNegSign, Equiv.Perm.inv_def, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.sumComm_symm, Equiv.symm_apply_apply, Equiv.sumComm_apply,
      Sum.swap_inl, Sum.swap_inr, canonicalSignVec, neg_neg]
/-- Trace obstruction: $g s_{n_1, n_2} g^{-1} = -s_{n_1, n_2}$ forces $n_1 = n_2$. -/
theorem eq_of_conj_canonicalDualSemisimple_eq_neg {n₁ n₂ : ℕ} (g : GL (Fin (n₁ + n₂)) ℂ)
    (hg : g * canonicalDualSemisimple n₁ n₂ * g⁻¹ = negDualSemisimple n₁ n₂) : n₁ = n₂ := by
  have heq : (n₁ : ℂ) - (n₂ : ℂ) = (n₂ : ℂ) - (n₁ : ℂ) := by
    have ht := congrArg (fun x : GL (Fin (n₁ + n₂)) ℂ ↦ x.val.trace) hg
    change (g.val * (canonicalDualSemisimple n₁ n₂).val * g.inv).trace = _ at ht
    rw [Matrix.trace_mul_cycle, g.inv_val, Matrix.one_mul, canonicalDualSemisimple,
      negDualSemisimple, (diagSignGL_sq_and_det _).2.2.2, (diagSignGL_sq_and_det _).2.2.2,
      (diagSignMatrix_centralNeg _).2.1, (diagSignMatrix_centralNeg _).2.2,
      (posSignCount_canonicalSignVec n₁ n₂).1, (posSignCount_canonicalSignVec n₁ n₂).2] at ht
    exact ht
  exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by
    rw [show (2 : ℂ) * (n₁ : ℂ) = ((n₁ : ℂ) - (n₂ : ℂ)) + ((n₁ : ℂ) + (n₂ : ℂ)) by ring, heq]
    ring))
/-- **Exact Order of $\mathrm{Out}_G(H)$**: $2$ if $n_1 = n_2 > 0$ (block swap) and $1$ else. -/
theorem card_endoscopicOutGroup (n₁ n₂ : ℕ) :
    Nat.card (EndoscopicOutGroup n₁ n₂) = if n₁ = n₂ ∧ 0 < n₁ then 2 else 1 := by
  by_cases hsym : n₁ = n₂ ∧ 0 < n₁
  · obtain ⟨rfl, hpos⟩ := hsym; simp only [and_self, hpos, ↓reduceIte]
    have hsurj : Function.Surjective (outSignHom n₁ n₁) := fun u ↦ (ueg_uCases u).elim
      (fun h ↦ ⟨1, h ▸ map_one _⟩) fun h ↦ ⟨⟨blockSwapGL n₁,
        Or.inr (blockSwapGL_conj_semisimple n₁)⟩, by
          subst h; simp only [outSignHom, MonoidHom.coe_mk, OneHom.coe_mk,
            blockSwapGL_conj_semisimple]
          rw [ite_eq_right_iff.mpr fun heq ↦ by
            have hv := congrArg (fun g : GL (Fin (n₁ + n₁)) ℂ ↦
              g.val (finSumFinEquiv (Sum.inl ⟨0, hpos⟩)) (finSumFinEquiv (Sum.inl ⟨0, hpos⟩))) heq
            simp only [negDualSemisimple, canonicalDualSemisimple, diagSignGL, diagSignMatrix,
              centralNegSign, canonicalSignVec, Matrix.diagonal_apply_eq, Equiv.symm_apply_apply,
              Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hv; norm_num at hv]⟩
    have h2 : ℤˣ ≃ Bool := ⟨fun u ↦ u = 1, fun b ↦ if b then 1 else -1,
      fun u ↦ by rcases ueg_uCases u with rfl | rfl <;> simp, fun b ↦ by cases b <;> simp⟩
    unfold EndoscopicOutGroup endoscopicIntSubgroup
    rw [Nat.card_congr ((QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv.trans h2),
      Nat.card_eq_fintype_card, Fintype.card_bool]
  · simp only [hsym, ↓reduceIte]
    have htriv : ∀ g : endoscopicAutSubgroup n₁ n₂, g ∈ endoscopicIntSubgroup n₁ n₂ := fun g ↦
      (mem_endoscopicIntSubgroup_iff n₁ n₂ g).1.mpr <| g.2.elim id fun h2 ↦ by
        obtain rfl := eq_of_conj_canonicalDualSemisimple_eq_neg g.1 h2
        obtain rfl : n₁ = 0 := by omega
        exact Units.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)
    have : Subsingleton (EndoscopicOutGroup n₁ n₂) := ⟨fun x y ↦ QuotientGroup.induction_on x
      fun a ↦ QuotientGroup.induction_on y fun b ↦
        QuotientGroup.eq.mpr (Subgroup.mul_mem _ (Subgroup.inv_mem _ (htriv a)) (htriv b))⟩
    have : Nonempty (EndoscopicOutGroup n₁ n₂) := ⟨QuotientGroup.mk 1⟩; exact Nat.card_unique
/-- Unitary Tamagawa number $\tau(\mathrm{U}_n) = 2$ ($n \ge 1$), $\tau(\mathrm{U}_0) = 1$. -/
@[expose] def unitaryTamagawaNum (n : ℕ) : ℚ := if n = 0 then 1 else 2
/-- Product Tamagawa number $\tau(\mathrm{U}_{n_1} \times \mathrm{U}_{n_2})$. -/
@[expose] def endoscopicBlockTamagawa (n₁ n₂ : ℕ) : ℚ :=
  unitaryTamagawaNum n₁ * unitaryTamagawaNum n₂
/-- **Stabilization Weight** $\iota(G,H) = \tau(G)\tau(H)^{-1}|\mathrm{Out}_G(H)|^{-1}$. -/
@[expose] def stabilizationWeight (n₁ n₂ : ℕ) : ℚ := unitaryTamagawaNum (n₁ + n₂) /
  (endoscopicBlockTamagawa n₁ n₂ * (Nat.card (EndoscopicOutGroup n₁ n₂) : ℚ))
/-- Three-regime formula ($\iota = 1, 1/2, 1/4$) and swap symmetry. -/
theorem stabilizationWeight_cases (n₁ n₂ : ℕ) :
    ((n₁ = 0 ∨ n₂ = 0) → stabilizationWeight n₁ n₂ = 1) ∧
      (0 < n₁ → 0 < n₂ → n₁ ≠ n₂ → stabilizationWeight n₁ n₂ = 1 / 2) ∧
      (0 < n₁ → n₁ = n₂ → stabilizationWeight n₁ n₂ = 1 / 4) ∧
      stabilizationWeight n₁ n₂ = stabilizationWeight n₂ n₁ :=
  ⟨fun h ↦ by
     unfold stabilizationWeight endoscopicBlockTamagawa unitaryTamagawaNum
     rw [card_endoscopicOutGroup]
     rcases h with rfl | rfl <;> [by_cases h2 : n₂ = 0; by_cases h1 : n₁ = 0] <;> simp_all,
   fun hp1 hp2 hne ↦ by
     unfold stabilizationWeight endoscopicBlockTamagawa unitaryTamagawaNum
     rw [card_endoscopicOutGroup]; simp only [show ¬ (n₁ = n₂ ∧ 0 < n₁) from fun h ↦ hne h.1,
       show n₁ + n₂ ≠ 0 by omega, hp1.ne', hp2.ne', ↓reduceIte]; norm_num,
   fun hp1 heq ↦ by
     subst heq; unfold stabilizationWeight endoscopicBlockTamagawa unitaryTamagawaNum
     rw [card_endoscopicOutGroup]
     simp only [and_self, hp1, show n₁ + n₁ ≠ 0 by omega, hp1.ne', ↓reduceIte]; norm_num,
   by unfold stabilizationWeight endoscopicBlockTamagawa
      rw [add_comm n₁ n₂, mul_comm (unitaryTamagawaNum n₁), card_endoscopicOutGroup,
        card_endoscopicOutGroup]
      by_cases h : n₁ = n₂ ∧ 0 < n₁
      · obtain ⟨rfl, _⟩ := h; rfl
      · simp only [h, show ¬ (n₂ = n₁ ∧ 0 < n₂) from fun ⟨e, p⟩ ↦ h ⟨e.symm, e ▸ p⟩, ↓reduceIte]⟩
/-- **Ordered-vs.-Unordered Stabilization Sum Identity** for swap-invariant $F(n_1, n_2)$. -/
theorem sum_unordered_stabilizationWeight_eq_ordered {n : ℕ} (hn : 0 < n)
    (F : ℕ × ℕ → ℚ) (hF : ∀ a b, F (a, b) = F (b, a)) :
    ∑ p ∈ unorderedEndoscopicReps n, stabilizationWeight p.1 p.2 * F p =
      (1 / 2 : ℚ) * ∑ p ∈ orderedEndoscopicSplits n,
        (unitaryTamagawaNum n / endoscopicBlockTamagawa p.1 p.2) * F p := by
  unfold unorderedEndoscopicReps orderedEndoscopicSplits
  rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h),
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
  let g k : ℚ := (unitaryTamagawaNum n / endoscopicBlockTamagawa (n - k) k) * F (n - k, k)
  have htop : ∀ a b, a + b = n + 1 →
      ∑ k ∈ Finset.range b, g (a + k) = ∑ k ∈ Finset.range b, g k := fun a b hab ↦
    Finset.sum_bij (fun k _ ↦ n - (a + k))
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun _ hx _ hy _ ↦ by have := Finset.mem_range.mp hx; have := Finset.mem_range.mp hy; omega)
      (fun j hj ↦ ⟨b - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun k hk ↦ by
        have hle : a + k ≤ n := by have := Finset.mem_range.mp hk; omega
        dsimp only [g, endoscopicBlockTamagawa]
        rw [Nat.sub_sub_self hle, hF (n - (a + k)) (a + k),
          mul_comm (unitaryTamagawaNum (n - (a + k)))])
  have hlt : ∀ m, (∀ k < m, 2 * k ≠ n) →
      ∑ k ∈ Finset.range m, (if 2 * k = n then (1 / 2 : ℚ) * g k else g k) =
        ∑ k ∈ Finset.range m, g k := fun m hm ↦
    Finset.sum_congr rfl fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (hm k (Finset.mem_range.mp hk))
  rw [Finset.sum_congr rfl fun k hk ↦ show stabilizationWeight (n - k) k * F (n - k, k) =
      (if 2 * k = n then (1 / 2 : ℚ) * g k else g k) by
    have hkle : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [g]; unfold stabilizationWeight
    rw [show n - k + k = n by omega, card_endoscopicOutGroup]
    by_cases h2k : 2 * k = n
    · simp only [h2k, show n - k = k by omega, and_self, show 0 < k by omega, ↓reduceIte,
        Nat.cast_ofNat]; ring
    · simp only [h2k, show ¬ (n - k = k ∧ 0 < n - k) from fun h ↦ h2k (by omega), ↓reduceIte,
        Nat.cast_one, mul_one]]
  change _ = (1 / 2 : ℚ) * ∑ k ∈ Finset.range (n + 1), g k
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (m + m) / 2 = m by omega, Finset.sum_range_succ,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), show ∑ k ∈ Finset.range (m + m + 1), g k =
        (∑ k ∈ Finset.range m, g k) + g m + ∑ k ∈ Finset.range m, g (m + 1 + k) by
        rw [show m + m + 1 = (m + 1) + m by omega, Finset.sum_range_add, Finset.sum_range_succ],
      htop (m + 1) m (by omega), hlt m (fun k hk ↦ by omega)]; ring
  · rw [show (2 * m + 1) / 2 = m by omega, show ∑ k ∈ Finset.range (2 * m + 1 + 1), g k =
        (∑ k ∈ Finset.range (m + 1), g k) + ∑ k ∈ Finset.range (m + 1), g (m + 1 + k) by
        rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add],
      htop (m + 1) (m + 1) (by omega), hlt (m + 1) (fun _ _ ↦ by omega)]; ring
/-- **Weight Conservation Law**: $\sum_{\mathcal{E}_{\mathrm{unord}}(n)} \iota = (n+3)/4$. -/
theorem sum_stabilizationWeight_eq {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ unorderedEndoscopicReps n, stabilizationWeight p.1 p.2 = ((n : ℚ) + 3) / 4 := by
  have hord := sum_unordered_stabilizationWeight_eq_ordered hn (fun _ ↦ (1 : ℚ)) (fun _ _ ↦ rfl)
  simp only [mul_one] at hord; rw [hord]; unfold orderedEndoscopicSplits
  rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h), Finset.sum_range_succ,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn, Finset.sum_congr rfl fun k hk ↦
      show unitaryTamagawaNum n / endoscopicBlockTamagawa (n - k) k = (1 / 2 : ℚ) by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
        simp only [endoscopicBlockTamagawa, unitaryTamagawaNum, hn.ne',
          show n - k ≠ 0 by omega, show k ≠ 0 by omega, ↓reduceIte]; norm_num,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  simp [unitaryTamagawaNum, endoscopicBlockTamagawa, hn.ne']; ring
/-! ### §4. Satake Functoriality, Two-Step Transitivity, Transfer Factors & Kottwitz Signs -/
/-- Inverse Satake characteristic polynomial $\prod_i (1 - t_i X) \in \mathbb{C}[X]$. -/
@[expose] def endoscopicInvSatakePoly {n : ℕ} (t : Fin n → ℂˣ) : ℂ[X] :=
  ∏ i : Fin n, (1 - C (t i : ℂ) * X)
/-- Split-place endoscopic Satake parameter $(c_1 t_1, c_2 t_2)$. -/
@[expose] def endoscopicSplitSatake {n₁ n₂ : ℕ} (c₁ c₂ : ℂˣ)
    (t₁ : Fin n₁ → ℂˣ) (t₂ : Fin n₂ → ℂˣ) : Fin (n₁ + n₂) → ℂˣ :=
  fun i ↦ match finSumFinEquiv.symm i with | Sum.inl a => c₁ * t₁ a | Sum.inr b => c₂ * t₂ b
private lemma ueg_polySplit {n₁ n₂ : ℕ} (c₁ c₂ : ℂˣ) (t₁ : Fin n₁ → ℂˣ) (t₂ : Fin n₂ → ℂˣ) :
    endoscopicInvSatakePoly (endoscopicSplitSatake c₁ c₂ t₁ t₂) =
      endoscopicInvSatakePoly (fun i ↦ c₁ * t₁ i) *
      endoscopicInvSatakePoly (fun j ↦ c₂ * t₂ j) := by
  unfold endoscopicInvSatakePoly; rw [Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp [endoscopicSplitSatake]
/-- **Split-Place Satake Functoriality**: $\xi_{\chi_1,\chi_2}$ splits Satake parameters & polys. -/
theorem unitaryEndoscopicLHom_splitSatake {A : Type*} [CommGroup A] (I : QuadWeilInvolution A)
    {n₁ n₂ : ℕ} (χ₁ χ₂ : A →* ℂˣ) (hχ : IsParityCharPair I n₁ n₂ χ₁ χ₂)
    (ϖ : A) (t₁ : Fin n₁ → ℂˣ) (t₂ : Fin n₂ → ℂˣ) :
    (unitaryEndoscopicLHom I n₁ n₂ χ₁ χ₂ hχ
        ⟨(diagUnitsGL t₁, diagUnitsGL t₂), QuadWeilGroup.ofBase I ϖ⟩).dual =
      diagUnitsGL (endoscopicSplitSatake (χ₁ ϖ) (χ₂ ϖ) t₁ t₂) ∧
    endoscopicInvSatakePoly (endoscopicSplitSatake (χ₁ ϖ) (χ₂ ϖ) t₁ t₂) =
      endoscopicInvSatakePoly (fun i ↦ χ₁ ϖ * t₁ i) *
      endoscopicInvSatakePoly (fun j ↦ χ₂ ϖ * t₂ j) :=
  ⟨Units.ext (by
    change blockDiagMat (((χ₁ ϖ : ℂ) • 1) * Matrix.diagonal fun i ↦ (t₁ i : ℂ))
        (((χ₂ ϖ : ℂ) • 1) * Matrix.diagonal fun j ↦ (t₂ j : ℂ)) = _
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
      ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, ueg_bdDiag]
    change Matrix.diagonal _ = Matrix.diagonal _
    congr 1; funext i; cases h : finSumFinEquiv.symm i <;> simp [endoscopicSplitSatake, h]),
   ueg_polySplit (χ₁ ϖ) (χ₂ ϖ) t₁ t₂⟩
/-- Inert base-change Satake parameter $t_i / t_{i^{\mathrm{rev}}}$ of $t \cdot \theta_n(t)$. -/
@[expose] def inertBCSatake {n : ℕ} (t : Fin n → ℂˣ) : Fin n → ℂˣ := fun i ↦ t i * (t i.rev)⁻¹
/-- Inert endoscopic Satake parameter with parity shifts $(-1)^{n_2}$ and $(-1)^{n_1}$. -/
@[expose] def endoscopicInertSatake {n₁ n₂ : ℕ}
    (t₁ : Fin n₁ → ℂˣ) (t₂ : Fin n₂ → ℂˣ) : Fin (n₁ + n₂) → ℂˣ :=
  endoscopicSplitSatake (intSignUnit ((-1 : ℤˣ) ^ n₂)) (intSignUnit ((-1 : ℤˣ) ^ n₁))
    (inertBCSatake t₁) (inertBCSatake t₂)
/-- **Inert Satake Functoriality**: squaring yields `endoscopicInertSatake` & factored poly. -/
theorem unitaryEndoscopicLHom_inertSatake_sq {A : Type*} [CommGroup A] (I : QuadWeilInvolution A)
    {n₁ n₂ : ℕ} (χ₁ χ₂ : A →* ℂˣ) (hχ : IsParityCharPair I n₁ n₂ χ₁ χ₂)
    (t₁ : Fin n₁ → ℂˣ) (t₂ : Fin n₂ → ℂˣ) :
    let x : UnitaryProdDualLGroup n₁ n₂ I :=
      ⟨(diagUnitsGL t₁, diagUnitsGL t₂), QuadWeilGroup.frob I⟩
    (unitaryEndoscopicLHom I n₁ n₂ χ₁ χ₂ hχ x *
        unitaryEndoscopicLHom I n₁ n₂ χ₁ χ₂ hχ x).dual =
      diagUnitsGL (endoscopicInertSatake t₁ t₂) ∧
    endoscopicInvSatakePoly (endoscopicInertSatake t₁ t₂) =
      endoscopicInvSatakePoly (fun i ↦ intSignUnit ((-1 : ℤˣ) ^ n₂) * inertBCSatake t₁ i) *
      endoscopicInvSatakePoly (fun j ↦ intSignUnit ((-1 : ℤˣ) ^ n₁) * inertBCSatake t₂ j) := by
  intro x
  have hdm : ∀ {k : ℕ} (u : Fin k → ℂˣ),
      diagUnitsGL u * dualOuterInvolution k (diagUnitsGL u) = diagUnitsGL (inertBCSatake u) :=
    fun u ↦ Units.ext (by
      rw [dualOuterInvolution_diagonal]; dsimp only [diagUnitsGL]
      exact Matrix.diagonal_mul_diagonal _ _)
  have hxsq : x * x = ⟨(diagUnitsGL (inertBCSatake t₁), diagUnitsGL (inertBCSatake t₂)),
      QuadWeilGroup.ofBase I I.nonNorm⟩ :=
    WeilLGroup.ext (Prod.ext (hdm t₁) (hdm t₂)) (QuadWeilGroup.frob_relations I 1).1
  exact ⟨by rw [← map_mul, hxsq, (unitaryEndoscopicLHom_splitSatake I χ₁ χ₂ hχ I.nonNorm
      (inertBCSatake t₁) (inertBCSatake t₂)).1, hχ.2.2.1, hχ.2.2.2]; rfl,
    ueg_polySplit _ _ _ _⟩
/-- **Two-Step Transitivity**: parity-character, Tamagawa-ratio, and weight associativity. -/
theorem twoStepEndoscopic_assoc {A : Type*} [CommGroup A] (I : QuadWeilInvolution A)
    (a b c : ℕ) (χ₁ χ₂ ψ₁₂ ψ₃ φ₂ φ₃ η₁ η₂₃ : A →* ℂˣ)
    (h1 : IsParityCharPair I a b χ₁ χ₂) (h2 : IsParityCharPair I (a + b) c ψ₁₂ ψ₃)
    (h3 : IsParityCharPair I b c φ₂ φ₃) (h4 : IsParityCharPair I a (b + c) η₁ η₂₃) :
    (χ₁ I.nonNorm * ψ₁₂ I.nonNorm = η₁ I.nonNorm ∧
      χ₂ I.nonNorm * ψ₁₂ I.nonNorm = φ₂ I.nonNorm * η₂₃ I.nonNorm ∧
      ψ₃ I.nonNorm = φ₃ I.nonNorm * η₂₃ I.nonNorm) ∧
    ((unitaryTamagawaNum ((a + b) + c) / endoscopicBlockTamagawa (a + b) c) *
        (unitaryTamagawaNum (a + b) / endoscopicBlockTamagawa a b) =
      (unitaryTamagawaNum (a + (b + c)) / endoscopicBlockTamagawa a (b + c)) *
        (unitaryTamagawaNum (b + c) / endoscopicBlockTamagawa b c)) ∧
    (0 < a → 0 < b → 0 < c → a ≠ b → b ≠ c → a + b ≠ c → b + c ≠ a →
      stabilizationWeight (a + b) c * stabilizationWeight a b = 1 / 4 ∧
      stabilizationWeight a (b + c) * stabilizationWeight b c = 1 / 4) :=
  ⟨by simp only [h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2, h3.2.2.1, h3.2.2.2, h4.2.2.1, h4.2.2.2,
      ← ueg_signMul, ← pow_add, add_comm c a, add_comm b a, and_self],
   by unfold endoscopicBlockTamagawa
      have hne : ∀ k : ℕ, unitaryTamagawaNum k ≠ 0 := fun k ↦ by
        unfold unitaryTamagawaNum; split_ifs <;> norm_num
      rw [Nat.add_assoc]; field_simp [hne (a + b), hne (b + c), hne a, hne b, hne c],
   fun ha hb hc hab hbc habc hbca ↦ by
     rw [(stabilizationWeight_cases (a + b) c).2.1 (by omega) hc habc,
       (stabilizationWeight_cases a b).2.1 ha hb hab,
       (stabilizationWeight_cases a (b + c)).2.1 ha (by omega) hbca.symm,
       (stabilizationWeight_cases b c).2.1 hb hc hbc]; norm_num⟩
/-- Endoscopic Weyl cross-discriminant $\Delta(x, y) = \prod_{i, j} (x_i - y_j)$. -/
@[expose] def endoscopicCrossDisc {n₁ n₂ : ℕ} (x : Fin n₁ → ℂ) (y : Fin n₂ → ℂ) : ℂ :=
  ∏ i : Fin n₁, ∏ j : Fin n₂, (x i - y j)
/-- Block concatenation of torus tuples along `finSumFinEquiv`. -/
@[expose] def concatTorus {n₁ n₂ : ℕ} (x : Fin n₁ → ℂ) (y : Fin n₂ → ℂ) : Fin (n₁ + n₂) → ℂ :=
  fun i ↦ match finSumFinEquiv.symm i with | Sum.inl a => x a | Sum.inr b => y b
/-- **Transfer-Factor Cross-Discriminant Transitivity**: both parenthesizations equal $\Delta$. -/
theorem endoscopicCrossDisc_twoStep_assoc {a b c : ℕ}
    (x : Fin a → ℂ) (y : Fin b → ℂ) (z : Fin c → ℂ) :
    endoscopicCrossDisc x y * endoscopicCrossDisc (concatTorus x y) z =
      endoscopicCrossDisc x y * endoscopicCrossDisc x z * endoscopicCrossDisc y z ∧
    endoscopicCrossDisc y z * endoscopicCrossDisc x (concatTorus y z) =
      endoscopicCrossDisc x y * endoscopicCrossDisc x z * endoscopicCrossDisc y z :=
  ⟨by unfold endoscopicCrossDisc; rw [Fin.prod_univ_add]; simp only [concatTorus,
        ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]; ring,
   by unfold endoscopicCrossDisc
      simp only [Fin.prod_univ_add, concatTorus, ← finSumFinEquiv_apply_left,
        ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply, Finset.prod_mul_distrib]; ring⟩
/-- Real unitary Kottwitz sign $e(\mathrm{U}(p, q)) = (-1)^{\lfloor (p+q)^2/4 \rfloor - pq}$. -/
@[expose] def unitaryArchKottwitzSign (p q : ℕ) : ℤˣ := (-1 : ℤˣ) ^ ((p + q) ^ 2 / 4 - p * q)
/-- Endoscopic Kottwitz inner-form sign ratio $e(G) / (e(H_1) e(H_2))$. -/
@[expose] def endoscopicKottwitzRatio (p₁ q₁ p₂ q₂ : ℕ) : ℤˣ := unitaryArchKottwitzSign
  (p₁ + p₂) (q₁ + q₂) / (unitaryArchKottwitzSign p₁ q₁ * unitaryArchKottwitzSign p₂ q₂)
/-- **Kottwitz Sign Ratio Compatibility**: swap, principal, cocycle, low-rank, global product. -/
theorem endoscopicKottwitzRatio_compat (p₁ q₁ p₂ q₂ p₃ q₃ : ℕ) :
    endoscopicKottwitzRatio p₁ q₁ p₂ q₂ = endoscopicKottwitzRatio p₂ q₂ p₁ q₁ ∧
    endoscopicKottwitzRatio p₁ q₁ 0 0 = 1 ∧
    endoscopicKottwitzRatio (p₁ + p₂) (q₁ + q₂) p₃ q₃ * endoscopicKottwitzRatio p₁ q₁ p₂ q₂ =
      endoscopicKottwitzRatio p₁ q₁ (p₂ + p₃) (q₂ + q₃) * endoscopicKottwitzRatio p₂ q₂ p₃ q₃ ∧
    (endoscopicKottwitzRatio 1 0 1 0 = -1 ∧ endoscopicKottwitzRatio 2 0 1 0 = -1 ∧
      endoscopicKottwitzRatio 3 0 1 0 = 1 ∧ endoscopicKottwitzRatio 2 0 2 0 = 1) ∧
    ∀ {ι : Type*} (S : Finset ι) (eG eH₁ eH₂ : ι → ℤˣ),
      (∏ v ∈ S, eG v = 1) → (∏ v ∈ S, eH₁ v = 1) → (∏ v ∈ S, eH₂ v = 1) →
      ∏ v ∈ S, eG v / (eH₁ v * eH₂ v) = 1 :=
  ⟨by unfold endoscopicKottwitzRatio; rw [add_comm p₁ p₂, add_comm q₁ q₂, mul_comm],
   by unfold endoscopicKottwitzRatio unitaryArchKottwitzSign; simp,
   by unfold endoscopicKottwitzRatio; rw [Nat.add_assoc p₁ p₂ p₃, Nat.add_assoc q₁ q₂ q₃]
      simp only [div_eq_mul_inv, mul_inv]
      rw [show ∀ a b c d e : ℤˣ, a * (b⁻¹ * c⁻¹) * (b * (d⁻¹ * e⁻¹)) = a * ((b⁻¹ * b) *
        (d⁻¹ * e⁻¹ * c⁻¹)) from fun _ _ _ _ _ ↦ by ac_rfl, inv_mul_cancel, one_mul,
        show ∀ a b c d e : ℤˣ, a * (d⁻¹ * b⁻¹) * (b * (e⁻¹ * c⁻¹)) = a * ((b⁻¹ * b) *
        (d⁻¹ * e⁻¹ * c⁻¹)) from fun _ _ _ _ _ ↦ by ac_rfl, inv_mul_cancel, one_mul],
   by simp [endoscopicKottwitzRatio, unitaryArchKottwitzSign, pow_succ],
   fun S eG eH₁ eH₂ hG hH₁ hH₂ ↦ by
     rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hG, hH₁, hH₂]; simp⟩
/-! ### §5. Low-Rank Explicit Classifications ($n = 1, 2, 3, 4$) & Sharpness Counterexamples -/
/-- Low-rank classification for $\mathrm{U}(1),\mathrm{U}(2),\mathrm{U}(3),\mathrm{U}(4)$. -/
theorem lowRank_u1_to_u4_classification :
    (Nat.card (EllipticEndoscopicClass 1) = 1 ∧ unorderedEndoscopicReps 1 = {(1, 0)} ∧
      Nat.card (EndoscopicOutGroup 1 0) = 1 ∧ stabilizationWeight 1 0 = 1 ∧
      (∑ p ∈ unorderedEndoscopicReps 1, stabilizationWeight p.1 p.2) = 1) ∧
    (Nat.card (EllipticEndoscopicClass 2) = 2 ∧ unorderedEndoscopicReps 2 = {(2, 0), (1, 1)} ∧
      Nat.card (EndoscopicOutGroup 2 0) = 1 ∧ stabilizationWeight 2 0 = 1 ∧
      Nat.card (EndoscopicOutGroup 1 1) = 2 ∧ stabilizationWeight 1 1 = 1 / 4 ∧
      (∑ p ∈ unorderedEndoscopicReps 2, stabilizationWeight p.1 p.2) = 5 / 4) ∧
    (Nat.card (EllipticEndoscopicClass 3) = 2 ∧ unorderedEndoscopicReps 3 = {(3, 0), (2, 1)} ∧
      Nat.card (EndoscopicOutGroup 2 1) = 1 ∧ stabilizationWeight 2 1 = 1 / 2 ∧
      (UnitaryEndoscopicSplit.mkCanonical 2 1).κ₁ = -1 ∧
      (UnitaryEndoscopicSplit.mkCanonical 2 1).κ₂ = 1 ∧
      (∑ p ∈ unorderedEndoscopicReps 3, stabilizationWeight p.1 p.2) = 3 / 2) ∧
    (Nat.card (EllipticEndoscopicClass 4) = 3 ∧
      unorderedEndoscopicReps 4 = {(4, 0), (3, 1), (2, 2)} ∧
      stabilizationWeight 4 0 = 1 ∧ stabilizationWeight 3 1 = 1 / 2 ∧
      Nat.card (EndoscopicOutGroup 2 2) = 2 ∧ stabilizationWeight 2 2 = 1 / 4 ∧
      (∑ p ∈ unorderedEndoscopicReps 4, stabilizationWeight p.1 p.2) = 7 / 4) :=
  have hsum : ∀ n, 0 < n → ∑ p ∈ unorderedEndoscopicReps n, stabilizationWeight p.1 p.2 =
      ((n : ℚ) + 3) / 4 := fun _ hn ↦ sum_stabilizationWeight_eq hn
  have h1 : ∀ a b, 0 < a → 0 < b → a ≠ b → stabilizationWeight a b = 1 / 2 := fun a b ha hb hne ↦
    (stabilizationWeight_cases a b).2.1 ha hb hne
  ⟨⟨(card_ellipticEndoscopicClass 1).1, by ext ⟨a, b⟩; simp [unorderedEndoscopicReps],
    by rw [card_endoscopicOutGroup]; simp, (stabilizationWeight_cases 1 0).1 (Or.inr rfl),
    by rw [hsum 1 (by norm_num)]; norm_num⟩,
   ⟨(card_ellipticEndoscopicClass 2).1, by ext ⟨a, b⟩; simp [unorderedEndoscopicReps]; omega,
    by rw [card_endoscopicOutGroup]; simp, (stabilizationWeight_cases 2 0).1 (Or.inr rfl),
    by rw [card_endoscopicOutGroup]; simp, (stabilizationWeight_cases 1 1).2.2.1 (by norm_num) rfl,
    by rw [hsum 2 (by norm_num)]; norm_num⟩,
   ⟨(card_ellipticEndoscopicClass 3).1, by ext ⟨a, b⟩; simp [unorderedEndoscopicReps]; omega,
    by rw [card_endoscopicOutGroup]; simp, h1 2 1 (by norm_num) (by norm_num) (by norm_num),
    by simp [UnitaryEndoscopicSplit.mkCanonical, UnitaryEndoscopicSplit.κ₁],
    by simp [UnitaryEndoscopicSplit.mkCanonical, UnitaryEndoscopicSplit.κ₂],
    by rw [hsum 3 (by norm_num)]; norm_num⟩,
   ⟨(card_ellipticEndoscopicClass 4).1, by ext ⟨a, b⟩; simp [unorderedEndoscopicReps]; omega,
    (stabilizationWeight_cases 4 0).1 (Or.inr rfl),
    h1 3 1 (by norm_num) (by norm_num) (by norm_num), by rw [card_endoscopicOutGroup]; simp,
    (stabilizationWeight_cases 2 2).2.2.1 (by norm_num) rfl,
    by rw [hsum 4 (by norm_num)]; norm_num⟩⟩
/-- **Sharpness 1**: trivial characters fail `IsParityCharPair` and admit no $L$-embedding. -/
theorem sharpness_wrongParity_breaks_endoscopicLHom :
    ¬ IsParityCharPair signWeilInvolution 1 1 1 1 ∧
      ¬ ∃ ξ : UnitaryProdDualLGroup 1 1 signWeilInvolution →*
          UnitaryDualLGroup 2 signWeilInvolution,
        (∀ a : ℤˣ, ξ ⟨(1, 1), QuadWeilGroup.ofBase signWeilInvolution a⟩ =
          ⟨blockDiagGLPair 1 1 (dualScalarGL 1 1, dualScalarGL 1 1),
            QuadWeilGroup.ofBase signWeilInvolution a⟩) ∧
        ξ ⟨(1, 1), QuadWeilGroup.frob signWeilInvolution⟩ =
          ⟨blockEndoscopicIntertwiner 1 1, QuadWeilGroup.frob signWeilInvolution⟩ :=
  have hnot : ¬ IsParityCharPair signWeilInvolution 1 1 1 1 := fun h ↦ by
    have hv := congrArg Units.val h.2.2.1; simp [intSignUnit] at hv; norm_num at hv
  ⟨hnot, fun ⟨ξ, hB, hF⟩ ↦ hnot (unitaryEndoscopicLHom_parity_necessary signWeilInvolution
    (by norm_num) (by norm_num) 1 1 ξ hB hF)⟩
/-- **Sharpness 2**: symmetric $n_1 = n_2 > 0$ breaks $|\mathrm{Out}| = 1$ via `blockSwapGL m`. -/
theorem sharpness_symmetric_breaks_trivialOut {m : ℕ} (hm : 0 < m) :
    blockSwapGL m ∈ endoscopicAutSubgroup m m ∧
      blockSwapGL m * canonicalDualSemisimple m m * (blockSwapGL m)⁻¹ ≠
        canonicalDualSemisimple m m ∧
      Nat.card (EndoscopicOutGroup m m) ≠ 1 ∧ stabilizationWeight m m ≠ 1 / 2 :=
  ⟨Or.inr (blockSwapGL_conj_semisimple m), by
    rw [blockSwapGL_conj_semisimple]; intro heq
    let idx : Fin (m + m) := finSumFinEquiv (Sum.inl ⟨0, hm⟩)
    have hv := congrArg (fun g : GL (Fin (m + m)) ℂ ↦ g.val idx idx) heq
    simp only [negDualSemisimple, canonicalDualSemisimple, diagSignGL, diagSignMatrix,
      centralNegSign, canonicalSignVec, idx, Matrix.diagonal_apply_eq, Equiv.symm_apply_apply,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hv; norm_num at hv,
   by rw [card_endoscopicOutGroup, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hm⟩ h)]; norm_num,
   by rw [(stabilizationWeight_cases m m).2.2.1 hm rfl]; norm_num⟩
/-- **Sharpness 3**: non-involutive $s_0 = \mathrm{diag}(1,2,3)$ has abelian centralizer. -/
theorem sharpness_nonInvolutive_breaks_unitaryCentralizer :
    let s₀ : GL (Fin 3) ℂ := diagUnitsGL (fun i ↦
      Units.mk0 ((i.val + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
    s₀ * s₀ ≠ 1 ∧
    (∀ A B : GL (Fin 3) ℂ, A ∈ Subgroup.centralizer ({s₀} : Set (GL (Fin 3) ℂ)) →
      B ∈ Subgroup.centralizer ({s₀} : Set (GL (Fin 3) ℂ)) → A * B = B * A) ∧
    (∀ ε : Fin 3 → ℤˣ, 2 ≤ posSignCount ε ∨ 2 ≤ negSignCount ε) ∧
    (∃ A B : GL (Fin 3) ℂ,
      A ∈ Subgroup.centralizer ({canonicalDualSemisimple 2 1} : Set (GL (Fin 3) ℂ)) ∧
      B ∈ Subgroup.centralizer ({canonicalDualSemisimple 2 1} : Set (GL (Fin 3) ℂ)) ∧
      A * B ≠ B * A) := by
  intro s₀
  have hdiag : ∀ g : GL (Fin 3) ℂ, g ∈ Subgroup.centralizer ({s₀} : Set (GL (Fin 3) ℂ)) →
      g.val = Matrix.diagonal (fun i ↦ g.val i i) := fun g hg ↦ by
    ext i j; by_cases hij : i = j; · subst hij; simp
    simp only [Matrix.diagonal_apply, hij, ↓reduceIte]
    have hmul : s₀.val * g.val = g.val * s₀.val := congrArg Units.val (hg s₀ rfl)
    have hc := congrFun (congrFun hmul i) j
    change (Matrix.diagonal (fun k : Fin 3 ↦ ((k.val + 1 : ℕ) : ℂ)) * g.val) i j =
      (g.val * Matrix.diagonal (fun k : Fin 3 ↦ ((k.val + 1 : ℕ) : ℂ))) i j at hc
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hc
    exact (mul_eq_zero.mp (by rw [sub_mul, hc]; ring)).resolve_left
      (fun (h0 : ((i.val + 1 : ℕ) : ℂ) - ((j.val + 1 : ℕ) : ℂ) = 0) ↦
        hij (Fin.ext (by have := Nat.cast_injective (R := ℂ) (sub_eq_zero.mp h0); omega)))
  let P₂ := permMatrixGL (Equiv.swap (0 : Fin 2) 1)
  let D₂ := diagUnitsGL (fun k : Fin 2 ↦ if k = 0 then Units.mk0 2 (by norm_num) else 1)
  let A := centralizerBlockEquiv 2 1 (P₂, 1); let B := centralizerBlockEquiv 2 1 (D₂, 1)
  refine ⟨fun h ↦ by
      have hv := congrArg (fun g : GL (Fin 3) ℂ ↦ g.val 1 1) h
      simp [s₀, diagUnitsGL, Matrix.mul_apply, Fin.sum_univ_three] at hv; norm_num at hv,
    fun U V hU hV ↦ Units.ext (by
      change U.val * V.val = V.val * U.val
      rw [hdiag U hU, hdiag V hV, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact mul_comm _ _),
    fun ε ↦ by have := posSignCount_add_negSignCount ε; omega,
    ⟨A.1, B.1, A.2, B.2, fun hcomm ↦ by
      have h2 : P₂ * D₂ = D₂ * P₂ := congrArg Prod.fst ((centralizerBlockEquiv 2 1).injective
        (show centralizerBlockEquiv 2 1 ((P₂, 1) * (D₂, 1)) =
            centralizerBlockEquiv 2 1 ((D₂, 1) * (P₂, 1)) by
          rw [map_mul, map_mul]; exact Subtype.ext hcomm))
      have hv := congrArg (fun g : GL (Fin 2) ℂ ↦ g.val 0 1) h2
      change (ueg_pMat (Equiv.swap (0 : Fin 2) 1) * D₂.val) 0 1 =
        (D₂.val * ueg_pMat (Equiv.swap (0 : Fin 2) 1)) 0 1 at hv
      simp [D₂, diagUnitsGL, ueg_pMat, Matrix.mul_diagonal, Matrix.diagonal_mul] at hv⟩⟩
/-- **Sharpness 4**: dropping center quotient double-counts $(n_1,n_2)$ ($n/2+1 < n+1$). -/
theorem sharpness_noCenterQuotient_doubleCounts {n : ℕ} (hn : 0 < n) :
    Nat.card (EllipticEndoscopicClass n) < (orderedEndoscopicSplits n).card ∧
      ¬ (∃ σ : Equiv.Perm (Fin 3), weylConjSign σ (canonicalSignVec 2 1) =
          centralNegSign (canonicalSignVec 2 1)) ∧
      Quotient.mk (endoscopicSignSetoid 3) (canonicalSignVec 2 1) =
        Quotient.mk (endoscopicSignSetoid 3) (centralNegSign (canonicalSignVec 2 1)) :=
  ⟨by rw [(card_ellipticEndoscopicClass n).1, (card_ellipticEndoscopicClass n).2.2]; omega,
   fun h ↦ by
     have hp := (exists_perm_eq_iff_posSignCount_eq _ _).mp h
     rw [(diagSignMatrix_centralNeg _).2.1, (posSignCount_canonicalSignVec 2 1).1,
       (posSignCount_canonicalSignVec 2 1).2] at hp; omega,
   Quotient.sound ⟨1, -1, fun _ ↦ by simp [centralNegSign]⟩⟩
/-- **Sharpness 5**: standard vs. twisted base-change Frobenius lifts are not conjugate. -/
theorem sharpness_std_vs_twisted_baseChange_not_conjugate {A : Type*} [CommGroup A]
    (I : QuadWeilInvolution A) {n : ℕ} (hn : 0 < n) :
    ¬ ∃ g : GL (Fin n) ℂ × GL (Fin n) ℂ,
      (⟨g, 1⟩ : ResGLDualLGroup n I) * ⟨(1, 1), QuadWeilGroup.frob I⟩ *
          (⟨g, 1⟩ : ResGLDualLGroup n I)⁻¹ =
        ⟨(1, dualScalarGL n (-1)), QuadWeilGroup.frob I⟩ := by
  rintro ⟨⟨g₁, g₂⟩, hconj⟩
  have hsq := congrArg (fun x : ResGLDualLGroup n I ↦ (x * x).dual.1) hconj
  rw [show ∀ x y : ResGLDualLGroup n I, (x * y * x⁻¹) * (x * y * x⁻¹) = x * (y * y) * x⁻¹ from
      fun _ _ ↦ by group,
    show ((⟨(g₁, g₂), 1⟩ : ResGLDualLGroup n I) * (⟨(1, 1), QuadWeilGroup.frob I⟩ *
        ⟨(1, 1), QuadWeilGroup.frob I⟩) * (⟨(g₁, g₂), 1⟩ : ResGLDualLGroup n I)⁻¹).dual.1 = 1 by
      change g₁ * (1 * 1) * g₁⁻¹ = 1; simp,
    show ((⟨(1, dualScalarGL n (-1)), QuadWeilGroup.frob I⟩ : ResGLDualLGroup n I) *
        ⟨(1, dualScalarGL n (-1)), QuadWeilGroup.frob I⟩).dual.1 = dualScalarGL n (-1) from
      one_mul _] at hsq
  have hv := congrArg (fun g : GL (Fin n) ℂ ↦ g.val ⟨0, hn⟩ ⟨0, hn⟩) hsq
  simp [dualScalarGL] at hv; norm_num at hv
end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
