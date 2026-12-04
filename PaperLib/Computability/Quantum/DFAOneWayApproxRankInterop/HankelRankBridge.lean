/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.AutomaticStructure
public import PaperLib.Computability.CommunicationComplexity.ApproximateRank
public import PaperLib.InformationTheory.Quantum.Measurement.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import PaperLib.LinearAlgebra.Matrix.HadamardFactorization
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Finite-Automaton Hankel Matrices, Submultiplicative Approximate Rank, and Quantum Bounds

This module bridges deterministic finite automata (`FinDFA`), entrywise $\ell_\infty$ approximate
matrix rank (`Matrix.approxRank`), and one-way / two-way quantum communication protocols
(`OneWayQuantumProtocol`, `TwoWayQuantumProtocol`) under standard Lean axioms.

## Source correspondence

Corresponds to `HankelRankBridge.tex`, `\label{q-hankel:sec:main}`.
-/

public section
namespace Computability.AntimirovGreibachRankInterop
noncomputable section
open scoped ComplexOrder Kronecker Matrix

/-! ### Section 1: Hankel Communication Matrices of `FinDFA` and `AutomaticStructure` Transport -/

/-- The Hankel communication matrix of a formal language `L : Language α`. -/
def langHankelMatrix {α ι κ : Type*} (L : Language α) (rows : ι → List α)
    (cols : κ → List α) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ @ite ℝ (rows i ++ cols j ∈ L) (Classical.propDecidable _) 1 0
/-- Definitional unfolding of `langHankelMatrix`. -/
theorem langHankelMatrix_def {α ι κ : Type*} (L : Language α) (rows : ι → List α)
    (cols : κ → List α) : langHankelMatrix L rows cols =
      Matrix.of fun i j ↦ @ite ℝ (rows i ++ cols j ∈ L) (Classical.propDecidable _) 1 0 := by rfl
/-- Entrywise evaluation of `langHankelMatrix`. -/
@[simp, grind =] theorem langHankelMatrix_apply {α ι κ : Type*} (L : Language α)
    (rows : ι → List α) (cols : κ → List α) (i : ι) (j : κ) : langHankelMatrix L rows cols i j =
      @ite ℝ (rows i ++ cols j ∈ L) (Classical.propDecidable _) 1 0 := by rfl
/-- The Hankel communication matrix of a finite automaton `M : FinDFA α`. -/
def finDFAHankelMatrix {α ι κ : Type*} (M : FinDFA α) (rows : ι → List α)
    (cols : κ → List α) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ if M.evalBool (rows i ++ cols j) then 1 else 0
/-- Definitional unfolding of `finDFAHankelMatrix`. -/
theorem finDFAHankelMatrix_def {α ι κ : Type*} (M : FinDFA α) (rows : ι → List α)
    (cols : κ → List α) : finDFAHankelMatrix M rows cols =
      Matrix.of fun i j ↦ if M.evalBool (rows i ++ cols j) then 1 else 0 := by rfl
/-- Entrywise evaluation of `finDFAHankelMatrix`. -/
@[simp, grind =] theorem finDFAHankelMatrix_apply {α ι κ : Type*} (M : FinDFA α)
    (rows : ι → List α) (cols : κ → List α) (i : ι) (j : κ) :
    finDFAHankelMatrix M rows cols i j = if M.evalBool (rows i ++ cols j) then 1 else 0 := by rfl
/-- `finDFAHankelMatrix M rows cols` coincides with `langHankelMatrix M.accepts rows cols`. -/
theorem finDFAHankelMatrix_eq_langHankelMatrix {α ι κ : Type*} (M : FinDFA α)
    (rows : ι → List α) (cols : κ → List α) :
    finDFAHankelMatrix M rows cols = langHankelMatrix M.accepts rows cols := by
  ext i j; simp only [finDFAHankelMatrix_apply, langHankelMatrix_apply, FinDFA.mem_accepts_iff]
/-- Curried product-domain real function representing the Hankel matrix of `M`. -/
def finDFAHankelFun {α ι κ : Type*} (M : FinDFA α) (rows : ι → List α)
    (cols : κ → List α) : ι × κ → ℝ :=
  fun p ↦ if M.evalBool (rows p.1 ++ cols p.2) then 1 else 0
/-- Definitional unfolding of `finDFAHankelFun`. -/
theorem finDFAHankelFun_def {α ι κ : Type*} (M : FinDFA α) (rows : ι → List α)
    (cols : κ → List α) :
    finDFAHankelFun M rows cols = fun p ↦ if M.evalBool (rows p.1 ++ cols p.2) then 1 else 0 := by
  rfl
/-- Pointwise evaluation of `finDFAHankelFun`. -/
@[simp, grind =] theorem finDFAHankelFun_apply {α ι κ : Type*} (M : FinDFA α)
    (rows : ι → List α) (cols : κ → List α) (p : ι × κ) :
    finDFAHankelFun M rows cols p = if M.evalBool (rows p.1 ++ cols p.2) then 1 else 0 := by rfl
/-- Equivalence between `IsEpsApproxMatrix` for `finDFAHankelFun` and `Matrix.linfNorm`. -/
theorem isEpsApproxMatrix_finDFAHankel_iff_linfNorm_le {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : FinDFA α) (rows : ι → List α) (cols : κ → List α) (A : Matrix ι κ ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    CommunicationComplexity.IsEpsApproxMatrix (finDFAHankelFun M rows cols)
        (fun p : ι × κ ↦ A p.1 p.2) ε ↔ (A - finDFAHankelMatrix M rows cols).linfNorm ≤ ε := by
  rw [CommunicationComplexity.isEpsApproxMatrix_iff_linfNorm_sub_le _ _ hε]
  have h1 : Matrix.of (Function.curry (fun p : ι × κ ↦ A p.1 p.2)) = A := by ext i j; rfl
  have h2 : Matrix.of (Function.curry (finDFAHankelFun M rows cols)) =
      finDFAHankelMatrix M rows cols := by ext i j; simp
  rw [h1, h2]
/-- Alphabet pullback `FinDFA.comap` transports `finDFAHankelMatrix`. -/
theorem finDFAHankelMatrix_comap {α β ι κ : Type*} (f : β → α) (M : FinDFA α)
    (rows : ι → List β) (cols : κ → List β) : finDFAHankelMatrix (M.comap f) rows cols =
      finDFAHankelMatrix M (fun i ↦ (rows i).map f) (fun j ↦ (cols j).map f) := by
  ext i j; simp [finDFAHankelMatrix_apply, FinDFA.evalBool_comap, List.map_append]
/-- Option lifting `FinDFA.liftOption` transports `finDFAHankelMatrix` via `List.filterMap id`. -/
theorem finDFAHankelMatrix_liftOption {α ι κ : Type*} (M : FinDFA α)
    (rows : ι → List (Option α)) (cols : κ → List (Option α)) :
    finDFAHankelMatrix M.liftOption rows cols =
      finDFAHankelMatrix M (fun i ↦ (rows i).filterMap id) (fun j ↦ (cols j).filterMap id) := by
  ext i j; simp [finDFAHankelMatrix_apply, FinDFA.evalBool_liftOption, List.filterMap_append]
/-- Entrywise evaluation of `finDFAHankelMatrix` for `FinDFA.ofEquiv`. -/
theorem finDFAHankelMatrix_ofEquiv {α Q ι κ : Type*} {N : ℕ} (e : Q ≃ Fin N)
    (step : Q → α → Q) (start : Q) (accept : Q → Bool) (rows : ι → List α) (cols : κ → List α)
    (i : ι) (j : κ) : finDFAHankelMatrix (FinDFA.ofEquiv e step start accept) rows cols i j =
      if accept ((rows i ++ cols j).foldl step start) then 1 else 0 := by
  simp [finDFAHankelMatrix_apply, FinDFA.evalBool_ofEquiv]
/-- The Hankel matrix of `M₁.prodInter M₂` is the Hadamard product of the Hankel matrices. -/
theorem finDFAHankelMatrix_prodInter_eq_hadamard {α ι κ : Type*} (M₁ M₂ : FinDFA α)
    (rows : ι → List α) (cols : κ → List α) : finDFAHankelMatrix (M₁.prodInter M₂) rows cols =
      finDFAHankelMatrix M₁ rows cols ⊙ finDFAHankelMatrix M₂ rows cols := by
  ext i j; simp only [finDFAHankelMatrix_apply, Matrix.hadamard_apply, FinDFA.evalBool_prodInter]
  cases M₁.evalBool (rows i ++ cols j) <;> cases M₂.evalBool (rows i ++ cols j) <;> norm_num
/-- The Hankel matrix of the complement automaton `M.compl` equals `J - finDFAHankelMatrix`. -/
theorem finDFAHankelMatrix_compl {α ι κ : Type*} (M : FinDFA α)
    (rows : ι → List α) (cols : κ → List α) : finDFAHankelMatrix M.compl rows cols =
      Matrix.of (fun _ _ ↦ (1 : ℝ)) - finDFAHankelMatrix M rows cols := by
  ext i j; simp only [finDFAHankelMatrix_apply, Matrix.sub_apply, Matrix.of_apply,
    FinDFA.evalBool_compl]
  rcases Bool.dichotomy (M.evalBool (rows i ++ cols j)) with h | h <;> simp [h]
/-- `Matrix.linfNorm` is invariant under reindexing by `FinDFA.boolFunEquivFin`. -/
theorem linfNorm_submatrix_boolFunEquivFin (n₁ n₂ : ℕ)
    (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₂)) ℝ) :
    (A.submatrix (FinDFA.boolFunEquivFin n₁) (FinDFA.boolFunEquivFin n₂)).linfNorm = A.linfNorm :=
  Matrix.linfNorm_submatrix_equiv (FinDFA.boolFunEquivFin n₁) (FinDFA.boolFunEquivFin n₂) A
/-- `Matrix.approxRank` is invariant under reindexing by `FinDFA.boolFunEquivFin`. -/
theorem approxRank_submatrix_boolFunEquivFin (n₁ n₂ : ℕ) (γ : ℝ)
    (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₂)) ℝ) :
    (A.submatrix (FinDFA.boolFunEquivFin n₁) (FinDFA.boolFunEquivFin n₂)).approxRank γ =
      A.approxRank γ :=
  Matrix.approxRank_submatrix_equiv (FinDFA.boolFunEquivFin n₁) (FinDFA.boolFunEquivFin n₂) γ A
/-- State-indicator left factor `L_{i, q} = 1_{[M.eval(rows i) = q]}` for a `FinDFA`. -/
def finDFALeftFactor {α ι : Type*} (M : FinDFA α) (rows : ι → List α) :
    Matrix ι (Fin M.stateCount) ℝ := Matrix.of fun i q ↦ if M.eval (rows i) = q then 1 else 0
/-- Definitional unfolding of `finDFALeftFactor`. -/
theorem finDFALeftFactor_def {α ι : Type*} (M : FinDFA α) (rows : ι → List α) :
    finDFALeftFactor M rows = Matrix.of fun i q ↦ if M.eval (rows i) = q then 1 else 0 := by rfl
/-- Entrywise evaluation of `finDFALeftFactor`. -/
@[simp, grind =] theorem finDFALeftFactor_apply {α ι : Type*} (M : FinDFA α) (rows : ι → List α)
    (i : ι) (q : Fin M.stateCount) :
    finDFALeftFactor M rows i q = if M.eval (rows i) = q then 1 else 0 := by rfl
/-- Suffix-acceptance right factor `R_{q, j} = 1_{[M.accept(M.evalFrom q (cols j))]}`. -/
def finDFARightFactor {α κ : Type*} (M : FinDFA α) (cols : κ → List α) :
    Matrix (Fin M.stateCount) κ ℝ :=
  Matrix.of fun q j ↦ if M.accept (M.evalFrom q (cols j)) then 1 else 0
/-- Definitional unfolding of `finDFARightFactor`. -/
theorem finDFARightFactor_def {α κ : Type*} (M : FinDFA α) (cols : κ → List α) :
    finDFARightFactor M cols =
      Matrix.of fun q j ↦ if M.accept (M.evalFrom q (cols j)) then 1 else 0 := by rfl
/-- Entrywise evaluation of `finDFARightFactor`. -/
@[simp, grind =] theorem finDFARightFactor_apply {α κ : Type*} (M : FinDFA α) (cols : κ → List α)
    (q : Fin M.stateCount) (j : κ) :
    finDFARightFactor M cols q j = if M.accept (M.evalFrom q (cols j)) then 1 else 0 := by rfl
/-- Explicit `Fin M.stateCount`-inner-dimension rank factorization of `finDFAHankelMatrix`. -/
theorem finDFALeftFactor_mul_finDFARightFactor {α ι κ : Type*} (M : FinDFA α)
    (rows : ι → List α) (cols : κ → List α) :
    finDFALeftFactor M rows * finDFARightFactor M cols = finDFAHankelMatrix M rows cols := by
  ext i j; simp only [Matrix.mul_apply, finDFALeftFactor_apply, finDFARightFactor_apply,
    finDFAHankelMatrix_apply]
  rw [Finset.sum_eq_single (M.eval (rows i)) (fun _ _ hq ↦ by simp [Ne.symm hq])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp [FinDFA.evalBool_def, FinDFA.eval_append]
/-- Exact and approximate rank of any Hankel matrix of a `FinDFA M` are at most `M.stateCount`. -/
theorem finDFA_communicationMatrix_rankBound {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : FinDFA α) (rows : ι → List α) (cols : κ → List α) :
    (finDFAHankelMatrix M rows cols).rank ≤ M.stateCount ∧
      ∀ ε : ℝ, 0 ≤ ε → (finDFAHankelMatrix M rows cols).approxRank ε ≤ M.stateCount := by
  have hrank : (finDFAHankelMatrix M rows cols).rank ≤ M.stateCount := by
    rw [← finDFALeftFactor_mul_finDFARightFactor M rows cols]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin M.stateCount))
  exact ⟨hrank, fun ε hε ↦ (Matrix.approxRank_le_rank hε _).trans hrank⟩
/-- For `ε ≥ 0`, the `ε`-approximate rank of `finDFAHankelMatrix` is at most its exact rank. -/
theorem finDFA_communicationMatrix_approxRank_le_rank {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : FinDFA α) (rows : ι → List α) (cols : κ → List α) {ε : ℝ} (hε : 0 ≤ ε) :
    (finDFAHankelMatrix M rows cols).approxRank ε ≤ (finDFAHankelMatrix M rows cols).rank :=
  Matrix.approxRank_le_rank hε _
/-- Rank and approximate-rank bound for `FinDFA.comap`. -/
theorem finDFA_comap_communicationMatrix_rankBound {α β ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : β → α) (M : FinDFA α) (rows : ι → List β) (cols : κ → List β) :
    (finDFAHankelMatrix (M.comap f) rows cols).rank ≤ M.stateCount ∧
      ∀ ε : ℝ, 0 ≤ ε → (finDFAHankelMatrix (M.comap f) rows cols).approxRank ε ≤ M.stateCount := by
  have hsc : (M.comap f).stateCount = M.stateCount := by rw [FinDFA.comap_def]
  simpa [hsc] using finDFA_communicationMatrix_rankBound (M.comap f) rows cols
/-- Rank and approximate-rank bound for `FinDFA.liftOption`. -/
theorem finDFA_liftOption_communicationMatrix_rankBound {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : FinDFA α) (rows : ι → List (Option α)) (cols : κ → List (Option α)) :
    (finDFAHankelMatrix M.liftOption rows cols).rank ≤ M.stateCount ∧
      ∀ ε : ℝ, 0 ≤ ε → (finDFAHankelMatrix M.liftOption rows cols).approxRank ε ≤ M.stateCount := by
  have hsc : M.liftOption.stateCount = M.stateCount := by rw [FinDFA.liftOption_def]
  simpa [hsc] using finDFA_communicationMatrix_rankBound M.liftOption rows cols
/-- Rank and approximate-rank bound for `FinDFA.ofEquiv`. -/
theorem finDFA_ofEquiv_communicationMatrix_rankBound {α Q ι κ : Type*} [Fintype ι] [Fintype κ]
    {N : ℕ} (e : Q ≃ Fin N) (step : Q → α → Q) (start : Q) (accept : Q → Bool)
    (rows : ι → List α) (cols : κ → List α) :
    (finDFAHankelMatrix (FinDFA.ofEquiv e step start accept) rows cols).rank ≤ N ∧
      ∀ ε : ℝ, 0 ≤ ε →
        (finDFAHankelMatrix (FinDFA.ofEquiv e step start accept) rows cols).approxRank ε ≤ N := by
  have hsc : (FinDFA.ofEquiv e step start accept).stateCount = N := by rw [FinDFA.ofEquiv_def]
  simpa [hsc] using
    finDFA_communicationMatrix_rankBound (FinDFA.ofEquiv e step start accept) rows cols
/-- Any matrix `A` satisfying `IsEpsApproxMatrix` against `finDFAHankelFun` upper-bounds
`(finDFAHankelMatrix M rows cols).approxRank ε` by `A.rank`. -/
theorem approxRank_le_of_isEpsApproxMatrix {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : FinDFA α) (rows : ι → List α) (cols : κ → List α) (A : Matrix ι κ ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : CommunicationComplexity.IsEpsApproxMatrix (finDFAHankelFun M rows cols)
      (fun p : ι × κ ↦ A p.1 p.2) ε) :
    (finDFAHankelMatrix M rows cols).approxRank ε ≤ A.rank :=
  Matrix.approxRank_le_of_linfNorm_sub_le
    ((isEpsApproxMatrix_finDFAHankel_iff_linfNorm_le M rows cols A hε).mp h)

/-! ### Section 2: `approxRank` Zero Tolerance, Antitonicity, and Submultiplicativity -/

/-- At zero tolerance, `Matrix.approxRank` coincides with exact matrix rank. -/
theorem approxRank_zero_eq_exactRank_simp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : M.approxRank 0 = M.rank := Matrix.approxRank_zero M
/-- Antitonicity of `Matrix.approxRank` in the tolerance parameter for `0 ≤ ε₁ ≤ ε₂`. -/
theorem approxRank_antitone {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ε₁ ε₂ : ℝ} (h0 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (M : Matrix ι κ ℝ) :
    M.approxRank ε₂ ≤ M.approxRank ε₁ := Matrix.approxRank_anti h0 h12 M
/-- Subadditivity of `Matrix.approxRank` under matrix addition and tolerance addition. -/
theorem approxRank_add_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) (M₁ M₂ : Matrix ι κ ℝ) :
    (M₁ + M₂).approxRank (ε₁ + ε₂) ≤ M₁.approxRank ε₁ + M₂.approxRank ε₂ := by
  obtain ⟨A₁, hA₁, hr₁⟩ := Matrix.exists_linfNorm_sub_le_and_rank_eq h1 M₁
  obtain ⟨A₂, hA₂, hr₂⟩ := Matrix.exists_linfNorm_sub_le_and_rank_eq h2 M₂
  have hnorm : ((A₁ + A₂) - (M₁ + M₂)).linfNorm ≤ ε₁ + ε₂ := by
    rw [show A₁ + A₂ - (M₁ + M₂) = (A₁ - M₁) + (A₂ - M₂) by abel]
    exact (Matrix.linfNorm_add_le _ _).trans (add_le_add hA₁ hA₂)
  exact ((Matrix.approxRank_le_of_linfNorm_sub_le hnorm).trans (Matrix.rank_add_le A₁ A₂)).trans_eq
    (by rw [hr₁, hr₂])
/-- Nonzero scalar scaling scales the tolerance of `Matrix.approxRank` by `|c|`. -/
theorem approxRank_smul_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {c : ℝ} (hc : c ≠ 0) (γ : ℝ) (M : Matrix ι κ ℝ) :
    (c • M).approxRank (|c| * γ) = M.approxRank γ := by
  rcases lt_or_ge γ 0 with hγ | hγ
  · rw [Matrix.approxRank_eq_zero_of_lt_zero (mul_neg_of_pos_of_neg (abs_pos.mpr hc) hγ),
      Matrix.approxRank_eq_zero_of_lt_zero hγ]
  · apply le_antisymm
    · obtain ⟨A, hA, hr⟩ := Matrix.exists_linfNorm_sub_le_and_rank_eq hγ M
      have hnorm : (c • A - c • M).linfNorm ≤ |c| * γ := by
        rw [← smul_sub, Matrix.linfNorm_smul]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg c)
      exact (Matrix.approxRank_le_of_linfNorm_sub_le hnorm).trans_eq
        ((Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)).trans hr)
    · obtain ⟨B, hB, hr⟩ :=
        Matrix.exists_linfNorm_sub_le_and_rank_eq (mul_nonneg (abs_nonneg c) hγ) (c • M)
      have hnorm : (c⁻¹ • B - M).linfNorm ≤ γ := by
        rw [show c⁻¹ • B - M = c⁻¹ • (B - c • M) by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul], Matrix.linfNorm_smul, abs_inv]
        exact (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr (abs_nonneg c))).trans_eq
          (by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hc), one_mul])
      exact (Matrix.approxRank_le_of_linfNorm_sub_le hnorm).trans_eq
        ((Matrix.rank_smul_of_mem_nonZeroDivisors B
          (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hc))).trans hr)
/-- Submultiplicativity of `Matrix.linfNorm` under Kronecker product. -/
theorem linfNorm_kronecker_le {ι₁ κ₁ ι₂ κ₂ : Type*} [Fintype ι₁] [Fintype κ₁]
    [Fintype ι₂] [Fintype κ₂] (X : Matrix ι₁ κ₁ ℝ) (Y : Matrix ι₂ κ₂ ℝ) :
    (X ⊗ₖ Y).linfNorm ≤ X.linfNorm * Y.linfNorm := by
  rw [Matrix.linfNorm_le_iff (mul_nonneg (Matrix.linfNorm_nonneg X) (Matrix.linfNorm_nonneg Y))]
  intro i j; rw [Matrix.kronecker_apply, abs_mul]
  exact mul_le_mul (Matrix.abs_apply_le_linfNorm X i.1 j.1)
    (Matrix.abs_apply_le_linfNorm Y i.2 j.2) (abs_nonneg _) (Matrix.linfNorm_nonneg X)
/-- Submultiplicativity of `Matrix.linfNorm` under Hadamard product. -/
theorem linfNorm_hadamard_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X Y : Matrix ι κ ℝ) : (X ⊙ Y).linfNorm ≤ X.linfNorm * Y.linfNorm := by
  rw [Matrix.linfNorm_le_iff (mul_nonneg (Matrix.linfNorm_nonneg X) (Matrix.linfNorm_nonneg Y))]
  intro i j; rw [Matrix.hadamard_apply, abs_mul]
  exact mul_le_mul (Matrix.abs_apply_le_linfNorm X i j)
    (Matrix.abs_apply_le_linfNorm Y i j) (abs_nonneg _) (Matrix.linfNorm_nonneg X)
/-- Entrywise $\ell_\infty$ error bound for Kronecker products `(A₁ ⊗ₖ A₂) - (M₁ ⊗ₖ M₂)`. -/
theorem linfNorm_kronecker_sub_le {ι₁ κ₁ ι₂ κ₂ : Type*} [Fintype ι₁] [Fintype κ₁]
    [Fintype ι₂] [Fintype κ₂] (A₁ M₁ : Matrix ι₁ κ₁ ℝ) (A₂ M₂ : Matrix ι₂ κ₂ ℝ) :
    (A₁ ⊗ₖ A₂ - M₁ ⊗ₖ M₂).linfNorm ≤ (A₁ - M₁).linfNorm * M₂.linfNorm +
      (A₂ - M₂).linfNorm * M₁.linfNorm + (A₁ - M₁).linfNorm * (A₂ - M₂).linfNorm := by
  rw [show A₁ ⊗ₖ A₂ - M₁ ⊗ₖ M₂ = (A₁ - M₁) ⊗ₖ M₂ + M₁ ⊗ₖ (A₂ - M₂) + (A₁ - M₁) ⊗ₖ (A₂ - M₂) by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply]
    ring]
  exact (Matrix.linfNorm_add_le _ _).trans (add_le_add ((Matrix.linfNorm_add_le _ _).trans
    (add_le_add (linfNorm_kronecker_le _ _) ((linfNorm_kronecker_le _ _).trans_eq (mul_comm _ _))))
    (linfNorm_kronecker_le _ _))
/-- Entrywise $\ell_\infty$ error bound for Hadamard products `(A₁ ⊙ A₂) - (M₁ ⊙ M₂)`. -/
theorem linfNorm_hadamard_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A₁ M₁ A₂ M₂ : Matrix ι κ ℝ) :
    (A₁ ⊙ A₂ - M₁ ⊙ M₂).linfNorm ≤ (A₁ - M₁).linfNorm * M₂.linfNorm +
      (A₂ - M₂).linfNorm * M₁.linfNorm + (A₁ - M₁).linfNorm * (A₂ - M₂).linfNorm := by
  rw [show A₁ ⊙ A₂ - M₁ ⊙ M₂ = (A₁ - M₁) ⊙ M₂ + M₁ ⊙ (A₂ - M₂) + (A₁ - M₁) ⊙ (A₂ - M₂) by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply]; ring]
  exact (Matrix.linfNorm_add_le _ _).trans (add_le_add ((Matrix.linfNorm_add_le _ _).trans
    (add_le_add (linfNorm_hadamard_le _ _) ((linfNorm_hadamard_le _ _).trans_eq (mul_comm _ _))))
    (linfNorm_hadamard_le _ _))
/-- Submultiplicativity of `Matrix.approxRank` under the Kronecker product. -/
theorem approxRank_kronecker_le {ι₁ κ₁ ι₂ κ₂ : Type*} [Fintype ι₁] [Fintype κ₁]
    [Fintype ι₂] [Fintype κ₂] (M₁ : Matrix ι₁ κ₁ ℝ) (M₂ : Matrix ι₂ κ₂ ℝ) {ε₁ ε₂ : ℝ}
    (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) :
    (M₁ ⊗ₖ M₂).approxRank (ε₁ * M₂.linfNorm + ε₂ * M₁.linfNorm + ε₁ * ε₂) ≤
      M₁.approxRank ε₁ * M₂.approxRank ε₂ := by
  obtain ⟨A₁, hA₁, hr₁⟩ := Matrix.exists_linfNorm_sub_le_and_rank_eq h1 M₁
  obtain ⟨A₂, hA₂, hr₂⟩ := Matrix.exists_linfNorm_sub_le_and_rank_eq h2 M₂
  exact ((Matrix.approxRank_le_of_linfNorm_sub_le ((linfNorm_kronecker_sub_le A₁ M₁ A₂ M₂).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hA₁ (Matrix.linfNorm_nonneg M₂))
      (mul_le_mul_of_nonneg_right hA₂ (Matrix.linfNorm_nonneg M₁)))
      (mul_le_mul hA₁ hA₂ (Matrix.linfNorm_nonneg _) h1)))).trans
    (Matrix.rank_kronecker A₁ A₂).le).trans_eq (by rw [hr₁, hr₂])
/-- Submultiplicativity of `Matrix.approxRank` under the Hadamard product. -/
theorem approxRank_hadamard_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M₁ M₂ : Matrix ι κ ℝ) {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) :
    (M₁ ⊙ M₂).approxRank (ε₁ * M₂.linfNorm + ε₂ * M₁.linfNorm + ε₁ * ε₂) ≤
      M₁.approxRank ε₁ * M₂.approxRank ε₂ := by
  obtain ⟨A₁, hA₁, hr₁⟩ := Matrix.exists_linfNorm_sub_le_and_rank_eq h1 M₁
  obtain ⟨A₂, hA₂, hr₂⟩ := Matrix.exists_linfNorm_sub_le_and_rank_eq h2 M₂
  exact ((Matrix.approxRank_le_of_linfNorm_sub_le ((linfNorm_hadamard_sub_le A₁ M₁ A₂ M₂).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hA₁ (Matrix.linfNorm_nonneg M₂))
      (mul_le_mul_of_nonneg_right hA₂ (Matrix.linfNorm_nonneg M₁)))
      (mul_le_mul hA₁ hA₂ (Matrix.linfNorm_nonneg _) h1)))).trans
    (Matrix.rank_hadamard_le_of_pid A₁ A₂)).trans_eq (by rw [hr₁, hr₂])
/-- Kronecker submultiplicativity of `Matrix.approxRank` when `‖M₁‖_∞ ≤ 1` and `‖M₂‖_∞ ≤ 1`. -/
theorem approxRank_kronecker_le_of_linfNorm_le_one {ι₁ κ₁ ι₂ κ₂ : Type*} [Fintype ι₁]
    [Fintype κ₁] [Fintype ι₂] [Fintype κ₂] {M₁ : Matrix ι₁ κ₁ ℝ} {M₂ : Matrix ι₂ κ₂ ℝ}
    (hm1 : M₁.linfNorm ≤ 1) (hm2 : M₂.linfNorm ≤ 1) {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) :
    (M₁ ⊗ₖ M₂).approxRank (ε₁ + ε₂ + ε₁ * ε₂) ≤ M₁.approxRank ε₁ * M₂.approxRank ε₂ := by
  have h0 : 0 ≤ ε₁ * M₂.linfNorm + ε₂ * M₁.linfNorm + ε₁ * ε₂ := by
    have := Matrix.linfNorm_nonneg M₁; have := Matrix.linfNorm_nonneg M₂; positivity
  exact (approxRank_antitone h0 (by nlinarith) _).trans (approxRank_kronecker_le M₁ M₂ h1 h2)
/-- Hadamard submultiplicativity of `Matrix.approxRank` when `‖M₁‖_∞ ≤ 1` and `‖M₂‖_∞ ≤ 1`. -/
theorem approxRank_hadamard_le_of_linfNorm_le_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M₁ M₂ : Matrix ι κ ℝ} (hm1 : M₁.linfNorm ≤ 1) (hm2 : M₂.linfNorm ≤ 1) {ε₁ ε₂ : ℝ}
    (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) :
    (M₁ ⊙ M₂).approxRank (ε₁ + ε₂ + ε₁ * ε₂) ≤ M₁.approxRank ε₁ * M₂.approxRank ε₂ := by
  have h0 : 0 ≤ ε₁ * M₂.linfNorm + ε₂ * M₁.linfNorm + ε₁ * ε₂ := by
    have := Matrix.linfNorm_nonneg M₁; have := Matrix.linfNorm_nonneg M₂; positivity
  exact (approxRank_antitone h0 (by nlinarith) _).trans (approxRank_hadamard_le M₁ M₂ h1 h2)
/-- Unified tolerance-antitonicity and Kronecker / Hadamard submultiplicativity for
`Matrix.approxRank`. -/
theorem approxRank_antitone_eps_submult {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M₁ M₂ : Matrix ι κ ℝ) {δ₁ ε₁ δ₂ ε₂ γ : ℝ} (hδ1 : 0 ≤ δ₁) (h1 : δ₁ ≤ ε₁) (hδ2 : 0 ≤ δ₂)
    (h2 : δ₂ ≤ ε₂) (hγ : ε₁ * M₂.linfNorm + ε₂ * M₁.linfNorm + ε₁ * ε₂ ≤ γ) :
    (M₁ ⊗ₖ M₂).approxRank γ ≤ M₁.approxRank δ₁ * M₂.approxRank δ₂ ∧
      (M₁ ⊙ M₂).approxRank γ ≤ M₁.approxRank δ₁ * M₂.approxRank δ₂ := by
  have hε1 : 0 ≤ ε₁ := hδ1.trans h1; have hε2 : 0 ≤ ε₂ := hδ2.trans h2
  have h0 : 0 ≤ ε₁ * M₂.linfNorm + ε₂ * M₁.linfNorm + ε₁ * ε₂ := by
    have := Matrix.linfNorm_nonneg M₁; have := Matrix.linfNorm_nonneg M₂; positivity
  have hmul := Nat.mul_le_mul (approxRank_antitone hδ1 h1 M₁) (approxRank_antitone hδ2 h2 M₂)
  exact ⟨(approxRank_antitone h0 hγ _).trans ((approxRank_kronecker_le M₁ M₂ hε1 hε2).trans hmul),
    (approxRank_antitone h0 hγ _).trans ((approxRank_hadamard_le M₁ M₂ hε1 hε2).trans hmul)⟩

/-! ### Section 3: One-Way & Two-Way Quantum Protocols and Kremer–Yao Lower Bound -/

private def hermLeft {d : Type*} {n : ℕ} (e : Fin n ≃ d)
    (ρ : Matrix d d ℂ) (p : Fin n × Fin n) : ℝ :=
  if p.1 = p.2 then (ρ (e p.1) (e p.1)).re
  else if p.1 < p.2 then 2 * (ρ (e p.2) (e p.1)).re else -2 * (ρ (e p.1) (e p.2)).im
private def hermRight {d : Type*} {n : ℕ} (e : Fin n ≃ d)
    (E : Matrix d d ℂ) (p : Fin n × Fin n) : ℝ :=
  if p.1 = p.2 then (E (e p.1) (e p.1)).re
  else if p.1 < p.2 then (E (e p.1) (e p.2)).re else (E (e p.2) (e p.1)).im
private theorem re_trace_mul_eq_sum_hermitian {d : Type*} [Fintype d] {n : ℕ}
    (e : Fin n ≃ d) {E ρ : Matrix d d ℂ} (hE : E.IsHermitian) (hρ : ρ.IsHermitian) :
    ((E * ρ).trace).re = ∑ p : Fin n × Fin n, hermLeft e ρ p * hermRight e E p := by
  have hre : ∀ {M : Matrix d d ℂ}, M.IsHermitian → ∀ a b : Fin n,
      (M (e a) (e b)).re = (M (e b) (e a)).re := fun hM a b ↦ by
    simpa [Complex.star_def, Complex.conj_re] using congrArg Complex.re (hM.apply (e b) (e a))
  have him : ∀ {M : Matrix d d ℂ}, M.IsHermitian → ∀ a b : Fin n,
      (M (e a) (e b)).im = -(M (e b) (e a)).im := fun hM a b ↦ by
    have h := congrArg Complex.im (hM.apply (e b) (e a))
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  have hsum_swap : ∀ (f : Fin n → Fin n → ℝ), 2 * ∑ p : Fin n × Fin n, f p.1 p.2 =
      ∑ p : Fin n × Fin n, (f p.1 p.2 + f p.2 p.1) := fun f ↦ by
    rw [Finset.sum_add_distrib, Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n))
      (fun p ↦ f p.2 p.1) (fun p ↦ f p.1 p.2) (fun _ ↦ rfl), two_mul]
  have htr : ((E * ρ).trace).re =
      ∑ p : Fin n × Fin n, (E (e p.1) (e p.2) * ρ (e p.2) (e p.1)).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    rw [← Fintype.sum_prod_type (f := fun p : d × d ↦ (E p.1 p.2 * ρ p.2 p.1).re),
      ← Equiv.sum_comp (Equiv.prodCongr e e)]; rfl
  have h1 := hsum_swap (fun a b ↦ hermLeft e ρ (a, b) * hermRight e E (a, b))
  have h2 := hsum_swap (fun a b ↦ (E (e a) (e b) * ρ (e b) (e a)).re)
  have heq : (∑ p : Fin n × Fin n, (hermLeft e ρ (p.1, p.2) * hermRight e E (p.1, p.2) +
      hermLeft e ρ (p.2, p.1) * hermRight e E (p.2, p.1))) = ∑ p : Fin n × Fin n,
      ((E (e p.1) (e p.2) * ρ (e p.2) (e p.1)).re +
        (E (e p.2) (e p.1) * ρ (e p.1) (e p.2)).re) :=
    Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by
      rcases lt_trichotomy a b with hab | rfl | hab
      · simp only [hermLeft, hermRight, hab, hab.ne, hab.ne', hab.not_gt, ↓reduceIte,
          Complex.mul_re]; rw [hre hE b a, hre hρ a b, him hE b a, him hρ a b]; ring
      · have hdE : (E (e a) (e a)).im = 0 := by linarith [him hE a a]
        have hdρ : (ρ (e a) (e a)).im = 0 := by linarith [him hρ a a]
        simp only [hermLeft, hermRight, ↓reduceIte, Complex.mul_re, hdE, hdρ]; ring
      · simp only [hermLeft, hermRight, hab, hab.ne, hab.ne', hab.not_gt, ↓reduceIte,
          Complex.mul_re]; rw [hre hE b a, hre hρ a b, him hE b a, him hρ a b]; ring
  change ((E * ρ).trace).re =
    ∑ p : Fin n × Fin n, hermLeft e ρ (p.1, p.2) * hermRight e E (p.1, p.2)
  linarith
private theorem rank_le_sq_of_hermitian_trace {X Y d : Type*} [Fintype Y] [Fintype d]
    (ρ : X → Matrix d d ℂ) (E : Y → Matrix d d ℂ) (hρ : ∀ x, (ρ x).IsHermitian)
    (hE : ∀ y, (E y).IsHermitian) :
    (Matrix.of fun x y ↦ ((E y * ρ x).trace).re).rank ≤ Fintype.card d ^ 2 := by
  let e : Fin (Fintype.card d) ≃ d := (Fintype.equivFin d).symm
  let L := Matrix.of fun x p ↦ hermLeft e (ρ x) p
  let R := Matrix.of fun p y ↦ hermRight e (E y) p
  rw [show Matrix.of (fun x y ↦ ((E y * ρ x).trace).re) = L * R by
    ext x y; simp only [Matrix.of_apply, Matrix.mul_apply, L, R]
    exact re_trace_mul_eq_sum_hermitian e (hE y) (hρ x)]
  exact (Matrix.rank_mul_le_left L R).trans ((Matrix.rank_le_card_width L).trans_eq
    (by simp [pow_two]))
private theorem isHermitian_two_smul_sub_one {m : Type*} [DecidableEq m]
    {E : Matrix m m ℂ} (hE : E.IsHermitian) : ((2 : ℂ) • E - 1).IsHermitian :=
  (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hE.eq]; simp :
    ((2 : ℂ) • E).IsHermitian).sub Matrix.isHermitian_one
private theorem logApproxRank_le_of_rank_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M P : Matrix ι κ ℝ} {ε : ℝ} {B q : ℕ} (hε : 0 ≤ ε) (hdist : (P - M).linfNorm ≤ ε)
    (hrank_P : P.rank ≤ B) (hB : B ≤ 2 ^ (2 * q)) : M.approxRank (2 * ε) ≤ 2 ^ (2 * q) ∧
      (1 / 2 : ℝ) * Real.logb 2 (M.approxRank (2 * ε) : ℝ) ≤ (q : ℝ) := by
  have hrank : M.approxRank (2 * ε) ≤ 2 ^ (2 * q) := (approxRank_antitone hε (by linarith) M).trans
    (((Matrix.approxRank_le_of_linfNorm_sub_le hdist).trans hrank_P).trans hB)
  refine ⟨hrank, ?_⟩
  rcases Nat.eq_zero_or_pos (M.approxRank (2 * ε)) with h0 | hpos
  · simp [h0]
  · have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Nat.cast_pos.mpr hpos)
      (show (M.approxRank (2 * ε) : ℝ) ≤ (2 : ℝ) ^ (2 * q) by exact_mod_cast hrank)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog; push_cast at hlog; linarith

/-- A one-way quantum communication protocol with input sets `X`, `Y` and `d`-dimensional
quantum message space (`Matrix d d ℂ`). -/
structure OneWayQuantumProtocol (X Y d : Type*) [Fintype d] [DecidableEq d] where
  /-- Quantum message density matrix sent by Alice on input `x`. -/
  state : X → Matrix d d ℂ
  /-- Every prepared message state is a valid density matrix. -/
  isDensity : ∀ x : X, (state x).IsDensityMatrix
  /-- Binary-outcome POVM measurement performed by Bob on input `y`. -/
  meas : Y → PaperLib.Matrix.POVM d Bool ℂ

namespace OneWayQuantumProtocol
variable {X Y d : Type*} [Fintype d] [DecidableEq d]

/-- Constructs a `OneWayQuantumProtocol` from pure states `ψ x : d → ℂ` of unit $\ell_2$ norm. -/
def ofPureState (ψ : X → (d → ℂ)) (hψ : ∀ x : X, ∑ i : d, ‖ψ x i‖ ^ 2 = 1)
    (meas : Y → PaperLib.Matrix.POVM d Bool ℂ) : OneWayQuantumProtocol X Y d where
  state x := Matrix.vecMulVec (ψ x) (star (ψ x))
  isDensity x := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_vecMulVec_self_star (ψ x), ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.star_def, Complex.mul_conj']
    simp_rw [← Complex.ofReal_pow]; rw [← Complex.ofReal_sum, hψ x, Complex.ofReal_one]
  meas := meas
/-- Definitional state formula for `OneWayQuantumProtocol.ofPureState`. -/
@[simp, grind =] theorem ofPureState_state (ψ : X → (d → ℂ))
    (hψ : ∀ x : X, ∑ i : d, ‖ψ x i‖ ^ 2 = 1) (meas : Y → PaperLib.Matrix.POVM d Bool ℂ) (x : X) :
    (ofPureState ψ hψ meas).state x = Matrix.vecMulVec (ψ x) (star (ψ x)) := by rfl
/-- Definitional measurement formula for `OneWayQuantumProtocol.ofPureState`. -/
@[simp, grind =] theorem ofPureState_meas (ψ : X → (d → ℂ))
    (hψ : ∀ x : X, ∑ i : d, ‖ψ x i‖ ^ 2 = 1) (meas : Y → PaperLib.Matrix.POVM d Bool ℂ) (y : Y) :
    (ofPureState ψ hψ meas).meas y = meas y := by rfl
/-- Acceptance probability `Tr((meas y true) * state x)` on input pair `(x, y)`. -/
def acceptProb (P : OneWayQuantumProtocol X Y d) (x : X) (y : Y) : ℝ :=
  (P.meas y).prob (P.state x) true
/-- Definitional unfolding of `OneWayQuantumProtocol.acceptProb`. -/
theorem acceptProb_def (P : OneWayQuantumProtocol X Y d) (x : X) (y : Y) :
    P.acceptProb x y = (P.meas y).prob (P.state x) true := by rfl
/-- Acceptance probabilities lie in `[0, 1]`. -/
theorem acceptProb_nonneg (P : OneWayQuantumProtocol X Y d) (x : X) (y : Y) :
    0 ≤ P.acceptProb x y := (P.meas y).prob_nonneg (P.isDensity x).posSemidef true
/-- Acceptance probabilities are at most `1`. -/
theorem acceptProb_le_one (P : OneWayQuantumProtocol X Y d) (x : X) (y : Y) :
    P.acceptProb x y ≤ 1 := by
  have hsum := (P.meas y).sum_prob_eq_one (P.isDensity x); rw [Fintype.sum_bool] at hsum
  have hf := (P.meas y).prob_nonneg (P.isDensity x).posSemidef false; rw [acceptProb_def]; linarith
/-- Matrix of acceptance probabilities `(P.acceptProb x y)`. -/
def acceptProbMatrix (P : OneWayQuantumProtocol X Y d) : Matrix X Y ℝ :=
  Matrix.of fun x y ↦ P.acceptProb x y
/-- Definitional unfolding of `OneWayQuantumProtocol.acceptProbMatrix`. -/
theorem acceptProbMatrix_def (P : OneWayQuantumProtocol X Y d) :
    P.acceptProbMatrix = Matrix.of fun x y ↦ P.acceptProb x y := by rfl
/-- Entrywise evaluation of `OneWayQuantumProtocol.acceptProbMatrix`. -/
@[simp, grind =] theorem acceptProbMatrix_apply (P : OneWayQuantumProtocol X Y d) (x : X) (y : Y) :
    P.acceptProbMatrix x y = P.acceptProb x y := by rfl
/-- Sign expectation matrix `2 * acceptProb - 1` of a one-way quantum protocol. -/
def signExpectMatrix (P : OneWayQuantumProtocol X Y d) : Matrix X Y ℝ :=
  Matrix.of fun x y ↦ 2 * P.acceptProb x y - 1
/-- Definitional unfolding of `OneWayQuantumProtocol.signExpectMatrix`. -/
theorem signExpectMatrix_def (P : OneWayQuantumProtocol X Y d) :
    P.signExpectMatrix = Matrix.of fun x y ↦ 2 * P.acceptProb x y - 1 := by rfl
/-- Entrywise evaluation of `OneWayQuantumProtocol.signExpectMatrix`. -/
@[simp, grind =] theorem signExpectMatrix_apply (P : OneWayQuantumProtocol X Y d) (x : X) (y : Y) :
    P.signExpectMatrix x y = 2 * P.acceptProb x y - 1 := by rfl
/-- Matrix identity `signExpectMatrix = 2 • acceptProbMatrix - J`. -/
theorem signExpectMatrix_eq_two_smul_sub_allOnes (P : OneWayQuantumProtocol X Y d) :
    P.signExpectMatrix = 2 • P.acceptProbMatrix - Matrix.of (fun _ _ ↦ (1 : ℝ)) := by ext x y; simp
/-- Predicate that a one-way quantum protocol computes a Boolean function `f` with error `≤ ε`. -/
def ComputesWithError (P : OneWayQuantumProtocol X Y d) (f : X × Y → Bool) (ε : ℝ) : Prop :=
  ∀ x y, |P.acceptProb x y - (if f (x, y) then 1 else 0)| ≤ ε
/-- Definitional unfolding of `OneWayQuantumProtocol.ComputesWithError`. -/
theorem computesWithError_def (P : OneWayQuantumProtocol X Y d) (f : X × Y → Bool) (ε : ℝ) :
    P.ComputesWithError f ε = ∀ x y, |P.acceptProb x y - (if f (x, y) then 1 else 0)| ≤ ε := by rfl
/-- Characterization of `OneWayQuantumProtocol.ComputesWithError`. -/
@[simp, grind =] theorem computesWithError_iff (P : OneWayQuantumProtocol X Y d)
    (f : X × Y → Bool) (ε : ℝ) : P.ComputesWithError f ε ↔
      ∀ x y, if f (x, y) then 1 - ε ≤ P.acceptProb x y else P.acceptProb x y ≤ ε := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩ <;>
    (have hxy := h x y; have h0 := P.acceptProb_nonneg x y; have h1 := P.acceptProb_le_one x y;
      cases hb : f (x, y) <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hxy ⊢)
  · rw [sub_zero, abs_of_nonneg h0] at hxy; exact hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hxy; linarith
  · rw [sub_zero, abs_of_nonneg h0]; exact hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr h1)]; linarith
/-- Predicate that a one-way quantum protocol approximates a real matrix `M` within error `ε`. -/
def ComputesMatrixWithError (P : OneWayQuantumProtocol X Y d) (M : Matrix X Y ℝ) (ε : ℝ) : Prop :=
  ∀ x y, |P.acceptProb x y - M x y| ≤ ε
/-- Definitional unfolding of `OneWayQuantumProtocol.ComputesMatrixWithError`. -/
theorem computesMatrixWithError_def (P : OneWayQuantumProtocol X Y d) (M : Matrix X Y ℝ) (ε : ℝ) :
    P.ComputesMatrixWithError M ε = ∀ x y, |P.acceptProb x y - M x y| ≤ ε := by rfl
/-- Entrywise characterization of `OneWayQuantumProtocol.ComputesMatrixWithError`. -/
theorem computesMatrixWithError_iff (P : OneWayQuantumProtocol X Y d) (M : Matrix X Y ℝ) (ε : ℝ) :
    P.ComputesMatrixWithError M ε ↔ ∀ x y, |P.acceptProb x y - M x y| ≤ ε := Iff.rfl
/-- `ComputesWithError` coincides with `ComputesMatrixWithError` on the indicator matrix of `f`. -/
theorem computesWithError_iff_computesMatrixWithError (P : OneWayQuantumProtocol X Y d)
    (f : X × Y → Bool) (ε : ℝ) :
    P.ComputesWithError f ε ↔
      P.ComputesMatrixWithError (Matrix.of fun x y ↦ if f (x, y) then 1 else 0) ε := Iff.rfl
/-- `linfNorm` equivalence for `OneWayQuantumProtocol.ComputesMatrixWithError`. -/
theorem computesMatrixWithError_iff_linfNorm_le [Fintype X] [Fintype Y]
    (P : OneWayQuantumProtocol X Y d) (M : Matrix X Y ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.ComputesMatrixWithError M ε ↔ (P.acceptProbMatrix - M).linfNorm ≤ ε := by
  rw [ComputesMatrixWithError, Matrix.linfNorm_le_iff hε]; rfl
/-- Rank of `P.acceptProbMatrix` is at most `(Fintype.card d) ^ 2`. -/
theorem acceptProbMatrix_rank_le [Fintype Y] (P : OneWayQuantumProtocol X Y d) :
    P.acceptProbMatrix.rank ≤ Fintype.card d ^ 2 := by
  rw [show P.acceptProbMatrix = Matrix.of (fun x y ↦ (((P.meas y) true * P.state x).trace).re) by
    ext x y; simp only [acceptProbMatrix_apply, acceptProb_def, PaperLib.Matrix.POVM.prob_def,
      RCLike.re_to_complex, Matrix.of_apply]]
  exact rank_le_sq_of_hermitian_trace P.state (fun y ↦ (P.meas y) true)
    (fun x ↦ (P.isDensity x).isHermitian) (fun y ↦ (P.meas y).isHermitian true)
/-- Rank of `P.signExpectMatrix` is at most `(Fintype.card d) ^ 2`. -/
theorem signExpectMatrix_rank_le [Fintype Y] (P : OneWayQuantumProtocol X Y d) :
    P.signExpectMatrix.rank ≤ Fintype.card d ^ 2 := by
  let E' : Y → Matrix d d ℂ := fun y ↦ (2 : ℂ) • (P.meas y) true - 1
  rw [show P.signExpectMatrix = Matrix.of (fun x y ↦ ((E' y * P.state x).trace).re) by
    ext x y
    have htr : (E' y * P.state x).trace = (2 : ℂ) * ((P.meas y) true * P.state x).trace - 1 := by
      simp only [E', Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, Matrix.one_mul, (P.isDensity x).trace]
    simp only [signExpectMatrix_apply, acceptProb_def, PaperLib.Matrix.POVM.prob_def,
      RCLike.re_to_complex, Matrix.of_apply, htr, Complex.sub_re, Complex.one_re, Complex.mul_re]
    simp]
  exact rank_le_sq_of_hermitian_trace P.state E' (fun x ↦ (P.isDensity x).isHermitian)
    (fun y ↦ isHermitian_two_smul_sub_one ((P.meas y).isHermitian true))
/-- One-way quantum communication lower bound via log-approximate rank. -/
theorem oneWayQuantum_logApproxRank_lowerBound [Fintype X] [Fintype Y] {q : ℕ}
    (P : OneWayQuantumProtocol X Y d) (M : Matrix X Y ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : Fintype.card d ≤ 2 ^ q) (hcomp : P.ComputesMatrixWithError M ε) :
    M.approxRank (2 * ε) ≤ 2 ^ (2 * q) ∧
      (1 / 2 : ℝ) * Real.logb 2 (M.approxRank (2 * ε) : ℝ) ≤ (q : ℝ) :=
  logApproxRank_le_of_rank_le hε ((P.computesMatrixWithError_iff_linfNorm_le M hε).mp hcomp)
    P.acceptProbMatrix_rank_le ((Nat.pow_le_pow_left hd 2).trans_eq (by rw [← pow_mul,
      mul_comm q 2]))
end OneWayQuantumProtocol

/-- An `r`-round two-way quantum communication protocol without prior entanglement, over private
registers `A`, `B` and shared message register `C`. -/
structure TwoWayQuantumProtocol (X Y A C B : Type*) [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] (r : ℕ) where
  /-- Alice's normalized initial private pure state on input `x`. -/
  initA : X → (A → ℂ)
  /-- Normalization of Alice's initial state. -/
  initA_norm : ∀ x : X, ∑ a : A, ‖initA x a‖ ^ 2 = 1
  /-- Bob's normalized initial private pure state on input `y`. -/
  initB : Y → (B → ℂ)
  /-- Normalization of Bob's initial state. -/
  initB_norm : ∀ y : Y, ∑ b : B, ‖initB y b‖ ^ 2 = 1
  /-- Fixed initial computational basis state of the channel register `C`. -/
  initC : C
  /-- Speaker schedule (`true` for Alice, `false` for Bob). -/
  speaker : Fin r → Bool
  /-- Alice's unitary operation on `A × C` at round `t` on input `x`. -/
  unitaryA : Fin r → X → Matrix (A × C) (A × C) ℂ
  /-- Unitarity condition `Uᴴ * U = 1` for Alice's operations. -/
  unitaryA_unitary : ∀ t x, (unitaryA t x)ᴴ * unitaryA t x = 1
  /-- Bob's unitary operation on `C × B` at round `t` on input `y`. -/
  unitaryB : Fin r → Y → Matrix (C × B) (C × B) ℂ
  /-- Unitarity condition `Vᴴ * V = 1` for Bob's operations. -/
  unitaryB_unitary : ∀ t y, (unitaryB t y)ᴴ * unitaryB t y = 1
  /-- Bob's final binary-outcome POVM measurement on `C × B` for input `y`. -/
  measB : Y → PaperLib.Matrix.POVM (C × B) Bool ℂ

private def transcriptLast {C : Type*} (c₀ : C) : ∀ {t : ℕ}, (Fin t → C) → C
  | 0, _ => c₀ | k + 1, τ => τ (Fin.last k)
@[simp] private theorem transcriptLast_zero {C : Type*} (c₀ : C) (τ : Fin 0 → C) :
    transcriptLast c₀ τ = c₀ := by rfl
@[simp] private theorem transcriptLast_snoc {C : Type*} (c₀ : C) {k : ℕ} (τ : Fin k → C) (c : C) :
    transcriptLast c₀ (Fin.snoc τ c : Fin (k + 1) → C) = c := by simp [transcriptLast]
private theorem sum_comm₂ {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ x : α, ∑ y : β, ∑ z : γ, f x y z) = ∑ y : β, ∑ z : γ, ∑ x : α, f x y z := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

namespace TwoWayQuantumProtocol
variable {X Y A C B : Type*} [Fintype A] [DecidableEq A]
  [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] {r : ℕ}

/-- Initial joint pure state on `A × C × B` before round `0`. -/
def initState (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y) : A × C × B → ℂ :=
  fun (a, c, b) ↦ P.initA x a * (if c = P.initC then 1 else 0) * P.initB y b
/-- Entrywise evaluation of `TwoWayQuantumProtocol.initState`. -/
@[simp, grind =] theorem initState_apply (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y)
    (a : A) (c : C) (b : B) : P.initState x y (a, c, b) =
      P.initA x a * (if c = P.initC then 1 else 0) * P.initB y b := by rfl
/-- Single-round unitary action at round `t : Fin r` on a joint state `ψ : A × C × B → ℂ`. -/
def applyRound (P : TwoWayQuantumProtocol X Y A C B r) (t : Fin r) (x : X) (y : Y)
    (ψ : A × C × B → ℂ) : A × C × B → ℂ :=
  if P.speaker t then
    fun (a, c, b) ↦ ∑ a' : A, ∑ c' : C, P.unitaryA t x (a, c) (a', c') * ψ (a', c', b)
  else fun (a, c, b) ↦ ∑ c' : C, ∑ b' : B, P.unitaryB t y (c, b) (c', b') * ψ (a, c', b')
/-- Definitional unfolding of `TwoWayQuantumProtocol.applyRound`. -/
theorem applyRound_def (P : TwoWayQuantumProtocol X Y A C B r) (t : Fin r) (x : X) (y : Y)
    (ψ : A × C × B → ℂ) : P.applyRound t x y ψ = if P.speaker t then
        fun (a, c, b) ↦ ∑ a' : A, ∑ c' : C, P.unitaryA t x (a, c) (a', c') * ψ (a', c', b)
      else fun (a, c, b) ↦ ∑ c' : C, ∑ b' : B, P.unitaryB t y (c, b) (c', b') * ψ (a, c', b') := by
  rfl
/-- Joint pure state after `t` rounds (clamped at `r` for `t > r`). -/
def stateAfter (P : TwoWayQuantumProtocol X Y A C B r) : ℕ → X → Y → (A × C × B → ℂ)
  | 0, x, y => P.initState x y
  | t + 1, x, y =>
    if ht : t < r then P.applyRound ⟨t, ht⟩ x y (P.stateAfter t x y) else P.stateAfter t x y
/-- State after `0` rounds equals the initial state `P.initState x y`. -/
@[simp] theorem stateAfter_zero (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y) :
    P.stateAfter 0 x y = P.initState x y := by rfl
/-- State after `t + 1` rounds (`t < r`) applies round `t` to `P.stateAfter t x y`. -/
@[simp] theorem stateAfter_succ_of_lt (P : TwoWayQuantumProtocol X Y A C B r) {t : ℕ} (ht : t < r)
    (x : X) (y : Y) : P.stateAfter (t + 1) x y = P.applyRound ⟨t, ht⟩ x y (P.stateAfter t x y) := by
  change (if h : t < r then P.applyRound ⟨t, h⟩ x y (P.stateAfter t x y)
    else P.stateAfter t x y) = _; simp [ht]
/-- Final joint pure state on `A × C × B` after all `r` rounds. -/
def finalState (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y) : A × C × B → ℂ :=
  P.stateAfter r x y
/-- Definitional unfolding of `TwoWayQuantumProtocol.finalState`. -/
theorem finalState_def (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y) :
    P.finalState x y = P.stateAfter r x y := by rfl
private theorem normSq_unitary_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) (v : m → ℂ) :
    ∑ i : m, ‖(U *ᵥ v) i‖ ^ 2 = ∑ i : m, ‖v i‖ ^ 2 := by
  have hdot : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hsum : ∀ w : m → ℂ, ((∑ i : m, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := fun w ↦ by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Complex.mul_conj']
  exact Complex.ofReal_injective (by rw [hsum, hsum, hdot])
private theorem normSq_applyRound (P : TwoWayQuantumProtocol X Y A C B r)
    (t : Fin r) (x : X) (y : Y) (ψ : A × C × B → ℂ) :
    ∑ p : A × C × B, ‖P.applyRound t x y ψ p‖ ^ 2 = ∑ p : A × C × B, ‖ψ p‖ ^ 2 := by
  by_cases hsp : P.speaker t = true
  · simp only [applyRound_def, hsp, ↓reduceIte]
    have hre : ∀ f : A × C × B → ℝ, ∑ p : A × C × B, f p = ∑ b : B, ∑ q : A × C, f (q.1, q.2, b) :=
      fun f ↦ by rw [← Equiv.sum_comp (Equiv.prodAssoc A C B) f, Fintype.sum_prod_type,
        Finset.sum_comm]; rfl
    rw [hre, hre]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using
      normSq_unitary_mulVec (P.unitaryA_unitary t x) (fun q : A × C ↦ ψ (q.1, q.2, b))
  · simp only [applyRound_def, hsp, Bool.false_eq_true, ↓reduceIte]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using
      normSq_unitary_mulVec (P.unitaryB_unitary t y) (fun q : C × B ↦ ψ (a, q.1, q.2))
/-- The initial state has unit $\ell_2$ norm squared. -/
theorem normSq_initState_eq_one (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y) :
    ∑ p : A × C × B, ‖P.initState x y p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, initState_apply, norm_mul, mul_pow]
  have h1 : ∀ a : A, ∑ c : C, ∑ b : B,
      ‖P.initA x a‖ ^ 2 * ‖if c = P.initC then (1 : ℂ) else 0‖ ^ 2 * ‖P.initB y b‖ ^ 2 =
      ‖P.initA x a‖ ^ 2 := fun a ↦ by
    simp_rw [← Finset.mul_sum, P.initB_norm y, mul_one]
    rw [Finset.sum_eq_single P.initC (fun _ _ hc ↦ by simp [hc])
      (fun hc ↦ absurd (Finset.mem_univ _) hc)]; simp
  simp_rw [h1]; exact P.initA_norm x
/-- Every intermediate state `stateAfter` and the `finalState` remain unit-norm vectors. -/
theorem normSq_finalState_eq_one (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y) :
    ∑ p : A × C × B, ‖P.finalState x y p‖ ^ 2 = 1 := by
  suffices h : ∀ t : ℕ, ∑ p : A × C × B, ‖P.stateAfter t x y p‖ ^ 2 = 1 by
    rw [finalState_def]; exact h r
  intro t; induction t with
  | zero => exact P.normSq_initState_eq_one x y
  | succ t ih =>
    by_cases ht : t < r
    · rw [stateAfter_succ_of_lt P ht, normSq_applyRound, ih]
    · have hsame : P.stateAfter (t + 1) x y = P.stateAfter t x y := by
        change (if h : t < r then P.applyRound ⟨t, h⟩ x y (P.stateAfter t x y)
          else P.stateAfter t x y) = _; simp [ht]
      rw [hsame, ih]
/-- Bob's reduced density matrix on `C × B`, obtained by partial trace over `A`. -/
def reducedBobState (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y) :
    Matrix (C × B) (C × B) ℂ :=
  Matrix.partialTraceLeft (Matrix.vecMulVec (P.finalState x y) (star (P.finalState x y)))
/-- Definitional unfolding of `TwoWayQuantumProtocol.reducedBobState`. -/
theorem reducedBobState_def (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y) :
    P.reducedBobState x y =
      Matrix.partialTraceLeft (Matrix.vecMulVec (P.finalState x y) (star (P.finalState x y))) := by
  rfl
/-- Bob's reduced state `P.reducedBobState x y` is a valid density matrix on `C × B`. -/
theorem isDensityMatrix_reducedBobState (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y) :
    (P.reducedBobState x y).IsDensityMatrix := by
  rw [reducedBobState_def, Matrix.isDensityMatrix_iff]
  refine ⟨(Matrix.posSemidef_vecMulVec_self_star (P.finalState x y)).partialTraceLeft, ?_⟩
  rw [Matrix.trace_partialTraceLeft]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.mul_conj']
  simp_rw [← Complex.ofReal_pow]; rw [← Complex.ofReal_sum, P.normSq_finalState_eq_one x y]
  exact Complex.ofReal_one
/-- Acceptance probability of a two-way quantum protocol on `(x, y)`. -/
def acceptProb (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y) : ℝ :=
  (P.measB y).prob (P.reducedBobState x y) true
/-- Definitional unfolding of `TwoWayQuantumProtocol.acceptProb`. -/
theorem acceptProb_def (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y) :
    P.acceptProb x y = (P.measB y).prob (P.reducedBobState x y) true := by rfl
/-- Acceptance probabilities of a two-way quantum protocol lie in `[0, 1]`. -/
theorem acceptProb_nonneg (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y) :
    0 ≤ P.acceptProb x y :=
  (P.measB y).prob_nonneg (P.isDensityMatrix_reducedBobState x y).posSemidef true
/-- Acceptance probabilities of a two-way quantum protocol are at most `1`. -/
theorem acceptProb_le_one (P : TwoWayQuantumProtocol X Y A C B r) (x : X) (y : Y) :
    P.acceptProb x y ≤ 1 := by
  have hsum := (P.measB y).sum_prob_eq_one (P.isDensityMatrix_reducedBobState x y)
  rw [Fintype.sum_bool] at hsum
  have hf := (P.measB y).prob_nonneg (P.isDensityMatrix_reducedBobState x y).posSemidef false
  rw [acceptProb_def]; linarith
/-- Matrix of acceptance probabilities for a two-way quantum protocol. -/
def acceptProbMatrix (P : TwoWayQuantumProtocol X Y A C B r) : Matrix X Y ℝ :=
  Matrix.of fun x y ↦ P.acceptProb x y
/-- Definitional unfolding of `TwoWayQuantumProtocol.acceptProbMatrix`. -/
theorem acceptProbMatrix_def (P : TwoWayQuantumProtocol X Y A C B r) :
    P.acceptProbMatrix = Matrix.of fun x y ↦ P.acceptProb x y := by rfl
/-- Entrywise evaluation of `TwoWayQuantumProtocol.acceptProbMatrix`. -/
@[simp, grind =] theorem acceptProbMatrix_apply (P : TwoWayQuantumProtocol X Y A C B r)
    (x : X) (y : Y) : P.acceptProbMatrix x y = P.acceptProb x y := by rfl
/-- Sign expectation matrix `2 * acceptProb - 1` for a two-way quantum protocol. -/
def signExpectMatrix (P : TwoWayQuantumProtocol X Y A C B r) : Matrix X Y ℝ :=
  Matrix.of fun x y ↦ 2 * P.acceptProb x y - 1
/-- Definitional unfolding of `TwoWayQuantumProtocol.signExpectMatrix`. -/
theorem signExpectMatrix_def (P : TwoWayQuantumProtocol X Y A C B r) :
    P.signExpectMatrix = Matrix.of fun x y ↦ 2 * P.acceptProb x y - 1 := by rfl
/-- Entrywise evaluation of `TwoWayQuantumProtocol.signExpectMatrix`. -/
@[simp, grind =] theorem signExpectMatrix_apply (P : TwoWayQuantumProtocol X Y A C B r)
    (x : X) (y : Y) : P.signExpectMatrix x y = 2 * P.acceptProb x y - 1 := by rfl
/-- Matrix identity `signExpectMatrix = 2 • acceptProbMatrix - J` for a two-way protocol. -/
theorem signExpectMatrix_eq_two_smul_sub_allOnes (P : TwoWayQuantumProtocol X Y A C B r) :
    P.signExpectMatrix = 2 • P.acceptProbMatrix - Matrix.of (fun _ _ ↦ (1 : ℝ)) := by ext x y; simp
/-- Predicate that a two-way quantum protocol computes `f : X × Y → Bool` with error `≤ ε`. -/
def ComputesWithError (P : TwoWayQuantumProtocol X Y A C B r) (f : X × Y → Bool) (ε : ℝ) : Prop :=
  ∀ x y, |P.acceptProb x y - (if f (x, y) then 1 else 0)| ≤ ε
/-- Definitional unfolding of `TwoWayQuantumProtocol.ComputesWithError`. -/
theorem computesWithError_def (P : TwoWayQuantumProtocol X Y A C B r) (f : X × Y → Bool) (ε : ℝ) :
    P.ComputesWithError f ε = ∀ x y, |P.acceptProb x y - (if f (x, y) then 1 else 0)| ≤ ε := by rfl
/-- Characterization of `TwoWayQuantumProtocol.ComputesWithError`. -/
@[simp, grind =] theorem computesWithError_iff (P : TwoWayQuantumProtocol X Y A C B r)
    (f : X × Y → Bool) (ε : ℝ) : P.ComputesWithError f ε ↔
      ∀ x y, if f (x, y) then 1 - ε ≤ P.acceptProb x y else P.acceptProb x y ≤ ε := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩ <;>
    (have hxy := h x y; have h0 := P.acceptProb_nonneg x y; have h1 := P.acceptProb_le_one x y;
      cases hb : f (x, y) <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hxy ⊢)
  · rw [sub_zero, abs_of_nonneg h0] at hxy; exact hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hxy; linarith
  · rw [sub_zero, abs_of_nonneg h0]; exact hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr h1)]; linarith
/-- Predicate that a two-way quantum protocol approximates a real matrix `M` within error `ε`. -/
def ComputesMatrixWithError (P : TwoWayQuantumProtocol X Y A C B r) (M : Matrix X Y ℝ)
    (ε : ℝ) : Prop := ∀ x y, |P.acceptProb x y - M x y| ≤ ε
/-- Definitional unfolding of `TwoWayQuantumProtocol.ComputesMatrixWithError`. -/
theorem computesMatrixWithError_def (P : TwoWayQuantumProtocol X Y A C B r) (M : Matrix X Y ℝ)
    (ε : ℝ) : P.ComputesMatrixWithError M ε = ∀ x y, |P.acceptProb x y - M x y| ≤ ε := by rfl
/-- Entrywise characterization of `TwoWayQuantumProtocol.ComputesMatrixWithError`. -/
theorem computesMatrixWithError_iff (P : TwoWayQuantumProtocol X Y A C B r) (M : Matrix X Y ℝ)
    (ε : ℝ) : P.ComputesMatrixWithError M ε ↔ ∀ x y, |P.acceptProb x y - M x y| ≤ ε := Iff.rfl
/-- `ComputesWithError` coincides with `ComputesMatrixWithError` on the indicator matrix of `f`. -/
theorem computesWithError_iff_computesMatrixWithError (P : TwoWayQuantumProtocol X Y A C B r)
    (f : X × Y → Bool) (ε : ℝ) :
    P.ComputesWithError f ε ↔
      P.ComputesMatrixWithError (Matrix.of fun x y ↦ if f (x, y) then 1 else 0) ε := Iff.rfl
/-- `linfNorm` equivalence for `TwoWayQuantumProtocol.ComputesMatrixWithError`. -/
theorem computesMatrixWithError_iff_linfNorm_le [Fintype X] [Fintype Y]
    (P : TwoWayQuantumProtocol X Y A C B r) (M : Matrix X Y ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.ComputesMatrixWithError M ε ↔ (P.acceptProbMatrix - M).linfNorm ≤ ε := by
  rw [ComputesMatrixWithError, Matrix.linfNorm_le_iff hε]; rfl

private def historyAlice (P : TwoWayQuantumProtocol X Y A C B r) :
    ∀ (t : ℕ), (Fin t → C) → X → A → ℂ
  | 0, _, x, a => P.initA x a
  | t + 1, τ, x, a => if ht : t < r then if P.speaker ⟨t, ht⟩ then
        ∑ a' : A, P.unitaryA ⟨t, ht⟩ x (a, τ (Fin.last t))
          (a', transcriptLast P.initC (Fin.init τ)) * historyAlice P t (Fin.init τ) x a'
      else historyAlice P t (Fin.init τ) x a else 0
private def historyBob (P : TwoWayQuantumProtocol X Y A C B r) :
    ∀ (t : ℕ), (Fin t → C) → Y → B → ℂ
  | 0, _, y, b => P.initB y b
  | t + 1, τ, y, b => if ht : t < r then if P.speaker ⟨t, ht⟩ then historyBob P t (Fin.init τ) y b
      else ∑ b' : B, P.unitaryB ⟨t, ht⟩ y (τ (Fin.last t), b)
        (transcriptLast P.initC (Fin.init τ), b') * historyBob P t (Fin.init τ) y b' else 0
private theorem stateAfter_eq_sum_history (P : TwoWayQuantumProtocol X Y A C B r) :
    ∀ (t : ℕ), t ≤ r → ∀ (x : X) (y : Y) (a : A) (c : C) (b : B),
      P.stateAfter t x y (a, c, b) = ∑ τ : Fin t → C, historyAlice P t τ x a *
        (if c = transcriptLast P.initC τ then 1 else 0) * historyBob P t τ y b := by
  intro t; induction t with
  | zero => intro _ x y a c b; rw [stateAfter_zero, initState_apply]
            simp [historyAlice, historyBob, transcriptLast_zero]
  | succ t ih =>
    intro htr x y a c b; have ht : t < r := htr
    rw [stateAfter_succ_of_lt P ht, applyRound_def]
    have hsnoc : ∀ (f : (Fin (t + 1) → C) → ℂ),
        ∑ τ' : Fin (t + 1) → C, f τ' = ∑ τ : Fin t → C, ∑ c'' : C, f (Fin.snoc τ c'') := fun f ↦ by
      rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ C)) f]
      simp only [Fin.snocEquiv_apply]; rw [Fintype.sum_prod_type, Finset.sum_comm]
    by_cases hsp : P.speaker ⟨t, ht⟩ = true
    · simp only [hsp, ↓reduceIte]; simp_rw [ih (Nat.le_of_lt ht), Finset.mul_sum]
      rw [← sum_comm₂]; symm; rw [hsnoc]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_eq_single c (fun _ _ hc'' ↦ by simp [hc''.symm])
        (fun hc ↦ absurd (Finset.mem_univ _) hc)]
      have hinit : Fin.init (Fin.snoc τ c : Fin (t + 1) → C) = τ := by ext i; simp
      simp only [transcriptLast_snoc, ↓reduceIte, mul_one, historyAlice, historyBob, ht,
        ↓reduceDIte, hsp, Fin.snoc_last, hinit, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_eq_single (transcriptLast P.initC τ) (fun _ _ hc' ↦ by simp [hc'])
        (fun hc' ↦ absurd (Finset.mem_univ _) hc')]; simp [mul_assoc]
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte]; simp_rw [ih (Nat.le_of_lt ht),
      Finset.mul_sum]
      rw [← sum_comm₂]; symm; rw [hsnoc]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_eq_single c (fun _ _ hc'' ↦ by simp [hc''.symm])
        (fun hc ↦ absurd (Finset.mem_univ _) hc)]
      have hinit : Fin.init (Fin.snoc τ c : Fin (t + 1) → C) = τ := by ext i; simp
      simp only [transcriptLast_snoc, ↓reduceIte, mul_one, historyAlice, historyBob, ht,
        ↓reduceDIte, hsp, Bool.false_eq_true, Fin.snoc_last, hinit, Finset.mul_sum]
      rw [Finset.sum_eq_single (transcriptLast P.initC τ) (fun _ _ hc' ↦ by simp [hc'])
        (fun hc' ↦ absurd (Finset.mem_univ _) hc')]
      simp only [↓reduceIte, mul_one]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private def gramAlice (P : TwoWayQuantumProtocol X Y A C B r) (x : X) :
    Matrix (Fin r → C) (Fin r → C) ℂ :=
  Matrix.of fun τ σ ↦ ∑ a : A, historyAlice P r τ x a * star (historyAlice P r σ x a)
private theorem isHermitian_gramAlice (P : TwoWayQuantumProtocol X Y A C B r) (x : X) :
    (gramAlice P x).IsHermitian := by
  ext τ σ; simp only [Matrix.conjTranspose_apply, gramAlice, Matrix.of_apply, star_sum,
    star_mul', star_star]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private def measHistoryBob (P : TwoWayQuantumProtocol X Y A C B r)
    (E : Matrix (C × B) (C × B) ℂ) (y : Y) : Matrix (Fin r → C) (Fin r → C) ℂ :=
  Matrix.of fun σ τ ↦ ∑ b : B, ∑ b' : B, star (historyBob P r σ y b) *
    E (transcriptLast P.initC σ, b) (transcriptLast P.initC τ, b') * historyBob P r τ y b'
private theorem isHermitian_measHistoryBob (P : TwoWayQuantumProtocol X Y A C B r)
    {E : Matrix (C × B) (C × B) ℂ} (hE : E.IsHermitian) (y : Y) :
    (measHistoryBob P E y).IsHermitian := by
  ext σ τ; simp only [Matrix.conjTranspose_apply, measHistoryBob, Matrix.of_apply, star_sum,
    star_mul', star_star]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← hE.apply (transcriptLast P.initC σ, b') (transcriptLast P.initC τ, b)]; ring
private theorem trace_hermitian_mul_reducedBobState (P : TwoWayQuantumProtocol X Y A C B r)
    (x : X) (y : Y) (E : Matrix (C × B) (C × B) ℂ) :
    (E * P.reducedBobState x y).trace = (measHistoryBob P E y * gramAlice P x).trace := by
  have htr1 : (E * P.reducedBobState x y).trace = ∑ q : C × B, ∑ q' : C × B, ∑ a : A,
      E q q' * (P.finalState x y (a, q'.1, q'.2) * star (P.finalState x y (a, q.1, q.2))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, reducedBobState_def,
      Matrix.partialTraceLeft_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hdec : ∀ a c b, P.finalState x y (a, c, b) = ∑ τ : Fin r → C, historyAlice P r τ x a *
      (if c = transcriptLast P.initC τ then 1 else 0) * historyBob P r τ y b :=
    fun a c b ↦ by rw [finalState_def]; exact stateAfter_eq_sum_history P r le_rfl x y a c b
  have hst : ∀ (c : C) (σ : Fin r → C), star (if c = transcriptLast P.initC σ then (1 : ℂ) else 0) =
      if c = transcriptLast P.initC σ then 1 else 0 := fun c σ ↦ by split_ifs <;> simp
  have hpull : ∀ (g : (C × B) → (C × B) → A → (Fin r → C) → (Fin r → C) → ℂ),
      (∑ q, ∑ q', ∑ a, ∑ τ, ∑ σ, g q q' a τ σ) = ∑ σ, ∑ τ, ∑ q, ∑ q', ∑ a, g q q' a τ σ :=
    fun g ↦ by
      have h1 : ∀ q q', (∑ a, ∑ τ, ∑ σ, g q q' a τ σ) = ∑ τ, ∑ σ, ∑ a, g q q' a τ σ :=
        fun _ _ ↦ sum_comm₂ _
      have h2 : ∀ q, (∑ q', ∑ τ, ∑ σ, ∑ a, g q q' a τ σ) = ∑ τ, ∑ σ, ∑ q', ∑ a, g q q' a τ σ :=
        fun _ ↦ sum_comm₂ _
      simp_rw [h1]; simp_rw [h2]; rw [sum_comm₂]; exact Finset.sum_comm
  rw [htr1]; simp_rw [hdec, star_sum, star_mul', hst, Finset.sum_mul, Finset.mul_sum, hpull]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, measHistoryBob, gramAlice,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (transcriptLast P.initC σ)
    (fun _ _ hc ↦ by simp [hc]) (fun hc ↦ absurd (Finset.mem_univ _) hc)]
  simp only [↓reduceIte, mul_one]; simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (transcriptLast P.initC τ)
    (fun _ _ hc' ↦ by simp [hc']) (fun hc' ↦ absurd (Finset.mem_univ _) hc')]
  simp only [↓reduceIte, mul_one]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem rank_of_trace_reducedBobState_le [Fintype Y]
    (P : TwoWayQuantumProtocol X Y A C B r) (E : Y → Matrix (C × B) (C × B) ℂ)
    (hE : ∀ y, (E y).IsHermitian) :
    (Matrix.of fun x y ↦ ((E y * P.reducedBobState x y).trace).re).rank ≤
      Fintype.card C ^ (2 * r) := by
  have hmat : Matrix.of (fun x y ↦ ((E y * P.reducedBobState x y).trace).re) =
      Matrix.of (fun x y ↦ ((measHistoryBob P (E y) y * gramAlice P x).trace).re) := by
    ext x y; simp only [Matrix.of_apply, trace_hermitian_mul_reducedBobState]
  rw [hmat, show Fintype.card C ^ (2 * r) = Fintype.card (Fin r → C) ^ 2 by
    simp [← pow_mul, mul_comm r 2]]
  exact rank_le_sq_of_hermitian_trace (gramAlice P) (fun y ↦ measHistoryBob P (E y) y)
    (isHermitian_gramAlice P) (fun y ↦ isHermitian_measHistoryBob P (hE y) y)
/-- Rank of `acceptProbMatrix` of an `r`-round two-way quantum protocol is at most
`(Fintype.card C) ^ (2 * r)`. -/
theorem acceptProbMatrix_rank_le [Fintype Y] (P : TwoWayQuantumProtocol X Y A C B r) :
    P.acceptProbMatrix.rank ≤ Fintype.card C ^ (2 * r) := by
  rw [show P.acceptProbMatrix =
    Matrix.of fun x y ↦ (((P.measB y) true * P.reducedBobState x y).trace).re by
      ext x y; simp only [acceptProbMatrix_apply, acceptProb_def, PaperLib.Matrix.POVM.prob_def,
        RCLike.re_to_complex, Matrix.of_apply]]
  exact rank_of_trace_reducedBobState_le P (fun y ↦ (P.measB y) true)
    (fun y ↦ (P.measB y).isHermitian true)
/-- Rank of `signExpectMatrix` of an `r`-round two-way quantum protocol is at most
`(Fintype.card C) ^ (2 * r)`. -/
theorem signExpectMatrix_rank_le [Fintype Y] (P : TwoWayQuantumProtocol X Y A C B r) :
    P.signExpectMatrix.rank ≤ Fintype.card C ^ (2 * r) := by
  let E' : Y → Matrix (C × B) (C × B) ℂ := fun y ↦ (2 : ℂ) • (P.measB y) true - 1
  rw [show P.signExpectMatrix = Matrix.of fun x y ↦ ((E' y * P.reducedBobState x y).trace).re by
    ext x y
    have htr : (E' y * P.reducedBobState x y).trace =
        (2 : ℂ) * ((P.measB y) true * P.reducedBobState x y).trace - 1 := by
      simp only [E', Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, Matrix.one_mul, (P.isDensityMatrix_reducedBobState x y).trace]
    simp only [signExpectMatrix_apply, acceptProb_def, PaperLib.Matrix.POVM.prob_def,
      RCLike.re_to_complex, Matrix.of_apply, htr, Complex.sub_re, Complex.one_re, Complex.mul_re]
    simp]
  exact rank_of_trace_reducedBobState_le P E'
    (fun y ↦ isHermitian_two_smul_sub_one ((P.measB y).isHermitian true))
/-- Two-way quantum communication lower bound via log-approximate rank (Yao–Kremer). -/
theorem twoWayQuantum_logApproxRank_lowerBound [Fintype X] [Fintype Y] {q : ℕ}
    (P : TwoWayQuantumProtocol X Y A C B r) (M : Matrix X Y ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hcomm : Fintype.card C ^ r ≤ 2 ^ q) (hcomp : P.ComputesMatrixWithError M ε) :
    M.approxRank (2 * ε) ≤ 2 ^ (2 * q) ∧
      (1 / 2 : ℝ) * Real.logb 2 (M.approxRank (2 * ε) : ℝ) ≤ (q : ℝ) :=
  logApproxRank_le_of_rank_le hε ((P.computesMatrixWithError_iff_linfNorm_le M hε).mp hcomp)
    P.acceptProbMatrix_rank_le (by
      calc Fintype.card C ^ (2 * r) = (Fintype.card C ^ r) ^ 2 := by rw [← pow_mul, mul_comm 2 r]
        _ ≤ (2 ^ q) ^ 2 := Nat.pow_le_pow_left hcomm 2
        _ = 2 ^ (2 * q) := by rw [← pow_mul, mul_comm q 2])
end TwoWayQuantumProtocol

/-- Combined Kremer–Yao log-approximate rank lower bound for quantum communication protocols. -/
theorem logApproxRank_quantumComm_lowerBound {X Y A C B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    [Fintype B] [DecidableEq B] {r q : ℕ} (P : TwoWayQuantumProtocol X Y A C B r)
    (M : Matrix X Y ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hcomm : Fintype.card C ^ r ≤ 2 ^ q)
    (hcomp : P.ComputesMatrixWithError M ε) :
    M.approxRank (2 * ε) ≤ 2 ^ (2 * q) ∧
      (1 / 2 : ℝ) * Real.logb 2 (M.approxRank (2 * ε) : ℝ) ≤ (q : ℝ) :=
  TwoWayQuantumProtocol.twoWayQuantum_logApproxRank_lowerBound P M hε hcomm hcomp

/-! ### Section 4: Explicit Equality/Parity Matrix Computations & Non-Vacuity Witnesses -/

/-- Frobenius Cauchy–Schwarz lower bound on the `ε`-approximate rank of the `n × n` identity
matrix for `0 ≤ ε ≤ 1`. -/
theorem identityMatrix_approxRank_frobenius_lowerBound (n : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (n : ℝ) ^ 2 * (1 - ε) ^ 2 ≤ ((n : ℝ) * (1 + ε) ^ 2 + (n : ℝ) * ((n : ℝ) - 1) * ε ^ 2) *
      (((1 : Matrix (Fin n) (Fin n) ℝ).approxRank ε) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨A, hA, hrank⟩ :=
      Matrix.exists_linfNorm_sub_le_and_rank_eq h0 (1 : Matrix (Fin n) (Fin n) ℝ)
    have hfrob := Matrix.frobenius_inner_sq_le_of_rank A (1 : Matrix (Fin n) (Fin n) ℝ)
      fun u hu ↦ by simp_rw [show ∀ j : Fin n, (∑ i : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
        u i) ^ 2 = (u j) ^ 2 from fun j ↦ by
          rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [hij])
            (fun hj ↦ absurd (Finset.mem_univ _) hj)]; simp]; exact hu.le
    have hdiag : ∑ i : Fin n, ∑ j : Fin n, A i j * (1 : Matrix (Fin n) (Fin n) ℝ) i j =
        ∑ i : Fin n, A i i := Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun _ _ hij ↦ by simp [Ne.symm hij])
        (fun hi ↦ absurd (Finset.mem_univ _) hi)]; simp
    have htr_ge : (n : ℝ) * (1 - ε) ≤ ∑ i : Fin n, A i i :=
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] :
        (n : ℝ) * (1 - ε) = ∑ _ : Fin n, (1 - ε)).trans_le (Finset.sum_le_sum fun i _ ↦ by
          have h := (Matrix.linfNorm_le_iff h0 _).mp hA i i
          simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h; linarith [abs_le.mp h])
    have hlhs : (n : ℝ) ^ 2 * (1 - ε) ^ 2 ≤
        (∑ i : Fin n, ∑ j : Fin n, A i j * (1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 := by
      rw [hdiag]; have := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h1)
      exact (by ring : (n : ℝ) ^ 2 * (1 - ε) ^ 2 = ((n : ℝ) * (1 - ε)) ^ 2).trans_le
        (sq_le_sq' (by linarith) htr_ge)
    have hrow : ∀ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤ (1 + ε) ^ 2 + ((n : ℝ) - 1) * ε ^ 2 :=
      fun i ↦ by
        have hdiag_sq : (A i i) ^ 2 ≤ (1 + ε) ^ 2 := by
          have h := (Matrix.linfNorm_le_iff h0 _).mp hA i i
          simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h
          have hb : |A i i| ≤ 1 + ε :=
            abs_le.mpr ⟨by linarith [abs_le.mp h], by linarith [abs_le.mp h]⟩
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
        have hoff : ∀ j : Fin n, j ≠ i → (A i j) ^ 2 ≤ ε ^ 2 := fun j hij ↦ by
          have h := (Matrix.linfNorm_le_iff h0 _).mp hA i j
          simp only [Matrix.sub_apply, Matrix.one_apply_ne hij.symm, sub_zero] at h
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (A i j) ^ 2) (Finset.mem_univ i)]
        exact (add_le_add hdiag_sq (Finset.sum_le_sum fun j hj ↦
          hoff j (Finset.ne_of_mem_erase hj))).trans_eq (by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_fin, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one])
    have hsq_bound : ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤
        (n : ℝ) * (1 + ε) ^ 2 + (n : ℝ) * ((n : ℝ) - 1) * ε ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
    exact hlhs.trans (hfrob.trans (by
      rw [hrank, mul_one]; exact mul_le_mul_of_nonneg_right hsq_bound (Nat.cast_nonneg _)))
/-- Exact approximate rank `(1 : Matrix (Fin 2) (Fin 2) ℝ).approxRank ε = 2` for `0 ≤ ε < 1 / 2`. -/
theorem identityTwo_approxRank_eq_two {ε : ℝ} (h0 : 0 ≤ ε) (h12 : ε < 1 / 2) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).approxRank ε = 2 := by
  apply le_antisymm ((Matrix.approxRank_le_rank h0 _).trans (Matrix.rank_le_width _))
  rw [Matrix.le_approxRank_iff h0]; intro A hA; have hent := (Matrix.linfNorm_le_iff h0 _).mp hA
  have h00 := abs_le.mp (by simpa [Matrix.sub_apply] using hent 0 0)
  have h11 := abs_le.mp (by simpa [Matrix.sub_apply] using hent 1 1)
  have h01 := abs_le.mp (by simpa [Matrix.sub_apply] using hent 0 1)
  have h10 := abs_le.mp (by simpa [Matrix.sub_apply] using hent 1 0)
  have hdet : 0 < A.det := by
    rw [Matrix.det_fin_two]
    have hdiag : (1 - ε) * (1 - ε) ≤ A 0 0 * A 1 1 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hoff : A 0 1 * A 1 0 ≤ ε * ε := by nlinarith [h01.1, h01.2, h10.1, h10.2]
    nlinarith
  exact (Matrix.rank_of_det_ne_zero hdet.ne').ge
/-- Two-state parity deterministic finite automaton over `Bool`. -/
def parityDFA : FinDFA Bool :=
  ⟨2, fun q b ↦ if b then ⟨1 - q.val, by omega⟩ else q, 0, fun q ↦ decide (q = 1)⟩
/-- Definitional unfolding of `parityDFA`. -/
theorem parityDFA_def : parityDFA =
    ⟨2, fun q b ↦ if b then ⟨1 - q.val, by omega⟩ else q, 0, fun q ↦ decide (q = 1)⟩ := by rfl
/-- State count of `parityDFA` equals `2`. -/
@[simp] theorem parityDFA_stateCount : parityDFA.stateCount = 2 := by rw [parityDFA_def]
private theorem parityDFA_start_val : parityDFA.start.val = 0 := by rfl
private theorem parityDFA_step_false (q : Fin parityDFA.stateCount) :
    parityDFA.step q false = q := by rfl
private theorem parityDFA_step_true_val (q : Fin parityDFA.stateCount) :
    (parityDFA.step q true).val = 1 - q.val := by rfl
private theorem parityDFA_evalFrom_val (q : Fin parityDFA.stateCount) (w : List Bool) :
    (parityDFA.evalFrom q w).val = (q.val + w.count true) % 2 := by
  induction w generalizing q with
  | nil => rw [FinDFA.evalFrom_nil, List.count_nil, add_zero]
           have hq : q.val < 2 := by simpa [parityDFA_stateCount] using q.isLt
           exact (Nat.mod_eq_of_lt hq).symm
  | cons b w ih =>
    rw [FinDFA.evalFrom_cons, ih]; cases b
    · rw [parityDFA_step_false, List.count_cons]; simp
    · have hq : q.val < 2 := by simpa [parityDFA_stateCount] using q.isLt
      rw [parityDFA_step_true_val, List.count_cons_self]; omega
/-- Boolean acceptance characterization of `parityDFA`: accepts iff the count of `true` is odd. -/
theorem evalBool_parityDFA_iff_odd_count (w : List Bool) :
    parityDFA.evalBool w = true ↔ Odd (w.count true) := by
  have hval : (parityDFA.eval w).val = w.count true % 2 := by
    rw [FinDFA.eval_def, parityDFA_evalFrom_val, parityDFA_start_val, zero_add]
  have hacc : ∀ q : Fin parityDFA.stateCount, parityDFA.accept q = decide (q.val = 1) := fun q ↦ by
    have h1 : ∀ (x : Fin 2), decide (x = 1) = decide (x.val = 1) := fun x ↦ by simp [Fin.ext_iff]
    change decide ((Fin.cast parityDFA_stateCount q) = 1) = decide (q.val = 1); rw [h1]; rfl
  rw [FinDFA.evalBool_def, hacc (parityDFA.eval w), decide_eq_true_eq, hval, Nat.odd_iff]
/-- The empty word `[]` is not accepted by `parityDFA`. -/
theorem nil_notMem_parityDFA : ([] : List Bool) ∉ parityDFA.accepts := by
  rw [FinDFA.mem_accepts_iff, evalBool_parityDFA_iff_odd_count]; simp
/-- The singleton `[true]` is accepted by `parityDFA`. -/
theorem singleton_true_mem_parityDFA : [true] ∈ parityDFA.accepts := by
  rw [FinDFA.mem_accepts_iff, evalBool_parityDFA_iff_odd_count]; simp
/-- The two-bit word `[true, true]` is not accepted by `parityDFA`. -/
theorem true_true_notMem_parityDFA : [true, true] ∉ parityDFA.accepts := by
  rw [FinDFA.mem_accepts_iff, evalBool_parityDFA_iff_odd_count]; simp
/-- The `2 × 2` Hankel matrix of `parityDFA` on `{[], [true]}`. -/
def parityHankelMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  finDFAHankelMatrix parityDFA ![ [], [true] ] ![ [], [true] ]
/-- Definitional unfolding of `parityHankelMatrix`. -/
theorem parityHankelMatrix_def :
    parityHankelMatrix = finDFAHankelMatrix parityDFA ![ [], [true] ] ![ [], [true] ] := by rfl
/-- `parityHankelMatrix` equals the swap-permuted `2 × 2` identity matrix. -/
theorem parityHankelMatrix_eq_submatrix_one :
    parityHankelMatrix =
      (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix (Equiv.refl (Fin 2)) (Equiv.swap 0 1) := by
  have heval : ∀ w : List Bool, (if parityDFA.evalBool w then (1 : ℝ) else 0) =
      if w.count true % 2 = 1 then 1 else 0 := fun w ↦ by
    simp [evalBool_parityDFA_iff_odd_count, Nat.odd_iff]
  ext i j; simp only [parityHankelMatrix_def, finDFAHankelMatrix_apply, heval,
    Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
/-- Exact rank of `parityHankelMatrix` is `2`. -/
theorem parityHankelMatrix_rank_eq_two : parityHankelMatrix.rank = 2 := by
  rw [parityHankelMatrix_eq_submatrix_one, Matrix.rank_submatrix]
  exact Matrix.rank_of_det_ne_zero (by simp : (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0)
/-- Approximate rank of `parityHankelMatrix` is `2` for all tolerances `0 ≤ ε < 1 / 2`. -/
theorem parityHankelMatrix_approxRank_eq_two {ε : ℝ} (h0 : 0 ≤ ε) (h12 : ε < 1 / 2) :
    parityHankelMatrix.approxRank ε = 2 := by
  rw [parityHankelMatrix_eq_submatrix_one, Matrix.approxRank_submatrix_equiv]
  exact identityTwo_approxRank_eq_two h0 h12
private theorem qubit_lb_of_approxRank_two_oneWay {d : Type*} [Fintype d] [DecidableEq d] {q : ℕ}
    (P : OneWayQuantumProtocol (Fin 2) (Fin 2) d) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ {γ : ℝ}, 0 ≤ γ → γ < 1 / 2 → M.approxRank γ = 2) {ε : ℝ} (h0 : 0 ≤ ε)
    (hlt : ε < 1 / 4) (hd : Fintype.card d ≤ 2 ^ q) (hc : P.ComputesMatrixWithError M ε) : 1 ≤
      q := by
  have hbd := (OneWayQuantumProtocol.oneWayQuantum_logApproxRank_lowerBound P M h0 hd hc).2
  rw [hM (by linarith) (by linarith)] at hbd
  push_cast at hbd; rw [Real.logb_self_eq_one (by norm_num)] at hbd
  by_contra hq; have hq0 : q = 0 := by omega
  subst hq0; norm_num at hbd
private theorem qubit_lb_of_approxRank_two_twoWay {A C B : Type*} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] {r q : ℕ}
    (P : TwoWayQuantumProtocol (Fin 2) (Fin 2) A C B r) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ {γ : ℝ}, 0 ≤ γ → γ < 1 / 2 → M.approxRank γ = 2) {ε : ℝ} (h0 : 0 ≤ ε)
    (hlt : ε < 1 / 4) (hc : Fintype.card C ^ r ≤ 2 ^ q) (hcomp : P.ComputesMatrixWithError M ε) :
    1 ≤ q := by
  have hbd := (logApproxRank_quantumComm_lowerBound P M h0 hc hcomp).2
  rw [hM (by linarith) (by linarith)] at hbd
  push_cast at hbd; rw [Real.logb_self_eq_one (by norm_num)] at hbd
  by_contra hq; have hq0 : q = 0 := by omega
  subst hq0; norm_num at hbd

universe u₁ u₂ u₃
/-- Any one-way or two-way quantum protocol computing `parityHankelMatrix` with error
`0 ≤ ε < 1 / 4` requires at least `1` qubit (`1 ≤ q`). -/
theorem parity_quantumComm_qubit_lowerBound :
    (∀ {d : Type u₁} [Fintype d] [DecidableEq d] {q : ℕ}
      (P : OneWayQuantumProtocol (Fin 2) (Fin 2) d) {ε : ℝ}, 0 ≤ ε → ε < 1 / 4 →
      Fintype.card d ≤ 2 ^ q → P.ComputesMatrixWithError parityHankelMatrix ε → 1 ≤ q) ∧
    (∀ {A : Type u₁} {C : Type u₂} {B : Type u₃} [Fintype A] [DecidableEq A] [Fintype C]
      [DecidableEq C] [Fintype B] [DecidableEq B] {r q : ℕ}
      (P : TwoWayQuantumProtocol (Fin 2) (Fin 2) A C B r) {ε : ℝ}, 0 ≤ ε → ε < 1 / 4 →
      Fintype.card C ^ r ≤ 2 ^ q → P.ComputesMatrixWithError parityHankelMatrix ε → 1 ≤ q) :=
  ⟨fun {_ _ _ _} P ↦ qubit_lb_of_approxRank_two_oneWay P parityHankelMatrix_approxRank_eq_two,
   fun {_ _ _ _ _ _ _ _ _ _ _} P ↦
     qubit_lb_of_approxRank_two_twoWay P parityHankelMatrix_approxRank_eq_two⟩
private def bitPOVM (a : Fin 2) : PaperLib.Matrix.POVM (Fin 2) Bool ℂ where
  op b := if b then PaperLib.Matrix.ketbra a else PaperLib.Matrix.ketbra (Equiv.swap 0 1 a)
  posSemidef b := by split_ifs <;> exact PaperLib.Matrix.posSemidef_ketbra _
  sum_eq_one := by
    rw [Fintype.sum_bool]
    fin_cases a <;> simp [← PaperLib.Matrix.sum_ketbra_eq_one, Fin.sum_univ_two, add_comm]
private def permUnitary {m : Type*} [DecidableEq m] (σ : Equiv.Perm m) : Matrix m m ℂ :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0
private theorem permUnitary_apply {m : Type*} [DecidableEq m]
    (σ : Equiv.Perm m) (i j : m) : permUnitary σ i j = if i = σ j then 1 else 0 := rfl
private theorem permUnitary_unitary {m : Type*} [Fintype m] [DecidableEq m] (σ : Equiv.Perm m) :
    (permUnitary σ)ᴴ * permUnitary σ = 1 := by
  ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permUnitary_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ j₁)]
  · by_cases hj : j₁ = j₂ <;> simp [hj]
  · intro i _ hi; by_cases hi2 : i = σ j₂
    · have hne : j₂ ≠ j₁ := fun h ↦ hi (h ▸ hi2); simp [hi2, hne]
    · simp [hi2]
  · intro hi; exact absurd (Finset.mem_univ _) hi
private theorem reducedBobState_eq_ketbra_of_fin1 {r : ℕ}
    (P : TwoWayQuantumProtocol (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 1) r) (x y c₀ : Fin 2)
    (h : ∀ a c b, P.finalState x y (a, c, b) = if c = c₀ then 1 else 0) :
    P.reducedBobState x y = PaperLib.Matrix.ketbra (c₀, 0) := by
  ext ⟨c, b⟩ ⟨c', b'⟩
  simp only [TwoWayQuantumProtocol.reducedBobState_def, Matrix.partialTraceLeft_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, h, PaperLib.Matrix.ketbra_apply]
  fin_cases c <;> fin_cases b <;> fin_cases c' <;> fin_cases b' <;> fin_cases c₀ <;> simp
/-- Explicit `1`-qubit (`d = Fin 2`) one-way quantum protocol computing `parityHankelMatrix` with
error `0`. -/
theorem exists_oneWayQuantumProtocol_parity_oneQubit :
    ∃ P : OneWayQuantumProtocol (Fin 2) (Fin 2) (Fin 2),
      P.ComputesMatrixWithError parityHankelMatrix 0 := by
  refine ⟨⟨fun x ↦ PaperLib.Matrix.ketbra x, fun x ↦ PaperLib.Matrix.isDensityMatrix_ketbra x,
    fun y ↦ bitPOVM (Equiv.swap 0 1 y)⟩, fun x y ↦ ?_⟩
  have hprob : (bitPOVM (Equiv.swap 0 1 y)).prob (PaperLib.Matrix.ketbra x) true =
      if Equiv.swap 0 1 y = x then 1 else 0 := by
    rw [PaperLib.Matrix.POVM.prob_def]
    change RCLike.re (((PaperLib.Matrix.ketbra (Equiv.swap 0 1 y) : Matrix (Fin 2) (Fin 2) ℂ) *
      PaperLib.Matrix.ketbra x).trace) = _
    by_cases hxy : Equiv.swap 0 1 y = x
    · subst hxy
      rw [PaperLib.Matrix.ketbra_mul_self, PaperLib.Matrix.trace_ketbra, RCLike.one_re]; simp
    · rw [PaperLib.Matrix.ketbra_mul_of_ne hxy, Matrix.trace_zero, map_zero]; simp [hxy]
  change |((bitPOVM (Equiv.swap 0 1 y)).prob (PaperLib.Matrix.ketbra x) true) -
    parityHankelMatrix x y| ≤ 0
  rw [hprob, parityHankelMatrix_eq_submatrix_one]
  fin_cases x <;> fin_cases y <;> simp [Matrix.one_apply]
/-- Explicit `1`-round (`r = 1`) and interactive `2`-round (`r = 2`) `1`-qubit (`C = Fin 2`)
two-way quantum protocols computing `parityHankelMatrix` with error `0`. -/
theorem exists_twoWayQuantumProtocol_parity_oneQubit :
    (∃ P : TwoWayQuantumProtocol (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 1) 1,
      P.ComputesMatrixWithError parityHankelMatrix 0) ∧
    (∃ P : TwoWayQuantumProtocol (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 1) 2,
      P.ComputesMatrixWithError parityHankelMatrix 0) := by
  let flipAC : Equiv.Perm (Fin 1 × Fin 2) := Equiv.prodCongr (Equiv.refl (Fin 1)) (Equiv.swap 0 1)
  let flipCB : Equiv.Perm (Fin 2 × Fin 1) := Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl (Fin 1))
  let measEq1 : PaperLib.Matrix.POVM (Fin 2 × Fin 1) Bool ℂ :=
    { op := fun b ↦ if b then PaperLib.Matrix.ketbra (1, 0) else PaperLib.Matrix.ketbra (0, 0)
      posSemidef := fun b ↦ by split_ifs <;> exact PaperLib.Matrix.posSemidef_ketbra _
      sum_eq_one := by
        rw [Fintype.sum_bool, ← PaperLib.Matrix.sum_ketbra_eq_one, Fintype.sum_prod_type]
        simp [Fin.sum_univ_two, add_comm] }
  let P1 : TwoWayQuantumProtocol (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 1) 1 :=
    { initA := fun _ _ ↦ 1, initA_norm := fun _ ↦ by simp, initB := fun _ _ ↦ 1
      initB_norm := fun _ ↦ by simp, initC := 0, speaker := fun _ ↦ true
      unitaryA := fun _ x ↦ if x = 0 then 1 else permUnitary flipAC
      unitaryA_unitary := fun _ x ↦ by split_ifs <;> simp [permUnitary_unitary]
      unitaryB := fun _ _ ↦ 1, unitaryB_unitary := fun _ _ ↦ by simp
      measB := fun y ↦
        { op := fun b ↦
            if b then PaperLib.Matrix.ketbra (Equiv.swap 0 1 y, 0)
            else PaperLib.Matrix.ketbra (y, 0)
          posSemidef := fun b ↦ by split_ifs <;> exact PaperLib.Matrix.posSemidef_ketbra _
          sum_eq_one := by
            rw [Fintype.sum_bool, ← PaperLib.Matrix.sum_ketbra_eq_one, Fintype.sum_prod_type]
            fin_cases y <;> simp [Fin.sum_univ_two, add_comm] } }
  let P2 : TwoWayQuantumProtocol (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 1) 2 :=
    { initA := fun _ _ ↦ 1, initA_norm := fun _ ↦ by simp, initB := fun _ _ ↦ 1
      initB_norm := fun _ ↦ by simp, initC := 0, speaker := fun t ↦ decide (t = 0)
      unitaryA := fun _ x ↦ if x = 0 then 1 else permUnitary flipAC
      unitaryA_unitary := fun _ x ↦ by split_ifs <;> simp [permUnitary_unitary]
      unitaryB := fun _ y ↦ if y = 0 then 1 else permUnitary flipCB
      unitaryB_unitary := fun _ y ↦ by split_ifs <;> simp [permUnitary_unitary]
      measB := fun _ ↦ measEq1 }
  refine ⟨⟨P1, fun x y ↦ ?_⟩, ⟨P2, fun x y ↦ ?_⟩⟩
  · have hfin : ∀ a c b, P1.finalState x y (a, c, b) = if c = x then 1 else 0 := fun a c b ↦ by
      rw [TwoWayQuantumProtocol.finalState_def, TwoWayQuantumProtocol.stateAfter_succ_of_lt P1
        (by decide), TwoWayQuantumProtocol.applyRound_def]
      fin_cases x <;> fin_cases a <;> fin_cases c <;> fin_cases b <;>
        simp [P1, permUnitary_apply, flipAC, Matrix.one_apply]
    have hprob : P1.acceptProb x y = parityHankelMatrix x y := by
      rw [TwoWayQuantumProtocol.acceptProb_def, reducedBobState_eq_ketbra_of_fin1 P1 x y x hfin,
        PaperLib.Matrix.POVM.prob_def]
      change RCLike.re (((P1.measB y) true * PaperLib.Matrix.ketbra (x, 0)).trace) = _
      have hket : (P1.measB y) true = PaperLib.Matrix.ketbra (Equiv.swap 0 1 y, (0 : Fin 1)) := rfl
      rw [hket, parityHankelMatrix_eq_submatrix_one]
      fin_cases x <;> fin_cases y <;>
        simp [Matrix.one_apply, PaperLib.Matrix.ketbra_mul_self, PaperLib.Matrix.ketbra_mul_of_ne]
    simp [hprob]
  · have hstep1 : ∀ a c b, P2.stateAfter 1 x y (a, c, b) = if c = x then 1 else 0 := fun a c b ↦ by
      rw [TwoWayQuantumProtocol.stateAfter_succ_of_lt P2 (by decide),
        TwoWayQuantumProtocol.applyRound_def]
      fin_cases x <;> fin_cases a <;> fin_cases c <;> fin_cases b <;>
        simp [P2, permUnitary_apply, flipAC, Matrix.one_apply]
    have hfin : ∀ a c b, P2.finalState x y (a, c, b) =
        if c = (if x = y then 0 else 1) then 1 else 0 := fun a c b ↦ by
      rw [TwoWayQuantumProtocol.finalState_def, TwoWayQuantumProtocol.stateAfter_succ_of_lt P2
        (by decide), TwoWayQuantumProtocol.applyRound_def]
      have hsp1 : P2.speaker ⟨1, by decide⟩ = false := rfl
      rw [hsp1]; simp only [Bool.false_eq_true, ↓reduceIte, hstep1]
      simp_rw [Fin.sum_univ_two, Fin.sum_univ_one]
      fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases c <;> fin_cases b <;>
        simp [P2, permUnitary_apply, flipCB, Matrix.one_apply]
    have hprob : P2.acceptProb x y = parityHankelMatrix x y := by
      rw [TwoWayQuantumProtocol.acceptProb_def,
        reducedBobState_eq_ketbra_of_fin1 P2 x y (if x =
          y then 0 else 1) hfin, PaperLib.Matrix.POVM.prob_def]
      change RCLike.re
        ((measEq1 true * PaperLib.Matrix.ketbra (if x = y then 0 else 1, 0)).trace) = _
      have hket : measEq1 true = PaperLib.Matrix.ketbra ((1 : Fin 2), (0 : Fin 1)) := rfl
      rw [hket, parityHankelMatrix_eq_submatrix_one]
      fin_cases x <;> fin_cases y <;>
        simp [Matrix.one_apply, PaperLib.Matrix.ketbra_mul_self, PaperLib.Matrix.ketbra_mul_of_ne]
    simp [hprob]
/-- No `0`-qubit (`d = Fin 1` or `C = Fin 1`) one-way or two-way quantum protocol can compute
`parityHankelMatrix` or `1 : Matrix (Fin 2) (Fin 2) ℝ` within error `< 1 / 4`. -/
theorem exists_not_quantumComm_zeroQubit :
    (∀ (P : OneWayQuantumProtocol (Fin 2) (Fin 2) (Fin 1)) {ε : ℝ},
      ε < 1 / 4 → ¬ P.ComputesMatrixWithError parityHankelMatrix ε) ∧
    (∀ (P : OneWayQuantumProtocol (Fin 2) (Fin 2) (Fin 1)) {ε : ℝ},
      ε < 1 / 4 → ¬ P.ComputesMatrixWithError (1 : Matrix (Fin 2) (Fin 2) ℝ) ε) ∧
    (∀ {A : Type u₁} {B : Type u₂} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (r : ℕ) (P : TwoWayQuantumProtocol (Fin 2) (Fin 2) A (Fin 1) B r) {ε : ℝ},
      ε < 1 / 4 → ¬ P.ComputesMatrixWithError parityHankelMatrix ε) ∧
    (∀ {A : Type u₁} {B : Type u₂} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (r : ℕ) (P : TwoWayQuantumProtocol (Fin 2) (Fin 2) A (Fin 1) B r) {ε : ℝ},
      ε < 1 / 4 → ¬ P.ComputesMatrixWithError (1 : Matrix (Fin 2) (Fin 2) ℝ) ε) := by
  refine ⟨fun P ε hlt h ↦ ?_, fun P ε hlt h ↦ ?_, fun r P ε hlt h ↦ ?_, fun r P ε hlt h ↦ ?_⟩ <;>
    (rcases lt_or_ge ε 0 with hneg | h0
     · exact not_le_of_gt hneg ((abs_nonneg _).trans (h 0 0))
     · first
       | exact absurd (qubit_lb_of_approxRank_two_oneWay (q := 0)
           P parityHankelMatrix_approxRank_eq_two h0 hlt (by simp) h) (by decide)
       | exact absurd (qubit_lb_of_approxRank_two_oneWay (q := 0)
           P identityTwo_approxRank_eq_two h0 hlt (by simp) h) (by decide)
       | exact absurd (qubit_lb_of_approxRank_two_twoWay (q := 0)
           P parityHankelMatrix_approxRank_eq_two h0 hlt (by simp) h) (by decide)
       | exact absurd (qubit_lb_of_approxRank_two_twoWay (q := 0)
           P identityTwo_approxRank_eq_two h0 hlt (by simp) h) (by decide))
private theorem one_le_approxRank_of_entry_gt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (i : ι) (j : κ) (hgt : γ < |M i j|) :
    1 ≤ M.approxRank γ := by
  classical
  rw [Matrix.le_approxRank_iff hγ]; intro B hB; by_contra hlt
  have hB0 : B.rank = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hlt)
  have hcol : B i j = 0 := by
    have hmul : B.mulVecLin (Pi.single j 1) = 0 := by
      have hmem : B.mulVecLin (Pi.single j 1) ∈ LinearMap.range B.mulVecLin :=
        ⟨Pi.single j 1, rfl⟩
      rwa [Submodule.finrank_eq_zero.mp hB0, Submodule.mem_bot] at hmem
    simpa [Matrix.mulVec_single_one] using congr_fun hmul i
  have hent := (Matrix.linfNorm_le_iff hγ (B - M)).mp hB i j
  simp only [Matrix.sub_apply, hcol, zero_sub, abs_neg] at hent; linarith
/-- Explicit `4 × 4` Kronecker and `2 × 2` Hadamard approximate rank witness. -/
theorem exists_approxRank_kronecker_hadamard_witness :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (K : Matrix (Fin 4) (Fin 4) ℝ),
      K = (D ⊗ₖ D).submatrix (finProdFinEquiv (m := 2) (n := 2)).symm
        (finProdFinEquiv (m := 2) (n := 2)).symm ∧
      D.approxRank (1 / 4) = 1 ∧ D.rank = 2 ∧ K.rank = 4 ∧ K.approxRank (9 / 16) = 1 ∧
      (D ⊙ D).rank = 2 ∧ (D ⊙ D).approxRank (9 / 16) = 1 ∧
      K.approxRank (9 / 16) ≤ D.approxRank (1 / 4) * D.approxRank (1 / 4) ∧
      (D ⊙ D).approxRank (9 / 16) ≤ D.approxRank (1 / 4) * D.approxRank (1 / 4) := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 1 / 4
  let K : Matrix (Fin 4) (Fin 4) ℝ := (D ⊗ₖ D).submatrix
    (finProdFinEquiv (m := 2) (n := 2)).symm (finProdFinEquiv (m := 2) (n := 2)).symm
  have hD_norm : D.linfNorm ≤ 1 := by
    rw [Matrix.linfNorm_le_iff zero_le_one]; intro i j; fin_cases i <;> fin_cases j <;> norm_num [D]
  have hD_rank : D.rank = 2 := by
    apply Matrix.rank_of_det_ne_zero; rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hD_approx : D.approxRank (1 / 4) = 1 := by
    apply le_antisymm _ (one_le_approxRank_of_entry_gt D (by norm_num) 0 0 (by norm_num [D]))
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec (fun i ↦ if i = 0 then (1 : ℝ) else 0)
      (fun j ↦ if j = 0 then (1 : ℝ) else 0)
    have hA : (A - D).linfNorm ≤ 1 / 4 := by
      rw [Matrix.linfNorm_le_iff (by norm_num)]; intro i j
      fin_cases i <;> fin_cases j <;> simp [A, D, Matrix.vecMulVec_apply]
    exact (Matrix.approxRank_le_of_linfNorm_sub_le hA).trans (Matrix.rank_vecMulVec_le _ _)
  have hK_rank : K.rank = 4 := by rw [Matrix.rank_submatrix, Matrix.rank_kronecker, hD_rank]
  have htol : (1 / 4 : ℝ) + 1 / 4 + (1 / 4) * (1 / 4) = 9 / 16 := by norm_num
  have hK_approx : K.approxRank (9 / 16) = 1 := by
    rw [Matrix.approxRank_submatrix_equiv]; apply le_antisymm
    · rw [← htol]; exact (approxRank_kronecker_le_of_linfNorm_le_one hD_norm hD_norm
        (by norm_num) (by norm_num)).trans_eq (by rw [hD_approx])
    · exact one_le_approxRank_of_entry_gt (D ⊗ₖ D) (by norm_num) (0, 0) (0, 0) (by norm_num [D])
  have hH_rank : (D ⊙ D).rank = 2 := by
    rw [show D ⊙ D = Matrix.diagonal fun i ↦ if i = 0 then (1 : ℝ) else 1 / 16 by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [D]]
    apply Matrix.rank_of_det_ne_zero; rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hH_approx : (D ⊙ D).approxRank (9 / 16) = 1 := by
    apply le_antisymm
    · rw [← htol]; exact (approxRank_hadamard_le_of_linfNorm_le_one hD_norm hD_norm
        (by norm_num) (by norm_num)).trans_eq (by rw [hD_approx])
    · exact one_le_approxRank_of_entry_gt (D ⊙ D) (by norm_num) 0 0 (by norm_num [D])
  exact ⟨D, K, rfl, hD_approx, hD_rank, hK_rank, hK_approx, hH_rank, hH_approx,
    by rw [hK_approx, hD_approx], by rw [hH_approx, hD_approx]⟩

end
end Computability.AntimirovGreibachRankInterop
