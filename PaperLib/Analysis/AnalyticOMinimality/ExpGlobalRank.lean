/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.KhovanskiiInduction
public import PaperLib.Analysis.AnalyticOMinimality.RexpTangents

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Global Coercive Rank Cutting for Exponential Polynomials

Implements the global geometric rank-reduction step of Wilkie (1996, Section 2) on all of `ℝ^N`:

1. **Global algebraic Noetherian stabilization (`exists_tangWord_stabilize_global`)**: uses
   Hilbert's basis theorem on `MvPolynomial (Fin N ⊕ Fin N) ℝ` together with the derivation
   property of `tangOp` to stabilize tangential-derivative ideals globally on `ℝ^N`.
2. **Global coercive barrier (`isCompact_of_coercive_barrier`)**: given a coercive exponential
   polynomial `U` bounded by `1` with `U · |y_t| ≤ 1` and `U · e^{y_t} ≤ e`, superlevel sets
   of `G = B · U^{deg B + 1}` are bounded and hence compact on all of `ℝ^{k + r}`.
3. **Rank reduction (`Real.exists_global_fullRank_of_rankPiece`)**: reduces any
   `GlobalRankPiece P k r` to finitely many 0-dimensional nonsingular pieces
   `GlobalRankPiece P (k + r) 0` whose projections cover the same set in `ℝ^P`.

## Main declarations

* `Real.GlobalRankPiece`: rank-`k` exponential system with `r` remaining fiber coordinates and a
  coercive bounding exponential polynomial `U`.
* `Real.GlobalRankPiece.locus`: real locus of a `GlobalRankPiece`.
* `Real.GlobalRankPiece.proj`: projection of `GlobalRankPiece.locus` to `ℝ^P`.
* `Real.exists_global_fullRank_of_rankPiece`: decomposes `X.proj` as a finite union of
  projections of full-rank (`r = 0`) pieces.
-/

open Filter Set Topology
open scoped Matrix

namespace Real

private abbrev ExpPoly (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) ℝ

/-! ### Section 1: Global Algebraic Noetherian Stabilization for `tangWord` -/

private lemma partialExpPoly_zero {N : ℕ} (j : Fin N) :
    partialExpPoly j (0 : ExpPoly N) = 0 := by
  rw [partialExpPoly_def]; simp

private lemma tangRowMat_eq_updateRow {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r)))
    (j : Fin r) (row₁ row₂ : Fin (k + 1) → ExpPoly (P + (k + r))) :
    tangRowMat h j row₂ = (tangRowMat h j row₁).updateRow (Fin.last k) row₂ := by
  ext a b
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · simp [tangRowMat_def]
  · simp [tangRowMat_def, Fin.castSucc_ne_last]

private lemma tangOp_zero {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r))) (j : Fin r) :
    tangOp h j 0 = 0 := by
  rw [tangOp_def]
  refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last k) fun b ↦ ?_
  simp [tangRowMat_def, partialExpPoly_zero]

private lemma tangOp_add {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r))) (j : Fin r)
    (A B : ExpPoly (P + (k + r))) :
    tangOp h j (A + B) = tangOp h j A + tangOp h j B := by
  let rA : Fin (k + 1) → ExpPoly (P + (k + r)) := fun b ↦
    partialExpPoly (Fin.snoc (α := fun _ ↦ Fin (P + (k + r))) (uIdx P k r) (vIdx P k r j) b) A
  let rB : Fin (k + 1) → ExpPoly (P + (k + r)) := fun b ↦
    partialExpPoly (Fin.snoc (α := fun _ ↦ Fin (P + (k + r))) (uIdx P k r) (vIdx P k r j) b) B
  have hrow : (fun b ↦ partialExpPoly (Fin.snoc (α := fun _ ↦ Fin (P + (k + r)))
      (uIdx P k r) (vIdx P k r j) b) (A + B)) = rA + rB := by
    funext b; exact partialExpPoly_add _ A B
  rw [tangOp_def, hrow, tangRowMat_eq_updateRow h j rA (rA + rB), Matrix.det_updateRow_add]
  rw [← tangRowMat_eq_updateRow h j rA rA, ← tangRowMat_eq_updateRow h j rA rB]
  rfl

private lemma tangOp_mul {P k r : ℕ} (h : Fin k → ExpPoly (P + (k + r))) (j : Fin r)
    (A B : ExpPoly (P + (k + r))) :
    tangOp h j (A * B) = A * tangOp h j B + B * tangOp h j A := by
  let rA : Fin (k + 1) → ExpPoly (P + (k + r)) := fun b ↦
    partialExpPoly (Fin.snoc (α := fun _ ↦ Fin (P + (k + r))) (uIdx P k r) (vIdx P k r j) b) A
  let rB : Fin (k + 1) → ExpPoly (P + (k + r)) := fun b ↦
    partialExpPoly (Fin.snoc (α := fun _ ↦ Fin (P + (k + r))) (uIdx P k r) (vIdx P k r j) b) B
  have hrow : (fun b ↦ partialExpPoly (Fin.snoc (α := fun _ ↦ Fin (P + (k + r)))
      (uIdx P k r) (vIdx P k r j) b) (A * B)) = A • rB + B • rA := by
    funext b
    change partialExpPoly _ (A * B) = A * rB b + B * rA b
    rw [partialExpPoly_mul]
  rw [tangOp_def, hrow, tangRowMat_eq_updateRow h j rA (A • rB + B • rA),
    Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    ← tangRowMat_eq_updateRow h j rA rB, ← tangRowMat_eq_updateRow h j rA rA]
  rfl

private theorem exists_tangWord_stabilize_global {P k r : ℕ}
    (h : Fin k → ExpPoly (P + (k + r))) (F : ExpPoly (P + (k + r))) (m₀ : ℕ) :
    ∃ K : ℕ, m₀ ≤ K ∧ ∀ z : Fin (P + (k + r)) → ℝ,
      (∀ w : List (Fin r), m₀ ≤ w.length → w.length ≤ K →
        evalExpPoly le_rfl (tangWord h w F) z = 0) →
      ∀ w : List (Fin r), m₀ ≤ w.length → evalExpPoly le_rfl (tangWord h w F) z = 0 := by
  let N := P + (k + r)
  let I : ℕ → Ideal (ExpPoly N) := fun n ↦
    Ideal.span ((wordsBetween r m₀ (m₀ + n) : Set (List (Fin r))).image
      fun w ↦ tangWord h w F)
  have hI_mono : Monotone I := fun a b hab ↦
    Ideal.span_mono (Set.image_mono fun w hw ↦ by
      rw [Finset.mem_coe, mem_wordsBetween_iff] at hw ⊢
      exact ⟨hw.1, hw.2.trans (Nat.add_le_add_left hab m₀)⟩)
  obtain ⟨n₀, hn₀⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨I, hI_mono⟩
  have hstep : I n₀ = I (n₀ + 1) := hn₀ (n₀ + 1) (Nat.le_succ n₀)
  let K := m₀ + n₀
  have hdiff : ∀ (j : Fin r) (Q : ExpPoly N), Q ∈ I n₀ → tangOp h j Q ∈ I n₀ := by
    intro j Q hQ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨u, hu, rfl⟩
      rw [Finset.mem_coe, mem_wordsBetween_iff] at hu
      rw [← tangWord_cons, hstep]
      refine Ideal.subset_span ⟨j :: u, ?_, rfl⟩
      rw [Finset.mem_coe, mem_wordsBetween_iff]
      simp only [List.length_cons]; omega
    · rw [tangOp_zero]; exact Submodule.zero_mem _
    · intro A B _ _ ihA ihB
      rw [tangOp_add]; exact Submodule.add_mem _ ihA ihB
    · intro A B hB ihB
      change tangOp h j (A * B) ∈ I n₀
      rw [tangOp_mul]
      exact Submodule.add_mem _ (Ideal.mul_mem_left _ A ihB)
        (Ideal.mul_mem_right (tangOp h j A) _ hB)
  have hall_mem : ∀ w : List (Fin r), m₀ ≤ w.length → tangWord h w F ∈ I n₀ := by
    intro w
    induction w with
    | nil =>
      intro hm
      simp only [List.length_nil] at hm
      refine Ideal.subset_span ⟨[], ?_, rfl⟩
      rw [Finset.mem_coe, mem_wordsBetween_iff]
      simp only [List.length_nil]; omega
    | cons j w ih =>
      intro hm
      by_cases hlen : (j :: w).length ≤ K
      · refine Ideal.subset_span ⟨j :: w, ?_, rfl⟩
        rw [Finset.mem_coe, mem_wordsBetween_iff]; exact ⟨hm, hlen⟩
      · have hw_ge : m₀ ≤ w.length := by simp at hlen; omega
        rw [tangWord_cons]
        exact hdiff j _ (ih hw_ge)
  refine ⟨K, Nat.le_add_right m₀ n₀, fun z hz w hw ↦ ?_⟩
  let φ : ExpPoly N →+* ℝ := MvPolynomial.eval₂Hom (RingHom.id ℝ)
    (Sum.elim z fun i ↦ Real.exp (z i))
  have hφ_eq : ∀ Q : ExpPoly N, φ Q = evalExpPoly le_rfl Q z := fun Q ↦ by
    rw [evalExpPoly_def]; rfl
  have hker : I n₀ ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, hφ_eq]
    rw [Finset.mem_coe, mem_wordsBetween_iff] at hu
    exact hz u hu.1 hu.2
  rw [← hφ_eq]
  exact hker (hall_mem w hw)

/-! ### Section 2: Global Rank Pieces and Coercive Compactness -/

@[expose] public section

/-- A global rank-`k` exponential system in `P` parameters and `k + r` fiber variables, equipped
with a coercive exponential polynomial `U` bounded by `1` that dominates `|y_t|` and `e^{y_t}`
on the closed locus. -/
structure GlobalRankPiece (P k r : ℕ) where
  /-- Number of auxiliary vanishing equations. -/
  q : ℕ
  /-- Number of strict positivity conditions. -/
  s : ℕ
  /-- The `k` distinguished full-rank equations (nonsingular in the first `k` fiber variables). -/
  h : Fin k → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ
  /-- Auxiliary vanishing equations. -/
  f : Fin q → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ
  /-- Strict positivity inequalities. -/
  g : Fin s → MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ
  /-- Coercive bounding exponential polynomial. -/
  U : MvPolynomial (Fin (P + (k + r)) ⊕ Fin (P + (k + r))) ℝ
  /-- Coercivity estimate for `U` on the closed locus. -/
  hU : ∀ (p : Fin P → ℝ) (y : Fin (k + r) → ℝ),
    (∀ i : Fin k, evalExpPoly le_rfl (h i) (Fin.append p y) = 0) →
    (∀ a : Fin q, evalExpPoly le_rfl (f a) (Fin.append p y) = 0) →
    (∀ b : Fin s, 0 ≤ evalExpPoly le_rfl (g b) (Fin.append p y)) →
    0 < evalExpPoly le_rfl U (Fin.append p y) ∧
    evalExpPoly le_rfl U (Fin.append p y) ≤ 1 ∧
    (∀ t : Fin (k + r),
      evalExpPoly le_rfl U (Fin.append p y) * |y t| ≤ 1 ∧
      evalExpPoly le_rfl U (Fin.append p y) * Real.exp (y t) ≤ Real.exp 1)

/-- Real locus in `ℝ^{P + (k + r)}` of a `GlobalRankPiece`. -/
def GlobalRankPiece.locus {P k r : ℕ} (X : GlobalRankPiece P k r) :
    Set (Fin (P + (k + r)) → ℝ) :=
  {z | (∀ i : Fin k, evalExpPoly le_rfl (X.h i) z = 0) ∧
    evalExpPoly le_rfl (uJacDet X.h) z ≠ 0 ∧
    (∀ a : Fin X.q, evalExpPoly le_rfl (X.f a) z = 0) ∧
    (∀ b : Fin X.s, 0 < evalExpPoly le_rfl (X.g b) z)}

/-- Defining equation of `Real.GlobalRankPiece.locus`. -/
lemma GlobalRankPiece.locus_def {P k r : ℕ} (X : GlobalRankPiece P k r) :
    X.locus =
      {z | (∀ i : Fin k, evalExpPoly le_rfl (X.h i) z = 0) ∧
        evalExpPoly le_rfl (uJacDet X.h) z ≠ 0 ∧
        (∀ a : Fin X.q, evalExpPoly le_rfl (X.f a) z = 0) ∧
        (∀ b : Fin X.s, 0 < evalExpPoly le_rfl (X.g b) z)} := rfl

/-- Projection to parameter space `ℝ^P` of `GlobalRankPiece.locus`. -/
def GlobalRankPiece.proj {P k r : ℕ} (X : GlobalRankPiece P k r) : Set (Fin P → ℝ) :=
  {p | ∃ y : Fin (k + r) → ℝ, Fin.append p y ∈ X.locus}

/-- Defining equation of `Real.GlobalRankPiece.proj`. -/
lemma GlobalRankPiece.proj_def {P k r : ℕ} (X : GlobalRankPiece P k r) :
    X.proj = {p | ∃ y : Fin (k + r) → ℝ, Fin.append p y ∈ X.locus} := rfl

/-- Membership characterization of `Real.GlobalRankPiece.locus`. -/
@[simp] lemma GlobalRankPiece.mem_locus_iff {P k r : ℕ} (X : GlobalRankPiece P k r)
    {z : Fin (P + (k + r)) → ℝ} :
    z ∈ X.locus ↔
      (∀ i : Fin k, evalExpPoly le_rfl (X.h i) z = 0) ∧
      evalExpPoly le_rfl (uJacDet X.h) z ≠ 0 ∧
      (∀ a : Fin X.q, evalExpPoly le_rfl (X.f a) z = 0) ∧
      (∀ b : Fin X.s, 0 < evalExpPoly le_rfl (X.g b) z) := Iff.rfl

/-- Membership characterization of `Real.GlobalRankPiece.proj`. -/
@[simp] lemma GlobalRankPiece.mem_proj_iff {P k r : ℕ} (X : GlobalRankPiece P k r)
    {p : Fin P → ℝ} :
    p ∈ X.proj ↔ ∃ y : Fin (k + r) → ℝ, Fin.append p y ∈ X.locus := Iff.rfl

end

private lemma exists_coercive_bound_evalExpPoly {P k r : ℕ} (X : GlobalRankPiece P k r)
    (Q : ExpPoly (P + (k + r))) (p : Fin P → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Fin (k + r) → ℝ,
      (∀ i : Fin k, evalExpPoly le_rfl (X.h i) (Fin.append p y) = 0) →
      (∀ a : Fin X.q, evalExpPoly le_rfl (X.f a) (Fin.append p y) = 0) →
      (∀ b : Fin X.s, 0 ≤ evalExpPoly le_rfl (X.g b) (Fin.append p y)) →
      (evalExpPoly le_rfl X.U (Fin.append p y)) ^ Q.totalDegree *
        |evalExpPoly le_rfl Q (Fin.append p y)| ≤ C := by
  let M : ℝ := 1 + Real.exp 1 + ∑ i : Fin P, (|p i| + Real.exp (p i))
  have hM_ge_one : 1 ≤ M := by
    have hsum : 0 ≤ ∑ i : Fin P, (|p i| + Real.exp (p i)) :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg _) (Real.exp_pos _).le
    linarith [Real.exp_pos (1 : ℝ)]
  have hM_ge_exp : Real.exp 1 ≤ M := by
    have hsum : 0 ≤ ∑ i : Fin P, (|p i| + Real.exp (p i)) :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg _) (Real.exp_pos _).le
    linarith
  have hM_ge_p : ∀ i : Fin P, |p i| ≤ M ∧ Real.exp (p i) ≤ M := fun i ↦ by
    have hle : |p i| + Real.exp (p i) ≤ ∑ j : Fin P, (|p j| + Real.exp (p j)) :=
      Finset.single_le_sum (fun j _ ↦ add_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        (Finset.mem_univ i)
    exact ⟨by linarith [Real.exp_pos (1 : ℝ), Real.exp_pos (p i)],
      by linarith [Real.exp_pos (1 : ℝ), abs_nonneg (p i)]⟩
  let C : ℝ := (∑ d ∈ Q.support, |Q.coeff d|) * M ^ Q.totalDegree + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ ∑ d ∈ Q.support, |Q.coeff d| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h2 : 0 ≤ M ^ Q.totalDegree := pow_nonneg (by linarith) _
    linarith [mul_nonneg h1 h2]
  refine ⟨C, hC_pos, fun y hh hf hg ↦ ?_⟩
  obtain ⟨hu_pos, hu_le1, hu_bd⟩ := X.hU p y hh hf hg
  set u := evalExpPoly le_rfl X.U (Fin.append p y)
  let val : Fin (P + (k + r)) ⊕ Fin (P + (k + r)) → ℝ :=
    Sum.elim (Fin.append p y) (fun idx ↦ Real.exp (Fin.append p y idx))
  have hval_bd : ∀ s, u * |val s| ≤ M := fun s ↦ by
    rcases s with idx | idx <;> refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) idx
    · simp only [val, Sum.elim_inl, Fin.append_left]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu_le1).trans (hM_ge_p i).1
    · simp only [val, Sum.elim_inl, Fin.append_right]
      exact (hu_bd t).1.trans hM_ge_one
    · simp only [val, Sum.elim_inr, Fin.append_left, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hu_le1).trans (hM_ge_p i).2
    · simp only [val, Sum.elim_inr, Fin.append_right, abs_of_pos (Real.exp_pos _)]
      exact (hu_bd t).2.trans hM_ge_exp
  have hQ_eval : evalExpPoly le_rfl Q (Fin.append p y) =
      ∑ d ∈ Q.support,
        Q.coeff d * ∏ s : Fin (P + (k + r)) ⊕ Fin (P + (k + r)), val s ^ d s := by
    rw [evalExpPoly_def, MvPolynomial.eval_eq']
  rw [hQ_eval]
  calc u ^ Q.totalDegree * |∑ d ∈ Q.support, Q.coeff d * ∏ s, val s ^ d s|
      ≤ u ^ Q.totalDegree * ∑ d ∈ Q.support, |Q.coeff d * ∏ s, val s ^ d s| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hu_pos.le _)
    _ = ∑ d ∈ Q.support, |Q.coeff d| * (u ^ Q.totalDegree * |∏ s, val s ^ d s|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [abs_mul]; ring
    _ ≤ ∑ d ∈ Q.support, |Q.coeff d| * M ^ Q.totalDegree := by
        refine Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hdeg : ∑ s : Fin (P + (k + r)) ⊕ Fin (P + (k + r)), d s ≤ Q.totalDegree := by
          have hle := MvPolynomial.le_totalDegree hd
          simpa [Finsupp.sum_fintype] using hle
        have hu_pow : u ^ Q.totalDegree ≤ u ^ (∑ s, d s) :=
          pow_le_pow_of_le_one hu_pos.le hu_le1 hdeg
        calc u ^ Q.totalDegree * |∏ s, val s ^ d s|
            ≤ u ^ (∑ s, d s) * |∏ s, val s ^ d s| :=
              mul_le_mul_of_nonneg_right hu_pow (abs_nonneg _)
          _ = ∏ s, (u * |val s|) ^ d s := by
              rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun s _ ↦ ?_
              rw [abs_pow, mul_pow]
          _ ≤ ∏ s, M ^ d s := by
              gcongr with s _
              exact hval_bd s
          _ = M ^ (∑ s, d s) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ M ^ Q.totalDegree := pow_le_pow_right₀ hM_ge_one hdeg
    _ = (∑ d ∈ Q.support, |Q.coeff d|) * M ^ Q.totalDegree := (Finset.sum_mul _ _ _).symm
    _ ≤ C := le_add_of_nonneg_right zero_le_one

private lemma isCompact_of_coercive_barrier {P k r : ℕ} (X : GlobalRankPiece P k r)
    (p : Fin P → ℝ) (Bpoly : ExpPoly (P + (k + r))) (c : ℝ) (hc : 0 < c)
    (S : Set (Fin (k + r) → ℝ)) (hS_closed : IsClosed S)
    (hS_mem : ∀ y ∈ S,
      (∀ i : Fin k, evalExpPoly le_rfl (X.h i) (Fin.append p y) = 0) ∧
      (∀ a : Fin X.q, evalExpPoly le_rfl (X.f a) (Fin.append p y) = 0) ∧
      (∀ b : Fin X.s, 0 ≤ evalExpPoly le_rfl (X.g b) (Fin.append p y)) ∧
      c ≤ evalExpPoly le_rfl (Bpoly * X.U ^ (Bpoly.totalDegree + 1)) (Fin.append p y)) :
    IsCompact S := by
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_coercive_bound_evalExpPoly X Bpoly p
  have hsub : S ⊆ Metric.closedBall (0 : Fin (k + r) → ℝ) (C / c) := fun y hy ↦ by
    obtain ⟨hh, hf, hg, hG⟩ := hS_mem y hy
    obtain ⟨hu_pos, _, hu_bd⟩ := X.hU p y hh hf hg
    have hbd := hC_bd y hh hf hg
    set u := evalExpPoly le_rfl X.U (Fin.append p y)
    have hGeval : evalExpPoly le_rfl (Bpoly * X.U ^ (Bpoly.totalDegree + 1)) (Fin.append p y) =
        evalExpPoly le_rfl Bpoly (Fin.append p y) * u ^ Bpoly.totalDegree * u := by
      simp only [u, evalExpPoly_def, map_mul, map_pow, pow_succ]
      ring
    rw [hGeval] at hG
    have hcu : c ≤ C * u := by
      calc c ≤ evalExpPoly le_rfl Bpoly (Fin.append p y) * u ^ Bpoly.totalDegree * u := hG
        _ ≤ |evalExpPoly le_rfl Bpoly (Fin.append p y)| * u ^ Bpoly.totalDegree * u := by
            gcongr; exact le_abs_self _
        _ = (u ^ Bpoly.totalDegree * |evalExpPoly le_rfl Bpoly (Fin.append p y)|) * u := by ring
        _ ≤ C * u := mul_le_mul_of_nonneg_right hbd hu_pos.le
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg hC_pos.le hc.le)).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs, le_div_iff₀ hc]
    have h1 := (hu_bd t).1
    have h2 : c * |y t| ≤ C * u * |y t| := mul_le_mul_of_nonneg_right hcu (abs_nonneg _)
    have h3 : C * (u * |y t|) ≤ C * 1 := mul_le_mul_of_nonneg_left h1 hC_pos.le
    linarith
  exact (isCompact_closedBall (0 : Fin (k + r) → ℝ) (C / c)).of_isClosed_subset hS_closed hsub

/-! ### Section 3: Variable Promotion and Global Rank Reduction -/

private def gStepFiberEquiv (k r : ℕ) (j : Fin (r + 1)) :
    Fin (k + (r + 1)) ≃ Fin ((k + 1) + r) :=
  (finSumFinEquiv (m := k) (n := r + 1)).symm.trans
    (((Equiv.refl (Fin k)).sumCongr
      ((Equiv.swap (0 : Fin (r + 1)) j).trans
        ((Fin.castOrderIso (by omega : r + 1 = 1 + r)).toEquiv.trans
          (finSumFinEquiv (m := 1) (n := r)).symm))).trans
      ((Equiv.sumAssoc (Fin k) (Fin 1) (Fin r)).symm.trans
        (((finSumFinEquiv (m := k) (n := 1)).sumCongr (Equiv.refl (Fin r))).trans
          (finSumFinEquiv (m := k + 1) (n := r)))))

private def gStepAmbEquiv (P k r : ℕ) (j : Fin (r + 1)) :
    Fin (P + (k + (r + 1))) ≃ Fin (P + ((k + 1) + r)) :=
  (finSumFinEquiv (m := P) (n := k + (r + 1))).symm.trans
    (((Equiv.refl (Fin P)).sumCongr (gStepFiberEquiv k r j)).trans
      (finSumFinEquiv (m := P) (n := (k + 1) + r)))

private lemma gStepAmbEquiv_base (P k r : ℕ) (j : Fin (r + 1)) (i : Fin P) :
    gStepAmbEquiv P k r j (Fin.castAdd (k + (r + 1)) i) = Fin.castAdd ((k + 1) + r) i := by
  simp [gStepAmbEquiv, finSumFinEquiv]

private lemma gStepAmbEquiv_u (P k r : ℕ) (j : Fin (r + 1)) (c : Fin k) :
    gStepAmbEquiv P k r j (uIdx P k (r + 1) c) = uIdx P (k + 1) r c.castSucc := by
  have hf : gStepFiberEquiv k r j (Fin.castAdd (r + 1) c) = Fin.castAdd r c.castSucc := by
    simp only [gStepFiberEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, Equiv.sumAssoc_symm_apply_inl,
      finSumFinEquiv_apply_left]
    exact congrArg (Fin.castAdd r) (Fin.ext rfl)
  simpa [uIdx_def, gStepAmbEquiv, finSumFinEquiv] using congrArg (Fin.natAdd P) hf

private lemma gStepAmbEquiv_vj (P k r : ℕ) (j : Fin (r + 1)) :
    gStepAmbEquiv P k r j (vIdx P k (r + 1) j) = uIdx P (k + 1) r (Fin.last k) := by
  have h1 : (Fin.castOrderIso (by omega : r + 1 = 1 + r)).toEquiv (0 : Fin (r + 1)) =
      Fin.castAdd r (0 : Fin 1) := Fin.ext rfl
  have hf : gStepFiberEquiv k r j (Fin.natAdd k j) = Fin.castAdd r (Fin.last k) := by
    simp only [gStepFiberEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.swap_apply_right, h1,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumAssoc_symm_apply_inr_inl, Sum.map_inl,
      finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]
    exact congrArg (Fin.castAdd r) (Fin.ext (by simp))
  simpa [uIdx_def, vIdx_def, gStepAmbEquiv, finSumFinEquiv] using congrArg (Fin.natAdd P) hf

private noncomputable def gRenameExpPoly {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂) :
    ExpPoly N₁ →+* ExpPoly N₂ :=
  (MvPolynomial.rename (Equiv.sumCongr e e)).toRingHom

private lemma gRenameExpPoly_apply {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂)
    (Q : ExpPoly N₁) : gRenameExpPoly e Q = MvPolynomial.rename (Equiv.sumCongr e e) Q := rfl

private lemma evalExpPoly_gRenameExpPoly {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂)
    (Q : ExpPoly N₁) (z : Fin N₂ → ℝ) :
    evalExpPoly le_rfl (gRenameExpPoly e Q) z = evalExpPoly le_rfl Q (z ∘ e) := by
  rw [evalExpPoly_def, evalExpPoly_def, gRenameExpPoly_apply, MvPolynomial.eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun s ↦ ?_)
  rcases s with i | i <;> rfl

private lemma partialExpPoly_gRenameExpPoly {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂)
    (i : Fin N₁) (Q : ExpPoly N₁) :
    partialExpPoly (e i) (gRenameExpPoly e Q) = gRenameExpPoly e (partialExpPoly i Q) := by
  have hX : ∀ t : Fin N₁ ⊕ Fin N₁,
      gRenameExpPoly e (MvPolynomial.X t) = MvPolynomial.X (Equiv.sumCongr e e t) :=
    fun t ↦ MvPolynomial.rename_X _ t
  have hp : ∀ s : Fin N₁ ⊕ Fin N₁,
      MvPolynomial.pderiv (Equiv.sumCongr e e s) (gRenameExpPoly e Q) =
        gRenameExpPoly e (MvPolynomial.pderiv s Q) := fun s ↦ by
    induction Q using MvPolynomial.induction_on with
    | C a =>
      simp only [gRenameExpPoly_apply, MvPolynomial.rename_C, MvPolynomial.pderiv_C, map_zero]
    | add p q ihp ihq =>
      simp only [map_add, ihp, ihq]
    | mul_X p t ihp =>
      rw [map_mul, hX, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, map_mul, map_mul, ← ihp, hX]
      simp only [MvPolynomial.pderiv_X, Pi.single_apply, Equiv.apply_eq_iff_eq, apply_ite,
        map_one, map_zero]
  rw [partialExpPoly_def, partialExpPoly_def]
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, map_add, map_mul]
  have h1 : MvPolynomial.pderiv (Sum.inl (e i)) (gRenameExpPoly e Q) =
      gRenameExpPoly e (MvPolynomial.pderiv (Sum.inl i) Q) := hp (Sum.inl i)
  have h2 : MvPolynomial.pderiv (Sum.inr (e i)) (gRenameExpPoly e Q) =
      gRenameExpPoly e (MvPolynomial.pderiv (Sum.inr i) Q) := hp (Sum.inr i)
  rw [h1, h2, hX (Sum.inr i)]
  rfl

private lemma append_comp_gStepAmbEquiv {P k r : ℕ} (j : Fin (r + 1)) (p : Fin P → ℝ)
    (y : Fin ((k + 1) + r) → ℝ) :
    Fin.append p y ∘ gStepAmbEquiv P k r j = Fin.append p (y ∘ gStepFiberEquiv k r j) := by
  ext idx
  refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) idx
  · simp [gStepAmbEquiv_base]
  · simp [gStepAmbEquiv, finSumFinEquiv]

private noncomputable def promoteGlobalRankPiece {P k r : ℕ} (X : GlobalRankPiece P k (r + 1))
    (j : Fin (r + 1)) (H : ExpPoly (P + (k + (r + 1)))) : GlobalRankPiece P (k + 1) r where
  q := X.q
  s := X.s + 1
  h := Fin.snoc (fun i ↦ gRenameExpPoly (gStepAmbEquiv P k r j) (X.h i))
    (gRenameExpPoly (gStepAmbEquiv P k r j) H)
  f := fun a ↦ gRenameExpPoly (gStepAmbEquiv P k r j) (X.f a)
  g := Fin.snoc (fun b ↦ gRenameExpPoly (gStepAmbEquiv P k r j) (X.g b))
    (gRenameExpPoly (gStepAmbEquiv P k r j) ((uJacDet X.h) ^ 2))
  U := gRenameExpPoly (gStepAmbEquiv P k r j) X.U
  hU := fun p y hh hf hg ↦ by
    have hcomp := append_comp_gStepAmbEquiv j p y
    have hbase := X.hU p (y ∘ gStepFiberEquiv k r j)
      (fun i ↦ by
        simpa [Fin.snoc_castSucc, evalExpPoly_gRenameExpPoly, hcomp] using hh i.castSucc)
      (fun a ↦ by simpa [evalExpPoly_gRenameExpPoly, hcomp] using hf a)
      (fun b ↦ by
        simpa [Fin.snoc_castSucc, evalExpPoly_gRenameExpPoly, hcomp] using hg b.castSucc)
    rw [evalExpPoly_gRenameExpPoly, hcomp]
    refine ⟨hbase.1, hbase.2.1, fun t ↦ ?_⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      hbase.2.2 ((gStepFiberEquiv k r j).symm t)

private lemma uJacDet_promoteGlobalRankPiece {P k r : ℕ} (X : GlobalRankPiece P k (r + 1))
    (j : Fin (r + 1)) (H : ExpPoly (P + (k + (r + 1)))) :
    uJacDet (promoteGlobalRankPiece X j H).h =
      gRenameExpPoly (gStepAmbEquiv P k r j) (tangOp X.h j H) := by
  let e := gStepAmbEquiv P k r j
  rw [uJacDet_def, tangOp_def, RingHom.map_det]
  congr 1; apply Matrix.ext; intro a b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hcol : uIdx P (k + 1) r b =
      e (Fin.snoc (α := fun _ ↦ Fin (P + (k + (r + 1))))
        (uIdx P k (r + 1)) (vIdx P k (r + 1) j) b) := by
    refine Fin.lastCases ?_ (fun c ↦ ?_) b
    · simp only [Fin.snoc_last]; exact (gStepAmbEquiv_vj P k r j).symm
    · simp only [Fin.snoc_castSucc]; exact (gStepAmbEquiv_u P k r j c).symm
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · dsimp only [promoteGlobalRankPiece]
    rw [Fin.snoc_last, hcol, partialExpPoly_gRenameExpPoly, tangRowMat_def]
    simp; rfl
  · dsimp only [promoteGlobalRankPiece]
    rw [Fin.snoc_castSucc, hcol, partialExpPoly_gRenameExpPoly, tangRowMat_def]
    simp; rfl

private lemma mem_locus_promoteGlobalRankPiece_iff {P k r : ℕ} (X : GlobalRankPiece P k (r + 1))
    (j : Fin (r + 1)) (H : ExpPoly (P + (k + (r + 1)))) (z : Fin (P + ((k + 1) + r)) → ℝ) :
    z ∈ (promoteGlobalRankPiece X j H).locus ↔
      z ∘ gStepAmbEquiv P k r j ∈ X.locus ∧
      evalExpPoly le_rfl H (z ∘ gStepAmbEquiv P k r j) = 0 ∧
      evalExpPoly le_rfl (tangOp X.h j H) (z ∘ gStepAmbEquiv P k r j) ≠ 0 := by
  let e := gStepAmbEquiv P k r j
  have hH_iff : (∀ i : Fin (k + 1),
        evalExpPoly le_rfl ((promoteGlobalRankPiece X j H).h i) z = 0) ↔
      (∀ i : Fin k, evalExpPoly le_rfl (X.h i) (z ∘ e) = 0) ∧
      evalExpPoly le_rfl H (z ∘ e) = 0 := by
    constructor
    · intro hh
      refine ⟨fun i ↦ ?_, ?_⟩
      · simpa [promoteGlobalRankPiece, evalExpPoly_gRenameExpPoly] using hh i.castSucc
      · simpa [promoteGlobalRankPiece, evalExpPoly_gRenameExpPoly] using hh (Fin.last k)
    · rintro ⟨hh, hH⟩ i
      refine Fin.lastCases ?_ (fun c ↦ ?_) i
      · simpa [promoteGlobalRankPiece, evalExpPoly_gRenameExpPoly] using hH
      · simpa [promoteGlobalRankPiece, evalExpPoly_gRenameExpPoly] using hh c
  have hG_iff : (∀ b : Fin (X.s + 1),
        0 < evalExpPoly le_rfl ((promoteGlobalRankPiece X j H).g b) z) ↔
      (∀ b : Fin X.s, 0 < evalExpPoly le_rfl (X.g b) (z ∘ e)) ∧
      evalExpPoly le_rfl (uJacDet X.h) (z ∘ e) ≠ 0 := by
    constructor
    · intro hg
      refine ⟨fun b ↦ ?_, ?_⟩
      · simpa [promoteGlobalRankPiece, evalExpPoly_gRenameExpPoly] using hg b.castSucc
      · have hsq := hg (Fin.last X.s)
        dsimp only [promoteGlobalRankPiece] at hsq
        rw [Fin.snoc_last, evalExpPoly_gRenameExpPoly, evalExpPoly_def, map_pow,
          ← evalExpPoly_def le_rfl] at hsq
        exact sq_pos_iff.mp hsq
    · rintro ⟨hg, hdetX⟩ b
      refine Fin.lastCases ?_ (fun c ↦ ?_) b
      · dsimp only [promoteGlobalRankPiece]
        rw [Fin.snoc_last, evalExpPoly_gRenameExpPoly, evalExpPoly_def, map_pow,
          ← evalExpPoly_def le_rfl]
        exact sq_pos_of_ne_zero hdetX
      · simpa [promoteGlobalRankPiece, evalExpPoly_gRenameExpPoly] using hg c
  constructor
  · intro hz
    obtain ⟨hh, hH⟩ := hH_iff.mp hz.1
    obtain ⟨hg, hdetX⟩ := hG_iff.mp hz.2.2.2
    have hdet : evalExpPoly le_rfl (tangOp X.h j H) (z ∘ e) ≠ 0 := by
      simpa [uJacDet_promoteGlobalRankPiece, evalExpPoly_gRenameExpPoly] using hz.2.1
    have hf : ∀ a : Fin X.q, evalExpPoly le_rfl (X.f a) (z ∘ e) = 0 := fun a ↦ by
      simpa [promoteGlobalRankPiece, evalExpPoly_gRenameExpPoly] using hz.2.2.1 a
    exact ⟨⟨hh, hdetX, hf, hg⟩, hH, hdet⟩
  · rintro ⟨hX, hH, hdet⟩
    refine ⟨hH_iff.mpr ⟨hX.1, hH⟩, ?_, fun a ↦ ?_, hG_iff.mpr ⟨hX.2.2.2, hX.2.1⟩⟩
    · simpa [uJacDet_promoteGlobalRankPiece, evalExpPoly_gRenameExpPoly] using hdet
    · simpa [promoteGlobalRankPiece, evalExpPoly_gRenameExpPoly] using hX.2.2.1 a

private lemma proj_promoteGlobalRankPiece_subset {P k r : ℕ} (X : GlobalRankPiece P k (r + 1))
    (j : Fin (r + 1)) (H : ExpPoly (P + (k + (r + 1)))) :
    (promoteGlobalRankPiece X j H).proj ⊆ X.proj := by
  intro p ⟨y, hy⟩
  have h1 := ((mem_locus_promoteGlobalRankPiece_iff X j H _).mp hy).1
  rw [append_comp_gStepAmbEquiv] at h1
  exact ⟨y ∘ gStepFiberEquiv k r j, h1⟩

private theorem exists_global_rank_step {P k r : ℕ} (X : GlobalRankPiece P k (r + 1)) :
    ∃ L : List (GlobalRankPiece P (k + 1) r), X.proj = ⋃ Y ∈ L, Y.proj := by
  classical
  let N := P + (k + (r + 1))
  choose Ka _ hKa using fun a : Fin X.q ↦ exists_tangWord_stabilize_global X.h (X.f a) 0
  let K : ℕ := Finset.univ.sup Ka
  let Bpoly : ExpPoly N := (uJacDet X.h) ^ 2 * ∏ b : Fin X.s, X.g b
  let Gpoly : ExpPoly N := Bpoly * X.U ^ (Bpoly.totalDegree + 1)
  obtain ⟨K', _, hK'_stab⟩ := exists_tangWord_stabilize_global X.h Gpoly 1
  let wordsF : List (List (Fin (r + 1))) := (wordsBetween (r + 1) 0 K).toList
  let wordsG : List (List (Fin (r + 1))) := (wordsBetween (r + 1) 1 K').toList
  let piecesF : List (GlobalRankPiece P (k + 1) r) :=
    (List.finRange X.q).flatMap fun a ↦
      wordsF.flatMap fun w ↦
        (List.finRange (r + 1)).map fun j ↦ promoteGlobalRankPiece X j (tangWord X.h w (X.f a))
  let piecesG : List (GlobalRankPiece P (k + 1) r) :=
    wordsG.flatMap fun w ↦
      (List.finRange (r + 1)).map fun j ↦ promoteGlobalRankPiece X j (tangWord X.h w Gpoly)
  let L : List (GlobalRankPiece P (k + 1) r) := piecesF ++ piecesG
  refine ⟨L, Set.Subset.antisymm ?_ ?_⟩
  · intro p ⟨y₀, hy₀⟩
    have hlift_mem : ∀ (j : Fin (r + 1)) (H : ExpPoly N) (y : Fin (k + (r + 1)) → ℝ),
        Fin.append p y ∈ X.locus →
        evalExpPoly le_rfl H (Fin.append p y) = 0 →
        evalExpPoly le_rfl (tangOp X.h j H) (Fin.append p y) ≠ 0 →
        p ∈ (promoteGlobalRankPiece X j H).proj := fun j H y hy hH0 hDne ↦ by
      refine ⟨y ∘ (gStepFiberEquiv k r j).symm, ?_⟩
      rw [mem_locus_promoteGlobalRankPiece_iff, append_comp_gStepAmbEquiv]
      have hcomp : (y ∘ (gStepFiberEquiv k r j).symm) ∘ gStepFiberEquiv k r j = y := by
        ext t; simp
      rw [hcomp]
      exact ⟨hy, hH0, hDne⟩
    by_cases hcaseA : ∃ (a : Fin X.q) (u : List (Fin (r + 1))),
        u.length ≤ K ∧ evalExpPoly le_rfl (tangWord X.h u (X.f a)) (Fin.append p y₀) ≠ 0
    · obtain ⟨a, u, hu_le, hu_ne⟩ := hcaseA
      let Slen : Set ℕ := {n | ∃ u' : List (Fin (r + 1)), u'.length = n ∧
        evalExpPoly le_rfl (tangWord X.h u' (X.f a)) (Fin.append p y₀) ≠ 0}
      have hSlen_ne : Slen.Nonempty := ⟨u.length, u, rfl, hu_ne⟩
      let nmin := Nat.find hSlen_ne
      obtain ⟨umin, humin_len, humin_ne⟩ := Nat.find_spec hSlen_ne
      have hnmin_le : nmin ≤ K := (Nat.find_min' hSlen_ne ⟨u, rfl, hu_ne⟩).trans hu_le
      cases humin : umin with
      | nil =>
        rw [humin, tangWord_nil] at humin_ne
        exact (humin_ne (hy₀.2.2.1 a)).elim
      | cons j w =>
        have hw_lt : w.length < nmin := by dsimp only [nmin]; rw [← humin_len, humin]; simp
        have hw_zero : evalExpPoly le_rfl (tangWord X.h w (X.f a)) (Fin.append p y₀) = 0 := by
          by_contra hne
          exact Nat.find_min hSlen_ne hw_lt ⟨w, rfl, hne⟩
        have hw_in : w ∈ wordsF := Finset.mem_toList.mpr
          (mem_wordsBetween_iff.mpr ⟨Nat.zero_le _, by omega⟩)
        have hY_in : promoteGlobalRankPiece X j (tangWord X.h w (X.f a)) ∈ L :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
            List.mem_flatMap.mpr ⟨w, hw_in,
              List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩⟩)
        exact Set.mem_iUnion₂.mpr ⟨_, hY_in,
          hlift_mem j (tangWord X.h w (X.f a)) y₀ hy₀ hw_zero
            (by simpa [humin, tangWord_cons] using humin_ne)⟩
    · push Not at hcaseA
      have hcont_app : Continuous (fun y : Fin (k + (r + 1)) → ℝ ↦ Fin.append p y) :=
        continuous_pi fun idx ↦ Fin.addCases (fun _ ↦ by simpa using continuous_const)
          (fun l ↦ by simpa using continuous_apply l) idx
      have hG_eval : ∀ y : Fin (k + (r + 1)) → ℝ,
          evalExpPoly le_rfl Gpoly (Fin.append p y) =
            (evalExpPoly le_rfl (uJacDet X.h) (Fin.append p y)) ^ 2 *
              (∏ b : Fin X.s, evalExpPoly le_rfl (X.g b) (Fin.append p y)) *
              (evalExpPoly le_rfl X.U (Fin.append p y)) ^ (Bpoly.totalDegree + 1) := fun y ↦ by
        simp only [Gpoly, Bpoly, evalExpPoly_def, map_mul, map_pow, map_prod]
        rfl
      have hG_cont : Continuous (fun y : Fin (k + (r + 1)) → ℝ ↦
          evalExpPoly le_rfl Gpoly (Fin.append p y)) :=
        (contDiff_evalExpPoly le_rfl Gpoly).continuous.comp hcont_app
      have hU_y₀ : 0 < evalExpPoly le_rfl X.U (Fin.append p y₀) :=
        (X.hU p y₀ hy₀.1 hy₀.2.2.1 fun b ↦ (hy₀.2.2.2 b).le).1
      let c0 : ℝ := evalExpPoly le_rfl Gpoly (Fin.append p y₀)
      have hc0_pos : 0 < c0 := by
        dsimp only [c0]; rw [hG_eval]
        exact mul_pos (mul_pos (sq_pos_of_ne_zero hy₀.2.1)
          (Finset.prod_pos fun b _ ↦ hy₀.2.2.2 b)) (pow_pos hU_y₀ _)
      let Kp : Set (Fin (k + (r + 1)) → ℝ) :=
        {y | (∀ i : Fin k, evalExpPoly le_rfl (X.h i) (Fin.append p y) = 0) ∧
          (∀ (a : Fin X.q) (u : List (Fin (r + 1))), u.length ≤ K →
            evalExpPoly le_rfl (tangWord X.h u (X.f a)) (Fin.append p y) = 0) ∧
          (∀ b : Fin X.s, 0 ≤ evalExpPoly le_rfl (X.g b) (Fin.append p y)) ∧
          c0 / 2 ≤ evalExpPoly le_rfl Gpoly (Fin.append p y)}
      have hKp_closed : IsClosed Kp := by
        have hKp_eq : Kp =
            (⋂ i : Fin k, {y | evalExpPoly le_rfl (X.h i) (Fin.append p y) = 0}) ∩
            (⋂ a : Fin X.q, ⋂ u : List (Fin (r + 1)), ⋂ _ : u.length ≤ K,
              {y | evalExpPoly le_rfl (tangWord X.h u (X.f a)) (Fin.append p y) = 0}) ∩
            (⋂ b : Fin X.s, {y | 0 ≤ evalExpPoly le_rfl (X.g b) (Fin.append p y)}) ∩
            {y | c0 / 2 ≤ evalExpPoly le_rfl Gpoly (Fin.append p y)} := by
          ext y; simp only [Kp, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
        rw [hKp_eq]
        exact (((isClosed_iInter fun i ↦ isClosed_eq
            ((contDiff_evalExpPoly le_rfl (X.h i)).continuous.comp hcont_app)
            continuous_const).inter
          (isClosed_iInter fun a ↦ isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦
            isClosed_eq ((contDiff_evalExpPoly le_rfl
              (tangWord X.h u (X.f a))).continuous.comp hcont_app) continuous_const)).inter
          (isClosed_iInter fun b ↦ isClosed_le continuous_const
            ((contDiff_evalExpPoly le_rfl (X.g b)).continuous.comp hcont_app))).inter
          (isClosed_le continuous_const hG_cont)
      have hKp_compact : IsCompact Kp :=
        isCompact_of_coercive_barrier X p Bpoly (c0 / 2) (half_pos hc0_pos) Kp hKp_closed
          fun y hy ↦ ⟨hy.1, fun a ↦ hy.2.1 a [] (Nat.zero_le K), hy.2.2.1, hy.2.2.2⟩
      have hy₀_Kp : y₀ ∈ Kp :=
        ⟨hy₀.1, hcaseA, fun b ↦ (hy₀.2.2.2 b).le, by linarith⟩
      obtain ⟨yStar, hyStar_Kp, hyStar_max⟩ :=
        hKp_compact.exists_isMaxOn ⟨y₀, hy₀_Kp⟩ hG_cont.continuousOn
      have hG_yStar_ge : c0 ≤ evalExpPoly le_rfl Gpoly (Fin.append p yStar) := hyStar_max hy₀_Kp
      have hG_yStar_pos : 0 < evalExpPoly le_rfl Gpoly (Fin.append p yStar) :=
        lt_of_lt_of_le hc0_pos hG_yStar_ge
      have hdet_yStar : evalExpPoly le_rfl (uJacDet X.h) (Fin.append p yStar) ≠ 0 := fun h0 ↦ by
        rw [hG_eval, h0] at hG_yStar_pos; simp at hG_yStar_pos
      have hg_yStar : ∀ b : Fin X.s, 0 < evalExpPoly le_rfl (X.g b) (Fin.append p yStar) := by
        intro b
        refine lt_of_le_of_ne (hyStar_Kp.2.2.1 b) (Ne.symm fun h0 ↦ ?_)
        have hp0 : ∏ b' : Fin X.s, evalExpPoly le_rfl (X.g b') (Fin.append p yStar) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ b) h0
        rw [hG_eval, hp0] at hG_yStar_pos; simp at hG_yStar_pos
      have hyStar_locus : Fin.append p yStar ∈ X.locus :=
        ⟨hyStar_Kp.1, hdet_yStar, fun a ↦ hyStar_Kp.2.1 a [] (Nat.zero_le K), hg_yStar⟩
      let uStar : Fin k → ℝ := yStar ∘ Fin.castAdd (r + 1)
      let vStar : Fin (r + 1) → ℝ := yStar ∘ Fin.natAdd k
      have hyStar_split : yStar = Fin.append uStar vStar := by
        ext l; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) l <;> simp [uStar, vStar]
      rw [hyStar_split] at hyStar_locus hdet_yStar
      obtain ⟨φ, hφ_an, hφ0, hφ_h, hφ_van, _, hφ_stat⟩ :=
        exists_ift_chart_evalExpPoly X.h p uStar vStar hyStar_locus.1 hdet_yStar
      have hchart_Kp : ∀ᶠ v in 𝓝 vStar, Fin.append (φ v) v ∈ Kp := by
        have hchart_fw : ∀ (a : Fin X.q) (w : List (Fin (r + 1))), ∀ᶠ v in 𝓝 vStar,
            evalExpPoly le_rfl (tangWord X.h w (X.f a))
              (Fin.append p (Fin.append (φ v) v)) = 0 := fun a ↦
          hφ_van (X.f a) fun w ↦
            hKa a (Fin.append p (Fin.append uStar vStar))
              (fun u _ hu ↦ by
                rw [← hyStar_split]
                exact hyStar_Kp.2.1 a u (hu.trans (Finset.le_sup (Finset.mem_univ a))))
              w (Nat.zero_le _)
        have hall_fw : ∀ᶠ v in 𝓝 vStar, ∀ a : Fin X.q, ∀ w ∈ wordsBetween (r + 1) 0 K,
            evalExpPoly le_rfl (tangWord X.h w (X.f a))
              (Fin.append p (Fin.append (φ v) v)) = 0 :=
          ((Finset.eventually_all Finset.univ).mpr fun a _ ↦
            (Finset.eventually_all (wordsBetween (r + 1) 0 K)).mpr fun w _ ↦
              hchart_fw a w).mono fun _ h a ↦ h a (Finset.mem_univ a)
        have hg_ev : ∀ᶠ v in 𝓝 vStar, ∀ b : Fin X.s,
            0 < evalExpPoly le_rfl (X.g b) (Fin.append p (Fin.append (φ v) v)) :=
          ((Finset.eventually_all Finset.univ).mpr fun b _ ↦
            (analyticAt_evalExpPoly_chart (X.g b) p hφ_an).continuousAt.eventually
              (isOpen_Ioi.mem_nhds (by simpa [hφ0, ← hyStar_split] using hg_yStar b))).mono
            fun _ h b ↦ h b (Finset.mem_univ b)
        have hG_ev : ∀ᶠ v in 𝓝 vStar,
            c0 / 2 < evalExpPoly le_rfl Gpoly (Fin.append p (Fin.append (φ v) v)) :=
          (analyticAt_evalExpPoly_chart Gpoly p hφ_an).continuousAt.eventually
            (isOpen_Ioi.mem_nhds (by simpa [hφ0, ← hyStar_split] using (by linarith :
              c0 / 2 < evalExpPoly le_rfl Gpoly (Fin.append p yStar))))
        filter_upwards [hφ_h, hall_fw, hg_ev, hG_ev] with v hh hfw hgv hGv
        refine ⟨hh, fun a u hu ↦ hfw a u (mem_wordsBetween_iff.mpr ⟨Nat.zero_le _, hu⟩),
          fun b ↦ (hgv b).le, hGv.le⟩
      have hDG_zero : ∀ j : Fin (r + 1),
          evalExpPoly le_rfl (tangOp X.h j Gpoly)
            (Fin.append p (Fin.append uStar vStar)) = 0 := by
        intro j
        have hmax_v : IsLocalMax
            (fun v ↦ evalExpPoly le_rfl Gpoly (Fin.append p (Fin.append (φ v) v))) vStar :=
          hchart_Kp.mono fun v hv ↦ by simpa [hφ0, ← hyStar_split] using hyStar_max hv
        exact hφ_stat Gpoly j (IsLocalMax.fderiv_eq_zero hmax_v)
      have hex_G : ∃ u : List (Fin (r + 1)), 1 ≤ u.length ∧ u.length ≤ K' ∧
          evalExpPoly le_rfl (tangWord X.h u Gpoly)
            (Fin.append p (Fin.append uStar vStar)) ≠ 0 := by
        by_contra hall_G
        push Not at hall_G
        let cStar : ℝ := evalExpPoly le_rfl Gpoly (Fin.append p (Fin.append uStar vStar))
        have hcStar_pos : 0 < cStar := by simpa [cStar, ← hyStar_split] using hG_yStar_pos
        let W0 : Set (Fin (k + (r + 1)) → ℝ) :=
          {y | (∀ i : Fin k, evalExpPoly le_rfl (X.h i) (Fin.append p y) = 0) ∧
            (∀ (a : Fin X.q) (u : List (Fin (r + 1))), u.length ≤ K →
              evalExpPoly le_rfl (tangWord X.h u (X.f a)) (Fin.append p y) = 0) ∧
            (∀ b : Fin X.s, 0 ≤ evalExpPoly le_rfl (X.g b) (Fin.append p y)) ∧
            evalExpPoly le_rfl Gpoly (Fin.append p y) = cStar ∧
            (∀ u : List (Fin (r + 1)), 1 ≤ u.length → u.length ≤ K' →
              evalExpPoly le_rfl (tangWord X.h u Gpoly) (Fin.append p y) = 0)}
        have hW0_closed : IsClosed W0 := by
          have hW0_eq : W0 =
              (⋂ i : Fin k, {y | evalExpPoly le_rfl (X.h i) (Fin.append p y) = 0}) ∩
              (⋂ a : Fin X.q, ⋂ u : List (Fin (r + 1)), ⋂ _ : u.length ≤ K,
                {y | evalExpPoly le_rfl (tangWord X.h u (X.f a)) (Fin.append p y) = 0}) ∩
              (⋂ b : Fin X.s, {y | 0 ≤ evalExpPoly le_rfl (X.g b) (Fin.append p y)}) ∩
              {y | evalExpPoly le_rfl Gpoly (Fin.append p y) = cStar} ∩
              (⋂ u : List (Fin (r + 1)), ⋂ _ : 1 ≤ u.length, ⋂ _ : u.length ≤ K',
                {y | evalExpPoly le_rfl (tangWord X.h u Gpoly) (Fin.append p y) = 0}) := by
            ext y; simp only [W0, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
          rw [hW0_eq]
          exact ((((isClosed_iInter fun i ↦ isClosed_eq
              ((contDiff_evalExpPoly le_rfl (X.h i)).continuous.comp hcont_app)
              continuous_const).inter
            (isClosed_iInter fun a ↦ isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦
              isClosed_eq ((contDiff_evalExpPoly le_rfl
                (tangWord X.h u (X.f a))).continuous.comp hcont_app) continuous_const)).inter
            (isClosed_iInter fun b ↦ isClosed_le continuous_const
              ((contDiff_evalExpPoly le_rfl (X.g b)).continuous.comp hcont_app))).inter
            (isClosed_eq hG_cont continuous_const)).inter
            (isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
              isClosed_eq ((contDiff_evalExpPoly le_rfl
                (tangWord X.h u Gpoly)).continuous.comp hcont_app) continuous_const)
        have hW0_compact : IsCompact W0 :=
          isCompact_of_coercive_barrier X p Bpoly cStar hcStar_pos W0 hW0_closed
            fun y hy ↦ ⟨hy.1, fun a ↦ hy.2.1 a [] (Nat.zero_le K), hy.2.2.1, hy.2.2.2.1.ge⟩
        have hW0_ne : W0.Nonempty := ⟨Fin.append uStar vStar, hyStar_locus.1,
          by simpa [← hyStar_split] using hyStar_Kp.2.1,
          by simpa [← hyStar_split] using hyStar_Kp.2.2.1, rfl, hall_G⟩
        let coord0 : (Fin (k + (r + 1)) → ℝ) → ℝ := fun y ↦ y (Fin.natAdd k 0)
        obtain ⟨ym, hym_W0, hym_max⟩ :=
          hW0_compact.exists_isMaxOn hW0_ne (continuous_apply (Fin.natAdd k 0)).continuousOn
        have hGm_pos : 0 < evalExpPoly le_rfl Gpoly (Fin.append p ym) :=
          hym_W0.2.2.2.1.symm ▸ hcStar_pos
        have hdet_m : evalExpPoly le_rfl (uJacDet X.h) (Fin.append p ym) ≠ 0 := fun h0 ↦ by
          rw [hG_eval, h0] at hGm_pos; simp at hGm_pos
        have hg_m : ∀ b : Fin X.s, 0 < evalExpPoly le_rfl (X.g b) (Fin.append p ym) := by
          intro b
          refine lt_of_le_of_ne (hym_W0.2.2.1 b) (Ne.symm fun h0 ↦ ?_)
          have hp0 : ∏ b' : Fin X.s, evalExpPoly le_rfl (X.g b') (Fin.append p ym) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ b) h0
          rw [hG_eval, hp0] at hGm_pos; simp at hGm_pos
        let um : Fin k → ℝ := ym ∘ Fin.castAdd (r + 1)
        let vm : Fin (r + 1) → ℝ := ym ∘ Fin.natAdd k
        have hym_split : ym = Fin.append um vm := by
          ext l; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) l <;> simp [um, vm]
        rw [hym_split] at hdet_m hym_W0 hg_m
        obtain ⟨ψ, hψ_an, hψ0, hψ_h, hψ_van, hψ_const, _⟩ :=
          exists_ift_chart_evalExpPoly X.h p um vm hym_W0.1 hdet_m
        have hvan_all_G : ∀ w : List (Fin (r + 1)), w ≠ [] →
            evalExpPoly le_rfl (tangWord X.h w Gpoly) (Fin.append p (Fin.append um vm)) = 0 :=
          fun w hw ↦ hK'_stab _ hym_W0.2.2.2.2 w (List.length_pos_iff.mpr hw)
        obtain ⟨hG_const0, hD_zero_ev⟩ := hψ_const Gpoly hvan_all_G
        have hG_const : ∀ᶠ v in 𝓝 vm,
            evalExpPoly le_rfl Gpoly (Fin.append p (Fin.append (ψ v) v)) = cStar :=
          hG_const0.mono fun _ hv ↦ hv.trans hym_W0.2.2.2.1
        have hall_DG : ∀ᶠ v in 𝓝 vm, ∀ u ∈ wordsBetween (r + 1) 1 K',
            evalExpPoly le_rfl (tangWord X.h u Gpoly) (Fin.append p (Fin.append (ψ v) v)) = 0 :=
          (Finset.eventually_all (wordsBetween (r + 1) 1 K')).mpr fun u hu ↦
            hD_zero_ev u (mem_wordsBetween_iff.mp hu).1
        have hall_fwm : ∀ᶠ v in 𝓝 vm, ∀ a : Fin X.q, ∀ w ∈ wordsBetween (r + 1) 0 K,
            evalExpPoly le_rfl (tangWord X.h w (X.f a))
              (Fin.append p (Fin.append (ψ v) v)) = 0 :=
          ((Finset.eventually_all Finset.univ).mpr fun a _ ↦
            (Finset.eventually_all (wordsBetween (r + 1) 0 K)).mpr fun w _ ↦
              hψ_van (X.f a) (fun u ↦ hKa a _ (fun u' _ hu' ↦
                hym_W0.2.1 a u' (hu'.trans (Finset.le_sup (Finset.mem_univ a))))
                u (Nat.zero_le _)) w).mono fun _ h a ↦ h a (Finset.mem_univ a)
        have hgm_ev : ∀ᶠ v in 𝓝 vm, ∀ b : Fin X.s,
            0 < evalExpPoly le_rfl (X.g b) (Fin.append p (Fin.append (ψ v) v)) :=
          ((Finset.eventually_all Finset.univ).mpr fun b _ ↦
            (analyticAt_evalExpPoly_chart (X.g b) p hψ_an).continuousAt.eventually
              (isOpen_Ioi.mem_nhds (by simpa [hψ0] using hg_m b))).mono
            fun _ h b ↦ h b (Finset.mem_univ b)
        have hW0_ev : ∀ᶠ v in 𝓝 vm, Fin.append (ψ v) v ∈ W0 := by
          filter_upwards [hψ_h, hall_fwm, hgm_ev, hG_const, hall_DG] with v hh hfw hgv hG hDG
          exact ⟨hh, fun a u hu ↦ hfw a u (mem_wordsBetween_iff.mpr ⟨Nat.zero_le _, hu⟩),
            fun b ↦ (hgv b).le, hG,
            fun u hu1 hu2 ↦ hDG u (mem_wordsBetween_iff.mpr ⟨hu1, hu2⟩)⟩
        obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff.mp hW0_ev
        let vNext : Fin (r + 1) → ℝ := vm + (δ / 2) • Pi.single (0 : Fin (r + 1)) 1
        have hvNext_dist : dist vNext vm < δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith),
            Pi.norm_single, norm_one, mul_one]
          linarith
        have hvNext_W0 : Fin.append (ψ vNext) vNext ∈ W0 := hδball hvNext_dist
        have hle : coord0 (Fin.append (ψ vNext) vNext) ≤ coord0 ym := hym_max hvNext_W0
        have hgt : coord0 ym < coord0 (Fin.append (ψ vNext) vNext) := by
          simp only [coord0, Fin.append_right, vNext, Pi.add_apply, Pi.smul_apply,
            Pi.single_eq_same, smul_eq_mul, mul_one, vm, Function.comp_apply]
          linarith
        linarith
      obtain ⟨u0, hu0_ge, hu0_le, hu0_ne⟩ := hex_G
      let SlenG : Set ℕ := {n | 1 ≤ n ∧ ∃ u' : List (Fin (r + 1)), u'.length = n ∧
        evalExpPoly le_rfl (tangWord X.h u' Gpoly) (Fin.append p (Fin.append uStar vStar)) ≠ 0}
      have hSlenG_ne : SlenG.Nonempty := ⟨u0.length, hu0_ge, u0, rfl, hu0_ne⟩
      let nminG := Nat.find hSlenG_ne
      obtain ⟨hnminG_ge, uminG, huminG_len, huminG_ne⟩ := Nat.find_spec hSlenG_ne
      have hnminG_le : nminG ≤ K' :=
        (Nat.find_min' hSlenG_ne ⟨hu0_ge, u0, rfl, hu0_ne⟩).trans hu0_le
      cases huminG : uminG with
      | nil => simp [huminG] at huminG_len; omega
      | cons j w =>
        have hw_ne_nil : w ≠ [] := by
          intro hw0
          rw [huminG, hw0] at huminG_ne
          exact huminG_ne (hDG_zero j)
        have hw_ge1 : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne_nil
        have hw_lt : w.length < nminG := by dsimp only [nminG]; rw [← huminG_len, huminG]; simp
        have hw_zero : evalExpPoly le_rfl (tangWord X.h w Gpoly)
            (Fin.append p (Fin.append uStar vStar)) = 0 := by
          by_contra hne
          exact Nat.find_min hSlenG_ne hw_lt ⟨hw_ge1, w, rfl, hne⟩
        have hw_in : w ∈ wordsG := Finset.mem_toList.mpr
          (mem_wordsBetween_iff.mpr ⟨hw_ge1, by omega⟩)
        have hY_in : promoteGlobalRankPiece X j (tangWord X.h w Gpoly) ∈ L :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hw_in,
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
        exact Set.mem_iUnion₂.mpr ⟨_, hY_in,
          hlift_mem j (tangWord X.h w Gpoly) (Fin.append uStar vStar) hyStar_locus hw_zero
            (by simpa [huminG, tangWord_cons] using huminG_ne)⟩
  · intro p hp
    rcases Set.mem_iUnion₂.mp hp with ⟨Y, hYL, hpY⟩
    rcases List.mem_append.mp hYL with hF | hG
    · rcases List.mem_flatMap.mp hF with ⟨_, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨_, _, h2⟩
      rcases List.mem_map.mp h2 with ⟨j, _, rfl⟩
      exact proj_promoteGlobalRankPiece_subset X j _ hpY
    · rcases List.mem_flatMap.mp hG with ⟨_, _, h1⟩
      rcases List.mem_map.mp h1 with ⟨j, _, rfl⟩
      exact proj_promoteGlobalRankPiece_subset X j _ hpY

@[expose] public section

/-- **Global Coercive Rank Reduction**: every `GlobalRankPiece P k r` has projection equal to
the finite union of projections of 0-dimensional nonsingular pieces `GlobalRankPiece P (k + r) 0`.
-/
theorem exists_global_fullRank_of_rankPiece {P : ℕ} :
    ∀ (r k : ℕ) (X : GlobalRankPiece P k r),
      ∃ L : List (GlobalRankPiece P (k + r) 0), X.proj = ⋃ Y ∈ L, Y.proj
  | 0, k, X => ⟨[X], by ext p; simp⟩
  | r + 1, k, X => by
    obtain ⟨L1, hL1⟩ := exists_global_rank_step X
    choose L2 hL2 using fun Y : GlobalRankPiece P (k + 1) r ↦
      exists_global_fullRank_of_rankPiece r (k + 1) Y
    let eCast : Fin (P + (((k + 1) + r) + 0)) ≃ Fin (P + ((k + (r + 1)) + 0)) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let eFib : Fin (((k + 1) + r) + 0) ≃ Fin ((k + (r + 1)) + 0) :=
      (Fin.castOrderIso (by omega)).toEquiv
    have happ_cast : ∀ (p : Fin P → ℝ) (y : Fin ((k + (r + 1)) + 0) → ℝ),
        Fin.append p y ∘ eCast = Fin.append p (y ∘ eFib) := fun p y ↦ by
      ext idx
      refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) idx
      · have : eCast (Fin.castAdd _ i) = Fin.castAdd _ i := Fin.ext rfl
        rw [Function.comp_apply, this, Fin.append_left, Fin.append_left]
      · have : eCast (Fin.natAdd P t) = Fin.natAdd P (eFib t) :=
          Fin.ext (by simp [eCast, eFib])
        rw [Function.comp_apply, this, Fin.append_right, Fin.append_right]; rfl
    let castPiece (Z : GlobalRankPiece P ((k + 1) + r) 0) :
        GlobalRankPiece P (k + (r + 1)) 0 :=
      { q := Z.q
        s := Z.s
        h := fun i ↦ gRenameExpPoly eCast (Z.h (Fin.cast (by omega) i))
        f := fun a ↦ gRenameExpPoly eCast (Z.f a)
        g := fun b ↦ gRenameExpPoly eCast (Z.g b)
        U := gRenameExpPoly eCast Z.U
        hU := fun p y hh hf hg ↦ by
          have hbase := Z.hU p (y ∘ eFib)
            (fun i ↦ by
              have hi := hh (Fin.cast (by omega) i)
              simpa [evalExpPoly_gRenameExpPoly, happ_cast] using hi)
            (fun a ↦ by simpa [evalExpPoly_gRenameExpPoly, happ_cast] using hf a)
            (fun b ↦ by simpa [evalExpPoly_gRenameExpPoly, happ_cast] using hg b)
          rw [evalExpPoly_gRenameExpPoly, happ_cast]
          refine ⟨hbase.1, hbase.2.1, fun t ↦ ?_⟩
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
            hbase.2.2 (eFib.symm t) }
    have hcast_proj : ∀ Z : GlobalRankPiece P ((k + 1) + r) 0, (castPiece Z).proj = Z.proj := by
      intro Z
      have hdet_eq : uJacDet (castPiece Z).h = gRenameExpPoly eCast (uJacDet Z.h) := by
        rw [uJacDet_def, uJacDet_def]
        let M : Matrix (Fin ((k + 1) + r)) (Fin ((k + 1) + r))
            (ExpPoly (P + (((k + 1) + r) + 0))) :=
          fun i c ↦ partialExpPoly (uIdx P ((k + 1) + r) 0 c) (Z.h i)
        change Matrix.det _ = gRenameExpPoly eCast (Matrix.det M)
        rw [RingHom.map_det]
        let eFin : Fin (k + (r + 1)) ≃ Fin ((k + 1) + r) :=
          (Fin.castOrderIso (by omega)).toEquiv
        rw [← Matrix.det_reindex_self eFin.symm]
        congr 1; apply Matrix.ext; intro a b
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply]
        have hu : uIdx P (k + (r + 1)) 0 b = eCast (uIdx P ((k + 1) + r) 0 (eFin b)) := by
          ext; simp [uIdx_def, eCast, eFin]
        dsimp only [castPiece]
        rw [hu, partialExpPoly_gRenameExpPoly]
        rfl
      ext p
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨y ∘ eFib, fun i ↦ ?_, ?_, fun a ↦ ?_, fun b ↦ ?_⟩
        · have hi := hy.1 (Fin.cast (by omega) i)
          dsimp only [castPiece] at hi
          have hcast : Fin.cast (by omega : k + (r + 1) = (k + 1) + r)
              (Fin.cast (by omega : (k + 1) + r = k + (r + 1)) i) = i := Fin.ext rfl
          rw [evalExpPoly_gRenameExpPoly, happ_cast, hcast] at hi
          exact hi
        · simpa [hdet_eq, evalExpPoly_gRenameExpPoly, happ_cast] using hy.2.1
        · simpa [castPiece, evalExpPoly_gRenameExpPoly, happ_cast] using hy.2.2.1 a
        · simpa [castPiece, evalExpPoly_gRenameExpPoly, happ_cast] using hy.2.2.2 b
      · rintro ⟨y, hy⟩
        have hc : (y ∘ eFib.symm) ∘ eFib = y := by ext t; simp
        refine ⟨y ∘ eFib.symm, fun i ↦ ?_, ?_, fun a ↦ ?_, fun b ↦ ?_⟩
        · simpa [castPiece, evalExpPoly_gRenameExpPoly, happ_cast, hc] using
            hy.1 (Fin.cast (by omega) i)
        · simpa [hdet_eq, evalExpPoly_gRenameExpPoly, happ_cast, hc] using hy.2.1
        · simpa [castPiece, evalExpPoly_gRenameExpPoly, happ_cast, hc] using hy.2.2.1 a
        · simpa [castPiece, evalExpPoly_gRenameExpPoly, happ_cast, hc] using hy.2.2.2 b
    refine ⟨L1.flatMap fun Y ↦ (L2 Y).map castPiece, ?_⟩
    rw [hL1]
    ext p
    simp only [Set.mem_iUnion, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨Y, hY, hpY⟩
      rw [hL2 Y] at hpY
      rcases Set.mem_iUnion₂.mp hpY with ⟨Z, hZ, hpZ⟩
      exact ⟨castPiece Z, ⟨Y, hY, Z, hZ, rfl⟩, (hcast_proj Z).symm ▸ hpZ⟩
    · rintro ⟨_, ⟨Y, hY, Z, hZ, rfl⟩, hpZ⟩
      refine ⟨Y, hY, ?_⟩
      rw [hL2 Y]
      exact Set.mem_iUnion₂.mpr ⟨Z, hZ, (hcast_proj Z) ▸ hpZ⟩

end

end Real
