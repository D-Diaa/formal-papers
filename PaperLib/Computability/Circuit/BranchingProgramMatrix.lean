/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.Computability.Circuit.BranchingProgram
public import PaperLib.Computability.Complexity.AsymptoticNotation
public import PaperLib.LinearAlgebra.Matrix.InducedLpNorm
public import PaperLib.LinearAlgebra.Matrix.RectStochastic
public import PaperLib.LinearAlgebra.Matrix.RowSumNorm

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ROBP Transition Matrices, Hybrid Subadditivity, Norm Bounds, and Hitting Sets

This module develops rectangular row-stochastic transition matrices for deterministic read-once
branching programs (`PaperLib.Computability.ROBP`), induced $\ell^\infty$ (row-sum), $\ell^1$,
$\ell^2$, and Frobenius matrix norm comparisons, hybrid subadditivity under row-stochastic matrix
multiplication, length padding, and the conversion from $\varepsilon$-pseudorandom generators to
explicit hitting sets, all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.chainMatProd`: ordered product of a composable chain of matrices.
* `PaperLib.Computability.ROBP.stepMatrix`, `PaperLib.Computability.ROBP.evalSegment`,
  `PaperLib.Computability.ROBP.segmentMatrix`, `PaperLib.Computability.ROBP.wordMatrix`:
  single-layer, segment, and full-word rectangular permutation transition matrices of an ROBP.
* `PaperLib.Computability.ROBP.pmfMatrix`, `PaperLib.Computability.ROBP.genMatrix`,
  `PaperLib.Computability.ROBP.uniformMatrix`,
  `PaperLib.Computability.ROBP.expectSegmentMatrix`,
  `PaperLib.Computability.ROBP.uniformSegmentMatrix`: expectation transition matrices.
* `PaperLib.Computability.ROBP.padLength`: width-preserving length padding of an ROBP.
* `PaperLib.Computability.ROBP.Fools`,
  `PaperLib.Computability.IsROBPPseudorandomGenerator`,
  `PaperLib.Computability.IsROBPHittingSet`: fooling and hitting-set predicates.

## Main results

* `PaperLib.Computability.isRectRowStochastic_mul`,
  `PaperLib.Computability.isRectRowStochastic_finset_sum_smul`: closure under multiplication and
  convex combinations.
* `PaperLib.Computability.linftyRowNorm_mul_sub_mul_le`,
  `PaperLib.Computability.linftyRowNorm_chainMatProd_sub_le`: hybrid subadditivity under
  row-stochastic matrix multiplication.
* `PaperLib.Computability.linftyRowNorm_le_sqrt_card_mul_frobeniusNorm`,
  `PaperLib.Computability.l1OpNorm_le_sqrt_card_mul_frobeniusNorm`,
  `PaperLib.Computability.l2_opNorm_le_frobeniusNorm_rect`,
  `PaperLib.Computability.linftyRowNorm_le_sqrt_card_mul_l2_opNorm`,
  `PaperLib.Computability.l1OpNorm_le_sqrt_card_mul_l2_opNorm`,
  `PaperLib.Computability.frobeniusNorm_mul_le`: matrix norm comparisons.
* `PaperLib.Computability.ROBP.segmentMatrix_split`,
  `PaperLib.Computability.ROBP.expectSegmentMatrix_prod`,
  `PaperLib.Computability.ROBP.abs_expect_sub_le_linftyRowNorm`,
  `PaperLib.Computability.ROBP.abs_acceptProb_sub_le_linftyRowNorm`: expectation error bounds.
* `PaperLib.Computability.IsROBPPseudorandomGenerator.to_isROBPHittingSet`: conversion from
  $\varepsilon$-PRG to explicit hitting-set generator.

## References

* N. Nisan, *Pseudorandom generators for space-bounded computation*, Combinatorica **12** (1992),
  449–461, `doi:10.1007/BF01305237`.
* S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science **7**
  (2012), no. 1–3, 1–336, `doi:10.1561/0400000010`.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN `978-0-521-42426-4`.
-/

public section

namespace PaperLib.Computability

open Finset Matrix
open scoped BigOperators ENNReal Matrix

section StochasticClosureAndNorms

/-! ### 1. Rectangular Row-Stochastic Closure and `linftyRowNorm` API -/

/-- The product of two rectangular row-stochastic matrices is rectangular row-stochastic. -/
theorem isRectRowStochastic_mul {U V W R : Type*} [Fintype V] [Fintype W] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix U V R} {B : Matrix V W R}
    (hA : A.IsRectRowStochastic) (hB : B.IsRectRowStochastic) :
    (A * B).IsRectRowStochastic := by
  refine ⟨fun u w ↦ ?_, fun u ↦ ?_⟩
  · simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (hA.nonneg u v) (hB.nonneg v w)
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hB.rowSum, mul_one]
    exact hA.rowSum u

/-- Any convex combination of rectangular row-stochastic matrices is rectangular row-stochastic. -/
theorem isRectRowStochastic_finset_sum_smul {ι U V R : Type*} [Fintype V] [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] (s : Finset ι) (w : ι → R) (A : ι → Matrix U V R)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hA : ∀ i ∈ s, (A i).IsRectRowStochastic) :
    (∑ i ∈ s, w i • A i).IsRectRowStochastic := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nonneg i hi) ((hA i hi).nonneg u v)
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hrow : ∀ i ∈ s, w i * ∑ v : V, A i u v = w i := fun i hi ↦ by
      rw [(hA i hi).rowSum u, mul_one]
    rw [Finset.sum_congr rfl hrow, hw_sum]

/-- Uniform average over a nonempty finite type of rectangular row-stochastic matrices is
rectangular row-stochastic. -/
theorem isRectRowStochastic_uniform_avg {ι U V : Type*} [Fintype ι] [Nonempty ι] [Fintype V]
    (A : ι → Matrix U V ℝ) (hA : ∀ i, (A i).IsRectRowStochastic) :
    (((Fintype.card ι : ℝ)⁻¹) • ∑ i : ι, A i).IsRectRowStochastic := by
  rw [Finset.smul_sum]
  exact isRectRowStochastic_finset_sum_smul Finset.univ (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) A
    (fun _ _ ↦ by positivity)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)])
    (fun i _ ↦ hA i)

/-- `Matrix.linftyRowNorm` equals `Matrix.linftyOpNorm`. -/
theorem linftyRowNorm_eq_linftyOpNorm {U V : Type*} [Fintype U] [Fintype V]
    (A : Matrix U V ℝ) : A.linftyRowNorm = A.linftyOpNorm := by
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [Matrix.linftyRowNorm_def, Matrix.linftyOpNorm_def]
  · rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
    refine le_antisymm ?_ ?_
    · rw [Matrix.linftyRowNorm_le_iff]
      intro i
      exact Finset.le_sup' (fun r : U ↦ ∑ j : V, |A r j|) (Finset.mem_univ i)
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      exact Matrix.sum_abs_le_linftyRowNorm A i

/-- `Matrix.linftyRowNorm` equals the induced `ℓ^∞` operator norm `Matrix.lpOpNorm ⊤`. -/
theorem linftyRowNorm_eq_lpOpNorm_top {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (A : Matrix U V ℝ) : A.linftyRowNorm = Matrix.lpOpNorm ⊤ A := by
  rw [linftyRowNorm_eq_linftyOpNorm, Matrix.lpOpNorm_top_eq_linftyOpNorm]

/-- Triangle inequality for `Matrix.linftyRowNorm`. -/
theorem linftyRowNorm_add_le {U V : Type*} [Fintype U] [Fintype V] (A B : Matrix U V ℝ) :
    (A + B).linftyRowNorm ≤ A.linftyRowNorm + B.linftyRowNorm := by
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [Matrix.linftyRowNorm_def]
  · rw [Matrix.linftyRowNorm_le_iff]
    intro i
    calc
      ∑ j : V, |(A + B) i j| = ∑ j : V, |A i j + B i j| := rfl
      _ ≤ ∑ j : V, (|A i j| + |B i j|) := Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
      _ = (∑ j : V, |A i j|) + ∑ j : V, |B i j| := Finset.sum_add_distrib
      _ ≤ A.linftyRowNorm + B.linftyRowNorm :=
        add_le_add (Matrix.sum_abs_le_linftyRowNorm A i) (Matrix.sum_abs_le_linftyRowNorm B i)

/-- Negation invariance of `Matrix.linftyRowNorm`. -/
@[simp]
theorem linftyRowNorm_neg {U V : Type*} [Fintype U] [Fintype V] (A : Matrix U V ℝ) :
    (-A).linftyRowNorm = A.linftyRowNorm := by
  simpa using Matrix.linftyRowNorm_smul (-1 : ℝ) A

/-- Subadditivity of `Matrix.linftyRowNorm` under subtraction. -/
theorem linftyRowNorm_sub_le {U V : Type*} [Fintype U] [Fintype V] (A B : Matrix U V ℝ) :
    (A - B).linftyRowNorm ≤ A.linftyRowNorm + B.linftyRowNorm := by
  rw [sub_eq_add_neg]
  exact (linftyRowNorm_add_le A (-B)).trans_eq (by rw [linftyRowNorm_neg])

/-- Triangle inequality for finite sums in `Matrix.linftyRowNorm`. -/
theorem linftyRowNorm_sum_le {ι U V : Type*} [Fintype U] [Fintype V] (s : Finset ι)
    (A : ι → Matrix U V ℝ) :
    (∑ i ∈ s, A i).linftyRowNorm ≤ ∑ i ∈ s, (A i).linftyRowNorm := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      rcases isEmpty_or_nonempty U with hU | hU
      · simp [Matrix.linftyRowNorm_def]
      · rw [Matrix.linftyRowNorm_le_iff]
        intro u
        simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (linftyRowNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Submultiplicativity of `Matrix.linftyRowNorm` under rectangular matrix multiplication. -/
theorem linftyRowNorm_mul_le {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (A : Matrix U V ℝ) (B : Matrix V W ℝ) :
    (A * B).linftyRowNorm ≤ A.linftyRowNorm * B.linftyRowNorm := by
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [Matrix.linftyRowNorm_def]
  · rw [Matrix.linftyRowNorm_le_iff]
    intro u
    calc
      ∑ w : W, |(A * B) u w|
          = ∑ w : W, |∑ v : V, A u v * B v w| := rfl
      _ ≤ ∑ w : W, ∑ v : V, |A u v * B v w| :=
          Finset.sum_le_sum fun w _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v : V, ∑ w : W, |A u v| * |B v w| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ abs_mul _ _
      _ = ∑ v : V, |A u v| * ∑ w : W, |B v w| := by
          refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ v : V, |A u v| * B.linftyRowNorm := by
          refine Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (Matrix.sum_abs_le_linftyRowNorm B v) (abs_nonneg _)
      _ = (∑ v : V, |A u v|) * B.linftyRowNorm := (Finset.sum_mul _ _ _).symm
      _ ≤ A.linftyRowNorm * B.linftyRowNorm :=
          mul_le_mul_of_nonneg_right (Matrix.sum_abs_le_linftyRowNorm A u)
            (Matrix.linftyRowNorm_nonneg B)

/-- Every rectangular row-stochastic real matrix has `linftyRowNorm` at most `1`. -/
theorem isRectRowStochastic_linftyRowNorm_le_one {U V : Type*} [Fintype U] [Fintype V]
    {A : Matrix U V ℝ} (hA : A.IsRectRowStochastic) : A.linftyRowNorm ≤ 1 := by
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [Matrix.linftyRowNorm_def]
  · rw [Matrix.linftyRowNorm_le_iff]
    intro u
    have hsum : ∑ v : V, |A u v| = ∑ v : V, A u v :=
      Finset.sum_congr rfl fun v _ ↦ abs_of_nonneg (hA.nonneg u v)
    rw [hsum, hA.rowSum u]

/-- Every nonempty-row rectangular row-stochastic real matrix has `linftyRowNorm` equal to `1`. -/
theorem isRectRowStochastic_linftyRowNorm_eq_one {U V : Type*} [Fintype U] [Nonempty U]
    [Fintype V] {A : Matrix U V ℝ} (hA : A.IsRectRowStochastic) : A.linftyRowNorm = 1 := by
  refine le_antisymm (isRectRowStochastic_linftyRowNorm_le_one hA) ?_
  obtain ⟨u₀⟩ := ‹Nonempty U›
  calc
    (1 : ℝ) = ∑ v : V, A u₀ v := (hA.rowSum u₀).symm
    _ = ∑ v : V, |A u₀ v| := Finset.sum_congr rfl fun v _ ↦ (abs_of_nonneg (hA.nonneg u₀ v)).symm
    _ ≤ A.linftyRowNorm := Matrix.sum_abs_le_linftyRowNorm A u₀

/-- Entrywise sum of absolute values across rows bounds `linftyRowNorm` from above. -/
theorem linftyRowNorm_le_sum_sum_abs {U V : Type*} [Fintype U] [Fintype V]
    (A : Matrix U V ℝ) : A.linftyRowNorm ≤ ∑ u : U, ∑ v : V, |A u v| := by
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [Matrix.linftyRowNorm_def]
  · rw [Matrix.linftyRowNorm_le_iff]
    intro u
    have hnn : ∀ r ∈ (Finset.univ : Finset U), 0 ≤ ∑ v : V, |A r v| :=
      fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact Finset.single_le_sum hnn (Finset.mem_univ u)

end StochasticClosureAndNorms

section HybridSubadditivity

/-! ### 2. Hybrid Subadditivity Under Row-Stochastic Matrix Multiplication -/

/-- Two-factor hybrid subadditivity: for rectangular matrices with `A₁` and `B₂` row-stochastic,
`(A₁ * B₁ - A₂ * B₂).linftyRowNorm ≤ (A₁ - A₂).linftyRowNorm + (B₁ - B₂).linftyRowNorm`. -/
theorem linftyRowNorm_mul_sub_mul_le {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    {A₁ A₂ : Matrix U V ℝ} {B₁ B₂ : Matrix V W ℝ}
    (hA₁ : A₁.IsRectRowStochastic) (hB₂ : B₂.IsRectRowStochastic) :
    (A₁ * B₁ - A₂ * B₂).linftyRowNorm ≤
      (A₁ - A₂).linftyRowNorm + (B₁ - B₂).linftyRowNorm := by
  have hid : A₁ * B₁ - A₂ * B₂ = A₁ * (B₁ - B₂) + (A₁ - A₂) * B₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hid]
  calc
    (A₁ * (B₁ - B₂) + (A₁ - A₂) * B₂).linftyRowNorm
        ≤ (A₁ * (B₁ - B₂)).linftyRowNorm + ((A₁ - A₂) * B₂).linftyRowNorm :=
          linftyRowNorm_add_le _ _
    _ ≤ A₁.linftyRowNorm * (B₁ - B₂).linftyRowNorm +
          (A₁ - A₂).linftyRowNorm * B₂.linftyRowNorm :=
          add_le_add (linftyRowNorm_mul_le _ _) (linftyRowNorm_mul_le _ _)
    _ ≤ 1 * (B₁ - B₂).linftyRowNorm + (A₁ - A₂).linftyRowNorm * 1 :=
          add_le_add
            (mul_le_mul_of_nonneg_right (isRectRowStochastic_linftyRowNorm_le_one hA₁)
              (Matrix.linftyRowNorm_nonneg _))
            (mul_le_mul_of_nonneg_left (isRectRowStochastic_linftyRowNorm_le_one hB₂)
              (Matrix.linftyRowNorm_nonneg _))
    _ = (A₁ - A₂).linftyRowNorm + (B₁ - B₂).linftyRowNorm := by ring

/-- Ordered matrix product along a finite chain of composable layers `V 0, ..., V k`. -/
@[expose] noncomputable def chainMatProd :
    {k : ℕ} → {V : Fin (k + 1) → Type*} → [∀ t : Fin (k + 1), Fintype (V t)] →
    (∀ i : Fin k, Matrix (V i.castSucc) (V i.succ) ℝ) →
    Matrix (V 0) (V (Fin.last k)) ℝ
  | 0, V, _, _ =>
      let _ := Classical.decEq (V 0)
      (1 : Matrix (V 0) (V 0) ℝ)
  | k' + 1, V, _, M =>
      chainMatProd (k := k') (V := fun t ↦ V t.castSucc) (fun i ↦ M i.castSucc) * M (Fin.last k')

/-- Empty chain matrix product is the identity matrix. -/
@[simp, grind =]
theorem chainMatProd_zero {V : Fin 1 → Type*} [∀ t : Fin 1, Fintype (V t)]
    (M : ∀ i : Fin 0, Matrix (V i.castSucc) (V i.succ) ℝ) :
    chainMatProd M = (let _ := Classical.decEq (V 0); (1 : Matrix (V 0) (V 0) ℝ)) :=
  rfl

/-- Right-step recurrence for `chainMatProd`. -/
@[simp, grind =]
theorem chainMatProd_succ {k : ℕ} {V : Fin (k + 2) → Type*}
    [∀ t : Fin (k + 2), Fintype (V t)]
    (M : ∀ i : Fin (k + 1), Matrix (V i.castSucc) (V i.succ) ℝ) :
    chainMatProd M =
      chainMatProd (k := k) (V := fun t ↦ V t.castSucc) (fun i ↦ M i.castSucc) * M (Fin.last k) :=
  rfl

/-- Ordered chain product of rectangular row-stochastic matrices is rectangular row-stochastic. -/
theorem isRectRowStochastic_chainMatProd :
    ∀ {k : ℕ} {V : Fin (k + 1) → Type*} [∀ t : Fin (k + 1), Fintype (V t)]
      (M : ∀ i : Fin k, Matrix (V i.castSucc) (V i.succ) ℝ),
      (∀ i, (M i).IsRectRowStochastic) → (chainMatProd M).IsRectRowStochastic
  | 0, V, _, _, _ => by
    classical
    rw [chainMatProd_zero]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | k' + 1, V, hfin, M, hM => by
    rw [chainMatProd_succ]
    exact isRectRowStochastic_mul
      (isRectRowStochastic_chainMatProd (k := k') (V := fun t ↦ V t.castSucc)
        (fun i ↦ M i.castSucc) (fun i ↦ hM i.castSucc))
      (hM (Fin.last k'))

/-- **Hybrid subadditivity for chains**: the `linftyRowNorm` difference of two composable chains
of rectangular row-stochastic matrices is at most the sum of the layerwise differences. -/
theorem linftyRowNorm_chainMatProd_sub_le :
    ∀ {k : ℕ} {V : Fin (k + 1) → Type*} [∀ t : Fin (k + 1), Fintype (V t)]
      (A B : ∀ i : Fin k, Matrix (V i.castSucc) (V i.succ) ℝ),
      (∀ i, (A i).IsRectRowStochastic) → (∀ i, (B i).IsRectRowStochastic) →
      (chainMatProd A - chainMatProd B).linftyRowNorm ≤
        ∑ i : Fin k, (A i - B i).linftyRowNorm
  | 0, V, _, _, _, _, _ => by
    rw [chainMatProd_zero, chainMatProd_zero, sub_self, Fin.sum_univ_zero]
    rcases isEmpty_or_nonempty (V 0) with hV | hV
    · simp [Matrix.linftyRowNorm_def]
    · rw [Matrix.linftyRowNorm_le_iff]
      intro u
      simp
  | k' + 1, V, hfin, A, B, hA, hB => by
    rw [chainMatProd_succ, chainMatProd_succ, Fin.sum_univ_castSucc]
    have hA_pref : (chainMatProd (k := k') (V := fun t ↦ V t.castSucc)
        (fun i ↦ A i.castSucc)).IsRectRowStochastic :=
      isRectRowStochastic_chainMatProd (k := k') (V := fun t ↦ V t.castSucc)
        (fun i ↦ A i.castSucc) (fun i ↦ hA i.castSucc)
    refine (linftyRowNorm_mul_sub_mul_le hA_pref (hB (Fin.last k'))).trans ?_
    have hih := linftyRowNorm_chainMatProd_sub_le (k := k') (V := fun t ↦ V t.castSucc)
      (fun i ↦ A i.castSucc) (fun i ↦ B i.castSucc) (fun i ↦ hA i.castSucc) (fun i ↦ hB i.castSucc)
    exact add_le_add hih le_rfl

end HybridSubadditivity

section MatrixNormComparisons

/-! ### 3. Induced $\ell^\infty$, $\ell^1$, $\ell^2$, and Frobenius Norm Comparisons -/

open scoped Matrix.Norms.Frobenius

private lemma frobeniusNorm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
  norm_num

/-- The Euclidean operator norm of any rectangular real matrix is bounded by its Frobenius norm. -/
theorem l2_opNorm_le_frobeniusNorm_rect {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    Matrix.lpOpNorm 2 A ≤ ‖A‖ := by
  rw [Matrix.lpOpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp ?_
  rw [mul_pow, frobeniusNorm_sq_eq_sum]
  have hL : ‖Matrix.toPiLpCLM 2 A x‖ ^ 2 = ∑ i : m, (∑ j : n, A i j * x j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toPiLpCLM_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  have hx : ‖x‖ ^ 2 = ∑ j : n, x j ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hL, hx, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [Finset.sum_mul] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun j ↦ A i j) (fun j ↦ x j)

/-- Row-sum norm `linftyRowNorm` is bounded by `√|n| * ‖A‖_2`. -/
theorem linftyRowNorm_le_sqrt_card_mul_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    A.linftyRowNorm ≤ Real.sqrt (Fintype.card n : ℝ) * Matrix.lpOpNorm 2 A := by
  rcases isEmpty_or_nonempty m with hEmpty | hNe
  · simp only [Matrix.linftyRowNorm_def, Finset.univ_eq_empty, Finset.sup_empty]
    exact mul_nonneg (Real.sqrt_nonneg _) (Matrix.lpOpNorm_nonneg 2 A)
  · rw [Matrix.linftyRowNorm_le_iff]
    intro i
    let s : PiLp 2 (fun _ : n ↦ ℝ) := WithLp.toLp 2 (fun j ↦ if 0 ≤ A i j then (1 : ℝ) else -1)
    have hs_norm : ‖s‖ ≤ Real.sqrt (Fintype.card n : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        ∑ j : n, ‖s j‖ ^ 2 = ∑ _j : n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [s]
          split_ifs <;> norm_num
        _ ≤ (Fintype.card n : ℝ) := by simp
    have hrow : ∑ j : n, |A i j| = (Matrix.toPiLpCLM 2 A s) i := by
      simp only [Matrix.toPiLpCLM_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, s]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rw [abs_of_nonneg h, mul_one]
      · rw [abs_of_neg (not_le.mp h), mul_neg_one]
    calc
      ∑ j : n, |A i j| = (Matrix.toPiLpCLM 2 A s) i := hrow
      _ ≤ ‖(Matrix.toPiLpCLM 2 A s) i‖ := Real.le_norm_self _
      _ ≤ ‖Matrix.toPiLpCLM 2 A s‖ := PiLp.norm_apply_le _ i
      _ ≤ Matrix.lpOpNorm 2 A * ‖s‖ := (Matrix.toPiLpCLM 2 A).le_opNorm s
      _ ≤ Matrix.lpOpNorm 2 A * Real.sqrt (Fintype.card n : ℝ) :=
          mul_le_mul_of_nonneg_left hs_norm (Matrix.lpOpNorm_nonneg 2 A)
      _ = Real.sqrt (Fintype.card n : ℝ) * Matrix.lpOpNorm 2 A := mul_comm _ _

/-- Row-sum norm `linftyRowNorm` is bounded by `√|n| * ‖A‖_F`. -/
theorem linftyRowNorm_le_sqrt_card_mul_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    A.linftyRowNorm ≤ Real.sqrt (Fintype.card n : ℝ) * ‖A‖ := by
  classical
  exact (linftyRowNorm_le_sqrt_card_mul_l2_opNorm A).trans
    (mul_le_mul_of_nonneg_left (l2_opNorm_le_frobeniusNorm_rect A) (Real.sqrt_nonneg _))

/-- Induced `ℓ¹` column-sum norm is bounded by `√|m| * ‖A‖_2`. -/
theorem l1OpNorm_le_sqrt_card_mul_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    Matrix.l1OpNorm A ≤ Real.sqrt (Fintype.card m : ℝ) * Matrix.lpOpNorm 2 A := by
  classical
  have h1 : Matrix.l1OpNorm A = Aᵀ.linftyRowNorm := by
    rw [linftyRowNorm_eq_linftyOpNorm, Matrix.linftyOpNorm_transpose]
  have h2 : Matrix.lpOpNorm 2 Aᵀ = Matrix.lpOpNorm 2 A := by
    rw [Matrix.lpOpNorm_two_eq_l2OpNorm, Matrix.lpOpNorm_two_eq_l2OpNorm]
    let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := n) (𝕜 := ℝ)
    let _ := Matrix.instL2OpNormedAddCommGroup (m := n) (n := m) (𝕜 := ℝ)
    exact Matrix.l2_opNorm_conjTranspose (A : Matrix m n ℝ)
  rw [h1, ← h2]
  exact linftyRowNorm_le_sqrt_card_mul_l2_opNorm Aᵀ

/-- Induced `ℓ¹` column-sum norm is bounded by `√|m| * ‖A‖_F`. -/
theorem l1OpNorm_le_sqrt_card_mul_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    Matrix.l1OpNorm A ≤ Real.sqrt (Fintype.card m : ℝ) * ‖A‖ := by
  classical
  exact (l1OpNorm_le_sqrt_card_mul_l2_opNorm A).trans
    (mul_le_mul_of_nonneg_left (l2_opNorm_le_frobeniusNorm_rect A) (Real.sqrt_nonneg _))

/-- Frobenius norm is submultiplicative on rectangular real matrices. -/
theorem frobeniusNorm_mul_le {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    (A : Matrix m n ℝ) (B : Matrix n l ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobeniusNorm_sq_eq_sum, frobeniusNorm_sq_eq_sum, frobeniusNorm_sq_eq_sum]
  calc
    ∑ i : m, ∑ k : l, (A * B) i k ^ 2
        = ∑ i : m, ∑ k : l, (∑ j : n, A i j * B j k) ^ 2 := rfl
    _ ≤ ∑ i : m, ∑ k : l, (∑ j : n, A i j ^ 2) * ∑ j : n, B j k ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
          (fun j ↦ A i j) (fun j ↦ B j k)
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * ∑ k : l, ∑ j : n, B j k ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * ∑ j : n, ∑ k : l, B j k ^ 2 := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k j ↦ B j k ^ 2)]

end MatrixNormComparisons

section ROBPTransitionMatrices

/-! ### 4. ROBP Layer, Segment, and Expectation Transition Matrices -/

namespace ROBP

universe u v w

/-- Single-layer rectangular permutation matrix `M_P(i, a)` at layer `i : Fin n` on symbol
`a : Alph`. -/
@[expose] noncomputable def stepMatrix {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (i : Fin n) (a : Alph) :
    Matrix (P.V i.castSucc) (P.V i.succ) ℝ :=
  let _ := Classical.decEq (P.V i.succ)
  Matrix.rectPermMatrix ℝ (fun v ↦ P.step i v a)

/-- `ROBP.stepMatrix` is rectangular row-stochastic. -/
theorem isRectRowStochastic_stepMatrix {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (i : Fin n) (a : Alph) :
    (stepMatrix P i a).IsRectRowStochastic := by
  classical
  dsimp only [stepMatrix]
  exact Matrix.isRectRowStochastic_rectPermMatrix (R := ℝ) (fun v ↦ P.step i v a)

/-- Multiplying `stepMatrix P i a` on the right by `φ : P.V i.succ → ℝ` evaluates
`φ (P.step i v a)`. -/
@[simp]
theorem stepMatrix_mulVec {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (i : Fin n) (a : Alph) (φ : P.V i.succ → ℝ)
    (v : P.V i.castSucc) :
    (stepMatrix P i a *ᵥ φ) v = φ (P.step i v a) := by
  dsimp only [stepMatrix]
  simp

private def evalSegAux {n : ℕ} {Alph : Type u} {Z : Type v} (P : ROBP.{u, v, w} n Alph Z)
    (a : ℕ) : (d : ℕ) → (had : a + d ≤ n) → (Fin d → Alph) →
    P.V ⟨a, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a d) had)⟩ →
    P.V ⟨a + d, Nat.lt_succ_of_le had⟩
  | 0, _, _, v => v
  | d' + 1, had, x, v =>
      P.step ⟨a + d', had⟩
        (evalSegAux P a d' (Nat.le_of_succ_le had) (fun i ↦ x i.castSucc) v)
        (x (Fin.last d'))

private lemma heq_cast_eq {α β : Type w} (h : α = β) (x : α) : cast h x ≍ x := by
  subst h; rfl

private lemma step_congr_idx {n : ℕ} {Alph : Type u} {Z : Type v} (P : ROBP.{u, v, w} n Alph Z)
    {i j : Fin n} (hij : i = j) (v₁ : P.V i.castSucc) (v₂ : P.V j.castSucc)
    (hv : v₁ ≍ v₂) {a₁ a₂ : Alph} (ha : a₁ = a₂) :
    P.step i v₁ a₁ ≍ P.step j v₂ a₂ := by
  subst hij
  subst ha
  cases eq_of_heq hv
  rfl

private lemma evalSegAux_zero_start {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) :
    ∀ (d : ℕ) (hd : d ≤ n) (x : Fin d → Alph),
      evalSegAux P 0 d (by omega) x P.start ≍
        P.evalPrefix ⟨d, Nat.lt_succ_of_le hd⟩ x
  | 0, hd, x => by
      simp only [evalSegAux]
      have hx : ∀ (y : Fin (0 : Fin (n + 1)).val → Alph), P.start ≍ P.evalPrefix 0 y :=
        fun y ↦ heq_of_eq (P.evalPrefix_zero y).symm
      exact hx x
  | d' + 1, hd, x => by
      dsimp only [evalSegAux]
      have hih := evalSegAux_zero_start P d' (Nat.le_of_succ_le hd) (fun i ↦ x i.castSucc)
      refine (step_congr_idx P (Fin.ext (Nat.zero_add d')) _
        (P.evalPrefix (⟨d', hd⟩ : Fin n).castSucc (fun i ↦ x i.castSucc)) hih rfl).trans ?_
      change P.step ⟨d', hd⟩
          (P.evalPrefix ⟨d', Nat.lt_succ_of_le (Nat.le_of_succ_le hd)⟩ (fun i ↦ x i.castSucc))
          (x (Fin.last d')) ≍ P.evalPrefix ⟨d' + 1, Nat.lt_succ_of_le hd⟩ x
      rw [ROBP.evalPrefix_step_right]

private lemma evalSegAux_add {n : ℕ} {Alph : Type u} {Z : Type v} (P : ROBP.{u, v, w} n Alph Z)
    (a d₁ : ℕ) : ∀ (d₂ : ℕ) (had : a + (d₁ + d₂) ≤ n) (x : Fin (d₁ + d₂) → Alph)
      (v : P.V ⟨a, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a (d₁ + d₂)) had)⟩),
      evalSegAux P a (d₁ + d₂) had x v ≍
        evalSegAux P (a + d₁) d₂ (by omega) (fun i ↦ x ⟨d₁ + i.val, by omega⟩)
          (evalSegAux P a d₁ (by omega) (fun i ↦ x ⟨i.val, by omega⟩) v)
  | 0, had, x, v => by
      simp [evalSegAux]
  | d₂' + 1, had, x, v => by
      have hih := evalSegAux_add P a d₁ d₂' (Nat.le_of_succ_le had) (fun i ↦ x i.castSucc) v
      have hstep : evalSegAux P a (d₁ + (d₂' + 1)) had x v =
          P.step ⟨a + (d₁ + d₂'), had⟩
            (evalSegAux P a (d₁ + d₂') (Nat.le_of_succ_le had) (fun i ↦ x i.castSucc) v)
            (x (Fin.last (d₁ + d₂'))) := rfl
      rw [hstep]
      dsimp only [evalSegAux]
      refine step_congr_idx P (Fin.ext (add_assoc a d₁ d₂').symm) _ _ ?_ ?_
      · exact hih
      · exact congrArg x (Fin.ext (by simp))

private lemma evalSegAux_congr_len {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (a : ℕ) :
    ∀ {d₁ d₂ : ℕ}, d₁ = d₂ → (h₁ : a + d₁ ≤ n) → (h₂ : a + d₂ ≤ n) →
      (x₁ : Fin d₁ → Alph) → (x₂ : Fin d₂ → Alph) →
      (∀ (i : ℕ) (hi₁ : i < d₁) (hi₂ : i < d₂), x₁ ⟨i, hi₁⟩ = x₂ ⟨i, hi₂⟩) →
      (v : P.V ⟨a, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a d₁) h₁)⟩) →
      evalSegAux P a d₁ h₁ x₁ v ≍ evalSegAux P a d₂ h₂ x₂ v := by
  intro d₁ d₂ hd h₁ h₂ x₁ x₂ hx v
  subst hd
  have hx' : x₁ = x₂ := funext fun i ↦ hx i.val i.isLt i.isLt
  subst hx'
  rfl

private lemma evalSegAux_congr_start {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) {a₁ a₂ d : ℕ} (ha : a₁ = a₂)
    (h₁ : a₁ + d ≤ n) (h₂ : a₂ + d ≤ n) (x : Fin d → Alph)
    (v₁ : P.V ⟨a₁, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a₁ d) h₁)⟩)
    (v₂ : P.V ⟨a₂, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a₂ d) h₂)⟩)
    (hv : v₁ ≍ v₂) :
    evalSegAux P a₁ d h₁ x v₁ ≍ evalSegAux P a₂ d h₂ x v₂ := by
  subst ha
  cases eq_of_heq hv
  rfl

/-- Segment state transition map of `P` from layer `a` to layer `b` (`a ≤ b ≤ n`) on a segment
word `x : Fin (b - a) → Alph`. -/
def evalSegment {n : ℕ} {Alph : Type u} {Z : Type v} (P : ROBP.{u, v, w} n Alph Z)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) (x : Fin (b - a) → Alph)
    (v : P.V ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩) :
    P.V ⟨b, Nat.lt_succ_of_le hb⟩ :=
  cast (congrArg P.V
    (Fin.ext (Nat.add_sub_of_le hab) :
      (⟨a + (b - a), Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) =
        ⟨b, Nat.lt_succ_of_le hb⟩))
    (evalSegAux P a (b - a) (by omega) x v)

/-- Evaluating a zero-length segment is the identity. -/
@[simp, grind =]
theorem evalSegment_refl {n : ℕ} {Alph : Type u} {Z : Type v} (P : ROBP.{u, v, w} n Alph Z)
    (a : ℕ) (ha : a ≤ n) (x : Fin (a - a) → Alph) (v : P.V ⟨a, Nat.lt_succ_of_le ha⟩) :
    evalSegment P a a le_rfl ha x v = v := by
  dsimp only [evalSegment]
  refine eq_of_heq ((heq_cast_eq _ _).trans ?_)
  have h1 : evalSegAux P a (a - a) (by omega) x v ≍
      evalSegAux P a 0 (by omega) Fin.elim0 v :=
    evalSegAux_congr_len P a (Nat.sub_self a) _ _ x Fin.elim0
      (fun _ hi₁ _ ↦ absurd hi₁ (by omega)) v
  exact h1

/-- Splitting `evalSegment` at an intermediate layer `a ≤ m ≤ b`. -/
theorem evalSegment_split {n : ℕ} {Alph : Type u} {Z : Type v} (P : ROBP.{u, v, w} n Alph Z)
    {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) (hb : b ≤ n) (x : Fin (b - a) → Alph)
    (v : P.V ⟨a, Nat.lt_succ_of_le ((ham.trans hmb).trans hb)⟩) :
    evalSegment P a b (ham.trans hmb) hb x v =
      evalSegment P m b hmb hb (fun i ↦ x ⟨m - a + i.val, by omega⟩)
        (evalSegment P a m ham (hmb.trans hb) (fun i ↦ x ⟨i.val, by omega⟩) v) := by
  dsimp only [evalSegment]
  refine eq_of_heq ?_
  refine (heq_cast_eq _ _).trans ?_
  let x' : Fin ((m - a) + (b - m)) → Alph := fun i ↦ x ⟨i.val, by omega⟩
  have hlen : evalSegAux P a (b - a) (by omega) x v ≍
      evalSegAux P a ((m - a) + (b - m)) (by omega) x' v :=
    evalSegAux_congr_len P a (by omega) _ _ x x' (fun _ _ _ ↦ rfl) v
  refine hlen.trans ?_
  have hadd := evalSegAux_add P a (m - a) (b - m) (by omega) x' v
  refine hadd.trans ?_
  have hmid : evalSegAux P (a + (m - a)) (b - m) (by omega) (fun i ↦ x' ⟨m - a + i.val, by omega⟩)
        (evalSegAux P a (m - a) (by omega) (fun i ↦ x' ⟨i.val, by omega⟩) v) ≍
      evalSegAux P m (b - m) (by omega) (fun i ↦ x ⟨m - a + i.val, by omega⟩)
        (cast (congrArg P.V (Fin.ext (Nat.add_sub_of_le ham) :
          (⟨a + (m - a), Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) =
            ⟨m, Nat.lt_succ_of_le (hmb.trans hb)⟩))
          (evalSegAux P a (m - a) (by omega) (fun i ↦ x ⟨i.val, by omega⟩) v)) :=
    evalSegAux_congr_start P (Nat.add_sub_of_le ham) _ _ _ _ _ (heq_cast_eq _ _).symm
  exact hmid.trans (heq_cast_eq _ _).symm

/-- Congruence of `evalSegment` under word equality. -/
theorem evalSegment_congr {n : ℕ} {Alph : Type u} {Z : Type v} (P : ROBP.{u, v, w} n Alph Z)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) {x y : Fin (b - a) → Alph} (hxy : x = y)
    (v : P.V ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩) :
    evalSegment P a b hab hb x v = evalSegment P a b hab hb y v := by
  subst hxy; rfl

/-- Evaluating `P.evalSegment 0 k` starting from `P.start` equals `P.evalPrefix`. -/
theorem evalSegment_zero_start {n : ℕ} {Alph : Type u} {Z : Type v} (P : ROBP.{u, v, w} n Alph Z)
    (k : ℕ) (hk : k ≤ n) (x : Fin (k - 0) → Alph) :
    evalSegment P 0 k (Nat.zero_le k) hk x P.start =
      P.evalPrefix ⟨k, Nat.lt_succ_of_le hk⟩
        (fun i ↦ x ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.sub_zero k).symm⟩) := by
  dsimp only [evalSegment]
  refine eq_of_heq ?_
  refine (heq_cast_eq _ _).trans ?_
  have h1 : evalSegAux P 0 (k - 0) (by omega) x P.start ≍
      evalSegAux P 0 k (by omega)
        (fun i ↦ x ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.sub_zero k).symm⟩) P.start :=
    evalSegAux_congr_len P 0 (Nat.sub_zero k) _ _ _ _ (fun _ _ _ ↦ rfl) P.start
  exact h1.trans (evalSegAux_zero_start P k hk _)

/-- Segment transition matrix `M_P(a, b, x)` as a rectangular permutation matrix. -/
@[expose] noncomputable def segmentMatrix {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) (x : Fin (b - a) → Alph) :
    Matrix (P.V ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩) (P.V ⟨b, Nat.lt_succ_of_le hb⟩) ℝ :=
  let _ := Classical.decEq (P.V ⟨b, Nat.lt_succ_of_le hb⟩)
  Matrix.rectPermMatrix ℝ (evalSegment P a b hab hb x)

/-- Every segment transition matrix is rectangular row-stochastic. -/
theorem isRectRowStochastic_segmentMatrix {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n)
    (x : Fin (b - a) → Alph) :
    (segmentMatrix P a b hab hb x).IsRectRowStochastic := by
  classical
  dsimp only [segmentMatrix]
  exact Matrix.isRectRowStochastic_rectPermMatrix (R := ℝ) (evalSegment P a b hab hb x)

/-- Multiplicative splitting of `ROBP.segmentMatrix` at an intermediate layer `a ≤ m ≤ b`. -/
theorem segmentMatrix_split {n : ℕ} {Alph : Type u} {Z : Type v} (P : ROBP.{u, v, w} n Alph Z)
    {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) (hb : b ≤ n) (x : Fin (b - a) → Alph) :
    segmentMatrix P a b (ham.trans hmb) hb x =
      segmentMatrix P a m ham (hmb.trans hb) (fun i ↦ x ⟨i.val, by omega⟩) *
        segmentMatrix P m b hmb hb (fun i ↦ x ⟨m - a + i.val, by omega⟩) := by
  classical
  have hfun : evalSegment P a b (ham.trans hmb) hb x =
      (evalSegment P m b hmb hb (fun i ↦ x ⟨m - a + i.val, by omega⟩)) ∘
        (evalSegment P a m ham (hmb.trans hb) (fun i ↦ x ⟨i.val, by omega⟩)) := by
    funext v
    exact evalSegment_split P ham hmb hb x v
  dsimp only [segmentMatrix]
  rw [hfun]
  rw [Matrix.rectPermMatrix_comp]

/-- Length-1 segment matrix agrees with `ROBP.stepMatrix`. -/
theorem segmentMatrix_succ_eq_stepMatrix {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (a : ℕ) (ha : a + 1 ≤ n) (x : Fin (a + 1 - a) → Alph) :
    segmentMatrix P a (a + 1) (Nat.le_succ a) ha x =
      stepMatrix P ⟨a, ha⟩ (x ⟨0, by omega⟩) := by
  classical
  have hfun : evalSegment P a (a + 1) (Nat.le_succ a) ha x =
      fun v ↦ P.step ⟨a, ha⟩ v (x ⟨0, by omega⟩) := by
    funext v
    dsimp only [evalSegment]
    refine eq_of_heq ((heq_cast_eq _ _).trans ?_)
    let x1 : Fin 1 → Alph := fun _ ↦ x ⟨0, by omega⟩
    have h1 : evalSegAux P a (a + 1 - a) (by omega) x v ≍
        evalSegAux P a 1 (by omega) x1 v :=
      evalSegAux_congr_len P a (by omega) _ _ x x1
        (fun i _ _ ↦ by dsimp only [x1]; exact congrArg x (Fin.ext (by omega))) v
    refine h1.trans ?_
    simp [evalSegAux, x1]
  dsimp only [segmentMatrix, stepMatrix]
  rw [hfun]

/-- Full-word transition matrix `M_P(x) : Matrix (P.V 0) (P.V (Fin.last n)) ℝ`. -/
@[expose] noncomputable def wordMatrix {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (x : Fin n → Alph) :
    Matrix (P.V 0) (P.V (Fin.last n)) ℝ :=
  segmentMatrix P 0 n (Nat.zero_le n) le_rfl
    (fun i ↦ x ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.sub_zero n)⟩)

/-- Every full-word transition matrix is rectangular row-stochastic. -/
theorem isRectRowStochastic_wordMatrix {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (x : Fin n → Alph) :
    (wordMatrix P x).IsRectRowStochastic :=
  isRectRowStochastic_segmentMatrix P 0 n (Nat.zero_le n) le_rfl _

/-- Applying `wordMatrix P x` to `φ : P.V (Fin.last n) → ℝ` at `P.start` returns `φ (P.eval x)`. -/
@[simp]
theorem wordMatrix_mulVec {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (x : Fin n → Alph) (φ : P.V (Fin.last n) → ℝ) :
    (wordMatrix P x *ᵥ φ) P.start = φ (P.eval x) := by
  classical
  dsimp only [wordMatrix, segmentMatrix]
  have hmul := congrFun (Matrix.rectPermMatrix_mulVec (R := ℝ)
    (evalSegment P 0 n (Nat.zero_le n) le_rfl
      (fun i ↦ x ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.sub_zero n)⟩)) φ) P.start
  refine hmul.trans (congrArg φ ?_)
  rw [evalSegment_zero_start, ROBP.eval_eq_evalPrefix_last]
  rfl

/-- Expectation transition matrix `M_P(μ)` of a `PMF` over a finite alphabet. -/
@[expose] noncomputable def pmfMatrix {n : ℕ} {Alph : Type u} [Fintype Alph] {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (μ : PMF (Fin n → Alph)) :
    Matrix (P.V 0) (P.V (Fin.last n)) ℝ :=
  ∑ x : Fin n → Alph, (μ x).toReal • wordMatrix P x

/-- Segment expectation matrix under a finite seed generator `G : Seed → Fin (b - a) → Alph`. -/
@[expose] noncomputable def expectSegmentMatrix {n : ℕ} {Alph : Type u} {Z : Type v}
    {Seed : Type*} [Fintype Seed] (P : ROBP.{u, v, w} n Alph Z)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) (G : Seed → Fin (b - a) → Alph) :
    Matrix (P.V ⟨a, by omega⟩) (P.V ⟨b, by omega⟩) ℝ :=
  ((Fintype.card Seed : ℝ)⁻¹) • ∑ s : Seed, segmentMatrix P a b hab hb (G s)

/-- Uniform segment transition matrix `U_P(a, b)` over all words `Fin (b - a) → Alph`. -/
@[expose] noncomputable def uniformSegmentMatrix {n : ℕ} {Alph : Type u} [Fintype Alph]
    {Z : Type v} (P : ROBP.{u, v, w} n Alph Z) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    Matrix (P.V ⟨a, by omega⟩) (P.V ⟨b, by omega⟩) ℝ :=
  expectSegmentMatrix P a b hab hb id

/-- Full-word generator expectation matrix `M_P(G)`. -/
@[expose] noncomputable def genMatrix {n : ℕ} {Alph : Type u} {Z : Type v}
    {Seed : Type*} [Fintype Seed] (P : ROBP.{u, v, w} n Alph Z) (G : Seed → Fin n → Alph) :
    Matrix (P.V 0) (P.V (Fin.last n)) ℝ :=
  ((Fintype.card Seed : ℝ)⁻¹) • ∑ s : Seed, wordMatrix P (G s)

/-- Uniform full-word transition matrix `U_P`. -/
@[expose] noncomputable def uniformMatrix {n : ℕ} {Alph : Type u} [Fintype Alph] {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) : Matrix (P.V 0) (P.V (Fin.last n)) ℝ :=
  genMatrix P id

/-- `ROBP.pmfMatrix` is rectangular row-stochastic. -/
theorem isRectRowStochastic_pmfMatrix {n : ℕ} {Alph : Type u} [Fintype Alph]
    {Z : Type v} (P : ROBP.{u, v, w} n Alph Z) (μ : PMF (Fin n → Alph)) :
    (pmfMatrix P μ).IsRectRowStochastic := by
  refine isRectRowStochastic_finset_sum_smul Finset.univ (fun x ↦ (μ x).toReal)
    (fun x ↦ wordMatrix P x) (fun _ _ ↦ ENNReal.toReal_nonneg) ?_
    (fun x _ ↦ isRectRowStochastic_wordMatrix P x)
  have hsum : (∑ x : Fin n → Alph, μ x) = 1 := by
    simpa [tsum_fintype] using μ.tsum_coe
  have hne : ∀ x ∈ (Finset.univ : Finset (Fin n → Alph)), μ x ≠ ⊤ := fun x _ ↦ μ.apply_ne_top x
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-- `ROBP.expectSegmentMatrix` is rectangular row-stochastic when `Seed` is nonempty. -/
theorem isRectRowStochastic_expectSegmentMatrix {n : ℕ} {Alph : Type u} {Z : Type v}
    {Seed : Type*} [Fintype Seed] [Nonempty Seed] (P : ROBP.{u, v, w} n Alph Z)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) (G : Seed → Fin (b - a) → Alph) :
    (expectSegmentMatrix P a b hab hb G).IsRectRowStochastic :=
  isRectRowStochastic_uniform_avg _ (fun s ↦ isRectRowStochastic_segmentMatrix P a b hab hb (G s))

/-- `ROBP.genMatrix` is rectangular row-stochastic when `Seed` is nonempty. -/
theorem isRectRowStochastic_genMatrix {n : ℕ} {Alph : Type u} {Z : Type v}
    {Seed : Type*} [Fintype Seed] [Nonempty Seed] (P : ROBP.{u, v, w} n Alph Z)
    (G : Seed → Fin n → Alph) :
    (genMatrix P G).IsRectRowStochastic :=
  isRectRowStochastic_uniform_avg _ (fun s ↦ isRectRowStochastic_wordMatrix P (G s))

/-- `ROBP.uniformSegmentMatrix` is rectangular row-stochastic when `Alph` is nonempty. -/
theorem isRectRowStochastic_uniformSegmentMatrix {n : ℕ} {Alph : Type u} [Fintype Alph]
    [Nonempty Alph] {Z : Type v} (P : ROBP.{u, v, w} n Alph Z)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    (uniformSegmentMatrix P a b hab hb).IsRectRowStochastic :=
  isRectRowStochastic_expectSegmentMatrix P a b hab hb id

/-- `ROBP.uniformMatrix` is rectangular row-stochastic when `Alph` is nonempty. -/
theorem isRectRowStochastic_uniformMatrix {n : ℕ} {Alph : Type u} [Fintype Alph]
    [Nonempty Alph] {Z : Type v} (P : ROBP.{u, v, w} n Alph Z) :
    (uniformMatrix P).IsRectRowStochastic :=
  isRectRowStochastic_genMatrix P id

/-- Bridge between `genMatrix` and `pmfMatrix` of the pushforward uniform distribution. -/
theorem genMatrix_eq_pmfMatrix {n : ℕ} {Alph : Type u} [Fintype Alph] {Z : Type v}
    {Seed : Type*} [Fintype Seed] [Nonempty Seed] (P : ROBP.{u, v, w} n Alph Z)
    (G : Seed → Fin n → Alph) :
    genMatrix P G = pmfMatrix P ((Cslib.Probability.PMF.uniformOfFintype Seed).map G) := by
  classical
  dsimp only [pmfMatrix, genMatrix]
  have hsum : ∀ x : Fin n → Alph,
      (((Cslib.Probability.PMF.uniformOfFintype Seed).map G) x).toReal =
        ((Finset.univ.filter fun s : Seed ↦ G s = x).card : ℝ) * (Fintype.card Seed : ℝ)⁻¹ := by
    intro x
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun s _ ↦ by
      split_ifs <;> simp [Cslib.Probability.PMF.uniformOfFintype_apply])]
    trans ∑ s : Seed, if G s = x then (Fintype.card Seed : ℝ)⁻¹ else 0
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs
      · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
      · exact False.elim (‹G s ≠ x› ‹x = G s›.symm)
      · exact False.elim (‹x ≠ G s› ‹G s = x›.symm)
      · simp
    · rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]
  have hrhs : ∑ x : Fin n → Alph,
      (((Cslib.Probability.PMF.uniformOfFintype Seed).map G) x).toReal • wordMatrix P x =
      ∑ x : Fin n → Alph,
        (((Finset.univ.filter fun s : Seed ↦ G s = x).card : ℝ) *
          (Fintype.card Seed : ℝ)⁻¹) • wordMatrix P x :=
    Finset.sum_congr rfl fun x _ ↦ by rw [hsum x]
  rw [hrhs]
  calc
    (Fintype.card Seed : ℝ)⁻¹ • ∑ s : Seed, wordMatrix P (G s)
        = ∑ s : Seed, (Fintype.card Seed : ℝ)⁻¹ • wordMatrix P (G s) := Finset.smul_sum
    _ = ∑ x : Fin n → Alph, ∑ s ∈ Finset.univ.filter (fun s : Seed ↦ G s = x),
          (Fintype.card Seed : ℝ)⁻¹ • wordMatrix P (G s) := by
          rw [← Finset.sum_fiberwise (Finset.univ : Finset Seed) G]
    _ = ∑ x : Fin n → Alph,
          (((Finset.univ.filter fun s : Seed ↦ G s = x).card : ℝ) *
            (Fintype.card Seed : ℝ)⁻¹) • wordMatrix P x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hcongr : ∀ s ∈ Finset.univ.filter (fun s : Seed ↦ G s = x),
              (Fintype.card Seed : ℝ)⁻¹ • wordMatrix P (G s) =
                (Fintype.card Seed : ℝ)⁻¹ • wordMatrix P x := fun s hs ↦ by
            rw [(Finset.mem_filter.mp hs).right]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const]
          ext i j
          simp only [nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]
          ring

/-- Product-seed factorization of `ROBP.expectSegmentMatrix`. -/
theorem expectSegmentMatrix_prod {n : ℕ} {Alph : Type u} {Z : Type v}
    {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (P : ROBP.{u, v, w} n Alph Z) {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) (hb : b ≤ n)
    (G₁ : S₁ → Fin (m - a) → Alph) (G₂ : S₂ → Fin (b - m) → Alph) :
    expectSegmentMatrix P a b (ham.trans hmb) hb
        (fun p : S₁ × S₂ ↦ fun i : Fin (b - a) ↦
          if h : i.val < m - a then G₁ p.fst ⟨i.val, h⟩
          else G₂ p.snd ⟨i.val - (m - a), by omega⟩) =
      expectSegmentMatrix P a m ham (hmb.trans hb) G₁ *
        expectSegmentMatrix P m b hmb hb G₂ := by
  have hsplit : ∀ (s₁ : S₁) (s₂ : S₂),
      segmentMatrix P a b (ham.trans hmb) hb
          (fun i : Fin (b - a) ↦
            if h : i.val < m - a then G₁ s₁ ⟨i.val, h⟩
            else G₂ s₂ ⟨i.val - (m - a), by omega⟩) =
        segmentMatrix P a m ham (hmb.trans hb) (G₁ s₁) *
          segmentMatrix P m b hmb hb (G₂ s₂) := fun s₁ s₂ ↦ by
    rw [segmentMatrix_split P ham hmb hb]
    congr 1
    · congr 1; funext i; simp [i.isLt]
    · congr 1; funext i
      have hnot : ¬ (m - a + i.val < m - a) := by omega
      simp [hnot]
  simp only [expectSegmentMatrix]
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp_rw [hsplit, ← Matrix.mul_sum, ← Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Uniform segment transition matrices factor multiplicatively at any intermediate point. -/
theorem uniformSegmentMatrix_split {n : ℕ} {Alph : Type u} [Fintype Alph]
    {Z : Type v} (P : ROBP.{u, v, w} n Alph Z) {a m b : ℕ}
    (ham : a ≤ m) (hmb : m ≤ b) (hb : b ≤ n) :
    uniformSegmentMatrix P a b (ham.trans hmb) hb =
      uniformSegmentMatrix P a m ham (hmb.trans hb) *
        uniformSegmentMatrix P m b hmb hb := by
  let e : (Fin (b - a) → Alph) ≃ (Fin (m - a) → Alph) × (Fin (b - m) → Alph) :=
    { toFun := fun x ↦ (fun i ↦ x ⟨i.val, by omega⟩, fun i ↦ x ⟨m - a + i.val, by omega⟩)
      invFun := fun p i ↦
        if h : i.val < m - a then p.fst ⟨i.val, h⟩ else p.snd ⟨i.val - (m - a), by omega⟩
      left_inv := fun x ↦ by
        funext i
        have hi := i.isLt
        by_cases h : i.val < m - a
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp; omega)
      right_inv := fun p ↦ by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (m - a + i.val < m - a) := by omega
          simp [hnot] }
  have hcard : Fintype.card (Fin (b - a) → Alph) =
      Fintype.card ((Fin (m - a) → Alph) × (Fin (b - m) → Alph)) := Fintype.card_congr e
  have hsum : ∑ x : Fin (b - a) → Alph, segmentMatrix P a b (ham.trans hmb) hb x =
      ∑ p : (Fin (m - a) → Alph) × (Fin (b - m) → Alph),
        segmentMatrix P a b (ham.trans hmb) hb (e.symm p) :=
    Fintype.sum_equiv e _ (fun p ↦ segmentMatrix P a b (ham.trans hmb) hb (e.symm p))
      (fun x ↦ by simp)
  simpa [uniformSegmentMatrix, expectSegmentMatrix, hcard, hsum, e] using
    expectSegmentMatrix_prod P ham hmb hb (id : (Fin (m - a) → Alph) → Fin (m - a) → Alph)
      (id : (Fin (b - m) → Alph) → Fin (b - m) → Alph)

/-- Difference of real expectations under two `PMF`s is bounded by
`‖M_P(μ) - M_P(ν)‖_∞ * ‖f ∘ out‖`. -/
theorem abs_expect_sub_le_linftyRowNorm {n : ℕ} {Alph : Type u} [Fintype Alph] {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (μ ν : PMF (Fin n → Alph)) (f : Z → ℝ) :
    |∑ x : Fin n → Alph, (μ x).toReal * f (P.run x) -
        ∑ x : Fin n → Alph, (ν x).toReal * f (P.run x)| ≤
      (pmfMatrix P μ - pmfMatrix P ν).linftyRowNorm * ‖f ∘ P.output‖ := by
  have hμ : ∑ x : Fin n → Alph, (μ x).toReal * f (P.run x) =
      (pmfMatrix P μ *ᵥ (f ∘ P.output)) P.start := by
    simp only [pmfMatrix, Matrix.sum_mulVec, Matrix.smul_mulVec, ROBP.run_eq]
    simp
  have hν : ∑ x : Fin n → Alph, (ν x).toReal * f (P.run x) =
      (pmfMatrix P ν *ᵥ (f ∘ P.output)) P.start := by
    simp only [pmfMatrix, Matrix.sum_mulVec, Matrix.smul_mulVec, ROBP.run_eq]
    simp
  rw [hμ, hν, ← Pi.sub_apply, ← Matrix.sub_mulVec]
  calc
    |((pmfMatrix P μ - pmfMatrix P ν) *ᵥ (f ∘ P.output)) P.start|
        ≤ ‖(pmfMatrix P μ - pmfMatrix P ν) *ᵥ (f ∘ P.output)‖ :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm _ P.start)
    _ ≤ (pmfMatrix P μ - pmfMatrix P ν).linftyRowNorm * ‖f ∘ P.output‖ :=
          Matrix.linftyRowNorm_mulVec_le _ _

/-- Expectation-error bound for a generator `G : Seed → Fin n → Alph` against uniform on Boolean
ROBPs. -/
theorem abs_acceptProb_sub_le_linftyRowNorm {n : ℕ} {Alph : Type u} [Fintype Alph]
    {Seed : Type*} [Fintype Seed] (P : ROBP.{u, 0, w} n Alph Bool)
    (G : Seed → Fin n → Alph) :
    |(Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed, (if P.run (G s) then (1 : ℝ) else 0) -
        (Fintype.card (Fin n → Alph) : ℝ)⁻¹ *
          ∑ x : Fin n → Alph, (if P.run x then (1 : ℝ) else 0)| ≤
      (genMatrix P G - uniformMatrix P).linftyRowNorm := by
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hind_norm : ‖ind ∘ P.output‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro v
    dsimp [ind]
    split_ifs <;> norm_num
  have hG : (Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed, ind (P.run (G s)) =
      (genMatrix P G *ᵥ (ind ∘ P.output)) P.start := by
    simp only [genMatrix, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply,
      smul_eq_mul, ROBP.run_eq]
    simp
  have hU : (Fintype.card (Fin n → Alph) : ℝ)⁻¹ * ∑ x : Fin n → Alph, ind (P.run x) =
      (uniformMatrix P *ᵥ (ind ∘ P.output)) P.start := by
    simp only [uniformMatrix, genMatrix, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply,
      smul_eq_mul, ROBP.run_eq, id_eq]
    simp
  rw [show (fun s ↦ if P.run (G s) then (1 : ℝ) else 0) = fun s ↦ ind (P.run (G s)) from rfl]
  rw [show (fun x ↦ if P.run x then (1 : ℝ) else 0) = fun x ↦ ind (P.run x) from rfl]
  rw [hG, hU, ← Pi.sub_apply, ← Matrix.sub_mulVec]
  calc
    |((genMatrix P G - uniformMatrix P) *ᵥ (ind ∘ P.output)) P.start|
        ≤ ‖(genMatrix P G - uniformMatrix P) *ᵥ (ind ∘ P.output)‖ :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm _ P.start)
    _ ≤ (genMatrix P G - uniformMatrix P).linftyRowNorm * ‖ind ∘ P.output‖ :=
          Matrix.linftyRowNorm_mulVec_le _ _
    _ ≤ (genMatrix P G - uniformMatrix P).linftyRowNorm * 1 :=
          mul_le_mul_of_nonneg_left hind_norm (Matrix.linftyRowNorm_nonneg _)
    _ = (genMatrix P G - uniformMatrix P).linftyRowNorm := mul_one _

private def padLayerIdx (n N : ℕ) (t : Fin (N + 1)) : Fin (n + 1) :=
  ⟨min t.val n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private def padStart {n N : ℕ} {Alph : Type u} {Z : Type v} (P : ROBP.{u, v, w} n Alph Z) :
    P.V (padLayerIdx n N 0) :=
  cast (congrArg P.V (Fin.ext (Nat.zero_min n).symm : (0 : Fin (n + 1)) = padLayerIdx n N 0))
    P.start

private def padStep {n N : ℕ} {Alph : Type u} {Z : Type v} (P : ROBP.{u, v, w} n Alph Z)
    (i : Fin N) (v : P.V (padLayerIdx n N i.castSucc)) (a : Alph) :
    P.V (padLayerIdx n N i.succ) :=
  if h : i.val < n then
    cast (congrArg P.V (Fin.ext (by simp only [padLayerIdx, Fin.val_succ]; omega)))
      (P.step ⟨i.val, h⟩
        (cast (congrArg P.V (Fin.ext (by simp only [padLayerIdx, Fin.val_castSucc]; omega))) v) a)
  else
    cast
      (congrArg P.V (Fin.ext (by simp only [padLayerIdx, Fin.val_castSucc, Fin.val_succ]; omega)))
      v

/-- Pad a length-`n` ROBP `P` to length `N ≥ n` by adjoining copies of `P.V (Fin.last n)` with
identity transitions. Preserves outputs and does not increase width. -/
noncomputable def padLength {n N : ℕ} (hN : n ≤ N) {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) : ROBP.{u, v, w} N Alph Z :=
  ROBP.ofLayeredSystem (fun t : Fin (N + 1) ↦ P.V (padLayerIdx n N t)) (padStart P)
    (padStep P)
    (fun v ↦ P.output (cast (congrArg P.V (Fin.ext (by
      simp only [padLayerIdx, Fin.val_last, min_eq_right hN]))) v))

private lemma evalPrefix_congr_idx {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) {t₁ t₂ : Fin (n + 1)} (ht : t₁ = t₂)
    (x₁ : Fin t₁.val → Alph) (x₂ : Fin t₂.val → Alph)
    (hx : ∀ (i : ℕ) (hi₁ : i < t₁.val) (hi₂ : i < t₂.val), x₁ ⟨i, hi₁⟩ = x₂ ⟨i, hi₂⟩) :
    P.evalPrefix t₁ x₁ ≍ P.evalPrefix t₂ x₂ := by
  subst ht
  have hx' : x₁ = x₂ := funext fun i ↦ hx i.val i.isLt i.isLt
  subst hx'
  rfl

private lemma padLength_evalAux {n N : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) :
    ∀ (k : ℕ) (hk : k ≤ N) (x : Fin k → Alph),
      robpEvalPrefixAux (V := fun t : Fin (N + 1) ↦ P.V (padLayerIdx n N t)) (padStart P)
          (padStep P) k hk x ≍
        P.evalPrefix ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
          (fun i ↦ x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)⟩)
  | 0, hk, x => by
      have hz : (⟨min 0 n, Nat.lt_succ_of_le (Nat.min_le_right 0 n)⟩ : Fin (n + 1)) = 0 :=
        Fin.ext (Nat.zero_min n)
      have h0 : robpEvalPrefixAux (V := fun t : Fin (N + 1) ↦ P.V (padLayerIdx n N t))
          (padStart P) (padStep P) 0 hk x = padStart P := rfl
      rw [h0]
      refine (heq_cast_eq _ _).trans ?_
      have hr : P.evalPrefix ⟨min 0 n, Nat.lt_succ_of_le (Nat.min_le_right 0 n)⟩
          (fun i ↦ x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left 0 n)⟩) ≍ P.start := by
        refine (evalPrefix_congr_idx P hz _ Fin.elim0
          (fun _ hi₁ _ ↦ absurd hi₁ (by simp))).trans ?_
        exact heq_of_eq (P.evalPrefix_zero _)
      exact hr.symm
  | k' + 1, hk, x => by
      have hsucc : robpEvalPrefixAux (V := fun t : Fin (N + 1) ↦ P.V (padLayerIdx n N t))
          (padStart P) (padStep P) (k' + 1) hk x =
          padStep P ⟨k', hk⟩
            (robpEvalPrefixAux (V := fun t : Fin (N + 1) ↦ P.V (padLayerIdx n N t))
              (padStart P) (padStep P) k' (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc))
            (x (Fin.last k')) := rfl
      rw [hsucc]
      have hih := padLength_evalAux P k' (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc)
      dsimp only [padStep]
      by_cases hlt : k' < n
      · simp only [hlt, ↓reduceDIte]
        refine (heq_cast_eq _ _).trans ?_
        have hprev_eq : (⟨min k' n, Nat.lt_succ_of_le (Nat.min_le_right k' n)⟩ :
            Fin (n + 1)) = (⟨k', hlt⟩ : Fin n).castSucc :=
          Fin.ext (Nat.min_eq_left hlt.le)
        have hv :
            cast (congrArg P.V (Fin.ext (by simp only [padLayerIdx, Fin.val_castSucc]; omega)))
            (robpEvalPrefixAux (V := fun t : Fin (N + 1) ↦ P.V (padLayerIdx n N t)) (padStart P)
              (padStep P) k' (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc)) =
            cast (congrArg P.V hprev_eq)
              (P.evalPrefix ⟨min k' n, Nat.lt_succ_of_le (Nat.min_le_right k' n)⟩
                (fun i ↦ x ⟨i.val, by have hi := i.isLt; dsimp at hi; omega⟩)) :=
          eq_of_heq (((heq_cast_eq _ _).trans hih).trans (heq_cast_eq _ _).symm)
        rw [hv]
        refine HEq.symm ?_
        have hidx1 : (⟨min (k' + 1) n, Nat.lt_succ_of_le (Nat.min_le_right (k' + 1) n)⟩ :
            Fin (n + 1)) = ⟨k' + 1, Nat.succ_lt_succ hlt⟩ :=
          Fin.ext (Nat.min_eq_left hlt)
        have hrhs : P.evalPrefix
            ⟨min (k' + 1) n, Nat.lt_succ_of_le (Nat.min_le_right (k' + 1) n)⟩
            (fun i ↦ x ⟨i.val, by have hi := i.isLt; dsimp at hi; omega⟩) ≍
            P.evalPrefix ⟨k' + 1, Nat.succ_lt_succ hlt⟩
              (fun i ↦ x ⟨i.val, by have hi := i.isLt; dsimp at hi; omega⟩) :=
          evalPrefix_congr_idx P hidx1 _ _ (fun _ _ _ ↦ rfl)
        have hstep_rhs : P.evalPrefix ⟨k' + 1, Nat.succ_lt_succ hlt⟩
            (fun i ↦ x ⟨i.val, by have hi := i.isLt; dsimp at hi; omega⟩) =
            P.step ⟨k', hlt⟩
              (P.evalPrefix ⟨k', Nat.lt_succ_of_lt hlt⟩
                (fun i ↦ x ⟨i.val, by have hi := i.isLt; dsimp at hi; omega⟩))
              (x ⟨k', by omega⟩) := by
          rw [ROBP.evalPrefix_step_right]
          rfl
        refine hrhs.trans (Eq.heq hstep_rhs |>.trans ?_)
        refine step_congr_idx P rfl _ _ ?_ rfl
        refine (evalPrefix_congr_idx P hprev_eq.symm
          (fun i ↦ x ⟨i.val, by have hi := i.isLt; dsimp at hi; omega⟩)
          (fun i ↦ x ⟨i.val, by have hi := i.isLt; dsimp at hi; omega⟩)
          (fun _ _ _ ↦ rfl)).trans ?_
        exact (heq_cast_eq _ _).symm
      · simp only [hlt, ↓reduceDIte]
        refine (heq_cast_eq _ _).trans (hih.trans ?_)
        have hidx_eq : (⟨min k' n, Nat.lt_succ_of_le (Nat.min_le_right k' n)⟩ : Fin (n + 1)) =
            ⟨min (k' + 1) n, Nat.lt_succ_of_le (Nat.min_le_right (k' + 1) n)⟩ :=
          Fin.ext (by dsimp; omega)
        exact evalPrefix_congr_idx P hidx_eq _ _ (fun _ _ _ ↦ rfl)

/-- Running `P.padLength hN` on `x : Fin N → Alph` agrees with `P.run` on the prefix of `x`. -/
@[simp, grind =]
theorem padLength_run {n N : ℕ} (hN : n ≤ N) {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (x : Fin N → Alph) :
    (P.padLength hN).run x = P.run (fun i : Fin n ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hN⟩) := by
  dsimp only [padLength]
  rw [ROBP.ofLayeredSystem_run, ROBP.run_eq, ROBP.eval_eq_evalPrefix_last]
  congr 1
  refine eq_of_heq ((heq_cast_eq _ _).trans ?_)
  refine (padLength_evalAux P N le_rfl x).trans ?_
  have hmn : (⟨min N n, Nat.lt_succ_of_le (Nat.min_le_right N n)⟩ : Fin (n + 1)) = Fin.last n :=
    Fin.ext (Nat.min_eq_right hN)
  exact evalPrefix_congr_idx P hmn _ _ (fun _ _ _ ↦ rfl)

/-- Padding length preserves the width upper bound `≤ P.width`. -/
theorem padLength_width_le {n N : ℕ} (hN : n ≤ N) {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) :
    (P.padLength hN).width ≤ P.width := by
  refine (ROBP.ofLayeredSystem_width_le _ _ _ _).trans ?_
  refine Finset.sup_le fun t _ ↦ ?_
  exact P.card_layer_le_width _

end ROBP

end ROBPTransitionMatrices

section FoolingAndHittingSets

universe u v

/-! ### 5. PRG Fooling, Hitting-Set Conversion, and Asymptotic Log Helpers -/

/-- A seed generator `G : Seed → Fin n → Alph` `ε`-fools a Boolean ROBP `P` if its acceptance
probability is within `ε` of the uniform acceptance probability. -/
@[expose] def ROBP.Fools {n : ℕ} {Alph : Type u} [Fintype Alph] {Seed : Type*} [Fintype Seed]
    (G : Seed → Fin n → Alph) (ε : ℝ) (P : ROBP.{u, 0, 0} n Alph Bool) : Prop :=
  |(Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed, (if P.run (G s) then (1 : ℝ) else 0) -
      (Fintype.card (Fin n → Alph) : ℝ)⁻¹ *
        ∑ x : Fin n → Alph, (if P.run x then (1 : ℝ) else 0)| ≤ ε

/-- Definitional unfolding of `ROBP.Fools`. -/
theorem ROBP.fools_def {n : ℕ} {Alph : Type u} [Fintype Alph] {Seed : Type*} [Fintype Seed]
    (G : Seed → Fin n → Alph) (ε : ℝ) (P : ROBP.{u, 0, 0} n Alph Bool) :
    ROBP.Fools G ε P =
      (|(Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed, (if P.run (G s) then (1 : ℝ) else 0) -
        (Fintype.card (Fin n → Alph) : ℝ)⁻¹ *
          ∑ x : Fin n → Alph, (if P.run x then (1 : ℝ) else 0)| ≤ ε) :=
  rfl

/-- Bridge between `ROBP.Fools` and `Cslib.BitString.Fools` over the Boolean alphabet `Bool`. -/
theorem ROBP.fools_iff_cslib_fools {n : ℕ} {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (G : Seed → Fin n → Bool) (ε : ℝ) (P : ROBP.{0, 0, 0} n Bool Bool) :
    ROBP.Fools G ε P ↔
      Cslib.BitString.Fools ((Cslib.Probability.PMF.uniformOfFintype Seed).map G) ε
        (fun x ↦ if P.run x then 1 else 0) := by
  dsimp only [ROBP.Fools, Cslib.BitString.Fools]
  have h1 : ∑ x : Fin n → Bool,
      (((Cslib.Probability.PMF.uniformOfFintype Seed).map G) x).toReal *
        (if P.run x then (1 : ℝ) else 0) =
      (Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed, (if P.run (G s) then (1 : ℝ) else 0) := by
    have hcoeff : ∀ x : Fin n → Bool,
        (((Cslib.Probability.PMF.uniformOfFintype Seed).map G) x).toReal =
          ((Finset.univ.filter fun s : Seed ↦ G s = x).card : ℝ) *
            (Fintype.card Seed : ℝ)⁻¹ := fun x ↦ by
      classical
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun s _ ↦ by
        split_ifs <;> simp [Cslib.Probability.PMF.uniformOfFintype_apply])]
      trans ∑ s : Seed, if G s = x then (Fintype.card Seed : ℝ)⁻¹ else 0
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs
        · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
        · exact False.elim (‹G s ≠ x› ‹x = G s›.symm)
        · exact False.elim (‹x ≠ G s› ‹G s = x›.symm)
        · simp
      · rw [← Finset.sum_filter]
        simp [nsmul_eq_mul]
    have hlhs : ∑ x : Fin n → Bool,
        (((Cslib.Probability.PMF.uniformOfFintype Seed).map G) x).toReal *
          (if P.run x then (1 : ℝ) else 0) =
        ∑ x : Fin n → Bool,
          ((Finset.univ.filter fun s : Seed ↦ G s = x).card : ℝ) *
            (Fintype.card Seed : ℝ)⁻¹ * (if P.run x then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hcoeff x]
    rw [hlhs]
    calc
      ∑ x : Fin n → Bool,
          ((Finset.univ.filter fun s : Seed ↦ G s = x).card : ℝ) *
            (Fintype.card Seed : ℝ)⁻¹ * (if P.run x then (1 : ℝ) else 0)
          = (Fintype.card Seed : ℝ)⁻¹ * ∑ x : Fin n → Bool,
              ((Finset.univ.filter fun s : Seed ↦ G s = x).card : ℝ) *
                (if P.run x then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed, (if P.run (G s) then (1 : ℝ) else 0) := by
          congr 1
          rw [← Finset.sum_fiberwise (Finset.univ : Finset Seed) G]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hcongr : ∀ s ∈ Finset.univ.filter (fun s : Seed ↦ G s = x),
              (if P.run (G s) then (1 : ℝ) else 0) = (if P.run x then (1 : ℝ) else 0) :=
            fun s hs ↦ by rw [(Finset.mem_filter.mp hs).right]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have h2 : (𝔼 x : Fin n → Bool, (if P.run x then (1 : ℝ) else 0)) =
      (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
        ∑ x : Fin n → Bool, (if P.run x then (1 : ℝ) else 0) := by
    simp [Finset.expect_univ, NNRat.smul_def]
  rw [h1, h2]

/-- A generator `G : Seed → Fin n → Alph` is an `ε`-PRG for length-`n`, width-`w` ROBPs if it
`ε`-fools every Boolean ROBP of length `n` and width at most `w` (across arbitrary state universes
via `ROBP.reindex`). -/
@[expose] def IsROBPPseudorandomGenerator {n : ℕ} {Alph : Type u} [Fintype Alph] {Seed : Type*}
    [Fintype Seed] (G : Seed → Fin n → Alph) (w : ℕ) (ε : ℝ) : Prop :=
  ∀ P : ROBP.{u, 0, 0} n Alph Bool, P.width ≤ w → ROBP.Fools G ε P

/-- Lifting `IsROBPPseudorandomGenerator` to an ROBP in an arbitrary state universe `Type v`. -/
theorem IsROBPPseudorandomGenerator.fools_any_universe {n : ℕ} {Alph : Type u} [Fintype Alph]
    {Seed : Type*} [Fintype Seed] {G : Seed → Fin n → Alph} {w : ℕ} {ε : ℝ}
    (hG : IsROBPPseudorandomGenerator G w ε) {P : ROBP.{u, 0, v} n Alph Bool}
    (hP : P.width ≤ w) :
    |(Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed, (if P.run (G s) then (1 : ℝ) else 0) -
        (Fintype.card (Fin n → Alph) : ℝ)⁻¹ *
          ∑ x : Fin n → Alph, (if P.run x then (1 : ℝ) else 0)| ≤ ε := by
  have hre := hG P.reindex (by simpa [ROBP.reindex_width] using hP)
  simpa [ROBP.Fools, ROBP.reindex_run] using hre

/-- A finite set `H : Finset (Fin n → Alph)` is a `δ`-hitting set for length-`n`, width-`w`
Boolean ROBPs if every such ROBP with uniform acceptance probability at least `δ` accepts some
element of `H`. -/
@[expose] def IsROBPHittingSet {n : ℕ} {Alph : Type u} [Fintype Alph]
    (H : Finset (Fin n → Alph)) (w : ℕ) (δ : ℝ) : Prop :=
  ∀ P : ROBP.{u, 0, 0} n Alph Bool, P.width ≤ w →
    δ ≤ (Fintype.card (Fin n → Alph) : ℝ)⁻¹ *
      ∑ x : Fin n → Alph, (if P.run x then (1 : ℝ) else 0) →
    ∃ x ∈ H, P.run x = true

/-- **PRG-to-hitting-set conversion**: if `G : Seed → Fin n → Alph` is an `ε`-PRG for length-`n`,
width-`w` ROBPs with `ε < δ`, then `Finset.univ.image G` is a `δ`-hitting set of size at most
`Fintype.card Seed`. -/
theorem IsROBPPseudorandomGenerator.to_isROBPHittingSet {n : ℕ} {Alph : Type u} [Fintype Alph]
    [DecidableEq Alph] {Seed : Type*} [Fintype Seed] [Nonempty Seed] {G : Seed → Fin n → Alph}
    {w : ℕ} {ε δ : ℝ} (hG : IsROBPPseudorandomGenerator G w ε) (hεδ : ε < δ) :
    IsROBPHittingSet (Finset.univ.image G) w δ ∧
      (Finset.univ.image G).card ≤ Fintype.card Seed := by
  refine ⟨fun P hPw hacc ↦ ?_, Finset.card_image_le.trans (le_of_eq Finset.card_univ)⟩
  have hfools := hG P hPw
  rw [ROBP.Fools, abs_sub_le_iff] at hfools
  have hpos : 0 < (Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed, (if P.run (G s) then (1 : ℝ) else 0) :=
    lt_of_lt_of_le (sub_pos.mpr hεδ) (by linarith [hfools.right])
  have hsum_pos : ∑ _s : Seed, (0 : ℝ) < ∑ s : Seed, (if P.run (G s) then (1 : ℝ) else 0) := by
    rw [Finset.sum_const_zero]
    have hinv_pos : (0 : ℝ) < (Fintype.card Seed : ℝ)⁻¹ := by positivity
    exact (mul_pos_iff_of_pos_left hinv_pos).mp hpos
  obtain ⟨s, _, hs⟩ := Finset.exists_lt_of_sum_lt hsum_pos
  refine ⟨G s, Finset.mem_image_of_mem G (Finset.mem_univ s), ?_⟩
  by_contra hfalse
  simp [hfalse] at hs

/-- Logarithmic upper bound: `Nat.clog 2 m ≤ Real.logb 2 m + 1` for all `m ≥ 1`. -/
theorem nat_clog_two_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · norm_num
  · have hne0 : Nat.clog 2 m ≠ 0 := by
      intro hc
      have hle := Nat.le_pow_clog (b := 2) (by norm_num) m
      rw [hc] at hle
      simp only [pow_zero] at hle
      omega
    have hpos : 1 ≤ Nat.clog 2 m := Nat.one_le_iff_ne_zero.mpr hne0
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra! hle
      have hclog := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num)).mpr hle
      omega
    have hltR : (2 : ℝ) ^ ((Nat.clog 2 m - 1 : ℕ) : ℝ) < (m : ℝ) := by
      exact_mod_cast hlt
    have hlog := (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr hltR
    rw [Nat.cast_sub hpos, Nat.cast_one] at hlog
    linarith

/-- Polylogarithmic asymptotic helper: if `f n ≤ C * (Real.logb 2 (n + 2)) ^ 2 + D` eventually,
then `f =O[atTop] (fun n => (Real.log n) ^ 2)`. -/
theorem isBigO_log_sq_of_le_logb_sq {f : ℕ → ℝ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ f n ∧ f n ≤ C * Real.logb 2 (n + 2 : ℝ) ^ 2 + D) :
    Computability.IsBigO f (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2) := by
  rw [Computability.isBigO_iff, Asymptotics.isBigO_iff]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(4 * C + D) / (Real.log 2) ^ 2 + 1, ?_⟩
  filter_upwards [hf, Filter.eventually_ge_atTop (4 : ℕ)] with n ⟨hfn0, hfn⟩ hn4
  have hn_pos : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by linarith)
  have hn2_le : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlog_n2 : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
    calc
      Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) hn2_le
      _ = 2 * Real.log (n : ℝ) := Real.log_pow (n : ℝ) 2
  have hlogb_le : Real.logb 2 ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right hlog_n2 hlog2_pos.le
  have hlogb_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hsq : Real.logb 2 ((n : ℝ) + 2) ^ 2 ≤ 4 * Real.log (n : ℝ) ^ 2 / (Real.log 2) ^ 2 := by
    calc
      Real.logb 2 ((n : ℝ) + 2) ^ 2 ≤ (2 * Real.log (n : ℝ) / Real.log 2) ^ 2 :=
        pow_le_pow_left₀ hlogb_nonneg hlogb_le 2
      _ = 4 * Real.log (n : ℝ) ^ 2 / (Real.log 2) ^ 2 := by ring
  have h1_le : 1 ≤ Real.log (n : ℝ) ^ 2 / (Real.log 2) ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hlog2_pos)]
    exact pow_le_pow_left₀ hlog2_pos.le hlogn_ge 2
  rw [Real.norm_of_nonneg hfn0, Real.norm_of_nonneg (sq_nonneg _)]
  calc
    f n ≤ C * Real.logb 2 ((n : ℝ) + 2) ^ 2 + D := hfn
    _ ≤ C * (4 * Real.log (n : ℝ) ^ 2 / (Real.log 2) ^ 2) +
          D * (Real.log (n : ℝ) ^ 2 / (Real.log 2) ^ 2) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hsq hC) ?_
        simpa using mul_le_mul_of_nonneg_left h1_le hD
    _ = ((4 * C + D) / (Real.log 2) ^ 2) * Real.log (n : ℝ) ^ 2 := by ring
    _ ≤ ((4 * C + D) / (Real.log 2) ^ 2 + 1) * Real.log (n : ℝ) ^ 2 := by
        have hsqn : 0 ≤ Real.log (n : ℝ) ^ 2 := sq_nonneg _
        nlinarith

end FoolingAndHittingSets

section Witnesses

private example : (parityROBP 3).width ≤ 2 := parityROBP_width_le 3

private example (P : ROBP.{0, 0, 0} 2 Bool Bool) :
    (ROBP.uniformMatrix P).IsRectRowStochastic :=
  ROBP.isRectRowStochastic_uniformMatrix P

/-- Negative separation witness: a constant seed generator fails to `1/4`-fool `parityROBP n`
for every `n ≥ 1`. -/
theorem not_fools_const_parityROBP {n : ℕ} (hn : 1 ≤ n) :
    ¬ ROBP.Fools (fun (_ : Unit) (_ : Fin n) ↦ false) (1 / 4 : ℝ)
        ((parityROBP n).reindex) := by
  rw [ROBP.Fools]
  have hrun_false : (parityROBP n).reindex.run (fun _ ↦ false) = false := by
    rw [ROBP.reindex_run, parityROBP_run]
    clear hn
    induction n with
    | zero => simp
    | succ k ih =>
      simp only [List.ofFn_succ, List.foldr_cons]
      rw [ih]
      rfl
  have hflip : ∀ x : Fin n → Bool,
      (parityROBP n).reindex.run (Function.update x ⟨0, hn⟩ (!x ⟨0, hn⟩)) =
        !(parityROBP n).reindex.run x := by
    intro x
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [ROBP.reindex_run, ROBP.reindex_run, parityROBP_run, parityROBP_run]
    simp only [List.ofFn_succ, List.foldr_cons]
    have h0 : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
    have hrest : (List.ofFn fun i : Fin m ↦ Function.update x ⟨0, hn⟩ (!x ⟨0, hn⟩) i.succ) =
        List.ofFn fun i : Fin m ↦ x i.succ :=
      congrArg List.ofFn (funext fun i ↦
        Function.update_of_ne (by rw [h0]; exact Fin.succ_ne_zero i) _ _)
    rw [hrest, h0, Function.update_self]
    cases x 0 <;> cases (List.ofFn fun i : Fin m ↦ x i.succ).foldr bne false <;> rfl
  let flipPerm : Equiv.Perm (Fin n → Bool) :=
    Function.Involutive.toPerm (fun x ↦ Function.update x ⟨0, hn⟩ (!x ⟨0, hn⟩))
      fun x ↦ by ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
  have hflip' : ∀ x : Fin n → Bool,
      (parityROBP n).reindex.run (flipPerm x) = !(parityROBP n).reindex.run x :=
    fun x ↦ hflip x
  have hsum_flip : ∑ x : Fin n → Bool,
      (if (parityROBP n).reindex.run (flipPerm x) then (1 : ℝ) else 0) =
      ∑ x : Fin n → Bool, (if (parityROBP n).reindex.run x then (1 : ℝ) else 0) :=
    Fintype.sum_equiv flipPerm _ _ fun x ↦ rfl
  have hsum_add : 2 * ∑ x : Fin n → Bool,
      (if (parityROBP n).reindex.run x then (1 : ℝ) else 0) =
      (Fintype.card (Fin n → Bool) : ℝ) := by
    calc
      2 * ∑ x : Fin n → Bool, (if (parityROBP n).reindex.run x then (1 : ℝ) else 0)
          = ∑ x : Fin n → Bool, (if (parityROBP n).reindex.run x then (1 : ℝ) else 0) +
              ∑ x : Fin n → Bool,
                (if (parityROBP n).reindex.run (flipPerm x) then (1 : ℝ) else 0) := by
                  rw [hsum_flip, two_mul]
      _ = ∑ x : Fin n → Bool,
            ((if (parityROBP n).reindex.run x then (1 : ℝ) else 0) +
              (if !(parityROBP n).reindex.run x then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ by rw [hflip']
      _ = ∑ _x : Fin n → Bool, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            cases (parityROBP n).reindex.run x <;> norm_num
      _ = (Fintype.card (Fin n → Bool) : ℝ) := by simp
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := by positivity
  have havg : (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
      ∑ x : Fin n → Bool, (if (parityROBP n).reindex.run x then (1 : ℝ) else 0) = 1 / 2 := by
    field_simp [hcard_pos.ne']
    linarith
  have hunit : (Fintype.card Unit : ℝ)⁻¹ *
      ∑ _s : Unit, (if (parityROBP n).reindex.run (fun _ ↦ false) then (1 : ℝ) else 0) = 0 := by
    simp [hrun_false]
  rw [hunit, havg]
  norm_num

end Witnesses

end PaperLib.Computability
