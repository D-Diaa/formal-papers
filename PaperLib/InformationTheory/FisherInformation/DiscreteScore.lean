module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Discrete Score Sequences, Fisher Information, and Convolution Inequalities

For a finite sequence `f : Fin (m + 1) → ℝ` satisfying the alternating-sign balance condition
`∑ i, (-1)^i * f i = 0`, solving `L *ᵥ f = 0` for the generalized random-walk Laplacian
`L = 2(I - P)` uniquely determines step weights `p`, adjacent means `x`, a discrete derivative
`∂f`, a discrete score `s_i = -∂f_i / f_i`, and discrete Fisher information
`J(f) = ∑ i, f i * s_i^2`. This module proves the adjacent-mean representation, Laplacian splitting,
score ratio and log-concavity, discrete Stein identities, Bernoulli lift, fair binomial evaluation,
discrete Cramér–Rao bound with binomial rigidity, and two-term/multi-term discrete Blachman–Stam
inequalities.

## Main declarations

- Alternating signs & means: `altSignSum`, `IsAltSignBalanced`, `altPrefixSum`, `adjMeanSeq`,
  `isAltSignBalanced_iff_exists_adjMean`.
- Random-walk Laplacian: `walkTransitionMatrix`, `walkLaplacian`, `pathLaplacian`, `driftMatrix`,
  `walkLaplacian_mulVec_eq_zero_iff`, `walkLaplacian_eq_pathLaplacian_add_driftMatrix`.
- Discrete score & Fisher information: `discreteDeriv`, `discreteScore`, `discreteFisherInfo`,
  `bernoulliLift`, `antitone_div_of_monotone_discreteScore`, `logConcave_of_monotone_discreteScore`,
  `sum_mul_discreteScore_eq_zero`, `sum_coe_mul_mul_discreteScore`.
- Fair binomial & Cramér–Rao: `fairBinomPMF`, `discreteMean`, `discreteVar`,
  `discreteFisherInfo_fairBinomPMF`, `one_le_discreteVar_mul_discreteFisherInfo`,
  `inv_discreteVar_le_discreteFisherInfo`, `discreteFisherInfo_eq_inv_discreteVar_iff`.
- Convolution & Blachman–Stam: `discreteConv`, `discreteConvFin`,
  `discreteDeriv_discreteConv_right`, `discreteDeriv_discreteConv_left`,
  `add_sq_mul_discreteFisherInfo_discreteConv_le`,
  `inv_add_inv_le_inv_discreteFisherInfo_discreteConv`,
  `sum_sq_mul_discreteFisherInfo_discreteConvFin_le`, `discreteFisherInfo_discreteConvFin_le`.
-/

public section

open Finset
open scoped Matrix

namespace InformationTheory

/-! ### Section 1: Alternating-Sign Sequences and Adjacent Means -/

section AltSign

/-- The alternating-sign sum `∑ i, (-1)^i * f i` of a finite sequence `f : Fin (m + 1) → ℝ`. -/
noncomputable def altSignSum {m : ℕ} (f : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin (m + 1), (-1 : ℝ) ^ (i : ℕ) * f i
/-- Definitional unfolding of `altSignSum`. -/
lemma altSignSum_def {m : ℕ} (f : Fin (m + 1) → ℝ) :
    altSignSum f = ∑ i : Fin (m + 1), (-1 : ℝ) ^ (i : ℕ) * f i := by rfl
/-- A finite sequence `f : Fin (m + 1) → ℝ` satisfies the *alternating-sign balance condition*
when `∑ i, (-1)^i * f i = 0`. -/
def IsAltSignBalanced {m : ℕ} (f : Fin (m + 1) → ℝ) : Prop := altSignSum f = 0
/-- Definitional unfolding of `IsAltSignBalanced`. -/
lemma isAltSignBalanced_def {m : ℕ} (f : Fin (m + 1) → ℝ) :
    IsAltSignBalanced f = (altSignSum f = 0) := by rfl
/-- Characterization of `IsAltSignBalanced f` as vanishing of `altSignSum f`. -/
@[simp, grind =]
theorem isAltSignBalanced_iff {m : ℕ} {f : Fin (m + 1) → ℝ} :
    IsAltSignBalanced f ↔ altSignSum f = 0 := by rfl
@[simp, grind =]
theorem altSignSum_zero {m : ℕ} : altSignSum (0 : Fin (m + 1) → ℝ) = 0 := by simp [altSignSum_def]
theorem altSignSum_add {m : ℕ} (f g : Fin (m + 1) → ℝ) :
    altSignSum (f + g) = altSignSum f + altSignSum g := by
  simp only [altSignSum_def, Pi.add_apply, mul_add, sum_add_distrib]
theorem altSignSum_smul {m : ℕ} (c : ℝ) (f : Fin (m + 1) → ℝ) :
    altSignSum (c • f) = c * altSignSum f := by
  simp only [altSignSum_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring
theorem altSignSum_neg {m : ℕ} (f : Fin (m + 1) → ℝ) : altSignSum (-f) = -altSignSum f := by
  simp only [altSignSum_def, Pi.neg_apply, mul_neg, sum_neg_distrib]
theorem altSignSum_sub {m : ℕ} (f g : Fin (m + 1) → ℝ) :
    altSignSum (f - g) = altSignSum f - altSignSum g := by
  simp only [altSignSum_def, Pi.sub_apply, mul_sub, sum_sub_distrib]
theorem isAltSignBalanced_zero {m : ℕ} : IsAltSignBalanced (0 : Fin (m + 1) → ℝ) := by
  simp [isAltSignBalanced_iff]
theorem IsAltSignBalanced.add {m : ℕ} {f g : Fin (m + 1) → ℝ}
    (hf : IsAltSignBalanced f) (hg : IsAltSignBalanced g) : IsAltSignBalanced (f + g) := by
  rw [isAltSignBalanced_iff, altSignSum_add, hf, hg, add_zero]
theorem IsAltSignBalanced.smul {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf : IsAltSignBalanced f) (c : ℝ) : IsAltSignBalanced (c • f) := by
  rw [isAltSignBalanced_iff, altSignSum_smul, hf, mul_zero]
theorem IsAltSignBalanced.neg {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf : IsAltSignBalanced f) : IsAltSignBalanced (-f) := by
  rw [isAltSignBalanced_iff, altSignSum_neg, hf, neg_zero]
theorem IsAltSignBalanced.sub {m : ℕ} {f g : Fin (m + 1) → ℝ}
    (hf : IsAltSignBalanced f) (hg : IsAltSignBalanced g) : IsAltSignBalanced (f - g) := by
  rw [isAltSignBalanced_iff, altSignSum_sub, hf, hg, sub_zero]
/-- Any strictly positive alternating-sign balanced sequence on `Fin (m + 1)` has `1 ≤ m`. -/
theorem IsAltSignBalanced.one_le_length {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_pos : ∀ i, 0 < f i) (hf_bal : IsAltSignBalanced f) : 1 ≤ m := by
  by_contra h
  have hm : m = 0 := by omega
  subst hm; have h0 : altSignSum f = f 0 := by simp [altSignSum_def]
  linarith [hf_pos 0, h0.symm.trans hf_bal]
/-- The alternating prefix sum `∑ j ≤ i, (-1)^(i - j) * f j` of a finite sequence `f`. -/
noncomputable def altPrefixSum {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  ∑ j ∈ Finset.Iic i, (-1 : ℝ) ^ ((i : ℕ) - (j : ℕ)) * f j
/-- Definitional unfolding of `altPrefixSum`. -/
lemma altPrefixSum_def {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    altPrefixSum f i = ∑ j ∈ Finset.Iic i, (-1 : ℝ) ^ ((i : ℕ) - (j : ℕ)) * f j := by rfl
/-- At index `0`, the alternating prefix sum equals `f 0`. -/
@[simp, grind =]
theorem altPrefixSum_zero {m : ℕ} (f : Fin (m + 1) → ℝ) : altPrefixSum f 0 = f 0 := by
  have hIic : Finset.Iic (0 : Fin (m + 1)) = {0} := by
    ext j; rw [mem_Iic, mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_zero]; omega
  rw [altPrefixSum_def, hIic, sum_singleton]; simp
/-- One-step recurrence for the alternating prefix sum: `A_{i+1} = f_{i+1} - A_i`. -/
theorem altPrefixSum_succ {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin m) :
    altPrefixSum f i.succ = f i.succ - altPrefixSum f i.castSucc := by
  have hIic : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
    ext j; rw [mem_Iic, mem_insert, mem_Iic, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val,
      Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  have hnotmem : i.succ ∉ Finset.Iic i.castSucc := by
    rw [mem_Iic, Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; omega
  rw [altPrefixSum_def, hIic, sum_insert hnotmem, Nat.sub_self, pow_zero, one_mul,
    altPrefixSum_def, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1; refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_Iic, Fin.le_iff_val_le_val, Fin.val_castSucc] at hj
  rw [show (i.succ : ℕ) - (j : ℕ) = ((i.castSucc : ℕ) - (j : ℕ)) + 1 by
    simp only [Fin.val_succ, Fin.val_castSucc]; omega, pow_succ]; ring
/-- Adjacent alternating prefix sums add to `f i.succ`. -/
theorem altPrefixSum_castSucc_add_succ {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin m) :
    altPrefixSum f i.castSucc + altPrefixSum f i.succ = f i.succ := by rw [altPrefixSum_succ]; ring
private lemma neg_one_pow_sub_eq_mul {a b : ℕ} (h : b ≤ a) :
    (-1 : ℝ) ^ (a - b) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := by
  have h2 : (-1 : ℝ) ^ (a - b) * (-1 : ℝ) ^ b = (-1 : ℝ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel h]
  have hsq : (-1 : ℝ) ^ b * (-1 : ℝ) ^ b = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [← h2, mul_assoc, hsq, mul_one]
/-- At the final index `Fin.last m`, the alternating prefix sum equals `(-1)^m * altSignSum f`. -/
theorem altPrefixSum_last {m : ℕ} (f : Fin (m + 1) → ℝ) :
    altPrefixSum f (Fin.last m) = (-1 : ℝ) ^ m * altSignSum f := by
  have hIic : Finset.Iic (Fin.last m) = Finset.univ := by ext j; simp [Fin.le_last]
  rw [altPrefixSum_def, hIic, altSignSum_def, mul_sum]
  exact sum_congr rfl fun j _ ↦ by
    rw [Fin.val_last, neg_one_pow_sub_eq_mul (Nat.le_of_lt_succ j.isLt), mul_assoc]
/-- Under alternating-sign balance, the final alternating prefix sum vanishes. -/
theorem IsAltSignBalanced.altPrefixSum_last {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf : IsAltSignBalanced f) : altPrefixSum f (Fin.last m) = 0 := by
  rw [InformationTheory.altPrefixSum_last, hf, mul_zero]
/-- The canonical adjacent-mean sequence `x : ℤ → ℝ` associated to `f : Fin (m + 1) → ℝ`, given by
`x k = 2 * altPrefixSum f k` for `0 ≤ k ≤ m` and `0` outside `[0, m]`. -/
noncomputable def adjMeanSeq {m : ℕ} (f : Fin (m + 1) → ℝ) (k : ℤ) : ℝ :=
  if h : 0 ≤ k ∧ k ≤ (m : ℤ) then 2 * altPrefixSum f ⟨k.toNat, by omega⟩ else 0
/-- Definitional unfolding of `adjMeanSeq`. -/
lemma adjMeanSeq_def {m : ℕ} (f : Fin (m + 1) → ℝ) (k : ℤ) :
    adjMeanSeq f k =
      if h : 0 ≤ k ∧ k ≤ (m : ℤ) then 2 * altPrefixSum f ⟨k.toNat, by omega⟩ else 0 := by rfl
/-- `adjMeanSeq f` vanishes on negative integers. -/
theorem adjMeanSeq_eq_zero_of_lt_zero {m : ℕ} (f : Fin (m + 1) → ℝ) {k : ℤ} (hk : k < 0) :
    adjMeanSeq f k = 0 := by rw [adjMeanSeq_def, dite_eq_right]; intro h; omega
/-- `adjMeanSeq f` vanishes on integers strictly greater than `m`. -/
theorem adjMeanSeq_eq_zero_of_gt {m : ℕ} (f : Fin (m + 1) → ℝ) {k : ℤ} (hk : (m : ℤ) < k) :
    adjMeanSeq f k = 0 := by rw [adjMeanSeq_def, dite_eq_right]; intro h; omega
/-- Evaluation of `adjMeanSeq f` at an index `i : Fin (m + 1)`. -/
@[simp, grind =]
theorem adjMeanSeq_apply_fin {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    adjMeanSeq f (i : ℤ) = 2 * altPrefixSum f i := by
  rw [adjMeanSeq_def,
    dite_eq_left ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt_succ i.isLt)⟩]; rfl
/-- Every entry `f i` is the arithmetic mean of `adjMeanSeq f (i - 1)` and `adjMeanSeq f i`. -/
theorem adjMeanSeq_avg {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (adjMeanSeq f ((i : ℤ) - 1) + adjMeanSeq f (i : ℤ)) / 2 = f i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Fin.val_zero, Nat.cast_zero, zero_sub, adjMeanSeq_eq_zero_of_lt_zero f (by omega),
      show (0 : ℤ) = ((0 : Fin (m + 1)) : ℕ) by simp, adjMeanSeq_apply_fin, altPrefixSum_zero]; ring
  · rw [show ((j.succ : Fin (m + 1)) : ℤ) - 1 = ((j.castSucc : Fin (m + 1)) : ℤ) by
      simp only [Fin.val_succ, Fin.val_castSucc]; omega,
      adjMeanSeq_apply_fin, adjMeanSeq_apply_fin]
    linarith [altPrefixSum_castSucc_add_succ f j]
/-- Uniqueness of the adjacent-mean sequence: any `x : ℤ → ℝ` vanishing for `k < 0` and satisfying
`f i = (x (i - 1) + x i) / 2` agrees with `adjMeanSeq f` on `0 ≤ k ≤ m`. -/
theorem adjMeanSeq_eq_of_avg {m : ℕ} {f : Fin (m + 1) → ℝ} {x : ℤ → ℝ}
    (hx_neg : ∀ k : ℤ, k < 0 → x k = 0)
    (hx_avg : ∀ i : Fin (m + 1), f i = (x ((i : ℤ) - 1) + x (i : ℤ)) / 2)
    (i : Fin (m + 1)) : x (i : ℤ) = adjMeanSeq f (i : ℤ) := by
  refine Fin.induction ?_ (fun j ih ↦ ?_) i
  · have h0 := hx_avg 0
    rw [Fin.val_zero, Nat.cast_zero, zero_sub, hx_neg (-1) (by omega), zero_add] at h0
    rw [adjMeanSeq_apply_fin, altPrefixSum_zero, Fin.val_zero, Nat.cast_zero]; linarith
  · have hs := hx_avg j.succ
    rw [show ((j.succ : Fin (m + 1)) : ℤ) - 1 = ((j.castSucc : Fin (m + 1)) : ℤ) by
      simp only [Fin.val_succ, Fin.val_castSucc]; omega, ih, adjMeanSeq_apply_fin] at hs
    rw [adjMeanSeq_apply_fin, altPrefixSum_succ]; linarith
/-- Alternating-sign balance holds if and only if `f` admits an adjacent-mean representation
`f i = (x (i - 1) + x i) / 2` with `x k = 0` for `k < 0` and `k ≥ m`. -/
theorem isAltSignBalanced_iff_exists_adjMean {m : ℕ} {f : Fin (m + 1) → ℝ} :
    IsAltSignBalanced f ↔
      ∃ x : ℤ → ℝ, (∀ k : ℤ, k < 0 ∨ (m : ℤ) ≤ k → x k = 0) ∧
        ∀ i : Fin (m + 1), f i = (x ((i : ℤ) - 1) + x (i : ℤ)) / 2 := by
  constructor
  · intro hf
    refine ⟨adjMeanSeq f, fun k hk ↦ ?_, fun i ↦ (adjMeanSeq_avg f i).symm⟩
    rcases hk with hlt | hge
    · exact adjMeanSeq_eq_zero_of_lt_zero f hlt
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · rw [show (m : ℤ) = ((Fin.last m : Fin (m + 1)) : ℤ) by simp, adjMeanSeq_apply_fin,
          hf.altPrefixSum_last, mul_zero]
      · exact adjMeanSeq_eq_zero_of_gt f hgt
  · rintro ⟨x, hx0, hxavg⟩
    have hlast := adjMeanSeq_eq_of_avg (fun k hk ↦ hx0 k (Or.inl hk)) hxavg (Fin.last m)
    rw [adjMeanSeq_apply_fin, altPrefixSum_last, hx0 _ (Or.inr (by simp))] at hlast
    rw [isAltSignBalanced_iff]
    exact (mul_eq_zero.mp (by linarith : (-1 : ℝ) ^ m * altSignSum f = 0)).resolve_left
      (pow_ne_zero m (by norm_num))
/-- Under alternating-sign balance, the adjacent-mean sequence has the same sum as `f`. -/
theorem sum_adjMeanSeq {m : ℕ} {f : Fin (m + 1) → ℝ} (hf : IsAltSignBalanced f) :
    ∑ i : Fin (m + 1), adjMeanSeq f (i : ℤ) = ∑ i : Fin (m + 1), f i := by
  have h1 : ∑ i : Fin (m + 1), f i =
      (∑ i : Fin (m + 1), adjMeanSeq f ((i : ℤ) - 1) +
        ∑ i : Fin (m + 1), adjMeanSeq f (i : ℤ)) / 2 := by
    rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun i _ ↦ (adjMeanSeq_avg f i).symm
  have hshift : ∑ i : Fin (m + 1), adjMeanSeq f ((i : ℤ) - 1) =
      ∑ i : Fin (m + 1), adjMeanSeq f (i : ℤ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc,
      adjMeanSeq_eq_zero_of_lt_zero f (by simp), zero_add,
      adjMeanSeq_apply_fin, hf.altPrefixSum_last, mul_zero, add_zero]
    exact sum_congr rfl fun j _ ↦ by
      congr 1; simp only [Fin.val_succ, Fin.val_castSucc]; omega
  linarith
/-- Under alternating-sign balance, twice the sum of alternating prefix sums equals `∑ i, f i`. -/
theorem two_mul_sum_altPrefixSum {m : ℕ} {f : Fin (m + 1) → ℝ} (hf : IsAltSignBalanced f) :
    2 * ∑ i : Fin (m + 1), altPrefixSum f i = ∑ i : Fin (m + 1), f i := by
  rw [mul_sum, ← sum_adjMeanSeq hf]; exact sum_congr rfl fun i _ ↦ (adjMeanSeq_apply_fin f i).symm

end AltSign

/-! ### Section 2: Random-Walk Laplacian and Step Probabilities -/

section WalkLaplacian

/-- The tridiagonal transition matrix `P` of a nearest-neighbor walk on `{0, ..., m}` stepping
forward from `j` with weight `p j` and backward from `j` with weight `1 - p j`. -/
noncomputable def walkTransitionMatrix {m : ℕ} (p : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun (i j : Fin (m + 1)) ↦
    if (i : ℕ) = (j : ℕ) + 1 then p j else if (i : ℕ) + 1 = (j : ℕ) then 1 - p j else 0
/-- Definitional unfolding of `walkTransitionMatrix`. -/
lemma walkTransitionMatrix_def {m : ℕ} (p : Fin (m + 1) → ℝ) :
    walkTransitionMatrix p = Matrix.of (fun (i j : Fin (m + 1)) ↦
      if (i : ℕ) = (j : ℕ) + 1 then p j else if (i : ℕ) + 1 = (j : ℕ) then 1 - p j else 0) := by
  rfl
@[simp, grind =]
theorem walkTransitionMatrix_apply {m : ℕ} (p : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) :
    walkTransitionMatrix p i j =
      if (i : ℕ) = (j : ℕ) + 1 then p j else if (i : ℕ) + 1 = (j : ℕ) then 1 - p j else 0 := by
  rfl
/-- The generalized random-walk Laplacian `L = 2(I - P)` associated to step weights `p`. -/
noncomputable def walkLaplacian {m : ℕ} (p : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (2 : ℝ) • (1 - walkTransitionMatrix p)
/-- Definitional unfolding of `walkLaplacian`. -/
lemma walkLaplacian_def {m : ℕ} (p : Fin (m + 1) → ℝ) :
    walkLaplacian p = (2 : ℝ) • (1 - walkTransitionMatrix p) := by rfl
/-- Entrywise formula for `walkLaplacian p`. -/
theorem walkLaplacian_apply {m : ℕ} (p : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) :
    walkLaplacian p i j =
      if i = j then 2 else if (i : ℕ) = (j : ℕ) + 1 then -2 * p j
      else if (i : ℕ) + 1 = (j : ℕ) then 2 * (p j - 1) else 0 := by
  rw [walkLaplacian_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    walkTransitionMatrix_apply, smul_eq_mul]
  split_ifs with h1 h2 h3
  · subst h1; omega
  · subst h1; omega
  all_goals ring
/-- The discrete second-difference path Laplacian matrix with `2` on the diagonal and `-1` on
adjacent off-diagonals. -/
noncomputable def pathLaplacian (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun (i j : Fin (m + 1)) ↦
    if i = j then 2 else if (i : ℕ) = (j : ℕ) + 1 ∨ (i : ℕ) + 1 = (j : ℕ) then -1 else 0
/-- Definitional unfolding of `pathLaplacian`. -/
lemma pathLaplacian_def (m : ℕ) :
    pathLaplacian m = Matrix.of (fun (i j : Fin (m + 1)) ↦
      if i = j then 2 else if (i : ℕ) = (j : ℕ) + 1 ∨ (i : ℕ) + 1 = (j : ℕ) then -1 else 0) := by
  rfl
@[simp, grind =]
theorem pathLaplacian_apply (m : ℕ) (i j : Fin (m + 1)) :
    pathLaplacian m i j =
      if i = j then 2 else if (i : ℕ) = (j : ℕ) + 1 ∨ (i : ℕ) + 1 = (j : ℕ) then -1 else 0 := by
  rfl
/-- The first-order drift matrix with `1 - 2 * p j` on the subdiagonal and `2 * p j - 1` on the
superdiagonal. -/
noncomputable def driftMatrix {m : ℕ} (p : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun (i j : Fin (m + 1)) ↦
    if (i : ℕ) = (j : ℕ) + 1 then 1 - 2 * p j else if (i : ℕ) + 1 = (j : ℕ) then 2 * p j - 1 else 0
/-- Definitional unfolding of `driftMatrix`. -/
lemma driftMatrix_def {m : ℕ} (p : Fin (m + 1) → ℝ) :
    driftMatrix p = Matrix.of (fun (i j : Fin (m + 1)) ↦
      if (i : ℕ) = (j : ℕ) + 1 then 1 - 2 * p j
      else if (i : ℕ) + 1 = (j : ℕ) then 2 * p j - 1 else 0) := by rfl
@[simp, grind =]
theorem driftMatrix_apply {m : ℕ} (p : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) :
    driftMatrix p i j =
      if (i : ℕ) = (j : ℕ) + 1 then 1 - 2 * p j
      else if (i : ℕ) + 1 = (j : ℕ) then 2 * p j - 1 else 0 := by rfl
/-- Splitting of the generalized Laplacian into the discrete second-difference operator plus the
first-order drift operator: `walkLaplacian p = pathLaplacian m + driftMatrix p`. -/
theorem walkLaplacian_eq_pathLaplacian_add_driftMatrix {m : ℕ} (p : Fin (m + 1) → ℝ) :
    walkLaplacian p = pathLaplacian m + driftMatrix p := by
  ext i j
  rw [Matrix.add_apply, walkLaplacian_apply, pathLaplacian_apply, driftMatrix_apply]
  by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
    · simp [h1, h2]; ring
    · by_cases h3 : (i : ℕ) + 1 = (j : ℕ)
      · simp [h1, h2, h3]; ring
      · simp [h1, h2, h3]
/-- Coordinatewise formula for the action `(walkLaplacian p *ᵥ f) i`. -/
theorem walkLaplacian_mulVec_apply {m : ℕ} (p f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (walkLaplacian p *ᵥ f) i =
      2 * f i
        - (if h : 0 < (i : ℕ) then
            2 * p ⟨(i : ℕ) - 1, by omega⟩ * f ⟨(i : ℕ) - 1, by omega⟩ else 0)
        + (if h : (i : ℕ) < m then
            2 * (p ⟨(i : ℕ) + 1, by omega⟩ - 1) * f ⟨(i : ℕ) + 1, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : Fin (m + 1), walkLaplacian p i j * f j =
      (if j = i then 2 * f i else 0)
      + (if (i : ℕ) = (j : ℕ) + 1 then -2 * p j * f j else 0)
      + (if (i : ℕ) + 1 = (j : ℕ) then 2 * (p j - 1) * f j else 0) := fun j ↦ by
    rw [walkLaplacian_apply]
    by_cases h1 : i = j
    · subst h1; simp
    · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
      · have h3 : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
        rw [ite_eq_right (fun h ↦ absurd h h1), ite_eq_left h2,
          ite_eq_right (fun h ↦ absurd h (Ne.symm h1)), ite_eq_left h2,
          ite_eq_right (fun h ↦ absurd h h3)]; ring
      · by_cases h3 : (i : ℕ) + 1 = (j : ℕ)
        · simp only [h1, Ne.symm h1, h2, h3, ite_true, ite_false]; ring
        · simp only [h1, Ne.symm h1, h2, h3, ite_false]; ring
  simp_rw [hsplit, sum_add_distrib]
  have hdiag : (∑ j : Fin (m + 1), if j = i then 2 * f i else 0) = 2 * f i := by simp
  have hsub : (∑ j : Fin (m + 1), if (i : ℕ) = (j : ℕ) + 1 then -2 * p j * f j else 0) =
      -(if h : 0 < (i : ℕ) then
          2 * p ⟨(i : ℕ) - 1, by omega⟩ * f ⟨(i : ℕ) - 1, by omega⟩ else 0) := by
    by_cases h : 0 < (i : ℕ)
    · rw [dite_eq_left h]
      let j₀ : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hiff : ∀ j : Fin (m + 1), ((i : ℕ) = (j : ℕ) + 1) ↔ j = j₀ := fun j ↦ by
        simp only [j₀, Fin.ext_iff]; omega
      simp_rw [hiff, sum_ite_eq', mem_univ, ite_true]; ring
    · rw [dite_eq_right (fun h' ↦ absurd h' h), neg_zero]
      exact sum_eq_zero fun j _ ↦ ite_eq_right fun h' ↦ by omega
  have hsup : (∑ j : Fin (m + 1), if (i : ℕ) + 1 = (j : ℕ) then 2 * (p j - 1) * f j else 0) =
      if h : (i : ℕ) < m then
        2 * (p ⟨(i : ℕ) + 1, by omega⟩ - 1) * f ⟨(i : ℕ) + 1, by omega⟩ else 0 := by
    by_cases h : (i : ℕ) < m
    · rw [dite_eq_left h]
      let j₀ : Fin (m + 1) := ⟨(i : ℕ) + 1, by omega⟩
      have hiff : ∀ j : Fin (m + 1), ((i : ℕ) + 1 = (j : ℕ)) ↔ j = j₀ := fun j ↦ by
        simp only [j₀, Fin.ext_iff]; omega
      simp_rw [hiff, sum_ite_eq', mem_univ, ite_true]; rfl
    · rw [dite_eq_right (fun h' ↦ absurd h' h)]
      exact sum_eq_zero fun j _ ↦ ite_eq_right fun h' ↦ by omega
  rw [hdiag, hsub, hsup]; ring
/-- Characterization of steady-state solutions to `walkLaplacian p *ᵥ f = 0` under the boundary
condition `p 0 = 1`: equality holds if and only if `f` is alternating-sign balanced and
`f i * p i = altPrefixSum f i` for every `i`. -/
theorem walkLaplacian_mulVec_eq_zero_iff {m : ℕ} {p f : Fin (m + 1) → ℝ} (hp0 : p 0 = 1) :
    walkLaplacian p *ᵥ f = 0 ↔
      IsAltSignBalanced f ∧ ∀ i : Fin (m + 1), f i * p i = altPrefixSum f i := by
  constructor
  · intro hL
    have hrow : ∀ i : Fin (m + 1), (walkLaplacian p *ᵥ f) i = 0 := fun i ↦ by rw [hL]; rfl
    have hfp : ∀ k : ℕ, (hk : k ≤ m) →
        f ⟨k, by omega⟩ * p ⟨k, by omega⟩ = altPrefixSum f ⟨k, by omega⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        match k with
        | 0 => exact show f 0 * p 0 = altPrefixSum f 0 by rw [hp0, mul_one, altPrefixSum_zero]
        | 1 =>
          have hr0 := hrow 0
          rw [walkLaplacian_mulVec_apply,
            dite_eq_right (fun h' : 0 < ((0 : Fin (m + 1)) : ℕ) ↦ by simp at h'),
            dite_eq_left (by simp; omega : ((0 : Fin (m + 1)) : ℕ) < m)] at hr0
          let z : Fin m := ⟨0, by omega⟩
          have h1 : (⟨1, by omega⟩ : Fin (m + 1)) = z.succ := by ext; simp [z]
          have h1' : (⟨((0 : Fin (m + 1)) : ℕ) + 1, by simp; omega⟩ : Fin (m + 1)) = z.succ := by
            ext; simp [z]
          have h0 : z.castSucc = (0 : Fin (m + 1)) := by ext; simp [z]
          rw [h1, altPrefixSum_succ, h0, altPrefixSum_zero]
          rw [h1'] at hr0; linarith
        | k + 2 =>
          have hr := hrow ⟨k + 1, by omega⟩
          rw [walkLaplacian_mulVec_apply, dite_eq_left (by omega : 0 < k + 1),
            dite_eq_left (by omega : k + 1 < m)] at hr
          have hprev := ih k (by omega) (by omega)
          have hsub : (⟨k + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨k, by omega⟩ := by ext; simp
          have hadd : (⟨k + 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨k + 2, by omega⟩ := by ext; simp
          rw [hsub, hadd] at hr
          have hA1 := altPrefixSum_succ f ⟨k, by omega⟩
          have hA2 := altPrefixSum_succ f ⟨k + 1, by omega⟩
          change altPrefixSum f ⟨k + 1, _⟩ = f ⟨k + 1, _⟩ - altPrefixSum f ⟨k, _⟩ at hA1
          change altPrefixSum f ⟨k + 2, _⟩ = f ⟨k + 2, _⟩ - altPrefixSum f ⟨k + 1, _⟩ at hA2
          linarith
    refine ⟨?_, fun i ↦ hfp i.1 (Nat.le_of_lt_succ i.isLt)⟩
    rw [isAltSignBalanced_iff]
    by_cases hm : m = 0
    · subst hm; have hr0 := hrow 0
      rw [walkLaplacian_mulVec_apply,
        dite_eq_right (fun h' : 0 < ((0 : Fin 1) : ℕ) ↦ by simp at h'),
        dite_eq_right (fun h' : ((0 : Fin 1) : ℕ) < 0 ↦ by simp at h')] at hr0
      have hsum : altSignSum f = f 0 := by simp [altSignSum_def]
      linarith
    · have hrm := hrow (Fin.last m)
      rw [walkLaplacian_mulVec_apply,
        dite_eq_left (by simp; omega : 0 < ((Fin.last m : Fin (m + 1)) : ℕ)),
        dite_eq_right (fun h' : ((Fin.last m : Fin (m + 1)) : ℕ) < m ↦ by simp at h')] at hrm
      have hidx : (⟨((Fin.last m : Fin (m + 1)) : ℕ) - 1, by omega⟩ : Fin (m + 1)) =
          ⟨m - 1, by omega⟩ := by ext; simp
      rw [hidx] at hrm
      have hprev := hfp (m - 1) (by omega)
      have hAm := altPrefixSum_succ f ⟨m - 1, by omega⟩
      rw [show (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m by ext; simp; omega,
        show (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨m - 1, by omega⟩ from rfl,
        altPrefixSum_last] at hAm
      exact (mul_eq_zero.mp (by linarith : (-1 : ℝ) ^ m * altSignSum f = 0)).resolve_left
        (pow_ne_zero m (by norm_num))
  · rintro ⟨hf_bal, hfp⟩
    ext i; rw [walkLaplacian_mulVec_apply, Pi.zero_apply]
    by_cases h0 : 0 < (i : ℕ)
    · by_cases hm : (i : ℕ) < m
      · rw [dite_eq_left h0, dite_eq_left hm]
        have hA1 := altPrefixSum_succ f ⟨(i : ℕ) - 1, by omega⟩
        have hA2 := altPrefixSum_succ f ⟨(i : ℕ), hm⟩
        have h1 := hfp ⟨(i : ℕ) - 1, by omega⟩; have h2 := hfp ⟨(i : ℕ) + 1, by omega⟩
        rw [show (⟨(i : ℕ) - 1, by omega⟩ : Fin m).castSucc = ⟨(i : ℕ) - 1, by omega⟩ from rfl,
          show (⟨(i : ℕ) - 1, by omega⟩ : Fin m).succ = i by ext; simp; omega] at hA1
        rw [show (⟨(i : ℕ), hm⟩ : Fin m).castSucc = i by ext; simp,
          show (⟨(i : ℕ), hm⟩ : Fin m).succ = ⟨(i : ℕ) + 1, by omega⟩ by ext; simp] at hA2
        linarith
      · rw [dite_eq_left h0, dite_eq_right (fun h' ↦ absurd h' hm)]
        have hi : i = Fin.last m := by ext; simp; omega
        subst hi
        have hAm := altPrefixSum_succ f ⟨m - 1, by omega⟩; have hprev := hfp ⟨m - 1, by omega⟩
        rw [show (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨m - 1, by omega⟩ from rfl,
          show (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m by ext; simp; omega,
          hf_bal.altPrefixSum_last] at hAm
        rw [show (⟨(Fin.last m : ℕ) - 1, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ by
          ext; simp]; linarith
    · rw [dite_eq_right (fun h' ↦ absurd h' h0)]
      have hi : i = 0 := by ext; rw [Fin.val_zero]; omega
      subst hi
      by_cases hm : 0 < m
      · rw [dite_eq_left (by simp; omega : ((0 : Fin (m + 1)) : ℕ) < m)]
        let z : Fin m := ⟨0, hm⟩
        have h1 := hfp z.succ; have hA1 := altPrefixSum_succ f z
        rw [show z.castSucc = (0 : Fin (m + 1)) by ext; simp [z], altPrefixSum_zero] at hA1
        rw [show (⟨((0 : Fin (m + 1)) : ℕ) + 1, by omega⟩ : Fin (m + 1)) = z.succ by
          ext; simp [z]]; linarith
      · rw [dite_eq_right (fun h' : ((0 : Fin (m + 1)) : ℕ) < m ↦ by simp at h'; omega)]
        have hm0 : m = 0 := by omega
        subst hm0
        have hsum : altSignSum f = f 0 := by simp [altSignSum_def]
        linarith [hsum.symm.trans hf_bal]
/-- For a nowhere-vanishing sequence `f : Fin (m + 1) → ℝ`, a steady-state step-weight vector `p`
with `p 0 = 1` and `p (Fin.last m) = 0` solving `walkLaplacian p *ᵥ f = 0` exists if and only if
`f` is alternating-sign balanced; when it exists, it is uniquely given by
`p i = altPrefixSum f i / f i`. -/
theorem exists_walkLaplacian_mulVec_eq_zero_iff {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_ne : ∀ i, f i ≠ 0) :
    (∃ p : Fin (m + 1) → ℝ, p 0 = 1 ∧ p (Fin.last m) = 0 ∧ walkLaplacian p *ᵥ f = 0) ↔
      IsAltSignBalanced f := by
  constructor
  · rintro ⟨p, hp0, _, hL⟩; exact ((walkLaplacian_mulVec_eq_zero_iff hp0).mp hL).1
  · intro hf_bal
    have hp0 : altPrefixSum f 0 / f 0 = 1 := by rw [altPrefixSum_zero, div_self (hf_ne 0)]
    refine ⟨fun i ↦ altPrefixSum f i / f i, hp0, ?_, ?_⟩
    · dsimp only; rw [hf_bal.altPrefixSum_last, zero_div]
    · exact (walkLaplacian_mulVec_eq_zero_iff hp0).mpr ⟨hf_bal, fun i ↦ mul_div_cancel₀ _ (hf_ne i)⟩
/-- If `f` is strictly positive and all alternating prefix sums `altPrefixSum f i` (equivalently
all adjacent means) are nonnegative, then every step weight `altPrefixSum f i / f i` lies in
`[0, 1]`. -/
theorem stepProb_mem_Icc_of_nonneg_altPrefixSum {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_pos : ∀ i, 0 < f i) (hA : ∀ i, 0 ≤ altPrefixSum f i) (i : Fin (m + 1)) :
    altPrefixSum f i / f i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (hA i) (hf_pos i).le, (div_le_one (hf_pos i)).mpr ?_⟩
  refine Fin.cases (by rw [altPrefixSum_zero]) (fun j ↦ ?_) i
  rw [altPrefixSum_succ]; linarith [hA j.castSucc]

end WalkLaplacian

/-! ### Section 3: Discrete Derivative, Score Sequence, and Fisher Information -/

section ScoreAndFisher

/-- The discrete derivative `∂f i = 4 * altPrefixSum f i - 2 * f i` of `f : Fin (m + 1) → ℝ`. -/
noncomputable def discreteDeriv {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  4 * altPrefixSum f i - 2 * f i
/-- Definitional unfolding of `discreteDeriv`. -/
lemma discreteDeriv_def {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    discreteDeriv f i = 4 * altPrefixSum f i - 2 * f i := by rfl
/-- In terms of adjacent means, `discreteDeriv f i = adjMeanSeq f i - adjMeanSeq f (i - 1)`. -/
theorem discreteDeriv_eq_sub_adjMeanSeq {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    discreteDeriv f i = adjMeanSeq f (i : ℤ) - adjMeanSeq f ((i : ℤ) - 1) := by
  have havg := adjMeanSeq_avg f i; have hcur := adjMeanSeq_apply_fin f i
  rw [discreteDeriv_def]; linarith
/-- The Stein-type discrete score sequence `s_i = 2 - 4 * altPrefixSum f i / f i` of `f`. -/
noncomputable def discreteScore {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  2 - 4 * altPrefixSum f i / f i
/-- Definitional unfolding of `discreteScore`. -/
lemma discreteScore_def {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    discreteScore f i = 2 - 4 * altPrefixSum f i / f i := by rfl
/-- Fundamental relation `f i * discreteScore f i = -discreteDeriv f i` whenever `f i ≠ 0`. -/
theorem mul_discreteScore_eq_neg_discreteDeriv {m : ℕ} {f : Fin (m + 1) → ℝ} {i : Fin (m + 1)}
    (hfi : f i ≠ 0) : f i * discreteScore f i = -discreteDeriv f i := by
  rw [discreteScore_def, discreteDeriv_def]; field_simp [hfi]; ring
/-- The score at index `0` equals `-2` whenever `f 0 ≠ 0`. -/
theorem discreteScore_zero {m : ℕ} {f : Fin (m + 1) → ℝ} (hf0 : f 0 ≠ 0) :
    discreteScore f 0 = -2 := by rw [discreteScore_def, altPrefixSum_zero]; field_simp [hf0]; ring
/-- Under alternating-sign balance, the score at `Fin.last m` equals `2` whenever
`f (Fin.last m) ≠ 0`. -/
theorem discreteScore_last {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_bal : IsAltSignBalanced f) (hfm : f (Fin.last m) ≠ 0) :
    discreteScore f (Fin.last m) = 2 := by
  rw [discreteScore_def, hf_bal.altPrefixSum_last]; field_simp [hfm]; ring
/-- Expression of the discrete score in terms of adjacent means. -/
theorem discreteScore_eq_adjMeanSeq {m : ℕ} {f : Fin (m + 1) → ℝ} {i : Fin (m + 1)}
    (hfi : f i ≠ 0) :
    discreteScore f i =
      2 * (adjMeanSeq f ((i : ℤ) - 1) - adjMeanSeq f (i : ℤ)) /
        (adjMeanSeq f ((i : ℤ) - 1) + adjMeanSeq f (i : ℤ)) := by
  have havg := adjMeanSeq_avg f i
  have hsum_ne : adjMeanSeq f ((i : ℤ) - 1) + adjMeanSeq f (i : ℤ) ≠ 0 := by
    intro h0; apply hfi; linarith
  have hmul := mul_discreteScore_eq_neg_discreteDeriv hfi
  rw [discreteDeriv_eq_sub_adjMeanSeq] at hmul
  rw [eq_div_iff hsum_ne, show adjMeanSeq f ((i : ℤ) - 1) + adjMeanSeq f (i : ℤ) = 2 * f i by
    linarith]; linarith
/-- Adjacent score-weight identity `(2 + s_{i+1}) * f_{i+1} = (2 - s_i) * f_i`. -/
theorem add_two_mul_succ_eq_sub_two_mul_castSucc {m : ℕ} {f : Fin (m + 1) → ℝ} (i : Fin m)
    (hc : f i.castSucc ≠ 0) (hs : f i.succ ≠ 0) :
    (2 + discreteScore f i.succ) * f i.succ =
      (2 - discreteScore f i.castSucc) * f i.castSucc := by
  have h1 := mul_discreteScore_eq_neg_discreteDeriv hc
  have h2 := mul_discreteScore_eq_neg_discreteDeriv hs
  rw [discreteDeriv_def] at h1 h2; linarith [altPrefixSum_succ f i]
/-- Adjacent probability ratio in terms of the discrete score sequence. -/
theorem div_succ_castSucc_eq_discreteScore {m : ℕ} {f : Fin (m + 1) → ℝ} (i : Fin m)
    (hc : f i.castSucc ≠ 0) (hs : f i.succ ≠ 0) (hden : 2 + discreteScore f i.succ ≠ 0) :
    f i.succ / f i.castSucc =
      (2 - discreteScore f i.castSucc) / (2 + discreteScore f i.succ) := by
  rw [div_eq_div_iff hc hden]; linarith [add_two_mul_succ_eq_sub_two_mul_castSucc i hc hs]
/-- If a strictly positive balanced sequence has a monotone discrete score sequence, then its
adjacent probability ratios `f (i + 1) / f i` are antitone. -/
theorem antitone_div_of_monotone_discreteScore {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_pos : ∀ i, 0 < f i) (hf_bal : IsAltSignBalanced f) (hmono : Monotone (discreteScore f)) :
    Antitone (fun i : Fin m ↦ f i.succ / f i.castSucc) := by
  have hbounds : ∀ k : Fin (m + 1), -2 ≤ discreteScore f k ∧ discreteScore f k ≤ 2 := fun k ↦
    ⟨by rw [← discreteScore_zero (hf_pos 0).ne']; exact hmono (Fin.zero_le k),
     by rw [← discreteScore_last hf_bal (hf_pos _).ne']; exact hmono (Fin.le_last k)⟩
  have hden_pos : ∀ k : Fin m, 0 < 2 + discreteScore f k.succ := fun k ↦ by
    refine lt_of_le_of_ne (by linarith [(hbounds k.succ).1]) fun heq ↦ ?_
    have hrel := add_two_mul_succ_eq_sub_two_mul_castSucc k (hf_pos _).ne' (hf_pos _).ne'
    have hkc : 2 - discreteScore f k.castSucc = 0 :=
      (mul_eq_zero.mp (by rw [← hrel, ← heq, zero_mul])).resolve_right (hf_pos _).ne'
    linarith [hmono (Fin.castSucc_le_succ k)]
  intro i j hij; dsimp only
  rw [div_succ_castSucc_eq_discreteScore i (hf_pos _).ne' (hf_pos _).ne' (hden_pos i).ne',
      div_succ_castSucc_eq_discreteScore j (hf_pos _).ne' (hf_pos _).ne' (hden_pos j).ne']
  exact div_le_div₀ (by linarith [(hbounds i.castSucc).2])
    (by linarith [hmono (show i.castSucc ≤ j.castSucc from hij)])
    (hden_pos i) (by linarith [hmono (show i.succ ≤ j.succ from Fin.succ_le_succ_iff.mpr hij)])
/-- A strictly positive alternating-sign balanced sequence with monotone discrete score sequence is
logarithmically concave: `f i * f (i + 2) ≤ (f (i + 1))^2`. -/
theorem logConcave_of_monotone_discreteScore {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_pos : ∀ i, 0 < f i) (hf_bal : IsAltSignBalanced f) (hmono : Monotone (discreteScore f))
    {i : ℕ} (hi : i + 2 ≤ m) :
    f ⟨i, by omega⟩ * f ⟨i + 2, by omega⟩ ≤ f ⟨i + 1, by omega⟩ ^ 2 := by
  let a : Fin m := ⟨i, by omega⟩; let b : Fin m := ⟨i + 1, by omega⟩
  have hanti : f b.succ / f b.castSucc ≤ f a.succ / f a.castSucc :=
    antitone_div_of_monotone_discreteScore hf_pos hf_bal hmono (by simp [a, b])
  have hmul := (div_le_div_iff₀ (hf_pos b.castSucc) (hf_pos a.castSucc)).mp hanti
  change f ⟨i + 2, by omega⟩ * f ⟨i, by omega⟩ ≤ f ⟨i + 1, by omega⟩ * f ⟨i + 1, by omega⟩ at hmul
  nlinarith
/-- Discrete integration-by-parts identity (zeroth moment): under alternating-sign balance, the
discrete derivative sums to zero. -/
theorem sum_discreteDeriv_eq_zero {m : ℕ} {f : Fin (m + 1) → ℝ} (hf : IsAltSignBalanced f) :
    ∑ i : Fin (m + 1), discreteDeriv f i = 0 := by
  simp_rw [discreteDeriv_def, sum_sub_distrib, ← mul_sum]; linarith [two_mul_sum_altPrefixSum hf]
/-- Zeroth-moment Stein identity: `∑ i, f i * discreteScore f i = 0` under alternating-sign
balance and nonvanishing `f`. -/
theorem sum_mul_discreteScore_eq_zero {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_ne : ∀ i, f i ≠ 0) (hf_bal : IsAltSignBalanced f) :
    ∑ i : Fin (m + 1), f i * discreteScore f i = 0 := by
  simp_rw [mul_discreteScore_eq_neg_discreteDeriv (hf_ne _), sum_neg_distrib,
    sum_discreteDeriv_eq_zero hf_bal, neg_zero]
/-- Discrete integration-by-parts identity (first moment): under alternating-sign balance,
`∑ i, i * (-discreteDeriv f i) = ∑ i, f i`. -/
theorem sum_coe_mul_neg_discreteDeriv {m : ℕ} {f : Fin (m + 1) → ℝ} (hf : IsAltSignBalanced f) :
    ∑ i : Fin (m + 1), (i : ℝ) * (-discreteDeriv f i) = ∑ i : Fin (m + 1), f i := by
  have h1 : ∑ i : Fin (m + 1), (i : ℝ) * (-discreteDeriv f i) =
      ∑ i : Fin (m + 1), (i : ℝ) * adjMeanSeq f ((i : ℤ) - 1) -
        ∑ i : Fin (m + 1), (i : ℝ) * adjMeanSeq f (i : ℤ) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [discreteDeriv_eq_sub_adjMeanSeq]; ring
  have hlast : adjMeanSeq f ((Fin.last m : Fin (m + 1)) : ℤ) = 0 := by
    rw [adjMeanSeq_apply_fin, hf.altPrefixSum_last, mul_zero]
  rw [h1, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.val_zero, Nat.cast_zero, zero_mul,
    zero_add, hlast, mul_zero, add_zero, ← sum_sub_distrib]
  have hstep : ∑ j : Fin m,
      (((j.succ : ℕ) : ℝ) * adjMeanSeq f (((j.succ : Fin (m + 1)) : ℤ) - 1) -
        ((j.castSucc : ℕ) : ℝ) * adjMeanSeq f ((j.castSucc : Fin (m + 1)) : ℤ)) =
      ∑ j : Fin m, adjMeanSeq f ((j.castSucc : Fin (m + 1)) : ℤ) :=
    sum_congr rfl fun j _ ↦ by
      rw [show ((j.succ : Fin (m + 1)) : ℤ) - 1 = ((j.castSucc : Fin (m + 1)) : ℤ) by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega,
        Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  rw [hstep, ← sum_adjMeanSeq hf, Fin.sum_univ_castSucc, hlast, add_zero]
/-- First-moment Stein identity: `∑ i, i * f i * discreteScore f i = ∑ i, f i` under
alternating-sign balance and nonvanishing `f`. -/
theorem sum_coe_mul_mul_discreteScore {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_ne : ∀ i, f i ≠ 0) (hf_bal : IsAltSignBalanced f) :
    ∑ i : Fin (m + 1), (i : ℝ) * f i * discreteScore f i = ∑ i : Fin (m + 1), f i := by
  simp_rw [mul_assoc, mul_discreteScore_eq_neg_discreteDeriv (hf_ne _)]
  exact sum_coe_mul_neg_discreteDeriv hf_bal
/-- The *discrete Fisher information* `J(f) = ∑ i, f i * (discreteScore f i)^2` of `f`. -/
noncomputable def discreteFisherInfo {m : ℕ} (f : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin (m + 1), f i * discreteScore f i ^ 2
/-- Definitional unfolding of `discreteFisherInfo`. -/
lemma discreteFisherInfo_def {m : ℕ} (f : Fin (m + 1) → ℝ) :
    discreteFisherInfo f = ∑ i : Fin (m + 1), f i * discreteScore f i ^ 2 := by rfl
/-- Equivalent derivative-quotient formula `J(f) = ∑ i, (discreteDeriv f i)^2 / f i`. -/
theorem discreteFisherInfo_eq_sum_discreteDeriv_sq_div {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_ne : ∀ i, f i ≠ 0) :
    discreteFisherInfo f = ∑ i : Fin (m + 1), discreteDeriv f i ^ 2 / f i := by
  rw [discreteFisherInfo_def]; refine sum_congr rfl fun i _ ↦ ?_
  have hsq : discreteDeriv f i ^ 2 = f i ^ 2 * discreteScore f i ^ 2 := by
    calc discreteDeriv f i ^ 2 = (-discreteDeriv f i) ^ 2 := by ring
      _ = (f i * discreteScore f i) ^ 2 := by rw [mul_discreteScore_eq_neg_discreteDeriv (hf_ne i)]
      _ = f i ^ 2 * discreteScore f i ^ 2 := by ring
  rw [hsq]; field_simp [hf_ne i]
/-- Adjacent-means representation of the discrete Fisher information:
`J(f) = 2 * ∑ i, (x_{i-1} - x_i)^2 / (x_{i-1} + x_i)`. -/
theorem discreteFisherInfo_eq_two_mul_sum_adjMean {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_ne : ∀ i, f i ≠ 0) :
    discreteFisherInfo f =
      2 * ∑ i : Fin (m + 1),
        (adjMeanSeq f ((i : ℤ) - 1) - adjMeanSeq f (i : ℤ)) ^ 2 /
          (adjMeanSeq f ((i : ℤ) - 1) + adjMeanSeq f (i : ℤ)) := by
  rw [discreteFisherInfo_eq_sum_discreteDeriv_sq_div hf_ne, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have havg := adjMeanSeq_avg f i
  have hsum_ne : adjMeanSeq f ((i : ℤ) - 1) + adjMeanSeq f (i : ℤ) ≠ 0 := by
    intro h0; apply hf_ne i; linarith
  rw [discreteDeriv_eq_sub_adjMeanSeq, ← havg]; field_simp [hsum_ne]; ring
/-- Nonnegativity of discrete Fisher information for nonnegative sequences. -/
theorem discreteFisherInfo_nonneg {m : ℕ} {f : Fin (m + 1) → ℝ} (hf_nn : ∀ i, 0 ≤ f i) :
    0 ≤ discreteFisherInfo f := sum_nonneg fun i _ ↦ mul_nonneg (hf_nn i) (sq_nonneg _)
/-- The `i = 0` term alone gives `4 * f 0 ≤ discreteFisherInfo f` for strictly positive `f`. -/
theorem four_mul_head_le_discreteFisherInfo {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_pos : ∀ i, 0 < f i) : 4 * f 0 ≤ discreteFisherInfo f := by
  rw [discreteFisherInfo_def,
    show 4 * f 0 = f 0 * discreteScore f 0 ^ 2 by rw [discreteScore_zero (hf_pos 0).ne']; ring]
  exact single_le_sum (fun i _ ↦ mul_nonneg (hf_pos i).le (sq_nonneg _)) (mem_univ 0)
/-- Strict positivity of discrete Fisher information for every strictly positive sequence. -/
theorem discreteFisherInfo_pos {m : ℕ} {f : Fin (m + 1) → ℝ} (hf_pos : ∀ i, 0 < f i) :
    0 < discreteFisherInfo f :=
  lt_of_lt_of_le (by linarith [hf_pos 0]) (four_mul_head_le_discreteFisherInfo hf_pos)
/-- Bernoulli(1/2) adjacent-mean lift of an arbitrary finite sequence `x : Fin m → ℝ` to a
sequence on `Fin (m + 1)` given by `i ↦ (x (i - 1) + x i) / 2` (with zero boundary values). -/
noncomputable def bernoulliLift {m : ℕ} (x : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  ((if h : 0 < (i : ℕ) then x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
    (if h : (i : ℕ) < m then x ⟨(i : ℕ), h⟩ else 0)) / 2
/-- Definitional unfolding of `bernoulliLift`. -/
lemma bernoulliLift_def {m : ℕ} (x : Fin m → ℝ) (i : Fin (m + 1)) :
    bernoulliLift x i =
      ((if h : 0 < (i : ℕ) then x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h : (i : ℕ) < m then x ⟨(i : ℕ), h⟩ else 0)) / 2 := by rfl
private lemma bernoulliLift_avg_ext {m : ℕ} (x : Fin m → ℝ) (i : Fin (m + 1)) :
    bernoulliLift x i =
      ((if h : 0 ≤ (i : ℤ) - 1 ∧ (i : ℤ) - 1 < (m : ℤ) then
          x ⟨((i : ℤ) - 1).toNat, by omega⟩ else 0) +
        (if h : 0 ≤ (i : ℤ) ∧ (i : ℤ) < (m : ℤ) then
          x ⟨(i : ℤ).toNat, by omega⟩ else 0)) / 2 := by
  rw [bernoulliLift_def]; congr 1; congr 1
  · by_cases h : 0 < (i : ℕ)
    · rw [dite_eq_left h, dite_eq_left (by omega : 0 ≤ (i : ℤ) - 1 ∧ (i : ℤ) - 1 < m)]
      congr 1; ext; dsimp only; omega
    · rw [dite_eq_right (fun h' ↦ absurd h' h), dite_eq_right (fun h' ↦ by omega)]
  · by_cases h : (i : ℕ) < m
    · rw [dite_eq_left h, dite_eq_left (by omega : 0 ≤ (i : ℤ) ∧ (i : ℤ) < m)]; rfl
    · rw [dite_eq_right (fun h' ↦ absurd h' h), dite_eq_right (fun h' ↦ by omega)]
/-- The Bernoulli lift of any sequence automatically satisfies alternating-sign balance. -/
theorem isAltSignBalanced_bernoulliLift {m : ℕ} (x : Fin m → ℝ) :
    IsAltSignBalanced (bernoulliLift x) := by
  rw [isAltSignBalanced_iff_exists_adjMean]
  exact ⟨fun k ↦ if h : 0 ≤ k ∧ k < (m : ℤ) then x ⟨k.toNat, by omega⟩ else 0,
    fun k hk ↦ dite_eq_right (fun h' ↦ by omega), bernoulliLift_avg_ext x⟩
/-- The adjacent-mean sequence of `bernoulliLift x` recovers `x` on `{0, ..., m - 1}`. -/
theorem adjMeanSeq_bernoulliLift {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    adjMeanSeq (bernoulliLift x) (j : ℤ) = x j := by
  let y : ℤ → ℝ := fun k ↦ if h : 0 ≤ k ∧ k < (m : ℤ) then x ⟨k.toNat, by omega⟩ else 0
  have heq := adjMeanSeq_eq_of_avg (f := bernoulliLift x) (x := y)
    (fun k hk ↦ dite_eq_right (fun h' ↦ by omega)) (bernoulliLift_avg_ext x) j.castSucc
  change y (j : ℤ) = adjMeanSeq (bernoulliLift x) (j : ℤ) at heq
  rw [← heq]; dsimp only [y]
  rw [dite_eq_left (by omega : 0 ≤ (j : ℤ) ∧ (j : ℤ) < m)]; rfl
/-- The Bernoulli lift preserves total mass: `∑ i, bernoulliLift x i = ∑ j, x j`. -/
theorem sum_bernoulliLift {m : ℕ} (x : Fin m → ℝ) :
    ∑ i : Fin (m + 1), bernoulliLift x i = ∑ j : Fin m, x j := by
  rw [← sum_adjMeanSeq (isAltSignBalanced_bernoulliLift x), Fin.sum_univ_castSucc,
    adjMeanSeq_apply_fin, (isAltSignBalanced_bernoulliLift x).altPrefixSum_last, mul_zero, add_zero]
  exact sum_congr rfl fun j _ ↦ adjMeanSeq_bernoulliLift x j
/-- The Bernoulli lift of a strictly positive sequence on `Fin m` (`1 ≤ m`) is strictly positive. -/
theorem bernoulliLift_pos {m : ℕ} {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) (hm : 1 ≤ m)
    (i : Fin (m + 1)) : 0 < bernoulliLift x i := by
  rw [bernoulliLift_def]
  by_cases h1 : 0 < (i : ℕ)
  · by_cases h2 : (i : ℕ) < m
    · rw [dite_eq_left h1, dite_eq_left h2]
      linarith [hx ⟨(i : ℕ) - 1, by omega⟩, hx ⟨(i : ℕ), h2⟩]
    · rw [dite_eq_left h1, dite_eq_right (fun h' ↦ absurd h' h2)]
      linarith [hx ⟨(i : ℕ) - 1, by omega⟩]
  · have h2 : (i : ℕ) < m := by omega
    rw [dite_eq_right (fun h' ↦ absurd h' h1), dite_eq_left h2]; linarith [hx ⟨(i : ℕ), h2⟩]
/-- Discrete Fisher information of `bernoulliLift x` in terms of finite differences of `x`. -/
theorem discreteFisherInfo_bernoulliLift {m : ℕ} {x : Fin m → ℝ} (hx : ∀ j, 0 < x j)
    (hm : 1 ≤ m) :
    discreteFisherInfo (bernoulliLift x) =
      2 * ∑ i : Fin (m + 1),
        ((if h : 0 < (i : ℕ) then x ⟨(i : ℕ) - 1, by omega⟩ else 0) -
          (if h : (i : ℕ) < m then x ⟨(i : ℕ), h⟩ else 0)) ^ 2 /
        ((if h : 0 < (i : ℕ) then x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
          (if h : (i : ℕ) < m then x ⟨(i : ℕ), h⟩ else 0)) := by
  rw [discreteFisherInfo_eq_two_mul_sum_adjMean (fun i ↦ (bernoulliLift_pos hx hm i).ne')]
  congr 1; refine sum_congr rfl fun i _ ↦ ?_
  have hprev : adjMeanSeq (bernoulliLift x) ((i : ℤ) - 1) =
      if h : 0 < (i : ℕ) then x ⟨(i : ℕ) - 1, by omega⟩ else 0 := by
    by_cases h : 0 < (i : ℕ)
    · rw [dite_eq_left h, ← adjMeanSeq_bernoulliLift x ⟨(i : ℕ) - 1, by omega⟩]
      congr 1; simp; omega
    · rw [dite_eq_right (fun h' ↦ absurd h' h)]; exact adjMeanSeq_eq_zero_of_lt_zero _ (by omega)
  have hcur : adjMeanSeq (bernoulliLift x) (i : ℤ) =
      if h : (i : ℕ) < m then x ⟨(i : ℕ), h⟩ else 0 := by
    by_cases h : (i : ℕ) < m
    · rw [dite_eq_left h, ← adjMeanSeq_bernoulliLift x ⟨(i : ℕ), h⟩]
    · rw [dite_eq_right (fun h' ↦ absurd h' h)]
      have hi : i = Fin.last m := by ext; simp; omega
      subst hi
      rw [adjMeanSeq_apply_fin, (isAltSignBalanced_bernoulliLift x).altPrefixSum_last, mul_zero]
  rw [hprev, hcur]

end ScoreAndFisher

/-! ### Section 4: Fair Binomial Distribution and Moments -/

section FairBinomial

/-- The mean `∑ i, i * f i` of a sequence `f : Fin (m + 1) → ℝ`. -/
noncomputable def discreteMean {m : ℕ} (f : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin (m + 1), (i : ℝ) * f i
/-- Definitional unfolding of `discreteMean`. -/
lemma discreteMean_def {m : ℕ} (f : Fin (m + 1) → ℝ) :
    discreteMean f = ∑ i : Fin (m + 1), (i : ℝ) * f i := by rfl
/-- The variance `∑ i, f i * (i - discreteMean f)^2` of a sequence `f : Fin (m + 1) → ℝ`. -/
noncomputable def discreteVar {m : ℕ} (f : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin (m + 1), f i * ((i : ℝ) - discreteMean f) ^ 2
/-- Definitional unfolding of `discreteVar`. -/
lemma discreteVar_def {m : ℕ} (f : Fin (m + 1) → ℝ) :
    discreteVar f = ∑ i : Fin (m + 1), f i * ((i : ℝ) - discreteMean f) ^ 2 := by rfl
/-- The fair binomial probability mass function `B(m, 1/2)` on `Fin (m + 1)`:
`i ↦ (m.choose i) * 2⁻¹^m`. -/
noncomputable def fairBinomPMF (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  (m.choose i : ℝ) * (2 : ℝ)⁻¹ ^ m
/-- Definitional unfolding of `fairBinomPMF`. -/
lemma fairBinomPMF_def (m : ℕ) (i : Fin (m + 1)) :
    fairBinomPMF m i = (m.choose i : ℝ) * (2 : ℝ)⁻¹ ^ m := by rfl
/-- Every probability in `fairBinomPMF m` is strictly positive. -/
theorem fairBinomPMF_pos (m : ℕ) (i : Fin (m + 1)) : 0 < fairBinomPMF m i := by
  rw [fairBinomPMF_def]
  have hc : (0 : ℝ) < (m.choose i : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ i.isLt))
  positivity
/-- The fair binomial probabilities sum to `1`. -/
theorem sum_fairBinomPMF (m : ℕ) : ∑ i : Fin (m + 1), fairBinomPMF m i = 1 := by
  simp_rw [fairBinomPMF_def, ← sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (m.choose k : ℝ)) (m + 1), ← Nat.cast_sum,
    Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
/-- For `1 ≤ m`, the fair binomial distribution `B(m, 1/2)` is alternating-sign balanced. -/
theorem isAltSignBalanced_fairBinomPMF {m : ℕ} (hm : 1 ≤ m) :
    IsAltSignBalanced (fairBinomPMF m) := by
  rw [isAltSignBalanced_iff, altSignSum_def]
  have h : ∑ i : Fin (m + 1), (-1 : ℝ) ^ (i : ℕ) * fairBinomPMF m i =
      (∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ)) * (2 : ℝ)⁻¹ ^ m := by
    rw [sum_mul, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ (-1 : ℝ) ^ k * (m.choose k : ℝ) * (2 : ℝ)⁻¹ ^ m) (m + 1)]
    exact sum_congr rfl fun i _ ↦ by simp only [fairBinomPMF_def]; ring
  rw [h]
  have hbin : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) = ((-1 : ℝ) + 1) ^ m := by
    rw [add_pow]; exact sum_congr rfl fun _ _ ↦ by simp
  rw [hbin, neg_add_cancel, zero_pow (by omega), zero_mul]
/-- Closed form for the alternating prefix sum of `fairBinomPMF m` when `1 ≤ m`:
`altPrefixSum (fairBinomPMF m) i = ((m - 1).choose i) * 2⁻¹^m`. -/
theorem altPrefixSum_fairBinomPMF {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) :
    altPrefixSum (fairBinomPMF m) i = ((m - 1).choose i : ℝ) * (2 : ℝ)⁻¹ ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one]
  refine Fin.induction (by rw [altPrefixSum_zero, fairBinomPMF_def]; simp) (fun j ih ↦ ?_) i
  rw [altPrefixSum_succ, ih, fairBinomPMF_def, Fin.val_succ, Fin.val_castSucc,
    Nat.choose_succ_succ, Nat.cast_add]; ring
/-- Step probability formula for the fair binomial distribution `B(m, 1/2)` (`1 ≤ m`):
`altPrefixSum (fairBinomPMF m) i / fairBinomPMF m i = 1 - i / m`. -/
theorem altPrefixSum_div_fairBinomPMF {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) :
    altPrefixSum (fairBinomPMF m) i / fairBinomPMF m i = 1 - (i : ℝ) / (m : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [altPrefixSum_fairBinomPMF (by omega), fairBinomPMF_def, Nat.succ_sub_one]
  have h2 : ((2 : ℝ)⁻¹ ^ n.succ) ≠ 0 := by positivity
  have hc : (n.succ.choose i : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ i.isLt))).ne'
  have hm0 : (n.succ : ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ h2]
  have hnat : n.succ * n.choose i = (n.succ - i) * n.succ.choose i := by
    by_cases hlt : (i : ℕ) ≤ n
    · have h1 := Nat.add_one_mul_choose_eq n (n - i)
      rw [show n - i + 1 = n.succ - i by omega, Nat.choose_symm hlt,
        Nat.choose_symm (show (i : ℕ) ≤ n.succ by omega)] at h1
      linarith
    · have hi : (i : ℕ) = n.succ := by omega
      rw [hi, Nat.choose_eq_zero_of_lt (by omega), mul_zero, Nat.sub_self, zero_mul]
  have hreal : (n.succ : ℝ) * (n.choose i : ℝ) =
      ((n.succ : ℝ) - (i : ℝ)) * (n.succ.choose i : ℝ) := by
    have h := congrArg (fun k : ℕ ↦ (k : ℝ)) hnat
    simp only [Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt_succ i.isLt)] at h; exact h
  field_simp [hc, hm0]; linarith
/-- The discrete score of `fairBinomPMF m` (`1 ≤ m`) is linear:
`discreteScore (fairBinomPMF m) i = (4 / m) * (i - m / 2)`. -/
theorem discreteScore_fairBinomPMF {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) :
    discreteScore (fairBinomPMF m) i = (4 / (m : ℝ)) * ((i : ℝ) - (m : ℝ) / 2) := by
  rw [discreteScore_def, mul_div_assoc, altPrefixSum_div_fairBinomPMF hm i]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm0]; ring
/-- The mean of `fairBinomPMF m` is `m / 2`. -/
theorem discreteMean_fairBinomPMF (m : ℕ) : discreteMean (fairBinomPMF m) = (m : ℝ) / 2 := by
  have hrev : discreteMean (fairBinomPMF m) =
      ∑ i : Fin (m + 1), ((Fin.rev i : ℕ) : ℝ) * fairBinomPMF m (Fin.rev i) :=
    (Equiv.sum_comp Fin.revPerm (fun i : Fin (m + 1) ↦ (i : ℝ) * fairBinomPMF m i)).symm
  have hsymm : ∀ i : Fin (m + 1), fairBinomPMF m (Fin.rev i) = fairBinomPMF m i := fun i ↦ by
    simp only [fairBinomPMF_def, Fin.val_rev]
    rw [show m + 1 - ((i : ℕ) + 1) = m - (i : ℕ) by omega,
      Nat.choose_symm (Nat.le_of_lt_succ i.isLt)]
  have h2 : 2 * discreteMean (fairBinomPMF m) = (m : ℝ) := by
    calc 2 * discreteMean (fairBinomPMF m)
        = discreteMean (fairBinomPMF m) +
            ∑ i : Fin (m + 1), ((Fin.rev i : ℕ) : ℝ) * fairBinomPMF m (Fin.rev i) := by
          rw [← hrev]; ring
      _ = ∑ i : Fin (m + 1), (((i : ℝ) + ((Fin.rev i : ℕ) : ℝ)) * fairBinomPMF m i) := by
          rw [discreteMean_def, ← sum_add_distrib]
          exact sum_congr rfl fun i _ ↦ by rw [hsymm i]; ring
      _ = (m : ℝ) * ∑ i : Fin (m + 1), fairBinomPMF m i := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ ↦ by
            rw [show (i : ℝ) + ((Fin.rev i : ℕ) : ℝ) = (m : ℝ) by
              rw [Fin.val_rev]; norm_cast; omega]
      _ = (m : ℝ) := by rw [sum_fairBinomPMF, mul_one]
  linarith
/-- The variance of `fairBinomPMF m` is `m / 4`. -/
theorem discreteVar_fairBinomPMF (m : ℕ) : discreteVar (fairBinomPMF m) = (m : ℝ) / 4 := by
  by_cases hm : m = 0
  · subst hm; simp [discreteVar_def, discreteMean_fairBinomPMF]
  · have hm1 : 1 ≤ m := by omega
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have h1 := sum_coe_mul_mul_discreteScore (fun i ↦ (fairBinomPMF_pos m i).ne')
      (isAltSignBalanced_fairBinomPMF hm1)
    have h0 := sum_mul_discreteScore_eq_zero (fun i ↦ (fairBinomPMF_pos m i).ne')
      (isAltSignBalanced_fairBinomPMF hm1)
    rw [sum_fairBinomPMF] at h1
    have hdiff : ∑ i : Fin (m + 1),
        ((i : ℝ) - (m : ℝ) / 2) * fairBinomPMF m i * discreteScore (fairBinomPMF m) i = 1 := by
      have hexp : ∀ i : Fin (m + 1),
          ((i : ℝ) - (m : ℝ) / 2) * fairBinomPMF m i * discreteScore (fairBinomPMF m) i =
            (i : ℝ) * fairBinomPMF m i * discreteScore (fairBinomPMF m) i -
              ((m : ℝ) / 2) * (fairBinomPMF m i * discreteScore (fairBinomPMF m) i) :=
        fun _ ↦ by ring
      simp_rw [hexp, sum_sub_distrib, ← mul_sum, h1, h0, mul_zero, sub_zero]
    have hvar : (4 / (m : ℝ)) * discreteVar (fairBinomPMF m) = 1 := by
      rw [discreteVar_def, discreteMean_fairBinomPMF, mul_sum, ← hdiff]
      exact sum_congr rfl fun i _ ↦ by rw [discreteScore_fairBinomPMF hm1 i]; ring
    field_simp [hm0] at hvar ⊢; linarith
/-- The discrete Fisher information of `fairBinomPMF m` (`1 ≤ m`) equals `4 / m`. -/
theorem discreteFisherInfo_fairBinomPMF {m : ℕ} (hm : 1 ≤ m) :
    discreteFisherInfo (fairBinomPMF m) = 4 / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [discreteFisherInfo_def]
  have h : ∑ i : Fin (m + 1), fairBinomPMF m i * discreteScore (fairBinomPMF m) i ^ 2 =
      (16 / (m : ℝ) ^ 2) * discreteVar (fairBinomPMF m) := by
    rw [discreteVar_def, discreteMean_fairBinomPMF, mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [discreteScore_fairBinomPMF hm i]; ring
  rw [h, discreteVar_fairBinomPMF]; field_simp [hm0]; ring

end FairBinomial

/-! ### Section 5: Discrete Cramér–Rao Bound and Binomial Rigidity -/

section CramerRao

/-- Quadratic defect identity for the discrete Cramér–Rao inequality: for any `c : ℝ`,
`∑ i, f i * (s i - c * (i - μ))^2 = J(f) - 2 * c + c^2 * Var(f)`. -/
theorem sum_mul_sub_linear_sq {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_ne : ∀ i, f i ≠ 0) (hf_sum : ∑ i, f i = 1) (hf_bal : IsAltSignBalanced f) (c : ℝ) :
    ∑ i : Fin (m + 1), f i * (discreteScore f i - c * ((i : ℝ) - discreteMean f)) ^ 2 =
      discreteFisherInfo f - 2 * c + c ^ 2 * discreteVar f := by
  have hexp : ∀ i : Fin (m + 1),
      f i * (discreteScore f i - c * ((i : ℝ) - discreteMean f)) ^ 2 =
        f i * discreteScore f i ^ 2 - 2 * c * ((i : ℝ) * f i * discreteScore f i) +
        (2 * c * discreteMean f) * (f i * discreteScore f i) +
        c ^ 2 * (f i * ((i : ℝ) - discreteMean f) ^ 2) := fun _ ↦ by ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [← discreteFisherInfo_def, ← discreteVar_def,
    sum_coe_mul_mul_discreteScore hf_ne hf_bal, hf_sum,
    sum_mul_discreteScore_eq_zero hf_ne hf_bal]; ring
/-- Every strictly positive alternating-sign balanced probability mass function has strictly
positive variance. -/
theorem discreteVar_pos {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_pos : ∀ i, 0 < f i) (hf_bal : IsAltSignBalanced f) : 0 < discreteVar f := by
  have hm : 1 ≤ m := hf_bal.one_le_length hf_pos
  rw [discreteVar_def]
  have hnn : ∀ i : Fin (m + 1), 0 ≤ f i * ((i : ℝ) - discreteMean f) ^ 2 := fun i ↦
    mul_nonneg (hf_pos i).le (sq_nonneg _)
  by_cases h0 : (0 : ℝ) = discreteMean f
  · have hterm : 0 < f (Fin.last m) * (((Fin.last m : ℕ) : ℝ) - discreteMean f) ^ 2 := by
      rw [Fin.val_last, ← h0, sub_zero]
      exact mul_pos (hf_pos (Fin.last m)) (sq_pos_of_pos (Nat.cast_pos.mpr (by omega)))
    exact lt_of_lt_of_le hterm (single_le_sum (fun i _ ↦ hnn i) (mem_univ (Fin.last m)))
  · have hterm : 0 < f 0 * (((0 : Fin (m + 1)) : ℝ) - discreteMean f) ^ 2 :=
      mul_pos (hf_pos 0) (sq_pos_of_ne_zero (by simp [Ne.symm h0]))
    exact lt_of_lt_of_le hterm (single_le_sum (fun i _ ↦ hnn i) (mem_univ 0))
/-- Discrete Cramér–Rao inequality in product form: `1 ≤ discreteVar f * discreteFisherInfo f`. -/
theorem one_le_discreteVar_mul_discreteFisherInfo {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (hf_bal : IsAltSignBalanced f) :
    1 ≤ discreteVar f * discreteFisherInfo f := by
  have hv : 0 < discreteVar f := discreteVar_pos hf_pos hf_bal
  have hdef := sum_mul_sub_linear_sq (fun i ↦ (hf_pos i).ne') hf_sum hf_bal (discreteVar f)⁻¹
  have hnn : 0 ≤ discreteFisherInfo f - 2 * (discreteVar f)⁻¹ +
      (discreteVar f)⁻¹ ^ 2 * discreteVar f := by
    rw [← hdef]; exact sum_nonneg fun i _ ↦ mul_nonneg (hf_pos i).le (sq_nonneg _)
  have hinv : (discreteVar f)⁻¹ ≤ discreteFisherInfo f := by
    have hsimpl : discreteFisherInfo f - 2 * (discreteVar f)⁻¹ +
        (discreteVar f)⁻¹ ^ 2 * discreteVar f = discreteFisherInfo f - (discreteVar f)⁻¹ := by
      field_simp [hv.ne']; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinv hv.le
  rwa [mul_inv_cancel₀ hv.ne'] at hmul
/-- Discrete Cramér–Rao inequality: `(discreteVar f)⁻¹ ≤ discreteFisherInfo f`. -/
theorem inv_discreteVar_le_discreteFisherInfo {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (hf_bal : IsAltSignBalanced f) :
    (discreteVar f)⁻¹ ≤ discreteFisherInfo f := by
  rw [inv_le_iff_one_le_mul₀ (discreteVar_pos hf_pos hf_bal), mul_comm]
  exact one_le_discreteVar_mul_discreteFisherInfo hf_pos hf_sum hf_bal
/-- Exact binomial rigidity in the discrete Cramér–Rao bound: equality
`discreteFisherInfo f = (discreteVar f)⁻¹` holds if and only if `f = fairBinomPMF m`. -/
theorem discreteFisherInfo_eq_inv_discreteVar_iff {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) (hf_bal : IsAltSignBalanced f) :
    discreteFisherInfo f = (discreteVar f)⁻¹ ↔ f = fairBinomPMF m := by
  have hm : 1 ≤ m := hf_bal.one_le_length hf_pos
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro heq
    have hv : 0 < discreteVar f := discreteVar_pos hf_pos hf_bal
    have hsum0 : ∑ i : Fin (m + 1),
        f i * (discreteScore f i - (discreteVar f)⁻¹ * ((i : ℝ) - discreteMean f)) ^ 2 = 0 := by
      rw [sum_mul_sub_linear_sq (fun i ↦ (hf_pos i).ne') hf_sum hf_bal (discreteVar f)⁻¹, heq]
      field_simp [hv.ne']; ring
    have hlin : ∀ i : Fin (m + 1),
        discreteScore f i = (discreteVar f)⁻¹ * ((i : ℝ) - discreteMean f) := fun i ↦ by
      have hterm := (sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hf_pos j).le (sq_nonneg _)).mp hsum0 i (mem_univ i)
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (hf_pos i).ne')]
    have h0 := hlin 0; have hlast := hlin (Fin.last m)
    rw [discreteScore_zero (hf_pos 0).ne', Fin.val_zero, Nat.cast_zero, zero_sub] at h0
    rw [discreteScore_last hf_bal (hf_pos _).ne', Fin.val_last] at hlast
    have hinv : (discreteVar f)⁻¹ = 4 / (m : ℝ) := eq_div_of_mul_eq hm0 (by linarith)
    have hmean : discreteMean f = (m : ℝ) / 2 := by
      rw [hinv] at h0; field_simp [hm0] at h0; linarith
    have hrec : ∀ i : Fin (m + 1), f i = (m.choose i : ℝ) * f 0 := by
      refine Fin.induction (by simp) fun j ih ↦ ?_
      have hrel := add_two_mul_succ_eq_sub_two_mul_castSucc j (hf_pos _).ne' (hf_pos _).ne'
      rw [hlin j.succ, hlin j.castSucc, hinv, hmean, Fin.val_succ, Fin.val_castSucc,
        Nat.cast_add, Nat.cast_one] at hrel
      have hmul : (((j : ℕ) + 1 : ℕ) : ℝ) * f j.succ = ((m - (j : ℕ) : ℕ) : ℝ) * f j.castSucc := by
        rw [Nat.cast_sub (Nat.le_of_lt j.isLt), Nat.cast_add, Nat.cast_one]
        refine mul_left_cancel₀ (by positivity : (4 / (m : ℝ)) ≠ 0) ?_
        calc (4 / (m : ℝ)) * (((j : ℝ) + 1) * f j.succ)
            = (2 + 4 / (m : ℝ) * ((j : ℝ) + 1 - (m : ℝ) / 2)) * f j.succ := by
              field_simp [hm0]; ring
          _ = (2 - 4 / (m : ℝ) * ((j : ℝ) - (m : ℝ) / 2)) * f j.castSucc := hrel
          _ = (4 / (m : ℝ)) * (((m : ℝ) - (j : ℝ)) * f j.castSucc) := by field_simp [hm0]; ring
      have hc := congrArg (fun k : ℕ ↦ (k : ℝ)) (Nat.choose_succ_right_eq m j)
      simp only [Nat.cast_mul] at hc
      rw [ih, Fin.val_castSucc] at hmul
      apply mul_left_cancel₀ (by positivity : (((j : ℕ) + 1 : ℕ) : ℝ) ≠ 0)
      rw [hmul, Fin.val_succ, ← mul_assoc, mul_comm ((m - (j : ℕ) : ℕ) : ℝ), ← hc]; ring
    have hf0 : f 0 = (2 : ℝ)⁻¹ ^ m := by
      have hs : ∑ i : Fin (m + 1), (m.choose i : ℝ) * f 0 = 1 := by
        rw [← hf_sum]; exact sum_congr rfl fun i _ ↦ (hrec i).symm
      rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun k ↦ (m.choose k : ℝ)) (m + 1),
        ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat] at hs
      rw [inv_pow]; exact eq_inv_of_mul_eq_one_right (by linarith)
    ext i; rw [hrec i, hf0, fairBinomPMF_def]
  · rintro rfl; rw [discreteFisherInfo_fairBinomPMF hm, discreteVar_fairBinomPMF]; field_simp [hm0]
/-- Positive `[Nontrivial]` witness: `fairBinomPMF 1` on `Fin 2` is a strictly positive
alternating-sign balanced probability mass function. -/
theorem exists_isAltSignBalanced_pos_pmf :
    ∃ f : Fin 2 → ℝ, (∀ i, 0 < f i) ∧ ∑ i, f i = 1 ∧ IsAltSignBalanced f :=
  ⟨fairBinomPMF 1, fairBinomPMF_pos 1, sum_fairBinomPMF 1, isAltSignBalanced_fairBinomPMF le_rfl⟩
/-- Negative `[Nontrivial]` witness: the skewed distribution `(1/3, 2/3)` on `Fin 2` is a strictly
positive probability mass function failing `IsAltSignBalanced`. -/
theorem exists_not_isAltSignBalanced_pos_pmf :
    ∃ f : Fin 2 → ℝ, (∀ i, 0 < f i) ∧ ∑ i, f i = 1 ∧ ¬ IsAltSignBalanced f := by
  refine ⟨![(1 : ℝ) / 3, 2 / 3], fun i ↦ ?_, ?_, ?_⟩
  · match i with | ⟨0, _⟩ => norm_num | ⟨1, _⟩ => norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · rw [isAltSignBalanced_iff, altSignSum_def, Fin.sum_univ_two]; norm_num
/-- `[Nontrivial]` witness on `Fin 4` showing that a strictly positive alternating-sign balanced
probability mass function can have negative step weights `altPrefixSum f i / f i < 0`
(specifically `f = (3/8, 1/8, 1/8, 3/8)` has `altPrefixSum f 1 / f 1 = -2`). -/
theorem exists_balanced_pos_pmf_stepProb_neg :
    ∃ f : Fin 4 → ℝ, (∀ i, 0 < f i) ∧ ∑ i, f i = 1 ∧ IsAltSignBalanced f ∧
      ∃ i : Fin 4, altPrefixSum f i / f i < 0 := by
  let f : Fin 4 → ℝ := ![(3 : ℝ) / 8, 1 / 8, 1 / 8, 3 / 8]
  refine ⟨f, fun i ↦ ?_, ?_, ?_, ⟨1, ?_⟩⟩
  · match i with
    | ⟨0, _⟩ => norm_num [f] | ⟨1, _⟩ => norm_num [f]
    | ⟨2, _⟩ => norm_num [f] | ⟨3, _⟩ => norm_num [f]
  · simp [f, Fin.sum_univ_four]; norm_num
  · rw [isAltSignBalanced_iff, altSignSum_def, Fin.sum_univ_four]; simp [f]; norm_num
  · have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    rw [h1, altPrefixSum_succ, show (0 : Fin 3).castSucc = 0 from rfl, altPrefixSum_zero]
    simp [f]; norm_num
/-- `[Nontrivial]` witness on `Fin 4` where the discrete Cramér–Rao inequality is strict:
`(discreteVar f)⁻¹ < discreteFisherInfo f`. -/
theorem exists_inv_discreteVar_lt_discreteFisherInfo :
    ∃ f : Fin 4 → ℝ, (∀ i, 0 < f i) ∧ ∑ i, f i = 1 ∧ IsAltSignBalanced f ∧
      (discreteVar f)⁻¹ < discreteFisherInfo f := by
  obtain ⟨f, hf_pos, hf_sum, hf_bal, i, hneg⟩ := exists_balanced_pos_pmf_stepProb_neg
  have hne : f ≠ fairBinomPMF 3 := fun heq ↦ by
    rw [heq, altPrefixSum_div_fairBinomPMF (by omega) i] at hneg
    have hle : (i : ℝ) ≤ 3 := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
    linarith
  exact ⟨f, hf_pos, hf_sum, hf_bal,
    lt_of_le_of_ne (inv_discreteVar_le_discreteFisherInfo hf_pos hf_sum hf_bal)
      (Ne.symm (mt (discreteFisherInfo_eq_inv_discreteVar_iff hf_pos hf_sum hf_bal).mp hne))⟩

end CramerRao

/-! ### Section 6: Discrete Convolution and the Discrete Blachman–Stam Inequality -/

section Convolution

private abbrev convFiber {m n : ℕ} (k : Fin (m + n + 1)) : Finset (Fin (m + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun p : Fin (m + 1) × Fin (n + 1) ↦ (p.1 : ℕ) + (p.2 : ℕ) = k

/-- Discrete additive convolution of `f : Fin (m + 1) → ℝ` and `g : Fin (n + 1) → ℝ` on
`Fin (m + n + 1)`: `(f ∗ g) k = ∑_{i + j = k} f i * g j`. -/
noncomputable def discreteConv {m n : ℕ} (f : Fin (m + 1) → ℝ) (g : Fin (n + 1) → ℝ)
    (k : Fin (m + n + 1)) : ℝ :=
  ∑ p ∈ convFiber k, f p.1 * g p.2
/-- Definitional unfolding of `discreteConv`. -/
lemma discreteConv_def {m n : ℕ} (f : Fin (m + 1) → ℝ) (g : Fin (n + 1) → ℝ)
    (k : Fin (m + n + 1)) :
    discreteConv f g k =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) ↦ (p.1 : ℕ) + (p.2 : ℕ) = k),
        f p.1 * g p.2 := by rfl
private lemma sum_fiberwise_addFin {m n : ℕ} (F : Fin (m + 1) × Fin (n + 1) → ℝ) :
    ∑ k : Fin (m + n + 1), ∑ p ∈ convFiber k, F p =
      ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), F (i, j) := by
  let addFin : Fin (m + 1) × Fin (n + 1) → Fin (m + n + 1) := fun p ↦ ⟨p.1.1 + p.2.1, by omega⟩
  have hfilt : ∀ k : Fin (m + n + 1),
      convFiber k = Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) ↦ addFin p = k) := by
    intro k; ext p; simp [addFin, Fin.ext_iff]
  simp_rw [hfilt]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _), Fintype.sum_prod_type]
private lemma sum_filter_swap {m n : ℕ} (k : Fin (m + n + 1)) (F : Fin (m + 1) → Fin (n + 1) → ℝ) :
    ∑ p ∈ convFiber k, F p.1 p.2 =
      ∑ q ∈ convFiber (k.cast (by omega) : Fin (n + m + 1)), F q.2 q.1 := by
  refine sum_nbij Prod.swap ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap, Fin.val_cast] at hp ⊢
    omega
  · intro _ _ _ _ h; exact Prod.swap_injective h
  · intro q hq
    refine ⟨q.swap, ?_, Prod.swap_swap q⟩
    simp only [mem_coe, mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap,
      Fin.val_cast] at hq ⊢; omega
/-- Commutativity of `discreteConv` up to `Fin.cast`. -/
theorem discreteConv_comm {m n : ℕ} (f : Fin (m + 1) → ℝ) (g : Fin (n + 1) → ℝ)
    (k : Fin (m + n + 1)) : discreteConv f g k = discreteConv g f (k.cast (by omega)) := by
  rw [discreteConv_def, discreteConv_def, sum_filter_swap k (fun i j ↦ f i * g j)]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Positivity of `discreteConv f g` when both `f` and `g` are strictly positive. -/
theorem discreteConv_pos {m n : ℕ} {f : Fin (m + 1) → ℝ} {g : Fin (n + 1) → ℝ}
    (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 < g j) (k : Fin (m + n + 1)) : 0 < discreteConv f g k := by
  rw [discreteConv_def]
  let i₀ : Fin (m + 1) := ⟨min k.1 m, by omega⟩
  let j₀ : Fin (n + 1) := ⟨k.1 - min k.1 m, by omega⟩
  have hmem : (i₀, j₀) ∈ convFiber k := by simp only [mem_filter, mem_univ, true_and, i₀, j₀]; omega
  exact sum_pos' (fun p _ ↦ mul_nonneg (hf p.1).le (hg p.2).le)
    ⟨(i₀, j₀), hmem, mul_pos (hf i₀) (hg j₀)⟩
/-- Total mass of a discrete convolution is the product of the total masses. -/
theorem sum_discreteConv {m n : ℕ} (f : Fin (m + 1) → ℝ) (g : Fin (n + 1) → ℝ) :
    ∑ k : Fin (m + n + 1), discreteConv f g k =
      (∑ i : Fin (m + 1), f i) * (∑ j : Fin (n + 1), g j) := by
  simp_rw [discreteConv_def]; rw [sum_fiberwise_addFin (fun p ↦ f p.1 * g p.2), sum_mul_sum]
/-- Multiplicativity of the alternating-sign sum under discrete convolution. -/
theorem altSignSum_discreteConv {m n : ℕ} (f : Fin (m + 1) → ℝ) (g : Fin (n + 1) → ℝ) :
    altSignSum (discreteConv f g) = altSignSum f * altSignSum g := by
  rw [altSignSum_def, altSignSum_def, altSignSum_def]
  simp_rw [discreteConv_def, mul_sum]
  have hcongr : ∀ k : Fin (m + n + 1),
      ∑ p ∈ convFiber k, (-1 : ℝ) ^ (k : ℕ) * (f p.1 * g p.2) =
      ∑ p ∈ convFiber k, ((-1 : ℝ) ^ (p.1 : ℕ) * f p.1) * ((-1 : ℝ) ^ (p.2 : ℕ) * g p.2) :=
    fun k ↦ sum_congr rfl fun p hp ↦ by
      have hk : (p.1 : ℕ) + (p.2 : ℕ) = k := by simpa using hp
      rw [← hk, pow_add]; ring
  simp_rw [hcongr]
  rw [sum_fiberwise_addFin
    (fun p ↦ ((-1 : ℝ) ^ (p.1 : ℕ) * f p.1) * ((-1 : ℝ) ^ (p.2 : ℕ) * g p.2))]
  simp_rw [← mul_sum, ← sum_mul]
/-- Convolution with an alternating-sign balanced sequence on the left is balanced. -/
theorem IsAltSignBalanced.discreteConv_left {m n : ℕ} {f : Fin (m + 1) → ℝ}
    (hf : IsAltSignBalanced f) (g : Fin (n + 1) → ℝ) : IsAltSignBalanced (discreteConv f g) := by
  rw [isAltSignBalanced_iff, altSignSum_discreteConv, hf, zero_mul]
/-- Convolution with an alternating-sign balanced sequence on the right is balanced. -/
theorem IsAltSignBalanced.discreteConv_right {m n : ℕ} (f : Fin (m + 1) → ℝ)
    {g : Fin (n + 1) → ℝ} (hg : IsAltSignBalanced g) : IsAltSignBalanced (discreteConv f g) := by
  rw [isAltSignBalanced_iff, altSignSum_discreteConv, hg, mul_zero]
private lemma altPrefixSum_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : Fin (m₁ + 1) → ℝ)
    (k : Fin (m₂ + 1)) :
    altPrefixSum (fun j : Fin (m₂ + 1) ↦ f (j.cast (by omega))) k =
      altPrefixSum f (k.cast (by omega)) := by subst h; rfl
private lemma discreteFisherInfo_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : Fin (m₁ + 1) → ℝ) :
    discreteFisherInfo (fun j : Fin (m₂ + 1) ↦ f (j.cast (by omega))) =
      discreteFisherInfo f := by subst h; rfl
private lemma sum_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : Fin (m₁ + 1) → ℝ) :
    ∑ k : Fin (m₂ + 1), f (k.cast (by omega)) = ∑ k : Fin (m₁ + 1), f k := by subst h; rfl
private lemma altSignSum_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : Fin (m₁ + 1) → ℝ) :
    altSignSum (fun k : Fin (m₂ + 1) ↦ f (k.cast (by omega))) = altSignSum f := by subst h; rfl
/-- Right convolution identity for alternating prefix sums: when `g` is balanced,
`altPrefixSum (discreteConv f g) k = ∑_{i + j = k} f i * altPrefixSum g j`. -/
theorem altPrefixSum_discreteConv_right {m n : ℕ} (f : Fin (m + 1) → ℝ) {g : Fin (n + 1) → ℝ}
    (hg : IsAltSignBalanced g) (k : Fin (m + n + 1)) :
    altPrefixSum (discreteConv f g) k =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) ↦ (p.1 : ℕ) + (p.2 : ℕ) = k),
        f p.1 * altPrefixSum g p.2 := by
  rw [altPrefixSum_def]; simp_rw [discreteConv_def, mul_sum]
  let addFin : Fin (m + 1) × Fin (n + 1) → Fin (m + n + 1) := fun p ↦ ⟨p.1.1 + p.2.1, by omega⟩
  let S : Finset (Fin (m + 1) × Fin (n + 1)) :=
    Finset.univ.filter fun p : Fin (m + 1) × Fin (n + 1) ↦ (p.1 : ℕ) + (p.2 : ℕ) ≤ k
  have hstep1 : ∑ l ∈ Finset.Iic k, ∑ p ∈ convFiber l,
        (-1 : ℝ) ^ ((k : ℕ) - (l : ℕ)) * (f p.1 * g p.2) =
      ∑ p ∈ S, (-1 : ℝ) ^ ((k : ℕ) - ((p.1 : ℕ) + (p.2 : ℕ))) * (f p.1 * g p.2) := by
    have hcongr : ∀ l ∈ Finset.Iic k,
        ∑ p ∈ convFiber l, (-1 : ℝ) ^ ((k : ℕ) - (l : ℕ)) * (f p.1 * g p.2) =
        ∑ p ∈ S.filter (fun p ↦ addFin p = l),
          (-1 : ℝ) ^ ((k : ℕ) - ((p.1 : ℕ) + (p.2 : ℕ))) * (f p.1 * g p.2) := fun l hl ↦ by
      have hle : (l : ℕ) ≤ k := by rw [mem_Iic, Fin.le_iff_val_le_val] at hl; exact hl
      have hset : convFiber l = S.filter (fun p ↦ addFin p = l) := by
        ext p; simp only [S, mem_filter, mem_univ, true_and, addFin, Fin.ext_iff]; omega
      rw [hset]; exact sum_congr rfl fun p hp ↦ by
        rw [show (p.1 : ℕ) + (p.2 : ℕ) = l by
          simp only [mem_filter, addFin, Fin.ext_iff] at hp; exact hp.2]
    rw [sum_congr rfl hcongr]
    exact Finset.sum_fiberwise_of_maps_to (fun p hp ↦ by
      rw [mem_Iic, Fin.le_iff_val_le_val]; simp only [S, mem_filter, mem_univ, true_and] at hp
      exact hp) _
  rw [hstep1]
  have hlhs : ∑ p ∈ S, (-1 : ℝ) ^ ((k : ℕ) - ((p.1 : ℕ) + (p.2 : ℕ))) * (f p.1 * g p.2) =
      ∑ i : Fin (m + 1), f i *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ (i : ℕ) + (j : ℕ) ≤ k),
          (-1 : ℝ) ^ ((k : ℕ) - ((i : ℕ) + (j : ℕ))) * g j := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter, mul_sum]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hrhs : ∑ p ∈ convFiber k, f p.1 * altPrefixSum g p.2 =
      ∑ i : Fin (m + 1), f i *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ (i : ℕ) + (j : ℕ) = k),
          altPrefixSum g j := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter, mul_sum]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hlhs, hrhs]; refine sum_congr rfl fun i _ ↦ ?_; congr 1
  by_cases hi1 : (k : ℕ) < (i : ℕ)
  · rw [show Finset.univ.filter (fun j : Fin (n + 1) ↦ (i : ℕ) + (j : ℕ) ≤ k) = ∅ by
        ext j; simp; omega,
      show Finset.univ.filter (fun j : Fin (n + 1) ↦ (i : ℕ) + (j : ℕ) = k) = ∅ by
        ext j; simp; omega, sum_empty, sum_empty]
  · by_cases hi2 : (k : ℕ) - (i : ℕ) ≤ n
    · let j₀ : Fin (n + 1) := ⟨(k : ℕ) - (i : ℕ), by omega⟩
      rw [show Finset.univ.filter (fun j : Fin (n + 1) ↦ (i : ℕ) + (j : ℕ) ≤ k) = Finset.Iic j₀ by
          ext j; rw [mem_filter, mem_Iic, Fin.le_iff_val_le_val]
          simp only [mem_univ, true_and, j₀]; omega,
        show Finset.univ.filter (fun j : Fin (n + 1) ↦ (i : ℕ) + (j : ℕ) = k) = {j₀} by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, j₀]; omega,
        sum_singleton, altPrefixSum_def]
      exact sum_congr rfl fun j _ ↦ by
        rw [show (k : ℕ) - ((i : ℕ) + (j : ℕ)) = (j₀ : ℕ) - (j : ℕ) by simp [j₀]; omega]
    · rw [show Finset.univ.filter (fun j : Fin (n + 1) ↦ (i : ℕ) + (j : ℕ) ≤ k) = Finset.univ by
          ext j; simp only [mem_filter, mem_univ, true_and, iff_true]; omega,
        show Finset.univ.filter (fun j : Fin (n + 1) ↦ (i : ℕ) + (j : ℕ) = k) = ∅ by
          ext j; simp; omega, sum_empty]
      have hpull : ∑ j : Fin (n + 1), (-1 : ℝ) ^ ((k : ℕ) - ((i : ℕ) + (j : ℕ))) * g j =
          (-1 : ℝ) ^ ((k : ℕ) - (i : ℕ)) * altSignSum g := by
        rw [altSignSum_def, mul_sum]; exact sum_congr rfl fun j _ ↦ by
          rw [show (k : ℕ) - ((i : ℕ) + (j : ℕ)) = ((k : ℕ) - (i : ℕ)) - (j : ℕ) by omega,
            neg_one_pow_sub_eq_mul (by omega), mul_assoc]
      rw [hpull, hg, mul_zero]
/-- Left convolution identity for alternating prefix sums: when `f` is balanced,
`altPrefixSum (discreteConv f g) k = ∑_{i + j = k} altPrefixSum f i * g j`. -/
theorem altPrefixSum_discreteConv_left {m n : ℕ} {f : Fin (m + 1) → ℝ} (hf : IsAltSignBalanced f)
    (g : Fin (n + 1) → ℝ) (k : Fin (m + n + 1)) :
    altPrefixSum (discreteConv f g) k =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) ↦ (p.1 : ℕ) + (p.2 : ℕ) = k),
        altPrefixSum f p.1 * g p.2 := by
  have hfun : discreteConv f g = fun j ↦ discreteConv g f (j.cast (by omega)) :=
    funext (discreteConv_comm f g)
  rw [hfun, altPrefixSum_cast (by omega : n + m = m + n), altPrefixSum_discreteConv_right g hf,
    sum_filter_swap k (fun i j ↦ altPrefixSum f i * g j)]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Right convolution identity for discrete derivatives: when `g` is balanced,
`discreteDeriv (discreteConv f g) k = ∑_{i + j = k} f i * discreteDeriv g j`. -/
theorem discreteDeriv_discreteConv_right {m n : ℕ} (f : Fin (m + 1) → ℝ) {g : Fin (n + 1) → ℝ}
    (hg : IsAltSignBalanced g) (k : Fin (m + n + 1)) :
    discreteDeriv (discreteConv f g) k =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) ↦ (p.1 : ℕ) + (p.2 : ℕ) = k),
        f p.1 * discreteDeriv g p.2 := by
  rw [discreteDeriv_def, altPrefixSum_discreteConv_right f hg k, discreteConv_def,
    mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [discreteDeriv_def]; ring
/-- Left convolution identity for discrete derivatives: when `f` is balanced,
`discreteDeriv (discreteConv f g) k = ∑_{i + j = k} discreteDeriv f i * g j`. -/
theorem discreteDeriv_discreteConv_left {m n : ℕ} {f : Fin (m + 1) → ℝ} (hf : IsAltSignBalanced f)
    (g : Fin (n + 1) → ℝ) (k : Fin (m + n + 1)) :
    discreteDeriv (discreteConv f g) k =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) ↦ (p.1 : ℕ) + (p.2 : ℕ) = k),
        discreteDeriv f p.1 * g p.2 := by
  rw [discreteDeriv_def, altPrefixSum_discreteConv_left hf g k, discreteConv_def,
    mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [discreteDeriv_def]; ring
/-- Conditional-expectation score identity (right factor) for discrete convolution. -/
theorem discreteScore_discreteConv_right {m n : ℕ} {f : Fin (m + 1) → ℝ} {g : Fin (n + 1) → ℝ}
    (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 < g j) (hg_bal : IsAltSignBalanced g) (k : Fin (m + n + 1)) :
    discreteScore (discreteConv f g) k =
      (∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) ↦ (p.1 : ℕ) + (p.2 : ℕ) = k),
        f p.1 * g p.2 * discreteScore g p.2) / discreteConv f g k := by
  have hpos := discreteConv_pos hf hg k
  rw [eq_div_iff hpos.ne', mul_comm, mul_discreteScore_eq_neg_discreteDeriv hpos.ne',
    discreteDeriv_discreteConv_right f hg_bal k, ← sum_neg_distrib]
  exact sum_congr rfl fun p _ ↦ by
    rw [mul_assoc, mul_discreteScore_eq_neg_discreteDeriv (hg p.2).ne']; ring
/-- Conditional-expectation score identity (left factor) for discrete convolution. -/
theorem discreteScore_discreteConv_left {m n : ℕ} {f : Fin (m + 1) → ℝ} {g : Fin (n + 1) → ℝ}
    (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 < g j) (hf_bal : IsAltSignBalanced f) (k : Fin (m + n + 1)) :
    discreteScore (discreteConv f g) k =
      (∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) ↦ (p.1 : ℕ) + (p.2 : ℕ) = k),
        f p.1 * g p.2 * discreteScore f p.1) / discreteConv f g k := by
  have hpos := discreteConv_pos hf hg k
  rw [eq_div_iff hpos.ne', mul_comm, mul_discreteScore_eq_neg_discreteDeriv hpos.ne',
    discreteDeriv_discreteConv_left hf_bal g k, ← sum_neg_distrib]
  exact sum_congr rfl fun p _ ↦ by
    rw [mul_right_comm, mul_discreteScore_eq_neg_discreteDeriv (hf p.1).ne']; ring
/-- Unnormalized two-term weighted Blachman–Stam inequality for strictly positive balanced
sequences: `(a + b)^2 * J(f ∗ g) ≤ a^2 * J(f) * (∑ g) + b^2 * (∑ f) * J(g)`. -/
theorem add_sq_mul_discreteFisherInfo_discreteConv_le_general {m n : ℕ}
    {f : Fin (m + 1) → ℝ} {g : Fin (n + 1) → ℝ}
    (hf_pos : ∀ i, 0 < f i) (hg_pos : ∀ j, 0 < g j)
    (hf_bal : IsAltSignBalanced f) (hg_bal : IsAltSignBalanced g) (a b : ℝ) :
    (a + b) ^ 2 * discreteFisherInfo (discreteConv f g) ≤
      a ^ 2 * discreteFisherInfo f * (∑ j : Fin (n + 1), g j) +
        b ^ 2 * (∑ i : Fin (m + 1), f i) * discreteFisherInfo g := by
  let h := discreteConv f g
  let L : Fin (m + 1) × Fin (n + 1) → ℝ := fun p ↦ a * discreteScore f p.1 + b * discreteScore g p.2
  have hpt : ∀ k : Fin (m + n + 1), (a + b) ^ 2 * (h k * discreteScore h k ^ 2) ≤
      ∑ p ∈ convFiber k, f p.1 * g p.2 * L p ^ 2 := fun k ↦ by
    have hk_pos : 0 < h k := discreteConv_pos hf_pos hg_pos k
    have hL : h k * discreteScore h k = ∑ p ∈ convFiber k, f p.1 * g p.2 * discreteScore f p.1 := by
      rw [discreteScore_discreteConv_left hf_pos hg_pos hf_bal k, mul_div_cancel₀ _ hk_pos.ne']
    have hR : h k * discreteScore h k = ∑ p ∈ convFiber k, f p.1 * g p.2 * discreteScore g p.2 := by
      rw [discreteScore_discreteConv_right hf_pos hg_pos hg_bal k, mul_div_cancel₀ _ hk_pos.ne']
    have hcomb : (a + b) * (h k * discreteScore h k) = ∑ p ∈ convFiber k, f p.1 * g p.2 * L p := by
      have ha : a * (h k * discreteScore h k) =
          a * ∑ p ∈ convFiber k, f p.1 * g p.2 * discreteScore f p.1 := congrArg (a * ·) hL
      have hb : b * (h k * discreteScore h k) =
          b * ∑ p ∈ convFiber k, f p.1 * g p.2 * discreteScore g p.2 := congrArg (b * ·) hR
      rw [add_mul, ha, hb, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by dsimp only [L]; ring
    have hnn : 0 ≤ ∑ p ∈ convFiber k, f p.1 * g p.2 * (L p - (a + b) * discreteScore h k) ^ 2 :=
      sum_nonneg fun p _ ↦ mul_nonneg (mul_pos (hf_pos p.1) (hg_pos p.2)).le (sq_nonneg _)
    have hexp : ∑ p ∈ convFiber k, f p.1 * g p.2 * (L p - (a + b) * discreteScore h k) ^ 2 =
        (∑ p ∈ convFiber k, f p.1 * g p.2 * L p ^ 2) -
          (a + b) ^ 2 * (h k * discreteScore h k ^ 2) := by
      have hterm : ∀ p : Fin (m + 1) × Fin (n + 1),
          f p.1 * g p.2 * (L p - (a + b) * discreteScore h k) ^ 2 =
          f p.1 * g p.2 * L p ^ 2 - 2 * ((a + b) * discreteScore h k) * (f p.1 * g p.2 * L p) +
            ((a + b) * discreteScore h k) ^ 2 * (f p.1 * g p.2) := fun _ ↦ by ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [← hcomb, ← discreteConv_def]; ring
    linarith
  have hsum := sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hpt k
  rw [← mul_sum, ← discreteFisherInfo_def,
    sum_fiberwise_addFin (fun p ↦ f p.1 * g p.2 * L p ^ 2)] at hsum
  have hrhs : ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), f i * g j * L (i, j) ^ 2 =
      a ^ 2 * discreteFisherInfo f * (∑ j : Fin (n + 1), g j) +
        b ^ 2 * (∑ i : Fin (m + 1), f i) * discreteFisherInfo g := by
    have hexp : ∀ i : Fin (m + 1), ∀ j : Fin (n + 1), f i * g j * L (i, j) ^ 2 =
        a ^ 2 * ((f i * discreteScore f i ^ 2) * g j) +
        2 * a * b * ((f i * discreteScore f i) * (g j * discreteScore g j)) +
        b ^ 2 * (f i * (g j * discreteScore g j ^ 2)) := fun _ _ ↦ by dsimp only [L]; ring
    simp_rw [hexp, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [← discreteFisherInfo_def, ← discreteFisherInfo_def,
      sum_mul_discreteScore_eq_zero (fun i ↦ (hf_pos i).ne') hf_bal]; ring
  dsimp only at hsum; linarith
/-- Two-term weighted discrete Blachman–Stam inequality for strictly positive alternating-sign
balanced probability mass functions: `(a + b)^2 * J(f ∗ g) ≤ a^2 * J(f) + b^2 * J(g)`. -/
theorem add_sq_mul_discreteFisherInfo_discreteConv_le {m n : ℕ}
    {f : Fin (m + 1) → ℝ} {g : Fin (n + 1) → ℝ}
    (hf_pos : ∀ i, 0 < f i) (hg_pos : ∀ j, 0 < g j)
    (hf_sum : ∑ i, f i = 1) (hg_sum : ∑ j, g j = 1)
    (hf_bal : IsAltSignBalanced f) (hg_bal : IsAltSignBalanced g) (a b : ℝ) :
    (a + b) ^ 2 * discreteFisherInfo (discreteConv f g) ≤
      a ^ 2 * discreteFisherInfo f + b ^ 2 * discreteFisherInfo g := by
  have h := add_sq_mul_discreteFisherInfo_discreteConv_le_general hf_pos hg_pos hf_bal hg_bal a b
  rw [hf_sum, hg_sum, mul_one, mul_one] at h; exact h
private lemma le_inv_of_mul_le_one {a b : ℝ} (hb : 0 < b) (h : a * b ≤ 1) : a ≤ b⁻¹ := by
  have h1 := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hb.le)
  rwa [mul_assoc, mul_inv_cancel₀ hb.ne', mul_one, one_mul] at h1
/-- Discrete Blachman–Stam harmonic inequality: `J(f)⁻¹ + J(g)⁻¹ ≤ J(f ∗ g)⁻¹`. -/
theorem inv_add_inv_le_inv_discreteFisherInfo_discreteConv {m n : ℕ}
    {f : Fin (m + 1) → ℝ} {g : Fin (n + 1) → ℝ}
    (hf_pos : ∀ i, 0 < f i) (hg_pos : ∀ j, 0 < g j)
    (hf_sum : ∑ i, f i = 1) (hg_sum : ∑ j, g j = 1)
    (hf_bal : IsAltSignBalanced f) (hg_bal : IsAltSignBalanced g) :
    (discreteFisherInfo f)⁻¹ + (discreteFisherInfo g)⁻¹ ≤
      (discreteFisherInfo (discreteConv f g))⁻¹ := by
  have hJf : 0 < discreteFisherInfo f := discreteFisherInfo_pos hf_pos
  have hJg : 0 < discreteFisherInfo g := discreteFisherInfo_pos hg_pos
  have hJfg : 0 < discreteFisherInfo (discreteConv f g) :=
    discreteFisherInfo_pos (discreteConv_pos hf_pos hg_pos)
  have h := add_sq_mul_discreteFisherInfo_discreteConv_le hf_pos hg_pos hf_sum hg_sum hf_bal hg_bal
    (discreteFisherInfo f)⁻¹ (discreteFisherInfo g)⁻¹
  have hsum_pos : 0 < (discreteFisherInfo f)⁻¹ + (discreteFisherInfo g)⁻¹ := by positivity
  have hrhs : (discreteFisherInfo f)⁻¹ ^ 2 * discreteFisherInfo f +
      (discreteFisherInfo g)⁻¹ ^ 2 * discreteFisherInfo g =
      (discreteFisherInfo f)⁻¹ + (discreteFisherInfo g)⁻¹ := by field_simp [hJf.ne', hJg.ne']
  rw [hrhs] at h
  exact le_inv_of_mul_le_one hJfg
    (by nlinarith [sq ((discreteFisherInfo f)⁻¹ + (discreteFisherInfo g)⁻¹)])
/-- Iterated discrete convolution of a nonempty finite family
`f : ∀ ν : Fin (N + 1), Fin (m ν + 1) → ℝ`. -/
noncomputable def discreteConvFin : ∀ {N : ℕ} {m : Fin (N + 1) → ℕ},
    (∀ ν : Fin (N + 1), Fin (m ν + 1) → ℝ) → Fin ((∑ ν, m ν) + 1) → ℝ
  | 0, _, f => fun k ↦ f 0 (k.cast (by simp))
  | _ + 1, _, f => fun k ↦
      discreteConv (discreteConvFin (fun ν ↦ f ν.castSucc)) (f (Fin.last _))
        (k.cast (by rw [Fin.sum_univ_castSucc]))
/-- Strictly positive sequences have strictly positive iterated convolution. -/
theorem discreteConvFin_pos : ∀ {N : ℕ} {m : Fin (N + 1) → ℕ}
    {f : ∀ ν : Fin (N + 1), Fin (m ν + 1) → ℝ},
    (∀ ν i, 0 < f ν i) → ∀ k, 0 < discreteConvFin f k
  | 0, _, _, hf, _ => hf 0 _
  | _ + 1, _, _, hf, _ =>
      discreteConv_pos (discreteConvFin_pos fun ν i ↦ hf ν.castSucc i) (hf (Fin.last _)) _
/-- Total mass of an iterated convolution is the product of the individual total masses. -/
theorem sum_discreteConvFin : ∀ {N : ℕ} {m : Fin (N + 1) → ℕ}
    (f : ∀ ν : Fin (N + 1), Fin (m ν + 1) → ℝ), ∑ k, discreteConvFin f k = ∏ ν, ∑ i, f ν i
  | 0, m, f => by
      simp only [discreteConvFin]
      rw [sum_cast (by simp : m 0 = ∑ ν : Fin 1, m ν), Fin.prod_univ_one]
  | N + 1, m, f => by
      simp only [discreteConvFin]
      rw [sum_cast (Fin.sum_univ_castSucc m).symm, sum_discreteConv,
        sum_discreteConvFin (fun ν : Fin (N + 1) ↦ f ν.castSucc),
        Fin.prod_univ_castSucc (fun ν : Fin (N + 2) ↦ ∑ i, f ν i)]
/-- Alternating-sign sum of an iterated convolution is the product of individual alternating-sign
sums. -/
theorem altSignSum_discreteConvFin : ∀ {N : ℕ} {m : Fin (N + 1) → ℕ}
    (f : ∀ ν : Fin (N + 1), Fin (m ν + 1) → ℝ),
    altSignSum (discreteConvFin f) = ∏ ν, altSignSum (f ν)
  | 0, m, f => by
      simp only [discreteConvFin]
      rw [altSignSum_cast (by simp : m 0 = ∑ ν : Fin 1, m ν), Fin.prod_univ_one]
  | N + 1, m, f => by
      simp only [discreteConvFin]
      rw [altSignSum_cast (Fin.sum_univ_castSucc m).symm, altSignSum_discreteConv,
        altSignSum_discreteConvFin (fun ν : Fin (N + 1) ↦ f ν.castSucc),
        Fin.prod_univ_castSucc (fun ν : Fin (N + 2) ↦ altSignSum (f ν))]
/-- If at least one factor in an iterated convolution is alternating-sign balanced, then so is the
iterated convolution. -/
theorem isAltSignBalanced_discreteConvFin {N : ℕ} {m : Fin (N + 1) → ℕ}
    {f : ∀ ν : Fin (N + 1), Fin (m ν + 1) → ℝ}
    (h : ∃ ν, IsAltSignBalanced (f ν)) : IsAltSignBalanced (discreteConvFin f) := by
  obtain ⟨ν₀, hν₀⟩ := h
  rw [isAltSignBalanced_iff, altSignSum_discreteConvFin]; exact prod_eq_zero (mem_univ ν₀) hν₀
/-- Multi-term weighted discrete Blachman–Stam inequality: for any `a : Fin (N + 1) → ℝ`,
`(∑ ν, a ν)^2 * J(∗_ν f_ν) ≤ ∑ ν, (a ν)^2 * J(f_ν)`. -/
theorem sum_sq_mul_discreteFisherInfo_discreteConvFin_le {N : ℕ} {m : Fin (N + 1) → ℕ}
    {f : ∀ ν : Fin (N + 1), Fin (m ν + 1) → ℝ}
    (hf_pos : ∀ ν i, 0 < f ν i) (hf_sum : ∀ ν, ∑ i, f ν i = 1)
    (hf_bal : ∀ ν, IsAltSignBalanced (f ν)) (a : Fin (N + 1) → ℝ) :
    (∑ ν, a ν) ^ 2 * discreteFisherInfo (discreteConvFin f) ≤
      ∑ ν, a ν ^ 2 * discreteFisherInfo (f ν) := by
  induction N with
  | zero =>
    simp only [discreteConvFin]
    rw [discreteFisherInfo_cast (by simp : m 0 = ∑ ν : Fin 1, m ν),
      Fin.sum_univ_one, Fin.sum_univ_one]
  | succ N ih =>
    simp only [discreteConvFin]
    rw [discreteFisherInfo_cast (Fin.sum_univ_castSucc m).symm, Fin.sum_univ_castSucc a,
      Fin.sum_univ_castSucc (fun ν : Fin (N + 2) ↦ a ν ^ 2 * discreteFisherInfo (f ν))]
    have hconv_pos := discreteConvFin_pos (fun ν i ↦ hf_pos ν.castSucc i)
    have hconv_sum : ∑ k, discreteConvFin (fun ν : Fin (N + 1) ↦ f ν.castSucc) k = 1 := by
      rw [sum_discreteConvFin]; exact prod_eq_one fun ν _ ↦ hf_sum ν.castSucc
    have hconv_bal : IsAltSignBalanced (discreteConvFin (fun ν : Fin (N + 1) ↦ f ν.castSucc)) :=
      isAltSignBalanced_discreteConvFin ⟨0, hf_bal (0 : Fin (N + 1)).castSucc⟩
    have h2 := add_sq_mul_discreteFisherInfo_discreteConv_le hconv_pos (hf_pos (Fin.last _))
      hconv_sum (hf_sum (Fin.last _)) hconv_bal (hf_bal (Fin.last _))
      (∑ ν : Fin (N + 1), a ν.castSucc) (a (Fin.last _))
    have hih := ih (fun ν i ↦ hf_pos ν.castSucc i) (fun ν ↦ hf_sum ν.castSucc)
      (fun ν ↦ hf_bal ν.castSucc) (fun ν ↦ a ν.castSucc)
    linarith
/-- Multi-term discrete Blachman–Stam inequality for weights summing to `1`:
`J(∗_ν f_ν) ≤ ∑ ν, (a ν)^2 * J(f_ν)`. -/
theorem discreteFisherInfo_discreteConvFin_le {N : ℕ} {m : Fin (N + 1) → ℕ}
    {f : ∀ ν : Fin (N + 1), Fin (m ν + 1) → ℝ}
    (hf_pos : ∀ ν i, 0 < f ν i) (hf_sum : ∀ ν, ∑ i, f ν i = 1)
    (hf_bal : ∀ ν, IsAltSignBalanced (f ν)) {a : Fin (N + 1) → ℝ} (ha : ∑ ν, a ν = 1) :
    discreteFisherInfo (discreteConvFin f) ≤ ∑ ν, a ν ^ 2 * discreteFisherInfo (f ν) := by
  have h := sum_sq_mul_discreteFisherInfo_discreteConvFin_le hf_pos hf_sum hf_bal a
  rwa [ha, one_pow, one_mul] at h
/-- Multi-term discrete Blachman–Stam harmonic inequality:
`∑ ν, J(f_ν)⁻¹ ≤ J(∗_ν f_ν)⁻¹`. -/
theorem sum_inv_le_inv_discreteFisherInfo_discreteConvFin {N : ℕ} {m : Fin (N + 1) → ℕ}
    {f : ∀ ν : Fin (N + 1), Fin (m ν + 1) → ℝ}
    (hf_pos : ∀ ν i, 0 < f ν i) (hf_sum : ∀ ν, ∑ i, f ν i = 1)
    (hf_bal : ∀ ν, IsAltSignBalanced (f ν)) :
    ∑ ν : Fin (N + 1), (discreteFisherInfo (f ν))⁻¹ ≤
      (discreteFisherInfo (discreteConvFin f))⁻¹ := by
  have hJ : ∀ ν, 0 < discreteFisherInfo (f ν) := fun ν ↦ discreteFisherInfo_pos (hf_pos ν)
  have hJc : 0 < discreteFisherInfo (discreteConvFin f) :=
    discreteFisherInfo_pos (discreteConvFin_pos hf_pos)
  have h := sum_sq_mul_discreteFisherInfo_discreteConvFin_le hf_pos hf_sum hf_bal
    (fun ν ↦ (discreteFisherInfo (f ν))⁻¹)
  have hrhs : ∑ ν : Fin (N + 1), (discreteFisherInfo (f ν))⁻¹ ^ 2 * discreteFisherInfo (f ν) =
      ∑ ν : Fin (N + 1), (discreteFisherInfo (f ν))⁻¹ :=
    sum_congr rfl fun ν _ ↦ by field_simp [(hJ ν).ne']
  rw [hrhs] at h
  have hS_pos : 0 < ∑ ν : Fin (N + 1), (discreteFisherInfo (f ν))⁻¹ :=
    sum_pos (fun ν _ ↦ inv_pos.mpr (hJ ν)) univ_nonempty
  exact le_inv_of_mul_le_one hJc
    (by nlinarith [sq (∑ ν : Fin (N + 1), (discreteFisherInfo (f ν))⁻¹)])

end Convolution

end InformationTheory
