/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.GaussianChaos
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Probability.Independence.Integration

/-!
# Tensor Partition Norms and Decoupled Gaussian Chaos Bounds

Formalizes Latała's (2006) tensor partition norms `‖A‖_{\mathcal{P}}` on order-`q` real tensors,
norm/continuity/measurability/separability properties, `q = 2` matrix identifications,
decoupled Gaussian chaos processes, and the `q = 2` Latała `L^p` moment inequality.

## Main declarations
- `ProbabilityTheory.TensorCoord`, `ProbabilityTheory.BlockCoord`,
  `ProbabilityTheory.tensorBlockRestrict`, `ProbabilityTheory.tensorBlockSplitEquiv`,
  `ProbabilityTheory.tensorFrobNorm`, `ProbabilityTheory.tensorPartitionNorm` (norm, continuity,
  measurability, metric equivalence, `tensorPartitionNorm_indiscrete`, `separable_range_tensor`)
- `ProbabilityTheory.finpartition_fin_two_eq`, `ProbabilityTheory.sum_finpartition_fin_two`,
  `ProbabilityTheory.matrixOfFinTwoTensor`,
  `ProbabilityTheory.tensorPartitionNorm_fin_two_indiscrete`,
  `ProbabilityTheory.tensorPartitionNorm_fin_two_discrete`
- `ProbabilityTheory.decoupledGaussianChaos` (`abs_decoupledGaussianChaos_sub_le`, zero-mean),
  `ProbabilityTheory.latala_gaussian_chaos_moments_two_le`,
  `ProbabilityTheory.exists_fin_two_partitionNorm_witness`
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace
  Topology

namespace ProbabilityTheory

/-! ### 1. Tensor Spaces, Block Projections, and Partition Norms -/
section TensorPartitionNorms
/-- Multi-index coordinate type `∏_{r : Fin q} Fin (n r)` for an order-`q` tensor of shape `n`. -/
abbrev TensorCoord {q : ℕ} (n : Fin q → ℕ) : Type := ∀ r : Fin q, Fin (n r)

/-- Block multi-index coordinate type `∏_{r ∈ I} Fin (n r)` on a coordinate subset `I`. -/
abbrev BlockCoord {q : ℕ} (n : Fin q → ℕ) (I : Finset (Fin q)) : Type := ∀ r : I, Fin (n r.1)
variable {q : ℕ} {n : Fin q → ℕ}
/-- Projection of a tensor multi-index `i : TensorCoord n` onto a coordinate block `I`. -/
def tensorBlockRestrict (I : Finset (Fin q)) (i : TensorCoord n) : BlockCoord n I :=
  fun r ↦ i r.1

theorem tensorBlockRestrict_def (I : Finset (Fin q)) (i : TensorCoord n) :
    tensorBlockRestrict I i = fun (r : I) ↦ i r.1 := rfl

@[simp] theorem tensorBlockRestrict_apply (I : Finset (Fin q)) (i : TensorCoord n) (r : I) :
    tensorBlockRestrict I i r = i r.1 := rfl

private lemma blockCoord_cast_eq {P : Finpartition (Finset.univ : Finset (Fin q))}
    (y : ∀ I : P.parts, BlockCoord n I.1) {I J : P.parts} (hIJ : I = J)
    {r : Fin q} (hrI : r ∈ I.1) (hrJ : r ∈ J.1) : y I ⟨r, hrI⟩ = y J ⟨r, hrJ⟩ := by subst hIJ; rfl

/-- Canonical equivalence splitting a tensor coordinate along the blocks of a partition `P`. -/
def tensorBlockSplitEquiv (P : Finpartition (Finset.univ : Finset (Fin q))) :
    TensorCoord n ≃ ∀ I : P.parts, BlockCoord n I.1 where
  toFun i I := tensorBlockRestrict I.1 i
  invFun y r := y ⟨P.part r, P.part_mem.mpr (Finset.mem_univ r)⟩ ⟨r, P.mem_part (Finset.mem_univ r)⟩
  left_inv _ := rfl
  right_inv y := by
    funext I r; obtain ⟨r, hr⟩ := r
    exact blockCoord_cast_eq y (Subtype.ext (P.part_eq_of_mem I.2 hr) :
      (⟨P.part r, P.part_mem.mpr (Finset.mem_univ r)⟩ : P.parts) = I) _ _

@[simp] theorem tensorBlockSplitEquiv_apply (P : Finpartition (Finset.univ : Finset (Fin q)))
    (i : TensorCoord n) (I : P.parts) :
    tensorBlockSplitEquiv P i I = tensorBlockRestrict I.1 i := rfl

/-- Frobenius norm `√(∑ i, a i ^ 2)` of a real order-`q` tensor `a : TensorCoord n → ℝ`. -/
noncomputable def tensorFrobNorm (a : TensorCoord n → ℝ) : ℝ := Real.sqrt (∑ i, a i ^ 2)

theorem tensorFrobNorm_def (a : TensorCoord n → ℝ) :
    tensorFrobNorm a = Real.sqrt (∑ i : TensorCoord n, a i ^ 2) := rfl

@[simp] theorem tensorFrobNorm_zero : tensorFrobNorm (0 : TensorCoord n → ℝ) = 0 := by
  simp [tensorFrobNorm_def]

theorem tensorFrobNorm_nonneg (a : TensorCoord n → ℝ) : 0 ≤ tensorFrobNorm a := Real.sqrt_nonneg _

theorem tensorFrobNorm_sq (a : TensorCoord n → ℝ) :
    tensorFrobNorm a ^ 2 = ∑ i : TensorCoord n, a i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp] theorem tensorFrobNorm_neg (a : TensorCoord n → ℝ) :
    tensorFrobNorm (-a) = tensorFrobNorm a := by simp [tensorFrobNorm_def]

@[fun_prop] theorem continuous_tensorFrobNorm : Continuous (tensorFrobNorm (q := q) (n := n)) := by
  change Continuous fun a : TensorCoord n → ℝ ↦ Real.sqrt (∑ i, a i ^ 2); fun_prop

/-- Latała's tensor partition norm `‖a‖_P` for `a : TensorCoord n → ℝ` and a partition `P` of
`Finset.univ : Finset (Fin q)`. -/
noncomputable def tensorPartitionNorm (a : TensorCoord n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) : ℝ :=
  sSup ((fun x : ∀ I : P.parts, BlockCoord n I.1 → ℝ ↦
      ∑ i : TensorCoord n, a i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) ''
    {x | ∀ I : P.parts, ∑ j : BlockCoord n I.1, x I j ^ 2 ≤ 1})

theorem tensorPartitionNorm_def (a : TensorCoord n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) :
    tensorPartitionNorm a P =
      sSup ((fun x : ∀ I : P.parts, BlockCoord n I.1 → ℝ ↦
          ∑ i : TensorCoord n, a i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) ''
        {x | ∀ I : P.parts, ∑ j : BlockCoord n I.1, x I j ^ 2 ≤ 1}) := rfl

private lemma nonempty_tensorPartitionNorm (a : TensorCoord n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) :
    ((fun x : ∀ I : P.parts, BlockCoord n I.1 → ℝ ↦
        ∑ i : TensorCoord n, a i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) ''
      {x | ∀ I : P.parts, ∑ j : BlockCoord n I.1, x I j ^ 2 ≤ 1}).Nonempty :=
  ⟨_, 0, fun _ ↦ by simp, rfl⟩

private lemma abs_sum_mul_prod_le_tensorFrobNorm (a : TensorCoord n → ℝ)
    {P : Finpartition (Finset.univ : Finset (Fin q))} {x : ∀ I : P.parts, BlockCoord n I.1 → ℝ}
    (hx : ∀ I : P.parts, ∑ j : BlockCoord n I.1, x I j ^ 2 ≤ 1) :
    |∑ i : TensorCoord n, a i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)| ≤
      tensorFrobNorm a := by
  have hprod_sq :
      (∑ i : TensorCoord n, (∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) ^ 2) ≤ 1 := by
    simp_rw [← Finset.prod_pow, ← tensorBlockSplitEquiv_apply P]
    rw [Fintype.sum_equiv (tensorBlockSplitEquiv P) _ (fun y ↦ ∏ I : P.parts, x I (y I) ^ 2)
      (fun _ ↦ rfl), (Fintype.prod_sum (fun I j ↦ x I j ^ 2)).symm]
    exact Finset.prod_le_one₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun I _ ↦ hx I
  have hsq : (∑ i : TensorCoord n, a i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) ^ 2 ≤
      tensorFrobNorm a ^ 2 := by
    rw [tensorFrobNorm_sq]; exact (Finset.sum_mul_sq_le_sq_mul_sq _ a _).trans
      (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hprod_sq)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (tensorFrobNorm_nonneg a))

private lemma bddAbove_tensorPartitionNorm (a : TensorCoord n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) :
    BddAbove ((fun x : ∀ I : P.parts, BlockCoord n I.1 → ℝ ↦
        ∑ i : TensorCoord n, a i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) ''
      {x | ∀ I : P.parts, ∑ j : BlockCoord n I.1, x I j ^ 2 ≤ 1}) :=
  ⟨tensorFrobNorm a, fun _ ⟨_, hx, h⟩ ↦
    h ▸ (le_abs_self _).trans (abs_sum_mul_prod_le_tensorFrobNorm a hx)⟩

private lemma exists_flip_feasible (hq : 1 ≤ q) (a : TensorCoord n → ℝ)
    {P : Finpartition (Finset.univ : Finset (Fin q))} {x : ∀ I : P.parts, BlockCoord n I.1 → ℝ}
    (hx : ∀ I : P.parts, ∑ j : BlockCoord n I.1, x I j ^ 2 ≤ 1) :
    ∃ x' : ∀ I : P.parts, BlockCoord n I.1 → ℝ,
      (∀ I : P.parts, ∑ j : BlockCoord n I.1, x' I j ^ 2 ≤ 1) ∧
      (∑ i : TensorCoord n, a i * ∏ I : P.parts, x' I (tensorBlockRestrict I.1 i)) =
        -(∑ i : TensorCoord n, a i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) := by
  classical
  obtain ⟨I₀, hI₀⟩ := P.parts_nonempty (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hq⟩ : Fin q)⟩).ne_empty
  refine ⟨fun I j ↦ if I = ⟨I₀, hI₀⟩ then -x I j else x I j,
    fun I ↦ by by_cases hI : I = ⟨I₀, hI₀⟩ <;> simp [hI, hx I], ?_⟩
  simp_rw [← Finset.sum_neg_distrib, ← mul_neg]; congr 1; ext i; congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨I₀, hI₀⟩ : P.parts)),
    ← Finset.mul_prod_erase Finset.univ (fun I ↦ x I (tensorBlockRestrict I.1 i))
      (Finset.mem_univ (⟨I₀, hI₀⟩ : P.parts))]
  simp only [↓reduceIte, neg_mul]; congr 2
  exact Finset.prod_congr rfl fun I hI ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hI)

@[simp] theorem tensorPartitionNorm_zero (P : Finpartition (Finset.univ : Finset (Fin q))) :
    tensorPartitionNorm (0 : TensorCoord n → ℝ) P = 0 := by
  rw [tensorPartitionNorm_def, show (fun x : ∀ I : P.parts, BlockCoord n I.1 → ℝ ↦
      ∑ i : TensorCoord n, (0 : TensorCoord n → ℝ) i *
        ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) =
    fun _ ↦ 0 from by ext; simp, Set.Nonempty.image_const ⟨0, fun _ ↦ by simp⟩, csSup_singleton]

/-- Nonnegativity of `tensorPartitionNorm` for `q ≥ 1`. -/
theorem tensorPartitionNorm_nonneg (hq : 1 ≤ q) (a : TensorCoord n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) : 0 ≤ tensorPartitionNorm a P := by
  obtain ⟨I₀, hI₀⟩ := P.parts_nonempty (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hq⟩ : Fin q)⟩).ne_empty
  exact (Finset.sum_eq_zero fun _ _ ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨I₀, hI₀⟩ : P.parts)) rfl, mul_zero] :
      (∑ i : TensorCoord n, a i * ∏ I : P.parts,
        (0 : ∀ I : P.parts, BlockCoord n I.1 → ℝ) I (tensorBlockRestrict I.1 i)) = 0) ▸
    le_csSup (bddAbove_tensorPartitionNorm a P) ⟨0, fun _ ↦ by simp, rfl⟩

/-- Feasibility upper bound `|∑ a_i ∏ x_I| ≤ tensorPartitionNorm a P` (`q ≥ 1`). -/
theorem abs_le_tensorPartitionNorm_mul (hq : 1 ≤ q) (a : TensorCoord n → ℝ)
    {P : Finpartition (Finset.univ : Finset (Fin q))} {x : ∀ I : P.parts, BlockCoord n I.1 → ℝ}
    (hx : ∀ I : P.parts, ∑ j : BlockCoord n I.1, x I j ^ 2 ≤ 1) :
    |∑ i : TensorCoord n, a i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)| ≤
      tensorPartitionNorm a P := by
  obtain ⟨x', hx', hneg⟩ := exists_flip_feasible hq a hx; rw [tensorPartitionNorm_def]
  exact abs_le.mpr ⟨by linarith [le_csSup (bddAbove_tensorPartitionNorm a P) ⟨x', hx', hneg⟩],
    le_csSup (bddAbove_tensorPartitionNorm a P) ⟨x, hx, rfl⟩⟩

/-- Every partition norm is bounded above by the tensor Frobenius norm. -/
theorem tensorPartitionNorm_le_tensorFrobNorm (a : TensorCoord n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) :
    tensorPartitionNorm a P ≤ tensorFrobNorm a :=
  csSup_le (nonempty_tensorPartitionNorm a P) fun _ ⟨_, hx, h⟩ ↦
    h ▸ (le_abs_self _).trans (abs_sum_mul_prod_le_tensorFrobNorm a hx)

private def castBlock {I J : Finset (Fin q)} (h : I = J) (b : BlockCoord n I) :
    BlockCoord n J := fun r ↦ b ⟨r.1, h ▸ r.2⟩

private def univBlockEquiv : BlockCoord n (Finset.univ : Finset (Fin q)) ≃ TensorCoord n where
  toFun b r := b ⟨r, Finset.mem_univ r⟩; invFun i r := i r.1; left_inv _ := rfl; right_inv _ := rfl

/-- On the indiscrete partition (`q ≥ 1`), `tensorPartitionNorm` equals `tensorFrobNorm`. -/
theorem tensorPartitionNorm_indiscrete (hq : 1 ≤ q) (a : TensorCoord n → ℝ) :
    tensorPartitionNorm a
        (Finpartition.indiscrete (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩).ne_empty) =
      tensorFrobNorm a := by
  set P := Finpartition.indiscrete (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hq⟩ : Fin q)⟩).ne_empty
  refine le_antisymm (tensorPartitionNorm_le_tensorFrobNorm a P) ?_
  rcases eq_or_lt_of_le (tensorFrobNorm_nonneg a) with hf0 | hf_pos
  · rw [← hf0]; exact tensorPartitionNorm_nonneg hq a P
  have hmem : (Finset.univ : Finset (Fin q)) ∈ P.parts := by simp [P, Finpartition.indiscrete_parts]
  have huniq : ∀ I : P.parts, I = ⟨Finset.univ, hmem⟩ := fun I ↦ Subtype.ext <|
    Finset.mem_singleton.mp <| by simpa [P, Finpartition.indiscrete_parts] using I.2
  let x : ∀ I : P.parts, BlockCoord n I.1 → ℝ := fun I j ↦
    a (univBlockEquiv (castBlock (congrArg Subtype.val (huniq I)) j)) / tensorFrobNorm a
  have hx : ∀ I : P.parts, ∑ j : BlockCoord n I.1, x I j ^ 2 ≤ 1 := fun ⟨I_val, hI_mem⟩ ↦ by
    obtain rfl : I_val = Finset.univ :=
      Finset.mem_singleton.mp (by simpa [P, Finpartition.indiscrete_parts] using hI_mem)
    rw [show (fun j : BlockCoord n Finset.univ ↦ x ⟨Finset.univ, hI_mem⟩ j ^ 2) =
      fun j ↦ (a (univBlockEquiv j) / tensorFrobNorm a) ^ 2 from rfl,
      Fintype.sum_equiv (univBlockEquiv (n := n)) _ (fun i ↦ a i ^ 2 / tensorFrobNorm a ^ 2)
      (fun _ ↦ div_pow _ _ 2), ← Finset.sum_div, ← tensorFrobNorm_sq,
      div_self (pow_ne_zero 2 hf_pos.ne')]
  have hU : (Finset.univ : Finset P.parts) = {⟨Finset.univ, hmem⟩} := by ext I; simp [huniq I]
  exact (by simp_rw [show ∀ i,
      (∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) = a i / tensorFrobNorm a
      from fun i ↦ by rw [hU, Finset.prod_singleton]; rfl, mul_div_assoc', ← Finset.sum_div, ← sq,
      ← tensorFrobNorm_sq, sq, mul_div_cancel_right₀ _ hf_pos.ne'] :
    (∑ i : TensorCoord n, a i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) =
      tensorFrobNorm a) ▸
    le_csSup (bddAbove_tensorPartitionNorm a P) ⟨x, hx, rfl⟩

/-- Entrywise bound `|a i₀| ≤ tensorPartitionNorm a P` (`q ≥ 1`). -/
theorem abs_apply_le_tensorPartitionNorm (hq : 1 ≤ q) (a : TensorCoord n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) (i₀ : TensorCoord n) :
    |a i₀| ≤ tensorPartitionNorm a P := by
  classical
  let x : ∀ I : P.parts, BlockCoord n I.1 → ℝ :=
    fun I j ↦ if j = tensorBlockRestrict I.1 i₀ then 1 else 0
  have hprod : ∀ i : TensorCoord n,
      (∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) = if i = i₀ then 1 else 0 := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [x]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      obtain ⟨r, hr⟩ : ∃ r : Fin q, i r ≠ i₀ r := by
        by_contra hall; push Not at hall; exact hi (funext hall)
      let I : P.parts := ⟨P.part r, P.part_mem.mpr (Finset.mem_univ r)⟩
      exact Finset.prod_eq_zero (Finset.mem_univ I) (by simp [x, show tensorBlockRestrict I.1 i ≠
        tensorBlockRestrict I.1 i₀ from fun h ↦
          hr (congrFun h ⟨r, P.mem_part (Finset.mem_univ r)⟩)])
  exact (by simp_rw [hprod]; simp :
    (∑ i : TensorCoord n, a i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) = a i₀) ▸
    abs_le_tensorPartitionNorm_mul hq a fun I ↦ by simp [x]

@[simp] theorem tensorPartitionNorm_neg (hq : 1 ≤ q) (a : TensorCoord n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) :
    tensorPartitionNorm (-a) P = tensorPartitionNorm a P := by
  have hle : ∀ b : TensorCoord n → ℝ, tensorPartitionNorm (-b) P ≤ tensorPartitionNorm b P :=
    fun b ↦ csSup_le (nonempty_tensorPartitionNorm (-b) P) fun _ ⟨x, hx, h⟩ ↦ by
      rw [← h]; dsimp only; obtain ⟨x', hx', hneg⟩ := exists_flip_feasible hq b hx
      exact (by simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; exact hneg.symm :
        (∑ i, (-b) i * ∏ I, x I (tensorBlockRestrict I.1 i)) =
          ∑ i, b i * ∏ I, x' I (tensorBlockRestrict I.1 i)) ▸
        le_csSup (bddAbove_tensorPartitionNorm b P) ⟨x', hx', rfl⟩
  exact le_antisymm (hle a) (by simpa only [neg_neg] using hle (-a))

/-- Absolute homogeneity `tensorPartitionNorm (c • a) P = |c| * tensorPartitionNorm a P`
(`q ≥ 1`). -/
theorem tensorPartitionNorm_smul (hq : 1 ≤ q) (c : ℝ) (a : TensorCoord n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) :
    tensorPartitionNorm (c • a) P = |c| * tensorPartitionNorm a P := by
  have hle : ∀ {d : ℝ}, 0 < d → ∀ b : TensorCoord n → ℝ,
      tensorPartitionNorm (d • b) P ≤ d * tensorPartitionNorm b P := fun {d} hd b ↦
    csSup_le (nonempty_tensorPartitionNorm (d • b) P) fun _ ⟨x, hx, h⟩ ↦ by
      rw [← h]; dsimp only
      exact (by simp [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] :
        (∑ i : TensorCoord n, (d • b) i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) =
          d * ∑ i : TensorCoord n, b i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) ▸
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_le_tensorPartitionNorm_mul hq b hx))
          hd.le
  have hpos : ∀ {d : ℝ}, 0 < d → ∀ b : TensorCoord n → ℝ,
      tensorPartitionNorm (d • b) P = d * tensorPartitionNorm b P := fun {d} hd b ↦ by
    refine le_antisymm (hle hd b) ?_
    have hinv := hle (inv_pos.mpr hd) (d • b)
    rw [smul_smul, inv_mul_cancel₀ hd.ne', one_smul] at hinv
    exact (mul_le_mul_of_nonneg_left hinv hd.le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul])
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [abs_of_neg hc, show c • a = (-c) • (-a) by ext i; simp, hpos (neg_pos.mpr hc),
      tensorPartitionNorm_neg hq]
  · simp
  · rw [abs_of_pos hc]; exact hpos hc a

/-- Triangle inequality `tensorPartitionNorm (a + b) P ≤ ‖a‖_P + ‖b‖_P`. -/
theorem tensorPartitionNorm_add_le (a b : TensorCoord n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) :
    tensorPartitionNorm (a + b) P ≤ tensorPartitionNorm a P + tensorPartitionNorm b P :=
  csSup_le (nonempty_tensorPartitionNorm (a + b) P) fun _ ⟨x, hx, h⟩ ↦ by
    rw [← h]; dsimp only
    exact (by simp [add_mul, Finset.sum_add_distrib] :
      (∑ i : TensorCoord n, (a + b) i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) =
        (∑ i : TensorCoord n, a i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) +
          ∑ i : TensorCoord n, b i * ∏ I : P.parts, x I (tensorBlockRestrict I.1 i)) ▸
      add_le_add (le_csSup (bddAbove_tensorPartitionNorm a P) ⟨x, hx, rfl⟩)
        (le_csSup (bddAbove_tensorPartitionNorm b P) ⟨x, hx, rfl⟩)

@[simp] theorem tensorPartitionNorm_eq_zero_iff {a : TensorCoord n → ℝ}
    {P : Finpartition (Finset.univ : Finset (Fin q))} : tensorPartitionNorm a P = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hP : P.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr rfl
    have hU : (Finset.univ : Finset P.parts) = ∅ := by
      ext ⟨_, hI⟩; rw [hP] at hI; exact absurd hI (by simp)
    have hfn : (fun x : ∀ I : P.parts, BlockCoord n I.1 → ℝ ↦
        ∑ j : TensorCoord n, a j * ∏ I : P.parts, x I (tensorBlockRestrict I.1 j)) =
        fun _ ↦ a i := by
      ext x; rw [show (Finset.univ : Finset (TensorCoord n)) = {i} from
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i, fun _ _ ↦ funext fun r ↦
          r.elim0⟩, Finset.sum_singleton, hU, Finset.prod_empty, mul_one]
    exact (show tensorPartitionNorm a P = a i by rw [tensorPartitionNorm_def, hfn,
      Set.Nonempty.image_const ⟨0, fun _ ↦ by simp⟩, csSup_singleton]).symm.trans h
  · exact abs_eq_zero.mp
      (le_antisymm (h ▸ abs_apply_le_tensorPartitionNorm hq a P i) (abs_nonneg _))

/-- Frobenius Lipschitz bound `|‖a‖_P - ‖b‖_P| ≤ tensorFrobNorm (a - b)`. -/
theorem abs_tensorPartitionNorm_sub_le (a b : TensorCoord n → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) :
    |tensorPartitionNorm a P - tensorPartitionNorm b P| ≤ tensorFrobNorm (a - b) := by
  have h1 := tensorPartitionNorm_add_le b (a - b) P; rw [add_sub_cancel] at h1
  have h2 := tensorPartitionNorm_add_le a (b - a) P; rw [add_sub_cancel, ← neg_sub a b] at h2
  have hb1 := tensorPartitionNorm_le_tensorFrobNorm (a - b) P
  have hb2 := tensorPartitionNorm_le_tensorFrobNorm (-(a - b)) P; rw [tensorFrobNorm_neg] at hb2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

@[fun_prop] theorem continuous_tensorPartitionNorm
    (P : Finpartition (Finset.univ : Finset (Fin q))) :
    Continuous (fun a : TensorCoord n → ℝ ↦ tensorPartitionNorm a P) :=
  continuous_iff_continuousAt.mpr fun b ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (((continuous_tensorFrobNorm.comp (continuous_id.sub continuous_const)).tendsto b).trans_eq
        (by simp)) (fun _ ↦ abs_nonneg _) (fun a ↦ abs_tensorPartitionNorm_sub_le a b P)

/-- Borel measurability of `a ↦ tensorPartitionNorm a P`. -/
theorem measurable_tensorPartitionNorm (P : Finpartition (Finset.univ : Finset (Fin q))) :
    Measurable (fun a : TensorCoord n → ℝ ↦ tensorPartitionNorm a P) :=
  (continuous_tensorPartitionNorm P).measurable

/-- Lower metric equivalence (`q ≥ 1`): `tensorFrobNorm a ≤ ∑ P, tensorPartitionNorm a P`. -/
theorem tensorFrobNorm_le_sum_tensorPartitionNorm (hq : 1 ≤ q) (a : TensorCoord n → ℝ) :
    tensorFrobNorm a ≤
      ∑ P : Finpartition (Finset.univ : Finset (Fin q)), tensorPartitionNorm a P := by
  classical
  rw [← tensorPartitionNorm_indiscrete hq a]
  exact Finset.single_le_sum (fun P _ ↦ tensorPartitionNorm_nonneg hq a P) (Finset.mem_univ _)

/-- Upper metric equivalence: `∑ P, tensorPartitionNorm a P ≤ B_q * tensorFrobNorm a`. -/
theorem sum_tensorPartitionNorm_le (a : TensorCoord n → ℝ) :
    (∑ P : Finpartition (Finset.univ : Finset (Fin q)), tensorPartitionNorm a P) ≤
      (Fintype.card (Finpartition (Finset.univ : Finset (Fin q))) : ℝ) * tensorFrobNorm a :=
  (Finset.sum_le_sum fun P _ ↦ tensorPartitionNorm_le_tensorFrobNorm a P).trans_eq <| by
    simp [Finset.sum_const, nsmul_eq_mul]

/-- Separability of any tensor-valued family `A : α → TensorCoord n → ℝ` on `T : Set α` under both
`tensorFrobNorm` and the partition-norm sum metric `∑ P, tensorPartitionNorm (A s - A t) P`. -/
theorem separable_range_tensor {α : Type*} (A : α → TensorCoord n → ℝ) (T : Set α) :
    ∃ D : Set α, D ⊆ T ∧ D.Countable ∧ ∀ t ∈ T, ∀ ε : ℝ, 0 < ε → ∃ s ∈ D,
      tensorFrobNorm (A s - A t) < ε ∧
      ∑ P : Finpartition (Finset.univ : Finset (Fin q)), tensorPartitionNorm (A s - A t) P < ε := by
  classical
  obtain ⟨S, hSAT, hScnt, hSdense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (A '' T)).exists_countable_dense_subset
  let φ : S → α := fun y ↦ (hSAT y.2).choose
  have : Countable S := hScnt.to_subtype
  refine ⟨Set.range φ, fun _ ⟨y, hy⟩ ↦ hy ▸ (hSAT y.2).choose_spec.1, Set.countable_range φ,
    fun t ht ε hε ↦ ?_⟩
  let Bq : ℝ := Fintype.card (Finpartition (Finset.univ : Finset (Fin q)))
  let δ : ℝ := ε / (Bq + 1)
  have hBq_nn : 0 ≤ Bq := Nat.cast_nonneg _; have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hU_open : IsOpen {z : TensorCoord n → ℝ | tensorFrobNorm (z - A t) < δ} :=
    isOpen_lt (continuous_tensorFrobNorm.comp (continuous_id.sub continuous_const)) continuous_const
  obtain ⟨y, hyU, hyS⟩ :=
    mem_closure_iff.mp (hSdense ⟨t, ht, rfl⟩) _ hU_open (by simpa using hδ_pos)
  have hlt : tensorFrobNorm (A (φ ⟨y, hyS⟩) - A t) < δ :=
    (show A (φ ⟨y, hyS⟩) = y from (hSAT hyS).choose_spec.2).symm ▸ hyU
  refine ⟨φ ⟨y, hyS⟩, ⟨⟨y, hyS⟩, rfl⟩, hlt.trans_le (div_le_self hε.le (by linarith)), ?_⟩
  exact ((sum_tensorPartitionNorm_le _).trans (mul_le_mul_of_nonneg_left hlt.le hBq_nn)).trans_lt
    (by dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith)
end TensorPartitionNorms

/-! ### 2. Identification of `q = 2` Partitions and Matrix Norms -/

section FinTwoIdentification

/-- Every partition of `Finset.univ : Finset (Fin 2)` is either `indiscrete` or `⊥`. -/
theorem finpartition_fin_two_eq (P : Finpartition (Finset.univ : Finset (Fin 2))) :
    P = Finpartition.indiscrete Finset.univ_nonempty.ne_empty ∨
      P = (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) := by
  by_cases h01 : P.part 0 = P.part 1
  · left; refine Finpartition.ext (Finset.ext fun t ↦ ?_)
    rw [Finpartition.indiscrete_parts, Finset.mem_singleton]
    have huniv : P.part 0 = Finset.univ := by
      ext r; refine ⟨fun _ ↦ Finset.mem_univ r, fun _ ↦ ?_⟩
      fin_cases r <;> [exact P.mem_part (by simp); exact h01 ▸ P.mem_part (by simp)]
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · obtain ⟨r, hr⟩ := P.nonempty_of_mem_parts ht
      fin_cases r <;> [exact (P.part_eq_of_mem ht hr).symm.trans huniv;
        exact (P.part_eq_of_mem ht hr).symm.trans (h01.symm.trans huniv)]
    · subst ht; simpa only [huniv] using P.part_mem.mpr (Finset.mem_univ 0)
  · right; refine Finpartition.ext (Finset.ext fun t ↦ ?_)
    rw [Finpartition.parts_bot, Finset.mem_map]
    have hsingle : ∀ a b : Fin 2, a ≠ b → P.part a ≠ P.part b → P.part a = {a} := fun a b _ hne ↦ by
      ext r; refine ⟨fun hr ↦ ?_, fun hr ↦ (Finset.mem_singleton.mp hr) ▸ P.mem_part (by simp)⟩
      by_cases hra : r = a
      · simp [hra]
      · have hrb : r = b := by fin_cases a <;> fin_cases b <;> fin_cases r <;> simp_all
        subst hrb; exact absurd (P.part_eq_of_mem (P.part_mem.mpr (by simp)) hr).symm hne
    have hp0 := hsingle 0 1 (by decide) h01; have hp1 := hsingle 1 0 (by decide) (Ne.symm h01)
    refine ⟨fun ht ↦ ?_, fun ⟨r, _, hr⟩ ↦ hr ▸ ?_⟩
    · obtain ⟨r, hr⟩ := P.nonempty_of_mem_parts ht; refine ⟨r, Finset.mem_univ r, ?_⟩
      fin_cases r <;> [exact hp0.symm.trans (P.part_eq_of_mem ht hr);
        exact hp1.symm.trans (P.part_eq_of_mem ht hr)]
    · fin_cases r <;> [simpa [hp0] using P.part_mem.mpr (Finset.mem_univ 0);
        simpa [hp1] using P.part_mem.mpr (Finset.mem_univ 1)]

/-- Summation over all partitions of `Finset.univ : Finset (Fin 2)` splits into two terms. -/
theorem sum_finpartition_fin_two (f : Finpartition (Finset.univ : Finset (Fin 2)) → ℝ) :
    ∑ P : Finpartition (Finset.univ : Finset (Fin 2)), f P =
      f (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) +
        f (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) := by
  let Ptop := Finpartition.indiscrete (Finset.univ_nonempty (α := Fin 2)).ne_empty
  have hne : Ptop ≠ ⊥ := fun h ↦ by
    have hc := congrArg (fun P ↦ P.parts.card) h; simp [Ptop, Finpartition.indiscrete_parts] at hc
  rw [show (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))) = {Ptop, ⊥} from
    by ext P; simp [finpartition_fin_two_eq P, Ptop], Finset.sum_pair hne]
variable {n : Fin 2 → ℕ}
/-- Matrix representation `Matrix (Fin (n 0)) (Fin (n 1)) ℝ` of a `Fin 2`-order tensor. -/
def matrixOfFinTwoTensor (a : TensorCoord n → ℝ) : Matrix (Fin (n 0)) (Fin (n 1)) ℝ :=
  Matrix.of fun i j ↦ a ((piFinTwoEquiv fun r ↦ Fin (n r)).symm (i, j))

theorem matrixOfFinTwoTensor_def (a : TensorCoord n → ℝ) : matrixOfFinTwoTensor a =
    Matrix.of fun i j ↦ a ((piFinTwoEquiv fun r ↦ Fin (n r)).symm (i, j)) := rfl

@[simp] theorem matrixOfFinTwoTensor_apply (a : TensorCoord n → ℝ) (i : Fin (n 0)) (j : Fin (n 1)) :
    matrixOfFinTwoTensor a i j = a ((piFinTwoEquiv fun r ↦ Fin (n r)).symm (i, j)) := rfl

/-- For `q = 2`, the partition norm at the indiscrete partition equals `Matrix.matrixFrobNorm`. -/
theorem tensorPartitionNorm_fin_two_indiscrete (a : TensorCoord n → ℝ) :
    tensorPartitionNorm a (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) =
      Matrix.matrixFrobNorm (matrixOfFinTwoTensor a) := by
  rw [tensorPartitionNorm_indiscrete (by decide : 1 ≤ 2) a, tensorFrobNorm_def,
    Matrix.matrixFrobNorm_def]
  congr 1; rw [Fintype.sum_equiv (piFinTwoEquiv fun r ↦ Fin (n r)) (fun k ↦ a k ^ 2)
    (fun p : Fin (n 0) × Fin (n 1) ↦ a ((piFinTwoEquiv fun r ↦ Fin (n r)).symm p) ^ 2)
    (fun k ↦ by rw [(piFinTwoEquiv fun r ↦ Fin (n r)).symm_apply_apply k]), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [matrixOfFinTwoTensor_apply, Real.norm_eq_abs, sq_abs]

private def singletonBlockEquiv {q : ℕ} {n : Fin q → ℕ} (r₀ : Fin q) :
    BlockCoord n {r₀} ≃ Fin (n r₀) where
  toFun b := b ⟨r₀, Finset.mem_singleton_self r₀⟩
  invFun i r := cast (congrArg (fun t ↦ Fin (n t)) (Finset.mem_singleton.mp r.2).symm) i
  left_inv _ := funext fun r ↦ by obtain ⟨r', hr'⟩ := r; cases Finset.mem_singleton.mp hr'; rfl
  right_inv _ := rfl

private lemma finTwo_bot_pair_sum (a : TensorCoord n → ℝ) (u : Fin (n 0) → ℝ) (v : Fin (n 1) → ℝ) :
    (∑ k : TensorCoord n, a k * (u (k 0) * v (k 1))) =
      ⟪WithLp.toLp 2 u, WithLp.toLp 2 ((matrixOfFinTwoTensor a).mulVec v)⟫ := by
  rw [Fintype.sum_equiv (piFinTwoEquiv fun r ↦ Fin (n r)) (fun k ↦ a k * (u (k 0) * v (k 1)))
    (fun p : Fin (n 0) × Fin (n 1) ↦ matrixOfFinTwoTensor a p.1 p.2 * (u p.1 * v p.2)) (fun k ↦ by
      rw [matrixOfFinTwoTensor_apply, (piFinTwoEquiv fun r ↦ Fin (n r)).symm_apply_apply k]; rfl),
    Fintype.sum_prod_type, EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    change matrixOfFinTwoTensor a i j * (u i * v j) = matrixOfFinTwoTensor a i j * v j * u i; ring

private lemma finTwo_bot_parts_mem (r : Fin 2) :
    ({r} : Finset (Fin 2)) ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts := by
  rw [Finpartition.parts_bot, Finset.mem_map]; exact ⟨r, Finset.mem_univ r, rfl⟩

private lemma finTwo_bot_parts_univ :
    (Finset.univ : Finset (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts) =
      {⟨{0}, finTwo_bot_parts_mem 0⟩, ⟨{1}, finTwo_bot_parts_mem 1⟩} := by
  ext ⟨I_val, hI⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rw [Finpartition.parts_bot, Finset.mem_map] at hI
  obtain ⟨r, _, hr⟩ := hI; fin_cases r <;> [exact Or.inl (Subtype.ext hr.symm);
    exact Or.inr (Subtype.ext hr.symm)]

private lemma finTwo_bot_parts_ne :
    (⟨{0}, finTwo_bot_parts_mem 0⟩ : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts) ≠
      ⟨{1}, finTwo_bot_parts_mem 1⟩ :=
  fun h ↦ by have h01 := congrArg Subtype.val h; simp at h01

private noncomputable def finTwoBotTest (u : Fin (n 0) → ℝ) (v : Fin (n 1) → ℝ) :
    ∀ I : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts, BlockCoord n I.1 → ℝ :=
  fun I b ↦ if h0 : I.1 = {0} then u (singletonBlockEquiv 0 (castBlock h0 b))
    else if h1 : I.1 = {1} then v (singletonBlockEquiv 1 (castBlock h1 b)) else 0

private lemma finTwoBotTest_feasible {u : Fin (n 0) → ℝ} {v : Fin (n 1) → ℝ}
    (hu : ∑ i : Fin (n 0), u i ^ 2 ≤ 1) (hv : ∑ j : Fin (n 1), v j ^ 2 ≤ 1) :
    ∀ I : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts,
      ∑ b : BlockCoord n I.1, finTwoBotTest u v I b ^ 2 ≤ 1 := fun I ↦ by
  rcases Finset.mem_insert.mp (finTwo_bot_parts_univ ▸ Finset.mem_univ I) with rfl | hI1
  · exact (Fintype.sum_equiv (singletonBlockEquiv 0) _ _
      fun b ↦ by simp [finTwoBotTest]; rfl).trans_le hu
  · obtain rfl := Finset.mem_singleton.mp hI1
    exact (Fintype.sum_equiv (singletonBlockEquiv 1) _ _ fun b ↦ by
      simp [finTwoBotTest, show ({1} : Finset (Fin 2)) ≠ {0} by decide]; rfl).trans_le hv

private lemma finTwo_bot_prod (f : ∀ I : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts,
    BlockCoord n I.1 → ℝ) (k : TensorCoord n) :
    (∏ I : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts,
        f I (tensorBlockRestrict I.1 k)) =
      f ⟨{0}, finTwo_bot_parts_mem 0⟩ (tensorBlockRestrict {0} k) *
        f ⟨{1}, finTwo_bot_parts_mem 1⟩ (tensorBlockRestrict {1} k) := by
  rw [finTwo_bot_parts_univ, Finset.prod_pair finTwo_bot_parts_ne]

private lemma finTwoBotTest_eval (a : TensorCoord n → ℝ) (u : Fin (n 0) → ℝ) (v : Fin (n 1) → ℝ) :
    (∑ k : TensorCoord n, a k * ∏ I : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts,
        finTwoBotTest u v I (tensorBlockRestrict I.1 k)) =
      ⟪WithLp.toLp 2 u, WithLp.toLp 2 ((matrixOfFinTwoTensor a).mulVec v)⟫ := by
  simp_rw [finTwo_bot_prod, show ∀ k : TensorCoord n,
      finTwoBotTest u v ⟨{0}, finTwo_bot_parts_mem 0⟩ (tensorBlockRestrict {0} k) *
        finTwoBotTest u v ⟨{1}, finTwo_bot_parts_mem 1⟩ (tensorBlockRestrict {1} k) =
        u (k 0) * v (k 1)
      from fun k ↦ by simp [finTwoBotTest, show ({1} : Finset (Fin 2)) ≠ {0} by decide]; rfl]
  exact finTwo_bot_pair_sum a u v

private lemma finTwo_opNorm_bound_step (a : TensorCoord n → ℝ)
    (v : EuclideanSpace ℝ (Fin (n 1))) (hv : 0 < ‖v‖) :
    ‖WithLp.toLp 2 ((matrixOfFinTwoTensor a).mulVec v.ofLp)‖ ≤
      tensorPartitionNorm a (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) * ‖v‖ := by
  set w : EuclideanSpace ℝ (Fin (n 0)) := WithLp.toLp 2 ((matrixOfFinTwoTensor a).mulVec v.ofLp)
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · rw [← hw0]; exact mul_nonneg (tensorPartitionNorm_nonneg (by decide) a ⊥) (norm_nonneg v)
  have hdiv : ∀ {ι : Type} [Fintype ι] (z : EuclideanSpace ℝ ι),
      0 < ‖z‖ → ∑ i : ι, (z.ofLp i / ‖z‖) ^ 2 ≤ 1 := fun z hz ↦ le_of_eq <|
    (by simp_rw [div_pow, ← Finset.sum_div, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] :
      ∑ i, (z.ofLp i / ‖z‖) ^ 2 = ‖z‖ ^ 2 / ‖z‖ ^ 2).trans (div_self (pow_ne_zero 2 hz.ne'))
  have hval : ⟪WithLp.toLp 2 (fun i ↦ w.ofLp i / ‖w‖),
      WithLp.toLp 2 ((matrixOfFinTwoTensor a).mulVec (fun j ↦ v.ofLp j / ‖v‖))⟫ = ‖w‖ / ‖v‖ := by
    rw [show WithLp.toLp 2 (fun i ↦ w.ofLp i / ‖w‖) = (1 / ‖w‖) • w by ext i; simp [div_eq_inv_mul],
      show WithLp.toLp 2 ((matrixOfFinTwoTensor a).mulVec (fun j ↦ v.ofLp j / ‖v‖)) =
        (1 / ‖v‖) • w from by ext i; rw [show (fun j ↦ v.ofLp j / ‖v‖) =
          (1 / ‖v‖) • v.ofLp by ext j; simp [div_eq_inv_mul], Matrix.mulVec_smul]; simp [w],
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    field_simp [hw_pos.ne', hv.ne']
  have hle := (le_abs_self _).trans (abs_le_tensorPartitionNorm_mul (by decide : 1 ≤ 2) a
    (finTwoBotTest_feasible (u := fun i ↦ w.ofLp i / ‖w‖) (v := fun j ↦ v.ofLp j / ‖v‖)
      (hdiv w hw_pos) (hdiv v hv)))
  rw [finTwoBotTest_eval, hval, div_le_iff₀ hv] at hle; exact hle

/-- For `q = 2`, the partition norm at the discrete singleton partition `⊥` equals `‖A‖` in
`Matrix.Norms.L2Operator`. -/
theorem tensorPartitionNorm_fin_two_discrete (a : TensorCoord n → ℝ) :
    tensorPartitionNorm a (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) =
      ‖matrixOfFinTwoTensor a‖ := by
  set Pbot : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
  set A := matrixOfFinTwoTensor a
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_tensorPartitionNorm a Pbot) fun _ ⟨x, hx, h⟩ ↦ ?_
    rw [← h]; dsimp only
    let u : Fin (n 0) → ℝ :=
      fun i ↦ x ⟨{0}, finTwo_bot_parts_mem 0⟩ ((singletonBlockEquiv 0).symm i)
    let v : Fin (n 1) → ℝ :=
      fun j ↦ x ⟨{1}, finTwo_bot_parts_mem 1⟩ ((singletonBlockEquiv 1).symm j)
    have hnorm : ∀ {ι : Type} [Fintype ι] (f : ι → ℝ),
        ∑ i : ι, f i ^ 2 ≤ 1 → ‖WithLp.toLp 2 f‖ ≤ 1 := fun f hf ↦ by
      rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using hf
    have hu_norm := hnorm u ((Fintype.sum_equiv (singletonBlockEquiv 0).symm _
      (fun b ↦ x ⟨{0}, finTwo_bot_parts_mem 0⟩ b ^ 2) fun _ ↦ rfl).trans_le
      (hx ⟨{0}, finTwo_bot_parts_mem 0⟩))
    have hv_norm := hnorm v ((Fintype.sum_equiv (singletonBlockEquiv 1).symm _
      (fun b ↦ x ⟨{1}, finTwo_bot_parts_mem 1⟩ b ^ 2) fun _ ↦ rfl).trans_le
      (hx ⟨{1}, finTwo_bot_parts_mem 1⟩))
    simp_rw [show ∀ k : TensorCoord n,
        (∏ I : Pbot.parts, x I (tensorBlockRestrict I.1 k)) = u (k 0) * v (k 1) from fun k ↦ by
      rw [finTwo_bot_prod]; dsimp only [u, v]
      rw [show k 0 = singletonBlockEquiv 0 (tensorBlockRestrict {0} k) from rfl,
        show k 1 = singletonBlockEquiv 1 (tensorBlockRestrict {1} k) from rfl,
        (singletonBlockEquiv 0).symm_apply_apply, (singletonBlockEquiv 1).symm_apply_apply],
      finTwo_bot_pair_sum]
    exact (real_inner_le_norm _ _).trans <| (mul_le_mul hu_norm (Matrix.l2_opNorm_mulVec A
      (WithLp.toLp 2 v)) (norm_nonneg _) zero_le_one).trans <| by
      simpa using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg A))
        zero_le_one
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (tensorPartitionNorm_nonneg (by decide) a Pbot)
      fun v ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
    · have hvz : v = 0 := norm_eq_zero.mp hv0.symm; subst hvz; simp
    · exact finTwo_opNorm_bound_step a v hv_pos
end FinTwoIdentification

/-! ### 3. Decoupled Gaussian Chaos and the `q = 2` Latała Moment Bound -/

section DecoupledGaussianChaos

section ChaosBasic
variable {q : ℕ} {n : Fin q → ℕ}
/-- Decoupled Gaussian chaos of order `q`: `∑ i, a i * ∏ r, g r (i r)`. -/
def decoupledGaussianChaos (a : TensorCoord n → ℝ) (g : ∀ r : Fin q, Fin (n r) → ℝ) : ℝ :=
  ∑ i, a i * ∏ r, g r (i r)

theorem decoupledGaussianChaos_def (a : TensorCoord n → ℝ) (g : ∀ r : Fin q, Fin (n r) → ℝ) :
    decoupledGaussianChaos a g = ∑ i, a i * ∏ r, g r (i r) := rfl

@[simp] theorem decoupledGaussianChaos_zero (g : ∀ r : Fin q, Fin (n r) → ℝ) :
    decoupledGaussianChaos (0 : TensorCoord n → ℝ) g = 0 := by simp [decoupledGaussianChaos_def]

theorem decoupledGaussianChaos_add (a b : TensorCoord n → ℝ) (g : ∀ r : Fin q, Fin (n r) → ℝ) :
    decoupledGaussianChaos (a + b) g = decoupledGaussianChaos a g + decoupledGaussianChaos b g :=
  by simp [decoupledGaussianChaos_def, add_mul, Finset.sum_add_distrib]

theorem decoupledGaussianChaos_sub (a b : TensorCoord n → ℝ) (g : ∀ r : Fin q, Fin (n r) → ℝ) :
    decoupledGaussianChaos (a - b) g = decoupledGaussianChaos a g - decoupledGaussianChaos b g :=
  by simp [decoupledGaussianChaos_def, sub_mul, Finset.sum_sub_distrib]

theorem decoupledGaussianChaos_smul (c : ℝ) (a : TensorCoord n → ℝ)
    (g : ∀ r : Fin q, Fin (n r) → ℝ) :
    decoupledGaussianChaos (c • a) g = c * decoupledGaussianChaos a g :=
  by simp [decoupledGaussianChaos_def, mul_assoc, Finset.mul_sum]

@[simp] theorem decoupledGaussianChaos_neg (a : TensorCoord n → ℝ)
    (g : ∀ r : Fin q, Fin (n r) → ℝ) :
    decoupledGaussianChaos (-a) g = -decoupledGaussianChaos a g :=
  by simp [decoupledGaussianChaos_def, Finset.sum_neg_distrib]

@[fun_prop] theorem continuous_decoupledGaussianChaos (a : TensorCoord n → ℝ) :
    Continuous (fun g : ∀ r : Fin q, Fin (n r) → ℝ ↦ decoupledGaussianChaos a g) := by
  change Continuous fun (g : ∀ r : Fin q, Fin (n r) → ℝ) ↦ ∑ i, a i * ∏ r, g r (i r); fun_prop

theorem measurable_decoupledGaussianChaos (a : TensorCoord n → ℝ) :
    Measurable (fun g : ∀ r : Fin q, Fin (n r) → ℝ ↦ decoupledGaussianChaos a g) :=
  (continuous_decoupledGaussianChaos a).measurable

/-- Cauchy–Schwarz Frobenius–`ℓ²` Lipschitz bound for `decoupledGaussianChaos`. -/
theorem abs_decoupledGaussianChaos_sub_le (a b : TensorCoord n → ℝ)
    (g : ∀ r : Fin q, Fin (n r) → ℝ) :
    |decoupledGaussianChaos a g - decoupledGaussianChaos b g| ≤
      tensorFrobNorm (a - b) * ∏ r : Fin q, ‖WithLp.toLp 2 (g r)‖ := by
  rw [← decoupledGaussianChaos_sub, decoupledGaussianChaos_def]
  have hprod_sq : (∑ i : TensorCoord n, (∏ r : Fin q, g r (i r)) ^ 2) =
      (∏ r : Fin q, ‖WithLp.toLp 2 (g r)‖) ^ 2 := by
    calc ∑ i : TensorCoord n, (∏ r : Fin q, g r (i r)) ^ 2
        = ∑ i : TensorCoord n, ∏ r : Fin q, g r (i r) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.prod_pow Finset.univ 2 _).symm
      _ = ∏ r : Fin q, ∑ j : Fin (n r), g r j ^ 2 := (Fintype.prod_sum (fun r j ↦ g r j ^ 2)).symm
      _ = ∏ r : Fin q, ‖WithLp.toLp 2 (g r)‖ ^ 2 := Finset.prod_congr rfl fun r _ ↦ by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      _ = (∏ r : Fin q, ‖WithLp.toLp 2 (g r)‖) ^ 2 := Finset.prod_pow Finset.univ 2 _
  have hsq : (∑ i : TensorCoord n, (a - b) i * ∏ r : Fin q, g r (i r)) ^ 2 ≤
      (tensorFrobNorm (a - b) * ∏ r : Fin q, ‖WithLp.toLp 2 (g r)‖) ^ 2 := by
    rw [mul_pow, tensorFrobNorm_sq, ← hprod_sq]; exact Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (TensorCoord n)) (a - b) fun i ↦ ∏ r : Fin q, g r (i r)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq
    (mul_nonneg (tensorFrobNorm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))

/-- Zero-mean identity for `decoupledGaussianChaos` under `Measure.pi ν` (`q ≥ 1`). -/
theorem integral_decoupledGaussianChaos_eq_zero (hq : 1 ≤ q) (a : TensorCoord n → ℝ)
    (ν : ∀ r : Fin q, Measure (Fin (n r) → ℝ)) [∀ r, SigmaFinite (ν r)]
    (hint : ∀ r j, Integrable (fun x : Fin (n r) → ℝ ↦ x j) (ν r))
    (hzero : ∀ r j, ∫ x : Fin (n r) → ℝ, x j ∂(ν r) = 0) :
    ∫ g : (∀ r : Fin q, Fin (n r) → ℝ), decoupledGaussianChaos a g ∂(Measure.pi ν) = 0 := by
  simp_rw [decoupledGaussianChaos_def]; rw [integral_finsetSum Finset.univ fun i _ ↦
    (Integrable.fintype_prod_dep (fun r ↦ hint r (i r))).const_mul (a i)]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun r (x : Fin (n r) → ℝ) ↦ x (i r)),
      Finset.prod_eq_zero (Finset.mem_univ (⟨0, hq⟩ : Fin q)) (hzero ⟨0, hq⟩ (i ⟨0, hq⟩)), mul_zero]

/-- Zero-mean identity for `decoupledGaussianChaos` of independent centered vectors (`q ≥ 1`). -/
theorem integral_decoupledGaussianChaos_comp_eq_zero_of_iIndepFun (hq : 1 ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (a : TensorCoord n → ℝ)
    (X : ∀ r : Fin q, Ω → Fin (n r) → ℝ) (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ r, AEMeasurable (X r) μ) (hX_int : ∀ r j, Integrable (fun ω ↦ X r ω j) μ)
    (hX_zero : ∀ r j, ∫ ω, X r ω j ∂μ = 0) :
    ∫ ω, decoupledGaussianChaos a (fun r ↦ X r ω) ∂μ = 0 := by
  have := hX_indep.isProbabilityMeasure
  have : ∀ r, IsProbabilityMeasure (μ.map (X r)) := fun r ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hX_meas r) MeasurableSet.univ]; simp⟩
  rw [← integral_map (aemeasurable_pi_iff.mpr hX_meas)
    (continuous_decoupledGaussianChaos a).aestronglyMeasurable, hX_indep.map_fun_eq_pi_map hX_meas]
  exact integral_decoupledGaussianChaos_eq_zero hq a _
    (fun r j ↦ (integrable_map_measure (continuous_apply j).aestronglyMeasurable (hX_meas r)).mpr
      (hX_int r j)) (fun r j ↦ by
      rw [integral_map (hX_meas r) (continuous_apply j).aestronglyMeasurable]; exact hX_zero r j)

/-- Zero-mean identity under independent standard Gaussians (`q ≥ 1`). -/
theorem integral_decoupledGaussianChaos_pi_gaussianReal_eq_zero (hq : 1 ≤ q)
    (a : TensorCoord n → ℝ) :
    ∫ g : (∀ r : Fin q, Fin (n r) → ℝ), decoupledGaussianChaos a g
        ∂(Measure.pi fun r : Fin q ↦ Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1) = 0 :=
  integral_decoupledGaussianChaos_eq_zero hq a _
    (fun _ _ ↦ integrable_eval ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl))
    (fun _ _ ↦ by rw [integral_eval, integral_id_gaussianReal])
end ChaosBasic
private lemma rpow_le_of_rpow_inv_le_nonneg {x y p : ℝ} (hx : 0 ≤ x) (hp : 0 < p)
    (h : x ^ (1 / p) ≤ y) : x ≤ y ^ p := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h hp.le
  rwa [← Real.rpow_mul hx, one_div_mul_cancel hp.ne', Real.rpow_one] at h1

private lemma lintegral_inner_mulVec_rpow_le {n : Fin 2 → ℕ}
    (A : Matrix (Fin (n 0)) (Fin (n 1)) ℝ) {p : ℝ} (hp : 1 ≤ p) (g₁ : Fin (n 1) → ℝ) :
    (∫⁻ g₀ : Fin (n 0) → ℝ, ‖⟪WithLp.toLp 2 g₀, WithLp.toLp 2 (A.mulVec g₁)⟫‖ₑ ^ p
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ≤
      ENNReal.ofReal ((4 * Real.sqrt p) ^ p * ‖WithLp.toLp 2 (A.mulVec g₁)‖ ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp; set v := WithLp.toLp 2 (A.mulVec g₁)
  have hbd := integral_abs_inner_rpow_le_pi_gaussianReal v hp
  have hlint : (∫⁻ g₀ : Fin (n 0) → ℝ, ‖⟪WithLp.toLp 2 g₀, v⟫‖ₑ ^ p
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) = ENNReal.ofReal (∫ g₀ : Fin (n 0) → ℝ,
        |⟪v, WithLp.toLp 2 g₀⟫| ^ p ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
    simp_rw [show ∀ g₀ : Fin (n 0) → ℝ, ‖⟪WithLp.toLp 2 g₀, v⟫‖ₑ ^ p =
        ENNReal.ofReal (|⟪v, WithLp.toLp 2 g₀⟫| ^ p) from fun g₀ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      congr 2; exact congrArg abs (real_inner_comm _ _)]
    exact (ofReal_integral_eq_lintegral_ofReal hbd.1
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
  exact hlint ▸ ENNReal.ofReal_le_ofReal ((rpow_le_of_rpow_inv_le_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hp0 hbd.2).trans_eq
    (Real.mul_rpow (by positivity) (norm_nonneg v)))

/-- **Latała moment inequality (`q = 2`, standard Lean axioms)**: for `p ≥ 1` and any real
matrix-shaped order-`2` tensor `a`, `decoupledGaussianChaos a g ∈ L^p(μ)` and
`‖C(a)‖_{L^p} ≤ 16 ∑_{P ∈ 𝔓_2} p^{|P|/2} ‖a‖_P` under independent standard Gaussian vectors. -/
theorem latala_gaussian_chaos_moments_two_le (n : Fin 2 → ℕ) (a : TensorCoord n → ℝ) {p : ℝ}
    (hp : 1 ≤ p) :
    MemLp (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p)
        (Measure.pi fun r : Fin 2 ↦ Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1) ∧
      (eLpNorm (fun g ↦ decoupledGaussianChaos a g) (ENNReal.ofReal p)
          (Measure.pi fun r : Fin 2 ↦ Measure.pi fun _ : Fin (n r) ↦ gaussianReal 0 1)).toReal ≤
        16 * ∑ P : Finpartition (Finset.univ : Finset (Fin 2)),
          p ^ ((P.parts.card : ℝ) / 2) * tensorPartitionNorm a P := by
  set μ₀ : Measure (Fin (n 0) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  set μ₁ : Measure (Fin (n 1) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  set A := matrixOfFinTwoTensor a; have hp0 : 0 < p := by linarith
  let F : (Fin (n 0) → ℝ) × (Fin (n 1) → ℝ) → ℝ :=
    fun q ↦ ⟪WithLp.toLp 2 q.1, WithLp.toLp 2 (A.mulVec q.2)⟫
  have hF_cont : Continuous F :=
    ((EuclideanSpace.equiv (Fin (n 0)) ℝ).symm.continuous.comp continuous_fst).inner
      ((EuclideanSpace.equiv (Fin (n 0)) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
        change Continuous fun q : (Fin (n 0) → ℝ) × (Fin (n 1) → ℝ) ↦ ∑ j, A i j * q.2 j; fun_prop)
  have hmp := measurePreserving_piFinTwo fun r : Fin 2 ↦ Measure.pi fun _ : Fin (n r) ↦
    gaussianReal 0 1
  have hcomp : (fun g : ∀ r : Fin 2, Fin (n r) → ℝ ↦ decoupledGaussianChaos a g) =
      F ∘ MeasurableEquiv.piFinTwo (fun r : Fin 2 ↦ Fin (n r) → ℝ) := by
    ext g; simp only [Function.comp_apply, F]
    rw [decoupledGaussianChaos_def]; simp_rw [Fin.prod_univ_two]; exact finTwo_bot_pair_sum a _ _
  have hsum_nn : 0 ≤ Matrix.matrixFrobNorm A + 4 * Real.sqrt p * ‖A‖ :=
    add_nonneg (Matrix.matrixFrobNorm_nonneg A) (mul_nonneg (by positivity) (norm_nonneg A))
  let B := 4 * Real.sqrt p * (Matrix.matrixFrobNorm A + 4 * Real.sqrt p * ‖A‖)
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) hsum_nn
  have hlint_prod : (∫⁻ q, ‖F q‖ₑ ^ p ∂(μ₀.prod μ₁)) ≤ ENNReal.ofReal (B ^ p) := by
    rw [lintegral_prod_symm _ (hF_cont.measurable.eNorm.pow_const p).aemeasurable]
    calc ∫⁻ g₁, (∫⁻ g₀, ‖F (g₀, g₁)‖ₑ ^ p ∂μ₀) ∂μ₁
        ≤ ∫⁻ g₁, ENNReal.ofReal ((4 * Real.sqrt p) ^ p * ‖WithLp.toLp 2 (A.mulVec g₁)‖ ^ p) ∂μ₁ :=
          lintegral_mono (lintegral_inner_mulVec_rpow_le A hp)
      _ = ENNReal.ofReal ((4 * Real.sqrt p) ^ p * ∫ g₁, ‖WithLp.toLp 2 (A.mulVec g₁)‖ ^ p ∂μ₁) := by
          rw [← integral_const_mul]; exact (ofReal_integral_eq_lintegral_ofReal
            ((integrable_norm_mulVec_rpow_pi_gaussianReal A hp).const_mul _) (ae_of_all _ fun _ ↦
              mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))).symm
      _ ≤ ENNReal.ofReal ((4 * Real.sqrt p) ^ p *
            (Matrix.matrixFrobNorm A + 4 * Real.sqrt p * ‖A‖) ^ p) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (rpow_le_of_rpow_inv_le_nonneg
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hp0
            (norm_mulVec_lp_le_pi_gaussianReal A hp)) (by positivity))
      _ = ENNReal.ofReal (B ^ p) := by dsimp only [B]; rw [← Real.mul_rpow (by positivity) hsum_nn]
  have hp_ne : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hp_toR : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hmem_F : MemLp F (ENNReal.ofReal p) (μ₀.prod μ₁) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top
      hF_cont.aestronglyMeasurable, hp_toR]; exact hlint_prod.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hcomp ▸ hmem_F.comp_measurePreserving hmp, ?_⟩
  rw [hcomp, eLpNorm_comp_measurePreserving hF_cont.aestronglyMeasurable hmp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      hF_cont.aestronglyMeasurable, hp_toR, ← ENNReal.toReal_rpow]
  have htoReal_le : ((∫⁻ q, ‖F q‖ₑ ^ p ∂(μ₀.prod μ₁)).toReal) ^ (1 / p) ≤ B := by
    have h2 := Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal
      (Real.rpow_nonneg hB_nn p) hlint_prod) (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [← Real.rpow_mul hB_nn, mul_one_div_cancel hp0.ne', Real.rpow_one] at h2; exact h2
  have hB_eq : B = 4 * Real.sqrt p * Matrix.matrixFrobNorm A + 16 * p * ‖A‖ := by
    dsimp only [B]; rw [mul_add, show 4 * Real.sqrt p * (4 * Real.sqrt p * ‖A‖) =
      16 * (Real.sqrt p * Real.sqrt p) * ‖A‖ by ring, Real.mul_self_sqrt hp0.le]
  rw [sum_finpartition_fin_two, tensorPartitionNorm_fin_two_indiscrete,
    tensorPartitionNorm_fin_two_discrete, show ((Finpartition.indiscrete
      (Finset.univ_nonempty (α := Fin 2)).ne_empty).parts.card : ℝ) / 2 = 1 / 2 by
        simp [Finpartition.indiscrete_parts], show ((⊥ : Finpartition
      (Finset.univ : Finset (Fin 2))).parts.card : ℝ) / 2 = 1 by simp,
    ← Real.sqrt_eq_rpow, Real.rpow_one]
  refine htoReal_le.trans ?_; rw [hB_eq]
  nlinarith [Real.sqrt_nonneg p, Matrix.matrixFrobNorm_nonneg A, norm_nonneg A]

/-- Non-trivial `Fin 2` witness on the `2 × 2` identity tensor: `‖a‖_F = √2`, `‖a‖_top = √2`,
`‖a‖_⊥ = 1`, `‖a‖_⊥ < ‖a‖_top`, and `‖a‖_P ≤ ‖a‖_F` for all `P`. -/
theorem exists_fin_two_partitionNorm_witness :
    ∃ a : TensorCoord (fun _ : Fin 2 ↦ 2) → ℝ, tensorFrobNorm a = Real.sqrt 2 ∧
      tensorPartitionNorm a (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) = Real.sqrt 2 ∧
      tensorPartitionNorm a (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) = 1 ∧
      tensorPartitionNorm a (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) <
        tensorPartitionNorm a (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) ∧
      ∀ P : Finpartition (Finset.univ : Finset (Fin 2)),
        tensorPartitionNorm a P ≤ tensorFrobNorm a := by
  let a : TensorCoord (fun _ : Fin 2 ↦ 2) → ℝ := fun i ↦ if i 0 = i 1 then 1 else 0
  have hmat : matrixOfFinTwoTensor a = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; simp [a, matrixOfFinTwoTensor_apply, Matrix.one_apply]
  have hind : tensorPartitionNorm a (Finpartition.indiscrete Finset.univ_nonempty.ne_empty) =
      Real.sqrt 2 := by
    rw [tensorPartitionNorm_fin_two_indiscrete, hmat, Matrix.matrixFrobNorm_def]
    congr 1; norm_num [Fin.sum_univ_two, Matrix.one_apply]
  have hbot : tensorPartitionNorm a (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) = 1 := by
    rw [tensorPartitionNorm_fin_two_discrete, hmat, ← Matrix.diagonal_one,
      Matrix.l2_opNorm_diagonal]; simp
  refine ⟨a, (tensorPartitionNorm_indiscrete (by decide : 1 ≤ 2) a).symm.trans hind, hind, hbot,
    ?_, fun P ↦ tensorPartitionNorm_le_tensorFrobNorm a P⟩
  rw [hbot, hind, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
end DecoupledGaussianChaos
end ProbabilityTheory
