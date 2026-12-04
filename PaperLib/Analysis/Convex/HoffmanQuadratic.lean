/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.HoffmanMatrix

import PaperLib.LinearAlgebra.Matrix.Majorization.Basic

/-!
# Marshall–Olkin–Arnold Quadratic-Form Characterization of Sorted Majorization

Building on `PaperLib.Analysis.Convex.HoffmanMatrix`, this module develops the
Marshall–Olkin–Arnold quadratic-form criterion for majorization on nonnegative nonincreasing
vectors:

1. **Row-difference prefix positivity (`HoffmanMajorization.IsAntitoneDiffPrefixNonneg`)**:
   matrices whose adjacent row differences have nonnegative prefix sums preserve antitonicity
   on nonnegative antitone vectors, and include all nonnegative antitone diagonal matrices.
2. **Quadratic-form characterization (`HoffmanMajorization.majorizedBy_iff_forall_quadForm_le`)**:
   for nonnegative antitone `x, y : Fin d → ℝ`, `x ≺ y` holds if and only if
   `x ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ (A *ᵥ y)` for all `A` satisfying `IsAntitoneDiffPrefixNonneg A`.
3. **Sharpness witness (`HoffmanMajorization.exists_majorizedBy_quadForm_gt_fin2`)**:
   signed `Fin 2` antitone vectors demonstrating that the nonnegativity hypothesis `0 ≤ x, y`
   cannot be dropped.

## Main declarations

* `HoffmanMajorization.IsAntitoneDiffPrefixNonneg`,
  `HoffmanMajorization.isAntitoneDiffPrefixNonneg_def`,
  `HoffmanMajorization.isAntitoneDiffPrefixNonneg_iff`,
  `HoffmanMajorization.IsAntitoneDiffPrefixNonneg.isSymm`,
  `HoffmanMajorization.IsAntitoneDiffPrefixNonneg.mulVec_antitone`,
  `HoffmanMajorization.isAntitoneDiffPrefixNonneg_diagonal`,
  `HoffmanMajorization.majorizedBy_iff_forall_quadForm_le`,
  `HoffmanMajorization.exists_majorizedBy_quadForm_gt_fin2`

## References

- A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, Chapters 2 and 16.
-/

public section

namespace HoffmanMajorization

open Finset Matrix

/-- A real `d × d` matrix `A` has *nonnegative adjacent-row-difference prefix sums* if `A` is
symmetric and for every adjacent pair of rows `k, k + 1` (`k + 1 < d`) and every column cutoff
`i`, the prefix sum `∑_{j ≤ i} (A_{k, j} - A_{k + 1, j})` is nonnegative. -/
def IsAntitoneDiffPrefixNonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  A.IsSymm ∧ ∀ (k : Fin d) (hk : k.val + 1 < d) (i : Fin d),
    0 ≤ ∑ j ∈ Finset.Iic i, (A k j - A ⟨k.val + 1, hk⟩ j)

/-- Definitional unfolding of `HoffmanMajorization.IsAntitoneDiffPrefixNonneg`. -/
theorem isAntitoneDiffPrefixNonneg_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    IsAntitoneDiffPrefixNonneg A ↔
      A.IsSymm ∧ ∀ (k : Fin d) (hk : k.val + 1 < d) (i : Fin d),
        0 ≤ ∑ j ∈ Finset.Iic i, (A k j - A ⟨k.val + 1, hk⟩ j) := by
  rw [IsAntitoneDiffPrefixNonneg]

/-- Characterization of `HoffmanMajorization.IsAntitoneDiffPrefixNonneg` with implicit matrix
argument. -/
theorem isAntitoneDiffPrefixNonneg_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    IsAntitoneDiffPrefixNonneg A ↔
      A.IsSymm ∧ ∀ (k : Fin d) (hk : k.val + 1 < d) (i : Fin d),
        0 ≤ ∑ j ∈ Finset.Iic i, (A k j - A ⟨k.val + 1, hk⟩ j) :=
  isAntitoneDiffPrefixNonneg_def A

/-- Every matrix satisfying `IsAntitoneDiffPrefixNonneg` is symmetric. -/
theorem IsAntitoneDiffPrefixNonneg.isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsAntitoneDiffPrefixNonneg A) : A.IsSymm :=
  (isAntitoneDiffPrefixNonneg_iff.mp hA).1

/-- Multiplying a nonnegative antitone vector `z` by a matrix `A` satisfying
`IsAntitoneDiffPrefixNonneg` produces an antitone vector `A *ᵥ z`. -/
theorem IsAntitoneDiffPrefixNonneg.mulVec_antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsAntitoneDiffPrefixNonneg A) {z : Fin d → ℝ} (hz0 : ∀ i, 0 ≤ z i) (hz : Antitone z) :
    Antitone (A *ᵥ z) := by
  have hadj : ∀ (k : Fin d) (hk : k.val + 1 < d),
      (A *ᵥ z) ⟨k.val + 1, hk⟩ ≤ (A *ᵥ z) k := by
    intro k hk
    let u : Fin d → ℝ := fun j ↦ A k j - A ⟨k.val + 1, hk⟩ j
    have hdiff : (A *ᵥ z) k - (A *ᵥ z) ⟨k.val + 1, hk⟩ = u ⬝ᵥ z := by
      simp only [Matrix.mulVec, dotProduct, u, sub_mul, sum_sub_distrib]
    suffices h0 : 0 ≤ u ⬝ᵥ z by linarith
    rw [dotProduct_eq_sum_Iic_mul_diff]
    refine sum_nonneg fun m _ ↦ mul_nonneg ((isAntitoneDiffPrefixNonneg_iff.mp hA).2 k hk m) ?_
    split_ifs with hm
    · exact sub_nonneg.mpr (hz (Fin.le_def.mpr (Nat.le_succ m.val)))
    · simpa using hz0 m
  intro i j hij
  have hchain : ∀ n : ℕ, i.val ≤ n → ∀ hn : n < d, (A *ᵥ z) ⟨n, hn⟩ ≤ (A *ᵥ z) i := by
    intro n hin
    induction n, hin using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ n hin ih =>
      intro hn1
      exact (hadj ⟨n, Nat.lt_of_succ_lt hn1⟩ hn1).trans (ih (Nat.lt_of_succ_lt hn1))
  exact hchain j.val (Fin.le_def.mp hij) j.isLt

/-- Any diagonal matrix with nonnegative antitone diagonal entries satisfies
`IsAntitoneDiffPrefixNonneg`. -/
theorem isAntitoneDiffPrefixNonneg_diagonal {d : ℕ} {w : Fin d → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw : Antitone w) : IsAntitoneDiffPrefixNonneg (Matrix.diagonal w) := by
  rw [isAntitoneDiffPrefixNonneg_iff]
  refine ⟨Matrix.isSymm_diagonal w, fun k hk i ↦ ?_⟩
  let k' : Fin d := ⟨k.val + 1, hk⟩
  rw [sum_sub_distrib]
  have hsum_diag : ∀ r : Fin d,
      ∑ j ∈ Iic i, Matrix.diagonal w r j = if r ≤ i then w r else 0 := fun r ↦ by
    simp only [Matrix.diagonal_apply, ← sum_filter]
    by_cases hri : r ≤ i
    · have hf : (Iic i).filter (fun j ↦ r = j) = {r} := by
        ext j; simp only [mem_filter, mem_Iic, mem_singleton]
        exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hri, h.symm⟩⟩
      rw [hf, sum_singleton]; simp [hri]
    · have hf : (Iic i).filter (fun j ↦ r = j) = ∅ := by
        ext j; simp only [mem_filter, mem_Iic, notMem_empty, iff_false, not_and]
        intro hji hrj; exact hri (hrj ▸ hji)
      rw [hf, sum_empty]; simp [hri]
  rw [hsum_diag k, hsum_diag k']
  have hkk' : k ≤ k' := Fin.le_def.mpr (Nat.le_succ k.val)
  by_cases hk'i : k' ≤ i
  · simp [hkk'.trans hk'i, hk'i, sub_nonneg.mpr (hw hkk')]
  · simp only [hk'i, ↓reduceIte, sub_zero]
    split_ifs
    · exact hw0 k
    · exact le_rfl

/-- **Marshall–Olkin–Arnold quadratic-form characterization of majorization:** for nonnegative
antitone vectors `x, y : Fin d → ℝ`, `x ≺ y` holds if and only if `x ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ (A *ᵥ y)`
for every `A` satisfying `IsAntitoneDiffPrefixNonneg A`. -/
theorem majorizedBy_iff_forall_quadForm_le {d : ℕ} {x y : Fin d → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i) (hx : Antitone x) (hy : Antitone y) :
    TauCeti.MajorizedBy x y ↔
      ∀ A : Matrix (Fin d) (Fin d) ℝ, IsAntitoneDiffPrefixNonneg A →
        x ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ (A *ᵥ y) := by
  constructor
  · intro hxy A hA
    have hquad : y ⬝ᵥ (A *ᵥ y) - x ⬝ᵥ (A *ᵥ x) = (y - x) ⬝ᵥ (A *ᵥ (x + y)) := by
      have hsym_xy : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.isSymm.eq, dotProduct_comm]
      simp only [Matrix.mulVec_add, sub_dotProduct, dotProduct_add, hsym_xy]
      ring
    have hz0 : ∀ i, 0 ≤ (x + y) i := fun i ↦ add_nonneg (hx0 i) (hy0 i)
    have hz_anti : Antitone (x + y) := hx.add hy
    have hv_anti : Antitone (A *ᵥ (x + y)) := hA.mulVec_antitone hz0 hz_anti
    rcases prefix_le_and_sum_eq_of_majorizedBy_antitone hx hy hxy with ⟨hpref, hsum⟩
    have hpref' : ∀ k : Fin d, 0 ≤ ∑ j ∈ Iic k, (y - x) j := fun k ↦ by
      simp only [Pi.sub_apply, sum_sub_distrib, sub_nonneg]; exact hpref k
    have hsum' : ∑ j : Fin d, (y - x) j = 0 := by
      simp only [Pi.sub_apply, sum_sub_distrib, sub_eq_zero]; exact hsum.symm
    have hnn := dotProduct_nonneg_of_prefix_nonneg_of_sum_zero hpref' hsum' hv_anti
    linarith
  · intro hq
    have hconst : ∀ c : ℝ, IsAntitoneDiffPrefixNonneg (Matrix.of fun _ _ : Fin d ↦ c) :=
      fun c ↦ isAntitoneDiffPrefixNonneg_iff.mpr
        ⟨by ext i j; simp, fun _ _ _ ↦ by simp⟩
    have hconst_qf : ∀ (c : ℝ) (v : Fin d → ℝ),
        v ⬝ᵥ (Matrix.of (fun _ _ : Fin d ↦ c) *ᵥ v) = c * (∑ i : Fin d, v i) ^ 2 := fun c v ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ← mul_sum, ← sum_mul]
      ring
    have h1 := hq _ (hconst 1)
    have h2 := hq _ (hconst (-1))
    rw [hconst_qf, hconst_qf, one_mul, one_mul] at h1
    rw [hconst_qf, hconst_qf, neg_one_mul, neg_one_mul] at h2
    have hsq_eq : (∑ i : Fin d, x i) ^ 2 = (∑ i : Fin d, y i) ^ 2 := by linarith
    have hx_sum0 : 0 ≤ ∑ i : Fin d, x i := sum_nonneg fun i _ ↦ hx0 i
    have hy_sum0 : 0 ≤ ∑ i : Fin d, y i := sum_nonneg fun i _ ↦ hy0 i
    have hsum_eq : ∑ i : Fin d, x i = ∑ i : Fin d, y i := by nlinarith
    refine TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mpr ⟨?_, hsum_eq⟩
    rw [TauCeti.weaklySubmajorizedBy_iff_forall_fin, TauCeti.decSort_eq_self_of_antitone hx,
      TauCeti.decSort_eq_self_of_antitone hy]
    intro m
    let u : Fin d → ℝ := fun j ↦ if j ≤ m then 1 else 0
    let Am : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ u i * u j
    have hu_anti : Antitone u := fun i j hij ↦ by
      dsimp [u]
      split_ifs with hjm him
      · exact le_rfl
      · exact absurd (hij.trans hjm) him
      · exact zero_le_one
      · exact le_rfl
    have hAm : IsAntitoneDiffPrefixNonneg Am := by
      rw [isAntitoneDiffPrefixNonneg_iff]
      refine ⟨by ext i j; simp [Am, mul_comm], fun k hk i ↦ sum_nonneg fun j _ ↦ ?_⟩
      dsimp [Am]
      rw [← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (hu_anti (Fin.le_def.mpr (Nat.le_succ k.val))))
        (by dsimp [u]; split_ifs <;> positivity)
    have hqf_u : ∀ v : Fin d → ℝ, v ⬝ᵥ (Am *ᵥ v) = (∑ j ∈ Iic m, v j) ^ 2 := fun v ↦ by
      have huv : ∑ j : Fin d, u j * v j = ∑ j ∈ Iic m, v j := by
        simp only [u, ite_mul, one_mul, zero_mul, ← sum_filter]
        have hf : (univ.filter fun j : Fin d ↦ j ≤ m) = Iic m := by ext j; simp
        rw [hf]
      have hmv : ∀ i : Fin d, (Am *ᵥ v) i = u i * ∑ j ∈ Iic m, v j := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, Am, Matrix.of_apply, mul_assoc, ← mul_sum, huv]
      simp only [dotProduct, hmv, ← mul_assoc, mul_comm (v _) (u _), ← sum_mul, huv, sq]
    have hqm := hq Am hAm
    rw [hqf_u, hqf_u] at hqm
    have hxm0 : 0 ≤ ∑ j ∈ Iic m, x j := sum_nonneg fun j _ ↦ hx0 j
    have hym0 : 0 ≤ ∑ j ∈ Iic m, y j := sum_nonneg fun j _ ↦ hy0 j
    nlinarith

/-- Sharpness witness for nonnegativity in `majorizedBy_iff_forall_quadForm_le`: the signed
antitone vectors `x = ![-1, -1]` and `y = ![0, -2]` satisfy `x ≺ y`, yet `A = diagonal ![1, 0]`
satisfies `IsAntitoneDiffPrefixNonneg A` with `y ⬝ᵥ (A *ᵥ y) = 0 < 1 = x ⬝ᵥ (A *ᵥ x)`. -/
theorem exists_majorizedBy_quadForm_gt_fin2 :
    ∃ (x y : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      Antitone x ∧ Antitone y ∧ TauCeti.MajorizedBy x y ∧
        IsAntitoneDiffPrefixNonneg A ∧ y ⬝ᵥ (A *ᵥ y) < x ⬝ᵥ (A *ᵥ x) := by
  let x : Fin 2 → ℝ := ![-1, -1]
  let y : Fin 2 → ℝ := ![0, -2]
  let w : Fin 2 → ℝ := ![1, 0]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal w
  have hx : Antitone x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hy : Antitone y := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [y] at hij ⊢
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> simp [w]
  have hw : Antitone w := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢
  have hxy : TauCeti.MajorizedBy x y := by
    refine TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mpr ⟨?_, ?_⟩
    · rw [TauCeti.weaklySubmajorizedBy_iff_forall_fin, TauCeti.decSort_eq_self_of_antitone hx,
        TauCeti.decSort_eq_self_of_antitone hy]
      intro k
      fin_cases k
      · have h0 : Iic (0 : Fin 2) = {0} := by ext j; fin_cases j <;> simp
        simp [h0, x, y]
      · have h1 : Iic (1 : Fin 2) = univ := by ext j; fin_cases j <;> simp
        simp [h1, Fin.sum_univ_two, x, y]; norm_num
    · simp [Fin.sum_univ_two, x, y]; norm_num
  refine ⟨x, y, A, hx, hy, hxy, isAntitoneDiffPrefixNonneg_diagonal hw0 hw, ?_⟩
  simp [A, w, x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end HoffmanMajorization
