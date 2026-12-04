/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.OrthantL1Decomposition.Basic
public import PaperLib.Optimization.Minimax.OrthantL1Decomposition.BoxMinimax

import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Single-Orthant Invariance on Coordinate Boxes

Necessary and sufficient algebraic characterization of when an affine residual map
`p ↦ m - A *ᵥ p` keeps a strictly positive coordinate box `coordBox d` inside the closure of its
origin sign orthant `closure (orthantRegion (coordBox d) (fun p ↦ m - A *ᵥ p) (signVecOf m))`,
together with the induced single-orthant `l1Norm` supremum formula.

## Main results

- `PaperLib.Optimization.closure_orthantRegion_coordBox_eq_iff`: for `∀ i, 0 < d i`,
  `closure (orthantRegion (coordBox d) (fun p ↦ m - A *ᵥ p) (signVecOf m)) = coordBox d` holds if
  and only if for every row `j`, `A j i = 0` for all `i` whenever `signVecOf m j = 0`, and
  `∑ i, max (signVecOf m j * A j i) 0 * d i ≤ |m j|` whenever `signVecOf m j ≠ 0`.
- `PaperLib.Optimization.sSup_l1Norm_coordBox_of_closure_eq`: closed-form `l1Norm` supremum on
  `coordBox d` under single-orthant invariance.

## References

- A. Ben-Tal and A. Nemirovski, *Robust convex optimization*, Mathematics of Operations Research
  23(4) (1998), 769--805, doi:10.1287/moor.23.4.769.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
- D. G. Luenberger and Y. Ye, *Linear and Nonlinear Programming*, 3rd ed., Springer, 2008,
  doi:10.1007/978-0-387-74503-9.
-/

public section

namespace PaperLib.Optimization

open Finset Matrix Set
open scoped Topology

section SingleOrthantInvariance

private lemma sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx, neg_one_mul]
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx, one_mul]

private lemma sign_eq_of_sign_mul_pos {s x : ℝ} (hs : s ∈ ({-1, 0, 1} : Set ℝ))
    (hsx : 0 < s * x) : Real.sign x = s := by
  rcases hs with rfl | rfl | rfl
  · have hx : x < 0 := by nlinarith
    rw [Real.sign_of_neg hx]
  · simp at hsx
  · have hx : 0 < x := by nlinarith
    rw [Real.sign_of_pos hx]

private lemma sign_mul_nonneg_of_sign_eq {s x : ℝ} (h : Real.sign x = s) : 0 ≤ s * x := by
  subst h
  rw [sign_mul_self_eq_abs]
  exact abs_nonneg x

/-- Necessary and sufficient algebraic characterization of single-orthant invariance for an affine
residual `p ↦ m - A *ᵥ p` over a strictly positive coordinate box `coordBox d`. -/
theorem closure_orthantRegion_coordBox_eq_iff
    {I J : Type*} [Fintype I] {d : I → ℝ} (hd : ∀ i, 0 < d i) (m : J → ℝ) (A : Matrix J I ℝ) :
    closure (orthantRegion (coordBox d) (fun p ↦ m - A *ᵥ p) (signVecOf m)) =
      coordBox d ↔
      ∀ j, if signVecOf m j = 0 then (∀ i, A j i = 0)
        else ∑ i, max (signVecOf m j * A j i) 0 * d i ≤ |m j| := by
  classical
  let r : (I → ℝ) → J → ℝ := fun p ↦ m - A *ᵥ p
  let s0 : J → ℝ := signVecOf m
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ (hd i).le
  have hr_apply (p : I → ℝ) (j : J) : r p j = m j - ∑ i, A j i * p i := by
    simp only [r, Pi.sub_apply, Matrix.mulVec, dotProduct]
  have hcont : Continuous r := by
    refine continuous_pi fun j ↦ continuous_const.sub ?_
    simp_rw [Matrix.mulVec, dotProduct]
    fun_prop
  constructor
  · intro hcl j
    split_ifs with hsj
    · have hmj : m j = 0 := by
        rw [signVecOf_apply, Real.sign_eq_zero_iff] at hsj
        exact hsj
      intro i
      let ei : I → ℝ := fun k ↦ if k = i then d i else 0
      have hei_mem : ei ∈ closure (orthantRegion (coordBox d) r s0) := by
        rw [hcl, mem_coordBox_iff]
        intro k
        by_cases hk : k = i
        · subst hk
          simp [ei, hd_nonneg]
        · simp [ei, hk, hd_nonneg]
      have hzero : r ei j = 0 := by
        have heq_on : Set.EqOn (fun p ↦ r p j) (fun _ ↦ 0)
            (orthantRegion (coordBox d) r s0) := by
          intro p hp
          have hp_sign := ((mem_orthantRegion_iff _ _ _ _).1 hp).2 j
          dsimp [s0] at hp_sign
          rw [signVecOf_apply, hmj, Real.sign_zero] at hp_sign
          exact Real.sign_eq_zero_iff.1 hp_sign
        exact heq_on.closure ((continuous_apply j).comp hcont) continuous_const hei_mem
      have hmul_zero : A j i * d i = 0 := by
        have hsum : (∑ k, A j k * ei k) = A j i * d i := by
          rw [Finset.sum_eq_single i]
          · simp [ei]
          · intro k _ hk
            simp [ei, hk]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hr_apply, hmj, hsum, zero_sub, neg_eq_zero] at hzero
        exact hzero
      exact (mul_eq_zero.1 hmul_zero).resolve_right (hd i).ne'
    · let p : I → ℝ := fun i ↦ if 0 < s0 j * A j i then d i else 0
      have hp_mem : p ∈ closure (orthantRegion (coordBox d) r s0) := by
        rw [hcl, mem_coordBox_iff]
        intro i
        by_cases hi : 0 < s0 j * A j i
        · simp [p, hi, hd_nonneg]
        · simp [p, hi, hd_nonneg]
      have hnonneg : 0 ≤ s0 j * r p j := by
        have hle_on : orthantRegion (coordBox d) r s0 ⊆ (fun q ↦ s0 j * r q j) ⁻¹' Set.Ici 0 :=
          fun q hq ↦ sign_mul_nonneg_of_sign_eq (((mem_orthantRegion_iff _ _ _ _).1 hq).2 j)
        exact (isClosed_Ici.preimage
          (continuous_const.mul ((continuous_apply j).comp hcont))).closure_subset_iff.2 hle_on
          hp_mem
      have hm_abs : s0 j * m j = |m j| := sign_mul_self_eq_abs (m j)
      have h_expand : s0 j * r p j =
          |m j| - ∑ i, max (s0 j * A j i) 0 * d i := by
        rw [hr_apply, mul_sub, Finset.mul_sum]
        have hsum_eq : (∑ i, s0 j * (A j i * p i)) =
            ∑ i, max (s0 j * A j i) 0 * d i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : 0 < s0 j * A j i
          · simp [p, hi, max_eq_left hi.le, mul_assoc]
          · have hle : s0 j * A j i ≤ 0 := le_of_not_gt hi
            simp [p, hi, max_eq_right hle]
        rw [hm_abs, hsum_eq]
      linarith
  · intro hcond
    refine Subset.antisymm
      ((isClosed_coordBox d).closure_subset_iff.2 (orthantRegion_subset _ _ _)) ?_
    intro p hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hp_box := mem_coordBox_iff.1 hp
    let normp : ℝ := ∑ i, |p i|
    let t : ℝ := min 1 (ε / (2 * (normp + 1)))
    have ht_pos : 0 < t := by
      have hden : 0 < 2 * (normp + 1) := by
        have : 0 ≤ normp := Finset.sum_nonneg fun i _ ↦ abs_nonneg (p i)
        linarith
      exact lt_min zero_lt_one (div_pos hε hden)
    have ht_le_one : t ≤ 1 := min_le_left 1 _
    let pt : I → ℝ := fun i ↦ (1 - t) * p i
    refine ⟨pt, (mem_orthantRegion_iff _ _ _ _).2 ⟨mem_coordBox_iff.2 fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · refine ⟨mul_nonneg (sub_nonneg.2 ht_le_one) (hp_box i).1, ?_⟩
      calc
        (1 - t) * p i ≤ (1 - t) * d i :=
          mul_le_mul_of_nonneg_left (hp_box i).2 (sub_nonneg.2 ht_le_one)
        _ ≤ 1 * d i := mul_le_mul_of_nonneg_right (sub_le_self 1 ht_pos.le) (hd_nonneg i)
        _ = d i := one_mul (d i)
    · have hcondj := hcond j
      split_ifs at hcondj with hsj
      · have hmj : m j = 0 := by
          rw [signVecOf_apply, Real.sign_eq_zero_iff] at hsj
          exact hsj
        have hr_zero : r pt j = 0 := by simp [hr_apply, hmj, hcondj]
        change Real.sign (r pt j) = s0 j
        dsimp [s0]
        rw [signVecOf_apply, hr_zero, hmj]
      · have hmj_ne : m j ≠ 0 := by
          intro h0
          apply hsj
          rw [signVecOf_apply, h0, Real.sign_zero]
        have hmj_pos : 0 < |m j| := abs_pos.2 hmj_ne
        have hm_abs : s0 j * m j = |m j| := sign_mul_self_eq_abs (m j)
        have hsp_nonneg : 0 ≤ s0 j * r p j := by
          have hle_sum : ∑ i, s0 j * A j i * p i ≤ ∑ i, max (s0 j * A j i) 0 * d i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc
              s0 j * A j i * p i ≤ max (s0 j * A j i) 0 * p i :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (hp_box i).1
              _ ≤ max (s0 j * A j i) 0 * d i :=
                mul_le_mul_of_nonneg_left (hp_box i).2 (le_max_right _ _)
          have hexp : s0 j * r p j = |m j| - ∑ i, s0 j * A j i * p i := by
            rw [hr_apply, mul_sub, Finset.mul_sum, hm_abs]
            refine congrArg (|m j| - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
            ring
          linarith
        have hspt_pos : 0 < s0 j * r pt j := by
          have hsum1 : ∑ i, A j i * ((1 - t) * p i) = (1 - t) * ∑ i, A j i * p i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          have hrel : r pt j = (1 - t) * r p j + t * m j := by
            rw [hr_apply, hr_apply]
            dsimp [pt]
            rw [hsum1]
            ring
          rw [hrel]
          have hcalc : s0 j * ((1 - t) * r p j + t * m j) =
              (1 - t) * (s0 j * r p j) + t * |m j| := by
            rw [← hm_abs]
            ring
          rw [hcalc]
          have h1 : 0 ≤ (1 - t) * (s0 j * r p j) :=
            mul_nonneg (sub_nonneg.2 ht_le_one) hsp_nonneg
          have h2 : 0 < t * |m j| := mul_pos ht_pos hmj_pos
          linarith
        exact sign_eq_of_sign_mul_pos (signVecOf_mem_signSupport m j) hspt_pos
    · rw [dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq]
      have habs : |p i - pt i| = t * |p i| := by
        have heq : p i - pt i = t * p i := by
          dsimp [pt]
          ring
        rw [heq, abs_mul, abs_of_pos ht_pos]
      rw [habs]
      have hpi_le : |p i| ≤ normp :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (p k)) (Finset.mem_univ i)
      have ht_bound : t ≤ ε / (2 * (normp + 1)) := min_le_right 1 _
      have hnorm_pos : 0 < normp + 1 := by
        have : 0 ≤ normp := Finset.sum_nonneg fun k _ ↦ abs_nonneg (p k)
        linarith
      have hdiv_nonneg : 0 ≤ ε / (2 * (normp + 1)) := div_nonneg hε.le (by positivity)
      calc
        t * |p i| ≤ (ε / (2 * (normp + 1))) * |p i| :=
          mul_le_mul_of_nonneg_right ht_bound (abs_nonneg (p i))
        _ ≤ (ε / (2 * (normp + 1))) * (normp + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hdiv_nonneg
        _ = ε / 2 := by
          field_simp [hnorm_pos.ne']
        _ < ε := half_lt_self hε

/-- Under single-orthant invariance on `coordBox d`, the supremum of `l1Norm (m - A *ᵥ p)` over
`coordBox d` reduces to a single separable coordinate-box linear maximization. -/
theorem sSup_l1Norm_coordBox_of_closure_eq
    {I J : Type*} [Fintype I] [Fintype J] {d : I → ℝ} (hd : ∀ i, 0 ≤ d i)
    (m : J → ℝ) (A : Matrix J I ℝ)
    (hcl : closure (orthantRegion (coordBox d) (fun p ↦ m - A *ᵥ p) (signVecOf m)) =
      coordBox d) :
    sSup ((fun p ↦ l1Norm (m - A *ᵥ p)) '' coordBox d) =
      l1Norm m + ∑ i, max (-(Aᵀ *ᵥ signVecOf m) i) 0 * d i := by
  let r : (I → ℝ) → J → ℝ := fun p ↦ m - A *ᵥ p
  let s0 : J → ℝ := signVecOf m
  have hcont_r : Continuous r := by
    refine continuous_pi fun j ↦ continuous_const.sub ?_
    simp_rw [Matrix.mulVec, dotProduct]
    fun_prop
  have heq_on : Set.EqOn (fun p ↦ l1Norm (r p)) (fun p ↦ ∑ j, s0 j * r p j) (coordBox d) := by
    rw [← hcl]
    exact fun p hp ↦ l1Norm_eq_sum_of_mem_closure_orthantRegion hcont_r hp
  have himg : (fun p ↦ l1Norm (r p)) '' coordBox d =
      (fun p ↦ l1Norm m + ∑ i, (-(Aᵀ *ᵥ s0) i) * p i) '' coordBox d := by
    ext y
    simp only [Set.mem_image]
    refine exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
    have h1 : l1Norm (r p) = ∑ j, s0 j * r p j := heq_on hp
    rw [h1]
    have hl1m : l1Norm m = ∑ j, s0 j * m j := by
      rw [l1Norm_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [s0]
      rw [signVecOf_apply, sign_mul_self_eq_abs]
    have hsum_swap : (∑ j, s0 j * (A *ᵥ p) j) = ∑ i, (Aᵀ *ᵥ s0) i * p i := by
      simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hlin : (∑ j, s0 j * r p j) = l1Norm m + ∑ i, (-(Aᵀ *ᵥ s0) i) * p i := by
      calc
        ∑ j, s0 j * r p j = ∑ j, (s0 j * m j - s0 j * (A *ᵥ p) j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [r, mul_sub]
        _ = (∑ j, s0 j * m j) - ∑ j, s0 j * (A *ᵥ p) j :=
          Finset.sum_sub_distrib (f := fun j ↦ s0 j * m j) (g := fun j ↦ s0 j * (A *ᵥ p) j)
        _ = l1Norm m - ∑ i, (Aᵀ *ᵥ s0) i * p i := by rw [hl1m, hsum_swap]
        _ = l1Norm m + ∑ i, (-(Aᵀ *ᵥ s0) i) * p i := by
          simp [sub_eq_add_neg, Finset.sum_neg_distrib]
    rw [hlin]
  rw [himg, sSup_add_sum_coordBox hd]

end SingleOrthantInvariance

end PaperLib.Optimization

end
