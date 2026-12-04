/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.DualNorm.Basic

import TauCeti.Algebra.Order.BigOperators.Sum.ByParts

/-!
# Top-`k` Vector Norms and Bhatia's Dual Norm Theorem

Top-`k` vector norms (`PaperLib.NormedSpace.topKNorm`), their dual norms
(`PaperLib.NormedSpace.lInfL1MaxNorm`), sorted-entry equivalence
(`PaperLib.NormedSpace.topKNorm_eq_sum_sort`), Bhatia's dual-norm theorem on
`EuclideanSpace ℝ ι`, and explicit `EuclideanSpace ℝ (Fin 3)` specializations and separation
witnesses at `k = 2`.

## Main declarations

* `PaperLib.NormedSpace.topKNorm`, `PaperLib.NormedSpace.topKNorm_def`,
  `PaperLib.NormedSpace.topKNorm_zero`, `PaperLib.NormedSpace.topKNorm_zero_right`,
  `PaperLib.NormedSpace.topKNorm_neg`, `PaperLib.NormedSpace.topKNorm_smul`,
  `PaperLib.NormedSpace.topKNorm_mono`, `PaperLib.NormedSpace.topKNorm_le_iff`,
  `PaperLib.NormedSpace.topKNorm_eq_sum_abs_of_card_le`,
  `PaperLib.NormedSpace.topKNorm_eq_sum_of_antitone`,
  `PaperLib.NormedSpace.topKNorm_eq_sum_sort`, `PaperLib.NormedSpace.isNormFun_topKNorm`.
* `PaperLib.NormedSpace.lInfL1MaxNorm`, `PaperLib.NormedSpace.lInfL1MaxNorm_def`,
  `PaperLib.NormedSpace.lInfL1MaxNorm_zero`, `PaperLib.NormedSpace.lInfL1MaxNorm_neg`,
  `PaperLib.NormedSpace.lInfL1MaxNorm_smul`, `PaperLib.NormedSpace.lInfL1MaxNorm_le_iff`,
  `PaperLib.NormedSpace.isNormFun_lInfL1MaxNorm`.
* `PaperLib.NormedSpace.dualNorm_lInfL1MaxNorm`, `PaperLib.NormedSpace.dualNorm_topKNorm`.
* `PaperLib.NormedSpace.topKNorm_fin_three_two`,
  `PaperLib.NormedSpace.normUnitBall_topKNorm_fin_three_two`,
  `PaperLib.NormedSpace.dualNorm_topKNorm_fin_three_two`,
  `PaperLib.NormedSpace.normUnitBall_dualNorm_topKNorm_fin_three_two`.

## References

* K. Fan, *Maximum Properties and Inequalities for the Eigenvalues of Completely Continuous
  Operators*, Proc. Natl. Acad. Sci. **37** (1951), no. 11, 760–766,
  `doi:10.1073/pnas.37.11.760`.
* L. Mirsky, *Symmetric Gauge Functions and Unitarily Invariant Norms*, Quart. J. Math. **11**
  (1960), no. 1, 50–59, `doi:10.1093/qmath/11.1.50`.
* G. A. Watson, *Characterization of the subdifferential of some matrix norms*, Linear Algebra
  Appl. **170** (1992), 33–45, `doi:10.1016/0024-3795(92)90407-2`.
* R. Bhatia, *Matrix Analysis*, Springer, New York, 1997, `doi:10.1007/978-1-4612-0653-8`.
-/

public section

noncomputable section

open Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

namespace PaperLib.NormedSpace

/-! ### 1. Top-`k` Vector Norm -/

section TopKNorm

variable {ι : Type*}

/-- The **top-`k` vector norm** (Ky Fan vector `k`-norm) on `EuclideanSpace ℝ ι`:
the supremum of `∑ i ∈ s, |x i|` over all index subsets `s : Finset ι` with `s.card ≤ k`. -/
def topKNorm (k : ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  sSup ((fun s : Finset ι ↦ ∑ i ∈ s, |x i|) '' {s : Finset ι | s.card ≤ k})

/-- Definitional expansion of `PaperLib.NormedSpace.topKNorm`. -/
theorem topKNorm_def (k : ℕ) (x : EuclideanSpace ℝ ι) :
    topKNorm k x =
      sSup ((fun s : Finset ι ↦ ∑ i ∈ s, |x i|) '' {s : Finset ι | s.card ≤ k}) := by
  rw [topKNorm]

private lemma topKNormSet_nonempty (k : ℕ) (x : EuclideanSpace ℝ ι) :
    ((fun s : Finset ι ↦ ∑ i ∈ s, |x i|) '' {s : Finset ι | s.card ≤ k}).Nonempty :=
  ⟨0, ∅, by simp, by simp⟩

@[simp, grind =] theorem topKNorm_zero_right (x : EuclideanSpace ℝ ι) :
    topKNorm 0 x = 0 := by
  have h0 : ((fun s : Finset ι ↦ ∑ i ∈ s, |x i|) '' {s : Finset ι | s.card ≤ 0}) = {0} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Nat.le_zero, Finset.card_eq_zero,
      Set.mem_singleton_iff]
    exact ⟨by rintro ⟨s, rfl, rfl⟩; simp, fun h ↦ ⟨∅, rfl, by simp [h]⟩⟩
  rw [topKNorm_def, h0, csSup_singleton]

@[simp, grind =] theorem topKNorm_neg (k : ℕ) (x : EuclideanSpace ℝ ι) :
    topKNorm k (-x) = topKNorm k x := by
  simp only [topKNorm_def, PiLp.neg_apply, abs_neg]

section FiniteTopK

variable [Finite ι]

private lemma topKNormSet_bddAbove (k : ℕ) (x : EuclideanSpace ℝ ι) :
    BddAbove ((fun s : Finset ι ↦ ∑ i ∈ s, |x i|) '' {s : Finset ι | s.card ≤ k}) :=
  let _ := Fintype.ofFinite ι
  ⟨∑ i : ι, |x i|, by
    rintro _ ⟨s, _, rfl⟩
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg (x i)⟩

/-- Every subset `s` of cardinality at most `k` satisfies `∑ i ∈ s, |x i| ≤ topKNorm k x`. -/
theorem sum_abs_le_topKNorm {k : ℕ} {x : EuclideanSpace ℝ ι} {s : Finset ι} (hs : s.card ≤ k) :
    ∑ i ∈ s, |x i| ≤ topKNorm k x :=
  le_csSup (topKNormSet_bddAbove k x) ⟨s, hs, rfl⟩

/-- Attainment of `PaperLib.NormedSpace.topKNorm` by a subset of cardinality at most `k`. -/
theorem exists_finset_sum_abs_eq_topKNorm (k : ℕ) (x : EuclideanSpace ℝ ι) :
    ∃ s : Finset ι, s.card ≤ k ∧ ∑ i ∈ s, |x i| = topKNorm k x := by
  classical
  let _ := Fintype.ofFinite ι
  let S : Finset (Finset ι) := Finset.univ.filter fun s : Finset ι ↦ s.card ≤ k
  have hSne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le k⟩⟩
  obtain ⟨s, hsS, hmax⟩ := S.exists_max_image (fun s : Finset ι ↦ ∑ i ∈ s, |x i|) hSne
  have hs : s.card ≤ k := (Finset.mem_filter.mp hsS).2
  refine ⟨s, hs, le_antisymm (sum_abs_le_topKNorm hs) ?_⟩
  refine csSup_le (topKNormSet_nonempty k x) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hmax t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)

/-- Characterization of `topKNorm k x ≤ r` via all `k`-element subset sums. -/
theorem topKNorm_le_iff {k : ℕ} {x : EuclideanSpace ℝ ι} {r : ℝ} :
    topKNorm k x ≤ r ↔ ∀ s : Finset ι, s.card ≤ k → ∑ i ∈ s, |x i| ≤ r :=
  ⟨fun h s hs ↦ (sum_abs_le_topKNorm hs).trans h,
    fun h ↦ csSup_le (topKNormSet_nonempty k x) (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)⟩

/-- Nonnegativity of `PaperLib.NormedSpace.topKNorm`. -/
theorem topKNorm_nonneg (k : ℕ) (x : EuclideanSpace ℝ ι) : 0 ≤ topKNorm k x := by
  simpa only [Finset.sum_empty] using
    sum_abs_le_topKNorm (k := k) (x := x) (s := ∅) (Nat.zero_le k)

@[simp, grind =] theorem topKNorm_zero (k : ℕ) :
    topKNorm k (0 : EuclideanSpace ℝ ι) = 0 :=
  le_antisymm (topKNorm_le_iff.mpr fun _ _ ↦ by simp) (topKNorm_nonneg k 0)

@[simp, grind =] theorem topKNorm_smul (k : ℕ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    topKNorm k (c • x) = |c| * topKNorm k x := by
  refine le_antisymm ?_ ?_
  · refine topKNorm_le_iff.mpr fun s hs ↦ ?_
    simp_rw [PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_abs_le_topKNorm hs) (abs_nonneg c)
  · obtain ⟨s, hs, heq⟩ := exists_finset_sum_abs_eq_topKNorm k x
    calc |c| * topKNorm k x = |c| * ∑ i ∈ s, |x i| := by rw [heq]
      _ = ∑ i ∈ s, |(c • x) i| := by simp [Finset.mul_sum, abs_mul]
      _ ≤ topKNorm k (c • x) := sum_abs_le_topKNorm hs

/-- Subadditivity of `PaperLib.NormedSpace.topKNorm`. -/
theorem topKNorm_add_le (k : ℕ) (x y : EuclideanSpace ℝ ι) :
    topKNorm k (x + y) ≤ topKNorm k x + topKNorm k y :=
  topKNorm_le_iff.mpr fun s hs ↦ by
    calc ∑ i ∈ s, |(x + y) i| ≤ ∑ i ∈ s, (|x i| + |y i|) :=
          Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
      _ = (∑ i ∈ s, |x i|) + ∑ i ∈ s, |y i| := Finset.sum_add_distrib
      _ ≤ topKNorm k x + topKNorm k y :=
        add_le_add (sum_abs_le_topKNorm hs) (sum_abs_le_topKNorm hs)

/-- Monotonicity of `PaperLib.NormedSpace.topKNorm` in the parameter `k`. -/
@[gcongr] theorem topKNorm_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : EuclideanSpace ℝ ι) :
    topKNorm k₁ x ≤ topKNorm k₂ x :=
  topKNorm_le_iff.mpr fun _ hs ↦ sum_abs_le_topKNorm (hs.trans hk)

/-- For `1 ≤ k`, `topKNorm k x` dominates each entry `|x i|`. -/
theorem abs_apply_le_topKNorm {k : ℕ} (hk : 1 ≤ k) (x : EuclideanSpace ℝ ι) (i : ι) :
    |x i| ≤ topKNorm k x := by
  simpa only [Finset.sum_singleton] using
    sum_abs_le_topKNorm (x := x) (s := {i}) (by simpa only [Finset.card_singleton])

/-- For `1 ≤ k`, `topKNorm k` is a norm (`NormedSpace.IsNormFun`) on `EuclideanSpace ℝ ι`. -/
theorem isNormFun_topKNorm {k : ℕ} (hk : 1 ≤ k) :
    IsNormFun (topKNorm k : EuclideanSpace ℝ ι → ℝ) := by
  refine ⟨topKNorm_nonneg k, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ topKNorm_zero k⟩,
    topKNorm_smul k, topKNorm_add_le k⟩
  ext i
  exact abs_eq_zero.mp (le_antisymm (hx ▸ abs_apply_le_topKNorm hk x i) (abs_nonneg _))

end FiniteTopK

variable [Fintype ι]

/-- When `Fintype.card ι ≤ k`, `topKNorm k x` equals the full `ℓ₁` sum `∑ i : ι, |x i|`. -/
theorem topKNorm_eq_sum_abs_of_card_le {k : ℕ} (hk : Fintype.card ι ≤ k)
    (x : EuclideanSpace ℝ ι) : topKNorm k x = ∑ i : ι, |x i| :=
  le_antisymm (topKNorm_le_iff.mpr fun _ _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
    (sum_abs_le_topKNorm (by simpa only [Finset.card_univ] using hk))

/-- `topKNorm k x` is bounded above by the full `ℓ₁` sum `∑ i : ι, |x i|`. -/
theorem topKNorm_le_sum_abs (k : ℕ) (x : EuclideanSpace ℝ ι) :
    topKNorm k x ≤ ∑ i : ι, |x i| :=
  topKNorm_le_iff.mpr fun _ _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

/-- Equivalence of `topKNorm k x` with the sum of the `min k |ι|` largest absolute coordinates
under any decreasing coordinate permutation `π`. -/
theorem topKNorm_eq_sum_of_antitone (k : ℕ) (x : EuclideanSpace ℝ ι)
    (π : Fin (Fintype.card ι) ≃ ι) (hπ : Antitone fun j ↦ |x (π j)|) :
    topKNorm k x =
      ∑ j : Fin (min k (Fintype.card ι)), |x (π (Fin.castLE (min_le_right _ _) j))| := by
  classical
  let m := min k (Fintype.card ι)
  let S : Finset ι := Finset.univ.image fun j : Fin m ↦ π (Fin.castLE (min_le_right _ _) j)
  have hS_card : S.card ≤ k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.castLE_injective _ (π.injective h)),
      Finset.card_univ, Fintype.card_fin]
    exact min_le_left _ _
  have hS_sum :
      ∑ i ∈ S, |x i| = ∑ j : Fin m, |x (π (Fin.castLE (min_le_right _ _) j))| :=
    Finset.sum_image fun _ _ _ _ h ↦ (π.injective.comp (Fin.castLE_injective _)) h
  refine le_antisymm (topKNorm_le_iff.mpr fun s hs ↦ ?_) ?_
  · let w : ℕ → ℝ := fun j ↦ if h : j < Fintype.card ι then |x (π ⟨j, h⟩)| else 0
    let c : ℕ → ℝ :=
      fun j ↦ if h : j < Fintype.card ι then (if π ⟨j, h⟩ ∈ s then 1 else 0) else 0
    have hs_sum : ∑ i ∈ s, |x i| = ∑ j ∈ Finset.range (Fintype.card ι), w j * c j := by
      rw [← Fin.sum_univ_eq_sum_range]
      calc ∑ i ∈ s, |x i| = ∑ i : ι, (if i ∈ s then |x i| else 0) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ j : Fin (Fintype.card ι), (if π j ∈ s then |x (π j)| else 0) :=
            (Fintype.sum_equiv π _ _ fun _ ↦ rfl).symm
        _ = ∑ j : Fin (Fintype.card ι), w j.1 * c j.1 := Finset.sum_congr rfl fun j _ ↦ by
            by_cases hjs : π j ∈ s <;> simp [w, c, j.isLt, hjs]
    have hck : ∑ j ∈ Finset.range (Fintype.card ι), c j ≤ (m : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hsum_c : ∑ j : Fin (Fintype.card ι), c j.1 = (s.card : ℝ) := by
        have himg : (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ π j ∈ s).image π = s := by
          ext i
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hi ↦ ⟨π.symm i, by simpa, by simp⟩⟩
        have hcard : (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ π j ∈ s).card = s.card := by
          rw [← Finset.card_image_of_injective _ π.injective, himg]
        calc ∑ j : Fin (Fintype.card ι), c j.1
              = ∑ j : Fin (Fintype.card ι), (if π j ∈ s then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun j _ ↦ by simp [c, j.isLt]
          _ = ((Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ π j ∈ s).card : ℝ) := by
              simp [Finset.sum_boole]
          _ = (s.card : ℝ) := by rw [hcard]
      rw [hsum_c, Nat.cast_min]
      exact le_min (Nat.cast_le.mpr hs) (Nat.cast_le.mpr (Finset.card_le_univ s))
    have hle := TauCeti.sum_range_mul_le_sum_range_of_sum_le (w := w) (c := c)
      (min_le_right k (Fintype.card ι))
      (fun j _ hj ↦ by dsimp only [c]; split_ifs <;> norm_num)
      (fun j _ ↦ by dsimp only [c]; split_ifs <;> norm_num)
      hck
      (fun j hj ↦ by
        have hj1 : j + 1 < Fintype.card ι := hj
        have hj0 : j < Fintype.card ι := Nat.lt_of_succ_lt hj
        simp only [w, hj0, hj1, ↓reduceDIte]
        exact hπ (Fin.mk_le_mk.mpr (Nat.le_succ j)))
      (by dsimp only [w]; split_ifs <;> simp [abs_nonneg])
    rw [hs_sum]
    refine hle.trans_eq ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjN : (j : ℕ) < Fintype.card ι := lt_of_lt_of_le j.isLt (min_le_right k (Fintype.card ι))
    simp [w, hjN, Fin.castLE]
  · calc ∑ j : Fin m, |x (π (Fin.castLE (min_le_right _ _) j))| = ∑ i ∈ S, |x i| := hS_sum.symm
      _ ≤ topKNorm k x := sum_abs_le_topKNorm hS_card

/-- Sorted-entry characterization of `PaperLib.NormedSpace.topKNorm` via `Tuple.sortDesc`. -/
theorem topKNorm_eq_sum_sort (k : ℕ) (x : EuclideanSpace ℝ ι) :
    let e := (Fintype.equivFin ι).symm
    let f : Fin (Fintype.card ι) → ℝ := fun j ↦ |x (e j)|
    topKNorm k x =
      ∑ j : Fin (min k (Fintype.card ι)),
        f (Tuple.sortDesc f (Fin.castLE (min_le_right _ _) j)) := by
  intro e f
  have hπ : Antitone fun j ↦ |x (((Tuple.sortDesc f).trans e) j)| := Tuple.antitone_sortDesc f
  exact topKNorm_eq_sum_of_antitone k x ((Tuple.sortDesc f).trans e) hπ

end TopKNorm

/-! ### 2. Mixed `ℓ_∞`–Normalized-`ℓ₁` Dual Norm and Bhatia's Duality Theorem -/

section DualNormBhatia

variable {ι : Type*} [Fintype ι]

/-- The **mixed `ℓ_∞`–normalized-`ℓ₁` norm** `max (k⁻¹ ∑ i, |y i|) (max_i |y i|)` on
`EuclideanSpace ℝ ι`, dual to `PaperLib.NormedSpace.topKNorm k` for `1 ≤ k`. -/
def lInfL1MaxNorm (k : ℕ) (y : EuclideanSpace ℝ ι) : ℝ :=
  max ((k : ℝ)⁻¹ * ∑ i : ι, |y i|) (Finset.univ.fold max 0 fun i ↦ |y i|)

/-- Definitional expansion of `PaperLib.NormedSpace.lInfL1MaxNorm`. -/
theorem lInfL1MaxNorm_def (k : ℕ) (y : EuclideanSpace ℝ ι) :
    lInfL1MaxNorm k y =
      max ((k : ℝ)⁻¹ * ∑ i : ι, |y i|) (Finset.univ.fold max 0 fun i ↦ |y i|) := by
  rw [lInfL1MaxNorm]

private lemma fold_max_abs_nonneg (y : EuclideanSpace ℝ ι) :
    0 ≤ Finset.univ.fold max 0 fun i ↦ |y i| :=
  ((Finset.fold_max_le (Finset.univ.fold max 0 fun i ↦ |y i|)).mp le_rfl).1

private lemma abs_apply_le_fold_max (y : EuclideanSpace ℝ ι) (i : ι) :
    |y i| ≤ Finset.univ.fold max 0 fun j ↦ |y j| :=
  ((Finset.fold_max_le (Finset.univ.fold max 0 fun j ↦ |y j|)).mp le_rfl).2 i (Finset.mem_univ i)

/-- Nonnegativity of `PaperLib.NormedSpace.lInfL1MaxNorm`. -/
theorem lInfL1MaxNorm_nonneg (k : ℕ) (y : EuclideanSpace ℝ ι) : 0 ≤ lInfL1MaxNorm k y :=
  le_max_of_le_right (fold_max_abs_nonneg y)

@[simp, grind =] theorem lInfL1MaxNorm_zero (k : ℕ) :
    lInfL1MaxNorm k (0 : EuclideanSpace ℝ ι) = 0 := by
  refine le_antisymm (max_le (by simp) ((Finset.fold_max_le 0).mpr ⟨le_rfl, fun _ _ ↦ by simp⟩))
    (lInfL1MaxNorm_nonneg k 0)

@[simp, grind =] theorem lInfL1MaxNorm_neg (k : ℕ) (y : EuclideanSpace ℝ ι) :
    lInfL1MaxNorm k (-y) = lInfL1MaxNorm k y := by
  simp only [lInfL1MaxNorm_def, PiLp.neg_apply, abs_neg]

@[simp, grind =] theorem lInfL1MaxNorm_smul (k : ℕ) (c : ℝ) (y : EuclideanSpace ℝ ι) :
    lInfL1MaxNorm k (c • y) = |c| * lInfL1MaxNorm k y := by
  have hfold : (Finset.univ.fold max 0 fun i ↦ |(c • y) i|) =
      |c| * Finset.univ.fold max 0 fun i ↦ |y i| := by
    refine le_antisymm ((Finset.fold_max_le _).mpr ⟨mul_nonneg (abs_nonneg c)
      (fold_max_abs_nonneg y), fun i _ ↦ ?_⟩) ?_
    · rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_fold_max y i) (abs_nonneg c)
    · rcases eq_or_ne c 0 with rfl | hc
      · simp only [zero_smul, PiLp.zero_apply, abs_zero, zero_mul]
        exact ((Finset.fold_max_le (Finset.univ.fold max 0 fun _ : ι ↦ (0 : ℝ))).mp le_rfl).1
      · have hcpos : 0 < |c| := abs_pos.mpr hc
        rw [← le_inv_mul_iff₀ hcpos]
        refine (Finset.fold_max_le _).mpr ⟨mul_nonneg (inv_nonneg.mpr hcpos.le)
          (fold_max_abs_nonneg _), fun i _ ↦ ?_⟩
        rw [le_inv_mul_iff₀ hcpos, ← abs_mul, ← smul_eq_mul, ← PiLp.smul_apply]
        exact abs_apply_le_fold_max (c • y) i
  have hsum : (k : ℝ)⁻¹ * ∑ i : ι, |(c • y) i| = |c| * ((k : ℝ)⁻¹ * ∑ i : ι, |y i|) := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
    ring
  rw [lInfL1MaxNorm_def, lInfL1MaxNorm_def, hsum, hfold, mul_max_of_nonneg _ _ (abs_nonneg c)]

/-- Subadditivity of `PaperLib.NormedSpace.lInfL1MaxNorm`. -/
theorem lInfL1MaxNorm_add_le (k : ℕ) (x y : EuclideanSpace ℝ ι) :
    lInfL1MaxNorm k (x + y) ≤ lInfL1MaxNorm k x + lInfL1MaxNorm k y := by
  rw [lInfL1MaxNorm_def]
  refine max_le ?_ ?_
  · calc (k : ℝ)⁻¹ * ∑ i : ι, |(x + y) i|
        ≤ (k : ℝ)⁻¹ * ∑ i : ι, (|x i| + |y i|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i))
            (inv_nonneg.mpr (Nat.cast_nonneg k))
      _ = (k : ℝ)⁻¹ * ∑ i : ι, |x i| + (k : ℝ)⁻¹ * ∑ i : ι, |y i| := by
          rw [Finset.sum_add_distrib, mul_add]
      _ ≤ lInfL1MaxNorm k x + lInfL1MaxNorm k y :=
          add_le_add (le_max_left _ _) (le_max_left _ _)
  · refine (Finset.fold_max_le _).mpr
      ⟨add_nonneg (lInfL1MaxNorm_nonneg k x) (lInfL1MaxNorm_nonneg k y), fun i _ ↦ ?_⟩
    calc |(x + y) i| ≤ |x i| + |y i| := abs_add_le (x i) (y i)
      _ ≤ (Finset.univ.fold max 0 fun j ↦ |x j|) + (Finset.univ.fold max 0 fun j ↦ |y j|) :=
          add_le_add (abs_apply_le_fold_max x i) (abs_apply_le_fold_max y i)
      _ ≤ lInfL1MaxNorm k x + lInfL1MaxNorm k y :=
          add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Coordinate absolute bound `|y i| ≤ lInfL1MaxNorm k y`. -/
theorem abs_apply_le_lInfL1MaxNorm (k : ℕ) (y : EuclideanSpace ℝ ι) (i : ι) :
    |y i| ≤ lInfL1MaxNorm k y :=
  (abs_apply_le_fold_max y i).trans (le_max_right _ _)

/-- Upper-bound characterization of `lInfL1MaxNorm k y ≤ r` for `1 ≤ k` and `0 ≤ r`. -/
theorem lInfL1MaxNorm_le_iff {k : ℕ} (hk : 1 ≤ k) {y : EuclideanSpace ℝ ι} {r : ℝ}
    (hr : 0 ≤ r) :
    lInfL1MaxNorm k y ≤ r ↔ (∀ i : ι, |y i| ≤ r) ∧ ∑ i : ι, |y i| ≤ (k : ℝ) * r := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [lInfL1MaxNorm_def, max_le_iff, Finset.fold_max_le]
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨fun i ↦ h3 i (Finset.mem_univ i), by rwa [inv_mul_le_iff₀ hkpos] at h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(inv_mul_le_iff₀ hkpos).mpr h2, hr, fun i _ ↦ h1 i⟩

/-- `lInfL1MaxNorm k` is a norm (`NormedSpace.IsNormFun`) on `EuclideanSpace ℝ ι`. -/
theorem isNormFun_lInfL1MaxNorm (k : ℕ) :
    IsNormFun (lInfL1MaxNorm k : EuclideanSpace ℝ ι → ℝ) := by
  refine ⟨lInfL1MaxNorm_nonneg k, fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ lInfL1MaxNorm_zero k⟩,
    lInfL1MaxNorm_smul k, lInfL1MaxNorm_add_le k⟩
  ext i
  exact abs_eq_zero.mp (le_antisymm (hy ▸ abs_apply_le_lInfL1MaxNorm k y i) (abs_nonneg _))

/-- **Bhatia's dual-norm theorem (primal form)**: for `1 ≤ k`, the dual norm of
`PaperLib.NormedSpace.lInfL1MaxNorm k` on `EuclideanSpace ℝ ι` equals
`PaperLib.NormedSpace.topKNorm k`. -/
theorem dualNorm_lInfL1MaxNorm {k : ℕ} (hk : 1 ≤ k) (x : EuclideanSpace ℝ ι) :
    dualNorm (lInfL1MaxNorm k) x = topKNorm k x := by
  have hnorm := isNormFun_lInfL1MaxNorm (ι := ι) k
  refine le_antisymm ?_ ?_
  · refine hnorm.dualNorm_le_iff.mpr fun y hy ↦ ?_
    obtain ⟨hy_inf, hy_sum⟩ := (lInfL1MaxNorm_le_iff hk zero_le_one).mp (mem_normUnitBall_iff.mp hy)
    rw [mul_one] at hy_sum
    let e := (Fintype.equivFin ι).symm
    let f : Fin (Fintype.card ι) → ℝ := fun j ↦ |x (e j)|
    let π : Fin (Fintype.card ι) ≃ ι := (Tuple.sortDesc f).trans e
    have hπ : Antitone fun j ↦ |x (π j)| := Tuple.antitone_sortDesc f
    let m := min k (Fintype.card ι)
    let w : ℕ → ℝ := fun j ↦ if h : j < Fintype.card ι then |x (π ⟨j, h⟩)| else 0
    let c : ℕ → ℝ := fun j ↦ if h : j < Fintype.card ι then |y (π ⟨j, h⟩)| else 0
    have hck : ∑ j ∈ Finset.range (Fintype.card ι), c j ≤ (m : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hsum_c : ∑ j : Fin (Fintype.card ι), c j.1 = ∑ i : ι, |y i| := by
        calc ∑ j : Fin (Fintype.card ι), c j.1 = ∑ j : Fin (Fintype.card ι), |y (π j)| :=
              Finset.sum_congr rfl fun j _ ↦ by simp [c, j.isLt]
          _ = ∑ i : ι, |y i| := Fintype.sum_equiv π _ _ fun _ ↦ rfl
      rw [hsum_c, Nat.cast_min]
      refine le_min hy_sum ?_
      calc ∑ i : ι, |y i| ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hy_inf i
        _ = (Fintype.card ι : ℝ) := by simp
    have hle := TauCeti.sum_range_mul_le_sum_range_of_sum_le (w := w) (c := c)
      (min_le_right k (Fintype.card ι))
      (fun j _ hj ↦ by dsimp only [c]; split_ifs; positivity)
      (fun j hj ↦ by
        have hjN : j < Fintype.card ι := lt_of_lt_of_le hj (min_le_right k (Fintype.card ι))
        simpa [c, hjN] using hy_inf (π ⟨j, hjN⟩))
      hck
      (fun j hj ↦ by
        have hj1 : j + 1 < Fintype.card ι := hj
        have hj0 : j < Fintype.card ι := Nat.lt_of_succ_lt hj
        simp only [w, hj0, hj1, ↓reduceDIte]
        exact hπ (Fin.mk_le_mk.mpr (Nat.le_succ j)))
      (by dsimp only [w]; split_ifs <;> simp [abs_nonneg])
    have hinner : ⟪x, y⟫_ℝ ≤ ∑ j ∈ Finset.range (Fintype.card ι), w j * c j := by
      rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range]
      calc ∑ i : ι, ⟪x i, y i⟫_ℝ = ∑ i : ι, x i * y i :=
            Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
        _ ≤ ∑ i : ι, |x i| * |y i| :=
            Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
        _ = ∑ j : Fin (Fintype.card ι), |x (π j)| * |y (π j)| :=
            (Fintype.sum_equiv π _ _ fun _ ↦ rfl).symm
        _ = ∑ j : Fin (Fintype.card ι), w j.1 * c j.1 :=
            Finset.sum_congr rfl fun j _ ↦ by simp [w, c, j.isLt]
    refine hinner.trans (hle.trans_eq ?_)
    rw [topKNorm_eq_sum_of_antitone k x π hπ, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjN : (j : ℕ) < Fintype.card ι := lt_of_lt_of_le j.isLt (min_le_right k (Fintype.card ι))
    simp [w, hjN, Fin.castLE]
  · refine topKNorm_le_iff.mpr fun s hs ↦ ?_
    classical
    let y : EuclideanSpace ℝ ι :=
      WithLp.toLp 2 fun i ↦ if i ∈ s then (if 0 ≤ x i then (1 : ℝ) else -1) else 0
    have hy_inf : ∀ i : ι, |y i| ≤ 1 := fun i ↦ by
      dsimp only [y]
      split_ifs <;> norm_num
    have hy_sum : ∑ i : ι, |y i| ≤ (k : ℝ) * 1 := by
      rw [mul_one]
      have hterm : ∑ i : ι, |y i| = ∑ i : ι, (if i ∈ s then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [y]
        split_ifs <;> norm_num
      rw [hterm, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun i : ι ↦ i ∈ s) = s := by ext i; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr hs
    have hy_ball : y ∈ normUnitBall (lInfL1MaxNorm k) :=
      mem_normUnitBall_iff.mpr ((lInfL1MaxNorm_le_iff hk zero_le_one).mpr ⟨hy_inf, hy_sum⟩)
    have hdot : ⟪x, y⟫_ℝ = ∑ i ∈ s, |x i| := by
      rw [PiLp.inner_apply]
      have hterm : ∀ i : ι, ⟪x i, y i⟫_ℝ = if i ∈ s then |x i| else 0 := fun i ↦ by
        simp only [RCLike.inner_apply, conj_trivial, y]
        by_cases his : i ∈ s
        · simp only [his, ↓reduceIte]
          split_ifs with hxi
          · rw [one_mul, abs_of_nonneg hxi]
          · rw [neg_one_mul, abs_of_neg (not_le.mp hxi)]
        · simp [his]
      simp_rw [hterm, ← Finset.sum_filter]
      congr 1; ext i; simp
    exact hdot ▸ hnorm.le_dualNorm_of_mem_normUnitBall x hy_ball

/-- **Bhatia's dual-norm theorem (dual form)**: for `1 ≤ k`, the dual norm of
`PaperLib.NormedSpace.topKNorm k` on `EuclideanSpace ℝ ι` equals
`PaperLib.NormedSpace.lInfL1MaxNorm k`. -/
theorem dualNorm_topKNorm {k : ℕ} (hk : 1 ≤ k) (y : EuclideanSpace ℝ ι) :
    dualNorm (topKNorm k) y = lInfL1MaxNorm k y := by
  have hfun : (topKNorm k : EuclideanSpace ℝ ι → ℝ) = dualNorm (lInfL1MaxNorm k) :=
    funext fun x ↦ (dualNorm_lInfL1MaxNorm hk x).symm
  rw [hfun]
  exact (isNormFun_lInfL1MaxNorm k).dualNorm_dualNorm y

end DualNormBhatia

/-! ### 3. Specialization to `EuclideanSpace ℝ (Fin 3)` at `k = 2` and Witnesses -/

section FinThreeTwo

/-- Explicit formula for `topKNorm 2` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem topKNorm_fin_three_two (x : EuclideanSpace ℝ (Fin 3)) :
    topKNorm 2 x = max (|x 0| + |x 1|) (max (|x 0| + |x 2|) (|x 1| + |x 2|)) := by
  refine le_antisymm ?_ ?_
  · refine topKNorm_le_iff.mpr fun s hs ↦ ?_
    rcases (show s ⊆ ({0, 1} : Finset (Fin 3)) ∨ s ⊆ ({0, 2} : Finset (Fin 3)) ∨
        s ⊆ ({1, 2} : Finset (Fin 3)) by
      by_contra hnone
      simp only [not_or, Finset.not_subset] at hnone
      obtain ⟨⟨a2, ha2, ha2'⟩, ⟨a1, ha1, ha1'⟩, ⟨a0, ha0, ha0'⟩⟩ := hnone
      have h2 : (2 : Fin 3) ∈ s := by fin_cases a2 <;> simp_all
      have h1 : (1 : Fin 3) ∈ s := by fin_cases a1 <;> simp_all
      have h0 : (0 : Fin 3) ∈ s := by fin_cases a0 <;> simp_all
      have hsub : ({0, 1, 2} : Finset (Fin 3)) ⊆ s := by
        intro a _; fin_cases a <;> assumption
      have h3 : 3 ≤ s.card := by simpa using Finset.card_le_card hsub
      omega) with hsub | hsub | hsub
    · refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans ?_
      rw [Finset.sum_pair (by decide)]
      exact le_max_left _ _
    · refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans ?_
      rw [Finset.sum_pair (by decide)]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans ?_
      rw [Finset.sum_pair (by decide)]
      exact (le_max_right _ _).trans (le_max_right _ _)
  · refine max_le ?_ (max_le ?_ ?_)
    · have h := sum_abs_le_topKNorm (k := 2) (x := x) (s := {0, 1}) (by decide)
      rwa [Finset.sum_pair (by decide)] at h
    · have h := sum_abs_le_topKNorm (k := 2) (x := x) (s := {0, 2}) (by decide)
      rwa [Finset.sum_pair (by decide)] at h
    · have h := sum_abs_le_topKNorm (k := 2) (x := x) (s := {1, 2}) (by decide)
      rwa [Finset.sum_pair (by decide)] at h

/-- Closed unit ball of `topKNorm 2` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem normUnitBall_topKNorm_fin_three_two :
    normUnitBall (topKNorm 2 : EuclideanSpace ℝ (Fin 3) → ℝ) =
      {x : EuclideanSpace ℝ (Fin 3) | |x 0| + |x 1| ≤ 1} ∩
        {x : EuclideanSpace ℝ (Fin 3) | |x 0| + |x 2| ≤ 1} ∩
        {x : EuclideanSpace ℝ (Fin 3) | |x 1| + |x 2| ≤ 1} := by
  ext x
  simp only [mem_normUnitBall_iff, topKNorm_fin_three_two, max_le_iff, mem_inter_iff,
    mem_ofPred_eq, and_assoc]

/-- Explicit formula for `dualNorm (topKNorm 2)` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem dualNorm_topKNorm_fin_three_two (v : EuclideanSpace ℝ (Fin 3)) :
    dualNorm (topKNorm 2) v =
      max (max |v 0| (max |v 1| |v 2|)) ((|v 0| + |v 1| + |v 2|) / 2) := by
  rw [dualNorm_topKNorm (by norm_num), lInfL1MaxNorm_def, Fin.sum_univ_three]
  have hfold : (Finset.univ.fold max 0 fun i : Fin 3 ↦ |v i|) =
      max |v 0| (max |v 1| |v 2|) := by
    have h01 : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by decide
    rw [h01, Finset.fold_insert (by decide), Finset.fold_insert (by decide),
      Finset.fold_singleton, max_eq_left (abs_nonneg (v 2))]
  rw [hfold, max_comm]
  norm_num [div_eq_inv_mul, add_assoc]

/-- Closed unit ball of `dualNorm (topKNorm 2)` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem normUnitBall_dualNorm_topKNorm_fin_three_two :
    normUnitBall (dualNorm (topKNorm 2 : EuclideanSpace ℝ (Fin 3) → ℝ)) =
      {v : EuclideanSpace ℝ (Fin 3) | ∀ i, |v i| ≤ 1} ∩
        ((2 : ℝ) • {v : EuclideanSpace ℝ (Fin 3) | |v 0| + |v 1| + |v 2| ≤ 1}) := by
  ext v
  simp only [mem_normUnitBall_iff, dualNorm_topKNorm_fin_three_two, max_le_iff, mem_inter_iff,
    mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2 : ℝ) ≠ 0),
    PiLp.smul_apply, smul_eq_mul, abs_mul]
  have hinv : |(2 : ℝ)⁻¹| = 2⁻¹ := abs_of_pos (by norm_num)
  rw [hinv]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, hsum⟩
    refine ⟨fun i ↦ ?_, by linarith⟩
    fin_cases i <;> assumption
  · rintro ⟨hi, hsum⟩
    exact ⟨⟨hi 0, hi 1, hi 2⟩, by linarith⟩

/-- Positive and negative witnesses on `EuclideanSpace ℝ (Fin 3)`:
`(1, 1, 0)` belongs to `normUnitBall (dualNorm (topKNorm 2))` while lying outside
`(1 / 2) • {v | |v 0| + |v 1| + |v 2| ≤ 1}` (and outside `{v | |v 0| + |v 1| + |v 2| ≤ 1}`),
and `topKNorm 0` fails `IsNormFun`. -/
private theorem exists_topKNorm_fin_three_witness :
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    v ∈ normUnitBall (dualNorm (topKNorm 2)) ∧
      v ∉ (1 / 2 : ℝ) • {w : EuclideanSpace ℝ (Fin 3) | |w 0| + |w 1| + |w 2| ≤ 1} ∧
      v ∉ {w : EuclideanSpace ℝ (Fin 3) | |w 0| + |w 1| + |w 2| ≤ 1} ∧
      ¬ IsNormFun (topKNorm 0 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  intro v
  refine ⟨?_, ?_, ?_, fun h0 ↦ ?_⟩
  · rw [normUnitBall_dualNorm_topKNorm_fin_three_two, mem_inter_iff, mem_ofPred_eq,
      Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2 : ℝ) ≠ 0), mem_ofPred_eq]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [v]
    · simp only [PiLp.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), mem_ofPred_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [mem_ofPred_eq]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · have hzero := (h0.eq_zero_iff v).mp (topKNorm_zero_right v)
    have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hzero
    norm_num [v] at hcoord

end FinThreeTwo

end PaperLib.NormedSpace

end
