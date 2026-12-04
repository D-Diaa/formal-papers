module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Subset Sums, Complete Sequences, and Brown's Criterion

This module develops the foundational theory of finite subset sums, complete sequences,
strongly complete sequences of natural numbers, and Brown's completeness criterion (1961).

## Main declarations

- `PaperLib.Nat.subsetSums`, `PaperLib.Nat.subsetSums_def`, `PaperLib.Nat.mem_subsetSums_iff`,
  `PaperLib.Nat.zero_mem_subsetSums`, `PaperLib.Nat.apply_mem_subsetSums`,
  `PaperLib.Nat.subsetSums_comp_subset`, `PaperLib.Nat.subsetSums_shift_subset`,
  `PaperLib.Nat.subsetSums_shift_eq_of_eq_zero`, `PaperLib.Nat.subsetSums_congr`,
  `PaperLib.Nat.add_mem_subsetSums_of_disjoint`: finite subset sums of a sequence `a : ℕ → ℕ` and
  their closure properties.
- `PaperLib.Nat.prefixSubsetSums`, `PaperLib.Nat.prefixSubsetSums_def`,
  `PaperLib.Nat.mem_prefixSubsetSums_iff`, `PaperLib.Nat.zero_mem_prefixSubsetSums`,
  `PaperLib.Nat.prefixSubsetSums_subset_subsetSums`, `PaperLib.Nat.prefixSubsetSums_mono`,
  `PaperLib.Nat.le_sum_range_of_mem_prefixSubsetSums`,
  `PaperLib.Nat.Iic_sum_range_subset_prefixSubsetSums`,
  `PaperLib.Nat.prefixSubsetSums_eq_Iic_sum_range`: prefix subset sums on `{0, ..., N - 1}` and
  their exact interval characterization under the Brown prefix-sum inequality.
- `PaperLib.Nat.IsCompleteSeq`, `PaperLib.Nat.isCompleteSeq_def`,
  `PaperLib.Nat.isCompleteSeq_iff`, `PaperLib.Nat.IsCompleteSeq.of_comp_injective`,
  `PaperLib.Nat.IsCompleteSeq.of_shift`, `PaperLib.Nat.IsCompleteSeq.congr`: completeness (every
  sufficiently large natural number is a finite subset sum).
- `PaperLib.Nat.IsStronglyCompleteSeq`, `PaperLib.Nat.isStronglyCompleteSeq_def`,
  `PaperLib.Nat.isStronglyCompleteSeq_iff`, `PaperLib.Nat.IsStronglyCompleteSeq.isCompleteSeq`,
  `PaperLib.Nat.IsStronglyCompleteSeq.of_comp_injective`,
  `PaperLib.Nat.IsStronglyCompleteSeq.of_shift`, `PaperLib.Nat.IsStronglyCompleteSeq.congr`: strong
  completeness (every natural number is a finite subset sum).
- `PaperLib.Nat.not_mem_subsetSums_of_gt_sum_range`,
  `PaperLib.Nat.isStronglyCompleteSeq_iff_brown_of_exists_pos`,
  `PaperLib.Nat.isStronglyCompleteSeq_iff_brown`,
  `PaperLib.Nat.isStronglyCompleteSeq_of_le_two_mul`: Brown's criterion (1961) characterizing strong
  completeness for monotone sequences of natural numbers, and the doubling corollary.
- `PaperLib.Nat.isStronglyCompleteSeq_two_pow`, `PaperLib.Nat.isCompleteSeq_two_pow`,
  `PaperLib.Nat.isStronglyCompleteSeq_fib_succ`,
  `PaperLib.Nat.isCompleteSeq_and_not_isStronglyCompleteSeq_binary_tail`,
  `PaperLib.Nat.not_isCompleteSeq_two_mul_succ`,
  `PaperLib.Nat.not_isStronglyCompleteSeq_three_pow`: positive and negative examples separating
  completeness, strong completeness, and incompleteness.

## References

- J. L. Brown, *Note on Complete Sequences of Integers*, Amer. Math. Monthly **68** (1961), no. 6,
  557, `doi:10.2307/2311150`.
- R. L. Graham, *Complete sequences of polynomial values*, Duke Math. J. **31** (1964), no. 2,
  `doi:10.1215/s0012-7094-64-03126-6`.
- J. Folkman, *On the Representation of Integers as Sums of Distinct Terms from a Fixed Sequence*,
  Canad. J. Math. **18** (1966), 643–655, `doi:10.4153/cjm-1966-065-2`.
- H. Halberstam and K. F. Roth, *Sequences*, Springer, 1983, ISBN `978-0-387-90801-4`,
  `doi:10.1007/978-1-4613-8227-0`.
- M. B. Nathanson, *Additive Number Theory*, Springer, 1996, ISBN `9781441928481`,
  `doi:10.1007/978-1-4757-3845-2`.
-/

public section

namespace PaperLib.Nat

/-! ### 1. Finite Subset Sums -/

/-- The set of all finite subset sums `∑ i ∈ F, a i` of a sequence `a : ℕ → ℕ`. -/
@[expose] def subsetSums (a : ℕ → ℕ) : Set ℕ :=
  {m | ∃ F : Finset ℕ, ∑ i ∈ F, a i = m}

/-- Definitional equality for `PaperLib.Nat.subsetSums`. -/
theorem subsetSums_def (a : ℕ → ℕ) :
    subsetSums a = {m | ∃ F : Finset ℕ, ∑ i ∈ F, a i = m} :=
  rfl

/-- Membership characterization for `PaperLib.Nat.subsetSums`. -/
@[grind =]
theorem mem_subsetSums_iff {a : ℕ → ℕ} {m : ℕ} :
    m ∈ subsetSums a ↔ ∃ F : Finset ℕ, ∑ i ∈ F, a i = m :=
  Iff.rfl

/-- Zero is always a finite subset sum (via the empty index set). -/
theorem zero_mem_subsetSums (a : ℕ → ℕ) : 0 ∈ subsetSums a :=
  ⟨∅, by simp⟩

/-- Every term `a i` of a sequence belongs to its finite subset sums. -/
theorem apply_mem_subsetSums (a : ℕ → ℕ) (i : ℕ) : a i ∈ subsetSums a :=
  ⟨{i}, by simp⟩

/-- Reindexing along an injective map `f : ℕ → ℕ` can only shrink the set of subset sums. -/
theorem subsetSums_comp_subset {a : ℕ → ℕ} {f : ℕ → ℕ} (hf : Function.Injective f) :
    subsetSums (a ∘ f) ⊆ subsetSums a := by
  rintro m ⟨F, rfl⟩
  refine ⟨F.image f, ?_⟩
  rw [Finset.sum_image (fun x _ y _ hxy ↦ hf hxy)]
  rfl

/-- Shifting a sequence to the left by `m` can only shrink its set of subset sums. -/
theorem subsetSums_shift_subset (a : ℕ → ℕ) (m : ℕ) :
    subsetSums (fun n ↦ a (n + m)) ⊆ subsetSums a :=
  subsetSums_comp_subset (add_left_injective m)

/-- Dropping a leading zero term does not change the set of finite subset sums. -/
theorem subsetSums_shift_eq_of_eq_zero {a : ℕ → ℕ} (h0 : a 0 = 0) :
    subsetSums (fun n ↦ a (n + 1)) = subsetSums a := by
  refine Set.Subset.antisymm (subsetSums_shift_subset a 1) ?_
  rintro m ⟨F, rfl⟩
  refine ⟨(F.erase 0).image (· - 1), ?_⟩
  rw [Finset.sum_image]
  · calc
      ∑ i ∈ F.erase 0, a (i - 1 + 1) = ∑ i ∈ F.erase 0, a i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
      _ = ∑ i ∈ F, a i := by
        by_cases hmem : 0 ∈ F
        · have h := Finset.add_sum_erase F a hmem
          rw [h0, zero_add] at h
          exact h
        · rw [Finset.erase_eq_of_notMem hmem]
  · intro x hx y hy hxy
    dsimp only at hxy
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    omega

/-- Pointwise equal sequences have identical sets of finite subset sums. -/
theorem subsetSums_congr {a b : ℕ → ℕ} (h : ∀ n, a n = b n) :
    subsetSums a = subsetSums b :=
  congrArg subsetSums (funext h)

/-- The sum of two subset sums indexed by disjoint finite sets is again a subset sum. -/
theorem add_mem_subsetSums_of_disjoint (a : ℕ → ℕ) {F G : Finset ℕ} (hFG : Disjoint F G) :
    ∑ i ∈ F, a i + ∑ i ∈ G, a i ∈ subsetSums a :=
  ⟨F ∪ G, Finset.sum_union hFG⟩

/-! ### 2. Prefix Subset Sums -/

/-- The set of finite subset sums of `a : ℕ → ℕ` using only indices strictly less than `N`. -/
@[expose] def prefixSubsetSums (a : ℕ → ℕ) (N : ℕ) : Set ℕ :=
  {m | ∃ F : Finset ℕ, F ⊆ Finset.range N ∧ ∑ i ∈ F, a i = m}

/-- Definitional equality for `PaperLib.Nat.prefixSubsetSums`. -/
theorem prefixSubsetSums_def (a : ℕ → ℕ) (N : ℕ) :
    prefixSubsetSums a N = {m | ∃ F : Finset ℕ, F ⊆ Finset.range N ∧ ∑ i ∈ F, a i = m} :=
  rfl

/-- Membership characterization for `PaperLib.Nat.prefixSubsetSums`. -/
@[grind =]
theorem mem_prefixSubsetSums_iff {a : ℕ → ℕ} {N m : ℕ} :
    m ∈ prefixSubsetSums a N ↔ ∃ F : Finset ℕ, F ⊆ Finset.range N ∧ ∑ i ∈ F, a i = m :=
  Iff.rfl

/-- Zero is always a prefix subset sum (via the empty index set). -/
theorem zero_mem_prefixSubsetSums (a : ℕ → ℕ) (N : ℕ) : 0 ∈ prefixSubsetSums a N :=
  ⟨∅, Finset.empty_subset _, by simp⟩

/-- Every prefix subset sum is a finite subset sum. -/
theorem prefixSubsetSums_subset_subsetSums (a : ℕ → ℕ) (N : ℕ) :
    prefixSubsetSums a N ⊆ subsetSums a :=
  fun _ ⟨F, _, hF⟩ ↦ ⟨F, hF⟩

/-- Prefix subset sums are monotone in the prefix length `N`. -/
theorem prefixSubsetSums_mono {a : ℕ → ℕ} {M N : ℕ} (h : M ≤ N) :
    prefixSubsetSums a M ⊆ prefixSubsetSums a N :=
  fun _ ⟨F, hFM, hF⟩ ↦ ⟨F, hFM.trans (Finset.range_mono h), hF⟩

/-- Every prefix subset sum on `Finset.range N` is bounded above by the full prefix sum. -/
theorem le_sum_range_of_mem_prefixSubsetSums {a : ℕ → ℕ} {N m : ℕ}
    (hm : m ∈ prefixSubsetSums a N) : m ≤ ∑ i ∈ Finset.range N, a i := by
  obtain ⟨F, hFN, rfl⟩ := hm
  exact Finset.sum_le_sum_of_subset hFN

/-- If each term `a j` (`j < N`) is at most `1 + ∑ i ∈ Finset.range j, a i`, then the prefix
subset sums cover the entire initial interval `Set.Iic (∑ i ∈ Finset.range N, a i)`. -/
theorem Iic_sum_range_subset_prefixSubsetSums {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ j < N, a j ≤ 1 + ∑ i ∈ Finset.range j, a i) :
    Set.Iic (∑ i ∈ Finset.range N, a i) ⊆ prefixSubsetSums a N := by
  induction N with
  | zero =>
    intro m hm
    simp only [Set.mem_Iic, Finset.range_zero, Finset.sum_empty, Nat.le_zero] at hm
    subst hm
    exact zero_mem_prefixSubsetSums a 0
  | succ N ih =>
    intro m hm
    have hih : Set.Iic (∑ i ∈ Finset.range N, a i) ⊆ prefixSubsetSums a N :=
      ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hN : a N ≤ 1 + ∑ i ∈ Finset.range N, a i := h N (Nat.lt_succ_self N)
    rw [Set.mem_Iic, Finset.sum_range_succ] at hm
    by_cases hle : m ≤ ∑ i ∈ Finset.range N, a i
    · exact prefixSubsetSums_mono (Nat.le_succ N) (hih hle)
    · have haN : a N ≤ m := by omega
      have hsub : m - a N ≤ ∑ i ∈ Finset.range N, a i := by omega
      obtain ⟨F, hFN, hFsum⟩ := hih hsub
      have hnotMem : N ∉ F := fun hmem ↦ (Finset.mem_range.mp (hFN hmem)).ne rfl
      refine ⟨insert N F, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiF
        · exact Finset.mem_range.mpr (Nat.lt_succ_self i)
        · exact Finset.range_mono (Nat.le_succ N) (hFN hiF)
      · rw [Finset.sum_insert hnotMem, hFsum]
        omega

/-- Under the prefix-sum inequality `∀ j < N, a j ≤ 1 + ∑ i ∈ Finset.range j, a i`, the prefix
subset sums coincide exactly with `Set.Iic (∑ i ∈ Finset.range N, a i)`. -/
theorem prefixSubsetSums_eq_Iic_sum_range {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ j < N, a j ≤ 1 + ∑ i ∈ Finset.range j, a i) :
    prefixSubsetSums a N = Set.Iic (∑ i ∈ Finset.range N, a i) :=
  Set.Subset.antisymm (fun _ hm ↦ le_sum_range_of_mem_prefixSubsetSums hm)
    (Iic_sum_range_subset_prefixSubsetSums h)

/-! ### 3. Complete Sequences -/

/-- A sequence `a : ℕ → ℕ` is *complete* if every sufficiently large natural number is a finite
subset sum of `a`. -/
@[expose] def IsCompleteSeq (a : ℕ → ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop, n ∈ subsetSums a

/-- Definitional equality for `PaperLib.Nat.IsCompleteSeq`. -/
theorem isCompleteSeq_def (a : ℕ → ℕ) :
    IsCompleteSeq a = (∀ᶠ n in Filter.atTop, n ∈ subsetSums a) :=
  rfl

/-- Explicit threshold characterization of `PaperLib.Nat.IsCompleteSeq`. -/
@[grind =]
theorem isCompleteSeq_iff {a : ℕ → ℕ} :
    IsCompleteSeq a ↔ ∃ N, ∀ n ≥ N, n ∈ subsetSums a :=
  Filter.eventually_atTop

/-- If a subsequence along an injective map is complete, then the ambient sequence is complete. -/
theorem IsCompleteSeq.of_comp_injective {a : ℕ → ℕ} {f : ℕ → ℕ} (hf : Function.Injective f)
    (h : IsCompleteSeq (a ∘ f)) : IsCompleteSeq a :=
  h.mono fun _ hn ↦ subsetSums_comp_subset hf hn

/-- If a left shift of a sequence is complete, then the original sequence is complete. -/
theorem IsCompleteSeq.of_shift {a : ℕ → ℕ} {m : ℕ} (h : IsCompleteSeq (fun n ↦ a (n + m))) :
    IsCompleteSeq a :=
  h.of_comp_injective (add_left_injective m)

/-- Completeness is preserved under pointwise equality of sequences. -/
theorem IsCompleteSeq.congr {a b : ℕ → ℕ} (ha : IsCompleteSeq a) (h : ∀ n, a n = b n) :
    IsCompleteSeq b :=
  (funext h) ▸ ha

/-! ### 4. Strongly Complete Sequences -/

/-- A sequence `a : ℕ → ℕ` is *strongly complete* if every natural number is a finite subset sum
of `a`. -/
@[expose] def IsStronglyCompleteSeq (a : ℕ → ℕ) : Prop :=
  subsetSums a = Set.univ

/-- Definitional equality for `PaperLib.Nat.IsStronglyCompleteSeq`. -/
theorem isStronglyCompleteSeq_def (a : ℕ → ℕ) :
    IsStronglyCompleteSeq a = (subsetSums a = Set.univ) :=
  rfl

/-- Pointwise characterization of `PaperLib.Nat.IsStronglyCompleteSeq`. -/
@[grind =]
theorem isStronglyCompleteSeq_iff {a : ℕ → ℕ} :
    IsStronglyCompleteSeq a ↔ ∀ n, n ∈ subsetSums a :=
  Set.eq_univ_iff_forall

/-- Every strongly complete sequence is complete. -/
theorem IsStronglyCompleteSeq.isCompleteSeq {a : ℕ → ℕ} (h : IsStronglyCompleteSeq a) :
    IsCompleteSeq a :=
  Filter.Eventually.of_forall (isStronglyCompleteSeq_iff.mp h)

/-- If a subsequence along an injective map is strongly complete, then the ambient sequence is
strongly complete. -/
theorem IsStronglyCompleteSeq.of_comp_injective {a : ℕ → ℕ} {f : ℕ → ℕ}
    (hf : Function.Injective f) (h : IsStronglyCompleteSeq (a ∘ f)) :
    IsStronglyCompleteSeq a :=
  isStronglyCompleteSeq_iff.mpr fun n ↦
    subsetSums_comp_subset hf (isStronglyCompleteSeq_iff.mp h n)

/-- If a left shift of a sequence is strongly complete, then the original sequence is strongly
complete. -/
theorem IsStronglyCompleteSeq.of_shift {a : ℕ → ℕ} {m : ℕ}
    (h : IsStronglyCompleteSeq (fun n ↦ a (n + m))) : IsStronglyCompleteSeq a :=
  h.of_comp_injective (add_left_injective m)

/-- Strong completeness is preserved under pointwise equality of sequences. -/
theorem IsStronglyCompleteSeq.congr {a b : ℕ → ℕ} (ha : IsStronglyCompleteSeq a)
    (h : ∀ n, a n = b n) : IsStronglyCompleteSeq b :=
  (funext h) ▸ ha

/-! ### 5. Brown's Criterion (1961) -/

/-- If `a` is monotone and `1 + ∑ i ∈ Finset.range j, a i < a j`, then
`1 + ∑ i ∈ Finset.range j, a i` is omitted from the finite subset sums of `a`. -/
theorem not_mem_subsetSums_of_gt_sum_range {a : ℕ → ℕ} {j : ℕ} (hmono : Monotone a)
    (hgt : 1 + ∑ i ∈ Finset.range j, a i < a j) :
    1 + ∑ i ∈ Finset.range j, a i ∉ subsetSums a := by
  rintro ⟨F, hF⟩
  by_cases hex : ∃ k ∈ F, j ≤ k
  · obtain ⟨k, hkF, hjk⟩ := hex
    have h1 : a j ≤ a k := hmono hjk
    have h2 : a k ≤ ∑ i ∈ F, a i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hkF
    omega
  · push Not at hex
    have hsub : F ⊆ Finset.range j := fun k hk ↦ Finset.mem_range.mpr (hex k hk)
    have hle : ∑ i ∈ F, a i ≤ ∑ i ∈ Finset.range j, a i := Finset.sum_le_sum_of_subset hsub
    omega

/-- Brown's criterion for monotone sequences with at least one positive term: `a` is strongly
complete if and only if `a j ≤ 1 + ∑ i ∈ Finset.range j, a i` for every `j`. -/
theorem isStronglyCompleteSeq_iff_brown_of_exists_pos {a : ℕ → ℕ} (hmono : Monotone a)
    (hpos : ∃ k, 0 < a k) :
    IsStronglyCompleteSeq a ↔ ∀ j, a j ≤ 1 + ∑ i ∈ Finset.range j, a i := by
  constructor
  · intro h j
    by_contra hlt
    exact not_mem_subsetSums_of_gt_sum_range (j := j) hmono (by omega)
      (isStronglyCompleteSeq_iff.mp h _)
  · intro h
    obtain ⟨k, hk⟩ := hpos
    rw [isStronglyCompleteSeq_iff]
    intro n
    have hIco_sub : Finset.Ico k (k + n) ⊆ Finset.range (k + n) :=
      fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    have hbound : n ≤ ∑ i ∈ Finset.range (k + n), a i := by
      calc
        n = ∑ _i ∈ Finset.Ico k (k + n), 1 := by
          simp
        _ ≤ ∑ i ∈ Finset.Ico k (k + n), a i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hki : k ≤ i := (Finset.mem_Ico.mp hi).1
          exact Nat.succ_le_of_lt (lt_of_lt_of_le hk (hmono hki))
        _ ≤ ∑ i ∈ Finset.range (k + n), a i := Finset.sum_le_sum_of_subset hIco_sub
    exact prefixSubsetSums_subset_subsetSums a (k + n)
      (Iic_sum_range_subset_prefixSubsetSums (fun j _ ↦ h j) hbound)

/-- Classical Brown's criterion (1961): a monotone sequence `a : ℕ → ℕ` with `a 0 = 1` is strongly
complete if and only if `a j ≤ 1 + ∑ i ∈ Finset.range j, a i` for every `j ≥ 1`. -/
theorem isStronglyCompleteSeq_iff_brown {a : ℕ → ℕ} (h0 : a 0 = 1) (hmono : Monotone a) :
    IsStronglyCompleteSeq a ↔ ∀ j ≥ 1, a j ≤ 1 + ∑ i ∈ Finset.range j, a i := by
  rw [isStronglyCompleteSeq_iff_brown_of_exists_pos hmono ⟨0, by omega⟩]
  constructor
  · intro h j _
    exact h j
  · intro h j
    rcases j with _ | j
    · simp [h0]
    · exact h (j + 1) (Nat.succ_pos j)

/-- Doubling corollary of Brown's criterion: any monotone sequence `a : ℕ → ℕ` with `a 0 = 1` and
`a (n + 1) ≤ 2 * a n` for all `n` is strongly complete. -/
theorem isStronglyCompleteSeq_of_le_two_mul {a : ℕ → ℕ} (h0 : a 0 = 1) (hmono : Monotone a)
    (hdouble : ∀ n, a (n + 1) ≤ 2 * a n) : IsStronglyCompleteSeq a := by
  rw [isStronglyCompleteSeq_iff_brown h0 hmono]
  have hbound : ∀ j, a j ≤ 1 + ∑ i ∈ Finset.range j, a i := by
    intro j
    induction j with
    | zero => simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn := hdouble n
      omega
  intro j _
  exact hbound j

/-! ### 6. Positive and Negative Witnesses -/

/-- The powers of two `2 ^ n` form a strongly complete sequence. -/
theorem isStronglyCompleteSeq_two_pow : IsStronglyCompleteSeq (fun n ↦ 2 ^ n) :=
  isStronglyCompleteSeq_of_le_two_mul rfl
    (fun _ _ h ↦ Nat.pow_le_pow_right (by omega) h)
    (fun n ↦ by rw [pow_succ'])

/-- The powers of two `2 ^ n` form a complete sequence. -/
theorem isCompleteSeq_two_pow : IsCompleteSeq (fun n ↦ 2 ^ n) :=
  isStronglyCompleteSeq_two_pow.isCompleteSeq

/-- The positive-indexed Fibonacci sequence `n ↦ Nat.fib (n + 1)` is strongly complete. -/
theorem isStronglyCompleteSeq_fib_succ : IsStronglyCompleteSeq (fun n ↦ Nat.fib (n + 1)) := by
  refine isStronglyCompleteSeq_of_le_two_mul rfl
    (fun _ _ h ↦ Nat.fib_mono (Nat.add_le_add_right h 1)) ?_
  intro n
  have hle : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_mono (Nat.le_succ n)
  rw [Nat.fib_add_two]
  omega

/-- The sequence `2, 3, 4, 8, 16, ...` is complete (representing every `n ≥ 2`) but not strongly
complete (omitting `1`), showing that completeness is strictly weaker than strong completeness. -/
theorem isCompleteSeq_and_not_isStronglyCompleteSeq_binary_tail :
    IsCompleteSeq (fun n ↦ if n = 0 then 2 else if n = 1 then 3 else 2 ^ n) ∧
      ¬ IsStronglyCompleteSeq (fun n ↦ if n = 0 then 2 else if n = 1 then 3 else 2 ^ n) := by
  set a : ℕ → ℕ := fun n ↦ if n = 0 then 2 else if n = 1 then 3 else 2 ^ n
  have ha0 : a 0 = 2 := rfl
  have ha1 : a 1 = 3 := rfl
  have ha_ge2 : ∀ k, a (k + 2) = 2 ^ (k + 2) := fun k ↦ by
    simp [a]
  have hfour : ∀ q, ∃ H : Finset ℕ, (∀ i ∈ H, 2 ≤ i) ∧ ∑ i ∈ H, a i = 4 * q := by
    intro q
    obtain ⟨G, hG⟩ := isStronglyCompleteSeq_iff.mp isStronglyCompleteSeq_two_pow q
    refine ⟨G.image (· + 2), ?_, ?_⟩
    · intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      omega
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      calc
        ∑ k ∈ G, a (k + 2) = ∑ k ∈ G, 4 * 2 ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [ha_ge2, pow_add]
          ring
        _ = 4 * ∑ k ∈ G, 2 ^ k := (Finset.mul_sum G (fun k ↦ 2 ^ k) 4).symm
        _ = 4 * q := by rw [hG]
  constructor
  · rw [isCompleteSeq_iff]
    refine ⟨2, fun n hn ↦ ?_⟩
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · obtain ⟨H, _, hHsum⟩ := hfour (n / 4)
      exact ⟨H, by omega⟩
    · obtain ⟨H, hH2, hHsum⟩ := hfour ((n - 5) / 4)
      have hdisj : Disjoint ({0, 1} : Finset ℕ) H := by
        rw [Finset.disjoint_left]
        intro i hi hiH
        have := hH2 i hiH
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        omega
      have hmem := add_mem_subsetSums_of_disjoint a hdisj
      have hsum01 : ∑ i ∈ ({0, 1} : Finset ℕ), a i = 5 := by
        simp [ha0, ha1]
      rwa [hsum01, hHsum, show 5 + 4 * ((n - 5) / 4) = n by omega] at hmem
    · obtain ⟨H, hH2, hHsum⟩ := hfour (n / 4)
      have hdisj : Disjoint ({0} : Finset ℕ) H := by
        rw [Finset.disjoint_singleton_left]
        intro h0H
        have := hH2 0 h0H
        omega
      have hmem := add_mem_subsetSums_of_disjoint a hdisj
      have hsum0 : ∑ i ∈ ({0} : Finset ℕ), a i = 2 := by simp [ha0]
      rwa [hsum0, hHsum, show 2 + 4 * (n / 4) = n by omega] at hmem
    · obtain ⟨H, hH2, hHsum⟩ := hfour (n / 4)
      have hdisj : Disjoint ({1} : Finset ℕ) H := by
        rw [Finset.disjoint_singleton_left]
        intro h1H
        have := hH2 1 h1H
        omega
      have hmem := add_mem_subsetSums_of_disjoint a hdisj
      have hsum1 : ∑ i ∈ ({1} : Finset ℕ), a i = 3 := by simp [ha1]
      rwa [hsum1, hHsum, show 3 + 4 * (n / 4) = n by omega] at hmem
  · intro hstrong
    obtain ⟨F, hF⟩ := isStronglyCompleteSeq_iff.mp hstrong 1
    rcases F.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · simp at hF
    · have hk2 : 2 ≤ a k := by
        rcases k with _ | _ | k
        · simp [ha0]
        · simp [ha1]
        · rw [ha_ge2]
          have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have hle : a k ≤ ∑ i ∈ F, a i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
      omega

/-- The sequence of positive even integers `n ↦ 2 * (n + 1)` is not complete, since every finite
subset sum is even. -/
theorem not_isCompleteSeq_two_mul_succ : ¬ IsCompleteSeq (fun n ↦ 2 * (n + 1)) := by
  intro h
  obtain ⟨N, hN⟩ := isCompleteSeq_iff.mp h
  obtain ⟨F, hF⟩ := hN (2 * N + 1) (by omega)
  rw [← Finset.mul_sum] at hF
  omega

/-- The powers of three `3 ^ n` do not form a strongly complete sequence, since `2` is omitted. -/
theorem not_isStronglyCompleteSeq_three_pow : ¬ IsStronglyCompleteSeq (fun n ↦ 3 ^ n) := by
  intro h
  have hnot := not_mem_subsetSums_of_gt_sum_range
    (a := fun n ↦ 3 ^ n) (j := 1)
    (fun _ _ hle ↦ Nat.pow_le_pow_right (by omega) hle)
    (by simp)
  exact hnot (isStronglyCompleteSeq_iff.mp h _)

end PaperLib.Nat
