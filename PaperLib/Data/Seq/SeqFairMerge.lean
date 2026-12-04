/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Topology.Defs.Sequences
public import PaperLib.Data.Seq.LazySeqMetric
public import TauCeti.Topology.MetricSpace.SphericallyComplete

import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Seq.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Sequences

/-!
# Guarded Fixed Points, Fair Interleaving, and Metric-vs-Scott Duality on `Stream'.Seq`

This module develops guarded productivity, coinductive fair interleaving, coinductive filtering,
and the metric-versus-Scott continuity duality on potentially infinite lazy sequences
`Stream'.Seq α`, extending `PaperLib.Data.Seq.seqFirstDiffMetricSpace` and
`PaperLib.Data.Seq.seqPrefixOrderOmegaCPO` from `PaperLib.Data.Seq.LazySeqMetric` under standard
Lean axioms.

## Main definitions

* `PaperLib.Data.Seq.guardedSeqMapFix`: the unique Banach fixed point of a `1`-guarded self-map on
  `Stream'.Seq α`.
* `PaperLib.Data.Seq.fairInterleave`: coinductive fair interleaving of two lazy sequences via
  `Stream'.Seq.corec`.
* `PaperLib.Data.Seq.seqFilter`: coinductive filtering of a lazy sequence by a boolean predicate.
* `PaperLib.Data.Seq.seqPrefixTakeChain`: the `ω`-chain of finite truncations approximating a
  sequence in the prefix order.

## Main results

1. **Prefix-ball characterization, spherical completeness, and compactness**:
   `PaperLib.Data.Seq.take_eq_take_iff_forall_get`,
   `PaperLib.Data.Seq.seqFirstDiffDist_le_pow_iff_take`,
   `PaperLib.Data.Seq.seqFirstDiffMetricSpace_sphericallyCompleteSpace`,
   `PaperLib.Data.Seq.seqFirstDiffMetricSpace_nested_closedBall_nonempty`,
   `PaperLib.Data.Seq.seqFirstDiffMetricSpace_seqCompactSpace`,
   `PaperLib.Data.Seq.lazySeq_prefixMetric_completeBounded`, and the infinite-alphabet sharpness
   result `PaperLib.Data.Seq.not_compactSpace_seq_nat`.
2. **1-guarded productivity and Banach fixed points**:
   `PaperLib.Data.Seq.isGuardedSeqMap_one_iff_take`,
   `PaperLib.Data.Seq.isGuardedSeqMap_one_iff_contractingWith`,
   `PaperLib.Data.Seq.guardedSeqMapFix_eq`, `PaperLib.Data.Seq.guardedSeqMapFix_unique`,
   `PaperLib.Data.Seq.seqFirstDiffDist_iterate_guardedSeqMapFix_le`,
   `PaperLib.Data.Seq.take_iterate_guardedSeqMapFix`,
   `PaperLib.Data.Seq.tendsto_iterate_guardedSeqMapFix`,
   `PaperLib.Data.Seq.guardedContraction_banachUniqueSeqFix`,
   `PaperLib.Data.Seq.guardedSeqMapFix_cons`, `PaperLib.Data.Seq.not_isGuardedSeqMap_tail`, and
   `PaperLib.Data.Seq.tail_exists_two_fixedPoints`.
3. **Coinductive fair interleaving**:
   `PaperLib.Data.Seq.fairInterleave_nil_nil`, `PaperLib.Data.Seq.fairInterleave_nil_cons`,
   `PaperLib.Data.Seq.fairInterleave_get_left`, `PaperLib.Data.Seq.fairInterleave_get_right`,
   `PaperLib.Data.Seq.mem_fairInterleave_iff`,
   `PaperLib.Data.Seq.terminates_fairInterleave_iff`,
   `PaperLib.Data.Seq.toList_fairInterleave_perm`, `PaperLib.Data.Seq.length_fairInterleave`,
   `PaperLib.Data.Seq.length'_fairInterleave`, `PaperLib.Data.Seq.count_toList_fairInterleave`,
   and `PaperLib.Data.Seq.fairInterleave_preservesMembership_count`.
4. **Coinductive filtering, chain compactness, and metric-vs-Scott duality**:
   `PaperLib.Data.Seq.mem_seqFilter_iff`, `PaperLib.Data.Seq.terminates_seqFilter_iff`,
   `PaperLib.Data.Seq.toList_seqFilter`,
   `PaperLib.Data.Seq.seq_eq_omegaSup_seqPrefixTakeChain`,
   `PaperLib.Data.Seq.isCompactElement_seqPrefixOrder_iff_forall_chain`,
   `PaperLib.Data.Seq.omegaScottContinuous_seqFilter`,
   `PaperLib.Data.Seq.not_continuousAt_seqFilter_const_false`,
   `PaperLib.Data.Seq.lipschitzWith_one_fairInterleave_left`,
   `PaperLib.Data.Seq.continuous_fairInterleave_left`,
   `PaperLib.Data.Seq.omegaScottContinuous_fairInterleave_nil`, and
   `PaperLib.Data.Seq.not_omegaScottContinuous_fairInterleave_left`.

## References

* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, Chapters 8–9, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4.
* S. G. Matthews, *Partial Metric Topology*, Annals of the New York Academy of Sciences 728 (1),
  1994, 183–197, doi:10.1111/j.1749-6632.1994.tb44144.x.
* P. America and J. Rutten, *Solving reflexive domain equations in a category of complete metric
  spaces*, Journal of Computer and System Sciences 39 (3), 1989, 343–375,
  doi:10.1016/0022-0000(89)90027-5.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer-Verlag, 1995, Chapter I, Section 2, doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9.
-/

namespace PaperLib.Data.Seq

open Filter Topology
open scoped NNReal

public section

universe u

variable {α : Type u}

/-! ## Section 1: Prefix-Ball Equivalence, Spherical Completeness, and Compactness -/

private theorem seq_cases (s : Stream'.Seq α) :
    s = Stream'.Seq.nil ∨ ∃ a s', s = Stream'.Seq.cons a s' := by
  cases h : s.head with
  | none => exact Or.inl (Stream'.Seq.head_eq_none h)
  | some a => exact Or.inr ⟨a, s.tail, Stream'.Seq.head_eq_some h⟩

private theorem exists_agree_and_seqFirstDiffDist_eq {s t : Stream'.Seq α} (h : s ≠ t) :
    ∃ n : ℕ, (∀ j < n, s.get? j = t.get? j) ∧ seqFirstDiffDist s t = (2 : ℝ)⁻¹ ^ n := by
  classical
  have hex := exists_get?_ne_of_ne h
  let n : ℕ := Nat.find hex
  have hagree : ∀ j < n, s.get? j = t.get? j := by
    intro j hj
    by_contra hne
    exact Nat.find_min hex hj hne
  have hle : seqFirstDiffDist s t ≤ (2 : ℝ)⁻¹ ^ n :=
    (seqFirstDiffDist_le_pow_iff s t n).mpr hagree
  have hnotlt : ¬ seqFirstDiffDist s t < (2 : ℝ)⁻¹ ^ n := by
    rw [seqFirstDiffDist_lt_pow_iff]
    intro hall
    exact Nat.find_spec hex (hall n le_rfl)
  exact ⟨n, hagree, le_antisymm hle (not_lt.mp hnotlt)⟩

private theorem seqFirstDiffDist_eq_one_of_get?_zero_ne {s t : Stream'.Seq α}
    (h : s.get? 0 ≠ t.get? 0) : seqFirstDiffDist s t = 1 := by
  have hle : seqFirstDiffDist s t ≤ (2 : ℝ)⁻¹ ^ 0 := by
    simpa using seqFirstDiffDist_le_one s t
  have hnotlt : ¬ seqFirstDiffDist s t < (2 : ℝ)⁻¹ ^ 0 := by
    rw [seqFirstDiffDist_lt_pow_iff]
    intro hall
    exact h (hall 0 le_rfl)
  simpa using le_antisymm hle (not_lt.mp hnotlt)

/-- Two sequences have identical `take n` lists iff all entries at indices `< n` agree. -/
theorem take_eq_take_iff_forall_get (s t : Stream'.Seq α) (n : ℕ) :
    s.take n = t.take n ↔ ∀ j < n, s.get? j = t.get? j := by
  refine ⟨fun h j hj ↦ by simpa [Stream'.Seq.getElem?_take, hj] using congrArg (·[j]?) h,
    fun h ↦ List.ext_getElem? fun j ↦ ?_⟩
  rw [Stream'.Seq.getElem?_take, Stream'.Seq.getElem?_take]
  split_ifs with hj
  · exact h j hj
  · rfl

/-- Characterization of prefix balls of radius `2⁻¹ ^ n` via equality of `take n`. -/
theorem seqFirstDiffDist_le_pow_iff_take (s t : Stream'.Seq α) (n : ℕ) :
    seqFirstDiffDist s t ≤ (2 : ℝ)⁻¹ ^ n ↔ s.take n = t.take n :=
  (seqFirstDiffDist_le_pow_iff s t n).trans (take_eq_take_iff_forall_get s t n).symm

/-- `Stream'.Seq α` is spherically complete in the prefix ultrametric `seqFirstDiffMetricSpace`. -/
theorem seqFirstDiffMetricSpace_sphericallyCompleteSpace (α : Type u) :
    @TauCeti.SphericallyCompleteSpace (Stream'.Seq α)
      (seqFirstDiffMetricSpace α).toPseudoMetricSpace := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  have _ : IsUltrametricDist (Stream'.Seq α) := (seqFirstDiff_completeUltrametric α).1
  have _ : CompleteSpace (Stream'.Seq α) := (seqFirstDiff_completeUltrametric α).2
  refine TauCeti.sphericallyCompleteSpace_of_dist_eq_zpow (b := (2 : ℝ)) fun x y hne ↦ ?_
  have hxy : x ≠ y := fun h ↦ hne (by simp [h])
  obtain ⟨n, _, hdist⟩ := exists_agree_and_seqFirstDiffDist_eq hxy
  refine ⟨-(n : ℤ), ?_⟩
  change seqFirstDiffDist x y = (2 : ℝ) ^ (-(n : ℤ))
  rw [hdist, zpow_neg, zpow_natCast, inv_pow]

/-- Explicit nested-closed-ball intersection property for `seqFirstDiffMetricSpace α`. -/
theorem seqFirstDiffMetricSpace_nested_closedBall_nonempty (α : Type u)
    (c : ℕ → Stream'.Seq α) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hanti : Antitone (fun n ↦ @Metric.closedBall (Stream'.Seq α)
      (seqFirstDiffMetricSpace α).toPseudoMetricSpace (c n) (r n))) :
    (⋂ n, @Metric.closedBall (Stream'.Seq α)
      (seqFirstDiffMetricSpace α).toPseudoMetricSpace (c n) (r n)).Nonempty := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  have _ : TauCeti.SphericallyCompleteSpace (Stream'.Seq α) :=
    seqFirstDiffMetricSpace_sphericallyCompleteSpace α
  exact TauCeti.SphericallyCompleteSpace.nonempty_iInter_closedBall
    (fun n ↦ le_of_lt (hr n)) hanti

/-- When `α` is finite, `Stream'.Seq α` is sequentially compact in `seqFirstDiffMetricSpace α`. -/
theorem seqFirstDiffMetricSpace_seqCompactSpace (α : Type u) [Finite α] :
    @SeqCompactSpace (Stream'.Seq α)
      (seqFirstDiffMetricSpace α).toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  have _ : CompactSpace (Stream'.Seq α) := seqFirstDiff_compactSpace_of_finite α
  exact compactSpace_iff_seqCompactSpace.mp inferInstance

/-- Bundled metric completeness, ultrametricity, spherical completeness, nested closed-ball
intersection, and Cantor compactness (for finite alphabets) on `seqFirstDiffMetricSpace α`. -/
theorem lazySeq_prefixMetric_completeBounded (α : Type u) :
    @CompleteSpace (Stream'.Seq α) (seqFirstDiffMetricSpace α).toUniformSpace ∧
    @IsUltrametricDist (Stream'.Seq α) (seqFirstDiffMetricSpace α).toDist ∧
    @TauCeti.SphericallyCompleteSpace (Stream'.Seq α)
      (seqFirstDiffMetricSpace α).toPseudoMetricSpace ∧
    (∀ (c : ℕ → Stream'.Seq α) (r : ℕ → ℝ), (∀ n, 0 < r n) →
      Antitone (fun n ↦ @Metric.closedBall (Stream'.Seq α)
        (seqFirstDiffMetricSpace α).toPseudoMetricSpace (c n) (r n)) →
      (⋂ n, @Metric.closedBall (Stream'.Seq α)
        (seqFirstDiffMetricSpace α).toPseudoMetricSpace (c n) (r n)).Nonempty) ∧
    (∀ [Finite α],
      @CompactSpace (Stream'.Seq α)
        (seqFirstDiffMetricSpace α).toUniformSpace.toTopologicalSpace ∧
      @SeqCompactSpace (Stream'.Seq α)
        (seqFirstDiffMetricSpace α).toUniformSpace.toTopologicalSpace ∧
      @TotallyBounded (Stream'.Seq α) (seqFirstDiffMetricSpace α).toUniformSpace Set.univ) :=
  ⟨(seqFirstDiff_completeUltrametric α).2, (seqFirstDiff_completeUltrametric α).1,
   seqFirstDiffMetricSpace_sphericallyCompleteSpace α,
     seqFirstDiffMetricSpace_nested_closedBall_nonempty α,
   ⟨seqFirstDiff_compactSpace_of_finite α, seqFirstDiffMetricSpace_seqCompactSpace α,
    seqFirstDiff_totallyBounded_of_finite α⟩⟩

/-- Sharpness witness: on the infinite alphabet `ℕ`, `Stream'.Seq ℕ` is not compact in
`seqFirstDiffMetricSpace ℕ` (the singletons `cons n nil` are pairwise at distance `1`). -/
theorem not_compactSpace_seq_nat :
    ¬ @CompactSpace (Stream'.Seq ℕ)
      (seqFirstDiffMetricSpace ℕ).toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace (Stream'.Seq ℕ) := seqFirstDiffMetricSpace ℕ
  intro hcomp
  have hseq : SeqCompactSpace (Stream'.Seq ℕ) := compactSpace_iff_seqCompactSpace.mp hcomp
  let u : ℕ → Stream'.Seq ℕ := fun n ↦ Stream'.Seq.cons n Stream'.Seq.nil
  obtain ⟨_, φ, hφ, htend⟩ := hseq.tendsto_subseq u
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq (1 / 2) (by norm_num)
  have hlt : seqFirstDiffDist (u (φ N)) (u (φ (N + 1))) < 1 / 2 :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := ne_of_lt (hφ (Nat.lt_succ_self N))
  have hdist1 : seqFirstDiffDist (u (φ N)) (u (φ (N + 1))) = 1 :=
    seqFirstDiffDist_eq_one_of_get?_zero_ne (by simp [u, hne])
  linarith

/-! ## Section 2: Guarded Productivity and Banach Unique Fixed Points -/

/-- Equivalent formulation of `1`-guardedness (`IsGuardedSeqMap 1`) in terms of `take`. -/
theorem isGuardedSeqMap_one_iff_take (F : Stream'.Seq α → Stream'.Seq α) :
    IsGuardedSeqMap 1 F ↔
      ∀ (n : ℕ) (s t : Stream'.Seq α),
        s.take n = t.take n → (F s).take (n + 1) = (F t).take (n + 1) := by
  refine ⟨fun hF n s t htake ↦ ?_, fun hF s t n hget j hj ↦ ?_⟩
  · rw [take_eq_take_iff_forall_get] at htake ⊢
    exact fun j hj ↦ hF s t n htake j hj
  · exact (take_eq_take_iff_forall_get (F s) (F t) (n + 1)).mp
      (hF n s t ((take_eq_take_iff_forall_get s t n).mpr hget)) j hj

/-- A map on `Stream'.Seq α` is `1`-guarded iff it is a `1/2`-contraction in
`seqFirstDiffMetricSpace α`. -/
theorem isGuardedSeqMap_one_iff_contractingWith (F : Stream'.Seq α → Stream'.Seq α) :
    IsGuardedSeqMap 1 F ↔
      @ContractingWith (Stream'.Seq α) (seqFirstDiffMetricSpace α).toEMetricSpace
        (1 / 2 : ℝ≥0) F := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  refine ⟨fun hF ↦ ?_, fun hC s t n hagree j hj ↦ ?_⟩
  · simpa [one_div] using isGuardedSeqMap_contractingWith (le_refl 1) hF
  · have hlip := lipschitzWith_iff_dist_le_mul.mp hC.2 s t
    have hK_val : ((1 / 2 : ℝ≥0) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [hK_val] at hlip
    have hFst : seqFirstDiffDist (F s) (F t) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
      rw [pow_succ']
      exact hlip.trans (mul_le_mul_of_nonneg_left
        ((seqFirstDiffDist_le_pow_iff s t n).mpr hagree) (by norm_num))
    exact (seqFirstDiffDist_le_pow_iff (F s) (F t) (n + 1)).mp hFst j hj

/-- The unique Banach fixed point of a `1`-guarded self-map on `Stream'.Seq α`. -/
noncomputable def guardedSeqMapFix (F : Stream'.Seq α → Stream'.Seq α)
    (hF : IsGuardedSeqMap 1 F) : Stream'.Seq α :=
  Classical.choose (exists_unique_fixedPoint_of_isGuardedSeqMap (le_refl 1) hF)

/-- `guardedSeqMapFix F hF` is a fixed point of `F`. -/
theorem guardedSeqMapFix_eq (F : Stream'.Seq α → Stream'.Seq α) (hF : IsGuardedSeqMap 1 F) :
    F (guardedSeqMapFix F hF) = guardedSeqMapFix F hF :=
  (Classical.choose_spec (exists_unique_fixedPoint_of_isGuardedSeqMap (le_refl 1) hF)).1

/-- Any fixed point of a `1`-guarded map `F` equals `guardedSeqMapFix F hF`. -/
theorem guardedSeqMapFix_unique (F : Stream'.Seq α → Stream'.Seq α) (hF : IsGuardedSeqMap 1 F)
    {y : Stream'.Seq α} (hy : F y = y) : y = guardedSeqMapFix F hF :=
  (Classical.choose_spec (exists_unique_fixedPoint_of_isGuardedSeqMap (le_refl 1) hF)).2.1 y hy

/-- Sharp `(1 / 2) ^ n` convergence rate of Picard iterates `F^[n] s₀` to the unique fixed
point. -/
theorem seqFirstDiffDist_iterate_guardedSeqMapFix_le (F : Stream'.Seq α → Stream'.Seq α)
    (hF : IsGuardedSeqMap 1 F) (s₀ : Stream'.Seq α) (n : ℕ) :
    seqFirstDiffDist (F^[n] s₀) (guardedSeqMapFix F hF) ≤ (1 / 2 : ℝ) ^ n := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  have hlip : ∀ s t, seqFirstDiffDist (F s) (F t) ≤ (1 / 2 : ℝ) * seqFirstDiffDist s t :=
    fun s t ↦ by
      simpa using lipschitzWith_iff_dist_le_mul.mp
        ((isGuardedSeqMap_one_iff_contractingWith F).mp hF).2 s t
  induction n with
  | zero => simpa using seqFirstDiffDist_le_one s₀ (guardedSeqMapFix F hF)
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← guardedSeqMapFix_eq F hF, pow_succ']
    exact (hlip _ _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- Exact `take n` agreement between `F^[n] s₀` and `guardedSeqMapFix F hF`. -/
theorem take_iterate_guardedSeqMapFix (F : Stream'.Seq α → Stream'.Seq α)
    (hF : IsGuardedSeqMap 1 F) (s₀ : Stream'.Seq α) (n : ℕ) :
    (F^[n] s₀).take n = (guardedSeqMapFix F hF).take n := by
  rw [← seqFirstDiffDist_le_pow_iff_take]
  simpa [one_div] using seqFirstDiffDist_iterate_guardedSeqMapFix_le F hF s₀ n

/-- Picard iterates `F^[n] s₀` converge to `guardedSeqMapFix F hF` in
`seqFirstDiffMetricSpace α`. -/
theorem tendsto_iterate_guardedSeqMapFix (F : Stream'.Seq α → Stream'.Seq α)
    (hF : IsGuardedSeqMap 1 F) (s₀ : Stream'.Seq α) :
    Tendsto (fun n ↦ F^[n] s₀) atTop
      (@nhds (Stream'.Seq α) (seqFirstDiffMetricSpace α).toUniformSpace.toTopologicalSpace
        (guardedSeqMapFix F hF)) :=
  (Classical.choose_spec (exists_unique_fixedPoint_of_isGuardedSeqMap (le_refl 1) hF)).2.2 s₀

/-- Bundled Banach fixed-point theorem for `1`-guarded maps on `Stream'.Seq α`. -/
theorem guardedContraction_banachUniqueSeqFix (F : Stream'.Seq α → Stream'.Seq α)
    (hF : IsGuardedSeqMap 1 F) :
    @ContractingWith (Stream'.Seq α) (seqFirstDiffMetricSpace α).toEMetricSpace
      (1 / 2 : ℝ≥0) F ∧
    (∃! x : Stream'.Seq α, F x = x) ∧
    (∀ s₀ n, seqFirstDiffDist (F^[n] s₀) (guardedSeqMapFix F hF) ≤ (1 / 2 : ℝ) ^ n) ∧
    (∀ s₀ n, (F^[n] s₀).take n = (guardedSeqMapFix F hF).take n) ∧
    (∀ s₀, Tendsto (fun n ↦ F^[n] s₀) atTop
      (@nhds (Stream'.Seq α) (seqFirstDiffMetricSpace α).toUniformSpace.toTopologicalSpace
        (guardedSeqMapFix F hF))) :=
  ⟨(isGuardedSeqMap_one_iff_contractingWith F).mp hF,
   ⟨guardedSeqMapFix F hF, guardedSeqMapFix_eq F hF, fun _ hy ↦ guardedSeqMapFix_unique F hF hy⟩,
   seqFirstDiffDist_iterate_guardedSeqMapFix_le F hF,
   take_iterate_guardedSeqMapFix F hF, tendsto_iterate_guardedSeqMapFix F hF⟩

/-- The unique fixed point of `Stream'.Seq.cons a` is `Stream'.Seq.ofStream (Stream'.const a)`. -/
theorem guardedSeqMapFix_cons (a : α) :
    guardedSeqMapFix (Stream'.Seq.cons a) (isGuardedSeqMap_cons a) =
      Stream'.Seq.ofStream (Stream'.const a) :=
  (guardedSeqMapFix_unique (Stream'.Seq.cons a) (isGuardedSeqMap_cons a)
    (Stream'.Seq.ext fun n ↦ by cases n <;> rfl)).symm

/-- Negative witness: `Stream'.Seq.tail` is not `1`-guarded on any nontrivial alphabet. -/
theorem not_isGuardedSeqMap_tail [Nontrivial α] :
    ¬ IsGuardedSeqMap 1 (Stream'.Seq.tail : Stream'.Seq α → Stream'.Seq α) := by
  intro hF
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  let s : Stream'.Seq α := Stream'.Seq.cons a Stream'.Seq.nil
  let t : Stream'.Seq α := Stream'.Seq.cons a (Stream'.Seq.cons a Stream'.Seq.nil)
  have h0 := hF s t 1 (fun j hj ↦ by obtain rfl := Nat.lt_one_iff.mp hj; simp [s, t]) 0
    (Nat.zero_lt_succ 1)
  simp [s, t] at h0

/-- Negative witness: `Stream'.Seq.tail` fails fixed-point uniqueness on any nontrivial alphabet. -/
theorem tail_exists_two_fixedPoints [Nontrivial α] :
    ∃ x y : Stream'.Seq α, Stream'.Seq.tail x = x ∧ Stream'.Seq.tail y = y ∧ x ≠ y := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact ⟨Stream'.Seq.ofStream (Stream'.const a), Stream'.Seq.ofStream (Stream'.const b),
    Stream'.Seq.ext fun _ ↦ rfl, Stream'.Seq.ext fun _ ↦ rfl,
    fun heq ↦ hab (Option.some.inj (congrArg (·.get? 0) heq))⟩

/-! ## Section 3: Fair Interleaving (`fairInterleave`) -/

private def fairInterleaveStep :
    Stream'.Seq α × Stream'.Seq α → Option (α × (Stream'.Seq α × Stream'.Seq α))
  | (s₁, s₂) =>
    match s₁.destruct with
    | some (a, s₁') => some (a, (s₂, s₁'))
    | none =>
      match s₂.destruct with
      | some (b, s₂') => some (b, (Stream'.Seq.nil, s₂'))
      | none => none

/-- Fair interleaving of two lazy sequences, alternating entries and draining the remaining
non-empty tail whenever one sequence terminates. -/
def fairInterleave (s₁ s₂ : Stream'.Seq α) : Stream'.Seq α :=
  Stream'.Seq.corec fairInterleaveStep (s₁, s₂)

/-- Cons-left unfolding law for `fairInterleave`. -/
theorem fairInterleave_cons_left (a : α) (s₁ s₂ : Stream'.Seq α) :
    fairInterleave (Stream'.Seq.cons a s₁) s₂ = Stream'.Seq.cons a (fairInterleave s₂ s₁) :=
  Stream'.Seq.corec_cons (by simp [fairInterleaveStep])

/-- Interleaving two empty sequences yields the empty sequence. -/
theorem fairInterleave_nil_nil :
    fairInterleave (Stream'.Seq.nil : Stream'.Seq α) Stream'.Seq.nil = Stream'.Seq.nil :=
  Stream'.Seq.corec_nil fairInterleaveStep _ (by simp [fairInterleaveStep])

/-- Interleaving an empty first sequence with a `cons` sequence emits its head. -/
theorem fairInterleave_nil_cons (b : α) (s₂ : Stream'.Seq α) :
    fairInterleave Stream'.Seq.nil (Stream'.Seq.cons b s₂) =
      Stream'.Seq.cons b (fairInterleave Stream'.Seq.nil s₂) :=
  Stream'.Seq.corec_cons (by simp [fairInterleaveStep])

/-- Left-identity law for `fairInterleave` on `Stream'.Seq.nil`. -/
@[simp]
theorem fairInterleave_nil_left (s₂ : Stream'.Seq α) :
    fairInterleave Stream'.Seq.nil s₂ = s₂ := by
  refine Stream'.Seq.eq_of_bisim' (fun u v ↦ u = fairInterleave Stream'.Seq.nil v) rfl ?_
  rintro u v rfl
  rcases seq_cases v with rfl | ⟨b, s₂', rfl⟩
  · exact Or.inl ⟨Stream'.Seq.corec_nil _ _ (by simp [fairInterleaveStep]), rfl⟩
  · exact Or.inr ⟨b, fairInterleave Stream'.Seq.nil s₂', s₂',
      Stream'.Seq.corec_cons (by simp [fairInterleaveStep]), rfl, rfl⟩

/-- Right-identity law for `fairInterleave` on `Stream'.Seq.nil`. -/
@[simp]
theorem fairInterleave_nil_right (s₁ : Stream'.Seq α) :
    fairInterleave s₁ Stream'.Seq.nil = s₁ := by
  rcases seq_cases s₁ with rfl | ⟨a, s₁', rfl⟩
  · exact fairInterleave_nil_left Stream'.Seq.nil
  · rw [fairInterleave_cons_left, fairInterleave_nil_left]

/-- Simultaneous cons unfolding law for `fairInterleave`. -/
theorem fairInterleave_cons_cons (a b : α) (s₁ s₂ : Stream'.Seq α) :
    fairInterleave (Stream'.Seq.cons a s₁) (Stream'.Seq.cons b s₂) =
      Stream'.Seq.cons a (Stream'.Seq.cons b (fairInterleave s₁ s₂)) := by
  rw [fairInterleave_cons_left, fairInterleave_cons_left]

/-- Bounded-delay fairness for the left stream: index `i` of `s₁` appears at index `≤ 2 * i`. -/
theorem fairInterleave_get_left (s₁ s₂ : Stream'.Seq α) {i : ℕ} {a : α}
    (h : s₁.get? i = some a) : ∃ k ≤ 2 * i, (fairInterleave s₁ s₂).get? k = some a := by
  induction i generalizing s₁ s₂ with
  | zero =>
    rw [Stream'.Seq.head_eq_some h, fairInterleave_cons_left]
    exact ⟨0, le_rfl, Stream'.Seq.get?_cons_zero a _⟩
  | succ i ih =>
    obtain ⟨x, hx⟩ := s₁.ge_stable (Nat.zero_le (i + 1)) h
    have htail : s₁.tail.get? i = some a := by rw [Stream'.Seq.get?_tail]; exact h
    rw [Stream'.Seq.head_eq_some hx]
    rcases seq_cases s₂ with rfl | ⟨y, s₂', rfl⟩
    · rw [fairInterleave_nil_right]
      exact ⟨i + 1, by omega, by simpa [Stream'.Seq.get?_cons_succ] using htail⟩
    · rw [fairInterleave_cons_cons]
      obtain ⟨k, hk, hget⟩ := ih s₁.tail s₂' htail
      exact ⟨k + 2, by omega, by simpa [Stream'.Seq.get?_cons_succ] using hget⟩

/-- Bounded-delay fairness for the right stream: index `j` of `s₂` appears by `2 * j + 1`. -/
theorem fairInterleave_get_right (s₁ s₂ : Stream'.Seq α) {j : ℕ} {b : α}
    (h : s₂.get? j = some b) : ∃ k ≤ 2 * j + 1, (fairInterleave s₁ s₂).get? k = some b := by
  rcases seq_cases s₁ with rfl | ⟨x, s₁', rfl⟩
  · rw [fairInterleave_nil_left]; exact ⟨j, by omega, h⟩
  · rw [fairInterleave_cons_left]
    obtain ⟨k, hk, hget⟩ := fairInterleave_get_left s₂ s₁' h
    exact ⟨k + 1, by omega, by simpa [Stream'.Seq.get?_cons_succ] using hget⟩

private theorem mem_of_fairInterleave_get? {k : ℕ} {s₁ s₂ : Stream'.Seq α} {x : α}
    (h : (fairInterleave s₁ s₂).get? k = some x) : x ∈ s₁ ∨ x ∈ s₂ := by
  induction k generalizing s₁ s₂ with
  | zero =>
    rcases seq_cases s₁ with rfl | ⟨a, s₁', rfl⟩
    · rw [fairInterleave_nil_left] at h; exact Or.inr (Stream'.Seq.get?_mem h)
    · rw [fairInterleave_cons_left, Stream'.Seq.get?_cons_zero] at h
      cases h; exact Or.inl (Stream'.Seq.mem_cons x s₁')
  | succ k ih =>
    rcases seq_cases s₁ with rfl | ⟨a, s₁', rfl⟩
    · rw [fairInterleave_nil_left] at h; exact Or.inr (Stream'.Seq.get?_mem h)
    · rw [fairInterleave_cons_left, Stream'.Seq.get?_cons_succ] at h
      exact (ih h).elim Or.inr (fun hx₁ ↦ Or.inl (Stream'.Seq.mem_cons_of_mem a hx₁))

/-- `fairInterleave` preserves exact element membership. -/
theorem mem_fairInterleave_iff (s₁ s₂ : Stream'.Seq α) (x : α) :
    x ∈ fairInterleave s₁ s₂ ↔ x ∈ s₁ ∨ x ∈ s₂ := by
  refine ⟨fun hx ↦ let ⟨_, hk⟩ := Stream'.Seq.mem_iff_exists_get?.mp hx
      mem_of_fairInterleave_get? hk.symm, ?_⟩
  rintro (hx | hx)
  · rcases Stream'.Seq.mem_iff_exists_get?.mp hx with ⟨_, hi⟩
    obtain ⟨_, _, hk⟩ := fairInterleave_get_left s₁ s₂ hi.symm; exact Stream'.Seq.get?_mem hk
  · rcases Stream'.Seq.mem_iff_exists_get?.mp hx with ⟨_, hj⟩
    obtain ⟨_, _, hk⟩ := fairInterleave_get_right s₁ s₂ hj.symm; exact Stream'.Seq.get?_mem hk

private theorem terminatedAt_fairInterleave_of_terminatedAt :
    ∀ (n : ℕ) {n₁ n₂ : ℕ} {s₁ s₂ : Stream'.Seq α},
      n₁ + n₂ = n → s₁.TerminatedAt n₁ → s₂.TerminatedAt n₂ →
        (fairInterleave s₁ s₂).TerminatedAt (n₁ + n₂) := by
  intro n; induction n with
  | zero =>
    intro n₁ n₂ s₁ s₂ hsum h₁ h₂
    obtain rfl : n₁ = 0 := by omega
    obtain rfl : n₂ = 0 := by omega
    rw [Stream'.Seq.terminatedAt_zero_iff.mp h₁, Stream'.Seq.terminatedAt_zero_iff.mp h₂,
      fairInterleave_nil_left]; exact Stream'.Seq.terminatedAt_nil
  | succ n ih =>
    intro n₁ n₂ s₁ s₂ hsum h₁ h₂
    rcases seq_cases s₁ with rfl | ⟨a, s₁', rfl⟩
    · rw [fairInterleave_nil_left]; exact s₂.terminated_stable (Nat.le_add_left n₂ n₁) h₂
    · cases n₁ with
      | zero => exact (Stream'.Seq.cons_not_terminatedAt_zero h₁).elim
      | succ m₁ =>
        rw [fairInterleave_cons_left]
        have hsucc := Stream'.Seq.cons_terminatedAt_succ_iff (x := a).mpr
          (ih (n₁ := n₂) (n₂ := m₁) (by omega) h₂ (Stream'.Seq.cons_terminatedAt_succ_iff.mp h₁))
        rwa [show n₂ + m₁ + 1 = m₁ + 1 + n₂ by omega] at hsucc

private theorem terminatedAt_both_of_fairInterleave :
    ∀ (N : ℕ) {s₁ s₂ : Stream'.Seq α},
      (fairInterleave s₁ s₂).TerminatedAt N → s₁.TerminatedAt N ∧ s₂.TerminatedAt N := by
  intro N; induction N with
  | zero =>
    intro s₁ s₂ h; have hnil := Stream'.Seq.terminatedAt_zero_iff.mp h
    rcases seq_cases s₁ with rfl | ⟨a, s₁', rfl⟩
    · rw [fairInterleave_nil_left] at hnil; subst hnil
      exact ⟨Stream'.Seq.terminatedAt_nil, Stream'.Seq.terminatedAt_nil⟩
    · rw [fairInterleave_cons_left] at hnil; exact (Stream'.Seq.cons_ne_nil hnil).elim
  | succ N ih =>
    intro s₁ s₂ h
    rcases seq_cases s₁ with rfl | ⟨a, s₁', rfl⟩
    · rw [fairInterleave_nil_left] at h; exact ⟨Stream'.Seq.terminatedAt_nil, h⟩
    · rw [fairInterleave_cons_left] at h
      obtain ⟨h₂, h₁⟩ := ih (Stream'.Seq.cons_terminatedAt_succ_iff.mp h)
      exact ⟨Stream'.Seq.cons_terminatedAt_succ_iff.mpr h₁, s₂.terminated_stable (Nat.le_succ N) h₂⟩

/-- `fairInterleave s₁ s₂` terminates iff both `s₁` and `s₂` terminate. -/
theorem terminates_fairInterleave_iff (s₁ s₂ : Stream'.Seq α) :
    (fairInterleave s₁ s₂).Terminates ↔ s₁.Terminates ∧ s₂.Terminates :=
  ⟨fun ⟨N, hN⟩ ↦ let ⟨h₁, h₂⟩ := terminatedAt_both_of_fairInterleave N hN; ⟨⟨N, h₁⟩, ⟨N, h₂⟩⟩,
   fun ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩ ↦
     ⟨n₁ + n₂, terminatedAt_fairInterleave_of_terminatedAt (n₁ + n₂) rfl h₁ h₂⟩⟩

private theorem toList_cons_eq (a : α) (s : Stream'.Seq α)
    (h : (Stream'.Seq.cons a s).Terminates) :
    (Stream'.Seq.cons a s).toList h = a :: s.toList (Stream'.Seq.terminates_cons_iff.mp h) :=
  List.ext_getElem? fun n ↦ by
    rw [Stream'.Seq.getElem?_toList]; cases n <;> simp [Stream'.Seq.getElem?_toList]

private theorem toList_congr {s t : Stream'.Seq α} (hst : s = t)
    (hs : s.Terminates) (ht : t.Terminates) : s.toList hs = t.toList ht := by
  subst hst; rfl

/-- On terminating sequences, `fairInterleave` permutes `s₁.toList ++ s₂.toList`. -/
theorem toList_fairInterleave_perm (s₁ s₂ : Stream'.Seq α)
    (h₁ : s₁.Terminates) (h₂ : s₂.Terminates) :
    List.Perm
      ((fairInterleave s₁ s₂).toList ((terminates_fairInterleave_iff s₁ s₂).mpr ⟨h₁, h₂⟩))
      (s₁.toList h₁ ++ s₂.toList h₂) := by
  suffices hgen : ∀ (n : ℕ) (s₁ s₂ : Stream'.Seq α) (h₁ : s₁.Terminates) (h₂ : s₂.Terminates),
      s₁.length h₁ + s₂.length h₂ = n →
      List.Perm
        ((fairInterleave s₁ s₂).toList ((terminates_fairInterleave_iff s₁ s₂).mpr ⟨h₁, h₂⟩))
        (s₁.toList h₁ ++ s₂.toList h₂) from hgen _ s₁ s₂ h₁ h₂ rfl
  intro n; induction n with
  | zero =>
    intro s₁ s₂ h₁ h₂ hsum
    obtain rfl := (Stream'.Seq.length_eq_zero (h := h₁)).mp (by omega)
    obtain rfl := (Stream'.Seq.length_eq_zero (h := h₂)).mp (by omega)
    rw [toList_congr (fairInterleave_nil_left _) _ Stream'.Seq.terminates_nil]
    simp [Stream'.Seq.toList_nil]
  | succ n ih =>
    intro s₁ s₂ h₁ h₂ hsum
    rcases seq_cases s₁ with rfl | ⟨a, s₁', rfl⟩
    · rw [toList_congr (fairInterleave_nil_left s₂) _ h₂,
        toList_congr rfl h₁ ⟨0, Stream'.Seq.terminatedAt_zero_iff.2 rfl⟩,
        Stream'.Seq.toList_nil, List.nil_append]
    · have h₁' : s₁'.Terminates := Stream'.Seq.terminates_cons_iff.mp h₁
      have hlen₁ := Stream'.Seq.length_cons (x := a) h₁'
      have hswap := ih s₂ s₁' h₂ h₁' (by omega)
      have hcons :
          (fairInterleave (Stream'.Seq.cons a s₁') s₂).toList
            ((terminates_fairInterleave_iff _ _).mpr ⟨h₁, h₂⟩) =
          a :: (fairInterleave s₂ s₁').toList
            ((terminates_fairInterleave_iff _ _).mpr ⟨h₂, h₁'⟩) := by
        rw [toList_congr (fairInterleave_cons_left a s₁' s₂) _
          (Stream'.Seq.terminates_cons_iff.mpr
            ((terminates_fairInterleave_iff _ _).mpr ⟨h₂, h₁'⟩))]
        exact toList_cons_eq a (fairInterleave s₂ s₁') _
      rw [hcons, toList_cons_eq a s₁' h₁, List.cons_append]
      exact (hswap.trans List.perm_append_comm).cons a

/-- Exact length additivity of `fairInterleave` on terminating sequences. -/
theorem length_fairInterleave (s₁ s₂ : Stream'.Seq α)
    (h₁ : s₁.Terminates) (h₂ : s₂.Terminates) :
    (fairInterleave s₁ s₂).length ((terminates_fairInterleave_iff s₁ s₂).mpr ⟨h₁, h₂⟩) =
      s₁.length h₁ + s₂.length h₂ := by
  simpa [Stream'.Seq.length_toList, List.length_append] using
    (toList_fairInterleave_perm s₁ s₂ h₁ h₂).length_eq

/-- Exact extended-length additivity of `fairInterleave` on arbitrary sequences. -/
theorem length'_fairInterleave (s₁ s₂ : Stream'.Seq α) :
    (fairInterleave s₁ s₂).length' = s₁.length' + s₂.length' := by
  by_cases h₁ : s₁.Terminates
  · by_cases h₂ : s₂.Terminates
    · rw [Stream'.Seq.length'_of_terminates ((terminates_fairInterleave_iff s₁ s₂).mpr ⟨h₁, h₂⟩),
        Stream'.Seq.length'_of_terminates h₁, Stream'.Seq.length'_of_terminates h₂,
        length_fairInterleave s₁ s₂ h₁ h₂, Nat.cast_add]
    · have h : ¬ (fairInterleave s₁ s₂).Terminates :=
        fun ht ↦ h₂ ((terminates_fairInterleave_iff s₁ s₂).mp ht).2
      rw [Stream'.Seq.length'_of_not_terminates h, Stream'.Seq.length'_of_not_terminates h₂,
        add_top]
  · have h : ¬ (fairInterleave s₁ s₂).Terminates :=
      fun ht ↦ h₁ ((terminates_fairInterleave_iff s₁ s₂).mp ht).1
    rw [Stream'.Seq.length'_of_not_terminates h, Stream'.Seq.length'_of_not_terminates h₁, top_add]

/-- Exact multiplicity (`List.count`) preservation of `fairInterleave` on terminating sequences. -/
theorem count_toList_fairInterleave [BEq α] (s₁ s₂ : Stream'.Seq α)
    (h₁ : s₁.Terminates) (h₂ : s₂.Terminates) (x : α) :
    List.count x ((fairInterleave s₁ s₂).toList
      ((terminates_fairInterleave_iff s₁ s₂).mpr ⟨h₁, h₂⟩)) =
      List.count x (s₁.toList h₁) + List.count x (s₂.toList h₂) := by
  rw [(toList_fairInterleave_perm s₁ s₂ h₁ h₂).count_eq, List.count_append]

/-- Bundled fairness, membership, termination, extended length, permutation, and multiplicity
invariants for `fairInterleave`. -/
theorem fairInterleave_preservesMembership_count (s₁ s₂ : Stream'.Seq α) :
    (∀ x, x ∈ fairInterleave s₁ s₂ ↔ x ∈ s₁ ∨ x ∈ s₂) ∧
    ((fairInterleave s₁ s₂).Terminates ↔ s₁.Terminates ∧ s₂.Terminates) ∧
    (fairInterleave s₁ s₂).length' = s₁.length' + s₂.length' ∧
    (∀ (h₁ : s₁.Terminates) (h₂ : s₂.Terminates),
      List.Perm
        ((fairInterleave s₁ s₂).toList ((terminates_fairInterleave_iff s₁ s₂).mpr ⟨h₁, h₂⟩))
        (s₁.toList h₁ ++ s₂.toList h₂)) ∧
    (∀ [BEq α] (h₁ : s₁.Terminates) (h₂ : s₂.Terminates) (x : α),
      List.count x ((fairInterleave s₁ s₂).toList
        ((terminates_fairInterleave_iff s₁ s₂).mpr ⟨h₁, h₂⟩)) =
        List.count x (s₁.toList h₁) + List.count x (s₂.toList h₂)) ∧
    (∀ i a, s₁.get? i = some a → ∃ k ≤ 2 * i, (fairInterleave s₁ s₂).get? k = some a) ∧
    (∀ j b, s₂.get? j = some b → ∃ k ≤ 2 * j + 1, (fairInterleave s₁ s₂).get? k = some b) :=
  ⟨mem_fairInterleave_iff s₁ s₂, terminates_fairInterleave_iff s₁ s₂,
   length'_fairInterleave s₁ s₂, toList_fairInterleave_perm s₁ s₂,
   fun {_} h₁ h₂ x ↦ count_toList_fairInterleave s₁ s₂ h₁ h₂ x,
   fun _ _ h ↦ fairInterleave_get_left s₁ s₂ h,
   fun _ _ h ↦ fairInterleave_get_right s₁ s₂ h⟩

/-! ## Section 4: Coinductive Filtering, Chain Compactness, and Metric-vs-Scott Duality -/

private noncomputable def seqFilterStep (p : α → Bool) (s : Stream'.Seq α) :
    Option (α × Stream'.Seq α) := by
  classical
  exact if h : ∃ n : ℕ, ∃ a : α, s.get? n = some a ∧ p a = true then
    let k := Nat.find h
    match s.get? k with
    | some a => some (a, s.drop (k + 1))
    | none => none
  else none

/-- Coinductive filter of a lazy sequence `s` by a boolean predicate `p`. -/
noncomputable def seqFilter (p : α → Bool) (s : Stream'.Seq α) : Stream'.Seq α :=
  Stream'.Seq.corec (seqFilterStep p) s

private theorem seqFilter_unfold_some (p : α → Bool) (s : Stream'.Seq α)
    (h : ∃ n : ℕ, ∃ a : α, s.get? n = some a ∧ p a = true) :
    ∃ k : ℕ, ∃ a : α, s.get? k = some a ∧ p a = true ∧
      (∀ j < k, ∀ b, s.get? j = some b → p b = false) ∧
      seqFilter p s = Stream'.Seq.cons a (seqFilter p (s.drop (k + 1))) := by
  classical
  obtain ⟨a, ha, hpa⟩ := Nat.find_spec h
  refine ⟨Nat.find h, a, ha, hpa, fun j hj b hb ↦ ?_,
    Stream'.Seq.corec_cons (by unfold seqFilterStep; simp only [h, ↓reduceDIte, ha])⟩
  cases hpb : p b with
  | false => rfl
  | true => exact (Nat.find_min h hj ⟨b, hb, hpb⟩).elim

private theorem seqFilter_eq_nil_of_not_exists (p : α → Bool) (s : Stream'.Seq α)
    (h : ¬ ∃ n : ℕ, ∃ a : α, s.get? n = some a ∧ p a = true) :
    seqFilter p s = Stream'.Seq.nil := by
  classical
  exact Stream'.Seq.corec_nil (seqFilterStep p) s
    (by unfold seqFilterStep; simp only [h, ↓reduceDIte])

/-- Filtering the empty sequence yields the empty sequence. -/
@[simp]
theorem seqFilter_nil (p : α → Bool) : seqFilter p Stream'.Seq.nil = Stream'.Seq.nil :=
  seqFilter_eq_nil_of_not_exists p Stream'.Seq.nil (by rintro ⟨n, a, ha, _⟩; simp at ha)

/-- Filtering `cons a s` retains `a` when `p a = true`. -/
theorem seqFilter_cons_true (p : α → Bool) {a : α} (ha : p a = true) (s : Stream'.Seq α) :
    seqFilter p (Stream'.Seq.cons a s) = Stream'.Seq.cons a (seqFilter p s) := by
  obtain ⟨k, b, hb, _, hmin, hcons⟩ :=
    seqFilter_unfold_some p (Stream'.Seq.cons a s) ⟨0, a, Stream'.Seq.get?_cons_zero a s, ha⟩
  have hk : k = 0 := by
    by_contra hne
    have h0 := hmin 0 (Nat.pos_of_ne_zero hne) a (Stream'.Seq.get?_cons_zero a s); simp [ha] at h0
  subst hk; rw [Stream'.Seq.get?_cons_zero] at hb; cases hb
  simpa [Stream'.Seq.drop_succ_cons, Stream'.Seq.drop_zero] using hcons

/-- Filtering `cons a s` drops `a` when `p a = false`. -/
theorem seqFilter_cons_false (p : α → Bool) {a : α} (ha : p a = false) (s : Stream'.Seq α) :
    seqFilter p (Stream'.Seq.cons a s) = seqFilter p s := by
  by_cases hs : ∃ n : ℕ, ∃ b : α, s.get? n = some b ∧ p b = true
  · obtain ⟨k, b, hb, hpb, hmin, hcons⟩ := seqFilter_unfold_some p s hs
    obtain ⟨k', c, hc, hpc, hmin', hcons'⟩ :=
      seqFilter_unfold_some p (Stream'.Seq.cons a s) ⟨k + 1, b, by simpa using hb, hpb⟩
    cases k' with
    | zero => rw [Stream'.Seq.get?_cons_zero] at hc; cases hc; simp [ha] at hpc
    | succ m =>
      rw [Stream'.Seq.get?_cons_succ] at hc
      have hmk : m = k := le_antisymm
        (by by_contra hlt; push Not at hlt
            have := hmin' (k + 1) (Nat.succ_lt_succ hlt) b (by simpa using hb); simp [hpb] at this)
        (by by_contra hlt; push Not at hlt; have := hmin m hlt c hc; simp [hpc] at this)
      subst hmk; rw [hb] at hc; cases hc; rw [hcons', hcons, Stream'.Seq.drop_succ_cons]
  · have hcs : ¬ ∃ n : ℕ, ∃ b : α, (Stream'.Seq.cons a s).get? n = some b ∧ p b = true := by
      rintro ⟨n, b, hget, hpb⟩
      cases n with
      | zero => rw [Stream'.Seq.get?_cons_zero] at hget; cases hget; simp [ha] at hpb
      | succ m => rw [Stream'.Seq.get?_cons_succ] at hget; exact hs ⟨m, b, hget, hpb⟩
    rw [seqFilter_eq_nil_of_not_exists p _ hcs, seqFilter_eq_nil_of_not_exists p _ hs]

/-- `seqFilter` commutes with `Stream'.Seq.ofList` and `List.filter`. -/
theorem seqFilter_ofList (p : α → Bool) (l : List α) :
    seqFilter p (Stream'.Seq.ofList l) = Stream'.Seq.ofList (l.filter p) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Stream'.Seq.ofList_cons, List.filter_cons]
    cases hpa : p a with
    | true => simp [seqFilter_cons_true p hpa, ih]
    | false => simp [seqFilter_cons_false p hpa, ih]

private theorem mem_of_seqFilter_get? (p : α → Bool) :
    ∀ (m : ℕ) (s : Stream'.Seq α) (x : α), (seqFilter p s).get? m = some x →
      x ∈ s ∧ p x = true := by
  intro m; induction m with
  | zero =>
    intro s x hx
    by_cases hex : ∃ n : ℕ, ∃ a : α, s.get? n = some a ∧ p a = true
    · obtain ⟨_, a, ha, hpa, _, hcons⟩ := seqFilter_unfold_some p s hex
      rw [hcons, Stream'.Seq.get?_cons_zero] at hx; cases hx
      exact ⟨Stream'.Seq.get?_mem ha, hpa⟩
    · rw [seqFilter_eq_nil_of_not_exists p s hex, Stream'.Seq.get?_nil] at hx; cases hx
  | succ m ih =>
    intro s x hx
    by_cases hex : ∃ n : ℕ, ∃ a : α, s.get? n = some a ∧ p a = true
    · obtain ⟨k, _, _, _, _, hcons⟩ := seqFilter_unfold_some p s hex
      rw [hcons, Stream'.Seq.get?_cons_succ] at hx
      obtain ⟨hxdrop, hpx⟩ := ih (s.drop (k + 1)) x hx
      rcases Stream'.Seq.mem_iff_exists_get?.mp hxdrop with ⟨_, hj⟩
      rw [Stream'.Seq.drop_get?] at hj; exact ⟨Stream'.Seq.get?_mem hj.symm, hpx⟩
    · rw [seqFilter_eq_nil_of_not_exists p s hex, Stream'.Seq.get?_nil] at hx; cases hx

private theorem mem_seqFilter_of_get? (p : α → Bool) :
    ∀ (n : ℕ) (s : Stream'.Seq α) (x : α),
      s.get? n = some x → p x = true → x ∈ seqFilter p s := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s x hget hpx
    obtain ⟨k, a, ha, _, hmin, hcons⟩ := seqFilter_unfold_some p s ⟨n, x, hget, hpx⟩
    rw [hcons]
    have hle : k ≤ n := by
      by_contra hlt; push Not at hlt; have := hmin n hlt x hget; simp [hpx] at this
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [hget] at ha; cases ha; exact Stream'.Seq.mem_cons x _
    · have hdrop : (s.drop (k + 1)).get? (n - (k + 1)) = some x := by
        rw [Stream'.Seq.drop_get?, show k + 1 + (n - (k + 1)) = n by omega]; exact hget
      exact Stream'.Seq.mem_cons_of_mem a (ih (n - (k + 1)) (by omega) _ x hdrop hpx)

/-- `seqFilter p s` contains precisely the elements of `s` satisfying `p`. -/
theorem mem_seqFilter_iff (p : α → Bool) (s : Stream'.Seq α) (x : α) :
    x ∈ seqFilter p s ↔ x ∈ s ∧ p x = true :=
  ⟨fun hx ↦ let ⟨m, hm⟩ := Stream'.Seq.mem_iff_exists_get?.mp hx
      mem_of_seqFilter_get? p m s x hm.symm,
   fun ⟨hx, hpx⟩ ↦ let ⟨n, hn⟩ := Stream'.Seq.mem_iff_exists_get?.mp hx
      mem_seqFilter_of_get? p n s x hn.symm hpx⟩

private theorem finite_matches_of_terminatedAt_seqFilter (p : α → Bool) :
    ∀ (N : ℕ) (s : Stream'.Seq α), (seqFilter p s).TerminatedAt N →
      {n : ℕ | ∃ a : α, s.get? n = some a ∧ p a = true}.Finite := by
  intro N; induction N with
  | zero =>
    intro s h0; have hnil := Stream'.Seq.terminatedAt_zero_iff.mp h0
    suffices {n : ℕ | ∃ a : α, s.get? n = some a ∧ p a = true} = ∅ by
      rw [this]; exact Set.finite_empty
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, ha, hpa⟩
    have hmem := mem_seqFilter_of_get? p n s a ha hpa
    rw [hnil] at hmem; exact Stream'.Seq.notMem_nil a hmem
  | succ N ih =>
    intro s hN
    by_cases hex : ∃ n : ℕ, ∃ a : α, s.get? n = some a ∧ p a = true
    · obtain ⟨k, _, _, _, hmin, hcons⟩ := seqFilter_unfold_some p s hex
      rw [hcons] at hN
      have hfin_drop := ih (s.drop (k + 1)) (Stream'.Seq.cons_terminatedAt_succ_iff.mp hN)
      refine ((hfin_drop.image (fun m ↦ k + 1 + m)).insert k).subset fun n ⟨b, hb, hpb⟩ ↦ ?_
      have hle : k ≤ n := by
        by_contra hlt; push Not at hlt; have := hmin n hlt b hb; simp [hpb] at this
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ ⟨n - (k + 1), ⟨b, ?_, hpb⟩, by dsimp only; omega⟩
        rw [Stream'.Seq.drop_get?, show k + 1 + (n - (k + 1)) = n by omega]; exact hb
    · suffices {n : ℕ | ∃ a : α, s.get? n = some a ∧ p a = true} = ∅ by
        rw [this]; exact Set.finite_empty
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hn ↦ hex ⟨n, hn⟩

private theorem terminatedAt_seqFilter_of_bdd (p : α → Bool) :
    ∀ (B : ℕ) (s : Stream'.Seq α),
      (∀ n, (∃ a : α, s.get? n = some a ∧ p a = true) → n < B) →
        (seqFilter p s).TerminatedAt B := by
  intro B; induction B with
  | zero =>
    intro s hB
    rw [seqFilter_eq_nil_of_not_exists p s (fun ⟨n, hn⟩ ↦ Nat.not_lt_zero n (hB n hn))]
    exact Stream'.Seq.terminatedAt_nil
  | succ B ih =>
    intro s hB
    by_cases hex : ∃ n : ℕ, ∃ a : α, s.get? n = some a ∧ p a = true
    · obtain ⟨k, _, _, _, _, hcons⟩ := seqFilter_unfold_some p s hex
      rw [hcons, Stream'.Seq.cons_terminatedAt_succ_iff]
      refine ih (s.drop (k + 1)) fun m ⟨b, hb, hpb⟩ ↦ ?_
      rw [Stream'.Seq.drop_get?] at hb; have := hB (k + 1 + m) ⟨b, hb, hpb⟩; omega
    · rw [seqFilter_eq_nil_of_not_exists p s hex]; exact Stream'.Seq.terminatedAt_nil

/-- Filter-termination invariant: `seqFilter p s` terminates iff the set of matching indices in `s`
is finite. -/
theorem terminates_seqFilter_iff (p : α → Bool) (s : Stream'.Seq α) :
    (seqFilter p s).Terminates ↔ {n : ℕ | ∃ a : α, s.get? n = some a ∧ p a = true}.Finite :=
  ⟨fun ⟨N, hN⟩ ↦ finite_matches_of_terminatedAt_seqFilter p N s hN,
   fun hfin ↦ ⟨hfin.toFinset.sup id + 1, terminatedAt_seqFilter_of_bdd p _ s fun _ hn ↦
     Nat.lt_succ_of_le (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hn))⟩⟩

/-- On terminating sequences, `seqFilter` agrees with `List.filter` on `toList`. -/
theorem toList_seqFilter (p : α → Bool) (s : Stream'.Seq α) (hs : s.Terminates) :
    ∃ h : (seqFilter p s).Terminates, (seqFilter p s).toList h = (s.toList hs).filter p := by
  have hEq : seqFilter p s = Stream'.Seq.ofList ((s.toList hs).filter p) := by
    conv_lhs => rw [← Stream'.Seq.ofList_toList s hs]
    exact seqFilter_ofList p (s.toList hs)
  have hterm : (seqFilter p s).Terminates := by rw [hEq]; exact Stream'.Seq.terminates_ofList _
  exact ⟨hterm, by rw [toList_congr hEq hterm (Stream'.Seq.terminates_ofList _),
    Stream'.Seq.toList_ofList]⟩

/-! ### Prefix-Order Chains and Compactness Equivalence -/

/-- The ω-chain of finite prefixes `n ↦ seqTrunc n s` approximating a sequence `s`. -/
@[expose]
def seqPrefixTakeChain (s : Stream'.Seq α) :
    @OmegaCompletePartialOrder.Chain (Stream'.Seq α) (seqPrefixOrder α).toPreorder :=
  let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
  ⟨fun n ↦ seqTrunc n s, fun _ _ hmn ↦ seqTrunc_mono hmn s⟩

/-- Stage `n` of `seqPrefixTakeChain s` is `seqTrunc n s`. -/
@[simp]
theorem seqPrefixTakeChain_apply (s : Stream'.Seq α) (n : ℕ) :
    seqPrefixTakeChain s n = seqTrunc n s :=
  rfl

private theorem directedOn_range_chain
    (c : @OmegaCompletePartialOrder.Chain (Stream'.Seq α) (seqPrefixOrder α).toPreorder) :
    DirectedOn SeqPrefixLE (Set.range c) := by
  let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
  rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  exact ⟨c (max j k), ⟨max j k, rfl⟩,
    c.monotone (le_max_left j k), c.monotone (le_max_right j k)⟩

/-- Every lazy sequence is the ω-supremum of `seqPrefixTakeChain s` in
`seqPrefixOrderOmegaCPO α`. -/
theorem seq_eq_omegaSup_seqPrefixTakeChain (s : Stream'.Seq α) :
    s = @OmegaCompletePartialOrder.ωSup (Stream'.Seq α) (seqPrefixOrderOmegaCPO α)
      (seqPrefixTakeChain s) := by
  let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
  have hdir := directedOn_range_chain (seqPrefixTakeChain s)
  have hlub1 : IsLUB (Set.range (seqPrefixTakeChain s)) s := by
    have hrange : Set.range (seqPrefixTakeChain s) = Set.range (fun n ↦ seqTrunc n s) := by
      ext x; simp
    rw [hrange]
    exact isLUB_range_seqTrunc s
  have hlub2 : IsLUB (Set.range (seqPrefixTakeChain s))
      (@OmegaCompletePartialOrder.ωSup (Stream'.Seq α) (seqPrefixOrderOmegaCPO α)
        (seqPrefixTakeChain s)) :=
    isLUB_seqDirectedSup (Set.range_nonempty (seqPrefixTakeChain s)) hdir
  exact hlub1.unique hlub2

/-- Chain-compactness equivalence: `IsCompactElement k` in `seqPrefixOrder α` coincides with
ω-chain compactness in `seqPrefixOrderOmegaCPO α`. -/
theorem isCompactElement_seqPrefixOrder_iff_forall_chain (k : Stream'.Seq α) :
    (let _ := seqPrefixOrder α; IsCompactElement k) ↔
      ∀ (c : @OmegaCompletePartialOrder.Chain (Stream'.Seq α) (seqPrefixOrder α).toPreorder),
        SeqPrefixLE k (@OmegaCompletePartialOrder.ωSup _ (seqPrefixOrderOmegaCPO α) c) →
          ∃ i : ℕ, SeqPrefixLE k (c i) := by
  dsimp only
  let _ : PartialOrder (Stream'.Seq α) := seqPrefixOrder α
  constructor
  · intro hk c hle
    have hlub : IsLUB (Set.range c)
        (@OmegaCompletePartialOrder.ωSup _ (seqPrefixOrderOmegaCPO α) c) :=
      ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ @OmegaCompletePartialOrder.le_ωSup _ (seqPrefixOrderOmegaCPO α) c i,
       fun x hx ↦ @OmegaCompletePartialOrder.ωSup_le _ (seqPrefixOrderOmegaCPO α) c x
         fun i ↦ hx ⟨i, rfl⟩⟩
    rcases hk (Set.range c) _ (Set.range_nonempty c) (directedOn_range_chain c) hlub hle with
      ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨i, hi⟩
  · intro hchain
    have hle : SeqPrefixLE k (@OmegaCompletePartialOrder.ωSup _ (seqPrefixOrderOmegaCPO α)
        (seqPrefixTakeChain k)) := by
      rw [← seq_eq_omegaSup_seqPrefixTakeChain k]
      exact seqPrefixLE_refl k
    obtain ⟨i, hi⟩ := hchain (seqPrefixTakeChain k) hle
    rw [isCompactElement_seqPrefixOrder_iff_terminates]
    refine ⟨i, ?_⟩
    change k.get? i = none
    cases hki : k.get? i with
    | none => rfl
    | some a =>
      have hcontra := hi i a hki
      simp only [seqPrefixTakeChain_apply, seqTrunc_get?, lt_irrefl, ↓reduceIte] at hcontra
      exact absurd hcontra (by simp)

/-! ### ω-Scott Continuity and Metric-vs-Scott Duality -/

private theorem seqPrefixLE_of_eq_append (l : List α) (u : Stream'.Seq α) :
    SeqPrefixLE (Stream'.Seq.ofList l) (Stream'.Seq.append (Stream'.Seq.ofList l) u) := by
  induction l with
  | nil => intro _ _ h; simp at h
  | cons x l ih =>
    intro n a h; rw [Stream'.Seq.ofList_cons, Stream'.Seq.cons_append]
    rw [Stream'.Seq.ofList_cons] at h
    cases n with
    | zero => simpa using h
    | succ n => rw [Stream'.Seq.get?_cons_succ] at h ⊢; exact ih n a h

private theorem eq_append_drop_of_seqPrefixLE_ofList :
    ∀ (l : List α) (t : Stream'.Seq α), SeqPrefixLE (Stream'.Seq.ofList l) t →
      t = Stream'.Seq.append (Stream'.Seq.ofList l) (t.drop l.length) := by
  intro l; induction l with
  | nil => intro _ _; simp
  | cons a l ih =>
    intro t hle
    have ht0 : t.get? 0 = some a := hle 0 a (by simp)
    have hle' : SeqPrefixLE (Stream'.Seq.ofList l) t.tail := fun n b hb ↦ by
      rw [Stream'.Seq.get?_tail]; exact hle (n + 1) b (by simpa using hb)
    rw [Stream'.Seq.head_eq_some ht0, Stream'.Seq.ofList_cons, Stream'.Seq.cons_append,
      List.length_cons, Stream'.Seq.drop_succ_cons]
    exact congrArg (Stream'.Seq.cons a) (ih t.tail hle')

private theorem seqFilter_append_ofList (p : α → Bool) (l : List α) (u : Stream'.Seq α) :
    seqFilter p (Stream'.Seq.append (Stream'.Seq.ofList l) u) =
      Stream'.Seq.append (Stream'.Seq.ofList (l.filter p)) (seqFilter p u) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Stream'.Seq.ofList_cons, Stream'.Seq.cons_append, List.filter_cons]
    cases hpa : p a with
    | true => simp [seqFilter_cons_true p hpa, ih, Stream'.Seq.cons_append]
    | false => simp [seqFilter_cons_false p hpa, ih]

private theorem seqFilter_monotone (p : α → Bool) :
    @Monotone (Stream'.Seq α) (Stream'.Seq α) (seqPrefixOrder α).toPreorder
      (seqPrefixOrder α).toPreorder (seqFilter p) := by
  intro s t hst
  by_cases hs : s.Terminates
  · have hEq := eq_append_drop_of_seqPrefixLE_ofList (s.toList hs) t
      (by rwa [Stream'.Seq.ofList_toList s hs])
    change SeqPrefixLE (seqFilter p s) (seqFilter p t)
    conv_lhs => rw [← Stream'.Seq.ofList_toList s hs]
    rw [seqFilter_ofList, hEq, seqFilter_append_ofList]
    exact seqPrefixLE_of_eq_append ((s.toList hs).filter p) _
  · have hstEq : s = t := seqPrefixLE_eq_of_not_terminates hst hs
    subst hstEq; exact seqPrefixLE_refl _

private theorem seqFilter_ofList_take_unfold (p : α → Bool) (s : Stream'.Seq α)
    {k N : ℕ} {b : α} (hkN : k < N) (hb : s.get? k = some b) (hpb : p b = true)
    (hmin : ∀ j < k, ∀ x, s.get? j = some x → p x = false) :
    seqFilter p (Stream'.Seq.ofList (s.take N)) =
      Stream'.Seq.cons b
        (seqFilter p (Stream'.Seq.ofList ((s.drop (k + 1)).take (N - (k + 1))))) := by
  have hex' : ∃ n : ℕ, ∃ c : α,
      (Stream'.Seq.ofList (s.take N)).get? n = some c ∧ p c = true :=
    ⟨k, b, by simp [Stream'.Seq.ofList_get?, Stream'.Seq.getElem?_take, hkN, hb], hpb⟩
  obtain ⟨k', c, hc, hpc, hmin', hcons'⟩ := seqFilter_unfold_some p _ hex'
  rw [Stream'.Seq.ofList_get?, Stream'.Seq.getElem?_take] at hc
  split_ifs at hc with hlt
  have hk : k' = k := le_antisymm
    (by by_contra hgt; push Not at hgt
        have := hmin' k hgt b (by simp [Stream'.Seq.ofList_get?, Stream'.Seq.getElem?_take, hkN,
          hb])
        simp [hpb] at this)
    (by by_contra hlt'; push Not at hlt'; have := hmin k' hlt' c hc; simp [hpc] at this)
  rw [hk] at hc hcons'; rw [hb] at hc; cases hc; rw [hcons']; congr 2
  refine Stream'.Seq.ext fun j ↦ ?_
  rw [Stream'.Seq.drop_get?, Stream'.Seq.ofList_get?, Stream'.Seq.ofList_get?,
    Stream'.Seq.getElem?_take, Stream'.Seq.getElem?_take, Stream'.Seq.drop_get?]
  by_cases hj : j < N - (k + 1)
  · have h1 : k + 1 + j < N := by omega
    simp [h1, hj]
  · have h1 : ¬ k + 1 + j < N := by omega
    simp [h1, hj]

private theorem seqFilter_take_of_get? (p : α → Bool) :
    ∀ (m : ℕ) (s : Stream'.Seq α) (a : α), (seqFilter p s).get? m = some a →
      ∃ N : ℕ, (seqFilter p (Stream'.Seq.ofList (s.take N))).get? m = some a := by
  intro m; induction m with
  | zero =>
    intro s a ha
    by_cases hex : ∃ n : ℕ, ∃ b : α, s.get? n = some b ∧ p b = true
    · obtain ⟨k, b, hb, hpb, hmin, hcons⟩ := seqFilter_unfold_some p s hex
      rw [hcons, Stream'.Seq.get?_cons_zero] at ha; cases ha
      exact ⟨k + 1, by rw [seqFilter_ofList_take_unfold p s (Nat.lt_succ_self k) hb hpb hmin,
        Stream'.Seq.get?_cons_zero]⟩
    · rw [seqFilter_eq_nil_of_not_exists p s hex, Stream'.Seq.get?_nil] at ha; cases ha
  | succ m ih =>
    intro s a ha
    by_cases hex : ∃ n : ℕ, ∃ b : α, s.get? n = some b ∧ p b = true
    · obtain ⟨k, b, hb, hpb, hmin, hcons⟩ := seqFilter_unfold_some p s hex
      rw [hcons, Stream'.Seq.get?_cons_succ] at ha
      obtain ⟨N', hN'⟩ := ih (s.drop (k + 1)) a ha
      refine ⟨k + 1 + N', ?_⟩
      rw [seqFilter_ofList_take_unfold p s (by omega) hb hpb hmin,
        Stream'.Seq.get?_cons_succ, show k + 1 + N' - (k + 1) = N' by omega]
      exact hN'
    · rw [seqFilter_eq_nil_of_not_exists p s hex, Stream'.Seq.get?_nil] at ha; cases ha

/-- `seqFilter p` is ω-Scott continuous in the prefix ω-CPO `seqPrefixOrderOmegaCPO α`. -/
theorem omegaScottContinuous_seqFilter (p : α → Bool) :
    @OmegaCompletePartialOrder.ωScottContinuous (Stream'.Seq α) (Stream'.Seq α)
      (seqPrefixOrderOmegaCPO α) (seqPrefixOrderOmegaCPO α) (seqFilter p) := by
  let _ : OmegaCompletePartialOrder (Stream'.Seq α) := seqPrefixOrderOmegaCPO α
  rw [OmegaCompletePartialOrder.ωScottContinuous_iff_monotone_map_ωSup]
  refine ⟨seqFilter_monotone p, fun c ↦ le_antisymm ?_ ?_⟩
  · intro m a ha
    obtain ⟨N, hN⟩ := seqFilter_take_of_get? p m (OmegaCompletePartialOrder.ωSup c) a ha
    have hcomp : let _ := seqPrefixOrder α
        IsCompactElement (seqTrunc N (OmegaCompletePartialOrder.ωSup c)) :=
      isCompactElement_ofList _
    obtain ⟨i, hi⟩ :=
      (isCompactElement_seqPrefixOrder_iff_forall_chain _).mp hcomp c (seqTrunc_le_self N _)
    exact (get_ωSup_seqPrefixOrderOmegaCPO_eq_some_iff _ m a).mpr
      ⟨i, seqFilter_monotone p hi m a hN⟩
  · exact OmegaCompletePartialOrder.ωSup_le _ _ fun i ↦
      seqFilter_monotone p (OmegaCompletePartialOrder.le_ωSup c i)

/-- On the empty right stream `nil`, `fun s ↦ fairInterleave s nil` is the identity and hence
ω-Scott continuous in `seqPrefixOrderOmegaCPO α`. -/
theorem omegaScottContinuous_fairInterleave_nil (α : Type u) :
    @OmegaCompletePartialOrder.ωScottContinuous (Stream'.Seq α) (Stream'.Seq α)
      (seqPrefixOrderOmegaCPO α) (seqPrefixOrderOmegaCPO α)
      (fun s ↦ fairInterleave s Stream'.Seq.nil) := by
  let _ : OmegaCompletePartialOrder (Stream'.Seq α) := seqPrefixOrderOmegaCPO α
  rw [show (fun s : Stream'.Seq α ↦ fairInterleave s Stream'.Seq.nil) = id from
    funext fairInterleave_nil_right]
  exact OmegaCompletePartialOrder.ωScottContinuous.id

private theorem fairInterleave_agree_of_agree :
    ∀ (n : ℕ) (s₁ s₂ t₁ t₂ : Stream'.Seq α),
      (∀ j < n, s₁.get? j = s₂.get? j) → (∀ j < n, t₁.get? j = t₂.get? j) →
        ∀ j < n, (fairInterleave s₁ t₁).get? j = (fairInterleave s₂ t₂).get? j := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ j hj; exact (Nat.not_lt_zero j hj).elim
  | succ n ih =>
    intro s₁ s₂ t₁ t₂ hs ht j hj
    have h0 : s₁.get? 0 = s₂.get? 0 := hs 0 (Nat.zero_lt_succ n)
    cases hs₁0 : s₁.get? 0 with
    | none =>
      rw [Stream'.Seq.get?_zero_eq_none.mp hs₁0,
        Stream'.Seq.get?_zero_eq_none.mp (h0.symm.trans hs₁0),
        fairInterleave_nil_left, fairInterleave_nil_left]
      exact ht j hj
    | some a =>
      rw [Stream'.Seq.head_eq_some hs₁0, Stream'.Seq.head_eq_some (h0.symm.trans hs₁0),
        fairInterleave_cons_left, fairInterleave_cons_left]
      cases j with
      | zero => rfl
      | succ j =>
        rw [Stream'.Seq.get?_cons_succ, Stream'.Seq.get?_cons_succ]
        exact ih t₁ t₂ s₁.tail s₂.tail (fun k hk ↦ ht k (Nat.lt_succ_of_lt hk))
          (fun k hk ↦ by
            rw [Stream'.Seq.get?_tail, Stream'.Seq.get?_tail]
            exact hs (k + 1) (Nat.succ_lt_succ hk))
          j (Nat.lt_of_succ_lt_succ hj)

/-- `fairInterleave` is 1-Lipschitz in its first argument in `seqFirstDiffMetricSpace α`. -/
theorem lipschitzWith_one_fairInterleave_left (t : Stream'.Seq α) :
    @LipschitzWith (Stream'.Seq α) (Stream'.Seq α)
      (seqFirstDiffMetricSpace α).toPseudoEMetricSpace
      (seqFirstDiffMetricSpace α).toPseudoEMetricSpace 1 (fun s ↦ fairInterleave s t) := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  refine lipschitzWith_iff_dist_le_mul.mpr fun s₁ s₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  change seqFirstDiffDist (fairInterleave s₁ t) (fairInterleave s₂ t) ≤ seqFirstDiffDist s₁ s₂
  by_cases h : s₁ = s₂
  · subst h; simp
  · obtain ⟨n, hagree, hdist⟩ := exists_agree_and_seqFirstDiffDist_eq h
    rw [hdist, seqFirstDiffDist_le_pow_iff]
    exact fairInterleave_agree_of_agree n s₁ s₂ t t hagree (fun _ _ ↦ rfl)

/-- `fun s ↦ fairInterleave s t` is continuous in `seqFirstDiffMetricSpace α` for every `t`. -/
theorem continuous_fairInterleave_left (t : Stream'.Seq α) :
    @Continuous (Stream'.Seq α) (Stream'.Seq α)
      (seqFirstDiffMetricSpace α).toUniformSpace.toTopologicalSpace
      (seqFirstDiffMetricSpace α).toUniformSpace.toTopologicalSpace
      (fun s ↦ fairInterleave s t) := by
  let _ : MetricSpace (Stream'.Seq α) := seqFirstDiffMetricSpace α
  exact (lipschitzWith_one_fairInterleave_left t).continuous

/-- Sharpness (Kahn–Plotkin non-monotonicity of fair merge): on any nontrivial alphabet, if
`t ≠ nil`, then `fun s ↦ fairInterleave s t` is not monotone—hence not ω-Scott continuous—in
`seqPrefixOrderOmegaCPO α`. -/
theorem not_omegaScottContinuous_fairInterleave_left [Nontrivial α]
    {t : Stream'.Seq α} (ht : t ≠ Stream'.Seq.nil) :
    ¬ @OmegaCompletePartialOrder.ωScottContinuous (Stream'.Seq α) (Stream'.Seq α)
        (seqPrefixOrderOmegaCPO α) (seqPrefixOrderOmegaCPO α) (fun s ↦ fairInterleave s t) := by
  let _ : OmegaCompletePartialOrder (Stream'.Seq α) := seqPrefixOrderOmegaCPO α
  intro hcont
  cases ht0 : t.get? 0 with
  | none => exact ht (Stream'.Seq.get?_zero_eq_none.mp ht0)
  | some b =>
    obtain ⟨a, hab⟩ := exists_ne b
    have hle : SeqPrefixLE Stream'.Seq.nil (Stream'.Seq.cons a Stream'.Seq.nil) :=
      nil_seqPrefixLE _
    have himg : (fairInterleave (Stream'.Seq.cons a Stream'.Seq.nil) t).get? 0 = some b :=
      hcont.monotone hle 0 b (by rwa [fairInterleave_nil_left])
    rw [fairInterleave_cons_left, Stream'.Seq.get?_cons_zero] at himg
    exact hab (Option.some.inj himg)

/-- Metric discontinuity sharpness witness: `seqFilter (· == true)` is ω-Scott continuous yet NOT
continuous in `seqFirstDiffMetricSpace Bool` at `ofStream (const false)`. -/
theorem not_continuousAt_seqFilter_const_false :
    ¬ @ContinuousAt (Stream'.Seq Bool) (Stream'.Seq Bool)
        (seqFirstDiffMetricSpace Bool).toUniformSpace.toTopologicalSpace
        (seqFirstDiffMetricSpace Bool).toUniformSpace.toTopologicalSpace
        (seqFilter (· == true)) (Stream'.Seq.ofStream (Stream'.const false)) := by
  let _ : MetricSpace (Stream'.Seq Bool) := seqFirstDiffMetricSpace Bool
  intro hcont
  let s₀ : Stream'.Seq Bool := Stream'.Seq.ofStream (Stream'.const false)
  have hfilter0 : seqFilter (· == true) s₀ = Stream'.Seq.nil :=
    seqFilter_eq_nil_of_not_exists (· == true) s₀ fun ⟨_, b, hb, hpb⟩ ↦ by
      have : b = false := (Option.some.inj hb).symm; subst this; simp at hpb
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (show (2 : ℝ)⁻¹ < 1 by norm_num)
  let sN : Stream'.Seq Bool := Stream'.Seq.append (Stream'.Seq.ofList (List.replicate N false))
    (Stream'.Seq.cons true Stream'.Seq.nil)
  have hdist : seqFirstDiffDist sN s₀ ≤ (2 : ℝ)⁻¹ ^ N :=
    (seqFirstDiffDist_le_pow_iff sN s₀ N).mpr fun j hj ↦ by
      rw [seqPrefixLE_of_eq_append (List.replicate N false) _ j false
        (by simp [Stream'.Seq.ofList_get?, hj])]; rfl
  have hlt_out : seqFirstDiffDist (seqFilter (· == true) sN) (seqFilter (· == true) s₀) < 1 / 2 :=
    hball (lt_of_le_of_lt hdist hN)
  have hrep : (List.replicate N false).filter (· == true) = [] := by
    induction N with
    | zero => rfl
    | succ _ _ => simp [List.replicate_succ]
  have hfilterN : seqFilter (· == true) sN = Stream'.Seq.cons true Stream'.Seq.nil := by
    rw [show sN = _ from rfl, seqFilter_append_ofList, hrep, Stream'.Seq.ofList_nil,
      Stream'.Seq.nil_append, seqFilter_cons_true (· == true) (by decide), seqFilter_nil]
  rw [hfilterN, hfilter0, seqFirstDiffDist_eq_one_of_get?_zero_ne (by simp)] at hlt_out
  linarith

end

end PaperLib.Data.Seq
