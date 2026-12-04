module

public import PaperLib.Order.Filter.OrderedUnion.Ultrafilter
public import PaperLib.SetTheory.Descriptive.SuslinBaire

import TauCeti.Topology.Instances.CantorSpace

/-!
# The $\mathcal{U}$-Ellentuck Topology, Blass's Local Milliken–Taylor Theorem, and Gowers Games

This module develops the $\mathcal{U}$-Ellentuck topology on `PaperLib.Order.FinBlockSeq`
($\mathrm{FIN}^{[\infty]}$) associated with `U : Ultrafilter PaperLib.Order.FinNat`, proves the
$\mathcal{U}$-open Ramsey and meager-avoidance theorems under
`PaperLib.Ultrafilter.IsStableOrderedUnion U`, establishes Blass's local Milliken–Taylor theorem
characterizing stability via analytic Ramsey dichotomies, formalizes the Gowers game on
$\mathrm{FIN}$ and the strategic theorem for stable ordered-union ultrafilters, and exhibits
explicit $\mathrm{ZFC}$ and $\mathrm{CH}$ witnesses.

## Main declarations

- `PaperLib.Order.finEllentuckSet`, `PaperLib.Order.finEllentuckSet_def`,
  `PaperLib.Order.mem_finEllentuckSet_iff`, `PaperLib.Order.finEllentuckSet_span_eq`,
  `PaperLib.Order.finEllentuckSet_univ`, `PaperLib.Order.finEllentuckSet_empty_span`,
  `PaperLib.Order.finEllentuckTopology`, `PaperLib.Order.finEllentuckTopology_le`,
  `PaperLib.Order.isTopologicalBasis_finEllentuckSet`,
  `PaperLib.Order.finEllentuckTopology_lt_instTopologicalSpace`.
- `PaperLib.Order.FinAccepts`, `PaperLib.Order.FinRejects`, `PaperLib.Order.FinDecides`,
  `PaperLib.Order.exists_span_mem_decides_all`,
  `PaperLib.Order.isOpen_finEllentuckTopology_ramsey`,
  `PaperLib.Order.exists_span_mem_disjoint_isNowhereDense`,
  `PaperLib.Order.exists_span_mem_disjoint_isMeagre`.
- `PaperLib.Order.analyticSet_baireMeasurableSet_finEllentuckTopology`,
  `PaperLib.Ultrafilter.IsStableOrderedUnion.exists_le_analytic_ramsey`,
  `PaperLib.Ultrafilter.IsStableOrderedUnion.analytic_ramsey`,
  `PaperLib.Ultrafilter.isStableOrderedUnion_of_clopen_ramsey`,
  `PaperLib.Ultrafilter.isOrderedUnion_isStableOrderedUnion_iff_analytic_ramsey`.
- `PaperLib.Order.FinGowersStratTwo`, `PaperLib.Order.IsFinGowersStratTwo`,
  `PaperLib.Order.finGowersOutcome`, `PaperLib.Order.finGowersOutcomes`,
  `PaperLib.Order.exists_isClosed_dense_subset_finGowersOutcomes`,
  `PaperLib.Ultrafilter.IsStrategic`,
  `PaperLib.Ultrafilter.IsStableOrderedUnion.isStrategic`.
- `PaperLib.Order.FinBlockSeq.analyticSet_downset`,
  `PaperLib.Order.FinBlockSeq.singletons_mem_downset_and_notMem_evens_downset`,
  `PaperLib.Order.FinBlockSeq.canonicalGowersStratTwo`,
  `PaperLib.Order.FinBlockSeq.isFinGowersStratTwo_canonicalGowersStratTwo`,
  `PaperLib.Order.FinBlockSeq.evens_mem_finGowersOutcomes_canonicalGowersStratTwo`,
  `PaperLib.Ultrafilter.exists_isStableOrderedUnion_ellentuck_witness_of_continuumHypothesis`.
-/

public section

open Filter Set Topology TopologicalSpace MeasureTheory

namespace PaperLib.Order

/-! ### 1. Private Helpers for `FinBlockPrefix` Extensions -/

section PrefixHelpers

private def ltFinNat (a : FinBlockPrefix) (s : FinNat) : Prop :=
  ∀ t ∈ a.toList, ∀ x ∈ t, ∀ y ∈ s.1, x < y

private lemma empty_ltFinNat (s : FinNat) : ltFinNat FinBlockPrefix.empty s := by
  intro t ht
  rw [FinBlockPrefix.toList_empty] at ht
  exact False.elim (List.not_mem_nil ht)

private lemma ltFinNat_of_ltSeq_mem_span {a : FinBlockPrefix} {B : FinBlockSeq}
    (ha : a.ltSeq B) {s : FinNat} (hs : s ∈ B.span) : ltFinNat a s := by
  intro t ht x hx y hy
  obtain ⟨I, _, hsI⟩ := FinBlockSeq.mem_span_iff.mp hs
  rw [hsI, Finset.mem_biUnion] at hy
  obtain ⟨n, _, hyn⟩ := hy
  exact FinBlockPrefix.ltSeq_iff.mp ha t ht x hx n y hyn

private lemma ltFinNat_of_isPrefixOf {a : FinBlockPrefix} {C : FinBlockSeq}
    (ha : a.IsPrefixOf C) {n : ℕ} (hn : a.length ≤ n) : ltFinNat a (C.blockFinNat n) := by
  intro t ht x hx y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
  have hi_len : i < a.length := hi
  have hCi : C i = a[i] := FinBlockPrefix.isPrefixOf_iff_forall.mp ha i hi_len
  rw [FinBlockSeq.coe_blockFinNat] at hy
  change x ∈ a[i] at hx
  rw [← hCi] at hx
  exact C.lt_of_lt (hi_len.trans_le hn) hx hy

private def prefixSnoc (a : FinBlockPrefix) (s : FinNat) (h : ltFinNat a s) :
    FinBlockPrefix where
  toList := a.toList ++ [s.1]
  isFinBlockList' := by
    rw [isFinBlockList_iff]
    refine ⟨fun t ht ↦ ?_, fun i hi x hx y hy ↦ ?_⟩
    · rw [List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact a.isFinBlockList.1 t ht
      · exact s.2
    · rw [List.length_append, List.length_singleton] at hi
      by_cases hi_lt : i + 1 < a.toList.length
      · have hia : i < a.toList.length := Nat.lt_of_succ_lt hi_lt
        rw [List.getElem_append_left hia] at hx
        rw [List.getElem_append_left hi_lt] at hy
        exact a.isFinBlockList.2 i hi_lt x hx y hy
      · have hia : i < a.toList.length := by omega
        rw [List.getElem_append_left hia] at hx
        rw [List.getElem_append_right (by omega)] at hy
        simp only [List.getElem_singleton] at hy
        exact h a.toList[i] (List.getElem_mem hia) x hx y hy

private lemma length_prefixSnoc (a : FinBlockPrefix) (s : FinNat) (h : ltFinNat a s) :
    (prefixSnoc a s h).length = a.length + 1 := by simp [prefixSnoc, FinBlockPrefix.length_def]

private lemma toList_prefixSnoc (a : FinBlockPrefix) (s : FinNat) (h : ltFinNat a s) :
    (prefixSnoc a s h).toList = a.toList ++ [s.1] := rfl

private lemma getElem_prefixSnoc_lt (a : FinBlockPrefix) (s : FinNat) (h : ltFinNat a s)
    {i : ℕ} (hi : i < a.length) :
    (prefixSnoc a s h)[i]'(by rw [length_prefixSnoc]; omega) = a[i] := by
  simp [FinBlockPrefix.getElem_eq_getElem_toList, toList_prefixSnoc, List.getElem_append_left hi]

private lemma getElem_prefixSnoc_last (a : FinBlockPrefix) (s : FinNat) (h : ltFinNat a s) :
    (prefixSnoc a s h)[a.length]'(by rw [length_prefixSnoc]; omega) = s.1 := by
  rw [FinBlockPrefix.getElem_eq_getElem_toList]; simp [toList_prefixSnoc, FinBlockPrefix.length_def]

private lemma leSeq_prefixSnoc_iff {a : FinBlockPrefix} {s : FinNat} (h : ltFinNat a s)
    {B : FinBlockSeq} : (prefixSnoc a s h).leSeq B ↔ a.leSeq B ∧ s ∈ B.span := by
  rw [FinBlockPrefix.leSeq_iff, FinBlockPrefix.leSeq_iff]
  refine ⟨fun hsnoc ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun ⟨ha, hs⟩ i hi ↦ ?_⟩
  · convert hsnoc i (by rw [length_prefixSnoc]; omega) using 1
    exact Subtype.ext (by rw [FinBlockPrefix.coe_blockFinNat, FinBlockPrefix.coe_blockFinNat,
      getElem_prefixSnoc_lt])
  · convert hsnoc a.length (by rw [length_prefixSnoc]; omega) using 1
    exact Subtype.ext (by rw [FinBlockPrefix.coe_blockFinNat, getElem_prefixSnoc_last])
  · rw [length_prefixSnoc] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
    · convert ha i hilt using 1
      exact Subtype.ext (by rw [FinBlockPrefix.coe_blockFinNat, FinBlockPrefix.coe_blockFinNat,
        getElem_prefixSnoc_lt a s h hilt])
    · convert hs using 1
      exact Subtype.ext (by rw [FinBlockPrefix.coe_blockFinNat, getElem_prefixSnoc_last])

private def prefixDropLast (b : FinBlockPrefix) : FinBlockPrefix where
  toList := b.toList.dropLast
  isFinBlockList' := by
    rw [isFinBlockList_iff]
    refine ⟨fun t ht ↦ b.isFinBlockList.1 t (List.mem_of_mem_dropLast ht),
      fun i hi x hx y hy ↦ ?_⟩
    have hi_len : i + 1 < b.length := by
      rw [FinBlockPrefix.length_def]; rw [List.length_dropLast] at hi; omega
    rw [List.getElem_dropLast (Nat.lt_of_succ_lt hi)] at hx; rw [List.getElem_dropLast hi] at hy
    exact b.isFinBlockList.2 i hi_len x hx y hy

private lemma length_prefixDropLast (b : FinBlockPrefix) :
    (prefixDropLast b).length = b.length - 1 := by simp [prefixDropLast, FinBlockPrefix.length_def]

private lemma eq_prefixSnoc_dropLast_of_length_eq_succ {b : FinBlockPrefix} {k : ℕ}
    (hk : b.length = k + 1) :
    ∃ (h : ltFinNat (prefixDropLast b) (b.blockFinNat k (by omega))),
      b = prefixSnoc (prefixDropLast b) (b.blockFinNat k (by omega)) h := by
  have hk_lt : k < b.length := by omega
  have hlt : ltFinNat (prefixDropLast b) (b.blockFinNat k hk_lt) := by
    intro t ht x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    have hlen : (prefixDropLast b).toList.length = k := by
      change b.toList.dropLast.length = k
      rw [List.length_dropLast, ← FinBlockPrefix.length_def, hk]; omega
    have hget : b.toList.dropLast[i]'hi = b.toList[i]'(by
        rw [← FinBlockPrefix.length_def]; omega) := List.getElem_dropLast _
    change x ∈ b.toList.dropLast[i]'hi at hx; rw [hget] at hx
    rw [FinBlockPrefix.coe_blockFinNat, FinBlockPrefix.getElem_eq_getElem_toList] at hy
    exact b.isFinBlockList.lt_of_lt (hlen ▸ hi) hk_lt hx hy
  refine ⟨hlt, FinBlockPrefix.ext ?_⟩
  rw [toList_prefixSnoc]
  change b.toList = b.toList.dropLast ++ [(b.blockFinNat k hk_lt).1]
  rw [FinBlockPrefix.coe_blockFinNat, FinBlockPrefix.getElem_eq_getElem_toList]
  have hne : b.toList ≠ [] := fun heq ↦ by
    have h0 : b.length = 0 := by rw [FinBlockPrefix.length_def, heq]; rfl
    omega
  have hlast : b.toList[k] = b.toList.getLast hne := by
    rw [List.getLast_eq_getElem]; congr 1; rw [← FinBlockPrefix.length_def, hk]; omega
  rw [hlast]; exact (List.dropLast_append_getLast hne).symm

private lemma prefixDropLast_prefixSnoc (a : FinBlockPrefix) (s : FinNat) (h : ltFinNat a s) :
    prefixDropLast (prefixSnoc a s h) = a := by
  apply FinBlockPrefix.ext
  change (prefixSnoc a s h).toList.dropLast = a.toList
  rw [toList_prefixSnoc, List.dropLast_append_of_ne_nil, List.dropLast_singleton, List.append_nil]
  exact List.cons_ne_nil _ _

private lemma prefixDropLast_take_succ (C : FinBlockSeq) (k : ℕ) :
    prefixDropLast (C.take (k + 1)) = C.take k := by
  apply FinBlockPrefix.ext
  change (C.take (k + 1)).toList.dropLast = (C.take k).toList
  rw [FinBlockSeq.toList_take, FinBlockSeq.toList_take, List.ofFn_succ',
    List.concat_eq_append, List.dropLast_append_of_ne_nil]
  · simp [Fin.val_castSucc]
  · exact List.cons_ne_nil _ _

private lemma isPrefixOf_prefixSnoc_take {C : FinBlockSeq} {n : ℕ}
    (h : ltFinNat (C.take n) (C.blockFinNat n)) :
    prefixSnoc (C.take n) (C.blockFinNat n) h = C.take (n + 1) := by
  apply FinBlockPrefix.ext
  rw [toList_prefixSnoc, FinBlockSeq.toList_take, FinBlockSeq.toList_take,
    FinBlockSeq.coe_blockFinNat, List.ofFn_succ', List.concat_eq_append]
  simp [Fin.val_castSucc, Fin.val_last]

private lemma append_drop_eq_self {a : FinBlockPrefix} {D : FinBlockSeq}
    (ha : a.IsPrefixOf D) :
    ∃ h : a.ltSeq (D.drop a.length), a.append (D.drop a.length) h = D := by
  have hlt : a.ltSeq (D.drop a.length) := fun s hs x hx n y hy ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    change x ∈ a[i] at hx
    rw [← FinBlockPrefix.isPrefixOf_iff_forall.mp ha i hi] at hx
    rw [FinBlockSeq.drop_apply] at hy
    exact D.lt_of_lt ((hi : i < a.length).trans_le (Nat.le_add_right _ _)) hx hy
  refine ⟨hlt, DFunLike.ext _ _ fun k ↦ ?_⟩
  by_cases hk : k < a.length
  · rw [FinBlockPrefix.append_apply_lt a _ hlt hk, FinBlockPrefix.isPrefixOf_iff_forall.mp ha k hk]
  · rw [FinBlockPrefix.append_apply_ge a _ hlt (not_lt.mp hk), FinBlockSeq.drop_apply,
      Nat.add_sub_cancel' (not_lt.mp hk)]

private def ltPrefix (a b : FinBlockPrefix) : Prop :=
  ∀ s ∈ a.toList, ∀ x ∈ s, ∀ t ∈ b.toList, ∀ y ∈ t, x < y

private def prefixAppend (a b : FinBlockPrefix) (h : ltPrefix a b) : FinBlockPrefix where
  toList := a.toList ++ b.toList
  isFinBlockList' := by
    rw [isFinBlockList_iff]
    refine ⟨fun t ht ↦ (List.mem_append.mp ht).elim (a.isFinBlockList.1 t) (b.isFinBlockList.1 t),
      fun i hi x hx y hy ↦ ?_⟩
    rw [List.length_append] at hi
    by_cases hi1 : i + 1 < a.toList.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hi1)] at hx
      rw [List.getElem_append_left hi1] at hy
      exact a.isFinBlockList.2 i hi1 x hx y hy
    · by_cases hia : i < a.toList.length
      · rw [List.getElem_append_left hia] at hx; rw [List.getElem_append_right (by omega)] at hy
        exact h a.toList[i] (List.getElem_mem hia) x hx
          b.toList[i + 1 - a.toList.length] (List.getElem_mem (by omega)) y hy
      · have hge : a.toList.length ≤ i := not_lt.mp hia
        rw [List.getElem_append_right hge] at hx
        rw [List.getElem_append_right (by omega : a.toList.length ≤ i + 1)] at hy
        have hidx : i - a.toList.length + 1 = i + 1 - a.toList.length := by omega
        simp only [← hidx] at hy
        exact b.isFinBlockList.2 (i - a.toList.length) (by omega) x hx y hy

private lemma length_prefixAppend (a b : FinBlockPrefix) (h : ltPrefix a b) :
    (prefixAppend a b h).length = a.length + b.length := by
  simp [prefixAppend, FinBlockPrefix.length_def]

private lemma ltPrefix_of_isPrefixOf_take {a : FinBlockPrefix} {C : FinBlockSeq}
    (ha : a.IsPrefixOf C) (k : ℕ) : ltPrefix a ((C.drop a.length).take k) := by
  intro s hs x hx t ht y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
  have hia : i < a.length := hi
  change x ∈ a[i] at hx
  rw [← FinBlockPrefix.isPrefixOf_iff_forall.mp ha i hia] at hx
  have hj' : j < ((C.drop a.length).take k).length := hj
  change y ∈ ((C.drop a.length).take k)[j]'hj' at hy
  rw [FinBlockSeq.getElem_take, FinBlockSeq.drop_apply] at hy
  exact C.lt_of_lt (by omega : i < a.length + j) hx hy

private lemma prefixAppend_take_drop_eq_take {a : FinBlockPrefix} {C : FinBlockSeq}
    (ha : a.IsPrefixOf C) (k : ℕ) (h : ltPrefix a ((C.drop a.length).take k)) :
    prefixAppend a ((C.drop a.length).take k) h = C.take (a.length + k) := by
  apply FinBlockPrefix.ext
  have hL : (prefixAppend a ((C.drop a.length).take k) h).toList =
      a.toList ++ ((C.drop a.length).take k).toList := rfl
  rw [hL]
  refine List.ext_getElem (by simp [FinBlockPrefix.length_def]) fun i _ hi2 ↦ ?_
  have hR : (C.take (a.length + k)).toList[i] = C i := by simp
  rw [hR]
  by_cases hia : i < a.toList.length
  · rw [List.getElem_append_left hia]
    exact (FinBlockPrefix.isPrefixOf_iff_forall.mp ha i hia).symm
  · have hge : a.length ≤ i := by rw [FinBlockPrefix.length_def]; exact not_lt.mp hia
    rw [List.getElem_append_right (not_lt.mp hia)]
    have hidx : i - a.toList.length < ((C.drop a.length).take k).length := by
      rw [FinBlockSeq.length_take, ← FinBlockPrefix.length_def]
      simp only [FinBlockSeq.toList_take, List.length_ofFn] at hi2; omega
    change ((C.drop a.length).take k)[i - a.toList.length]'hidx = C i
    rw [FinBlockSeq.getElem_take, FinBlockSeq.drop_apply, ← FinBlockPrefix.length_def,
      Nat.add_sub_cancel' hge]

end PrefixHelpers

/-! ### 2. The $\mathcal{U}$-Ellentuck Topology on `FinBlockSeq` -/

section EllentuckTopology

/-- Basic $\mathcal{U}$-Ellentuck neighborhood `[a, S]` around a finite block prefix
`a : FinBlockPrefix` and a set `S : Set FinNat`: all `B : FinBlockSeq` extending `a` whose
remaining blocks `B.blockFinNat n` (`a.length ≤ n`) belong to `S`. -/
@[expose] def finEllentuckSet (a : FinBlockPrefix) (S : Set FinNat) : Set FinBlockSeq :=
  {B : FinBlockSeq | a.IsPrefixOf B ∧ ∀ n : ℕ, a.length ≤ n → B.blockFinNat n ∈ S}

/-- Definitional unfolding of `PaperLib.Order.finEllentuckSet`. -/
lemma finEllentuckSet_def (a : FinBlockPrefix) (S : Set FinNat) :
    finEllentuckSet a S =
      {B : FinBlockSeq | a.IsPrefixOf B ∧ ∀ n : ℕ, a.length ≤ n → B.blockFinNat n ∈ S} :=
  rfl

/-- Membership characterization for `PaperLib.Order.finEllentuckSet`. -/
@[grind =]
lemma mem_finEllentuckSet_iff {a : FinBlockPrefix} {S : Set FinNat} {B : FinBlockSeq} :
    B ∈ finEllentuckSet a S ↔
      a.IsPrefixOf B ∧ ∀ n : ℕ, a.length ≤ n → B.blockFinNat n ∈ S :=
  Iff.rfl

lemma finEllentuckSet_mono_right (a : FinBlockPrefix) {S T : Set FinNat} (hST : S ⊆ T) :
    finEllentuckSet a S ⊆ finEllentuckSet a T := fun _ ⟨ha, hS⟩ ↦
  ⟨ha, fun n hn ↦ hST (hS n hn)⟩

lemma finEllentuckSet_subset_cylinder (a : FinBlockPrefix) (S : Set FinNat) :
    finEllentuckSet a S ⊆ FinBlockSeq.cylinder a := fun _ h ↦ h.1

/-- Specializing `finEllentuckSet a S` to `S = Set.univ` recovers `FinBlockSeq.cylinder a`. -/
@[simp, grind =]
theorem finEllentuckSet_univ (a : FinBlockPrefix) :
    finEllentuckSet a Set.univ = FinBlockSeq.cylinder a := by
  ext B
  simp [mem_finEllentuckSet_iff]

/-- When `a` is a prefix of `B`, the tail `B.tailAfterPrefix a` equals `B.drop a.length`. -/
theorem tailAfterPrefix_eq_drop_of_isPrefixOf {a : FinBlockPrefix} {B : FinBlockSeq}
    (ha : a.IsPrefixOf B) : B.tailAfterPrefix a = B.drop a.length := by
  have htake : B.take a.length = a := FinBlockPrefix.isPrefixOf_iff.mp ha
  nth_rw 1 [← htake]
  exact B.tailAfterPrefix_take a.length

/-- When `a` is a prefix of `B`, `(B.tailAfterPrefix a).span ⊆ A.span` holds if and only if
every block `B.blockFinNat n` (`a.length ≤ n`) lies in `A.span`. -/
theorem span_tailAfterPrefix_subset_iff_of_isPrefixOf {a : FinBlockPrefix} {A B : FinBlockSeq}
    (ha : a.IsPrefixOf B) :
    (B.tailAfterPrefix a).span ⊆ A.span ↔
      ∀ n : ℕ, a.length ≤ n → B.blockFinNat n ∈ A.span := by
  rw [tailAfterPrefix_eq_drop_of_isPrefixOf ha, ← FinBlockSeq.le_iff_span_subset,
    FinBlockSeq.le_iff_forall_mem_span]
  refine ⟨fun h n hn ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    convert h i using 1
    exact Subtype.ext (by simp)
  · convert h (a.length + i) (Nat.le_add_right _ _) using 1
    exact Subtype.ext (by simp)

/-- Characterization of `finEllentuckSet a A.span` via the tail order `B.tailAfterPrefix a ≤ A`. -/
theorem finEllentuckSet_span_eq (a : FinBlockPrefix) (A : FinBlockSeq) :
    finEllentuckSet a A.span =
      {B : FinBlockSeq | a.IsPrefixOf B ∧ B.tailAfterPrefix a ≤ A} := by
  ext B
  rw [mem_finEllentuckSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨ha, hB⟩ ↦ ⟨ha, FinBlockSeq.le_iff_span_subset.mpr
      ((span_tailAfterPrefix_subset_iff_of_isPrefixOf ha).mpr hB)⟩,
    fun ⟨ha, hle⟩ ↦ ⟨ha, (span_tailAfterPrefix_subset_iff_of_isPrefixOf ha).mp
      (FinBlockSeq.le_iff_span_subset.mp hle)⟩⟩

/-- Specializing `finEllentuckSet a A.span` to `a = FinBlockPrefix.empty` recovers
`A.downset`. -/
@[simp, grind =]
theorem finEllentuckSet_empty_span (A : FinBlockSeq) :
    finEllentuckSet FinBlockPrefix.empty A.span = A.downset := by
  ext B
  rw [finEllentuckSet_span_eq, Set.mem_ofPred_eq, FinBlockSeq.mem_downset_iff,
    FinBlockSeq.tailAfterPrefix_empty]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨FinBlockPrefix.empty_isPrefixOf B, h⟩⟩

lemma finEllentuckSet_span_eq_tailAfterPrefix (a : FinBlockPrefix) (A : FinBlockSeq) :
    finEllentuckSet a A.span = finEllentuckSet a (A.tailAfterPrefix a).span :=
  Set.Subset.antisymm (fun _ ⟨ha, hB⟩ ↦ ⟨ha, fun n hn ↦
    FinBlockSeq.mem_span_tailAfterPrefix_iff.mpr ⟨hB n hn, ltFinNat_of_isPrefixOf ha hn⟩⟩)
    (finEllentuckSet_mono_right a (FinBlockSeq.le_iff_span_subset.mp (A.tailAfterPrefix_le a)))

lemma append_mem_finEllentuckSet (a : FinBlockPrefix) (A : FinBlockSeq) (h : a.ltSeq A) :
    a.append A h ∈ finEllentuckSet a A.span := by
  refine ⟨a.isPrefixOf_append A h, fun n hn ↦ ?_⟩
  have heq : (a.append A h).blockFinNat n = A.blockFinNat (n - a.length) :=
    Subtype.ext (by simp [FinBlockPrefix.append_apply_ge a A h hn])
  exact heq ▸ A.blockFinNat_mem_span _

lemma finEllentuckSet_nonempty_of_ltSeq {a : FinBlockPrefix} {A : FinBlockSeq}
    (h : a.ltSeq A) : (finEllentuckSet a A.span).Nonempty :=
  ⟨a.append A h, append_mem_finEllentuckSet a A h⟩

/-- The $\mathcal{U}$-Ellentuck topology on `FinBlockSeq`, generated by the basic sets
`finEllentuckSet a S` with `a : FinBlockPrefix` and `S ∈ U`. -/
@[expose, instance_reducible]
def finEllentuckTopology (U : Ultrafilter FinNat) : TopologicalSpace FinBlockSeq :=
  TopologicalSpace.generateFrom
    {T : Set FinBlockSeq | ∃ (a : FinBlockPrefix) (S : Set FinNat), S ∈ U ∧ T = finEllentuckSet a S}

/-- Definitional unfolding of `PaperLib.Order.finEllentuckTopology`. -/
lemma finEllentuckTopology_def (U : Ultrafilter FinNat) :
    finEllentuckTopology U =
      TopologicalSpace.generateFrom
        {T : Set FinBlockSeq |
          ∃ (a : FinBlockPrefix) (S : Set FinNat), S ∈ U ∧ T = finEllentuckSet a S} :=
  rfl

/-- The family `{finEllentuckSet a S | a : FinBlockPrefix, S ∈ U}` forms a topological basis for
`PaperLib.Order.finEllentuckTopology U`. -/
theorem isTopologicalBasis_finEllentuckSet (U : Ultrafilter FinNat) :
    @TopologicalSpace.IsTopologicalBasis FinBlockSeq (finEllentuckTopology U)
      {T : Set FinBlockSeq |
        ∃ (a : FinBlockPrefix) (S : Set FinNat), S ∈ U ∧ T = finEllentuckSet a S} := by
  let : TopologicalSpace FinBlockSeq := finEllentuckTopology U
  refine @TopologicalSpace.IsTopologicalBasis.mk FinBlockSeq (finEllentuckTopology U)
    {T : Set FinBlockSeq |
      ∃ (a : FinBlockPrefix) (S : Set FinNat), S ∈ U ∧ T = finEllentuckSet a S} ?_ ?_ rfl
  · rintro _ ⟨a₁, S₁, hS₁, rfl⟩ _ ⟨a₂, S₂, hS₂, rfl⟩ B ⟨hB₁, hB₂⟩
    let m : ℕ := max a₁.length a₂.length
    let a : FinBlockPrefix := B.take m
    have h_incl : ∀ (a₀ : FinBlockPrefix) (S₀ : Set FinNat), a₀.length ≤ m →
        B ∈ finEllentuckSet a₀ S₀ → ∀ {T : Set FinNat}, T ⊆ S₀ →
        finEllentuckSet a T ⊆ finEllentuckSet a₀ S₀ := by
      intro a₀ S₀ ham hB₀ T hT C hC
      refine ⟨FinBlockPrefix.isPrefixOf_iff_forall.mpr fun i hi ↦ ?_, fun n hn ↦ ?_⟩
      · have hia : i < a.length := by rw [FinBlockSeq.length_take]; exact hi.trans_le ham
        rw [FinBlockPrefix.isPrefixOf_iff_forall.mp hC.1 i hia,
          FinBlockSeq.getElem_take B m i hia]
        exact FinBlockPrefix.isPrefixOf_iff_forall.mp hB₀.1 i hi
      · by_cases hnm : n < m
        · have hna : n < a.length := by rw [FinBlockSeq.length_take]; exact hnm
          have hCn : C n = B n := by
            have hCn' := FinBlockPrefix.isPrefixOf_iff_forall.mp hC.1 n hna
            rwa [FinBlockSeq.getElem_take B m n hna] at hCn'
          convert hB₀.2 n hn using 1
          exact Subtype.ext hCn
        · exact hT (hC.2 n (by rw [FinBlockSeq.length_take]; exact not_lt.mp hnm))
    refine ⟨finEllentuckSet a (S₁ ∩ S₂), ⟨a, S₁ ∩ S₂, Filter.inter_mem hS₁ hS₂, rfl⟩,
      ⟨FinBlockPrefix.take_isPrefixOf B m, fun n hn ↦ ?_⟩, Set.subset_inter
      (h_incl a₁ S₁ (le_max_left _ _) hB₁ Set.inter_subset_left)
      (h_incl a₂ S₂ (le_max_right _ _) hB₂ Set.inter_subset_right)⟩
    have hm_le : m ≤ n := (FinBlockSeq.length_take B m).symm ▸ hn
    exact ⟨hB₁.2 n ((le_max_left _ _).trans hm_le), hB₂.2 n ((le_max_right _ _).trans hm_le)⟩
  · refine Set.eq_univ_of_forall fun B ↦ Set.mem_sUnion.mpr ⟨Set.univ, ?_, trivial⟩
    refine ⟨FinBlockPrefix.empty, Set.univ, Filter.univ_mem, ?_⟩
    rw [finEllentuckSet_univ, FinBlockSeq.cylinder_empty]

/-- Every basic set `finEllentuckSet a S` with `S ∈ U` is open in `finEllentuckTopology U`. -/
theorem isOpen_finEllentuckTopology_finEllentuckSet (U : Ultrafilter FinNat)
    (a : FinBlockPrefix) {S : Set FinNat} (hS : S ∈ U) :
    @IsOpen FinBlockSeq (finEllentuckTopology U) (finEllentuckSet a S) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, S, hS, rfl⟩

/-- `PaperLib.Order.finEllentuckTopology U` is finer than the Polish topology
`FinBlockSeq.instTopologicalSpace`. -/
theorem finEllentuckTopology_le (U : Ultrafilter FinNat) :
    finEllentuckTopology U ≤ FinBlockSeq.instTopologicalSpace := by
  rw [FinBlockSeq.isTopologicalBasis_range_cylinder.eq_generateFrom]
  refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
  rintro _ ⟨a, rfl⟩
  rw [← finEllentuckSet_univ a]
  exact isOpen_finEllentuckTopology_finEllentuckSet U a Filter.univ_mem

private lemma isClopen_setOf_blockFinNat_mem (n : ℕ) (S : Set FinNat) :
    IsClopen {B : FinBlockSeq | B.blockFinNat n ∈ S} := by
  have hopen : ∀ T : Set FinNat, IsOpen {B : FinBlockSeq | B.blockFinNat n ∈ T} := fun T ↦
    isOpen_iff_mem_nhds.mpr fun B hB ↦ mem_nhds_iff.mpr
      ⟨FinBlockSeq.cylinder (B.take (n + 1)), fun C hC ↦ by
        have hCn : C n = B n := by
          simpa [FinBlockSeq.getElem_take] using FinBlockPrefix.isPrefixOf_iff_forall.mp hC n
            (by rw [FinBlockSeq.length_take]; exact Nat.lt_succ_self n)
        have hblk : C.blockFinNat n = B.blockFinNat n := Subtype.ext hCn
        rwa [Set.mem_ofPred_eq, hblk],
      FinBlockSeq.isOpen_cylinder _, B.take_mem_cylinder (n + 1)⟩
  exact ⟨isOpen_compl_iff.mp (hopen Sᶜ), hopen S⟩

/-- Every basic set `finEllentuckSet a S` is closed in the Polish topology on `FinBlockSeq`. -/
theorem isClosed_finEllentuckSet (a : FinBlockPrefix) (S : Set FinNat) :
    IsClosed (finEllentuckSet a S) := by
  have h : finEllentuckSet a S =
      FinBlockSeq.cylinder a ∩ ⋂ n : {n : ℕ // a.length ≤ n},
        {B : FinBlockSeq | B.blockFinNat n.1 ∈ S} := by
    ext B
    simp only [mem_finEllentuckSet_iff, Set.mem_inter_iff, FinBlockSeq.mem_cylinder_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
  rw [h]
  exact (FinBlockSeq.isClosed_cylinder a).inter
    (isClosed_iInter fun n ↦ (isClopen_setOf_blockFinNat_mem n.1 S).isClosed)

/-- Every basic set `finEllentuckSet a S` with `S ∈ U` is clopen in `finEllentuckTopology U`. -/
theorem isClopen_finEllentuckTopology_finEllentuckSet (U : Ultrafilter FinNat)
    (a : FinBlockPrefix) {S : Set FinNat} (hS : S ∈ U) :
    @IsClopen FinBlockSeq (finEllentuckTopology U) (finEllentuckSet a S) :=
  ⟨(isClosed_finEllentuckSet a S).mono (finEllentuckTopology_le U),
    isOpen_finEllentuckTopology_finEllentuckSet U a hS⟩

private lemma isOrderedUnion_eventually_min_lt_max_mem {U : Ultrafilter FinNat}
    (hU : PaperLib.Ultrafilter.IsOrderedUnion U) : {a : FinNat | a.min < a.max} ∈ U := by
  refine (U.mem_or_compl_mem _).resolve_right fun hcompl ↦ ?_
  obtain ⟨A, _, hAsub⟩ := hU _ hcompl
  let s : FinNat := (A.blockFinNat 0).union (A.blockFinNat 1)
  have hs_mem : s ∈ A.span := ⟨{0, 1}, ⟨0, by simp⟩, by
    simp [s, FinNat.coe_union, Finset.biUnion_insert]⟩
  have hmin : s.min = A.minAt 0 := by
    rw [FinNat.min_union, ← FinBlockSeq.minAt_def, ← FinBlockSeq.minAt_def]
    exact min_eq_left (A.strictMono_minAt Nat.zero_lt_one).le
  have hmax : s.max = A.maxAt 1 := by
    rw [FinNat.max_union, ← FinBlockSeq.maxAt_def, ← FinBlockSeq.maxAt_def]
    exact max_eq_right (A.strictMono_maxAt Nat.zero_lt_one).le
  have hs_lt : s.min < s.max := by
    rw [hmin, hmax]
    exact (A.minAt_le_maxAt 0).trans_lt
      ((A.maxAt_lt_minAt Nat.zero_lt_one).trans_le (A.minAt_le_maxAt 1))
  exact hAsub hs_mem hs_lt

/-- For every ordered-union ultrafilter `U`, `finEllentuckTopology U` is strictly finer than
`FinBlockSeq.instTopologicalSpace`. -/
theorem finEllentuckTopology_lt_instTopologicalSpace {U : Ultrafilter FinNat}
    (hU : PaperLib.Ultrafilter.IsOrderedUnion U) :
    finEllentuckTopology U < FinBlockSeq.instTopologicalSpace := by
  refine lt_of_le_of_ne (finEllentuckTopology_le U) fun hEq ↦ ?_
  let S : Set FinNat := {a : FinNat | a.min < a.max}
  have hS : S ∈ U := isOrderedUnion_eventually_min_lt_max_mem hU
  have hopen_ell :
      @IsOpen FinBlockSeq (finEllentuckTopology U) (finEllentuckSet FinBlockPrefix.empty S) :=
    isOpen_finEllentuckTopology_finEllentuckSet U FinBlockPrefix.empty hS
  rw [hEq] at hopen_ell
  have hmem_pair : FinBlockSeq.pairSum ∈ finEllentuckSet FinBlockPrefix.empty S := by
    refine ⟨FinBlockPrefix.empty_isPrefixOf _, fun n _ ↦ ?_⟩
    have hle : (FinBlockSeq.pairSum.blockFinNat n).min ≤ 2 * n := FinNat.min_le _ (by simp)
    have hge : 2 * n + 1 ≤ (FinBlockSeq.pairSum.blockFinNat n).max := FinNat.le_max _ (by simp)
    change (FinBlockSeq.pairSum.blockFinNat n).min < (FinBlockSeq.pairSum.blockFinNat n).max
    omega
  obtain ⟨n, hn⟩ := FinBlockSeq.mem_nhds_iff_cylinder.mp (hopen_ell.mem_nhds hmem_pair)
  let a : FinBlockPrefix := FinBlockSeq.pairSum.take n
  let tail : FinBlockSeq := FinBlockSeq.singletons.tailAfterPrefix a
  let B : FinBlockSeq := a.append tail (FinBlockSeq.singletons.ltSeq_tailAfterPrefix a)
  have hBn : B.blockFinNat n ∈ S :=
    (hn (a.isPrefixOf_append tail (FinBlockSeq.singletons.ltSeq_tailAfterPrefix a))).2 n
      (Nat.zero_le n)
  have hBn_eq : B.blockFinNat n = tail.blockFinNat 0 := Subtype.ext (by
    simp [B, a, FinBlockPrefix.append_apply_ge])
  have hsing : ∃ m : ℕ, tail.blockFinNat 0 = FinNat.singleton m := by
    by_cases hem : a.toList = []
    · exact ⟨0, Subtype.ext (by
        have htail_eq : tail = FinBlockSeq.singletons := by
          change FinBlockSeq.singletons.tailAfterPrefix a = FinBlockSeq.singletons
          rw [FinBlockSeq.tailAfterPrefix_def, dite_eq_left hem]
        simp [htail_eq])⟩
    · let k : ℕ := (a.toList.getLast hem).max' (a.isFinBlockList.1 _ (List.getLast_mem hem))
      exact ⟨FinBlockSeq.singletons.tailIndex k, Subtype.ext (by
        have htail_eq : tail = FinBlockSeq.singletons.tailAfter k := by
          change FinBlockSeq.singletons.tailAfterPrefix a = FinBlockSeq.singletons.tailAfter k
          rw [FinBlockSeq.tailAfterPrefix_def, dite_eq_right hem]
        simp [htail_eq])⟩
  obtain ⟨m, hm⟩ := hsing
  rw [hBn_eq, hm] at hBn
  change (FinNat.singleton m).min < (FinNat.singleton m).max at hBn
  simp only [FinNat.min_singleton, FinNat.max_singleton] at hBn
  exact Nat.lt_irrefl m hBn

end EllentuckTopology

/-! ### 3. $\mathcal{U}$-Open Ramsey Dichotomy & Meager Avoidance -/

section OpenRamseyAndMeagre

/-- `FinAccepts Y a A` holds when the entire $\mathcal{U}$-Ellentuck neighborhood
`finEllentuckSet a A.span` is contained in `Y`. -/
@[expose] def FinAccepts (Y : Set FinBlockSeq) (a : FinBlockPrefix) (A : FinBlockSeq) : Prop :=
  finEllentuckSet a A.span ⊆ Y

/-- Definitional unfolding of `PaperLib.Order.FinAccepts`. -/
lemma finAccepts_def (Y : Set FinBlockSeq) (a : FinBlockPrefix) (A : FinBlockSeq) :
    FinAccepts Y a A = (finEllentuckSet a A.span ⊆ Y) := rfl

/-- Logical equivalence unfolding `PaperLib.Order.FinAccepts`. -/
@[simp, grind =]
lemma finAccepts_iff {Y : Set FinBlockSeq} {a : FinBlockPrefix} {A : FinBlockSeq} :
    FinAccepts Y a A ↔ finEllentuckSet a A.span ⊆ Y := Iff.rfl

lemma FinAccepts.mono {Y : Set FinBlockSeq} {a : FinBlockPrefix} {A B : FinBlockSeq}
    (h : FinAccepts Y a A) (hBA : B ≤ A) : FinAccepts Y a B :=
  (finEllentuckSet_mono_right a (FinBlockSeq.le_iff_span_subset.mp hBA)).trans h

lemma finAccepts_tailAfterPrefix_iff {Y : Set FinBlockSeq} {a : FinBlockPrefix} {A : FinBlockSeq} :
    FinAccepts Y a (A.tailAfterPrefix a) ↔ FinAccepts Y a A := by
  rw [finAccepts_iff, finAccepts_iff, ← finEllentuckSet_span_eq_tailAfterPrefix]

/-- `FinRejects U Y a A` holds when no `B ≤ A` with `B.span ∈ U` and `a.ltSeq B` accepts `a`
for `Y`. -/
@[expose] def FinRejects (U : Ultrafilter FinNat) (Y : Set FinBlockSeq) (a : FinBlockPrefix)
    (A : FinBlockSeq) : Prop :=
  ∀ B : FinBlockSeq, B ≤ A → B.span ∈ U → a.ltSeq B → ¬ FinAccepts Y a B

/-- Definitional unfolding of `PaperLib.Order.FinRejects`. -/
lemma finRejects_def (U : Ultrafilter FinNat) (Y : Set FinBlockSeq) (a : FinBlockPrefix)
    (A : FinBlockSeq) :
    FinRejects U Y a A =
      ∀ B : FinBlockSeq, B ≤ A → B.span ∈ U → a.ltSeq B → ¬ FinAccepts Y a B := rfl

/-- Logical equivalence unfolding `PaperLib.Order.FinRejects`. -/
@[grind =]
lemma finRejects_iff {U : Ultrafilter FinNat} {Y : Set FinBlockSeq} {a : FinBlockPrefix}
    {A : FinBlockSeq} :
    FinRejects U Y a A ↔
      ∀ B : FinBlockSeq, B ≤ A → B.span ∈ U → a.ltSeq B → ¬ FinAccepts Y a B := Iff.rfl

lemma FinRejects.mono {U : Ultrafilter FinNat} {Y : Set FinBlockSeq} {a : FinBlockPrefix}
    {A B : FinBlockSeq} (h : FinRejects U Y a A) (hBA : B ≤ A) : FinRejects U Y a B :=
  fun C hCB hCU haC ↦ h C (hCB.trans hBA) hCU haC

/-- `FinDecides U Y a A` holds when `A` either accepts or rejects `a` for `Y` relative to `U`. -/
@[expose] def FinDecides (U : Ultrafilter FinNat) (Y : Set FinBlockSeq) (a : FinBlockPrefix)
    (A : FinBlockSeq) : Prop :=
  FinAccepts Y a A ∨ FinRejects U Y a A

/-- Definitional unfolding of `PaperLib.Order.FinDecides`. -/
lemma finDecides_def (U : Ultrafilter FinNat) (Y : Set FinBlockSeq) (a : FinBlockPrefix)
    (A : FinBlockSeq) : FinDecides U Y a A = (FinAccepts Y a A ∨ FinRejects U Y a A) := rfl

/-- Logical equivalence unfolding `PaperLib.Order.FinDecides`. -/
@[simp, grind =]
lemma finDecides_iff {U : Ultrafilter FinNat} {Y : Set FinBlockSeq} {a : FinBlockPrefix}
    {A : FinBlockSeq} : FinDecides U Y a A ↔ FinAccepts Y a A ∨ FinRejects U Y a A := Iff.rfl

lemma FinDecides.mono {U : Ultrafilter FinNat} {Y : Set FinBlockSeq} {a : FinBlockPrefix}
    {A B : FinBlockSeq} (h : FinDecides U Y a A) (hBA : B ≤ A) : FinDecides U Y a B :=
  h.elim (fun hAcc ↦ Or.inl (hAcc.mono hBA)) (fun hRej ↦ Or.inr (hRej.mono hBA))

/-- For any stable ordered-union ultrafilter `U` and any subset `Y ⊆ FinBlockSeq`, there exists
`B : FinBlockSeq` with `B.span ∈ U` deciding `Y` at every prefix `a` with `a.leSeq B`. -/
theorem exists_span_mem_decides_all {U : Ultrafilter FinNat}
    (hU : PaperLib.Ultrafilter.IsStableOrderedUnion U) (Y : Set FinBlockSeq) :
    ∃ B : FinBlockSeq, B.span ∈ U ∧ ∀ a : FinBlockPrefix, a.leSeq B → FinDecides U Y a B := by
  classical
  let fam : FinBlockPrefix → FinBlockSeq := fun a ↦
    if h : ∃ A : FinBlockSeq, A.span ∈ U ∧ a.ltSeq A ∧ FinAccepts Y a A then h.choose
    else FinBlockSeq.singletons
  have hfamU : ∀ a : FinBlockPrefix, (fam a).span ∈ U := fun a ↦ by
    by_cases h : ∃ A : FinBlockSeq, A.span ∈ U ∧ a.ltSeq A ∧ FinAccepts Y a A
    · dsimp only [fam]; rw [dite_eq_left h]; exact h.choose_spec.1
    · dsimp only [fam]; rw [dite_eq_right h, FinBlockSeq.span_singletons]; exact Filter.univ_mem
  obtain ⟨B, hBU, hsel⟩ := hU.isSelectiveOrderedUnion.2 fam hfamU
  refine ⟨B, hBU, fun a ha ↦ ?_⟩
  by_cases h : ∃ A : FinBlockSeq, A.span ∈ U ∧ a.ltSeq A ∧ FinAccepts Y a A
  · have hAcc : FinAccepts Y a (fam a) := by
      dsimp only [fam]; rw [dite_eq_left h]; exact h.choose_spec.2.2
    exact Or.inl (finAccepts_tailAfterPrefix_iff.mp (hAcc.mono (hsel a ha)))
  · exact Or.inr fun C _ hCU haC hAccC ↦ h ⟨C, hCU, haC, hAccC⟩

/-- **$\mathcal{U}$-Open Ramsey Dichotomy**: for any stable ordered-union ultrafilter `U`, any
`finEllentuckTopology U`-open set `Y ⊆ FinBlockSeq`, any `a : FinBlockPrefix`, and any
`A : FinBlockSeq` with `A.span ∈ U`, there exists `B ≤ A` with `B.span ∈ U` such that
`finEllentuckSet a B.span ⊆ Y` or `Disjoint (finEllentuckSet a B.span) Y`. -/
theorem isOpen_finEllentuckTopology_ramsey {U : Ultrafilter FinNat}
    (hU : PaperLib.Ultrafilter.IsStableOrderedUnion U) {Y : Set FinBlockSeq}
    (hY : @IsOpen FinBlockSeq (finEllentuckTopology U) Y)
    (a : FinBlockPrefix) {A : FinBlockSeq} (hA : A.span ∈ U) :
    ∃ B : FinBlockSeq, B ≤ A ∧ B.span ∈ U ∧
      (finEllentuckSet a B.span ⊆ Y ∨ Disjoint (finEllentuckSet a B.span) Y) := by
  classical
  let A' : FinBlockSeq := A.tailAfterPrefix a
  have hA'A : A' ≤ A := A.tailAfterPrefix_le a
  have hA'U : A'.span ∈ U := hU.isOrderedUnion.tailAfterPrefix_span_mem hA a
  have haA' : a.ltSeq A' := A.ltSeq_tailAfterPrefix a
  let Y' : Set FinBlockSeq := {D : FinBlockSeq | ∃ h : a.ltSeq D, a.append D h ∈ Y}
  obtain ⟨B₀, hB₀U, hDec₀⟩ := exists_span_mem_decides_all hU Y'
  obtain ⟨B₁, hB₁A', hB₁U, hB₁B₀⟩ := hU.isOrderedUnion.exists_span_mem_le hA'U hB₀U
  have hDec₁ : ∀ c : FinBlockPrefix, c.leSeq B₁ → FinDecides U Y' c B₁ := fun c hc ↦
    (hDec₀ c (hc.trans (FinBlockSeq.le_iff_span_subset.mpr hB₁B₀))).mono
      (FinBlockSeq.le_iff_span_subset.mpr hB₁B₀)
  have hLift : ∀ B ≤ B₁, (B.downset ⊆ Y' ∨ Disjoint B.downset Y') →
      (finEllentuckSet a B.span ⊆ Y ∨ Disjoint (finEllentuckSet a B.span) Y) := fun B _ hRam ↦ by
    rcases hRam with hsub | hdisj
    · refine Or.inl fun C hC ↦ ?_
      have hDB : C.drop a.length ≤ B := by
        rw [← tailAfterPrefix_eq_drop_of_isPrefixOf hC.1]
        exact (finEllentuckSet_span_eq a B ▸ hC).2
      obtain ⟨hltD, hEq⟩ := append_drop_eq_self hC.1
      obtain ⟨hltD', hmem⟩ := hsub (FinBlockSeq.mem_downset_iff.mpr hDB)
      have hEq' : a.append (C.drop a.length) hltD' = C := hEq
      rwa [hEq'] at hmem
    · refine Or.inr (Set.disjoint_left.mpr fun C hC hCY ↦ ?_)
      have hDB : C.drop a.length ≤ B := by
        rw [← tailAfterPrefix_eq_drop_of_isPrefixOf hC.1]
        exact (finEllentuckSet_span_eq a B ▸ hC).2
      obtain ⟨hltD, hEq⟩ := append_drop_eq_self hC.1
      have hCY' : a.append (C.drop a.length) hltD ∈ Y := by rwa [hEq]
      exact Set.disjoint_left.mp hdisj (FinBlockSeq.mem_downset_iff.mpr hDB) ⟨hltD, hCY'⟩
  rcases hDec₁ FinBlockPrefix.empty (FinBlockPrefix.empty_leSeq B₁) with hAcc | hRej
  · refine ⟨B₁, hB₁A'.trans hA'A, hB₁U, hLift B₁ le_rfl (Or.inl ?_)⟩
    rwa [← finEllentuckSet_empty_span B₁]
  · let S : FinBlockPrefix → Set FinNat := fun c ↦
      {s : FinNat | ∀ h : ltFinNat c s, FinAccepts Y' (prefixSnoc c s h) B₁}
    have hE_ex : ∀ c : FinBlockPrefix, ∃ E : FinBlockSeq,
        E ≤ B₁ ∧ E.span ∈ U ∧ (E.span ⊆ S c ∨ Disjoint E.span (S c)) := fun c ↦
      hU.isOrderedUnion.exists_le_monochromatic hB₁U (S c)
    choose E hEB₁ hEU hEmono using hE_ex
    obtain ⟨B, hBU, hsel⟩ := hU.isSelectiveOrderedUnion.2 E hEU
    have hBB₁ : B ≤ B₁ := by
      have h1 := hsel FinBlockPrefix.empty (FinBlockPrefix.empty_leSeq B)
      rw [FinBlockSeq.tailAfterPrefix_empty] at h1
      exact h1.trans (hEB₁ FinBlockPrefix.empty)
    have hRej_all : ∀ n : ℕ, ∀ c : FinBlockPrefix, c.length = n → c.leSeq B →
        FinRejects U Y' c B := by
      intro n
      induction n with
      | zero =>
        intro c hc _
        have hceq : c = FinBlockPrefix.empty := FinBlockPrefix.eq_empty_iff_length_eq_zero.mpr hc
        subst hceq; exact hRej.mono hBB₁
      | succ k ih =>
        intro c hc hcB
        obtain ⟨h_lt, hceq⟩ := eq_prefixSnoc_dropLast_of_length_eq_succ hc
        let c₀ : FinBlockPrefix := prefixDropLast c
        let s : FinNat := c.blockFinNat k (by omega)
        have hc₀_len : c₀.length = k := by simp [c₀, length_prefixDropLast, hc]
        have hle_split := hcB; rw [hceq, leSeq_prefixSnoc_iff] at hle_split
        have hRej_c₀ : FinRejects U Y' c₀ B := ih c₀ hc₀_len hle_split.1
        by_contra hNotRej
        have hAcc_c : FinAccepts Y' c B₁ :=
          (hDec₁ c (hcB.trans hBB₁)).resolve_right fun hR ↦ hNotRej (hR.mono hBB₁)
        have hs_mem_S : s ∈ S c₀ := fun h' ↦ by
          have heq_snoc : prefixSnoc c₀ s h' = c := hceq.symm
          rwa [heq_snoc]
        have hs_mem_E : s ∈ (E c₀).span := (hsel c₀ hle_split.1)
          (FinBlockSeq.mem_span_tailAfterPrefix_iff.mpr ⟨hle_split.2, h_lt⟩)
        have hE_sub : (E c₀).span ⊆ S c₀ := (hEmono c₀).resolve_right fun hdisj ↦
          Set.disjoint_left.mp hdisj hs_mem_E hs_mem_S
        let W : FinBlockSeq := B.tailAfterPrefix c₀
        have hW_acc : FinAccepts Y' c₀ W := fun C hC ↦ by
          let u : FinNat := C.blockFinNat c₀.length
          have hc₀u : ltFinNat c₀ u := ltFinNat_of_isPrefixOf hC.1 le_rfl
          have hAcc_u : FinAccepts Y' (prefixSnoc c₀ u hc₀u) W :=
            (hE_sub ((hsel c₀ hle_split.1) (hC.2 c₀.length le_rfl)) hc₀u).mono
              ((B.tailAfterPrefix_le c₀).trans hBB₁)
          refine hAcc_u ⟨FinBlockPrefix.isPrefixOf_iff_forall.mpr fun i hi ↦ ?_, fun m hm ↦ ?_⟩
          · rw [length_prefixSnoc] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
            · rw [getElem_prefixSnoc_lt c₀ u hc₀u hilt]
              exact FinBlockPrefix.isPrefixOf_iff_forall.mp hC.1 i hilt
            · rw [getElem_prefixSnoc_last, ← FinBlockSeq.coe_blockFinNat C c₀.length]
          · rw [length_prefixSnoc] at hm; exact hC.2 m (Nat.le_of_succ_le hm)
        exact hRej_c₀ W (B.tailAfterPrefix_le c₀)
          (hU.isOrderedUnion.tailAfterPrefix_span_mem hBU c₀) (B.ltSeq_tailAfterPrefix c₀) hW_acc
    refine ⟨B, hBB₁.trans (hB₁A'.trans hA'A), hBU, hLift B hBB₁ (Or.inr
      (Set.disjoint_left.mpr fun C hCB ⟨haC, hCY⟩ ↦ ?_))⟩
    let : TopologicalSpace FinBlockSeq := finEllentuckTopology U
    obtain ⟨_, ⟨r, S₀, hS₀, rfl⟩, hCr, hsub⟩ :=
      (TopologicalSpace.IsTopologicalBasis.mem_nhds_iff
        (isTopologicalBasis_finEllentuckSet U)).mp (hY.mem_nhds hCY)
    let k : ℕ := max 1 (r.length - a.length)
    let c : FinBlockPrefix := C.take k
    have hcB : c.leSeq B :=
      (FinBlockPrefix.take_isPrefixOf C k).leSeq.trans (FinBlockSeq.mem_downset_iff.mp hCB)
    obtain ⟨W₀, hW₀B, hW₀U, hW₀S₀⟩ := hU.isOrderedUnion.exists_span_mem_le hBU hS₀
    let W : FinBlockSeq := W₀.tailAfterPrefix c
    have hAcc_c : FinAccepts Y' c W := fun D' hD' ↦ by
      have hD'0 : D' 0 = C 0 := by
        have hpre := FinBlockPrefix.isPrefixOf_iff_forall.mp hD'.1 0
          (by rw [FinBlockSeq.length_take]; omega)
        dsimp only [c] at hpre
        rwa [FinBlockSeq.getElem_take] at hpre
      have haD' : a.ltSeq D' := FinBlockPrefix.ltSeq_iff_lt_minAt_zero.mpr fun s hs x hx ↦ by
        have hmin_eq : D'.minAt 0 = C.minAt 0 := by
          simp [FinBlockSeq.minAt_def, FinBlockSeq.blockFinNat_def, hD'0]
        exact hmin_eq ▸ (FinBlockPrefix.ltSeq_iff_lt_minAt_zero.mp haC) s hs x hx
      have hE_eq : ∀ n < a.length + k, (a.append D' haD') n = (a.append C haC) n := fun n hn ↦ by
        by_cases hna : n < a.length
        · rw [FinBlockPrefix.append_apply_lt a D' haD' hna,
            FinBlockPrefix.append_apply_lt a C haC hna]
        · have hge : a.length ≤ n := not_lt.mp hna
          have hpre := FinBlockPrefix.isPrefixOf_iff_forall.mp hD'.1 (n - a.length)
            (by rw [FinBlockSeq.length_take]; omega)
          dsimp only [c] at hpre
          rw [FinBlockSeq.getElem_take] at hpre
          rw [FinBlockPrefix.append_apply_ge a D' haD' hge,
            FinBlockPrefix.append_apply_ge a C haC hge, hpre]
      refine ⟨haD', hsub ⟨FinBlockPrefix.isPrefixOf_iff_forall.mpr fun i hi ↦ ?_,
        fun n hn ↦ ?_⟩⟩
      · rw [hE_eq i (by omega)]; exact FinBlockPrefix.isPrefixOf_iff_forall.mp hCr.1 i hi
      · by_cases hnk : n < a.length + k
        · have hblk : (a.append D' haD').blockFinNat n = (a.append C haC).blockFinNat n :=
            Subtype.ext (hE_eq n hnk)
          exact hblk ▸ hCr.2 n hn
        · have hblk : (a.append D' haD').blockFinNat n = D'.blockFinNat (n - a.length) :=
            Subtype.ext (by rw [FinBlockSeq.coe_blockFinNat, FinBlockSeq.coe_blockFinNat,
              FinBlockPrefix.append_apply_ge a D' haD' (by omega)])
          exact hblk ▸ hW₀S₀ ((W₀.tailAfterPrefix_le c)
            (hD'.2 (n - a.length) (by rw [FinBlockSeq.length_take]; omega)))
    exact hRej_all c.length c rfl hcB W ((W₀.tailAfterPrefix_le c).trans hW₀B)
      (hU.isOrderedUnion.tailAfterPrefix_span_mem hW₀U c) (W₀.ltSeq_tailAfterPrefix c) hAcc_c

lemma finEllentuckSet_nonempty (a : FinBlockPrefix) (B : FinBlockSeq) :
    (finEllentuckSet a B.span).Nonempty := by
  rw [finEllentuckSet_span_eq_tailAfterPrefix]
  exact finEllentuckSet_nonempty_of_ltSeq (B.ltSeq_tailAfterPrefix a)

/-- **Nowhere-dense avoidance**: under `PaperLib.Ultrafilter.IsStableOrderedUnion U`, any
`finEllentuckTopology U`-nowhere dense set `N` can be avoided below any `a` and `A` with
`A.span ∈ U`. -/
theorem exists_span_mem_disjoint_isNowhereDense {U : Ultrafilter FinNat}
    (hU : PaperLib.Ultrafilter.IsStableOrderedUnion U) {N : Set FinBlockSeq}
    (hN : @IsNowhereDense FinBlockSeq (finEllentuckTopology U) N)
    (a : FinBlockPrefix) {A : FinBlockSeq} (hA : A.span ∈ U) :
    ∃ B : FinBlockSeq, B ≤ A ∧ B.span ∈ U ∧ Disjoint (finEllentuckSet a B.span) N := by
  let : TopologicalSpace FinBlockSeq := finEllentuckTopology U
  have hY_open : IsOpen (closure N)ᶜ := isClosed_closure.isOpen_compl
  have hY_dense : Dense (closure N)ᶜ := interior_eq_empty_iff_dense_compl.mp hN
  obtain ⟨B, hBA, hBU, hRam⟩ := isOpen_finEllentuckTopology_ramsey hU hY_open a hA
  rcases hRam with hsub | hdisj
  · exact ⟨B, hBA, hBU, Set.subset_compl_iff_disjoint_right.mp
      (hsub.trans (Set.compl_subset_compl.mpr subset_closure))⟩
  · exfalso
    obtain ⟨C, hCB, hCY⟩ := hY_dense.inter_open_nonempty (finEllentuckSet a B.span)
      (isOpen_finEllentuckTopology_finEllentuckSet U a hBU) (finEllentuckSet_nonempty a B)
    exact Set.disjoint_left.mp hdisj hCB hCY

private lemma exists_span_mem_forall_lt_disjoint_isNowhereDense {U : Ultrafilter FinNat}
    (hU : PaperLib.Ultrafilter.IsStableOrderedUnion U) {N : ℕ → Set FinBlockSeq}
    (hN : ∀ n : ℕ, @IsNowhereDense FinBlockSeq (finEllentuckTopology U) (N n))
    (r : FinBlockPrefix) {A : FinBlockSeq} (hA : A.span ∈ U) (k : ℕ) :
    ∃ B : FinBlockSeq, B ≤ A ∧ B.span ∈ U ∧
      ∀ i < k, Disjoint (finEllentuckSet r B.span) (N i) := by
  induction k with
  | zero => exact ⟨A, le_rfl, hA, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
  | succ k ih =>
    obtain ⟨B₁, hB₁A, hB₁U, hdisj₁⟩ := ih
    obtain ⟨B₂, hB₂B₁, hB₂U, hdisj₂⟩ :=
      exists_span_mem_disjoint_isNowhereDense hU (hN k) r hB₁U
    refine ⟨B₂, hB₂B₁.trans hB₁A, hB₂U, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
    · exact (hdisj₁ i hilt).mono_left
        (finEllentuckSet_mono_right r (FinBlockSeq.le_iff_span_subset.mp hB₂B₁))
    · exact hdisj₂

/-- **Meager avoidance**: under `PaperLib.Ultrafilter.IsStableOrderedUnion U`, any
`finEllentuckTopology U`-meager set `M` can be avoided below any `a` and `A` with `A.span ∈ U`. -/
theorem exists_span_mem_disjoint_isMeagre {U : Ultrafilter FinNat}
    (hU : PaperLib.Ultrafilter.IsStableOrderedUnion U) {M : Set FinBlockSeq}
    (hM : @IsMeagre FinBlockSeq (finEllentuckTopology U) M)
    (a : FinBlockPrefix) {A : FinBlockSeq} (hA : A.span ∈ U) :
    ∃ B : FinBlockSeq, B ≤ A ∧ B.span ∈ U ∧ Disjoint (finEllentuckSet a B.span) M := by
  classical
  let : TopologicalSpace FinBlockSeq := finEllentuckTopology U
  obtain ⟨S, hS_nd, hS_cnt, hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hM
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · rw [Set.sUnion_empty] at hsub
    exact ⟨A, le_rfl, hA, disjoint_bot_right.mono_right hsub⟩
  · obtain ⟨N, rfl⟩ := hS_cnt.exists_eq_range hSne
    rw [Set.sUnion_range] at hsub
    have hN : ∀ n : ℕ, @IsNowhereDense FinBlockSeq (finEllentuckTopology U) (N n) :=
      fun n ↦ hS_nd _ (Set.mem_range_self n)
    let A' : FinBlockSeq := A.tailAfterPrefix a
    have hA'U : A'.span ∈ U := hU.isOrderedUnion.tailAfterPrefix_span_mem hA a
    have hE_ex : ∀ s : FinBlockPrefix, ∃ E : FinBlockSeq, E ≤ A' ∧ E.span ∈ U ∧
        ∀ h : ltPrefix a s, ∀ i < s.length + 1,
          Disjoint (finEllentuckSet (prefixAppend a s h) E.span) (N i) := fun s ↦ by
      by_cases h : ltPrefix a s
      · obtain ⟨E, hEA', hEU, hdisj⟩ :=
          exists_span_mem_forall_lt_disjoint_isNowhereDense hU hN
            (prefixAppend a s h) hA'U (s.length + 1)
        exact ⟨E, hEA', hEU, fun _ ↦ hdisj⟩
      · exact ⟨A', le_rfl, hA'U, fun h' ↦ False.elim (h h')⟩
    choose E hEA' hEU hEdisj using hE_ex
    obtain ⟨B, hBU, hsel⟩ := hU.isSelectiveOrderedUnion.2 E hEU
    have hBA' : B ≤ A' := by
      have h1 := hsel FinBlockPrefix.empty (FinBlockPrefix.empty_leSeq B)
      rw [FinBlockSeq.tailAfterPrefix_empty] at h1
      exact h1.trans (hEA' FinBlockPrefix.empty)
    refine ⟨B, hBA'.trans (A.tailAfterPrefix_le a), hBU, Set.disjoint_left.mpr fun C hCB hCM ↦ ?_⟩
    obtain ⟨i, hCi⟩ := Set.mem_iUnion.mp (hsub hCM)
    let D : FinBlockSeq := C.drop a.length
    have hDB : D ≤ B := by
      dsimp only [D]; rw [← tailAfterPrefix_eq_drop_of_isPrefixOf hCB.1]
      exact (finEllentuckSet_span_eq a B ▸ hCB).2
    let s : FinBlockPrefix := D.take i
    have hlt_as : ltPrefix a s := ltPrefix_of_isPrefixOf_take hCB.1 i
    have hCr : C ∈ finEllentuckSet (prefixAppend a s hlt_as) (E s).span := by
      refine ⟨prefixAppend_take_drop_eq_take hCB.1 i hlt_as ▸
        FinBlockPrefix.take_isPrefixOf C (a.length + i), fun n hn ↦ ?_⟩
      rw [length_prefixAppend, FinBlockSeq.length_take] at hn
      have hblk : C.blockFinNat n = D.blockFinNat (n - a.length) := Subtype.ext (by
        rw [FinBlockSeq.coe_blockFinNat, FinBlockSeq.coe_blockFinNat, FinBlockSeq.drop_apply,
          Nat.add_sub_cancel' (by omega)])
      have hDm_tail : D.blockFinNat (n - a.length) ∈ (B.tailAfterPrefix s).span :=
        FinBlockSeq.mem_span_tailAfterPrefix_iff.mpr
          ⟨hDB (D.blockFinNat_mem_span (n - a.length)),
            ltFinNat_of_isPrefixOf (FinBlockPrefix.take_isPrefixOf D i)
              (by rw [FinBlockSeq.length_take]; omega)⟩
      exact hblk ▸ (hsel s ((FinBlockPrefix.take_isPrefixOf D i).leSeq.trans hDB)) hDm_tail
    exact Set.disjoint_left.mp (hEdisj s hlt_as i (by rw [FinBlockSeq.length_take]; omega)) hCr hCi

end OpenRamseyAndMeagre

/-! ### 4. Blass's Local Milliken–Taylor Theorem -/

section BlassLocalMillikenTaylor

/-- Every analytic subset `𝔸 ⊆ FinBlockSeq` (in the Polish topology) has the property of Baire
(`BaireMeasurableSet`) in `PaperLib.Order.finEllentuckTopology U`. -/
theorem analyticSet_baireMeasurableSet_finEllentuckTopology (U : Ultrafilter FinNat)
    {𝔸 : Set FinBlockSeq} (h𝔸 : AnalyticSet 𝔸) :
    @BaireMeasurableSet FinBlockSeq (finEllentuckTopology U) 𝔸 := by
  rcases eq_empty_or_nonempty 𝔸 with rfl | hne
  · exact @IsOpen.baireMeasurableSet _ (finEllentuckTopology U) _
      (@isOpen_empty _ (finEllentuckTopology U))
  · obtain ⟨γ, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp h𝔸
    rcases hne with ⟨_, ⟨z₀, rfl⟩⟩
    have : Nonempty γ := ⟨z₀⟩
    obtain ⟨e, he_cont, he_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective γ
    let f : (ℕ → ℕ) → FinBlockSeq := g ∘ e
    have hf_cont : Continuous f := hg.comp he_cont
    rw [← he_surj.range_comp g]
    let P : List ℕ → Set FinBlockSeq := fun s ↦ closure (f '' PiNat.wordCylinder s)
    have hP_closed : ∀ s : List ℕ, IsClosed (P s) := fun _ ↦ isClosed_closure
    have hEq : Set.range f = Descriptive.suslinKernel P := by
      ext x
      simp only [Set.mem_range, Descriptive.mem_suslinKernel_iff, P]
      refine ⟨?_, fun ⟨α, hα⟩ ↦ ⟨α, by_contra fun hne_fx ↦ ?_⟩⟩
      · rintro ⟨α, rfl⟩
        refine ⟨α, fun n ↦ subset_closure ⟨α, ?_, rfl⟩⟩
        rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
        exact PiNat.self_mem_cylinder α n
      obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, hfV₂, hdisj⟩ := t2_separation (Ne.symm hne_fx)
      rcases isOpen_pi_iff.mp (hV₂.preimage hf_cont) α hfV₂ with ⟨I, u, hu, hIsub⟩
      let n : ℕ := I.sup id + 1
      have hn_sub : PiNat.cylinder α n ⊆ f ⁻¹' V₂ := fun β hβ ↦ hIsub fun i hiI ↦ by
        rw [PiNat.mem_cylinder_iff.mp hβ i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hiI))]
        exact (hu i hiI).2
      have hsub_compl : f '' PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ α i) ⊆ V₁ᶜ := by
        rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
        rintro _ ⟨β, hβ, rfl⟩
        exact Set.disjoint_right.mp hdisj (hn_sub hβ)
      exact ((isClosed_compl_iff.mpr hV₁).closure_subset_iff.mpr hsub_compl) (hα n) hxV₁
    rw [hEq]
    let : TopologicalSpace FinBlockSeq := finEllentuckTopology U
    refine Descriptive.baireMeasurableSet_suslinKernel fun s ↦ ?_
    exact ((hP_closed s).mono (finEllentuckTopology_le U)).isOpen_compl.baireMeasurableSet.of_compl

end BlassLocalMillikenTaylor

end PaperLib.Order

namespace PaperLib.Ultrafilter

open PaperLib.Order _root_.Ultrafilter

section LocalMillikenTaylor

/-- Relativized **Blass's Local Milliken–Taylor Theorem**: if `U` is a stable ordered-union
ultrafilter on `PaperLib.Order.FinNat`, `𝔸 ⊆ FinBlockSeq` is analytic, and `A.span ∈ U`, then
there exists `B ≤ A` with `B.span ∈ U` such that `B.downset ⊆ 𝔸` or `Disjoint B.downset 𝔸`. -/
theorem IsStableOrderedUnion.exists_le_analytic_ramsey {U : Ultrafilter FinNat}
    (hU : IsStableOrderedUnion U) {𝔸 : Set FinBlockSeq} (h𝔸 : AnalyticSet 𝔸)
    {A : FinBlockSeq} (hA : A.span ∈ U) :
    ∃ B : FinBlockSeq, B ≤ A ∧ B.span ∈ U ∧ (B.downset ⊆ 𝔸 ∨ Disjoint B.downset 𝔸) := by
  obtain ⟨O, hO_open, hO_meagre⟩ :=
    (@Descriptive.baireMeasurableSet_iff_exists_isOpen_isMeagre_symmDiff FinBlockSeq
      (finEllentuckTopology U) 𝔸).mp (analyticSet_baireMeasurableSet_finEllentuckTopology U h𝔸)
  obtain ⟨B₁, hB₁A, hB₁U, hDisj₁⟩ :=
    exists_span_mem_disjoint_isMeagre hU hO_meagre FinBlockPrefix.empty hA
  rw [finEllentuckSet_empty_span] at hDisj₁
  obtain ⟨B, hBB₁, hBU, hRam⟩ :=
    isOpen_finEllentuckTopology_ramsey hU hO_open FinBlockPrefix.empty hB₁U
  rw [finEllentuckSet_empty_span] at hRam
  have hDisjB : Disjoint B.downset (symmDiff 𝔸 O) :=
    hDisj₁.mono_left (FinBlockSeq.downset_mono hBB₁)
  refine ⟨B, hBB₁.trans hB₁A, hBU, hRam.imp (fun hsub C hCB ↦ by_contra fun hC𝔸 ↦
    Set.disjoint_left.mp hDisjB hCB (Or.inr ⟨hsub hCB, hC𝔸⟩))
    fun hdisj ↦ Set.disjoint_left.mpr fun C hCB hC𝔸 ↦
      Set.disjoint_left.mp hDisjB hCB (Or.inl ⟨hC𝔸, Set.disjoint_left.mp hdisj hCB⟩)⟩

/-- **Blass's Local Milliken–Taylor Theorem**: if `U` is a stable ordered-union ultrafilter on
`PaperLib.Order.FinNat` and `𝔸 ⊆ FinBlockSeq` is analytic, then there exists `A : FinBlockSeq`
with `A.span ∈ U` such that `A.downset ⊆ 𝔸` or `Disjoint A.downset 𝔸`. -/
theorem IsStableOrderedUnion.analytic_ramsey {U : Ultrafilter FinNat}
    (hU : IsStableOrderedUnion U) {𝔸 : Set FinBlockSeq} (h𝔸 : AnalyticSet 𝔸) :
    ∃ A : FinBlockSeq, A.span ∈ U ∧ (A.downset ⊆ 𝔸 ∨ Disjoint A.downset 𝔸) := by
  have hsing : FinBlockSeq.singletons.span ∈ U := by
    rw [FinBlockSeq.span_singletons]
    exact Filter.univ_mem
  obtain ⟨B, _, hBU, hRam⟩ := hU.exists_le_analytic_ramsey h𝔸 hsing
  exact ⟨B, hBU, hRam⟩

/-- **Converse to Blass's Local Milliken–Taylor Theorem**: if an ordered-union ultrafilter `U`
satisfies the Ramsey dichotomy on all clopen subsets of `FinBlockSeq`, then `U` is stable. -/
theorem isStableOrderedUnion_of_clopen_ramsey {U : Ultrafilter FinNat}
    (hU : IsOrderedUnion U)
    (hRam : ∀ 𝔸 : Set FinBlockSeq, IsClopen 𝔸 →
      ∃ B : FinBlockSeq, B.span ∈ U ∧ (B.downset ⊆ 𝔸 ∨ Disjoint B.downset 𝔸)) :
    IsStableOrderedUnion U := by
  refine ⟨hU, fun A hA ↦ ?_⟩
  let 𝔸 : Set FinBlockSeq := {B : FinBlockSeq | ∀ m ≤ B.maxAt 0, B.blockFinNat 1 ∈ (A m).span}
  have h𝔸_clopen : IsClopen 𝔸 := by
    have hopen : ∀ T : Set FinBlockSeq,
        (∀ B₀ B₁ : FinBlockSeq, B₀ 0 = B₁ 0 → B₀ 1 = B₁ 1 → (B₀ ∈ T ↔ B₁ ∈ T)) → IsOpen T :=
      fun T hinv ↦ isOpen_iff_mem_nhds.mpr fun B₀ hB₀ ↦
        FinBlockSeq.mem_nhds_iff_cylinder.mpr ⟨2, fun B₁ hB₁ ↦ by
          have h0 : B₁ 0 = B₀ 0 := by
            simpa [FinBlockSeq.getElem_take] using FinBlockPrefix.isPrefixOf_iff_forall.mp hB₁ 0
              (by rw [FinBlockSeq.length_take]; omega)
          have h1 : B₁ 1 = B₀ 1 := by
            simpa [FinBlockSeq.getElem_take] using FinBlockPrefix.isPrefixOf_iff_forall.mp hB₁ 1
              (by rw [FinBlockSeq.length_take]; omega)
          exact (hinv B₀ B₁ h0.symm h1.symm).mp hB₀⟩
    have hinv : ∀ B₀ B₁ : FinBlockSeq, B₀ 0 = B₁ 0 → B₀ 1 = B₁ 1 → (B₀ ∈ 𝔸 ↔ B₁ ∈ 𝔸) :=
      fun B₀ B₁ h0 h1 ↦ by
        have hmax : B₀.maxAt 0 = B₁.maxAt 0 := by
          simp [FinBlockSeq.maxAt_def, FinBlockSeq.blockFinNat_def, h0]
        have hblk : B₀.blockFinNat 1 = B₁.blockFinNat 1 := Subtype.ext h1
        simp only [𝔸, Set.mem_ofPred_eq, hmax, hblk]
    exact ⟨isOpen_compl_iff.mp (hopen 𝔸ᶜ fun B₀ B₁ h0 h1 ↦ not_congr (hinv B₀ B₁ h0 h1)),
      hopen 𝔸 hinv⟩
  obtain ⟨B, hBU, hB⟩ := hRam 𝔸 h𝔸_clopen
  have hBsub : B.downset ⊆ 𝔸 := hB.elim id fun hdisj ↦ by
    exfalso
    let M : ℕ := B.maxAt 0
    let S : Set FinNat := ⋂ m ∈ (Finset.Iic M : Finset ℕ), (A m).span
    obtain ⟨D, hDB, _, hDS⟩ := hU.exists_span_mem_le hBU
      ((Filter.biInter_mem (Finset.Iic M).finite_toSet).mpr fun m _ ↦ hA m)
    let D' : FinBlockSeq := D.tailAfter M
    let p : FinBlockPrefix := FinBlockPrefix.singleton (B.blockFinNat 0)
    have hpD' : p.ltSeq D' := fun t ht x hx n y hy ↦ by
      simp only [p, FinBlockPrefix.toList_singleton, List.mem_singleton] at ht; subst ht
      exact (B.le_maxAt hx).trans_lt (D.lt_of_mem_tailAfter M n hy)
    let C : FinBlockSeq := p.append D' hpD'
    have hC0_eq : C 0 = B 0 := by
      have h0 : 0 < p.length := by rw [FinBlockPrefix.length_singleton]; exact Nat.zero_lt_one
      change p.append D' hpD' 0 = B 0
      rw [FinBlockPrefix.append_apply_lt p D' hpD' h0, FinBlockPrefix.getElem_eq_getElem_toList]
      simp [p]
    have hC_succ : ∀ k : ℕ, C.blockFinNat (k + 1) = D'.blockFinNat k := fun k ↦ Subtype.ext (by
      rw [FinBlockSeq.coe_blockFinNat, FinBlockSeq.coe_blockFinNat,
        FinBlockPrefix.append_apply_ge p D' hpD' (by rw [FinBlockPrefix.length_singleton]; omega),
        FinBlockPrefix.length_singleton, Nat.add_sub_cancel])
    have hCB : C ∈ B.downset := FinBlockSeq.mem_downset_iff.mpr
      (FinBlockSeq.le_iff_forall_mem_span.mpr fun k ↦ by
        cases k with
        | zero =>
          have hC0 : C.blockFinNat 0 = B.blockFinNat 0 := Subtype.ext hC0_eq
          exact hC0 ▸ B.blockFinNat_mem_span 0
        | succ j =>
          rw [hC_succ j]
          exact ((D.tailAfter_le M).trans hDB) (D'.blockFinNat_mem_span j))
    have hC𝔸 : C ∈ 𝔸 := fun m hm ↦ by
      have hmax0 : C.maxAt 0 = M := by
        simp [FinBlockSeq.maxAt_def, FinBlockSeq.blockFinNat_def, hC0_eq, M]
      rw [hmax0] at hm; rw [hC_succ 0]
      exact Set.mem_iInter₂.mp (hDS ((D.tailAfter_le M) (D'.blockFinNat_mem_span 0))) m
        (Finset.mem_Iic.mpr hm)
    exact Set.disjoint_left.mp hdisj hCB hC𝔸
  refine ⟨B, hBU, fun n ↦ FinBlockSeq.leStar_iff_eventually_mem_span.mpr ⟨n + 1, fun k hk ↦ ?_⟩⟩
  let C : FinBlockSeq := B.drop (k - 1)
  have hn_le : n ≤ C.maxAt 0 := by
    have hmin : k - 1 ≤ B.minAt (k - 1) := B.le_minAt (k - 1)
    have hminmax : B.minAt (k - 1) ≤ B.maxAt (k - 1) := B.minAt_le_maxAt (k - 1)
    have hC0 : C.maxAt 0 = B.maxAt (k - 1) := by
      simp [FinBlockSeq.maxAt_def, FinBlockSeq.blockFinNat_def, C, FinBlockSeq.drop_apply]
    omega
  have hC1_eq : C.blockFinNat 1 = B.blockFinNat k := Subtype.ext (by
    rw [FinBlockSeq.coe_blockFinNat, FinBlockSeq.coe_blockFinNat]
    change B ((k - 1) + 1) = B k; congr 1; omega)
  exact hC1_eq ▸ hBsub (B.drop_le (k - 1)) n hn_le

/-- **Blass's Local Milliken–Taylor Equivalence**: an ordered-union ultrafilter `U` on
`PaperLib.Order.FinNat` is stable if and only if for every analytic set `𝔸 ⊆ FinBlockSeq`, there
exists `A : FinBlockSeq` with `A.span ∈ U` such that `A.downset ⊆ 𝔸` or
`Disjoint A.downset 𝔸`. -/
theorem isOrderedUnion_isStableOrderedUnion_iff_analytic_ramsey {U : Ultrafilter FinNat}
    (hU : IsOrderedUnion U) :
    IsStableOrderedUnion U ↔
      ∀ 𝔸 : Set FinBlockSeq, AnalyticSet 𝔸 →
        ∃ A : FinBlockSeq, A.span ∈ U ∧ (A.downset ⊆ 𝔸 ∨ Disjoint A.downset 𝔸) :=
  ⟨fun hStab _ h𝔸 ↦ hStab.analytic_ramsey h𝔸,
    fun hRam ↦ isStableOrderedUnion_of_clopen_ramsey hU fun _ hcl ↦
      hRam _ hcl.isClosed.analyticSet⟩

end LocalMillikenTaylor

end PaperLib.Ultrafilter

/-! ### 5. Gowers Game on $\mathrm{FIN}$ and Strategic Ultrafilters -/

namespace PaperLib.Order

section FinGowersGame

/-- Strategy for Player II in the Gowers game `G[A]` on `PaperLib.Order.FinNat`, mapping a finite
list of Player I's moves (`FinBlockSeq`) to Player II's next move in `FinNat`. -/
abbrev FinGowersStratTwo (_A : FinBlockSeq) : Type := List FinBlockSeq → FinNat

/-- Validity predicate for a Player II strategy `α : FinGowersStratTwo A` in the Gowers game
`G[A]`: on any nonempty finite sequence `l` of Player I moves `Y ≤ A`, `α l` belongs to
`(l.getLast hl).span` and strictly follows `α l.dropLast` when `1 < l.length`. -/
@[expose] def IsFinGowersStratTwo (A : FinBlockSeq) (α : FinGowersStratTwo A) : Prop :=
  ∀ (l : List FinBlockSeq) (hl : l ≠ []), (∀ Y ∈ l, Y ≤ A) →
    α l ∈ (l.getLast hl).span ∧ (1 < l.length → FinNat.lt (α l.dropLast) (α l))

lemma isFinGowersStratTwo_def (A : FinBlockSeq) (α : FinGowersStratTwo A) :
    IsFinGowersStratTwo A α =
      (∀ (l : List FinBlockSeq) (hl : l ≠ []), (∀ Y ∈ l, Y ≤ A) →
        α l ∈ (l.getLast hl).span ∧ (1 < l.length → FinNat.lt (α l.dropLast) (α l))) := rfl

@[grind =]
lemma isFinGowersStratTwo_iff {A : FinBlockSeq} {α : FinGowersStratTwo A} :
    IsFinGowersStratTwo A α ↔
      ∀ (l : List FinBlockSeq) (hl : l ≠ []), (∀ Y ∈ l, Y ≤ A) →
        α l ∈ (l.getLast hl).span ∧ (1 < l.length → FinNat.lt (α l.dropLast) (α l)) :=
  Iff.rfl

/-- Outcome `FinBlockSeq` generated when Player II follows a valid strategy `α` in `G[A]`
against Player I's sequence of moves `Y : ℕ → FinBlockSeq` (`∀ k, Y k ≤ A`). -/
@[expose] def finGowersOutcome {A : FinBlockSeq} {α : FinGowersStratTwo A}
    (hα : IsFinGowersStratTwo A α) {Y : ℕ → FinBlockSeq} (hY : ∀ k : ℕ, Y k ≤ A) :
    FinBlockSeq where
  toFun k := (α (List.ofFn fun i : Fin (k + 1) ↦ Y i.1)).1
  isFinBlockSeq' := by
    refine ⟨fun k ↦ (α _).2, fun k x hx y hy ↦ ?_⟩
    let l : List FinBlockSeq := List.ofFn fun i : Fin (k + 2) ↦ Y i.1
    have hl_ne : l ≠ [] := by simp [l]
    have hl_len : 1 < l.length := by simp [l]
    have hl_le : ∀ Z ∈ l, Z ≤ A := by
      intro Z hZ
      obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hZ
      exact hY i.1
    have hdrop : l.dropLast = List.ofFn fun i : Fin (k + 1) ↦ Y i.1 := by
      simp only [l, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc]
      rw [List.dropLast_append_of_ne_nil]
      · simp
      · exact List.cons_ne_nil _ _
    have hlt := (hα l hl_ne hl_le).2 hl_len
    rw [hdrop] at hlt
    exact FinNat.lt_iff_forall.mp hlt x hx y hy

lemma finGowersOutcome_def {A : FinBlockSeq} {α : FinGowersStratTwo A}
    (hα : IsFinGowersStratTwo A α) {Y : ℕ → FinBlockSeq} (hY : ∀ k : ℕ, Y k ≤ A) :
    finGowersOutcome hα hY =
      ⟨fun k ↦ (α (List.ofFn fun i : Fin (k + 1) ↦ Y i.1)).1,
        (finGowersOutcome hα hY).isFinBlockSeq'⟩ := rfl

@[simp, grind =]
lemma finGowersOutcome_apply {A : FinBlockSeq} {α : FinGowersStratTwo A}
    (hα : IsFinGowersStratTwo A α) {Y : ℕ → FinBlockSeq} (hY : ∀ k : ℕ, Y k ≤ A) (k : ℕ) :
    finGowersOutcome hα hY k = (α (List.ofFn fun i : Fin (k + 1) ↦ Y i.1)).1 := rfl

/-- The set `[α]` of all outcome block sequences of a Player II strategy `α` in `G[A]`. -/
@[expose] def finGowersOutcomes (A : FinBlockSeq) (α : FinGowersStratTwo A) : Set FinBlockSeq :=
  {B : FinBlockSeq | ∃ Y : ℕ → FinBlockSeq, (∀ k : ℕ, Y k ≤ A) ∧
    ∀ k : ℕ, B.blockFinNat k = α (List.ofFn fun i : Fin (k + 1) ↦ Y i.1)}

lemma finGowersOutcomes_def (A : FinBlockSeq) (α : FinGowersStratTwo A) :
    finGowersOutcomes A α =
      {B : FinBlockSeq | ∃ Y : ℕ → FinBlockSeq, (∀ k : ℕ, Y k ≤ A) ∧
        ∀ k : ℕ, B.blockFinNat k = α (List.ofFn fun i : Fin (k + 1) ↦ Y i.1)} := rfl

@[grind =]
lemma mem_finGowersOutcomes_iff {A : FinBlockSeq} {α : FinGowersStratTwo A} {B : FinBlockSeq} :
    B ∈ finGowersOutcomes A α ↔
      ∃ Y : ℕ → FinBlockSeq, (∀ k : ℕ, Y k ≤ A) ∧
        ∀ k : ℕ, B.blockFinNat k = α (List.ofFn fun i : Fin (k + 1) ↦ Y i.1) := Iff.rfl

lemma finGowersOutcome_mem_finGowersOutcomes {A : FinBlockSeq} {α : FinGowersStratTwo A}
    (hα : IsFinGowersStratTwo A α) {Y : ℕ → FinBlockSeq} (hY : ∀ k : ℕ, Y k ≤ A) :
    finGowersOutcome hα hY ∈ finGowersOutcomes A α :=
  ⟨Y, hY, fun _ ↦ Subtype.ext rfl⟩

/-- **Closed Dense Tree Lemma** on `FIN`: for every valid Player II strategy `α` in
`G[A]`, there is a Polish-closed subset `F ⊆ finGowersOutcomes A α` which is `≤`-dense below
`A`. -/
theorem exists_isClosed_dense_subset_finGowersOutcomes {A : FinBlockSeq}
    {α : FinGowersStratTwo A} (hα : IsFinGowersStratTwo A α) :
    ∃ F : Set FinBlockSeq, IsClosed F ∧ F ⊆ finGowersOutcomes A α ∧
      ∀ B : FinBlockSeq, B ≤ A → ∃ C : FinBlockSeq, C ≤ B ∧ C ∈ F := by
  classical
  let State (n : ℕ) : Type :=
    { p : Set FinBlockPrefix × (FinBlockPrefix → List FinBlockSeq) //
      ∀ t ∈ p.1, ∃ ht : t.length = n, (p.2 t).length = n ∧ (∀ Z ∈ p.2 t, Z ≤ A) ∧
        ∀ i (hi : i < n), α ((p.2 t).take (i + 1)) = t.blockFinNat i (ht ▸ hi) }
  let step : ∀ n, State n → State (n + 1) := fun n st ↦
    let T_n := st.1.1
    let w_n := st.1.2
    let T_next : Set FinBlockPrefix :=
      { t : FinBlockPrefix |
        ∃ ht : t.length = n + 1, prefixDropLast t ∈ T_n ∧
          ∃ Y : FinBlockSeq, Y ≤ A ∧
            α (w_n (prefixDropLast t) ++ [Y]) = t.blockFinNat n (ht ▸ Nat.lt_succ_self n) }
    let w_next : FinBlockPrefix → List FinBlockSeq := fun t ↦
      if ht : t ∈ T_next then w_n (prefixDropLast t) ++ [ht.2.2.choose] else []
    ⟨(T_next, w_next), fun t ht ↦ by
      have hspec := st.2 (prefixDropLast t) ht.2.1
      have hw_len : (w_n (prefixDropLast t)).length = n := hspec.2.1
      have hY_spec := ht.2.2.choose_spec
      have hw_eq : (T_next, w_next).2 t = w_n (prefixDropLast t) ++ [ht.2.2.choose] :=
        dite_eq_left ht
      refine ⟨ht.1, by rw [hw_eq, List.length_append, List.length_singleton, hw_len],
        fun Z hZ ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hw_eq, List.mem_append, List.mem_singleton] at hZ
        exact hZ.elim (hspec.2.2.1 Z) (· ▸ hY_spec.1)
      · rw [hw_eq]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · rw [List.take_append_of_le_length (by omega), hspec.2.2.2 i hilt]
          exact Subtype.ext (by
            rw [FinBlockPrefix.coe_blockFinNat, FinBlockPrefix.coe_blockFinNat,
              FinBlockPrefix.getElem_eq_getElem_toList, FinBlockPrefix.getElem_eq_getElem_toList]
            exact List.getElem_dropLast _)
        · rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton, hw_len])]
          exact hY_spec.2⟩
  let st : ∀ n : ℕ, State n :=
    Nat.rec ⟨({FinBlockPrefix.empty}, fun _ ↦ []), fun t ht ↦ by
      simp only [Set.mem_singleton_iff] at ht; subst ht
      exact ⟨rfl, rfl, fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩⟩ step
  let T_level : ℕ → Set FinBlockPrefix := fun n ↦ (st n).1.1
  let w : ∀ n : ℕ, FinBlockPrefix → List FinBlockSeq := fun n ↦ (st n).1.2
  have hw_spec : ∀ n t, t ∈ T_level n → ∃ ht : t.length = n, (w n t).length = n ∧
      (∀ Z ∈ w n t, Z ≤ A) ∧
      ∀ i (hi : i < n), α ((w n t).take (i + 1)) = t.blockFinNat i (ht ▸ hi) :=
    fun n t ht ↦ (st n).2 t ht
  have hw_succ : ∀ n t, t ∈ T_level (n + 1) →
      ∃ Y : FinBlockSeq, Y ≤ A ∧ w (n + 1) t = w n (prefixDropLast t) ++ [Y] := fun n t ht ↦ by
    have ht' : t ∈ (step n (st n)).1.1 := ht
    have hw_def : w (n + 1) t =
        if ht_mem : t ∈ (step n (st n)).1.1 then
          w n (prefixDropLast t) ++ [ht_mem.2.2.choose]
        else [] := rfl
    rw [hw_def, dite_eq_left ht']
    exact ⟨ht'.2.2.choose, ht'.2.2.choose_spec.1, rfl⟩
  let F : Set FinBlockSeq := {C : FinBlockSeq | ∀ n : ℕ, C.take n ∈ T_level n}
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro C hCF
    simp only [F, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hCF
    obtain ⟨n, hn⟩ := hCF
    refine FinBlockSeq.mem_nhds_iff_cylinder.mpr ⟨n, fun C' hC' hC'F ↦ hn ?_⟩
    have htake : C'.take n = C.take n := by
      simpa [FinBlockSeq.length_take] using FinBlockPrefix.isPrefixOf_iff.mp hC'
    exact htake ▸ hC'F n
  · intro C hCF
    have hY_ex : ∀ k : ℕ, ∃ Y : FinBlockSeq, Y ≤ A ∧
        w (k + 1) (C.take (k + 1)) = w k (C.take k) ++ [Y] := fun k ↦ by
      obtain ⟨Y, hYA, hweq⟩ := hw_succ k (C.take (k + 1)) (hCF (k + 1))
      rw [prefixDropLast_take_succ] at hweq; exact ⟨Y, hYA, hweq⟩
    choose Y hYA hYeq using hY_ex
    have hw_eq_ofFn : ∀ n : ℕ, w n (C.take n) = List.ofFn fun i : Fin n ↦ Y i.1 := fun n ↦ by
      induction n with
      | zero => exact List.eq_nil_of_length_eq_zero (hw_spec 0 (C.take 0) (hCF 0)).2.1
      | succ k ih =>
        rw [hYeq k, ih, List.ofFn_succ', List.concat_eq_append]
        simp [Fin.val_castSucc, Fin.val_last]
    refine ⟨Y, hYA, fun k ↦ ?_⟩
    have hk_spec := (hw_spec (k + 1) (C.take (k + 1)) (hCF (k + 1))).2.2.2 k (Nat.lt_succ_self k)
    have htake_full : (w (k + 1) (C.take (k + 1))).take (k + 1) = w (k + 1) (C.take (k + 1)) :=
      List.take_of_length_le (hw_spec (k + 1) (C.take (k + 1)) (hCF (k + 1))).2.1.le
    rw [htake_full, hw_eq_ofFn (k + 1)] at hk_spec; rw [hk_spec]
    exact Subtype.ext (by simp [FinBlockPrefix.coe_blockFinNat, FinBlockSeq.coe_blockFinNat])
  · intro B hBA
    let ChainNode (n : ℕ) : Type := { t : FinBlockPrefix // t.length = n ∧ t ∈ T_level n }
    let nextBlk (n : ℕ) (c : ChainNode n) : FinNat := α (w n c.1 ++ [B.tailAfterPrefix c.1])
    have nextBlk_mem : ∀ n (c : ChainNode n),
        nextBlk n c ∈ (B.tailAfterPrefix c.1).span := fun n c ↦ by
      let L : List FinBlockSeq := w n c.1 ++ [B.tailAfterPrefix c.1]
      have hL_ne : L ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hL_le : ∀ Z ∈ L, Z ≤ A := fun Z hZ ↦ by
        rw [List.mem_append, List.mem_singleton] at hZ
        exact hZ.elim ((hw_spec n c.1 c.2.2).2.2.1 Z) (· ▸ (B.tailAfterPrefix_le c.1).trans hBA)
      have hlast : L.getLast hL_ne = B.tailAfterPrefix c.1 := by simp [L]
      exact hlast ▸ (hα L hL_ne hL_le).1
    have nextBlk_lt : ∀ n (c : ChainNode n), ltFinNat c.1 (nextBlk n c) :=
      fun n c ↦ (FinBlockSeq.mem_span_tailAfterPrefix_iff.mp (nextBlk_mem n c)).2
    let nextNode (n : ℕ) (c : ChainNode n) : ChainNode (n + 1) :=
      ⟨prefixSnoc c.1 (nextBlk n c) (nextBlk_lt n c), by rw [length_prefixSnoc, c.2.1], by
        refine ⟨by rw [length_prefixSnoc, c.2.1], by rw [prefixDropLast_prefixSnoc]; exact c.2.2,
          B.tailAfterPrefix c.1, (B.tailAfterPrefix_le c.1).trans hBA, ?_⟩
        rw [prefixDropLast_prefixSnoc]; apply Subtype.ext; rw [FinBlockPrefix.coe_blockFinNat]
        have hget := getElem_prefixSnoc_last c.1 (nextBlk n c) (nextBlk_lt n c)
        simp only [c.2.1] at hget; exact hget.symm⟩
    let seq : ∀ n : ℕ, ChainNode n :=
      Nat.rec ⟨FinBlockPrefix.empty, rfl, by simp [T_level, st]⟩ nextNode
    let bSeq : ℕ → FinNat := fun n ↦ nextBlk n (seq n)
    have hbSeq_lt : ∀ n : ℕ, FinNat.lt (bSeq n) (bSeq (n + 1)) := fun n ↦
      FinNat.lt_iff_forall.mpr fun x hx y hy ↦ by
        have hmem : (bSeq n).1 ∈ (seq (n + 1)).1.toList := by
          change (bSeq n).1 ∈ (prefixSnoc (seq n).1 (bSeq n) (nextBlk_lt n (seq n))).toList
          rw [toList_prefixSnoc, List.mem_append, List.mem_singleton]; exact Or.inr rfl
        exact nextBlk_lt (n + 1) (seq (n + 1)) (bSeq n).1 hmem x hx y hy
    let C : FinBlockSeq :=
      { toFun := fun n ↦ (bSeq n).1
        isFinBlockSeq' := ⟨fun n ↦ (bSeq n).2, fun n _ hx _ hy ↦
          FinNat.lt_iff_forall.mp (hbSeq_lt n) _ hx _ hy⟩ }
    have hCB : C ≤ B := FinBlockSeq.le_iff_forall_mem_span.mpr fun n ↦
      (Subtype.ext rfl : C.blockFinNat n = bSeq n) ▸
        (B.tailAfterPrefix_le (seq n).1) (nextBlk_mem n (seq n))
    have hC_take : ∀ n : ℕ, C.take n = (seq n).1 := fun n ↦ by
      induction n with
      | zero => exact FinBlockSeq.take_zero C
      | succ k ih =>
        rw [← isPrefixOf_prefixSnoc_take (ltFinNat_of_isPrefixOf
          (FinBlockPrefix.take_isPrefixOf C k) (by rw [FinBlockSeq.length_take]))]
        apply FinBlockPrefix.ext
        have hseq_succ : (seq (k + 1)).1 =
            prefixSnoc (seq k).1 (bSeq k) (nextBlk_lt k (seq k)) := rfl
        rw [toList_prefixSnoc, ih, hseq_succ, toList_prefixSnoc]
        exact (congrArg (fun x : FinNat ↦ [x.1])
          (Subtype.ext rfl : C.blockFinNat k = bSeq k)) ▸ rfl
    exact ⟨C, hCB, fun n ↦ (hC_take n) ▸ (seq n).2.2⟩

end FinGowersGame

end PaperLib.Order

namespace PaperLib.Ultrafilter

open PaperLib.Order _root_.Ultrafilter

section StrategicUltrafilters

/-- An ultrafilter `U` on `PaperLib.Order.FinNat` is *strategic* if for every `A : FinBlockSeq`
with `A.span ∈ U` and every valid Player II strategy `α` in the Gowers game `G[A]`, there exists
an outcome `B ∈ finGowersOutcomes A α` such that `B.span ∈ U`. -/
@[expose] def IsStrategic (U : Ultrafilter FinNat) : Prop :=
  ∀ A : FinBlockSeq, A.span ∈ U → ∀ α : FinGowersStratTwo A, IsFinGowersStratTwo A α →
    ∃ B ∈ finGowersOutcomes A α, B.span ∈ U

lemma isStrategic_def (U : Ultrafilter FinNat) :
    IsStrategic U =
      (∀ A : FinBlockSeq, A.span ∈ U → ∀ α : FinGowersStratTwo A, IsFinGowersStratTwo A α →
        ∃ B ∈ finGowersOutcomes A α, B.span ∈ U) := rfl

@[grind =]
lemma isStrategic_iff {U : Ultrafilter FinNat} :
    IsStrategic U ↔
      ∀ A : FinBlockSeq, A.span ∈ U → ∀ α : FinGowersStratTwo A, IsFinGowersStratTwo A α →
        ∃ B ∈ finGowersOutcomes A α, B.span ∈ U := Iff.rfl

/-- **Strategic Theorem for Stable Ordered-Union Ultrafilters**: every stable ordered-union
ultrafilter `U` on `PaperLib.Order.FinNat` is strategic (`PaperLib.Ultrafilter.IsStrategic`). -/
theorem IsStableOrderedUnion.isStrategic {U : Ultrafilter FinNat}
    (hU : IsStableOrderedUnion U) : IsStrategic U := by
  intro A hA α hα
  obtain ⟨F, hF_closed, hF_sub, hF_dense⟩ := exists_isClosed_dense_subset_finGowersOutcomes hα
  obtain ⟨B, hBA, hBU, hRam⟩ := hU.exists_le_analytic_ramsey hF_closed.analyticSet hA
  rcases hRam with hsub | hdisj
  · exact ⟨B, hF_sub (hsub (FinBlockSeq.self_mem_downset B)), hBU⟩
  · exfalso
    obtain ⟨C, hCB, hCF⟩ := hF_dense B hBA
    exact Set.disjoint_left.mp hdisj (FinBlockSeq.mem_downset_iff.mpr hCB) hCF

end StrategicUltrafilters

end PaperLib.Ultrafilter

/-! ### 6. Explicit $\mathrm{ZFC}$ and $\mathrm{CH}$ Witnesses -/

section EllentuckWitnesses

namespace PaperLib.Order.FinBlockSeq

/-- Every principal downset `A.downset` is analytic in the Polish space `FinBlockSeq`. -/
theorem analyticSet_downset (A : FinBlockSeq) : AnalyticSet A.downset :=
  (isClosed_downset A).analyticSet

/-- Explicit separation witness: `singletons` lies in `singletons.downset` (which is analytic)
and outside `evens.downset`, separating `singletons.downset` from `evens.downset`. -/
theorem singletons_mem_downset_and_notMem_evens_downset :
    AnalyticSet singletons.downset ∧ AnalyticSet evens.downset ∧
      singletons ∈ singletons.downset ∧ singletons ∉ evens.downset :=
  ⟨analyticSet_downset singletons, analyticSet_downset evens,
    self_mem_downset singletons, not_singletons_le_evens⟩

/-- Canonical Player II strategy in `G[A]` choosing the first block of Player I's latest move
whose minimum exceeds Player II's previous move. -/
@[expose] def canonicalGowersStratTwo (A : FinBlockSeq) : FinGowersStratTwo A
  | [] => A.blockFinNat 0
  | Y :: l => l.foldl (fun prev Z ↦ (Z.tailAfter prev.max).blockFinNat 0) (Y.blockFinNat 0)

lemma canonicalGowersStratTwo_def (A : FinBlockSeq) :
    canonicalGowersStratTwo A = fun l ↦ match l with
      | [] => A.blockFinNat 0
      | Y :: rest =>
        rest.foldl (fun prev Z ↦ (Z.tailAfter prev.max).blockFinNat 0) (Y.blockFinNat 0) :=
  funext fun l ↦ by cases l <;> rfl

private lemma foldl_canonical_mem_span (l : List FinBlockSeq) (Y : FinBlockSeq) (acc : FinNat)
    (hacc : acc ∈ Y.span) :
    l.foldl (fun prev Z ↦ (Z.tailAfter prev.max).blockFinNat 0) acc ∈
      ((Y :: l).getLast (List.cons_ne_nil Y l)).span := by
  induction l generalizing Y acc with
  | nil => simpa using hacc
  | cons Z rest ih =>
    exact ih Z _ ((Z.tailAfter_le _) ((Z.tailAfter _).blockFinNat_mem_span 0))

private lemma canonicalGowersStratTwo_snoc (A : FinBlockSeq) {l : List FinBlockSeq}
    (hl : l ≠ []) (Z : FinBlockSeq) :
    canonicalGowersStratTwo A (l ++ [Z]) =
      (Z.tailAfter (canonicalGowersStratTwo A l).max).blockFinNat 0 := by
  obtain ⟨Y, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  change (rest ++ [Z]).foldl _ (Y.blockFinNat 0) = _
  rw [List.foldl_concat]
  rfl

/-- `PaperLib.Order.FinBlockSeq.canonicalGowersStratTwo A` is a valid Player II strategy in
`G[A]`. -/
theorem isFinGowersStratTwo_canonicalGowersStratTwo (A : FinBlockSeq) :
    IsFinGowersStratTwo A (canonicalGowersStratTwo A) := by
  intro l hl _
  obtain ⟨Y, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  refine ⟨foldl_canonical_mem_span rest Y _ (Y.blockFinNat_mem_span 0), fun hlen ↦ ?_⟩
  have hrest_ne : rest ≠ [] := List.ne_nil_of_length_pos (by simp at hlen; omega)
  let r' := rest.dropLast
  let Z := rest.getLast hrest_ne
  have hrest_eq : rest = r' ++ [Z] := (List.dropLast_append_getLast hrest_ne).symm
  have hdrop : (Y :: rest).dropLast = Y :: r' := by
    rw [hrest_eq, ← List.cons_append, List.dropLast_append_of_ne_nil]
    · simp
    · exact List.cons_ne_nil _ _
  have hfull : Y :: rest = (Y :: r') ++ [Z] := by rw [hrest_eq]; rfl
  rw [hdrop, hfull, canonicalGowersStratTwo_snoc A (List.cons_ne_nil _ _)]
  exact Z.lt_of_mem_tailAfter _ 0 (FinNat.min_mem _)

/-- Explicit Gowers-game outcome witness: `FinBlockSeq.evens` is an outcome of
`canonicalGowersStratTwo singletons` in `G[singletons]`. -/
theorem evens_mem_finGowersOutcomes_canonicalGowersStratTwo :
    evens ∈ finGowersOutcomes singletons (canonicalGowersStratTwo singletons) := by
  let Y : ℕ → FinBlockSeq := fun k ↦ evens.drop k
  refine ⟨Y, fun k ↦ le_singletons (Y k), fun k ↦ ?_⟩
  induction k with
  | zero =>
    apply Subtype.ext
    have hl0 : (List.ofFn fun i : Fin 1 ↦ Y i.1) = [Y 0] := by simp [List.ofFn_succ]
    rw [hl0]
    rfl
  | succ k ih =>
    let l : List FinBlockSeq := List.ofFn fun i : Fin (k + 2) ↦ Y i.1
    let l₀ : List FinBlockSeq := List.ofFn fun i : Fin (k + 1) ↦ Y i.1
    have hl₀_ne : l₀ ≠ [] := by simp [l₀]
    have hl_eq : l = l₀ ++ [Y (k + 1)] := by
      simp only [l, l₀, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
    change evens.blockFinNat (k + 1) = canonicalGowersStratTwo singletons l
    rw [hl_eq, canonicalGowersStratTwo_snoc singletons hl₀_ne, ← ih]
    have hidx : (Y (k + 1)).tailIndex (evens.blockFinNat k).max = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [FinBlockSeq.tailIndex_le_iff]
      have hmax_ev : (evens.blockFinNat k).max = 2 * k := by
        rw [FinBlockSeq.blockFinNat_def, FinNat.max_mk]
        simp [FinBlockSeq.evens_apply]
      have hmin_ev : (Y (k + 1)).minAt 0 = 2 * (k + 1) := by
        rw [FinBlockSeq.minAt_def, FinBlockSeq.blockFinNat_def, FinNat.min_mk]
        simp [Y, FinBlockSeq.drop_apply, FinBlockSeq.evens_apply]
      omega
    apply Subtype.ext
    rw [FinBlockSeq.coe_blockFinNat, FinBlockSeq.coe_blockFinNat, FinBlockSeq.tailAfter_def,
      hidx, FinBlockSeq.drop_zero]
    simp [Y]

end PaperLib.Order.FinBlockSeq

namespace PaperLib.Ultrafilter

open PaperLib.Order _root_.Ultrafilter

/-- Under `Cardinal.ContinuumHypothesis`, there exists a stable ordered-union ultrafilter `U`
on `PaperLib.Order.FinNat` witnessing strictly finer `finEllentuckTopology U`, Blass's local
Milliken–Taylor analytic Ramsey dichotomy, and `PaperLib.Ultrafilter.IsStrategic U`. -/
theorem exists_isStableOrderedUnion_ellentuck_witness_of_continuumHypothesis
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ U : Ultrafilter FinNat,
      IsStableOrderedUnion U ∧
      finEllentuckTopology U < FinBlockSeq.instTopologicalSpace ∧
      (∀ 𝔸 : Set FinBlockSeq, AnalyticSet 𝔸 →
        ∃ A : FinBlockSeq, A.span ∈ U ∧ (A.downset ⊆ 𝔸 ∨ Disjoint A.downset 𝔸)) ∧
      IsStrategic U := by
  obtain ⟨U, hU⟩ := exists_isStableOrderedUnion_of_continuumHypothesis hCH
  exact ⟨U, hU, finEllentuckTopology_lt_instTopologicalSpace hU.isOrderedUnion,
    fun _ h𝔸 ↦ hU.analytic_ramsey h𝔸, hU.isStrategic⟩

end PaperLib.Ultrafilter

end EllentuckWitnesses
