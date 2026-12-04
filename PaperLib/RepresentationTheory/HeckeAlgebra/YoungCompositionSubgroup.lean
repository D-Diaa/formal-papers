/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Weak Compositions, Bounded Partitions, and Young Subgroups

This module defines weak compositions `WeakComposition n r` (`Λ(n, r)`), integer partitions
`PartitionBounded n r` with at most `n` parts, the canonical bijection between antitone weak
compositions and bounded partitions, consecutive interval partitions `youngBlock`, the associated
Young subgroup `youngSubgroup`, and the parabolic generator set `youngParabolicSet` matching
`TauCeti.permCoxeterSystem r`.
-/

public section

namespace HeckeAlgebra

open CoxeterSystem TauCeti

/-! ### 1. Weak compositions and bounded partitions -/

section CompositionsAndPartitions

/-- Weak compositions of `r` into `n` nonnegative parts: tuples `Fin n → ℕ` summing to `r`. -/
abbrev WeakComposition (n r : ℕ) : Type :=
  {lam : Fin n → ℕ // ∑ i, lam i = r}

/-- Extensionality for weak compositions. -/
@[scoped ext]
theorem WeakComposition.ext {n r : ℕ} {lam mu : WeakComposition n r}
    (h : ∀ i, lam.1 i = mu.1 i) : lam = mu :=
  Subtype.ext (funext h)

/-- Every part of a weak composition of `r` is at most `r`. -/
theorem WeakComposition.apply_le {n r : ℕ} (lam : WeakComposition n r) (i : Fin n) :
    lam.1 i ≤ r :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq lam.2

/-- Scoped `Fintype` instance on weak compositions of `r` into `n` parts. -/
scoped instance instFintypeWeakComposition (n r : ℕ) : Fintype (WeakComposition n r) :=
  Fintype.ofEquiv {f : Fin n → Fin (r + 1) // ∑ i, (f i : ℕ) = r}
    { toFun := fun f ↦ ⟨fun i ↦ (f.1 i : ℕ), f.2⟩
      invFun := fun lam ↦ ⟨fun i ↦ ⟨lam.1 i, Nat.lt_succ_of_le (lam.apply_le i)⟩, lam.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)
      right_inv := fun _ ↦ WeakComposition.ext fun _ ↦ rfl }

/-- Integer partitions of `r` having at most `n` parts. -/
abbrev PartitionBounded (n r : ℕ) : Type :=
  {lam : r.Partition // lam.parts.card ≤ n}

private def tupleToPartitionBounded {n r : ℕ} (lam : Fin n → ℕ) (hsum : ∑ i, lam i = r) :
    PartitionBounded n r :=
  ⟨Nat.Partition.ofSums r (Multiset.ofList (List.ofFn lam))
    (by rw [Multiset.sum_coe, List.sum_ofFn, hsum]), by
    simpa only [Nat.Partition.ofSums_parts] using
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp)⟩

private theorem list_ofFn_getD_eq {n : ℕ} (L : List ℕ) (hL : L.length ≤ n) :
    List.ofFn (fun i : Fin n ↦ L.getD i 0) = L ++ List.replicate (n - L.length) 0 := by
  refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
  simp only [List.getElem_ofFn]
  rcases lt_or_ge k L.length with hk | hk
  · simp [List.getD_eq_getElem?_getD, hk, List.getElem_append_left]
  · simp [List.getD_eq_getElem?_getD, hk, List.getElem_append_right]

private def partitionBoundedToTuple {n r : ℕ} (p : PartitionBounded n r) :
    {lam : Fin n → ℕ // Antitone lam ∧ ∑ i, lam i = r} :=
  let L := p.1.parts.sort (· ≥ ·)
  have hLlen : L.length = p.1.parts.card := Multiset.length_sort _
  have hLsorted : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hanti : Antitone (fun i : Fin n ↦ L.getD i 0) := fun i j hij ↦ by
    by_cases hj : (j : ℕ) < L.length
    · have hi : (i : ℕ) < L.length := lt_of_le_of_lt hij hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj, Option.getD_some]
      rcases eq_or_lt_of_le hij with heq | hlt
      · simp [heq]
      · exact (List.pairwise_iff_getElem.mp hLsorted) i j hi hj hlt
    · have hj' : L.length ≤ (j : ℕ) := not_lt.mp hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj', Option.getD_none,
        Nat.zero_le]
  have hsum : ∑ i : Fin n, L.getD i 0 = r := by
    rw [← List.sum_ofFn, list_ofFn_getD_eq L (hLlen ▸ p.2), List.sum_append,
      List.sum_replicate, smul_zero, add_zero]
    simpa [L, ← Multiset.sum_coe] using p.1.parts_sum
  ⟨fun i ↦ L.getD i 0, hanti, hsum⟩

private theorem filter_ne_zero_getD_of_pairwise :
    ∀ (L : List ℕ), L.Pairwise (· ≥ ·) → ∀ (i : ℕ) (hi : i < L.length),
      (L.filter (· != 0)).getD i 0 = L[i]'hi
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: t, hL, i, hi => by
    rcases eq_or_ne a 0 with rfl | ha
    · have hzero : ∀ x ∈ t, x = 0 := fun x hx ↦
        Nat.eq_zero_of_le_zero ((List.pairwise_cons.mp hL).1 x hx)
      have hfilt : ((0 :: t).filter (· != 0)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · simp [hzero x hx]
      rw [hfilt]
      cases i with
      | zero => rfl
      | succ j => exact (hzero _ (List.getElem_mem _)).symm
    · have hfilt : ((a :: t).filter (· != 0)) = a :: t.filter (· != 0) := by
        simp [ha]
      rw [hfilt]
      cases i with
      | zero => simp
      | succ j =>
        exact filter_ne_zero_getD_of_pairwise t (List.pairwise_cons.mp hL).2 j
          (Nat.lt_of_succ_lt_succ hi)

private theorem sort_filter_ne_zero_of_antitone {n : ℕ} {lam : Fin n → ℕ}
    (hanti : Antitone lam) :
    ((Multiset.ofList (List.ofFn lam)).filter (· ≠ 0)).sort (· ≥ ·) =
      (List.ofFn lam).filter (· != 0) := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (Multiset.pairwise_sort _ _) (List.Pairwise.filter _ ?_) ?_
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    exact hanti (Fin.le_def.mpr hij.le)
  · refine Multiset.coe_eq_coe.mp ?_
    rw [Multiset.sort_eq, Multiset.filter_coe]
    congr 1

private theorem partitionBoundedToTuple_tupleToPartitionBounded {n r : ℕ}
    {lam : Fin n → ℕ} (hanti : Antitone lam) (hsum : ∑ i, lam i = r) :
    (partitionBoundedToTuple (tupleToPartitionBounded lam hsum)).1 = lam := by
  ext i
  change ((tupleToPartitionBounded lam hsum).1.parts.sort (· ≥ ·)).getD i 0 = lam i
  have hparts : (tupleToPartitionBounded lam hsum).1.parts =
      (Multiset.ofList (List.ofFn lam)).filter (· ≠ 0) := rfl
  rw [hparts, sort_filter_ne_zero_of_antitone hanti]
  have hpair : (List.ofFn lam).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_ofFn] at ha hb
    simp only [List.getElem_ofFn]
    exact hanti (Fin.le_def.mpr hab.le)
  simpa using filter_ne_zero_getD_of_pairwise (List.ofFn lam) hpair i (by simp)

/-- Canonical bijection between antitone `n`-tuples summing to `r` and `PartitionBounded n r`. -/
noncomputable def antitoneTupleEquivPartitionBounded (n r : ℕ) :
    {lam : Fin n → ℕ // Antitone lam ∧ ∑ i, lam i = r} ≃ PartitionBounded n r where
  toFun lam := tupleToPartitionBounded lam.1 lam.2.2
  invFun p := partitionBoundedToTuple p
  left_inv lam := Subtype.ext (partitionBoundedToTuple_tupleToPartitionBounded lam.2.1 lam.2.2)
  right_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    change (Multiset.ofList (List.ofFn fun i : Fin n ↦
      (p.1.parts.sort (· ≥ ·)).getD i 0)).filter (· ≠ 0) = p.1.parts
    set L := p.1.parts.sort (· ≥ ·)
    have hLlen : L.length ≤ n := (Multiset.length_sort (fun a b : ℕ ↦ a ≥ b)).symm ▸ p.2
    rw [list_ofFn_getD_eq L hLlen, ← Multiset.coe_add, Multiset.filter_add]
    have hrep : (Multiset.ofList (List.replicate (n - L.length) 0)).filter (· ≠ 0) = 0 := by
      simp
    have hL : (Multiset.ofList L).filter (· ≠ 0) = Multiset.ofList L :=
      Multiset.filter_eq_self.mpr fun x hx ↦
        Nat.ne_of_gt (p.1.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx))
    rw [hrep, add_zero, hL, Multiset.sort_eq]

/-- Canonical bijection between antitone weak compositions in `WeakComposition n r` and
`PartitionBounded n r`. -/
noncomputable def antitoneWeakCompositionEquivPartitionBounded (n r : ℕ) :
    {lam : WeakComposition n r // Antitone lam.1} ≃ PartitionBounded n r where
  toFun lam := tupleToPartitionBounded lam.1.1 lam.1.2
  invFun p :=
    let t := partitionBoundedToTuple p
    ⟨⟨t.1, t.2.2⟩, t.2.1⟩
  left_inv lam := by
    have h := (antitoneTupleEquivPartitionBounded n r).left_inv ⟨lam.1.1, lam.2, lam.1.2⟩
    exact Subtype.ext (WeakComposition.ext fun i ↦ congrFun (congrArg Subtype.val h) i)
  right_inv p := (antitoneTupleEquivPartitionBounded n r).right_inv p

@[simp]
theorem antitoneWeakCompositionEquivPartitionBounded_apply_parts (n r : ℕ)
    (lam : {lam : WeakComposition n r // Antitone lam.1}) :
    (antitoneWeakCompositionEquivPartitionBounded n r lam).1.parts =
      (Multiset.ofList (List.ofFn lam.1.1)).filter (· ≠ 0) := by
  unfold antitoneWeakCompositionEquivPartitionBounded tupleToPartitionBounded
  rfl

@[simp]
theorem antitoneWeakCompositionEquivPartitionBounded_symm_apply (n r : ℕ)
    (p : PartitionBounded n r) (i : Fin n) :
    ((antitoneWeakCompositionEquivPartitionBounded n r).symm p).1.1 i =
      (p.1.parts.sort (· ≥ ·)).getD i 0 := by
  unfold antitoneWeakCompositionEquivPartitionBounded partitionBoundedToTuple
  rfl

end CompositionsAndPartitions

/-! ### 2. Interval partitions, Young subgroups, and parabolic generator sets -/

section YoungSubgroups

/-- Prefix partial sum `∑_{j < k} lam j` of a weak composition `lam : WeakComposition n r`. -/
def youngPartialSum {n r : ℕ} (lam : WeakComposition n r) (k : ℕ) : ℕ :=
  ∑ i : Fin n, if (i : ℕ) < k then lam.1 i else 0

@[simp]
theorem youngPartialSum_zero {n r : ℕ} (lam : WeakComposition n r) :
    youngPartialSum lam 0 = 0 := by
  simp [youngPartialSum]

theorem youngPartialSum_succ {n r : ℕ} (lam : WeakComposition n r) (k : ℕ) :
    youngPartialSum lam (k + 1) =
      youngPartialSum lam k + if hk : k < n then lam.1 ⟨k, hk⟩ else 0 := by
  by_cases hk : k < n
  · rw [dite_eq_left hk, youngPartialSum, youngPartialSum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨k, hk⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨k, hk⟩)]
    simp only [Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl, zero_add]
    rw [add_comm (lam.1 ⟨k, hk⟩)]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : (i : ℕ) ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    simp only [Nat.lt_succ_iff, Nat.le_iff_lt_or_eq, hne, or_false]
  · rw [dite_eq_right hk, add_zero, youngPartialSum, youngPartialSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : (i : ℕ) ≠ k := fun h ↦ hk (h ▸ i.2)
    simp only [Nat.lt_succ_iff, Nat.le_iff_lt_or_eq, hne, or_false]

theorem monotone_youngPartialSum {n r : ℕ} (lam : WeakComposition n r) :
    Monotone (youngPartialSum lam) :=
  monotone_nat_of_le_succ fun k ↦ (youngPartialSum_succ lam k).symm ▸ Nat.le_add_right _ _

theorem youngPartialSum_of_le {n r : ℕ} (lam : WeakComposition n r) {k : ℕ} (hk : n ≤ k) :
    youngPartialSum lam k = r := by
  rw [youngPartialSum]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans lam.2
  exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le i.2 hk) h

private theorem sum_castLE_eq_youngPartialSum {n r : ℕ} (lam : WeakComposition n r) (i : Fin n) :
    (∑ k : Fin i, lam.1 (Fin.castLE i.2.le k)) = youngPartialSum lam i := by
  rw [youngPartialSum]
  have hfilt : (Finset.univ : Finset (Fin n)).filter (fun k : Fin n ↦ (k : ℕ) < i) =
      (Finset.univ : Finset (Fin i)).image (Fin.castLE i.2.le) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hk ↦ ⟨⟨k, hk⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_image]
  exact fun _ _ _ _ hab ↦ Fin.ext (Fin.ext_iff.mp (Fin.castLE_inj.mp hab))

/-- Consecutive-block enumeration `(Σ i : Fin n, Fin (lam i)) ≃ Fin r`. -/
noncomputable def youngBlocksEquiv {n r : ℕ} (lam : WeakComposition n r) :
    (Σ i : Fin n, Fin (lam.1 i)) ≃ Fin r :=
  finSigmaFinEquiv.trans (finCongr lam.2)

theorem youngBlocksEquiv_apply_val {n r : ℕ} (lam : WeakComposition n r)
    (i : Fin n) (j : Fin (lam.1 i)) :
    (youngBlocksEquiv lam ⟨i, j⟩ : ℕ) = youngPartialSum lam i + j := by
  rw [youngBlocksEquiv, Equiv.trans_apply]
  change (finSigmaFinEquiv ⟨i, j⟩ : ℕ) = youngPartialSum lam i + j
  rw [finSigmaFinEquiv_apply, sum_castLE_eq_youngPartialSum]

/-- The block index `i : Fin n` containing `x : Fin r` in the interval partition of `lam`. -/
noncomputable def youngBlock {n r : ℕ} (lam : WeakComposition n r) (x : Fin r) : Fin n :=
  ((youngBlocksEquiv lam).symm x).1

@[simp]
theorem youngBlock_youngBlocksEquiv {n r : ℕ} (lam : WeakComposition n r)
    (p : Σ i : Fin n, Fin (lam.1 i)) :
    youngBlock lam (youngBlocksEquiv lam p) = p.1 := by
  simp [youngBlock]

/-- Equivalence between `Fin (lam i)` and the fiber `{x : Fin r // youngBlock lam x = i}`. -/
noncomputable def youngBlockEquiv {n r : ℕ} (lam : WeakComposition n r) (i : Fin n) :
    Fin (lam.1 i) ≃ {x : Fin r // youngBlock lam x = i} where
  toFun j := ⟨youngBlocksEquiv lam ⟨i, j⟩, youngBlock_youngBlocksEquiv lam ⟨i, j⟩⟩
  invFun x := ⟨((youngBlocksEquiv lam).symm x.1).2, by
    have h : lam.1 ((youngBlocksEquiv lam).symm x.1).1 = lam.1 i := congrArg lam.1 x.2
    exact h ▸ ((youngBlocksEquiv lam).symm x.1).2.2⟩
  left_inv j :=
    Fin.ext (congrArg (fun p : Σ a : Fin n, Fin (lam.1 a) ↦ (p.2 : ℕ))
      ((youngBlocksEquiv lam).left_inv ⟨i, j⟩))
  right_inv x := by
    rcases x with ⟨x, hx⟩
    obtain ⟨⟨k, j⟩, rfl⟩ := (youngBlocksEquiv lam).surjective x
    simp only [youngBlock_youngBlocksEquiv] at hx
    subst k
    refine Subtype.ext (congrArg (youngBlocksEquiv lam) (Sigma.ext rfl ?_))
    have hval : ((youngBlocksEquiv lam).symm (youngBlocksEquiv lam ⟨_, j⟩)).2.1 = (j : ℕ) :=
      congrArg (fun p : Σ a : Fin n, Fin (lam.1 a) ↦ (p.2 : ℕ))
        ((youngBlocksEquiv lam).left_inv ⟨_, j⟩)
    rw [heq_iff_eq]
    exact Fin.ext hval

@[simp]
theorem youngBlockEquiv_apply {n r : ℕ} (lam : WeakComposition n r) (i : Fin n)
    (j : Fin (lam.1 i)) :
    (youngBlockEquiv lam i j : Fin r) = youngBlocksEquiv lam ⟨i, j⟩ := by
  unfold youngBlockEquiv
  rfl

/-- Characterization of `youngBlock lam x = i` by the half-open interval
`[youngPartialSum lam i, youngPartialSum lam (i + 1))`. -/
theorem youngBlock_eq_iff {n r : ℕ} (lam : WeakComposition n r) (x : Fin r) (i : Fin n) :
    youngBlock lam x = i ↔
      youngPartialSum lam i ≤ (x : ℕ) ∧ (x : ℕ) < youngPartialSum lam (i + 1) := by
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := (youngBlockEquiv lam i).surjective ⟨x, hx⟩
    have hval : (x : ℕ) = youngPartialSum lam i + j := by
      have h1 : x = youngBlocksEquiv lam ⟨i, j⟩ := by simpa using Subtype.ext_iff.mp hj.symm
      rw [h1, youngBlocksEquiv_apply_val]
    rw [hval, youngPartialSum_succ, dite_eq_left i.2]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 _⟩
  · rintro ⟨hle, hlt⟩
    obtain ⟨⟨k, j⟩, hk⟩ := (youngBlocksEquiv lam).surjective x
    have hval : (x : ℕ) = youngPartialSum lam k + j := by
      rw [← hk, youngBlocksEquiv_apply_val]
    have hkj : (x : ℕ) < youngPartialSum lam (k + 1) := by
      rw [hval, youngPartialSum_succ, dite_eq_left k.2]
      exact Nat.add_lt_add_left j.2 _
    have hik : i = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hik | hki
      · have hle' := monotone_youngPartialSum lam (show (i : ℕ) + 1 ≤ k from hik)
        omega
      · have hle' := monotone_youngPartialSum lam (show (k : ℕ) + 1 ≤ i from hki)
        omega
    rw [← hk, youngBlock_youngBlocksEquiv, hik]

/-- The consecutive-block map `youngBlock lam : Fin r → Fin n` is monotone. -/
theorem monotone_youngBlock {n r : ℕ} (lam : WeakComposition n r) :
    Monotone (youngBlock lam) := by
  intro x y hxy
  obtain ⟨hxl, _⟩ := (youngBlock_eq_iff lam x (youngBlock lam x)).mp rfl
  obtain ⟨_, hyu⟩ := (youngBlock_eq_iff lam y (youngBlock lam y)).mp rfl
  by_contra hlt
  have hsum := monotone_youngPartialSum lam
    (show (youngBlock lam y : ℕ) + 1 ≤ youngBlock lam x from not_le.mp hlt)
  have hxy' : (x : ℕ) ≤ y := hxy
  omega

/-- The Young subgroup `S_lam ≤ Equiv.Perm (Fin r)` stabilizing the interval partition
`R_i^lam = {x | youngBlock lam x = i}`. -/
noncomputable def youngSubgroup {n r : ℕ} (lam : WeakComposition n r) :
    Subgroup (Equiv.Perm (Fin r)) :=
  (MulAction.stabilizer (Equiv.Perm (Fin r))ᵈᵐᵃ (youngBlock lam)).unop

@[simp]
theorem mem_youngSubgroup_iff {n r : ℕ} (lam : WeakComposition n r) (σ : Equiv.Perm (Fin r)) :
    σ ∈ youngSubgroup lam ↔ youngBlock lam ∘ σ = youngBlock lam := by
  unfold youngSubgroup
  exact DomMulAct.mem_stabilizer_iff

theorem mem_youngSubgroup_iff_forall {n r : ℕ} (lam : WeakComposition n r)
    (σ : Equiv.Perm (Fin r)) :
    σ ∈ youngSubgroup lam ↔ ∀ x : Fin r, youngBlock lam (σ x) = youngBlock lam x := by
  rw [mem_youngSubgroup_iff, funext_iff]
  rfl

private noncomputable def youngSubgroupStabilizerMulEquiv {n r : ℕ} (lam : WeakComposition n r) :
    youngSubgroup lam ≃*
      (MulAction.stabilizer (Equiv.Perm (Fin r))ᵈᵐᵃ (youngBlock lam))ᵐᵒᵖ where
  toFun σ := MulOpposite.op ⟨DomMulAct.mk σ, σ.prop⟩
  invFun σ := ⟨DomMulAct.mk.symm σ.unop, σ.unop.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Product decomposition `youngSubgroup lam ≃* ∀ i : Fin n, Equiv.Perm (Fin (lam i))`. -/
noncomputable def youngSubgroupMulEquiv {n r : ℕ} (lam : WeakComposition n r) :
    youngSubgroup lam ≃* (∀ i : Fin n, Equiv.Perm (Fin (lam.1 i))) :=
  (youngSubgroupStabilizerMulEquiv lam).trans <|
    (DomMulAct.stabilizerMulEquiv (youngBlock lam)).trans <|
      MulEquiv.piCongrRight fun i ↦ (youngBlockEquiv lam i).symm.permCongrHom

/-- The cardinality of `youngSubgroup lam` is `∏ i : Fin n, (lam i)!`. -/
theorem card_youngSubgroup {n r : ℕ} (lam : WeakComposition n r) :
    Nat.card (youngSubgroup lam) = ∏ i : Fin n, (lam.1 i).factorial := by
  rw [Nat.card_congr (youngSubgroupMulEquiv lam).toEquiv, Nat.card_pi]
  simp only [Nat.card_perm, Nat.card_fin]

/-- The parabolic index set `J_lam ⊆ Fin (r - 1)` of adjacent transpositions lying in
`youngSubgroup lam`. -/
def youngParabolicSet {n r : ℕ} (lam : WeakComposition n r) : Set (Fin (r - 1)) :=
  {k : Fin (r - 1) |
    youngBlock lam (BraidGroup.strand k) = youngBlock lam (BraidGroup.strandSucc k)}

@[simp]
theorem mem_youngParabolicSet_iff {n r : ℕ} (lam : WeakComposition n r) (k : Fin (r - 1)) :
    k ∈ youngParabolicSet lam ↔
      youngBlock lam (BraidGroup.strand k) = youngBlock lam (BraidGroup.strandSucc k) := by
  unfold youngParabolicSet
  rfl

theorem mem_youngParabolicSet_iff_simple_mem {n r : ℕ} (lam : WeakComposition n r)
    (k : Fin (r - 1)) :
    k ∈ youngParabolicSet lam ↔ (permCoxeterSystem r).simple k ∈ youngSubgroup lam := by
  rw [mem_youngParabolicSet_iff, mem_youngSubgroup_iff_forall, permCoxeterSystem_simple,
    BraidGroup.transposition_eq_swap]
  constructor
  · intro hk x
    by_cases hx1 : x = BraidGroup.strand k
    · subst hx1; simp [hk]
    · by_cases hx2 : x = BraidGroup.strandSucc k
      · subst hx2; simp [hk]
      · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  · intro h
    symm
    simpa using h (BraidGroup.strand k)

/-- Under `permCoxeterSystem r`, the standard parabolic subgroup generated by
`youngParabolicSet lam` equals `youngSubgroup lam`. -/
theorem parabolic_youngParabolicSet_eq {n r : ℕ} (lam : WeakComposition n r) :
    (permCoxeterSystem r).parabolic (youngParabolicSet lam) = youngSubgroup lam := by
  refine le_antisymm ?_ ?_
  · exact (permCoxeterSystem r).parabolic_le_iff.mpr fun k hk ↦
      (mem_youngParabolicSet_iff_simple_mem lam k).mp hk
  · intro σ hσ
    obtain ⟨m, hm⟩ : ∃ m, (permCoxeterSystem r).length σ = m := ⟨_, rfl⟩
    induction m using Nat.strong_induction_on generalizing σ with
    | ind m ih =>
      by_cases h1 : σ = 1
      · subst h1; exact one_mem _
      · obtain ⟨k, hk⟩ := (permCoxeterSystem r).exists_rightDescent_of_ne_one h1
        have hdesc : σ (BraidGroup.strandSucc k) < σ (BraidGroup.strand k) :=
          isRightDescent_permCoxeterSystem_iff.mp hk
        have hmono1 := monotone_youngBlock lam hdesc.le
        rw [(mem_youngSubgroup_iff_forall lam σ).mp hσ,
          (mem_youngSubgroup_iff_forall lam σ).mp hσ] at hmono1
        have hmono2 := monotone_youngBlock lam (Fin.le_def.mpr (by simp :
          (BraidGroup.strand k : ℕ) ≤ BraidGroup.strandSucc k))
        have hkJ : k ∈ youngParabolicSet lam :=
          (mem_youngParabolicSet_iff lam k).mpr (le_antisymm hmono2 hmono1)
        have hlen : (permCoxeterSystem r).length (σ * (permCoxeterSystem r).simple k) < m := by
          have hlt := (permCoxeterSystem r).isRightDescent_iff.mp hk
          omega
        have hih := ih _ hlen
          (mul_mem hσ ((mem_youngParabolicSet_iff_simple_mem lam k).mp hkJ)) rfl
        have hmul : σ * (permCoxeterSystem r).simple k * (permCoxeterSystem r).simple k = σ := by
          rw [mul_assoc, (permCoxeterSystem r).simple_mul_simple_self, mul_one]
        exact hmul ▸ mul_mem hih ((permCoxeterSystem r).simple_mem_parabolic hkJ)

end YoungSubgroups

end HeckeAlgebra
