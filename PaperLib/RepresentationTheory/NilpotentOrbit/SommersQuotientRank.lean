/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.DegreeSeesaw

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sommers–Hesselink Quotient Ranks and Quotient-Module Equivalences

Exact $\mathbb{F}_2$-ranks of the Sommers quotients $\mathcal{A}(\mathcal{O}) / K(\mathcal{O})$
and Hesselink quotients $\mathcal{A}(\mathcal{O}) / \mathcal{A}_P$ in types $C_n$ and $B_n$,
following the Lusztig–Sommers–Hesselink theory of component groups of nilpotent orbits.
Includes explicit $\mathbb{F}_2$-linear quotient-module equivalences
$\mathcal{A}(\mathcal{O}) / K(\mathcal{O}) \simeq (\mathcal{A}(\mathcal{O}) / \mathcal{A}_P)
\times (\mathcal{A}({}^S\mathcal{O}) / \mathcal{A}_{{}^L P})$, intermediate ranks
$\mathcal{A}_P / K(\mathcal{O})$, and explicit examples illustrating classical nilpotent orbit
predicates.
-/

public section

namespace Nat.Partition

/-! ### Shared List, Interval, and Linear-Algebra Helpers -/

private lemma getD_eq_getElem_r {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_eq_zero_of_le_r {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private lemma getD_sort_anti_r {n : ℕ} (μ : n.Partition) {i j : ℕ} (hij : i ≤ j) :
    (μ.parts.sort (· ≥ ·)).getD j 0 ≤ (μ.parts.sort (· ≥ ·)).getD i 0 := by
  by_cases hj : j < (μ.parts.sort (· ≥ ·)).length
  · rw [getD_eq_getElem_r (lt_of_le_of_lt hij hj), getD_eq_getElem_r hj]
    exact (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl) fun hlt ↦
      (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort μ.parts (· ≥ ·)))
        i j (lt_of_le_of_lt hij hj) hj hlt
  · rw [getD_eq_zero_of_le_r (not_lt.mp hj)]; exact Nat.zero_le _

private lemma mem_parts_of_getD_pos_r {n : ℕ} (μ : n.Partition) {i : ℕ}
    (h : 0 < (μ.parts.sort (· ≥ ·)).getD i 0) : (μ.parts.sort (· ≥ ·)).getD i 0 ∈ μ.parts := by
  have hi : i < (μ.parts.sort (· ≥ ·)).length := by_contra fun hge ↦ by
    rw [getD_eq_zero_of_le_r (not_lt.mp hge)] at h; omega
  rw [getD_eq_getElem_r hi]; exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by revert z; decide

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  have h1 : x + (x + y) = (x + x) + y := by ring
  rwa [h, add_zero, zmod2_add_self, zero_add] at h1

private lemma finrank_quot_of_ker_surj {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    {K : Submodule (ZMod 2) V} (f : V →ₗ[ZMod 2] W) (hker : LinearMap.ker f = K)
    (hsurj : Function.Surjective f) :
    Module.finrank (ZMod 2) (V ⧸ K) = Module.finrank (ZMod 2) W := by
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have := Submodule.finrank_quotient_add_finrank K
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker] at hrn; omega

private lemma finset_card_filter_eq_length_filter_sort_r (S : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    (S.filter P).card = ((S.sort (· ≤ ·)).filter (fun x ↦ decide (P x))).length := by
  rw [← List.toFinset_card_of_nodup ((S.sort_nodup (· ≤ ·)).filter _)]; congr 1; ext x; simp

private lemma sort_pairwise_lt_r (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ lt_of_le_of_ne
    ((List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·))) i j hi hj hij)
    (fun heq ↦ (List.pairwise_iff_getElem.mp (S.sort_nodup (· ≤ ·))) i j hi hj hij heq)

private lemma list_prefix_lt_iff_r {xs : List ℕ} (hxs : xs.Pairwise (· < ·)) (v : ℕ)
    {i : ℕ} (hi : i < xs.length) :
    xs[i] < v ↔ i < (xs.filter (fun x ↦ decide (x < v))).length := by
  have hp := List.pairwise_iff_getElem.mp hxs
  refine ⟨fun hiv ↦ ?_, fun him ↦ by_contra fun hiv ↦ ?_⟩
  · have hfilt : (xs.take (i + 1)).filter (fun x ↦ decide (x < v)) = xs.take (i + 1) := by
      rw [List.filter_eq_self]; intro y hy; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have hji : j ≤ i := by have := List.length_take_le (i + 1) xs; simp at hj; omega
      simp only [List.getElem_take, decide_eq_true_eq]
      exact (eq_or_lt_of_le hji).elim (· ▸ hiv)
        (fun hlt ↦ lt_trans (hp j i (lt_trans hlt hi) hi hlt) hiv)
    have := ((List.take_sublist (i + 1) xs).filter (fun x ↦ decide (x < v))).length_le
    rw [hfilt, List.length_take] at this; omega
  · have hdrop : (xs.drop i).filter (fun x ↦ decide (x < v)) = [] := by
      rw [List.filter_eq_nil_iff]; intro y hy; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hy
      simp only [List.getElem_drop, decide_eq_true_eq]
      rcases eq_or_ne t 0 with rfl | hne
      · simpa using hiv
      · have := hp i (i + t) hi (by simp at ht; omega) (by omega); omega
    have hle := le_trans (List.length_filter_le (fun x ↦ decide (x < v)) (xs.take i))
      (List.length_take_le i xs)
    have hsub : (xs.filter (fun x ↦ decide (x < v))).length =
        ((xs.take i).filter (fun x ↦ decide (x < v))).length := by
      conv_lhs => rw [← List.take_append_drop i xs]
      rw [List.filter_append, hdrop, List.append_nil]
    omega

private lemma interval_unique_of_pairwise_lt {xs : List ℕ} (hxs : xs.Pairwise (· < ·))
    {a : ℕ} (ha : 0 < a) (ha_notin : a ∉ xs) :
    let m := xs.length - (xs.filter (fun x ↦ decide (a < x))).length
    let inInt : ℕ → Prop := fun k ↦
      if k < xs.length then (if k = 0 then 0 else xs.getD (k - 1) 0) < a ∧
        a < (if k + 1 = 0 then 0 else xs.getD (k + 1 - 1) 0)
      else (if xs.length = 0 then 0 else xs.getD (xs.length - 1) 0) < a
    m < xs.length + 1 ∧ inInt m ∧ ∀ m' < xs.length + 1, inInt m' → m' = m := by
  have hlt_cnt : (xs.filter (fun x ↦ decide (x < a))).length +
      (xs.filter (fun x ↦ decide (a < x))).length = xs.length := by
    have h1 : xs.filter (fun x ↦ decide (x < a)) = xs.filter (fun x ↦ !decide (a < x)) :=
      List.filter_congr fun x hx ↦ by
        have : x ≠ a := fun hxa ↦ ha_notin (hxa ▸ hx)
        by_cases hlt : a < x <;> simp [hlt, show x < a ↔ ¬ a < x by omega]
    rw [h1]; clear h1 hxs ha_notin
    induction xs with
    | nil => simp
    | cons b t ih => simp only [List.filter_cons]; cases decide (a < b) <;> simp <;> omega
  set m := xs.length - (xs.filter (fun x ↦ decide (a < x))).length
  have hprefix : ∀ (i : ℕ) (hi : i < xs.length), xs[i] < a ↔ i < m := fun i hi ↦ by
    rw [show m = (xs.filter (fun x ↦ decide (x < a))).length by omega]
    exact list_prefix_lt_iff_r hxs a hi
  have hlo : ∀ k, k ≤ xs.length → ((if k = 0 then 0 else xs.getD (k - 1) 0) < a ↔ k ≤ m) :=
    fun k hk ↦ by
      by_cases hk0 : k = 0
      · simp [hk0, ha]
      · rw [ite_eq_right hk0, getD_eq_getElem_r (by omega), hprefix (k - 1) (by omega)]; omega
  refine ⟨by omega, ?_, fun m' hm' hin' ↦ ?_⟩
  · dsimp only; by_cases hm : m < xs.length
    · rw [ite_eq_left hm]; refine ⟨(hlo m (by omega)).mpr le_rfl, ?_⟩
      rw [ite_eq_right (by omega : m + 1 ≠ 0), add_tsub_cancel_right, getD_eq_getElem_r hm]
      have := mt (hprefix m hm).mp (by omega)
      have : xs[m] ≠ a := fun heq ↦ ha_notin (heq ▸ List.getElem_mem hm); omega
    · rw [ite_eq_right hm]; exact (hlo xs.length le_rfl).mpr (by omega)
  · dsimp only at hin'; by_cases hm'_lt : m' < xs.length
    · rw [ite_eq_left hm'_lt] at hin'; have hle := (hlo m' (by omega)).mp hin'.1
      have h2 := hin'.2
      rw [ite_eq_right (by omega : m' + 1 ≠ 0), add_tsub_cancel_right,
        getD_eq_getElem_r hm'_lt] at h2
      by_contra hne; have := (hprefix m' hm'_lt).mpr (by omega); omega
    · rw [ite_eq_right hm'_lt] at hin'; have := (hlo xs.length le_rfl).mp hin'; omega

private lemma sum_balance_eq_zero {α : Type*} [Fintype α] [DecidableEq α] (a0 : α)
    (g : α → ZMod 2) (hg0 : g a0 = 0) :
    ∑ i : α, (if i = a0 then ∑ j : α, g j else g i) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0), ite_eq_left rfl,
    Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1,
    ← Finset.add_sum_erase _ g (Finset.mem_univ a0), hg0, zero_add, zmod2_add_self]

private lemma sum_Icc_pairs (g : ℕ → ZMod 2) (s r : ℕ) :
    (∑ p ∈ Finset.Icc (s + 1) (s + 2 * r), g p) =
      ∑ j : Fin r, (g (s + 2 * j.1 + 2) + g (s + 2 * j.1 + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : Finset.Icc (s + 1) (s + 2 * (r + 1)) =
        insert (s + 2 * r + 2) (insert (s + 2 * r + 1) (Finset.Icc (s + 1) (s + 2 * r))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; ring

private lemma sum_oddSet_eq_sum_Icc {α : Type*} [Fintype α] (val : α → ℕ)
    (hval : Function.Injective val) (OddSet : Finset ℕ) (f : α → ZMod 2)
    (a b : ℕ) (idx : ℕ → ℕ) (delta : ℕ → ZMod 2)
    (hmem : ∀ k, a ≤ k → k ≤ b → ∃ x : α, val x = idx k ∧ idx k ∈ OddSet ∧ delta k = f x)
    (hmono : ∀ {k₁ k₂}, a ≤ k₁ → k₁ < k₂ → k₂ ≤ b → idx k₁ < idx k₂)
    (hsurj : ∀ x : α, val x ∈ OddSet → ∃ k, a ≤ k ∧ k ≤ b ∧ idx k = val x) :
    (∑ x : α, if val x ∈ OddSet then f x else 0) = ∑ k ∈ Finset.Icc a b, delta k := by
  classical
  rw [(Finset.sum_filter (s := Finset.univ) (p := fun x : α ↦ val x ∈ OddSet) (f := f)).symm]
  symm; refine Finset.sum_bij (fun k hk ↦
    Classical.choose (hmem k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2))
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Classical.choose_spec (hmem k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)).1.symm ▸
        (Classical.choose_spec (hmem k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)).2.1⟩)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have h1 := Finset.mem_Icc.mp hk₁; have h2 := Finset.mem_Icc.mp hk₂
      have hidx : idx k₁ = idx k₂ := (Classical.choose_spec (hmem k₁ h1.1 h1.2)).1.symm.trans
        ((congrArg val heq).trans (Classical.choose_spec (hmem k₂ h2.1 h2.2)).1)
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hmono h1.1 hlt h2.2; omega
      · have := hmono h2.1 hlt h1.2; omega)
    (fun x hx ↦ by
      obtain ⟨k, ha, hb, hk⟩ := hsurj x (Finset.mem_filter.mp hx).2
      exact ⟨k, Finset.mem_Icc.mpr ⟨ha, hb⟩,
        hval ((Classical.choose_spec (hmem k ha hb)).1.trans hk)⟩)
    (fun k hk ↦ (Classical.choose_spec
      (hmem k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)).2.2)

private lemma sommers_redundant_eq_zero {α : Type*} [Fintype α] (val : α → ℕ)
    (f : α → ZMod 2) (OddSet EvenSet : Finset ℕ) (inInt : ℕ → ℕ → Prop)
    [∀ m a, Decidable (inInt m a)] {L r mStar : ℕ} (mIdx : Fin r → ℕ)
    (d : ℕ → ZMod 2) (dStar : ZMod 2)
    (hdisj : ∀ x ∈ OddSet, x ∉ EvenSet) (hcov : ∀ i : α, val i ∈ OddSet ∨ val i ∈ EvenSet)
    (hmStar_lt : mStar < L + 1) (hmStar_odd : Odd mStar)
    (hmIdx_lt : ∀ j : Fin r, mIdx j < L + 1) (hmIdx_odd : ∀ j : Fin r, Odd (mIdx j))
    (hmIdx_ne : ∀ j : Fin r, mIdx j ≠ mStar) (hmIdx_inj : Function.Injective mIdx)
    (hcover : ∀ m < L + 1, Odd m → m ≠ mStar → ∃ j : Fin r, mIdx j = m)
    (huniq : ∀ a ∈ EvenSet, ∃ m0 < L + 1, inInt m0 a ∧ ∀ m' < L + 1, inInt m' a → m' = m0)
    (heven_zero : ∀ i : α, val i ∈ EvenSet → ∀ m < L + 1, Even m → inInt m (val i) → f i = 0)
    (hodd_sum : (∑ i : α, if val i ∈ OddSet then f i else 0) =
      dStar + ∑ j : Fin r, (d (mIdx j + 1) + d (mIdx j)))
    (hrel : ∀ j : Fin r, d (mIdx j + 1) +
      (∑ i : α, if val i ∈ EvenSet ∧ inInt (mIdx j) (val i) then f i else 0) + d (mIdx j) = 0) :
    dStar + (∑ i : α, if val i ∈ EvenSet ∧ inInt mStar (val i) then f i else 0) +
      (∑ i : α, f i) = 0 := by
  classical
  have hpart : (∑ i : α, f i) = (∑ i : α, if val i ∈ OddSet then f i else 0) +
      (∑ i : α, if val i ∈ EvenSet then f i else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hcov i with ho | he
    · rw [ite_eq_left ho, ite_eq_right (hdisj _ ho), add_zero]
    · rw [ite_eq_right (fun ho ↦ hdisj _ ho he), ite_eq_left he, zero_add]
  have heven : (∑ i : α, if val i ∈ EvenSet then f i else 0) =
      (∑ i : α, if val i ∈ EvenSet ∧ inInt mStar (val i) then f i else 0) +
      ∑ j : Fin r, ∑ i : α, if val i ∈ EvenSet ∧ inInt (mIdx j) (val i) then f i else 0 := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hae : val i ∈ EvenSet
    · rw [ite_eq_left hae]; obtain ⟨m0, hm0_lt, hm0_in, hm0_uniq⟩ := huniq (val i) hae
      rcases Nat.even_or_odd m0 with hm0_ev | hm0_odd
      · rw [heven_zero i hae m0 hm0_lt hm0_ev hm0_in]
        have h0 : ∀ m', m' < L + 1 → Odd m' → ¬ (val i ∈ EvenSet ∧ inInt m' (val i)) :=
          fun m' hm' hmo' hc ↦ by
            have := hm0_uniq m' hm' hc.2; obtain ⟨t, _⟩ := hm0_ev; obtain ⟨s, _⟩ := hmo'; omega
        rw [ite_eq_right (h0 mStar hmStar_lt hmStar_odd),
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right (h0 (mIdx j) (hmIdx_lt j) (hmIdx_odd j)),
          add_zero]
      · by_cases hm0_s : m0 = mStar
        · rw [ite_eq_left ⟨hae, hm0_s ▸ hm0_in⟩, Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hc ↦
            hmIdx_ne j ((hm0_uniq (mIdx j) (hmIdx_lt j) hc.2).trans hm0_s), add_zero]
        · obtain ⟨j0, hj0⟩ := hcover m0 hm0_lt hm0_odd hm0_s
          rw [ite_eq_right (fun hc ↦ hm0_s (hm0_uniq mStar hmStar_lt hc.2).symm), zero_add,
            Finset.sum_eq_single j0 (fun j _ hne ↦ ite_eq_right fun hc ↦
              hne (hmIdx_inj ((hm0_uniq (mIdx j) (hmIdx_lt j) hc.2).trans hj0.symm)))
            (fun h ↦ absurd (Finset.mem_univ j0) h), ite_eq_left ⟨hae, hj0.symm ▸ hm0_in⟩]
    · rw [ite_eq_right hae, ite_eq_right (fun h ↦ hae h.1),
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right (fun h ↦ hae h.1), add_zero]
  set S1 := ∑ j : Fin r, (d (mIdx j + 1) + d (mIdx j))
  set S2 := ∑ j : Fin r, ∑ i : α, if val i ∈ EvenSet ∧ inInt (mIdx j) (val i) then f i else 0
  have hS : S1 + S2 = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact (by ring : (d (mIdx j + 1) + d (mIdx j)) +
      (∑ i : α, if val i ∈ EvenSet ∧ inInt (mIdx j) (val i) then f i else 0) =
      d (mIdx j + 1) + (∑ i : α, if val i ∈ EvenSet ∧ inInt (mIdx j) (val i) then f i else 0) +
      d (mIdx j)).trans (hrel j)
  set tStar := ∑ i : α, if val i ∈ EvenSet ∧ inInt mStar (val i) then f i else 0
  rw [hpart, hodd_sum, heven]
  calc dStar + tStar + ((dStar + S1) + (tStar + S2))
      = (dStar + dStar) + (tStar + tStar) + (S1 + S2) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, hS, zero_add, zero_add]

private lemma sommers_finrank_engine {α : Type*} [Fintype α] (val : α → ℕ)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (toFun : V →ₗ[ZMod 2] (α → ZMod 2)) {K : Submodule (ZMod 2) V}
    (OddSet EvenSet E : Finset ℕ) (L r : ℕ) (mIdx : Fin r → ℕ)
    (idx : ℕ → ℕ) (delta : V → ℕ → ZMod 2)
    (hdelta_add : ∀ x y m, delta (x + y) m = delta x m + delta y m)
    (hdelta_smul : ∀ c x m, delta (c • x) m = c * delta x m)
    (hE_sub : E → α) (hE_val : ∀ e : E, val (hE_sub e) = e.1)
    (hE_even : E ⊆ EvenSet) (hdisj : ∀ x ∈ OddSet, x ∉ EvenSet)
    (hE_not_odd_int : ∀ (j : Fin r) (i : α), val i ∈ E →
      ¬ (if mIdx j < L then idx (mIdx j) < val i ∧ val i < idx (mIdx j + 1) else idx L < val i))
    (hmIdx : ∀ j : Fin r, 1 ≤ mIdx j ∧ mIdx j < L ∧ Odd (mIdx j))
    (hmIdx_inj : Function.Injective mIdx)
    (hmono : ∀ {j₁ j₂}, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ L → idx j₁ < idx j₂)
    (hidx_odd : ∀ j : Fin r, idx (mIdx j) ∈ OddSet ∧ idx (mIdx j + 1) ∈ OddSet)
    (ha1 : Fin r → α) (ha1_val : ∀ j, val (ha1 j) = idx (mIdx j + 1))
    (ha0 : Fin r → α) (ha0_val : ∀ j, val (ha0 j) = idx (mIdx j))
    (hdelta_eval : ∀ (v : V) (j : Fin r),
      delta v (mIdx j + 1) = toFun v (ha1 j) ∧ delta v (mIdx j) = toFun v (ha0 j))
    (hker_iff : ∀ v : V,
      ((∀ j : Fin r, delta v (mIdx j + 1) +
          (∑ i : α, if val i ∈ EvenSet ∧
              (if mIdx j < L then idx (mIdx j) < val i ∧ val i < idx (mIdx j + 1)
              else idx L < val i) then toFun v i else 0) +
          delta v (mIdx j) = 0) ∧ (∀ e : E, toFun v (hE_sub e) = 0)) ↔ v ∈ K)
    (hlift : ∀ (g : α → ZMod 2),
      (∀ i : α, val i ∉ E → (¬ ∃ j : Fin r, idx (mIdx j + 1) = val i) → g i = 0) →
      ∃ v : V, ∀ i : α, (val i ∈ E ∨ (∃ j : Fin r, idx (mIdx j + 1) = val i) ∨
        (∃ j : Fin r, idx (mIdx j) = val i) ∨ val i ∈ EvenSet) → toFun v i = g i) :
    Module.finrank (ZMod 2) (V ⧸ K) = r + E.card := by
  classical
  let tsum : V → ℕ → ZMod 2 := fun v m ↦ ∑ i : α, if val i ∈ EvenSet ∧
      (if m < L then idx m < val i ∧ val i < idx (m + 1) else idx L < val i)
      then toFun v i else 0
  let Φ : V →ₗ[ZMod 2] ((Fin r → ZMod 2) × (E → ZMod 2)) :=
    { toFun := fun v ↦ (fun j ↦ delta v (mIdx j + 1) + tsum v (mIdx j) + delta v (mIdx j),
        fun e ↦ toFun v (hE_sub e))
      map_add' := fun x y ↦ Prod.ext (funext fun j ↦ by
          simp only [Prod.fst_add, Pi.add_apply, hdelta_add]
          rw [show tsum (x + y) (mIdx j) = tsum x (mIdx j) + tsum y (mIdx j) by
            simp only [tsum, map_add, Pi.add_apply, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp]
          ring) (funext fun _ ↦ by simp)
      map_smul' := fun c x ↦ Prod.ext (funext fun j ↦ by
          simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hdelta_smul]
          rw [show tsum (c • x) (mIdx j) = c * tsum x (mIdx j) by
            simp only [tsum, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp]
          ring) (funext fun _ ↦ by simp) }
  have hker : LinearMap.ker Φ = K := by
    ext v; rw [LinearMap.mem_ker, ← hker_iff v]
    exact ⟨fun h ↦ ⟨fun j ↦ congrArg (fun p ↦ p.1 j) h, fun e ↦ congrArg (fun p ↦ p.2 e) h⟩,
      fun ⟨h1, h2⟩ ↦ Prod.ext (funext h1) (funext h2)⟩
  have hidx_inj : ∀ {j₁ j₂ : Fin r}, idx (mIdx j₁ + 1) = idx (mIdx j₂ + 1) → j₁ = j₂ :=
    fun {j₁ j₂} heq ↦ by_contra fun hne ↦ by
      have h1 := hmIdx j₁; have h2 := hmIdx j₂
      rcases lt_or_gt_of_ne (fun h ↦ hne (hmIdx_inj h)) with hlt | hlt
      · have := hmono (by omega) (show mIdx j₁ + 1 < mIdx j₂ + 1 by omega) (by omega); omega
      · have := hmono (by omega) (show mIdx j₂ + 1 < mIdx j₁ + 1 by omega) (by omega); omega
  have hidx_ne_low : ∀ j₁ j₂ : Fin r, idx (mIdx j₁ + 1) ≠ idx (mIdx j₂) := fun j₁ j₂ heq ↦ by
    have h1 := hmIdx j₁; have h2 := hmIdx j₂
    have hne : mIdx j₁ + 1 ≠ mIdx j₂ := by obtain ⟨a, _⟩ := h1.2.2; obtain ⟨b, _⟩ := h2.2.2; omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hmono (by omega) hlt (by omega); omega
    · have := hmono h2.1 hlt (by omega); omega
  have hsurj : Function.Surjective Φ := fun ⟨u, w⟩ ↦ by
    let g : α → ZMod 2 := fun i ↦ if hiE : val i ∈ E then w ⟨val i, hiE⟩
      else if hex : ∃ j : Fin r, idx (mIdx j + 1) = val i then u (Classical.choose hex) else 0
    have hg_supp : ∀ i, val i ∉ E → (¬ ∃ j : Fin r, idx (mIdx j + 1) = val i) → g i = 0 :=
      fun i h1 h2 ↦ by dsimp only [g]; rw [dite_eq_right h1, dite_eq_right h2]
    obtain ⟨v, hv⟩ := hlift g hg_supp
    refine ⟨v, Prod.ext (funext fun j ↦ ?_) (funext fun e ↦ ?_)⟩
    · dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      have h1v := ha1_val j; have h0v := ha0_val j
      have hd1 : delta v (mIdx j + 1) = u j := by
        rw [(hdelta_eval v j).1, hv (ha1 j) (Or.inr (Or.inl ⟨j, h1v.symm⟩))]; dsimp only [g]
        have hex : ∃ j' : Fin r, idx (mIdx j' + 1) = val (ha1 j) := ⟨j, h1v.symm⟩
        rw [dite_eq_right (fun hE ↦ hdisj _ (h1v ▸ (hidx_odd j).2) (hE_even hE)), dite_eq_left hex]
        exact congrArg u (hidx_inj ((Classical.choose_spec hex).trans h1v))
      have hd0 : delta v (mIdx j) = 0 := by
        rw [(hdelta_eval v j).2, hv (ha0 j) (Or.inr (Or.inr (Or.inl ⟨j, h0v.symm⟩)))]
        exact hg_supp (ha0 j) (fun hE ↦ hdisj _ (h0v ▸ (hidx_odd j).1) (hE_even hE))
          fun ⟨j', hj'⟩ ↦ hidx_ne_low j' j (hj'.trans h0v)
      have ht : tsum v (mIdx j) = 0 := Finset.sum_eq_zero fun i _ ↦ by
        by_cases hc : val i ∈ EvenSet ∧ (if mIdx j < L then idx (mIdx j) < val i ∧
            val i < idx (mIdx j + 1) else idx L < val i)
        · rw [ite_eq_left hc, hv i (Or.inr (Or.inr (Or.inr hc.1)))]
          exact hg_supp i (fun hE ↦ hE_not_odd_int j i hE hc.2)
            fun ⟨j', hj'⟩ ↦ hdisj _ (hj' ▸ (hidx_odd j').2) hc.1
        · exact ite_eq_right hc
      rw [hd1, ht, hd0, add_zero, add_zero]
    · dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]; rw [hv (hE_sub e) (Or.inl (hE_val e ▸ e.2))]
      dsimp only [g]; rw [dite_eq_left (hE_val e ▸ e.2)]; exact congrArg w (Subtype.ext (hE_val e))
  rw [finrank_quot_of_ker_surj Φ hker hsurj, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_pi, Fintype.card_fin, Fintype.card_coe]

/-! ### 1. Exact `finrank` of Sommers Quotient Modules -/

private lemma sommersSortedOddC_length_even_r {n : ℕ} (μ : (2 * n).Partition) :
    (sommersSortedOddC μ).length % 2 = 0 := by
  rw [sommersSortedOddC_def]; dsimp only; split_ifs with h
  · rw [List.length_cons]; omega
  · omega

private lemma sommersSortedOddB_length_odd_r {n : ℕ} (ν : (2 * n + 1).Partition)
    (hν : ν.IsEvenPartEvenMult) : (sommersSortedOddB ν).length % 2 = 1 := by
  classical rw [sommersSortedOddB_def, Finset.length_sort]
  have hodd_len : ν.parts.card % 2 = 1 := by
    simpa only [Multiset.length_sort] using length_sort_parts_odd_of_isEvenPartEvenMult ν hν
  have hsub : ν.oddPartsOddMult ⊆ ν.parts.toFinset := fun a ha ↦
    Multiset.mem_toFinset.mpr ((mem_oddPartsOddMult ν).mp ha).1
  have hcard : (∑ a ∈ ν.parts.toFinset, ν.parts.count a % 2) = ν.oddPartsOddMult.card := by
    rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero fun a ha ↦ by
        rw [Finset.mem_sdiff] at ha; rcases Nat.even_or_odd a with hev | hodd
        · exact Nat.even_iff.mp (hν a hev)
        · by_contra hne; exact ha.2 ((mem_oddPartsOddMult ν).mpr
            ⟨Multiset.mem_toFinset.mp ha.1, hodd, Nat.odd_iff.mpr (by omega)⟩),
      zero_add, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun a ha ↦ Nat.odd_iff.mp ((mem_oddPartsOddMult ν).mp ha).2.2
  have hmod : ν.parts.card % 2 = (∑ a ∈ ν.parts.toFinset, ν.parts.count a % 2) % 2 := by
    rw [← Multiset.toFinset_sum_count_eq ν.parts, Finset.sum_nat_mod]
  rw [hcard] at hmod; omega

private lemma sommersSortedOddC_pairwise_lt_r {n : ℕ} (μ : (2 * n).Partition) :
    (sommersSortedOddC μ).Pairwise (· < ·) := by
  have hs := sort_pairwise_lt_r μ.evenPartsOddMult
  rw [sommersSortedOddC_def]; dsimp only; split_ifs
  · exact List.pairwise_cons.mpr ⟨fun x hx ↦
      μ.parts_pos ((mem_evenPartsOddMult μ).mp ((Finset.mem_sort (· ≤ ·)).mp hx)).1, hs⟩
  · exact hs

private lemma sommersIdx_strictMono_of_pairwise {xs : List ℕ} (hxs : xs.Pairwise (· < ·))
    {j₁ j₂ : ℕ} (h1 : 1 ≤ j₁) (h12 : j₁ < j₂) (h2 : j₂ ≤ xs.length) :
    (if j₁ = 0 then 0 else xs.getD (j₁ - 1) 0) < (if j₂ = 0 then 0 else xs.getD (j₂ - 1) 0) := by
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    getD_eq_getElem_r (by omega), getD_eq_getElem_r (by omega)]
  exact (List.pairwise_iff_getElem.mp hxs) (j₁ - 1) (j₂ - 1) (by omega) (by omega) (by omega)

private lemma sommersIdxC_strictMono_r {n : ℕ} (μ : (2 * n).Partition) {j₁ j₂ : ℕ}
    (h1 : 1 ≤ j₁) (h12 : j₁ < j₂) (h2 : j₂ ≤ (sommersSortedOddC μ).length) :
    sommersIdxC μ j₁ < sommersIdxC μ j₂ := by
  rw [sommersIdxC_def, sommersIdxC_def]
  exact sommersIdx_strictMono_of_pairwise (sommersSortedOddC_pairwise_lt_r μ) h1 h12 h2

private lemma sommersIdxB_strictMono_r {n : ℕ} (ν : (2 * n + 1).Partition) {j₁ j₂ : ℕ}
    (h1 : 1 ≤ j₁) (h12 : j₁ < j₂) (h2 : j₂ ≤ (sommersSortedOddB ν).length) :
    sommersIdxB ν j₁ < sommersIdxB ν j₂ := by
  rw [sommersIdxB_def, sommersIdxB_def]
  exact sommersIdx_strictMono_of_pairwise
    (sommersSortedOddB_def ν ▸ sort_pairwise_lt_r ν.oddPartsOddMult) h1 h12 h2

private lemma sommersIdxC_pos_mem {n : ℕ} (μ : (2 * n).Partition) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ (sommersSortedOddC μ).length)
    (hpos : 0 < sommersIdxC μ j) : sommersIdxC μ j ∈ μ.evenPartsOddMult := by
  rw [sommersIdxC_def, ite_eq_right (by omega : j ≠ 0), getD_eq_getElem_r (by omega)] at hpos ⊢
  set x := (sommersSortedOddC μ)[j - 1]'(by omega)
  have hmem : x ∈ sommersSortedOddC μ := List.getElem_mem _
  rw [sommersSortedOddC_def] at hmem; dsimp only at hmem; split_ifs at hmem
  · exact (List.mem_cons.mp hmem).elim (fun _ ↦ by omega) (Finset.mem_sort (· ≤ ·)).mp
  · exact (Finset.mem_sort (· ≤ ·)).mp hmem

private lemma sommersIdxB_mem {n : ℕ} (ν : (2 * n + 1).Partition) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ (sommersSortedOddB ν).length) :
    sommersIdxB ν j ∈ ν.oddPartsOddMult := by
  rw [sommersIdxB_def, ite_eq_right (by omega : j ≠ 0),
    getD_eq_getElem_r (show j - 1 < (sommersSortedOddB ν).length by omega)]
  set x := (sommersSortedOddB ν)[j - 1]'(by omega)
  have hmem : x ∈ sommersSortedOddB ν := List.getElem_mem _
  rw [sommersSortedOddB_def] at hmem; exact (Finset.mem_sort (· ≤ ·)).mp hmem

private lemma sommersIntervalC_unique {n : ℕ} (μ : (2 * n).Partition) {a : ℕ}
    (ha : a ∈ μ.evenPartsEvenMult) :
    let m := (sommersSortedOddC μ).length - (μ.evenPartsOddMult.filter (a < ·)).card
    m < (sommersSortedOddC μ).length + 1 ∧
      (if m < (sommersSortedOddC μ).length then sommersIdxC μ m < a ∧ a < sommersIdxC μ (m + 1)
      else sommersIdxC μ (sommersSortedOddC μ).length < a) ∧
      ∀ m' < (sommersSortedOddC μ).length + 1,
        (if m' < (sommersSortedOddC μ).length then sommersIdxC μ m' < a ∧ a < sommersIdxC μ (m' + 1)
        else sommersIdxC μ (sommersSortedOddC μ).length < a) → m' = m := by
  classical
  have ha_pos : 0 < a := μ.parts_pos ((mem_evenPartsEvenMult μ).mp ha).1
  have ha_no : a ∉ μ.evenPartsOddMult := fun h ↦
    (Nat.not_even_iff_odd.mpr ((mem_evenPartsOddMult μ).mp h).2.2)
      ((mem_evenPartsEvenMult μ).mp ha).2.2
  have ha_not_xs : a ∉ sommersSortedOddC μ := fun h ↦ by
    rw [sommersSortedOddC_def] at h; dsimp only at h; split_ifs at h
    · exact (List.mem_cons.mp h).elim (fun _ ↦ by omega) (ha_no ∘ (Finset.mem_sort (· ≤ ·)).mp)
    · exact ha_no ((Finset.mem_sort (· ≤ ·)).mp h)
  have hgt : (μ.evenPartsOddMult.filter (a < ·)).card =
      ((sommersSortedOddC μ).filter (fun x ↦ decide (a < x))).length := by
    rw [finset_card_filter_eq_length_filter_sort_r, sommersSortedOddC_def]; dsimp only
    split_ifs <;> simp
  simp_rw [sommersIdxC_def]; rw [hgt]
  exact interval_unique_of_pairwise_lt (sommersSortedOddC_pairwise_lt_r μ) ha_pos ha_not_xs

private lemma sommersIntervalB_unique {n : ℕ} (ν : (2 * n + 1).Partition) {a : ℕ}
    (ha : a ∈ ν.oddPartsEvenMult) :
    let m := (sommersSortedOddB ν).length - (ν.oddPartsOddMult.filter (a < ·)).card
    m < (sommersSortedOddB ν).length + 1 ∧
      (if m < (sommersSortedOddB ν).length then sommersIdxB ν m < a ∧ a < sommersIdxB ν (m + 1)
      else sommersIdxB ν (sommersSortedOddB ν).length < a) ∧
      ∀ m' < (sommersSortedOddB ν).length + 1,
        (if m' < (sommersSortedOddB ν).length then sommersIdxB ν m' < a ∧ a < sommersIdxB ν (m' + 1)
        else sommersIdxB ν (sommersSortedOddB ν).length < a) → m' = m := by
  classical
  have ha_pos : 0 < a := ν.parts_pos ((mem_oddPartsEvenMult ν).mp ha).1
  have ha_not_xs : a ∉ sommersSortedOddB ν := fun h ↦ by
    rw [sommersSortedOddB_def] at h
    exact (Nat.not_even_iff_odd.mpr
      ((mem_oddPartsOddMult ν).mp ((Finset.mem_sort (· ≤ ·)).mp h)).2.2)
      ((mem_oddPartsEvenMult ν).mp ha).2.2
  simp_rw [sommersIdxB_def]
  rw [finset_card_filter_eq_length_filter_sort_r, ← sommersSortedOddB_def]
  exact interval_unique_of_pairwise_lt
    (sommersSortedOddB_def ν ▸ sort_pairwise_lt_r ν.oddPartsOddMult) ha_pos ha_not_xs

private lemma sommers_odd_sum_C {n : ℕ} (μ : (2 * n).Partition) (f : μ.CalAC)
    (hodd_c : μ.evenPartsOddMult.card % 2 = 1) :
    let r := μ.evenPartsOddMult.card / 2; let L := (sommersSortedOddC μ).length
    let mIdx : Fin r → ℕ := fun j ↦ 2 * j.1 + 1 + (L - 2 * r)
    (∑ i : μ.distinctEvenParts, if i.1 ∈ μ.evenPartsOddMult then f i else 0) =
      sommersDeltaC μ f 2 +
        ∑ j : Fin r, (sommersDeltaC μ f (mIdx j + 1) + sommersDeltaC μ f (mIdx j)) := by
  classical
  set r := μ.evenPartsOddMult.card / 2; set L := (sommersSortedOddC μ).length
  set mIdx : Fin r → ℕ := fun j ↦ 2 * j.1 + 1 + (L - 2 * r)
  have hodd_par : (μ.evenPartsOddMult.sort (· ≤ ·)).length = μ.evenPartsOddMult.card :=
    Finset.length_sort _
  have hxs_eq : sommersSortedOddC μ = 0 :: μ.evenPartsOddMult.sort (· ≤ ·) := by
    rw [sommersSortedOddC_def]; dsimp only; rw [ite_eq_left (by omega)]
  have hL_eq : L = 2 + 2 * r := by
    have := congrArg List.length hxs_eq; rw [List.length_cons, hodd_par] at this; omega
  have hmono : ∀ {j₁ j₂}, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ L → sommersIdxC μ j₁ < sommersIdxC μ j₂ :=
    fun h1 h12 h2 ↦ sommersIdxC_strictMono_r μ h1 h12 h2
  have hsum := sum_oddSet_eq_sum_Icc Subtype.val Subtype.val_injective μ.evenPartsOddMult
    (f : μ.distinctEvenParts → ZMod 2) 2 L (sommersIdxC μ) (sommersDeltaC μ f)
    (fun k hk2 hkL ↦ by
      have hpos : 0 < sommersIdxC μ k := by have := hmono le_rfl (by omega) hkL; omega
      have ho := sommersIdxC_pos_mem μ (by omega) hkL hpos
      have hm : sommersIdxC μ k ∈ μ.distinctEvenParts := (mem_distinctEvenParts μ).mpr
        ⟨((mem_evenPartsOddMult μ).mp ho).1, ((mem_evenPartsOddMult μ).mp ho).2.1⟩
      refine ⟨⟨_, hm⟩, rfl, ho, ?_⟩
      rw [sommersDeltaC_def, ite_eq_right (by change ¬ (k = 0 ∨ L < k); omega),
        ite_eq_right hpos.ne', dite_eq_left hm])
    (fun h1 h12 h2 ↦ hmono (by omega) h12 h2)
    (fun x hx ↦ by
      obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hx)
      refine ⟨p + 2, by omega, by omega, ?_⟩
      rw [sommersIdxC_def, ite_eq_right (by omega : p + 2 ≠ 0), hxs_eq,
        show p + 2 - 1 = p + 1 by omega, List.getD_cons_succ, getD_eq_getElem_r hp, hpx])
  have hins : Finset.Icc 2 (2 + 2 * r) = insert 2 (Finset.Icc 3 (2 + 2 * r)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  dsimp only; rw [hsum, congrArg (Finset.Icc 2) hL_eq, hins, Finset.sum_insert (by simp),
    sum_Icc_pairs (sommersDeltaC μ f) 2 r]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show 2 + 2 * j.1 + 2 = 2 * j.1 + 1 + (L - 2 * r) + 1 by omega,
      show 2 + 2 * j.1 + 1 = 2 * j.1 + 1 + (L - 2 * r) by omega]

/-- Exact $\mathbb{F}_2$-rank of the Sommers quotient
$\mathcal{A}(\mathcal{O}_\mu) / K(\mathcal{O}_\mu)$ in type $C_n$, matching Lusztig's quotient
rank formula. -/
theorem finrank_quotient_sommersKernelC {n : ℕ} (μ : (2 * n).Partition) (hμ : μ.IsSpecialTypeC) :
    Module.finrank (ZMod 2) (μ.CalAC ⧸ μ.sommersKernelC) = μ.lusztigQuotientRankC := by
  classical
  rw [lusztigQuotientRankC_eq_interval_card μ hμ]
  set E := μ.evenPartsEvenMult.filter fun e ↦ Even (μ.evenPartsOddMult.filter (e < ·)).card
  set r := μ.evenPartsOddMult.card / 2; set L := (sommersSortedOddC μ).length
  have hL_even : L % 2 = 0 := sommersSortedOddC_length_even_r μ
  have hodd_par : (μ.evenPartsOddMult.sort (· ≤ ·)).length = μ.evenPartsOddMult.card :=
    Finset.length_sort _
  have hL_ge : 2 * r ≤ L := by
    dsimp only [L]; rw [sommersSortedOddC_def]; dsimp only
    split_ifs <;> simp [hodd_par] <;> omega
  let mIdx : Fin r → ℕ := fun j ↦ 2 * j.1 + 1 + (L - 2 * r)
  have hmono : ∀ {j₁ j₂}, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ L → sommersIdxC μ j₁ < sommersIdxC μ j₂ :=
    fun h1 h12 h2 ↦ sommersIdxC_strictMono_r μ h1 h12 h2
  have hmIdx_pos : ∀ j : Fin r,
      0 < sommersIdxC μ (mIdx j) ∧ 0 < sommersIdxC μ (mIdx j + 1) := fun j ↦ ⟨by
      by_cases ho : μ.evenPartsOddMult.card % 2 = 1
      · have hL_s : L = 2 * r + 2 := by
          dsimp only [L]; rw [sommersSortedOddC_def]; dsimp only
          rw [ite_eq_left (by omega), List.length_cons, hodd_par]; omega
        have := hmono le_rfl (by dsimp only [mIdx]; omega : 1 < mIdx j)
          (by dsimp only [mIdx]; omega)
        omega
      · have hno0 : sommersSortedOddC μ = μ.evenPartsOddMult.sort (· ≤ ·) := by
          rw [sommersSortedOddC_def]; dsimp only; rw [ite_eq_right (by omega)]
        rw [sommersIdxC_def, ite_eq_right (by dsimp only [mIdx]; omega : mIdx j ≠ 0),
          getD_eq_getElem_r (show mIdx j - 1 < L by dsimp only [mIdx]; omega)]
        set x := (sommersSortedOddC μ)[mIdx j - 1]'(by dsimp only [mIdx]; omega)
        have hmem : x ∈ sommersSortedOddC μ := List.getElem_mem _
        rw [hno0] at hmem
        exact μ.parts_pos ((mem_evenPartsOddMult μ).mp ((Finset.mem_sort (· ≤ ·)).mp hmem)).1,
    by have := hmono le_rfl (by dsimp only [mIdx]; omega : 1 < mIdx j + 1)
         (by dsimp only [mIdx]; omega); omega⟩
  have hle_L : ∀ a, (μ.evenPartsOddMult.filter (a < ·)).card ≤ L := fun a ↦
    le_trans (Finset.card_filter_le _ _) (by
      rw [← hodd_par]; dsimp only [L]; rw [sommersSortedOddC_def]; dsimp only; split_ifs <;> simp)
  have hodd_to_dist : ∀ {x}, x ∈ μ.evenPartsOddMult → x ∈ μ.distinctEvenParts := fun hx ↦
    (mem_distinctEvenParts μ).mpr
      ⟨((mem_evenPartsOddMult μ).mp hx).1, ((mem_evenPartsOddMult μ).mp hx).2.1⟩
  have hdisj : ∀ x ∈ μ.evenPartsOddMult, x ∉ μ.evenPartsEvenMult := fun x hx he ↦
    (Nat.not_even_iff_odd.mpr ((mem_evenPartsOddMult μ).mp hx).2.2)
      ((mem_evenPartsEvenMult μ).mp he).2.2
  let ha1 : Fin r → μ.distinctEvenParts := fun j ↦ ⟨sommersIdxC μ (mIdx j + 1), hodd_to_dist
    (sommersIdxC_pos_mem μ (by dsimp only [mIdx]; omega) (by dsimp only [mIdx]; omega)
      (hmIdx_pos j).2)⟩
  let ha0 : Fin r → μ.distinctEvenParts := fun j ↦ ⟨sommersIdxC μ (mIdx j), hodd_to_dist
    (sommersIdxC_pos_mem μ (by dsimp only [mIdx]; omega) (by dsimp only [mIdx]; omega)
      (hmIdx_pos j).1)⟩
  exact sommers_finrank_engine (V := μ.CalAC) Subtype.val LinearMap.id
    μ.evenPartsOddMult μ.evenPartsEvenMult E L r mIdx (sommersIdxC μ) (sommersDeltaC μ)
    (sommersDeltaC_add μ) (sommersDeltaC_smul μ)
    (fun e ↦ ⟨e.1, (mem_distinctEvenParts μ).mpr
      ⟨((mem_evenPartsEvenMult μ).mp (Finset.mem_filter.mp e.2).1).1,
       ((mem_evenPartsEvenMult μ).mp (Finset.mem_filter.mp e.2).1).2.1⟩⟩)
    (fun _ ↦ rfl) (Finset.filter_subset _ _) hdisj
    (fun j i hE hin ↦ by
      have hmj_eq := (sommersIntervalC_unique μ (Finset.mem_filter.mp hE).1).2.2
        (mIdx j) (by dsimp only [mIdx]; omega) hin
      have := hle_L i.1; have := Nat.even_iff.mp (Finset.mem_filter.mp hE).2
      dsimp only [mIdx] at hmj_eq; omega)
    (fun j ↦ ⟨by dsimp only [mIdx]; omega, by dsimp only [mIdx]; omega,
      Nat.odd_iff.mpr (by dsimp only [mIdx]; omega)⟩)
    (fun j₁ j₂ h ↦ Fin.ext (by dsimp only [mIdx] at h; omega)) hmono
    (fun j ↦ ⟨sommersIdxC_pos_mem μ (by dsimp only [mIdx]; omega)
        (by dsimp only [mIdx]; omega) (hmIdx_pos j).1,
      sommersIdxC_pos_mem μ (by dsimp only [mIdx]; omega)
        (by dsimp only [mIdx]; omega) (hmIdx_pos j).2⟩)
    ha1 (fun _ ↦ rfl) ha0 (fun _ ↦ rfl)
    (fun f j ↦ ⟨by
        rw [sommersDeltaC_def, ite_eq_right
          (by change ¬ (mIdx j + 1 = 0 ∨ L < mIdx j + 1); dsimp only [mIdx]; omega),
          ite_eq_right (hmIdx_pos j).2.ne', dite_eq_left (ha1 j).2]; rfl,
      by rw [sommersDeltaC_def, ite_eq_right
          (by change ¬ (mIdx j = 0 ∨ L < mIdx j); dsimp only [mIdx]; omega),
          ite_eq_right (hmIdx_pos j).1.ne', dite_eq_left (ha0 j).2]; rfl⟩)
    (fun f ↦ by
      rw [mem_sommersKernelC_iff]; refine ⟨fun ⟨hΦ1, hΦ2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · have hpart1 : ∀ (a : ℕ) (ha : a ∈ μ.distinctEvenParts), a ∈ μ.evenPartsEvenMult →
            ∀ m < L + 1, Even m → (if m < L then sommersIdxC μ m < a ∧ a < sommersIdxC μ (m + 1)
              else sommersIdxC μ L < a) → f ⟨a, ha⟩ = 0 := fun a ha hae m hm hme hin ↦ by
          have := (sommersIntervalC_unique μ hae).2.2 m hm hin
          have := hle_L a; have := Nat.even_iff.mp hme
          exact hΦ2 ⟨a, Finset.mem_filter.mpr ⟨hae, Nat.even_iff.mpr (by omega)⟩⟩
        refine ⟨hpart1, fun m hm hmo ↦ ?_⟩
        by_cases hm_in : ∃ j : Fin r, mIdx j = m
        · obtain ⟨j, rfl⟩ := hm_in; rw [sommersTSumC_def]; exact hΦ1 j
        · have hodd_c : μ.evenPartsOddMult.card % 2 = 1 := by
            by_contra hev_c
            have hL0 : L = 2 * r := by
              dsimp only [L]; rw [sommersSortedOddC_def]; dsimp only
              rw [ite_eq_right (by omega), hodd_par]; omega
            obtain ⟨t, _⟩ := hmo; exact hm_in ⟨⟨t, by omega⟩, by dsimp only [mIdx]; omega⟩
          have hL_eq : L = 2 + 2 * r := by
            dsimp only [L]; rw [sommersSortedOddC_def]; dsimp only
            rw [ite_eq_left (by omega), List.length_cons, hodd_par]; omega
          have hm1 : m = 1 := by
            obtain ⟨t, _⟩ := hmo; by_contra hne
            exact hm_in ⟨⟨t - 1, by omega⟩, by dsimp only [mIdx]; omega⟩
          subst hm1
          have hdelta1 : sommersDeltaC μ f 1 = ∑ i : μ.distinctEvenParts, f i := by
            have h0 : sommersIdxC μ 1 = 0 := by
              rw [sommersIdxC_def, sommersSortedOddC_def]; dsimp only
              rw [ite_eq_right one_ne_zero, ite_eq_left (by omega)]; rfl
            rw [sommersDeltaC_def,
              ite_eq_right (by change ¬ (1 = 0 ∨ L < 1); omega), ite_eq_left h0]
          rw [hdelta1, sommersTSumC_def]
          exact sommers_redundant_eq_zero Subtype.val (f : μ.distinctEvenParts → ZMod 2)
            μ.evenPartsOddMult μ.evenPartsEvenMult (fun m a ↦ if m < L then sommersIdxC μ m < a ∧
              a < sommersIdxC μ (m + 1) else sommersIdxC μ L < a) mIdx (sommersDeltaC μ f)
            (sommersDeltaC μ f 2) hdisj
            (fun i ↦ by
              have hi := (mem_distinctEvenParts μ).mp i.2
              exact (Nat.even_or_odd (μ.parts.count i.1)).elim
                (fun hev ↦ Or.inr ((mem_evenPartsEvenMult μ).mpr ⟨hi.1, hi.2, hev⟩))
                (fun hod ↦ Or.inl ((mem_evenPartsOddMult μ).mpr ⟨hi.1, hi.2, hod⟩)))
            (by omega) odd_one (fun j ↦ by dsimp only [mIdx]; omega)
            (fun j ↦ Nat.odd_iff.mpr (by dsimp only [mIdx]; omega))
            (fun j ↦ by dsimp only [mIdx]; omega)
            (fun j1 j2 h ↦ Fin.ext (by dsimp only [mIdx] at h; omega))
            (fun m' hm' hmo' hne1 ↦ by
              obtain ⟨s, _⟩ := hmo'; exact ⟨⟨s - 1, by omega⟩, by dsimp only [mIdx]; omega⟩)
            (fun a ha ↦ ⟨_, sommersIntervalC_unique μ ha⟩)
            (fun i ha m hm hme hin ↦ hpart1 i.1 i.2 ha m hm hme hin)
            (sommers_odd_sum_C μ f hodd_c) (fun j ↦ hΦ1 j)
      · refine ⟨fun j ↦ ?_, fun e ↦ ?_⟩
        · have hj := h2 (mIdx j) (by dsimp only [mIdx]; omega)
            (Nat.odd_iff.mpr (by dsimp only [mIdx]; omega))
          rw [sommersTSumC_def] at hj; exact hj
        · have he_ev := (Finset.mem_filter.mp e.2).1
          have := Nat.even_iff.mp (Finset.mem_filter.mp e.2).2; have := hle_L e.1
          obtain ⟨hm_lt, hm_in, _⟩ := sommersIntervalC_unique μ he_ev
          exact h1 e.1 _ he_ev _ hm_lt (Nat.even_iff.mpr (by omega)) hm_in)
    (fun g _ ↦ ⟨g, fun _ _ ↦ rfl⟩)

/-- Exact $\mathbb{F}_2$-rank of the Sommers quotient
$\mathcal{A}(\mathcal{O}_\nu) / K(\mathcal{O}_\nu)$ in type $B_n$, matching Lusztig's quotient
rank formula. -/
theorem finrank_quotient_sommersKernelB {n : ℕ} (ν : (2 * n + 1).Partition)
    (hν : ν.IsSpecialTypeB) :
    Module.finrank (ZMod 2) (ν.calABSubmodule ⧸ ν.sommersKernelB) = ν.lusztigQuotientRankB := by
  classical
  rw [lusztigQuotientRankB_eq_interval_card ν hν]
  set E := ν.oddPartsEvenMult.filter fun o ↦ Odd (ν.oddPartsOddMult.filter (o < ·)).card
  set L := (sommersSortedOddB ν).length
  have hL_eq : L = ν.oddPartsOddMult.card := by
    dsimp only [L]; rw [sommersSortedOddB_def, Finset.length_sort]
  have hL_odd : L % 2 = 1 := sommersSortedOddB_length_odd_r ν hν.2.1
  set r := ν.oddPartsOddMult.card / 2; have hL_2r : L = 2 * r + 1 := by omega
  let mIdx : Fin r → ℕ := fun j ↦ 2 * j.1 + 1
  have hmono : ∀ {j₁ j₂}, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ L → sommersIdxB ν j₁ < sommersIdxB ν j₂ :=
    fun h1 h12 h2 ↦ sommersIdxB_strictMono_r ν h1 h12 h2
  have hle_L : ∀ a, (ν.oddPartsOddMult.filter (a < ·)).card ≤ L := fun a ↦ by
    rw [hL_eq]; exact Finset.card_filter_le _ _
  have hodd_to_dist : ∀ {x}, x ∈ ν.oddPartsOddMult → x ∈ ν.distinctOddParts := fun hx ↦
    (mem_distinctOddParts ν).mpr
      ⟨((mem_oddPartsOddMult ν).mp hx).1, ((mem_oddPartsOddMult ν).mp hx).2.1⟩
  have hdisj : ∀ x ∈ ν.oddPartsOddMult, x ∉ ν.oddPartsEvenMult := fun x hx he ↦
    (Nat.not_even_iff_odd.mpr ((mem_oddPartsOddMult ν).mp hx).2.2)
      ((mem_oddPartsEvenMult ν).mp he).2.2
  let ha1 : Fin r → ν.distinctOddParts := fun j ↦ ⟨sommersIdxB ν (mIdx j + 1),
    hodd_to_dist (sommersIdxB_mem ν (by dsimp only [mIdx]; omega) (by dsimp only [mIdx]; omega))⟩
  let ha0 : Fin r → ν.distinctOddParts := fun j ↦ ⟨sommersIdxB ν (mIdx j),
    hodd_to_dist (sommersIdxB_mem ν (by dsimp only [mIdx]; omega) (by dsimp only [mIdx]; omega))⟩
  set aL := sommersIdxB ν L
  have haL_odd : aL ∈ ν.oddPartsOddMult := sommersIdxB_mem ν (by omega) le_rfl
  have haL_mem : aL ∈ ν.distinctOddParts := hodd_to_dist haL_odd
  exact sommers_finrank_engine (V := ν.calABSubmodule) Subtype.val ν.calABSubmodule.subtype
    ν.oddPartsOddMult ν.oddPartsEvenMult E L r mIdx (sommersIdxB ν)
    (fun f m ↦ sommersDeltaB ν f.1 m)
    (fun x y m ↦ sommersDeltaB_add ν x.1 y.1 m)
    (fun c x m ↦ sommersDeltaB_smul ν c x.1 m)
    (fun e ↦ ⟨e.1, (mem_distinctOddParts ν).mpr
      ⟨((mem_oddPartsEvenMult ν).mp (Finset.mem_filter.mp e.2).1).1,
       ((mem_oddPartsEvenMult ν).mp (Finset.mem_filter.mp e.2).1).2.1⟩⟩)
    (fun _ ↦ rfl) (Finset.filter_subset _ _) hdisj
    (fun j i hE hin ↦ by
      have hmj_eq := (sommersIntervalB_unique ν (Finset.mem_filter.mp hE).1).2.2
        (mIdx j) (by dsimp only [mIdx]; omega) hin
      have := hle_L i.1; have := Nat.odd_iff.mp (Finset.mem_filter.mp hE).2
      dsimp only [mIdx] at hmj_eq; omega)
    (fun j ↦ ⟨by dsimp only [mIdx]; omega, by dsimp only [mIdx]; omega, ⟨j.1, rfl⟩⟩)
    (fun j₁ j₂ h ↦ Fin.ext (by dsimp only [mIdx] at h; omega)) hmono
    (fun j ↦ ⟨sommersIdxB_mem ν (by dsimp only [mIdx]; omega) (by dsimp only [mIdx]; omega),
      sommersIdxB_mem ν (by dsimp only [mIdx]; omega) (by dsimp only [mIdx]; omega)⟩)
    ha1 (fun _ ↦ rfl) ha0 (fun _ ↦ rfl)
    (fun f j ↦ ⟨by
        rw [sommersDeltaB_def, Submodule.coe_subtype, ite_eq_right
          (by change ¬ (mIdx j + 1 = 0 ∨ L < mIdx j + 1); dsimp only [mIdx]; omega),
          dite_eq_left (ha1 j).2],
      by rw [sommersDeltaB_def, Submodule.coe_subtype, ite_eq_right
          (by change ¬ (mIdx j = 0 ∨ L < mIdx j); dsimp only [mIdx]; omega),
          dite_eq_left (ha0 j).2]⟩)
    (fun f ↦ by
      rw [mem_sommersKernelB_iff]; refine ⟨fun ⟨hΦ1, hΦ2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · have hpart1 : ∀ (a : ℕ) (ha : a ∈ ν.distinctOddParts), a ∈ ν.oddPartsEvenMult →
            ∀ m < L + 1, Even m → (if m < L then sommersIdxB ν m < a ∧ a < sommersIdxB ν (m + 1)
              else sommersIdxB ν L < a) → f.1 ⟨a, ha⟩ = 0 := fun a ha hae m hm hme hin ↦ by
          have := (sommersIntervalB_unique ν hae).2.2 m hm hin
          have := hle_L a; have := Nat.even_iff.mp hme
          exact hΦ2 ⟨a, Finset.mem_filter.mpr ⟨hae, Nat.odd_iff.mpr (by omega)⟩⟩
        refine ⟨hpart1, fun m hm hmo ↦ ?_⟩
        by_cases hmL : m < L
        · obtain ⟨t, _⟩ := hmo
          simpa only [sommersTSumB_def, Submodule.coe_subtype, mIdx, show 2 * t + 1 = m by omega]
            using hΦ1 ⟨t, by omega⟩
        · have hm_eq : m = L := by omega
          subst hm_eq
          have hdelta_L1 : sommersDeltaB ν f.1 (L + 1) = 0 := by
            rw [sommersDeltaB_def, ite_eq_left (by change L + 1 = 0 ∨ L < L + 1; omega)]
          have hodd_sum : (∑ i : ν.distinctOddParts,
              if i.1 ∈ ν.oddPartsOddMult then f.1 i else 0) = sommersDeltaB ν f.1 L +
              ∑ j : Fin r, (sommersDeltaB ν f.1 (mIdx j + 1) + sommersDeltaB ν f.1 (mIdx j)) := by
            have hsum := sum_oddSet_eq_sum_Icc Subtype.val Subtype.val_injective ν.oddPartsOddMult
              f.1 1 L (sommersIdxB ν) (sommersDeltaB ν f.1)
              (fun k hk1 hkL ↦ by
                have ho := sommersIdxB_mem ν hk1 hkL
                refine ⟨⟨_, hodd_to_dist ho⟩, rfl, ho, ?_⟩
                rw [sommersDeltaB_def, ite_eq_right (by change ¬ (k = 0 ∨ L < k); omega),
                  dite_eq_left (hodd_to_dist ho)])
              hmono
              (fun x hx ↦ by
                obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hx)
                have hpL : p < L := by rw [hL_eq, ← Finset.length_sort (· ≤ ·)]; exact hp
                refine ⟨p + 1, by omega, by omega, ?_⟩
                rw [sommersIdxB_def, ite_eq_right (by omega : p + 1 ≠ 0), add_tsub_cancel_right,
                  sommersSortedOddB_def, getD_eq_getElem_r hp, hpx])
            have hins : Finset.Icc 1 (2 * r + 1) =
                insert (2 * r + 1) (Finset.Icc 1 (0 + 2 * r)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsum, hL_2r, hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
              sum_Icc_pairs (sommersDeltaB ν f.1) 0 r]; simp only [zero_add, mIdx]
          have hred := sommers_redundant_eq_zero Subtype.val f.1 ν.oddPartsOddMult
            ν.oddPartsEvenMult (fun m a ↦ if m < L then sommersIdxB ν m < a ∧
              a < sommersIdxB ν (m + 1) else sommersIdxB ν L < a) mIdx (sommersDeltaB ν f.1)
            (sommersDeltaB ν f.1 L) hdisj
            (fun i ↦ by
              have hi := (mem_distinctOddParts ν).mp i.2
              exact (Nat.even_or_odd (ν.parts.count i.1)).elim
                (fun hev ↦ Or.inr ((mem_oddPartsEvenMult ν).mpr ⟨hi.1, hi.2, hev⟩))
                (fun hod ↦ Or.inl ((mem_oddPartsOddMult ν).mpr ⟨hi.1, hi.2, hod⟩)))
            (by omega) hmo (fun j ↦ by dsimp only [mIdx]; omega) (fun j ↦ ⟨j.1, rfl⟩)
            (fun j ↦ by dsimp only [mIdx]; omega)
            (fun j1 j2 h ↦ Fin.ext (by dsimp only [mIdx] at h; omega))
            (fun m' hm' hmo' hneL ↦ by
              obtain ⟨s, _⟩ := hmo'; exact ⟨⟨s, by omega⟩, by dsimp only [mIdx]; omega⟩)
            (fun a ha ↦ ⟨_, sommersIntervalB_unique ν ha⟩)
            (fun i ha m hm hme hin ↦ hpart1 i.1 i.2 ha m hm hme hin) hodd_sum
            (fun j ↦ by simpa only [Submodule.coe_subtype] using hΦ1 j)
          rw [(mem_calABSubmodule ν f.1).mp f.2, add_zero] at hred
          rw [hdelta_L1, zero_add, add_comm, sommersTSumB_def]; exact hred
      · refine ⟨fun j ↦ by
            simpa only [sommersTSumB_def, Submodule.coe_subtype] using
              h2 (mIdx j) (by dsimp only [mIdx]; omega) ⟨j.1, rfl⟩,
          fun e ↦ ?_⟩
        have he_ev := (Finset.mem_filter.mp e.2).1
        have := Nat.odd_iff.mp (Finset.mem_filter.mp e.2).2; have := hle_L e.1
        obtain ⟨hm_lt, hm_in, _⟩ := sommersIntervalB_unique ν he_ev
        exact h1 e.1 _ he_ev _ hm_lt (Nat.even_iff.mpr (by omega)) hm_in)
    (fun g hg ↦ by
      have haL_ne_E : aL ∉ E := fun hE ↦ hdisj aL haL_odd (Finset.mem_filter.mp hE).1
      have haL_ne_m1 : ∀ j : Fin r, sommersIdxB ν (mIdx j + 1) ≠ aL := fun j _ ↦ by
        have := hmono (by dsimp only [mIdx]; omega)
          (show mIdx j + 1 < L by dsimp only [mIdx]; omega) le_rfl; omega
      have haL_ne_m0 : ∀ j : Fin r, sommersIdxB ν (mIdx j) ≠ aL := fun j _ ↦ by
        have := hmono (by dsimp only [mIdx]; omega)
          (show mIdx j < L by dsimp only [mIdx]; omega) le_rfl; omega
      let f0 : ν.distinctOddParts → ZMod 2 := fun i ↦
        if i = ⟨aL, haL_mem⟩ then ∑ k : ν.distinctOddParts, g k else g i
      refine ⟨⟨f0, (mem_calABSubmodule ν f0).mpr (sum_balance_eq_zero ⟨aL, haL_mem⟩ g
        (hg ⟨aL, haL_mem⟩ haL_ne_E fun ⟨j, hj⟩ ↦ haL_ne_m1 j hj))⟩,
        fun i hi ↦ ite_eq_right fun heq ↦ ?_⟩
      have hv : i.1 = aL := congrArg Subtype.val heq
      rcases hi with hE | ⟨j, h1⟩ | ⟨j, h0⟩ | hev
      · exact haL_ne_E (hv ▸ hE)
      · exact haL_ne_m1 j (h1.trans hv)
      · exact haL_ne_m0 j (h0.trans hv)
      · exact hdisj aL haL_odd (hv ▸ hev))

/-! ### 2. Exact `finrank` of Hesselink Quotient Modules -/

private lemma collapse_adj_bounds {l lc : List ℕ} {p j : ℕ}
    (hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0)
    (hd1 : lc.getD p 0 = l.getD p 0 - 1) (hd2 : lc.getD (p + 1) 0 = l.getD (p + 1) 0 + 1)
    (hj_lt : l.getD (p + 1) 0 < l.getD p 0) (hp_par : l.getD p 0 % 2 = l.getD (p + 1) 0 % 2)
    (hstep : ∀ i, (lc.getD i 0 = l.getD i 0 - 1 ∧ i % 2 = p % 2 ∧ l.getD (i + 1) 0 < l.getD i 0) ∨
      (lc.getD i 0 = l.getD i 0 + 1 ∧ i % 2 ≠ p % 2 ∧ 0 < i ∧ l.getD i 0 < l.getD (i - 1) 0) ∨
      lc.getD i 0 = l.getD i 0) (hp_val : p = 2 * j ∨ p = 2 * j + 1) :
    0 < lc.getD p 0 ∧ lc.getD p 0 % 2 ≠ l.getD p 0 % 2 ∧
      0 < lc.getD (p + 1) 0 ∧ lc.getD (p + 1) 0 % 2 ≠ l.getD (p + 1) 0 % 2 ∧
      (∀ i < p, lc.getD p 0 < lc.getD i 0) ∧
      (∀ i, p + 1 < i → lc.getD i 0 < lc.getD (p + 1) 0) := by
  refine ⟨by omega, by omega, by omega, by omega, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have := hanti (show i ≤ p by omega)
    rcases hstep i with ⟨hgi, hip, hlt⟩ | ⟨hgi, _, _, _⟩ | hgi
    · have := hanti (show i + 1 ≤ p by rcases hp_val with rfl | rfl <;> omega); omega
    · omega
    · omega
  · have := hanti (show p + 1 ≤ i by omega)
    rcases hstep i with ⟨hgi, _, _⟩ | ⟨hgi, hip, hi0, hlt⟩ | hgi
    · omega
    · have := hanti (show p + 1 ≤ i - 1 by rcases hp_val with rfl | rfl <;> omega); omega
    · omega

private lemma cCollapse_pair_bounds {n k : ℕ} {μ' : (2 * n).Partition}
    (hpol : μ'.IsPolarizationC k) {j : ℕ} (hj : j ∈ collapseIdxC μ' k) :
    let μ := μ'.cCollapse (even_two_mul n)
    (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 ∈ μ.distinctEvenParts ∧
      (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ∈ μ.distinctEvenParts ∧
      (∀ i < 2 * j, (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 < (μ.parts.sort (· ≥ ·)).getD i 0) ∧
      (∀ i, 2 * j + 1 < i →
        (μ.parts.sort (· ≥ ·)).getD i 0 < (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0) := by
  set l := μ'.parts.sort (· ≥ ·); set μ := μ'.cCollapse (even_two_mul n)
  rw [mem_collapseIdxC] at hj
  have hodd0 := hpol.1 (2 * j) (by omega); have hodd1 := hpol.1 (2 * j + 1) (by omega)
  have hb := collapse_adj_bounds (lc := μ.parts.sort (· ≥ ·)) (p := 2 * j) (j := j)
    (fun h ↦ getD_sort_anti_r μ' h)
    (by rw [cCollapse_of_isPolarizationC_getD hpol (2 * j), show 2 * (2 * j / 2) = 2 * j by omega,
          ite_eq_left ⟨by omega, hj.2⟩, ite_eq_left (by omega)])
    (by rw [cCollapse_of_isPolarizationC_getD hpol (2 * j + 1),
          show 2 * ((2 * j + 1) / 2) = 2 * j by omega,
          ite_eq_left ⟨by omega, hj.2⟩, ite_eq_right (by omega)])
    hj.2 (by omega) (fun i ↦ by
      rw [cCollapse_of_isPolarizationC_getD hpol i]; split_ifs with hci hi0
      · exact Or.inl ⟨rfl, by omega, by have := hci.2; rwa [show 2 * (i / 2) = i by omega] at this⟩
      · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by
          have := hci.2
          rwa [show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega] at this⟩)
      · exact Or.inr (Or.inr rfl)) (Or.inl rfl)
  exact ⟨(mem_distinctEvenParts μ).mpr
      ⟨mem_parts_of_getD_pos_r μ hb.1, Nat.even_iff.mpr (by omega)⟩,
    (mem_distinctEvenParts μ).mpr
      ⟨mem_parts_of_getD_pos_r μ hb.2.2.1, Nat.even_iff.mpr (by omega)⟩,
    hb.2.2.2.2⟩

private lemma bCollapse_pair_bounds {n k : ℕ} {ν' : (2 * n + 1).Partition}
    (hpol : ν'.IsPolarizationB k) {j : ℕ} (hj : j ∈ collapseIdxB ν' k) :
    let ν := ν'.bCollapse
    (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 ∈ ν.distinctOddParts ∧
      (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 ∈ ν.distinctOddParts ∧
      (∀ i < 2 * j + 1,
        (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 < (ν.parts.sort (· ≥ ·)).getD i 0) ∧
      (∀ i, 2 * j + 2 < i →
        (ν.parts.sort (· ≥ ·)).getD i 0 < (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0) := by
  set l := ν'.parts.sort (· ≥ ·); set ν := ν'.bCollapse; rw [mem_collapseIdxB] at hj
  have h22 : 2 * j + 1 + 1 = 2 * j + 2 := by omega
  have hev1 : l.getD (2 * j + 1) 0 % 2 = 0 := hpol.2 (2 * j + 1) (by omega)
  have hev2 : l.getD (2 * j + 2) 0 % 2 = 0 := hpol.2 (2 * j + 2) (by omega)
  have hb := collapse_adj_bounds (lc := ν.parts.sort (· ≥ ·)) (p := 2 * j + 1) (j := j)
    (fun h ↦ getD_sort_anti_r ν' h)
    (by rw [bCollapse_of_isPolarizationB_getD hpol (2 * j + 1),
          show 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 by omega,
          show 2 * ((2 * j + 1 - 1) / 2) + 2 = 2 * j + 2 by omega,
          ite_eq_left ⟨by omega, hj.2⟩, ite_eq_left (by omega)])
    (by rw [h22, bCollapse_of_isPolarizationB_getD hpol (2 * j + 2),
          show 2 * ((2 * j + 2 - 1) / 2) + 1 = 2 * j + 1 by omega,
          show 2 * ((2 * j + 2 - 1) / 2) + 2 = 2 * j + 2 by omega,
          ite_eq_left ⟨by omega, hj.2⟩, ite_eq_right (by omega)])
    (h22.symm ▸ hj.2) (by rw [h22]; exact hev1.trans hev2.symm) (fun i ↦ by
      rw [bCollapse_of_isPolarizationB_getD hpol i]; split_ifs with hci hi1
      · exact Or.inl ⟨rfl, by omega, by
          have := hci.2; rwa [show 2 * ((i - 1) / 2) + 1 = i by omega,
            show 2 * ((i - 1) / 2) + 2 = i + 1 by omega] at this⟩
      · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by
          have := hci.2; rwa [show 2 * ((i - 1) / 2) + 1 = i - 1 by omega,
            show 2 * ((i - 1) / 2) + 2 = i by omega] at this⟩)
      · exact Or.inr (Or.inr rfl)) (Or.inr rfl)
  rw [h22] at hb
  have hne1 : (ν.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 ≠ l.getD (2 * j + 1) 0 % 2 := hb.2.1
  have hne2 : (ν.parts.sort (· ≥ ·)).getD (2 * j + 2) 0 % 2 ≠ l.getD (2 * j + 2) 0 % 2 := hb.2.2.2.1
  exact ⟨(mem_distinctOddParts ν).mpr ⟨mem_parts_of_getD_pos_r ν hb.1, Nat.odd_iff.mpr (by omega)⟩,
    (mem_distinctOddParts ν).mpr ⟨mem_parts_of_getD_pos_r ν hb.2.2.1, Nat.odd_iff.mpr (by omega)⟩,
    hb.2.2.2.2⟩

private lemma collapse_pairs_disjoint {I : Finset ℕ} {f : ℕ → ℕ} {s : ℕ}
    (hanti : ∀ {a b}, a ≤ b → f b ≤ f a)
    (hlo : ∀ j : I, ∀ i < 2 * j.1 + s, f (2 * j.1 + s) < f i)
    (hhi : ∀ j : I, ∀ i, 2 * j.1 + s + 1 < i → f i < f (2 * j.1 + s + 1)) :
    (∀ j₁ j₂ : I, f (2 * j₁.1 + s) = f (2 * j₂.1 + s) → j₁ = j₂) ∧
      (∀ j₁ j₂ : I, j₁ ≠ j₂ → f (2 * j₁.1 + s) ≠ f (2 * j₂.1 + s + 1)) :=
  ⟨fun j₁ j₂ heq ↦ by_contra fun hne ↦ by
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hlt
      · have := hlo j₂ (2 * j₁.1 + s) (by omega); omega
      · have := hlo j₁ (2 * j₂.1 + s) (by omega); omega,
   fun j₁ j₂ hne heq ↦ by
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hlt
      · have := hhi j₁ (2 * j₂.1 + s + 1) (by omega)
        have := hanti (show 2 * j₁.1 + s ≤ 2 * j₁.1 + s + 1 by omega); omega
      · have := hhi j₂ (2 * j₁.1 + s) (by omega); omega⟩

/-- Unified `finrank` proof for Hesselink submodules `A_P` and `A_{{}^L P}`. -/
private lemma hesselink_finrank_engine {α : Type*} (val : α → ℕ)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (toFun : V →ₗ[ZMod 2] (α → ZMod 2)) {I : Finset ℕ} {H : Submodule (ZMod 2) V}
    (a1 a2 : I → α)
    (hmem_H : ∀ v : V, v ∈ H ↔ ∀ j : I,
      if val (a1 j) = val (a2 j) then toFun v (a1 j) = 0 else toFun v (a1 j) = toFun v (a2 j))
    (ha1_inj : ∀ j₁ j₂ : I, val (a1 j₁) = val (a1 j₂) → j₁ = j₂)
    (ha1_ne_a2 : ∀ j₁ j₂ : I, j₁ ≠ j₂ → val (a1 j₁) ≠ val (a2 j₂))
    (hlift : ∀ (g : α → ZMod 2), (∀ i, (¬ ∃ j : I, a1 j = i) → g i = 0) →
      ∃ v : V, ∀ j : I, toFun v (a1 j) = g (a1 j) ∧ toFun v (a2 j) = g (a2 j)) :
    Module.finrank (ZMod 2) (V ⧸ H) = I.card := by
  classical
  let Ψ : V →ₗ[ZMod 2] (I → ZMod 2) :=
    { toFun := fun v j ↦ if val (a1 j) = val (a2 j) then toFun v (a1 j)
        else toFun v (a1 j) + toFun v (a2 j)
      map_add' := fun x y ↦ funext fun j ↦ by simp only [map_add, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c x ↦ funext fun j ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hker : LinearMap.ker Ψ = H := by
    ext v; rw [LinearMap.mem_ker, hmem_H]
    refine ⟨fun hΨ j ↦ ?_, fun hv ↦ funext fun j ↦ ?_⟩
    · have hval : Ψ v j = 0 := congrFun hΨ j
      dsimp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk] at hval; split_ifs with heq
      · rwa [ite_eq_left heq] at hval
      · rw [ite_eq_right heq] at hval; exact zmod2_eq_of_add_eq_zero hval
    · have hj := hv j; dsimp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with heq
      · rwa [ite_eq_left heq] at hj
      · rw [ite_eq_right heq] at hj; rw [hj, zmod2_add_self]
  have hsurj : Function.Surjective Ψ := fun u ↦ by
    let g : α → ZMod 2 := fun i ↦
      if hex : ∃ j : I, a1 j = i then u (Classical.choose hex) else 0
    obtain ⟨v, hv⟩ := hlift g (fun i h ↦ dite_eq_right h)
    refine ⟨v, funext fun j ↦ ?_⟩
    have hg1 : g (a1 j) = u j := by
      dsimp only [g]; rw [dite_eq_left ⟨j, rfl⟩]
      exact congrArg u (ha1_inj _ _ (congrArg val (Classical.choose_spec
        (⟨j, rfl⟩ : ∃ j' : I, a1 j' = a1 j))))
    dsimp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]; rw [(hv j).1, (hv j).2, hg1]
    split_ifs with heq
    · rfl
    · rw [show g (a2 j) = 0 from dite_eq_right fun ⟨j', hj'⟩ ↦
        (eq_or_ne j' j).elim (fun hjj ↦ heq (congrArg val (hjj ▸ hj')))
          (fun hjj ↦ ha1_ne_a2 j' j hjj (congrArg val hj')), add_zero]
  rw [finrank_quot_of_ker_surj Ψ hker hsurj, Module.finrank_pi, Fintype.card_coe]

/-- Exact $\mathbb{F}_2$-rank of $\mathcal{A}(\mathcal{O}_{(\mu')_C}) / \mathcal{A}_P$ in type $C_n$
(`thm:nilp-sommers-in-hesselink`(2)). -/
theorem finrank_quotient_hesselinkSubmoduleC {n k : ℕ} {μ' : (2 * n).Partition}
    (hpol : μ'.IsPolarizationC k) :
    Module.finrank (ZMod 2) ((μ'.cCollapse (even_two_mul n)).CalAC ⧸ hesselinkSubmoduleC μ' k) =
      (collapseIdxC μ' k).card := by
  classical set μ := μ'.cCollapse (even_two_mul n)
  let a1 : collapseIdxC μ' k → μ.distinctEvenParts := fun j ↦
    ⟨(μ.parts.sort (· ≥ ·)).getD (2 * j.1) 0, (cCollapse_pair_bounds hpol j.2).1⟩
  let a2 : collapseIdxC μ' k → μ.distinctEvenParts := fun j ↦
    ⟨(μ.parts.sort (· ≥ ·)).getD (2 * j.1 + 1) 0, (cCollapse_pair_bounds hpol j.2).2.1⟩
  have hdisj := collapse_pairs_disjoint (I := collapseIdxC μ' k)
    (f := fun t ↦ (μ.parts.sort (· ≥ ·)).getD t 0) (s := 0) (fun h ↦ getD_sort_anti_r μ h)
    (fun j ↦ (cCollapse_pair_bounds hpol j.2).2.2.1)
    (fun j ↦ (cCollapse_pair_bounds hpol j.2).2.2.2)
  exact hesselink_finrank_engine (V := μ.CalAC) Subtype.val LinearMap.id a1 a2
    (fun f ↦ by
      rw [mem_hesselinkSubmoduleC_iff]; refine ⟨fun hf j ↦ ?_, fun hf j hj ↦ ?_⟩
      · have hj := hf j.1 j.2; dsimp only at hj
        rwa [dite_eq_left (a1 j).2, dite_eq_left (a2 j).2] at hj
      · dsimp only; rw [dite_eq_left (a1 ⟨j, hj⟩).2, dite_eq_left (a2 ⟨j, hj⟩).2]; exact hf ⟨j, hj⟩)
    hdisj.1 hdisj.2 (fun g _ ↦ ⟨g, fun _ ↦ ⟨rfl, rfl⟩⟩)

/-- Exact $\mathbb{F}_2$-rank of $\mathcal{A}(\mathcal{O}_{(\nu')_B}) / \mathcal{A}_{{}^L P}$ in
type $B_n$ (`thm:nilp-sommers-in-hesselink`(2)). -/
theorem finrank_quotient_hesselinkSubmoduleB {n k : ℕ} {ν' : (2 * n + 1).Partition}
    (hpol : ν'.IsPolarizationB k) :
    Module.finrank (ZMod 2) (ν'.bCollapse.calABSubmodule ⧸ hesselinkSubmoduleB ν' k) =
      (collapseIdxB ν' k).card := by
  classical set ν := ν'.bCollapse
  let a1 : collapseIdxB ν' k → ν.distinctOddParts := fun j ↦
    ⟨(ν.parts.sort (· ≥ ·)).getD (2 * j.1 + 1) 0, (bCollapse_pair_bounds hpol j.2).1⟩
  let a2 : collapseIdxB ν' k → ν.distinctOddParts := fun j ↦
    ⟨(ν.parts.sort (· ≥ ·)).getD (2 * j.1 + 2) 0, (bCollapse_pair_bounds hpol j.2).2.1⟩
  have hdisj := collapse_pairs_disjoint (I := collapseIdxB ν' k)
    (f := fun t ↦ (ν.parts.sort (· ≥ ·)).getD t 0) (s := 1) (fun h ↦ getD_sort_anti_r ν h)
    (fun j ↦ (bCollapse_pair_bounds hpol j.2).2.2.1)
    (fun j ↦ (bCollapse_pair_bounds hpol j.2).2.2.2)
  set d0 := (ν.parts.sort (· ≥ ·)).getD 0 0
  have hd0_odd : d0 % 2 = 1 := by
    dsimp only [d0]; rw [bCollapse_of_isPolarizationB_getD hpol 0, ite_eq_right (by omega)]
    exact hpol.1 0 (by omega)
  have hd0_mem : d0 ∈ ν.distinctOddParts :=
    (mem_distinctOddParts ν).mpr ⟨mem_parts_of_getD_pos_r ν (by omega), Nat.odd_iff.mpr hd0_odd⟩
  exact hesselink_finrank_engine (V := ν.calABSubmodule) Subtype.val ν.calABSubmodule.subtype a1 a2
    (fun f ↦ by
      rw [mem_hesselinkSubmoduleB_iff]; refine ⟨fun hf j ↦ ?_, fun hf j hj ↦ ?_⟩
      · have hj := hf j.1 j.2; dsimp only at hj
        rwa [dite_eq_left (a1 j).2, dite_eq_left (a2 j).2] at hj
      · dsimp only; rw [dite_eq_left (a1 ⟨j, hj⟩).2, dite_eq_left (a2 ⟨j, hj⟩).2]; exact hf ⟨j, hj⟩)
    hdisj.1 hdisj.2 (fun g hg ↦ by
      have ha1_lt : ∀ j, (a1 j).1 < d0 :=
        fun j ↦ (bCollapse_pair_bounds hpol j.2).2.2.1 0 (by omega)
      have ha2_lt : ∀ j, (a2 j).1 < d0 := fun j ↦ by
        have hle := getD_sort_anti_r ν (show 2 * j.1 + 1 ≤ 2 * j.1 + 2 by omega)
        have := ha1_lt j; change (a2 j).1 ≤ (a1 j).1 at hle; omega
      let f0 : ν.distinctOddParts → ZMod 2 := fun i ↦
        if i = ⟨d0, hd0_mem⟩ then ∑ t : ν.distinctOddParts, g t else g i
      exact ⟨⟨f0, (mem_calABSubmodule ν f0).mpr (sum_balance_eq_zero ⟨d0, hd0_mem⟩ g
          (hg ⟨d0, hd0_mem⟩ fun ⟨j, hj⟩ ↦ (ha1_lt j).ne (congrArg Subtype.val hj)))⟩,
        fun j ↦ ⟨ite_eq_right (fun h ↦ (ha1_lt j).ne (congrArg Subtype.val h)),
          ite_eq_right (fun h ↦ (ha2_lt j).ne (congrArg Subtype.val h))⟩⟩)

/-! ### 3. Quotient-Module Linear Equivalences (`thm:nilp-sommers-in-hesselink`(2)–(3)) -/

/-- **Sommers–Hesselink quotient-module splitting (`thm:nilp-sommers-in-hesselink`(2)–(3))**:
both $\mathcal{A}(\mathcal{O}) / K(\mathcal{O})$ and
$\mathcal{A}({}^S\mathcal{O}) / K({}^S\mathcal{O})$ are $\mathbb{F}_2$-linearly isomorphic to
$(\mathcal{A}(\mathcal{O}) / \mathcal{A}_P) \times
(\mathcal{A}({}^S\mathcal{O}) / \mathcal{A}_{{}^L P})$. -/
theorem sommersQuotient_linearEquiv_prod {n k : ℕ} {μ' : (2 * n).Partition}
    (hpol : μ'.IsPolarizationC k) :
    let μ := μ'.cCollapse (even_two_mul n); let ν' := dualPolarizationC μ' k
    Nonempty ((μ.CalAC ⧸ μ.sommersKernelC) ≃ₗ[ZMod 2]
        (μ.CalAC ⧸ hesselinkSubmoduleC μ' k) ×
        (ν'.bCollapse.calABSubmodule ⧸ hesselinkSubmoduleB ν' k)) ∧
      Nonempty ((ν'.bCollapse.calABSubmodule ⧸ ν'.bCollapse.sommersKernelB) ≃ₗ[ZMod 2]
        (μ.CalAC ⧸ hesselinkSubmoduleC μ' k) ×
        (ν'.bCollapse.calABSubmodule ⧸ hesselinkSubmoduleB ν' k)) := by
  set μ := μ'.cCollapse (even_two_mul n); set ν' := dualPolarizationC μ' k
  have hpolB := isPolarizationB_dualPolarizationC hpol
  have hspC := (isRichardsonTypeC_cCollapse_of_isPolarizationC hpol).isSpecialTypeC
  have hspB := (isRichardsonTypeB_bCollapse_of_isPolarizationB hpolB).isSpecialTypeB
  have hqC := lusztigQuotientRankC_cCollapse_eq_add_collapseIdx hpol
  have hqS : ν'.bCollapse.lusztigQuotientRankB = μ.lusztigQuotientRankC := by
    have h := lusztigQuotientRankB_springerDual hspC
    rwa [springerDual_cCollapse_of_isPolarizationC hpol] at h
  refine ⟨⟨LinearEquiv.ofFinrankEq _ _ ?_⟩, ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩⟩
  · rw [finrank_quotient_sommersKernelC μ hspC, Module.finrank_prod,
      finrank_quotient_hesselinkSubmoduleC hpol, finrank_quotient_hesselinkSubmoduleB hpolB, hqC]
  · rw [finrank_quotient_sommersKernelB ν'.bCollapse hspB, Module.finrank_prod,
      finrank_quotient_hesselinkSubmoduleC hpol, finrank_quotient_hesselinkSubmoduleB hpolB,
      hqS, hqC]

private lemma finrank_quotient_comap_of_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {K H : Submodule (ZMod 2) V} (hle : K ≤ H) :
    Module.finrank (ZMod 2) (H ⧸ K.comap H.subtype) + Module.finrank (ZMod 2) (V ⧸ H) =
      Module.finrank (ZMod 2) (V ⧸ K) := by
  have := Submodule.finrank_quotient_add_finrank K
  have := Submodule.finrank_quotient_add_finrank H
  have := Submodule.finrank_quotient_add_finrank (K.comap H.subtype)
  have he := LinearEquiv.ofInjective (H.subtype.comp (K.comap H.subtype).subtype)
    ((Submodule.subtype_injective H).comp (Submodule.subtype_injective _))
  have hr : LinearMap.range (H.subtype.comp (K.comap H.subtype).subtype) = K := by
    ext x; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨⟨x, hle hx⟩, hx⟩, rfl⟩⟩
  have := he.finrank_eq; rw [hr] at this; omega

/-- Exact $\mathbb{F}_2$-rank of $\mathcal{A}_P / K(\mathcal{O})$ in type $C_n$. -/
theorem finrank_hesselinkC_quotient_sommersKernelC {n k : ℕ} {μ' : (2 * n).Partition}
    (hpol : μ'.IsPolarizationC k) :
    let μ := μ'.cCollapse (even_two_mul n)
    Module.finrank (ZMod 2) ((hesselinkSubmoduleC μ' k) ⧸
      (μ.sommersKernelC.comap (hesselinkSubmoduleC μ' k).subtype)) =
      (collapseIdxB (dualPolarizationC μ' k) k).card := by
  have hspC := (isRichardsonTypeC_cCollapse_of_isPolarizationC hpol).isSpecialTypeC
  have hadd := finrank_quotient_comap_of_le (sommersKernelC_le_hesselinkSubmoduleC hpol)
  rw [finrank_quotient_hesselinkSubmoduleC hpol, finrank_quotient_sommersKernelC _ hspC,
    lusztigQuotientRankC_cCollapse_eq_add_collapseIdx hpol] at hadd; omega

/-- Exact $\mathbb{F}_2$-rank of $\mathcal{A}_{{}^L P} / K({}^S\mathcal{O})$ in type $B_n$. -/
theorem finrank_hesselinkB_quotient_sommersKernelB {n k : ℕ} {μ' : (2 * n).Partition}
    (hpol : μ'.IsPolarizationC k) :
    let ν' := dualPolarizationC μ' k
    Module.finrank (ZMod 2) ((hesselinkSubmoduleB ν' k) ⧸
      (ν'.bCollapse.sommersKernelB.comap (hesselinkSubmoduleB ν' k).subtype)) =
      (collapseIdxC μ' k).card := by
  have hpolB := isPolarizationB_dualPolarizationC hpol
  have hspC := (isRichardsonTypeC_cCollapse_of_isPolarizationC hpol).isSpecialTypeC
  have hspB := (isRichardsonTypeB_bCollapse_of_isPolarizationB hpolB).isSpecialTypeB
  have hadd := finrank_quotient_comap_of_le (sommersKernelB_le_hesselinkSubmoduleB hpolB)
  have hS := lusztigQuotientRankB_springerDual hspC
  rw [springerDual_cCollapse_of_isPolarizationC hpol] at hS
  rw [finrank_quotient_hesselinkSubmoduleB hpolB, finrank_quotient_sommersKernelB _ hspB,
    hS, lusztigQuotientRankC_cCollapse_eq_add_collapseIdx hpol] at hadd; omega

/-! ### 4. Positive and Negative Non-Vacuity Witnesses -/

private lemma sort_of_list_sortedGE {l : List ℕ} (hs : l.SortedGE) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  (show ((l : Multiset ℕ).sort (· ≥ ·)).Perm l by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) (Multiset.pairwise_sort _ (· ≥ ·)) hs.pairwise

private def part31 : (2 * 2).Partition := ⟨([3, 1] : List ℕ), by decide, by decide⟩

private def part41 : (2 * 2 + 1).Partition := ⟨([4, 1] : List ℕ), by decide, by decide⟩

private def part311 : (2 * 2 + 1).Partition := ⟨([3, 1, 1] : List ℕ), by decide, by decide⟩

private lemma part31_isPolarizationC : part31.IsPolarizationC 1 := by
  rw [isPolarizationC_def, show part31.parts.sort (· ≥ ·) = [3, 1] from
    sort_of_list_sortedGE (by decide)]
  exact ⟨fun i hi ↦ by interval_cases i <;> decide,
    fun i hi ↦ by rw [getD_eq_zero_of_le_r (by simp; omega)]⟩

private lemma part311_isPolarizationB : part311.IsPolarizationB 1 := by
  rw [isPolarizationB_def, show part311.parts.sort (· ≥ ·) = [3, 1, 1] from
    sort_of_list_sortedGE (by decide)]
  exact ⟨fun i hi ↦ by interval_cases i <;> decide,
    fun i hi ↦ by rw [getD_eq_zero_of_le_r (by simp; omega)]⟩

private lemma part31_not_specialC : ¬ part31.IsSpecialTypeC := fun h ↦
  absurd (show Even 1 from h.2.1 3 (by decide)) (by decide)

private lemma part41_not_specialB : ¬ part41.IsSpecialTypeB := fun h ↦
  absurd (show Even 1 from h.2.1 4 (by decide)) (by decide)

/-- Non-vacuity and non-tautology witness for `IsSpecialTypeC`. -/
theorem exists_isSpecialTypeC_and_not :
    (∃ μ : (2 * 2).Partition, μ.IsSpecialTypeC) ∧ (∃ μ : (2 * 2).Partition, ¬ μ.IsSpecialTypeC) :=
  ⟨⟨_, (isRichardsonTypeC_cCollapse_of_isPolarizationC part31_isPolarizationC).isSpecialTypeC⟩,
   ⟨part31, part31_not_specialC⟩⟩

/-- Non-vacuity and non-tautology witness for `IsSpecialTypeB`. -/
theorem exists_isSpecialTypeB_and_not :
    (∃ ν : (2 * 2 + 1).Partition, ν.IsSpecialTypeB) ∧
      (∃ ν : (2 * 2 + 1).Partition, ¬ ν.IsSpecialTypeB) :=
  ⟨⟨_, (isRichardsonTypeB_bCollapse_of_isPolarizationB part311_isPolarizationB).isSpecialTypeB⟩,
   ⟨part41, part41_not_specialB⟩⟩

/-- Non-vacuity and non-tautology witness for `IsRigidSpecialTypeC` (`[1, 1]` vs `[2]`). -/
theorem exists_isRigidSpecialTypeC_and_not :
    (∃ μ : (2 * 1).Partition, μ.IsRigidSpecialTypeC) ∧
      (∃ μ : (2 * 1).Partition, ¬ μ.IsRigidSpecialTypeC) :=
  ⟨⟨⟨([1, 1] : List ℕ), by decide, by decide⟩, by
      rw [isRigidSpecialTypeC_iff, sort_of_list_sortedGE (l := [1, 1]) (by decide)]
      intro a _ hale; obtain rfl : a = 1 := by simp at hale; omega
      exact ⟨⟨1, rfl⟩, le_rfl, fun h ↦ absurd h (by decide)⟩⟩,
   ⟨⟨([2] : List ℕ), by decide, by decide⟩, fun h ↦ by
      rw [isRigidSpecialTypeC_iff, sort_of_list_sortedGE (l := [2]) (by decide)] at h
      have h1 := (h 1 le_rfl (by simp)).2.1; change 2 ≤ 0 at h1; omega⟩⟩

/-- Non-vacuity and non-tautology witness for `IsRigidSpecialTypeB` (`[1, 1, 1]` vs `[3]`). -/
theorem exists_isRigidSpecialTypeB_and_not :
    (∃ ν : (2 * 1 + 1).Partition, ν.IsRigidSpecialTypeB) ∧
      (∃ ν : (2 * 1 + 1).Partition, ¬ ν.IsRigidSpecialTypeB) :=
  ⟨⟨⟨([1, 1, 1] : List ℕ), by decide, by decide⟩, by
      rw [isRigidSpecialTypeB_iff, sort_of_list_sortedGE (l := [1, 1, 1]) (by decide)]
      exact ⟨by simp, ⟨1, rfl⟩, fun a _ hale ↦ by simp at hale; omega⟩⟩,
   ⟨⟨([3] : List ℕ), by decide, by decide⟩, fun h ↦ by
      rw [isRigidSpecialTypeB_iff, sort_of_list_sortedGE (l := [3]) (by decide)] at h
      have h1 := (h.2.2 1 le_rfl (by simp)).2.1; change 2 ≤ 0 at h1; omega⟩⟩

/-- Non-vacuity and non-tautology witness for `IsRichardsonTypeC`. -/
theorem exists_isRichardsonTypeC_and_not :
    (∃ μ : (2 * 2).Partition, μ.IsRichardsonTypeC) ∧
      (∃ μ : (2 * 2).Partition, ¬ μ.IsRichardsonTypeC) :=
  ⟨⟨_, isRichardsonTypeC_cCollapse_of_isPolarizationC part31_isPolarizationC⟩,
   ⟨part31, fun h ↦ part31_not_specialC h.isSpecialTypeC⟩⟩

/-- Non-vacuity and non-tautology witness for `IsRichardsonTypeB`. -/
theorem exists_isRichardsonTypeB_and_not :
    (∃ ν : (2 * 2 + 1).Partition, ν.IsRichardsonTypeB) ∧
      (∃ ν : (2 * 2 + 1).Partition, ¬ ν.IsRichardsonTypeB) :=
  ⟨⟨_, isRichardsonTypeB_bCollapse_of_isPolarizationB part311_isPolarizationB⟩,
   ⟨part41, fun h ↦ part41_not_specialB h.isSpecialTypeB⟩⟩

/-- Non-vacuity and non-tautology witness for `IsPolarizationC` at `k = 1`. -/
theorem exists_isPolarizationC_and_not :
    (∃ μ' : (2 * 2).Partition, μ'.IsPolarizationC 1) ∧
      (∃ μ' : (2 * 2).Partition, ¬ μ'.IsPolarizationC 1) :=
  ⟨⟨part31, part31_isPolarizationC⟩, ⟨⟨([2, 2] : List ℕ), by decide, by decide⟩, fun h ↦ by
    have h0 := h.1 0 (by omega); rw [sort_of_list_sortedGE (l := [2, 2]) (by decide)] at h0
    simp at h0⟩⟩

/-- Non-vacuity and non-tautology witness for `IsPolarizationB` at `k = 1`. -/
theorem exists_isPolarizationB_and_not :
    (∃ ν' : (2 * 2 + 1).Partition, ν'.IsPolarizationB 1) ∧
      (∃ ν' : (2 * 2 + 1).Partition, ¬ ν'.IsPolarizationB 1) :=
  ⟨⟨part311, part311_isPolarizationB⟩, ⟨⟨([2, 2, 1] : List ℕ), by decide, by decide⟩, fun h ↦ by
    have h0 := h.1 0 (by omega); rw [sort_of_list_sortedGE (l := [2, 2, 1]) (by decide)] at h0
    simp at h0⟩⟩

end Nat.Partition
