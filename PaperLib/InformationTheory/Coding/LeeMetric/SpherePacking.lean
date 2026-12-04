/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.LeeMetric.Basic

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lee Spheres, Balls, Perfect Lee Codes, and Lattice Tilings

This module develops sphere packing and tilings in the Lee metric over both finite modular
alphabets `ι → ZMod q` and integer lattices `ι → ℤ`:

1. **Modular Lee spheres, balls, and perfect codes (`InformationTheory.Coding`)**:
   `leeSphere`, `leeBall`, exact radius-1 ball cardinality `card_leeBall_one` (`2 * |ι| + 1` for
   `q ≥ 3`), the perfect Lee code predicate `IsLeePerfectCode`, sphere-packing cardinality law
   `natCard_mul_card_leeBall_eq_of_isLeePerfectCode`, and minimum Lee distance lower bound `≥ 3`
   for nontrivial radius-1 perfect Lee codes.
2. **Integer `ℓ₁`/Lee metric and lattice tilings**:
   `intLeeNorm`, `intLeeDist`, `intLeeBall`, `IsIntLeePerfectCode`, `IsIntLeeLatticeTiling`,
   radius-1 integer ball cardinality `natCard_intLeeBall_one`, and coset-index identity
   `index_eq_natCard_intLeeBall_of_isIntLeeLatticeTiling`.
-/

public section

namespace InformationTheory.Coding

open Finset Function

/-! ### 1. Modular Lee Spheres, Balls, and Perfect Lee Codes -/

section ModularBalls

variable {q : ℕ} {ι : Type*} [Fintype ι] [NeZero q]

/-- The Lee sphere of radius `r` centered at `x : ι → ZMod q`. -/
@[expose] noncomputable def leeSphere (x : ι → ZMod q) (r : ℕ) : Finset (ι → ZMod q) := by
  classical exact Finset.univ.filter fun y ↦ leeDist x y = r

/-- The closed Lee ball of radius `r` centered at `x : ι → ZMod q`. -/
@[expose] noncomputable def leeBall (x : ι → ZMod q) (r : ℕ) : Finset (ι → ZMod q) := by
  classical exact Finset.univ.filter fun y ↦ leeDist x y ≤ r

@[simp]
theorem mem_leeSphere {x y : ι → ZMod q} {r : ℕ} :
    y ∈ leeSphere x r ↔ leeDist x y = r := by
  classical rw [leeSphere]; simp

@[simp]
theorem mem_leeBall {x y : ι → ZMod q} {r : ℕ} :
    y ∈ leeBall x r ↔ leeDist x y ≤ r := by
  classical rw [leeBall]; simp

theorem leeSphere_def [DecidableEq ι] (x : ι → ZMod q) (r : ℕ) :
    leeSphere x r = Finset.univ.filter fun y ↦ leeDist x y = r := by
  ext y; simp

theorem leeBall_def [DecidableEq ι] (x : ι → ZMod q) (r : ℕ) :
    leeBall x r = Finset.univ.filter fun y ↦ leeDist x y ≤ r := by
  ext y; simp

@[simp]
theorem leeSphere_zero (x : ι → ZMod q) : leeSphere x 0 = {x} := by
  ext y; rw [mem_leeSphere, Finset.mem_singleton, leeDist_eq_zero_iff, eq_comm]

@[simp]
theorem leeBall_zero (x : ι → ZMod q) : leeBall x 0 = {x} := by
  ext y; rw [mem_leeBall, Finset.mem_singleton, Nat.le_zero, leeDist_eq_zero_iff, eq_comm]

theorem self_mem_leeBall (x : ι → ZMod q) (r : ℕ) : x ∈ leeBall x r := by
  simp

theorem pairwiseDisjoint_leeSphere (x : ι → ZMod q) (s : Set ℕ) :
    s.PairwiseDisjoint (leeSphere x) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦
    hne ((mem_leeSphere.mp hy₁).symm.trans (mem_leeSphere.mp hy₂))

theorem leeBall_eq_biUnion_leeSphere (x : ι → ZMod q) (r : ℕ) :
    leeBall x r = (Finset.range (r + 1)).biUnion (leeSphere x) := by
  ext y
  rw [mem_leeBall, Finset.mem_biUnion]
  simp only [Finset.mem_range, mem_leeSphere]
  exact ⟨fun h ↦ ⟨leeDist x y, Nat.lt_succ_of_le h, rfl⟩,
    fun ⟨_, hk, heq⟩ ↦ heq ▸ Nat.le_of_lt_succ hk⟩

theorem card_leeBall_eq_card_zero (x : ι → ZMod q) (r : ℕ) :
    (leeBall x r).card = (leeBall (0 : ι → ZMod q) r).card := by
  refine Finset.card_bij (fun y _ ↦ y - x) ?_ ?_ ?_
  · intro y hy
    rw [mem_leeBall] at hy ⊢
    rw [leeDist_def, zero_sub, leeNorm_neg]
    have hc : leeDist x y = leeNorm (y - x) := by
      rw [leeDist_def, ← leeNorm_neg, neg_sub]
    exact hc ▸ hy
  · intro y₁ _ y₂ _ h
    exact sub_left_injective h
  · intro z hz
    refine ⟨z + x, mem_leeBall.mpr ?_, add_sub_cancel_right z x⟩
    rw [mem_leeBall, leeDist_def, zero_sub, leeNorm_neg] at hz
    have hc : leeDist x (z + x) = leeNorm z := by
      rw [leeDist_def, ← leeNorm_neg, neg_sub, add_sub_cancel_right]
    exact hc.symm ▸ hz

private lemma zmod_leeWeight_eq_one_iff {q : ℕ} (hq : 3 ≤ q) (a : ZMod q) :
    ZMod.leeWeight a = 1 ↔ a = 1 ∨ a = -1 := by
  have : NeZero q := ⟨by omega⟩
  constructor
  · intro h
    rw [ZMod.leeWeight_def] at h
    have hlt := a.val_lt
    rcases min_eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩
    · left
      rw [← ZMod.natCast_zmod_val a, ha]
      simp
    · right
      have hval : a.val = q - 1 := by omega
      apply neg_injective.eq_iff.mp
      rw [neg_neg, ← ZMod.natCast_zmod_val (-a), ZMod.neg_val]
      have ha0 : a ≠ 0 := by rintro rfl; simp at hval; omega
      simp [ha0, hval, show q - (q - 1) = 1 by omega]
  · rintro (rfl | rfl)
    · exact ZMod.leeWeight_one (by omega)
    · rw [ZMod.leeWeight_neg, ZMod.leeWeight_one (by omega)]

private lemma zmod_one_ne_neg_one {q : ℕ} (hq : 3 ≤ q) : (1 : ZMod q) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod q) = 0 := by
    calc (2 : ZMod q) = 1 + 1 := by ring
      _ = -1 + 1 := by rw [← h]
      _ = 0 := by ring
  have hval := congrArg ZMod.val h2
  have : Fact (1 < q) := ⟨by omega⟩
  rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
  omega

/-- For `3 ≤ q`, the closed Lee ball of radius `1` centered at any `x : ι → ZMod q` has
cardinality `2 * Fintype.card ι + 1`. -/
theorem card_leeBall_one (hq : 3 ≤ q) (x : ι → ZMod q) :
    (leeBall x 1).card = 2 * Fintype.card ι + 1 := by
  classical
  have h10 : (1 : ZMod q) ≠ 0 := by
    have : Fact (1 < q) := ⟨by omega⟩
    exact one_ne_zero
  have hn10 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr h10
  have h1n1 : (1 : ZMod q) ≠ -1 := zmod_one_ne_neg_one hq
  let f : Unit ⊕ (ι ⊕ ι) → (ι → ZMod q) := Sum.elim
    (fun _ ↦ x)
    (Sum.elim (fun i ↦ x + Pi.single i 1) (fun i ↦ x - Pi.single i 1))
  have hinj : Function.Injective f := by
    rintro (⟨⟩ | (i | i)) (⟨⟩ | (j | j)) h <;> dsimp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · rfl
    · exfalso
      have hi := congrFun h j
      simp only [Pi.add_apply, Pi.single_eq_same] at hi
      exact h10 (by linear_combination -hi)
    · exfalso
      have hi := congrFun h j
      simp only [Pi.sub_apply, Pi.single_eq_same] at hi
      exact hn10 (by linear_combination -hi)
    · exfalso
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.single_eq_same] at hi
      exact h10 (by linear_combination hi)
    · congr 2
      by_contra hij
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hi
      exact h10 (by linear_combination hi)
    · exfalso
      by_cases hij : i = j
      · subst hij
        have hi := congrFun h i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hi
        exact h1n1 (by linear_combination hi)
      · have hi := congrFun h i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hi
        exact h10 (by linear_combination hi)
    · exfalso
      have hi := congrFun h i
      simp only [Pi.sub_apply, Pi.single_eq_same] at hi
      exact hn10 (by linear_combination hi)
    · exfalso
      by_cases hij : i = j
      · subst hij
        have hi := congrFun h i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same] at hi
        exact h1n1 (by linear_combination -hi)
      · have hi := congrFun h i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hi
        exact hn10 (by linear_combination hi)
    · congr 2
      by_contra hij
      have hi := congrFun h i
      simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hi
      exact hn10 (by linear_combination hi)
  have hmem : ∀ y, y ∈ leeBall x 1 ↔ y ∈ Set.range f := by
    intro y
    rw [mem_leeBall, Set.mem_range]
    constructor
    · intro hy
      have hnorm : leeNorm (y - x) ≤ 1 := by
        rwa [leeDist_def, ← leeNorm_neg, neg_sub] at hy
      by_cases hyx : y = x
      · exact ⟨Sum.inl (), hyx.symm⟩
      · have hpos : 0 < leeNorm (y - x) := leeNorm_pos_iff.mpr (sub_ne_zero.mpr hyx)
        have heq1 : leeNorm (y - x) = 1 := by omega
        have hex : ∃ i : ι, (y - x) i ≠ 0 := by
          by_contra h0
          push Not at h0
          exact hyx (sub_eq_zero.mp (funext h0))
        obtain ⟨i, hi⟩ := hex
        have hwi_pos : 0 < ZMod.leeWeight ((y - x) i) := ZMod.leeWeight_pos_iff.mpr hi
        have hwi_le : ZMod.leeWeight ((y - x) i) ≤ 1 := by
          have := Finset.single_le_sum (f := fun j ↦ ZMod.leeWeight ((y - x) j))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          rw [← leeNorm_def] at this
          omega
        have hwi1 : ZMod.leeWeight ((y - x) i) = 1 := by omega
        have hzero : ∀ j : ι, j ≠ i → (y - x) j = 0 := by
          intro j hji
          by_contra hj
          have hwj_pos : 0 < ZMod.leeWeight ((y - x) j) := ZMod.leeWeight_pos_iff.mpr hj
          have hsum2 :
              ZMod.leeWeight ((y - x) i) + ZMod.leeWeight ((y - x) j) ≤ leeNorm (y - x) := by
            rw [leeNorm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hmemj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            have hle := Finset.single_le_sum (f := fun k ↦ ZMod.leeWeight ((y - x) k))
              (fun _ _ ↦ Nat.zero_le _) hmemj
            omega
          omega
        have hdiff : y - x = Pi.single i ((y - x) i) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, hzero j hji]
        rcases (zmod_leeWeight_eq_one_iff hq ((y - x) i)).mp hwi1 with hval | hval
        · refine ⟨Sum.inr (Sum.inl i), ?_⟩
          change x + Pi.single i 1 = y
          rw [hval] at hdiff
          linear_combination -hdiff
        · refine ⟨Sum.inr (Sum.inr i), ?_⟩
          change x - Pi.single i 1 = y
          rw [hval, Pi.single_neg] at hdiff
          linear_combination -hdiff
    · rintro ⟨u, rfl⟩
      rcases u with ⟨⟩ | (i | i)
      · simp [f]
      · dsimp only [f, Sum.elim_inr, Sum.elim_inl]
        have hdist : leeDist x (x + Pi.single i 1) = leeNorm (Pi.single i (1 : ZMod q)) := by
          rw [leeDist_def, ← leeNorm_neg, neg_sub, add_sub_cancel_left]
        rw [hdist, leeNorm_def, Finset.sum_eq_single i]
        · simp [ZMod.leeWeight_one (by omega : 2 ≤ q)]
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · dsimp only [f, Sum.elim_inr, Sum.elim_inr]
        have hdist : leeDist x (x - Pi.single i 1) = leeNorm (Pi.single i (1 : ZMod q)) := by
          rw [leeDist_def, sub_sub_cancel]
        rw [hdist, leeNorm_def, Finset.sum_eq_single i]
        · simp [ZMod.leeWeight_one (by omega : 2 ≤ q)]
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcoe : (leeBall x 1 : Set (ι → ZMod q)) = Set.range f := by
    ext y; exact hmem y
  have hcard_ball : (leeBall x 1).card = Nat.card (leeBall x 1 : Set (ι → ZMod q)) := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard_ball, hcoe, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]
  omega

/-- A code `C ⊆ ι → ZMod q` is a **perfect `r`-error-correcting Lee code** if the closed Lee
balls of radius `r` centered at the codewords of `C` are pairwise disjoint and cover the ambient
space `ι → ZMod q`. -/
@[expose] def IsLeePerfectCode (C : Set (ι → ZMod q)) (r : ℕ) : Prop :=
  (C.PairwiseDisjoint fun c ↦ (leeBall c r : Set (ι → ZMod q))) ∧
    (⋃ c ∈ C, (leeBall c r : Set (ι → ZMod q))) = Set.univ

theorem isLeePerfectCode_def (C : Set (ι → ZMod q)) (r : ℕ) :
    IsLeePerfectCode C r =
      ((C.PairwiseDisjoint fun c ↦ (leeBall c r : Set (ι → ZMod q))) ∧
        (⋃ c ∈ C, (leeBall c r : Set (ι → ZMod q))) = Set.univ) :=
  rfl

theorem isLeePerfectCode_iff_existsUnique {C : Set (ι → ZMod q)} {r : ℕ} :
    IsLeePerfectCode C r ↔ ∀ y : ι → ZMod q, ∃! c, c ∈ C ∧ y ∈ leeBall c r := by
  constructor
  · rintro ⟨hdisj, huniv⟩ y
    have hy : y ∈ ⋃ c ∈ C, (leeBall c r : Set (ι → ZMod q)) := huniv ▸ Set.mem_univ y
    rw [Set.mem_iUnion₂] at hy
    obtain ⟨c, hc, hyc⟩ := hy
    refine ⟨c, ⟨hc, hyc⟩, fun c' ⟨hc', hyc'⟩ ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hc' hc hne) hyc' hyc
  · intro hex
    refine ⟨fun c₁ hc₁ c₂ hc₂ hne ↦ Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_, ?_⟩
    · obtain ⟨c, _, hc_uniq⟩ := hex y
      exact hne ((hc_uniq c₁ ⟨hc₁, hy₁⟩).trans (hc_uniq c₂ ⟨hc₂, hy₂⟩).symm)
    · ext y
      simp only [Set.mem_iUnion, SetLike.mem_coe, mem_leeBall, Set.mem_univ, iff_true]
      obtain ⟨c, ⟨hc, hyc⟩, _⟩ := hex y
      exact ⟨c, hc, mem_leeBall.mp hyc⟩

/-- A nontrivial radius-1 perfect Lee code has minimum Lee distance at least `3`. -/
theorem three_le_leeMinDist_of_isLeePerfectCode_one
    {C : Set (ι → ZMod q)} (hperf : IsLeePerfectCode C 1) (hne : C.Nontrivial) :
    3 ≤ Set.leeMinDist C := by
  classical
  refine (Set.le_leeMinDist_iff hne).mpr fun c₁ hc₁ c₂ hc₂ h12 ↦ ?_
  by_contra hlt
  have hle2 : leeDist c₁ c₂ ≤ 2 := by omega
  have hpos : 0 < leeDist c₁ c₂ := leeDist_pos_iff.mpr h12
  rcases Nat.lt_or_ge (leeDist c₁ c₂) 2 with h1 | _
  · have hc₁_eq : leeDist c₁ c₂ = 1 := by omega
    have hdisj := hperf.1 hc₁ hc₂ h12
    have hmem₁ : c₂ ∈ (leeBall c₁ 1 : Set (ι → ZMod q)) := mem_leeBall.mpr (by omega)
    have hmem₂ : c₂ ∈ (leeBall c₂ 1 : Set (ι → ZMod q)) := self_mem_leeBall c₂ 1
    exact Set.disjoint_left.mp hdisj hmem₁ hmem₂
  · have heq2 : leeDist c₁ c₂ = 2 := by omega
    have hnorm2 : leeNorm (c₁ - c₂) = 2 := by rwa [leeDist_def] at heq2
    obtain ⟨i, hi⟩ : ∃ i : ι, (c₁ - c₂) i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact h12 (sub_eq_zero.mp (funext h0))
    have hwi_pos : 0 < ZMod.leeWeight ((c₁ - c₂) i) := ZMod.leeWeight_pos_iff.mpr hi
    have hwi_le2 : ZMod.leeWeight ((c₁ - c₂) i) ≤ 2 := by
      have := Finset.single_le_sum (f := fun j ↦ ZMod.leeWeight ((c₁ - c₂) j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [← leeNorm_def] at this
      omega
    have exists_mid : ∃ y : ι → ZMod q, leeDist c₁ y ≤ 1 ∧ leeDist c₂ y ≤ 1 := by
      by_cases hwi1 : ZMod.leeWeight ((c₁ - c₂) i) = 1
      · refine ⟨c₂ + Pi.single i ((c₁ - c₂) i), ?_, ?_⟩
        · have hsub : c₁ - (c₂ + Pi.single i ((c₁ - c₂) i)) =
              (c₁ - c₂) - (Pi.single i ((c₁ - c₂) i) : ι → ZMod q) := by ring
          rw [leeDist_def, hsub, leeNorm_def,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hterm :
              ZMod.leeWeight (((c₁ - c₂) - (Pi.single i ((c₁ - c₂) i) : ι → ZMod q)) i) = 0 := by
            simp
          have hrest : ∑ j ∈ Finset.univ.erase i,
              ZMod.leeWeight (((c₁ - c₂) - (Pi.single i ((c₁ - c₂) i) : ι → ZMod q)) j) =
              ∑ j ∈ Finset.univ.erase i, ZMod.leeWeight ((c₁ - c₂) j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [(Finset.mem_erase.mp hj).1]
          rw [hterm, zero_add, hrest]
          have htot := Finset.add_sum_erase (Finset.univ : Finset ι)
            (fun j ↦ ZMod.leeWeight ((c₁ - c₂) j)) (Finset.mem_univ i)
          rw [← leeNorm_def, hnorm2, hwi1] at htot
          omega
        · rw [leeDist_def, ← leeNorm_neg, neg_sub, add_sub_cancel_left, leeNorm_def,
            Finset.sum_eq_single i]
          · simpa using hwi1.le
          · intro j _ hji; simp [hji]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
      · have hwi2 : ZMod.leeWeight ((c₁ - c₂) i) = 2 := by omega
        have hq2 : 2 ≤ q := by
          have hle := ZMod.leeWeight_le_maxElemLeeWeight ((c₁ - c₂) i)
          rw [ZMod.maxElemLeeWeight_def, hwi2] at hle
          omega
        have hzero : ∀ j, j ≠ i → (c₁ - c₂) j = 0 := by
          intro j hji
          by_contra hj
          have hwj : 0 < ZMod.leeWeight ((c₁ - c₂) j) := ZMod.leeWeight_pos_iff.mpr hj
          have hsum := Finset.add_sum_erase (Finset.univ : Finset ι)
            (fun k ↦ ZMod.leeWeight ((c₁ - c₂) k)) (Finset.mem_univ i)
          have hle := Finset.single_le_sum (f := fun k ↦ ZMod.leeWeight ((c₁ - c₂) k))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          rw [← leeNorm_def, hnorm2, hwi2] at hsum
          omega
        have hex_step : ∃ step : ZMod q,
            ZMod.leeWeight step = 1 ∧ ZMod.leeWeight ((c₁ - c₂) i - step) = 1 := by
          have ha_lt := ((c₁ - c₂) i).val_lt
          rw [ZMod.leeWeight_def] at hwi2
          rcases min_eq_iff.mp hwi2 with ⟨hv, _⟩ | ⟨hv, _⟩
          · refine ⟨1, ZMod.leeWeight_one hq2, ?_⟩
            have : (c₁ - c₂) i = (2 : ℕ) := by
              rw [← ZMod.natCast_zmod_val ((c₁ - c₂) i), hv]
            rw [this, show ((2 : ℕ) : ZMod q) - 1 = 1 by push_cast; ring]
            exact ZMod.leeWeight_one hq2
          · refine ⟨-1, by rw [ZMod.leeWeight_neg]; exact ZMod.leeWeight_one hq2, ?_⟩
            have hneg_val : (-(c₁ - c₂) i).val = 2 := by
              have hne0 : (c₁ - c₂) i ≠ 0 := hi
              rw [ZMod.neg_val]; simp only [hne0, ↓reduceIte]; omega
            have hneg_eq : -(c₁ - c₂) i = (2 : ℕ) := by
              rw [← ZMod.natCast_zmod_val (-(c₁ - c₂) i), hneg_val]
            have heq : (c₁ - c₂) i - (-1 : ZMod q) = -(1 : ZMod q) := by
              push_cast at hneg_eq
              linear_combination -hneg_eq
            rw [heq, ZMod.leeWeight_neg]
            exact ZMod.leeWeight_one hq2
        obtain ⟨step, hstep1, hstep2⟩ := hex_step
        refine ⟨c₂ + Pi.single i step, ?_, ?_⟩
        · have hsub : c₁ - (c₂ + Pi.single i step) = Pi.single i ((c₁ - c₂) i - step) := by
            ext j; by_cases hji : j = i
            · subst hji; simp [sub_sub]
            · simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]
              exact hzero j hji
          rw [leeDist_def, hsub, leeNorm_def, Finset.sum_eq_single i]
          · simpa using hstep2.le
          · intro j _ hji; simp [hji]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        · rw [leeDist_def, ← leeNorm_neg, neg_sub, add_sub_cancel_left, leeNorm_def,
            Finset.sum_eq_single i]
          · simpa using hstep1.le
          · intro j _ hji; simp [hji]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
    obtain ⟨y, hy₁, hy₂⟩ := exists_mid
    exact Set.disjoint_left.mp (hperf.1 hc₁ hc₂ h12)
      (mem_leeBall.mpr hy₁) (mem_leeBall.mpr hy₂)

/-- Sphere-packing cardinality identity for a perfect `r`-error-correcting Lee code. -/
theorem natCard_mul_card_leeBall_eq_of_isLeePerfectCode
    {C : Set (ι → ZMod q)} {r : ℕ} (hperf : IsLeePerfectCode C r) :
    Nat.card C * (leeBall (0 : ι → ZMod q) r).card = q ^ Fintype.card ι := by
  classical
  let e : (ι → ZMod q) ≃ C × leeBall (0 : ι → ZMod q) r :=
    { toFun := fun y ↦
        let h := (isLeePerfectCode_iff_existsUnique.mp hperf y)
        let c : C := ⟨h.choose, h.choose_spec.1.1⟩
        let d : leeBall (0 : ι → ZMod q) r := ⟨y - c.1, by
          rw [mem_leeBall, leeDist_def, zero_sub, leeNorm_neg]
          have hmem := mem_leeBall.mp h.choose_spec.1.2
          rwa [leeDist_def, ← leeNorm_neg, neg_sub] at hmem⟩
        (c, d)
      invFun := fun ⟨c, d⟩ ↦ c.1 + d.1
      left_inv := fun y ↦ by dsimp only; exact add_sub_cancel _ y
      right_inv := fun ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ ↦ by
        have hy : c + d ∈ leeBall c r := by
          rw [mem_leeBall, leeDist_def, ← leeNorm_neg, neg_sub, add_sub_cancel_left]
          have hd0 := mem_leeBall.mp hd
          rwa [leeDist_def, zero_sub, leeNorm_neg] at hd0
        have huniq := (isLeePerfectCode_iff_existsUnique.mp hperf (c + d)).choose_spec.2 c
          ⟨hc, hy⟩
        apply Prod.ext
        · exact Subtype.ext huniq.symm
        · exact Subtype.ext (by dsimp only; rw [← huniq]; exact add_sub_cancel_left c d) }
  have hcard := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ι → ZMod q), Fintype.card_fun, ZMod.card,
    Nat.card_eq_fintype_card (α := leeBall (0 : ι → ZMod q) r), Fintype.card_coe] at hcard
  exact hcard.symm

/-- Sphere-packing cardinality identity for a radius-1 perfect Lee code (`3 ≤ q`). -/
theorem natCard_eq_of_isLeePerfectCode_one (hq : 3 ≤ q)
    {C : Set (ι → ZMod q)} (hperf : IsLeePerfectCode C 1) :
    Nat.card C * (2 * Fintype.card ι + 1) = q ^ Fintype.card ι := by
  simpa [card_leeBall_one hq] using natCard_mul_card_leeBall_eq_of_isLeePerfectCode hperf

end ModularBalls

/-! ### 2. Integer `ℓ₁`/Lee Metric and Lattice Tilings -/

section IntegerLee

/-- The integer `ℓ₁`/Lee norm `∑ i, |x i|` on `ι → ℤ`. -/
@[expose] def intLeeNorm {ι : Type*} [Fintype ι] (x : ι → ℤ) : ℕ :=
  ∑ i, (x i).natAbs

theorem intLeeNorm_def {ι : Type*} [Fintype ι] (x : ι → ℤ) :
    intLeeNorm x = ∑ i, (x i).natAbs := rfl

/-- The integer `ℓ₁`/Lee distance `intLeeNorm (x - y)` on `ι → ℤ`. -/
@[expose] def intLeeDist {ι : Type*} [Fintype ι] (x y : ι → ℤ) : ℕ :=
  intLeeNorm (x - y)

theorem intLeeDist_def {ι : Type*} [Fintype ι] (x y : ι → ℤ) :
    intLeeDist x y = intLeeNorm (x - y) := rfl

/-- Closed integer Lee ball of radius `r` centered at `x : ι → ℤ`. -/
@[expose] def intLeeBall {ι : Type*} [Fintype ι] (x : ι → ℤ) (r : ℕ) : Set (ι → ℤ) :=
  {y | intLeeDist x y ≤ r}

theorem intLeeBall_def {ι : Type*} [Fintype ι] (x : ι → ℤ) (r : ℕ) :
    intLeeBall x r = {y | intLeeDist x y ≤ r} := rfl

@[simp]
theorem mem_intLeeBall {ι : Type*} [Fintype ι] {x y : ι → ℤ} {r : ℕ} :
    y ∈ intLeeBall x r ↔ intLeeDist x y ≤ r := Iff.rfl

@[simp]
theorem intLeeNorm_zero {ι : Type*} [Fintype ι] : intLeeNorm (0 : ι → ℤ) = 0 := by
  simp [intLeeNorm_def]

@[simp]
theorem intLeeNorm_neg {ι : Type*} [Fintype ι] (x : ι → ℤ) : intLeeNorm (-x) = intLeeNorm x := by
  simp [intLeeNorm_def]

@[simp]
theorem intLeeNorm_eq_zero_iff {ι : Type*} [Fintype ι] {x : ι → ℤ} :
    intLeeNorm x = 0 ↔ x = 0 := by
  simp [intLeeNorm_def, Finset.sum_eq_zero_iff, funext_iff]

@[simp]
theorem intLeeDist_self {ι : Type*} [Fintype ι] (x : ι → ℤ) : intLeeDist x x = 0 := by
  simp [intLeeDist_def]

theorem intLeeDist_comm {ι : Type*} [Fintype ι] (x y : ι → ℤ) :
    intLeeDist x y = intLeeDist y x := by
  rw [intLeeDist_def, intLeeDist_def, ← intLeeNorm_neg, neg_sub]

theorem intLeeNorm_add_le {ι : Type*} [Fintype ι] (x y : ι → ℤ) :
    intLeeNorm (x + y) ≤ intLeeNorm x + intLeeNorm y := by
  simp only [intLeeNorm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (x i) (y i)

theorem intLeeDist_triangle {ι : Type*} [Fintype ι] (x y z : ι → ℤ) :
    intLeeDist x z ≤ intLeeDist x y + intLeeDist y z := by
  simpa only [intLeeDist_def, sub_add_sub_cancel] using intLeeNorm_add_le (x - y) (y - z)

/-- A subset `C ⊆ ι → ℤ` is a **perfect `r`-error-correcting Lee code** (close-packing tiling of
`ℤ^ι` by Lee spheres of radius `r`) if every point `y : ι → ℤ` lies in `intLeeBall c r` for a
unique `c ∈ C`. -/
@[expose] def IsIntLeePerfectCode {ι : Type*} [Fintype ι] (C : Set (ι → ℤ)) (r : ℕ) : Prop :=
  ∀ y : ι → ℤ, ∃! c, c ∈ C ∧ y ∈ intLeeBall c r

theorem isIntLeePerfectCode_def {ι : Type*} [Fintype ι] (C : Set (ι → ℤ)) (r : ℕ) :
    IsIntLeePerfectCode C r = (∀ y : ι → ℤ, ∃! c, c ∈ C ∧ y ∈ intLeeBall c r) := rfl

/-- An additive subgroup `L ≤ (ι → ℤ)` gives a **Lee lattice tiling** of radius `r` if
`L` is a perfect `r`-error-correcting Lee code in `ι → ℤ`. -/
@[expose] def IsIntLeeLatticeTiling {ι : Type*} [Fintype ι] (L : AddSubgroup (ι → ℤ)) (r : ℕ) :
    Prop :=
  IsIntLeePerfectCode (L : Set (ι → ℤ)) r

theorem isIntLeeLatticeTiling_def {ι : Type*} [Fintype ι] (L : AddSubgroup (ι → ℤ)) (r : ℕ) :
    IsIntLeeLatticeTiling L r = IsIntLeePerfectCode (L : Set (ι → ℤ)) r := rfl

/-- Cardinality of the integer radius-1 Lee ball in `ι → ℤ` is `2 * Fintype.card ι + 1`. -/
theorem natCard_intLeeBall_one {ι : Type*} [Fintype ι] (x : ι → ℤ) :
    Nat.card (intLeeBall x 1) = 2 * Fintype.card ι + 1 := by
  classical
  let f : Unit ⊕ (ι ⊕ ι) → (ι → ℤ) := Sum.elim
    (fun _ ↦ x)
    (Sum.elim (fun i ↦ x + Pi.single i 1) (fun i ↦ x - Pi.single i 1))
  have hinj : Function.Injective f := by
    rintro (⟨⟩ | (i | i)) (⟨⟩ | (j | j)) h <;> dsimp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · rfl
    · exfalso; have hi := congrFun h j; simp at hi
    · exfalso; have hi := congrFun h j; simp [sub_eq_add_neg] at hi
    · exfalso; have hi := congrFun h i; simp at hi
    · congr 2; by_contra hij
      have hi := congrFun h i; simp [hij] at hi
    · exfalso; by_cases hij : i = j
      · subst hij; have hi := congrFun h i; simp at hi; omega
      · have hi := congrFun h i; simp [hij] at hi
    · exfalso; have hi := congrFun h i; simp [sub_eq_add_neg] at hi
    · exfalso; by_cases hij : i = j
      · subst hij; have hi := congrFun h i; simp at hi; omega
      · have hi := congrFun h i; simp [hij, sub_eq_add_neg] at hi
    · congr 2; by_contra hij
      have hi := congrFun h i; simp [hij, sub_eq_add_neg] at hi
  have hrange : intLeeBall x 1 = Set.range f := by
    ext y
    rw [mem_intLeeBall, Set.mem_range]
    constructor
    · intro hy
      have hnorm : intLeeNorm (y - x) ≤ 1 := by
        rwa [intLeeDist_def, ← intLeeNorm_neg, neg_sub] at hy
      by_cases hyx : y = x
      · exact ⟨Sum.inl (), hyx.symm⟩
      · obtain ⟨i, hi⟩ : ∃ i : ι, (y - x) i ≠ 0 := by
          by_contra h0; push Not at h0; exact hyx (sub_eq_zero.mp (funext h0))
        have hwi_pos : 0 < ((y - x) i).natAbs := Int.natAbs_pos.mpr hi
        have hwi_le : ((y - x) i).natAbs ≤ 1 := by
          have := Finset.single_le_sum (f := fun j ↦ ((y - x) j).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          rw [← intLeeNorm_def] at this; omega
        have hwi1 : ((y - x) i).natAbs = 1 := by omega
        have hzero : ∀ j : ι, j ≠ i → (y - x) j = 0 := by
          intro j hji
          by_contra hj
          have hwj : 0 < ((y - x) j).natAbs := Int.natAbs_pos.mpr hj
          have htot := Finset.add_sum_erase (Finset.univ : Finset ι)
            (fun k ↦ ((y - x) k).natAbs) (Finset.mem_univ i)
          have hle := Finset.single_le_sum (f := fun k ↦ ((y - x) k).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          rw [← intLeeNorm_def] at htot; omega
        have hdiff : y - x = Pi.single i ((y - x) i) := by
          ext j; by_cases hji : j = i
          · subst hji; simp
          · simp [hji, hzero j hji]
        rcases Int.natAbs_eq_iff.mp hwi1 with h1 | hm1
        · refine ⟨Sum.inr (Sum.inl i), ?_⟩
          change x + Pi.single i 1 = y
          rw [h1] at hdiff
          linear_combination -hdiff
        · refine ⟨Sum.inr (Sum.inr i), ?_⟩
          change x - Pi.single i 1 = y
          rw [hm1, Pi.single_neg] at hdiff
          linear_combination -hdiff
    · rintro ⟨u, rfl⟩
      rcases u with ⟨⟩ | (i | i)
      · simp [f]
      · dsimp only [f, Sum.elim_inr, Sum.elim_inl]
        rw [intLeeDist_def, ← intLeeNorm_neg, neg_sub, add_sub_cancel_left, intLeeNorm_def,
          Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      · dsimp only [f, Sum.elim_inr, Sum.elim_inr]
        rw [intLeeDist_def, sub_sub_cancel, intLeeNorm_def, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
  rw [hrange, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]
  omega

/-- Every integer Lee lattice tiling `L ≤ (ι → ℤ)` of radius `r` has subgroup index
`L.index = Nat.card (intLeeBall 0 r)`. -/
theorem index_eq_natCard_intLeeBall_of_isIntLeeLatticeTiling {ι : Type*} [Fintype ι]
    {L : AddSubgroup (ι → ℤ)} {r : ℕ} (hL : IsIntLeeLatticeTiling L r) :
    L.index = Nat.card (intLeeBall (0 : ι → ℤ) r) := by
  classical
  let toRes : (ι → ℤ) → intLeeBall (0 : ι → ℤ) r := fun y ↦
    let h := hL y
    ⟨y - h.choose, by
      rw [mem_intLeeBall, intLeeDist_def, zero_sub, intLeeNorm_neg]
      have hm := mem_intLeeBall.mp h.choose_spec.1.2
      rwa [intLeeDist_def, ← intLeeNorm_neg, neg_sub] at hm⟩
  have hwd : ∀ y₁ y₂ : ι → ℤ, (y₁ : (ι → ℤ) ⧸ L) = y₂ → toRes y₁ = toRes y₂ := by
    intro y₁ y₂ heq
    rw [QuotientAddGroup.eq] at heq
    let c₁ := (hL y₁).choose
    have hc₁_mem : c₁ ∈ L := (hL y₁).choose_spec.1.1
    have hc₁_ball : y₁ ∈ intLeeBall c₁ r := (hL y₁).choose_spec.1.2
    let c' := c₁ + (-y₁ + y₂)
    have hc'_mem : c' ∈ L := L.add_mem hc₁_mem heq
    have hc'_ball : y₂ ∈ intLeeBall c' r := by
      rw [mem_intLeeBall, intLeeDist_def] at hc₁_ball ⊢
      have hsub : c' - y₂ = c₁ - y₁ := by simp only [c']; abel
      rwa [hsub]
    have hc₂_eq : c' = (hL y₂).choose := (hL y₂).choose_spec.2 c' ⟨hc'_mem, hc'_ball⟩
    apply Subtype.ext
    dsimp only [toRes]
    rw [← hc₂_eq]
    simp only [c']
    abel
  let e : ((ι → ℤ) ⧸ L) ≃ intLeeBall (0 : ι → ℤ) r :=
    { toFun := Quotient.lift toRes (fun y₁ y₂ hrel ↦
        hwd y₁ y₂ (Quotient.sound hrel))
      invFun := fun d ↦ QuotientAddGroup.mk d.1
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn' with | h y =>
        change QuotientAddGroup.mk (toRes y).1 = QuotientAddGroup.mk y
        rw [QuotientAddGroup.eq]
        have hsub : -(y - (hL y).choose) + y = (hL y).choose := by abel
        rw [hsub]
        exact (hL y).choose_spec.1.1
      right_inv := fun d ↦ by
        change toRes d.1 = d
        have h0 : d.1 ∈ intLeeBall (0 : ι → ℤ) r := d.2
        have hc0 : (0 : ι → ℤ) = (hL d.1).choose :=
          (hL d.1).choose_spec.2 0 ⟨L.zero_mem, h0⟩
        apply Subtype.ext
        dsimp only [toRes]
        rw [← hc0, sub_zero] }
  rw [AddSubgroup.index_eq_card]
  exact Nat.card_congr e

end IntegerLee

end InformationTheory.Coding

end
