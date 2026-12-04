module

public import PaperLib.Computability.Complexity.RealRAM.MergeGadgets

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Linarith

/-!
# Iterative $O(n \log n)$ Merge Sort on the Two-Bank Real RAM

This module completes the verification of the fixed, zero-parameter two-bank Real RAM merge-sort
program `PaperLib.Computability.RealRAM.mergeSortProg : List Instr` constructed in
`PaperLib.Computability.Complexity.RealRAM.MergeGadgets`, proving left- and right-tail drain
invariants, full block-merge execution, outer-pass doubling invariants, and the global
$O(n \log n)$ step bound (`≤ 77 * n * (Nat.log 2 n + 1) + 6`), $O(n)$ space bound
(`≤ 2 * n + 16`), and exact memory framing in `mergeSortProg_correct`.

## Main declarations

* `PaperLib.Computability.RealRAM.mergeSortBody_exitsAt`: relocatable `ExitsAt` specification for
  the halt-free merge-sort body `seq mergeSortInit (whileNZ 6 mergeSortOuterBody)`.
* `PaperLib.Computability.RealRAM.mergeSortProg_correct`: full correctness, permutation
  preservation, $O(n \log n)$ step bound, $O(n)$ space bound, and memory framing theorem for
  `mergeSortProg`.
-/

public section

open scoped List

namespace PaperLib.Computability.RealRAM

section TailDrains

private lemma lt_of_ite_ne_zero {a b : ℕ} (h : (if a < b then (1 : ℤ) else 0) ≠ 0) : a < b := by
  by_contra hnot; simp [hnot] at h

private lemma not_lt_of_ite_eq_zero {a b : ℕ} (h : (if a < b then (1 : ℤ) else 0) = 0) :
    ¬ a < b := fun hlt ↦ by simp [hlt] at h

private lemma subset_union_chain {α : Type*} [DecidableEq α] {s₀ s₁ s₂ W A : Finset α}
    (h₁ : s₁ ⊆ s₀ ∪ W) (h₂ : s₂ ⊆ s₁ ∪ A) (hA : A ⊆ W) : s₂ ⊆ s₀ ∪ W :=
  h₂.trans (Finset.union_subset h₁ (hA.trans Finset.subset_union_right))

private lemma subset_union_of_pre {α : Type*} [DecidableEq α] {s₀ s₁ s₂ A W : Finset α}
    (h₁ : s₁ ⊆ s₀ ∪ A) (h₂ : s₂ ⊆ s₁ ∪ W) (hA : A ⊆ W) : s₂ ⊆ s₀ ∪ W :=
  h₂.trans (Finset.union_subset (h₁.trans (Finset.union_subset_union_right hA))
    Finset.subset_union_right)

private lemma insert_subset_union {α : Type*} [DecidableEq α] {a : α} {s t W : Finset α}
    (ha : a ∈ W) (hs : s ⊆ t ∪ W) : insert a s ⊆ t ∪ W :=
  Finset.insert_subset (Finset.mem_union_right t ha) hs

private lemma notMem_writeR_of_disj {b₁ b₂ l r p : ℕ} (hb₁ : 1 ≤ b₁)
    (hdisj : b₁ + r ≤ b₂ ∨ b₂ + r ≤ b₁) (hp : p < r) :
    b₁ + p ∉ ({0} ∪ Finset.Ico (b₂ + l) (b₂ + r) : Finset ℕ) := by
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
  rcases hdisj with h | h <;> omega

private lemma sub_succ_eq_add_succ {a b c d e : ℕ} (ha : a ≤ b) (hc : c ≤ d)
    (h : b - a = (d - c) + e) : b + 1 - a = (d + 1 - c) + e := by omega

private lemma writtenR_insert_subset {s0 s1 W : Finset ℕ} {a b : ℕ}
    (h : s1 ⊆ s0 ∪ {0, a}) (hab : a = b) (hb : b ∈ ({0} ∪ W : Finset ℕ)) :
    s1 ⊆ s0 ∪ ({0} ∪ W) :=
  h.trans (Finset.union_subset_union_right (Finset.insert_subset
    (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
    (Finset.singleton_subset_iff.mpr (hab ▸ hb))))

private lemma execList_tailCopyBody (st : State) {ptr lim : ℕ}
    (hptr : ptr = 11 ∨ ptr = 12) (hlim : lim ≤ 10) :
    let body : List Instr :=
      [.iAdd 15 1 ptr, .rLoad 0 15, .iAdd 16 2 13, .rStore 16 0,
        .iAdd ptr ptr 3, .iAdd 13 13 3, .iLt 14 ptr lim]
    let s' := execList body st
    let src := (st.imem 1 + st.imem ptr).natAbs
    let dst := (st.imem 2 + st.imem 13).natAbs
    (∀ x ≥ 1, s'.rmem x = Function.update st.rmem dst (st.rmem src) x) ∧
    (∀ r ≤ 12, r ≠ ptr → s'.imem r = st.imem r) ∧
    s'.imem ptr = st.imem ptr + st.imem 3 ∧
    s'.imem 13 = st.imem 13 + st.imem 3 ∧
    s'.imem 14 = (if st.imem ptr + st.imem 3 < st.imem lim then 1 else 0) ∧
    s'.writtenR ⊆ st.writtenR ∪ {0, dst} ∧
    s'.writtenI ⊆ st.writtenI ∪ {ptr, 13, 14, 15, 16} := by
  rcases hptr with rfl | rfl <;>
  · refine ⟨fun x hx ↦ ?_, fun r hr hne ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad, execInstr_rStore,
        execInstr_iLt, State.writeI_rmem, State.writeR_rmem, State.writeI_imem, State.writeR_imem]
      rw [Function.update_apply]; update_simp; rw [Function.update_apply]
    · simp only [execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad, execInstr_rStore,
        execInstr_iLt, State.writeI_imem, State.writeR_imem]
      update_simp
    · simp only [execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad, execInstr_rStore,
        execInstr_iLt, State.writeI_imem, State.writeR_imem]
      update_simp
    · simp only [execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad, execInstr_rStore,
        execInstr_iLt, State.writeI_imem, State.writeR_imem]
      update_simp
    · simp only [execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad, execInstr_rStore,
        execInstr_iLt, State.writeI_imem, State.writeR_imem]
      update_simp
    · simp only [execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad, execInstr_rStore,
        execInstr_iLt, State.writeI_writtenR, State.writeR_writtenR, State.writeI_imem,
        State.writeR_imem]
      update_simp
      exact insert_subset_union (by simp) (insert_subset_union (by simp) Finset.subset_union_left)
    · simp only [execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad, execInstr_rStore,
        execInstr_iLt, State.writeI_writtenI, State.writeR_writtenI]
      repeat apply insert_subset_union (by decide)
      exact Finset.subset_union_left

private lemma leftTail_exitsAt {rm0 : ℕ → ℝ} {arrBase tmpBase left mid right : ℕ}
    (harr1 : 1 ≤ arrBase) (htmp1 : 1 ≤ tmpBase)
    (hdisj : arrBase + right ≤ tmpBase ∨ tmpBase + right ≤ arrBase)
    (hmr : mid ≤ right)
    (hSortL : (arrSlice rm0 arrBase left mid).Pairwise (· ≤ ·))
    {i0 j0 k0 : ℕ} (hli0 : left ≤ i0) (him0 : i0 ≤ mid)
    (hdone0 : i0 = mid ∨ j0 = right)
    (hlk0 : left ≤ k0) (hkr0 : k0 ≤ right) (hk0_eq : k0 - left = (i0 - left) + (j0 - mid))
    {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (h1 : s.imem 1 = arrBase) (h2 : s.imem 2 = tmpBase) (h3 : s.imem 3 = 1)
    (h9 : s.imem 9 = mid) (h10 : s.imem 10 = right)
    (h11 : s.imem 11 = i0) (h12 : s.imem 12 = j0) (h13 : s.imem 13 = k0)
    (hSortT0 : (arrSlice s.rmem tmpBase left k0).Pairwise (· ≤ ·))
    (hPerm0 : arrSlice s.rmem tmpBase left k0 ~
      arrSlice rm0 arrBase left i0 ++ arrSlice rm0 arrBase mid j0)
    (hFront0 : ∀ x ∈ arrSlice s.rmem tmpBase left k0,
      (i0 < mid → x ≤ rm0 (arrBase + i0)) ∧ (j0 < right → x ≤ rm0 (arrBase + j0)))
    (harr0 : ∀ p, left ≤ p → p < right → s.rmem (arrBase + p) = rm0 (arrBase + p)) :
    let W_R : Finset ℕ := {0} ∪ Finset.Ico (tmpBase + left) (tmpBase + right)
    let W_I : Finset ℕ := Finset.Icc 11 16
    ∃ t s',
      ExitsAt (seq [.iLt 14 11 9] (whileNZ 14 leftTailBody)) s t s' ∧
      t ≤ 9 * (mid - i0) + 2 ∧
      s'.imem 1 = arrBase ∧ s'.imem 2 = tmpBase ∧ s'.imem 3 = 1 ∧
      s'.imem 9 = mid ∧ s'.imem 10 = right ∧
      (∀ r ≤ 10, s'.imem r = s.imem r) ∧
      (∃ k,
        left ≤ k ∧ k ≤ right ∧ k - left = (mid - left) + (j0 - mid) ∧
        s'.imem 11 = mid ∧ s'.imem 12 = j0 ∧ s'.imem 13 = k ∧
        (arrSlice s'.rmem tmpBase left k).Pairwise (· ≤ ·) ∧
        arrSlice s'.rmem tmpBase left k ~
          arrSlice rm0 arrBase left mid ++ arrSlice rm0 arrBase mid j0 ∧
        (∀ x ∈ arrSlice s'.rmem tmpBase left k, j0 < right → x ≤ rm0 (arrBase + j0))) ∧
      (∀ x ∉ W_R, s'.rmem x = s.rmem x) ∧
      s'.writtenR ⊆ s.writtenR ∪ W_R ∧
      s'.writtenI ⊆ s.writtenI ∪ W_I := by
  have hPre : ExitsAt [.iLt 14 11 9] s 1 (execList [.iLt 14 11 9] s) :=
    exitsAt_of_isStraightLine (by trivial) hs hh
  let s1 := execList [.iLt 14 11 9] s
  have hs1_hh : ({ s1 with pc := 0 } : State).halted = false := by simp [s1, hh]
  let W_R : Finset ℕ := {0} ∪ Finset.Ico (tmpBase + left) (tmpBase + right)
  let W_I : Finset ℕ := Finset.Icc 11 16
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    (∀ r ≤ 10, im r = s.imem r) ∧ im 12 = j0 ∧ (∀ x ∉ W_R, rm x = s.rmem x) ∧
    (∃ i k,
      left ≤ i ∧ i ≤ mid ∧ (i = mid ∨ j0 = right) ∧
      left ≤ k ∧ k ≤ right ∧ k - left = (i - left) + (j0 - mid) ∧
      im 11 = i ∧ im 13 = k ∧ im 14 = (if i < mid then 1 else 0) ∧
      (arrSlice rm tmpBase left k).Pairwise (· ≤ ·) ∧
      arrSlice rm tmpBase left k ~
        arrSlice rm0 arrBase left i ++ arrSlice rm0 arrBase mid j0 ∧
      (∀ x ∈ arrSlice rm tmpBase left k,
        (i < mid → x ≤ rm0 (arrBase + i)) ∧ (j0 < right → x ≤ rm0 (arrBase + j0))))
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ mid - (im 11).natAbs
  have hInv1 : Inv s1.rmem s1.imem := by
    refine ⟨fun r hr ↦ by simp [s1, show r ≠ 14 by omega], by simp [s1, h12],
      fun _ _ ↦ by simp [s1], i0, k0, hli0, him0, hdone0, hlk0, hkr0, hk0_eq,
      by simp [s1, h11], by simp [s1, h13], ?_,
      by simpa [s1] using hSortT0, by simpa [s1] using hPerm0, by simpa [s1] using hFront0⟩
    simp only [s1, execList_cons, execList_nil, execInstr_iLt, State.writeI_imem,
      Function.update_self, h11, h9]; norm_cast
  obtain ⟨t2, s2, hLoop, ht2, hInv2, hcond, hwR2, hwI2⟩ :=
    whileNZ_exitsAt_of_variant 14 leftTailBody Inv variant 7 W_R W_I
      (fun st _ hsh hInvS hne ↦ by
        rcases hInvS with ⟨sikeep, si12, st_frame, i, k, hli, _him, hdone, hlk, hkr, hk_eq,
          si11, si13, si14, hSortT, hPerm, hFront⟩
        have him_lt : i < mid := lt_of_ite_ne_zero (si14 ▸ hne)
        have hj_eq : j0 = right := hdone.resolve_left (ne_of_lt him_lt)
        have hkr_lt : k < right := by omega
        let s' := execList leftTailBody { st with pc := 0, steps := st.steps + 1 }
        have hBody : ExitsAt leftTailBody { st with pc := 0, steps := st.steps + 1 } 7 s' :=
          exitsAt_of_isStraightLine (by trivial) rfl hsh
        obtain ⟨hs'rm_raw, hs'keep12, hs'11_raw, hs'13_raw, hs'14_raw, hs'wR, hs'wI⟩ :=
          execList_tailCopyBody { st with pc := 0, steps := st.steps + 1 } (lim := 9) (Or.inl rfl)
            (by decide)
        have si1 : st.imem 1 = arrBase := (sikeep 1 (by decide)).trans h1
        have si2 : st.imem 2 = tmpBase := (sikeep 2 (by decide)).trans h2
        have si3 : st.imem 3 = 1 := (sikeep 3 (by decide)).trans h3
        have si9 : st.imem 9 = mid := (sikeep 9 (by decide)).trans h9
        have hdst : (st.imem 2 + st.imem 13).natAbs = tmpBase + k := by
          rw [si2, si13]; exact Int.natAbs_natCast _
        have harrA : (st.imem 1 + st.imem 11).natAbs = arrBase + i := by
          rw [si1, si11]; exact Int.natAbs_natCast _
        have hdst_mem : tmpBase + k ∈ W_R := by
          simp only [W_R, Finset.mem_union, Finset.mem_Ico]; right; omega
        have ha_eq : st.rmem (arrBase + i) = rm0 (arrBase + i) := by
          rw [st_frame _ (notMem_writeR_of_disj harr1 hdisj (lt_of_lt_of_le him_lt hmr))]
          exact harr0 i hli (lt_of_lt_of_le him_lt hmr)
        have hrm_s' : ∀ x ≥ 1, s'.rmem x =
            Function.update st.rmem (tmpBase + k) (rm0 (arrBase + i)) x := fun x hx ↦ by
          simpa only [s', leftTailBody_def, harrA, hdst, ha_eq] using hs'rm_raw x hx
        obtain ⟨mSort, mPerm, mFront⟩ :=
          mergeStep_left hSortL hSortT hPerm hFront hli him_lt hlk
            (fun hj ↦ absurd hj (not_lt_of_ge (le_of_eq hj_eq.symm))) hrm_s' htmp1
        have hs'11 : s'.imem 11 = ((i + 1 : ℕ) : ℤ) := by
          dsimp only [s', leftTailBody_def]; rw [hs'11_raw, si11, si3]; norm_cast
        have hs'13 : s'.imem 13 = ((k + 1 : ℕ) : ℤ) := by
          dsimp only [s', leftTailBody_def]; rw [hs'13_raw, si13, si3]; norm_cast
        have hs'14 : s'.imem 14 = if i + 1 < mid then 1 else 0 := by
          dsimp only [s', leftTailBody_def]; rw [hs'14_raw, si11, si3, si9]; norm_cast
        refine ⟨7, s', hBody, le_rfl,
          ⟨fun r hr ↦ (hs'keep12 r (by omega) (by omega)).trans (sikeep r hr),
            (hs'keep12 12 (by decide) (by decide)).trans si12, fun x hx ↦ ?_,
            i + 1, k + 1, Nat.le_succ_of_le hli, him_lt, Or.inr hj_eq, Nat.le_succ_of_le hlk,
            hkr_lt, sub_succ_eq_add_succ hlk hli hk_eq,
            hs'11, hs'13, hs'14, mSort, mPerm, mFront⟩, ?_, ?_, ?_⟩
        · have hx0 : x ≠ 0 := fun h ↦ hx (by simp [W_R, h])
          have hxk : x ≠ tmpBase + k := fun h ↦ hx (h ▸ hdst_mem)
          rw [hrm_s' x (Nat.pos_of_ne_zero hx0), Function.update_of_ne hxk, st_frame x hx]
        · dsimp only [variant]; rw [hs'11, si11, Int.natAbs_natCast, Int.natAbs_natCast]; omega
        · exact writtenR_insert_subset hs'wR hdst hdst_mem
        · exact hs'wI.trans (Finset.union_subset_union_right (by decide)))
      rfl hs1_hh hInv1
  rcases hInv2 with ⟨s2_keep, s2_12, s2_frame, i2, k2, _, him2, _, hlk2, hkr2, hk2_eq,
    s2_11, s2_13, s2_14, hSortT2, hPerm2, hFront2⟩
  have hi2_eq : i2 = mid :=
    le_antisymm him2 (not_lt.mp (not_lt_of_ite_eq_zero (s2_14.symm.trans hcond)))
  subst i2
  have hvar1 : variant s1.rmem s1.imem = mid - i0 := by
    dsimp only [variant]; simp [s1, h11, Int.natAbs_natCast]
  have hs1_wR : s1.writtenR = s.writtenR := by simp [s1]
  refine ⟨1 + t2, { s2 with pc := (seq [.iLt 14 11 9] (whileNZ 14 leftTailBody)).length },
    seq_exitsAt hs hPre hLoop, by rw [hvar1] at ht2; omega,
    (s2_keep 1 (by decide)).trans h1, (s2_keep 2 (by decide)).trans h2,
    (s2_keep 3 (by decide)).trans h3, (s2_keep 9 (by decide)).trans h9,
    (s2_keep 10 (by decide)).trans h10, s2_keep,
    ⟨k2, hlk2, hkr2, hk2_eq, s2_11, s2_12, s2_13, hSortT2, hPerm2,
      fun x hx ↦ (hFront2 x hx).right⟩, s2_frame, hs1_wR ▸ hwR2,
    subset_union_of_pre (A := {14}) (by
      simp only [s1, execList_cons, execList_nil, execInstr_iLt, State.writeI_writtenI]
      exact insert_subset_union (by decide) Finset.subset_union_left) hwI2 (by decide)⟩

private lemma rightTail_exitsAt {rm0 : ℕ → ℝ} {arrBase tmpBase left mid right : ℕ}
    (harr1 : 1 ≤ arrBase) (htmp1 : 1 ≤ tmpBase)
    (hdisj : arrBase + right ≤ tmpBase ∨ tmpBase + right ≤ arrBase)
    (hlm : left ≤ mid) (hmr : mid ≤ right)
    (hSortR : (arrSlice rm0 arrBase mid right).Pairwise (· ≤ ·))
    {j0 k0 : ℕ} (hmj0 : mid ≤ j0) (hjr0 : j0 ≤ right)
    (hlk0 : left ≤ k0) (hkr0 : k0 ≤ right) (hk0_eq : k0 - left = (mid - left) + (j0 - mid))
    {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (h1 : s.imem 1 = arrBase) (h2 : s.imem 2 = tmpBase) (h3 : s.imem 3 = 1)
    (h9 : s.imem 9 = mid) (h10 : s.imem 10 = right)
    (h11 : s.imem 11 = mid) (h12 : s.imem 12 = j0) (h13 : s.imem 13 = k0)
    (hSortT0 : (arrSlice s.rmem tmpBase left k0).Pairwise (· ≤ ·))
    (hPerm0 : arrSlice s.rmem tmpBase left k0 ~
      arrSlice rm0 arrBase left mid ++ arrSlice rm0 arrBase mid j0)
    (hFront0 : ∀ x ∈ arrSlice s.rmem tmpBase left k0, j0 < right → x ≤ rm0 (arrBase + j0))
    (harr0 : ∀ p, left ≤ p → p < right → s.rmem (arrBase + p) = rm0 (arrBase + p)) :
    let W_R : Finset ℕ := {0} ∪ Finset.Ico (tmpBase + left) (tmpBase + right)
    let W_I : Finset ℕ := Finset.Icc 12 16
    ∃ t s',
      ExitsAt (seq [.iLt 14 12 10] (whileNZ 14 rightTailBody)) s t s' ∧
      t ≤ (right - j0) * 9 + 2 ∧
      s'.imem 1 = arrBase ∧ s'.imem 2 = tmpBase ∧ s'.imem 3 = 1 ∧
      s'.imem 9 = mid ∧ s'.imem 10 = right ∧
      (∀ r ≤ 11, s'.imem r = s.imem r) ∧
      (arrSlice s'.rmem tmpBase left right).Pairwise (· ≤ ·) ∧
      arrSlice s'.rmem tmpBase left right ~ arrSlice rm0 arrBase left right ∧
      (∀ x ∉ W_R, s'.rmem x = s.rmem x) ∧
      s'.writtenR ⊆ s.writtenR ∪ W_R ∧
      s'.writtenI ⊆ s.writtenI ∪ W_I := by
  have hPre : ExitsAt [.iLt 14 12 10] s 1 (execList [.iLt 14 12 10] s) :=
    exitsAt_of_isStraightLine (by trivial) hs hh
  let s1 := execList [.iLt 14 12 10] s
  have hs1_hh : ({ s1 with pc := 0 } : State).halted = false := by simp [s1, hh]
  let W_R : Finset ℕ := {0} ∪ Finset.Ico (tmpBase + left) (tmpBase + right)
  let W_I : Finset ℕ := Finset.Icc 12 16
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    (∀ r ≤ 11, im r = s.imem r) ∧ (∀ x ∉ W_R, rm x = s.rmem x) ∧
    (∃ j k,
      mid ≤ j ∧ j ≤ right ∧ left ≤ k ∧ k ≤ right ∧ k - left = (mid - left) + (j - mid) ∧
      im 12 = j ∧ im 13 = k ∧ im 14 = (if j < right then 1 else 0) ∧
      (arrSlice rm tmpBase left k).Pairwise (· ≤ ·) ∧
      arrSlice rm tmpBase left k ~
        arrSlice rm0 arrBase left mid ++ arrSlice rm0 arrBase mid j ∧
      (∀ x ∈ arrSlice rm tmpBase left k, j < right → x ≤ rm0 (arrBase + j)))
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ right - (im 12).natAbs
  have hInv1 : Inv s1.rmem s1.imem := by
    refine ⟨fun r hr ↦ by simp [s1, show r ≠ 14 by omega], fun _ _ ↦ by simp [s1],
      j0, k0, hmj0, hjr0, hlk0, hkr0, hk0_eq, by simp [s1, h12], by simp [s1, h13], ?_,
      by simpa [s1] using hSortT0, by simpa [s1] using hPerm0, by simpa [s1] using hFront0⟩
    simp only [s1, execList_cons, execList_nil, execInstr_iLt, State.writeI_imem,
      Function.update_self, h12, h10]; norm_cast
  obtain ⟨t2, s2, hLoop, ht2, hInv2, hcond, hwR2, hwI2⟩ :=
    whileNZ_exitsAt_of_variant 14 rightTailBody Inv variant 7 W_R W_I
      (fun st _ hsh hInvS hne ↦ by
        rcases hInvS with ⟨sikeep, st_frame, j, k, hmj, _hjr, hlk, hkr, hk_eq,
          si12, si13, si14, hSortT, hPerm, hFront⟩
        have hjr_lt : j < right := lt_of_ite_ne_zero (si14 ▸ hne)
        have hkr_lt : k < right := by omega
        let s' := execList rightTailBody { st with pc := 0, steps := st.steps + 1 }
        have hBody : ExitsAt rightTailBody { st with pc := 0, steps := st.steps + 1 } 7 s' :=
          exitsAt_of_isStraightLine (by trivial) rfl hsh
        obtain ⟨hs'rm_raw, hs'keep12, hs'12_raw, hs'13_raw, hs'14_raw, hs'wR, hs'wI⟩ :=
          execList_tailCopyBody { st with pc := 0, steps := st.steps + 1 } (lim := 10) (Or.inr rfl)
            (by decide)
        have si1 : st.imem 1 = arrBase := (sikeep 1 (by decide)).trans h1
        have si2 : st.imem 2 = tmpBase := (sikeep 2 (by decide)).trans h2
        have si3 : st.imem 3 = 1 := (sikeep 3 (by decide)).trans h3
        have si10 : st.imem 10 = right := (sikeep 10 (by decide)).trans h10
        have hdst : (st.imem 2 + st.imem 13).natAbs = tmpBase + k := by
          rw [si2, si13]; exact Int.natAbs_natCast _
        have harrB : (st.imem 1 + st.imem 12).natAbs = arrBase + j := by
          rw [si1, si12]; exact Int.natAbs_natCast _
        have hdst_mem : tmpBase + k ∈ W_R := by
          simp only [W_R, Finset.mem_union, Finset.mem_Ico]; right; omega
        have hb_eq : st.rmem (arrBase + j) = rm0 (arrBase + j) := by
          rw [st_frame _ (notMem_writeR_of_disj harr1 hdisj hjr_lt)]
          exact harr0 j (hlm.trans hmj) hjr_lt
        have hrm_s' : ∀ x ≥ 1, s'.rmem x =
            Function.update st.rmem (tmpBase + k) (rm0 (arrBase + j)) x := fun x hx ↦ by
          simpa only [s', rightTailBody_def, harrB, hdst, hb_eq] using hs'rm_raw x hx
        obtain ⟨mSort, mPerm, mFront⟩ :=
          mergeStep_right hSortR hSortT hPerm
            (fun x hx ↦ ⟨fun h ↦ absurd h (lt_irrefl _), hFront x hx⟩)
            hmj hjr_lt hlk (fun h ↦ absurd h (lt_irrefl _)) hrm_s' htmp1
        have hs'12 : s'.imem 12 = ((j + 1 : ℕ) : ℤ) := by
          dsimp only [s', rightTailBody_def]; rw [hs'12_raw, si12, si3]; norm_cast
        have hs'13 : s'.imem 13 = ((k + 1 : ℕ) : ℤ) := by
          dsimp only [s', rightTailBody_def]; rw [hs'13_raw, si13, si3]; norm_cast
        have hs'14 : s'.imem 14 = if j + 1 < right then 1 else 0 := by
          dsimp only [s', rightTailBody_def]; rw [hs'14_raw, si12, si3, si10]; norm_cast
        refine ⟨7, s', hBody, le_rfl,
          ⟨fun r hr ↦ (hs'keep12 r (by omega) (by omega)).trans (sikeep r hr), fun x hx ↦ ?_,
            j + 1, k + 1, Nat.le_succ_of_le hmj, hjr_lt, Nat.le_succ_of_le hlk, hkr_lt,
            (sub_succ_eq_add_succ hlk hmj (hk_eq.trans (add_comm _ _))).trans (add_comm _ _),
            hs'12, hs'13, hs'14, mSort, mPerm, fun x hx ↦ (mFront x hx).right⟩, ?_, ?_, ?_⟩
        · have hx0 : x ≠ 0 := fun h ↦ hx (by simp [W_R, h])
          have hxk : x ≠ tmpBase + k := fun h ↦ hx (h ▸ hdst_mem)
          rw [hrm_s' x (Nat.pos_of_ne_zero hx0), Function.update_of_ne hxk, st_frame x hx]
        · dsimp only [variant]; rw [hs'12, si12, Int.natAbs_natCast, Int.natAbs_natCast]; omega
        · exact writtenR_insert_subset hs'wR hdst hdst_mem
        · exact hs'wI.trans (Finset.union_subset_union_right (by decide)))
      rfl hs1_hh hInv1
  rcases hInv2 with ⟨s2_keep, s2_frame, j2, k2, _, hjr2, _, _, hk2_eq, _, _, s2_14,
    hSortT2, hPerm2, _⟩
  have hj2_eq : j2 = right :=
    le_antisymm hjr2 (not_lt.mp (not_lt_of_ite_eq_zero (s2_14.symm.trans hcond)))
  subst j2
  have hk2_eq' : k2 = right := by omega
  subst k2
  have hvar1 : variant s1.rmem s1.imem = right - j0 := by
    dsimp only [variant]; simp [s1, h12, Int.natAbs_natCast]
  have hs1_wR : s1.writtenR = s.writtenR := by simp [s1]
  refine ⟨1 + t2, { s2 with pc := (seq [.iLt 14 12 10] (whileNZ 14 rightTailBody)).length },
    seq_exitsAt hs hPre hLoop, by rw [hvar1] at ht2; omega,
    (s2_keep 1 (by decide)).trans h1, (s2_keep 2 (by decide)).trans h2,
    (s2_keep 3 (by decide)).trans h3, (s2_keep 9 (by decide)).trans h9,
    (s2_keep 10 (by decide)).trans h10, s2_keep, hSortT2,
    hPerm2.trans (by rw [← arrSlice_append rm0 arrBase hlm hmr]), s2_frame, hs1_wR ▸ hwR2,
    subset_union_of_pre (A := {14}) (by
      simp only [s1, execList_cons, execList_nil, execInstr_iLt, State.writeI_writtenI]
      exact insert_subset_union (by decide) Finset.subset_union_left) hwI2 (by decide)⟩

private lemma mergeBlockBody_exitsAt {rm0 : ℕ → ℝ} {n arrBase tmpBase width q : ℕ}
    (harr1 : 1 ≤ arrBase) (htmp1 : 1 ≤ tmpBase) (hw1 : 1 ≤ width)
    (hdisj : arrBase + n ≤ tmpBase ∨ tmpBase + n ≤ arrBase)
    (hBS : BlockSorted rm0 arrBase n width) (hqn : q * (2 * width) < n)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (h0 : s.imem 0 = n) (h1 : s.imem 1 = arrBase) (h2 : s.imem 2 = tmpBase)
    (h3 : s.imem 3 = 1) (h4 : s.imem 4 = 2) (h5 : s.imem 5 = width)
    (h7 : s.imem 7 = q * (2 * width))
    (harr : ∀ p < n, s.rmem (arrBase + p) = rm0 (arrBase + p)) :
    let left := q * (2 * width)
    let right := min ((q + 1) * (2 * width)) n
    let W_R : Finset ℕ := {0} ∪ Finset.Ico tmpBase (tmpBase + n)
    let W_I : Finset ℕ := Finset.Icc 7 17
    ∃ t s',
      ExitsAt mergeBlockBody s t s' ∧
      t ≤ 33 * (right - left) + 24 ∧
      s'.imem 7 = right ∧
      s'.imem 8 = (if right < n then 1 else 0) ∧
      (∀ r ≤ 6, s'.imem r = s.imem r) ∧
      (arrSlice s'.rmem tmpBase left right).Pairwise (· ≤ ·) ∧
      arrSlice s'.rmem tmpBase left right ~ arrSlice rm0 arrBase left right ∧
      (∀ x ∉ ({0} ∪ Finset.Ico (tmpBase + left) (tmpBase + right) : Finset ℕ),
        s'.rmem x = s.rmem x) ∧
      s'.writtenR ⊆ s.writtenR ∪ W_R ∧
      s'.writtenI ⊆ s.writtenI ∪ W_I := by
  let left := q * (2 * width)
  let mid := min (left + width) n
  let right := min (left + 2 * width) n
  have hright_eq : right = min ((q + 1) * (2 * width)) n := by
    dsimp [left, right]; rw [Nat.add_mul, Nat.one_mul]
  have hlm : left ≤ mid := le_min (Nat.le_add_right _ _) (le_of_lt hqn)
  have hmr : mid ≤ right := min_le_min (by omega) le_rfl
  have hrn : right ≤ n := min_le_right _ _
  have hSortL : (arrSlice rm0 arrBase left mid).Pairwise (· ≤ ·) := by
    have hq2 : (2 * q) * width < n := by linarith
    have h := hBS (2 * q) hq2
    have hl_eq : (2 * q) * width = left := by dsimp [left]; ring
    have hm_eq : min ((2 * q + 1) * width) n = mid := by dsimp [left, mid]; congr 1; ring
    simpa [hl_eq, hm_eq] using h
  have hSortR : (arrSlice rm0 arrBase mid right).Pairwise (· ≤ ·) := by
    by_cases hmid_lt : left + width < n
    · have hq21 : (2 * q + 1) * width < n := by dsimp [left] at *; linarith
      have h := hBS (2 * q + 1) hq21
      have hm_eq : (2 * q + 1) * width = mid := by
        dsimp [left, mid]; rw [min_eq_left (le_of_lt hmid_lt)]; ring
      have hr_eq : min ((2 * q + 1 + 1) * width) n = right := by
        dsimp [left, right]; congr 1; ring
      simpa [hm_eq, hr_eq] using h
    · have hm_eq : mid = n := min_eq_right (not_lt.mp hmid_lt)
      have hr_eq : right = n := by omega
      rw [hm_eq, hr_eq, arrSlice_self]
      exact List.Pairwise.nil
  obtain ⟨t1, s1, hInit, ht1, s1_9, s1_10, s1_11, s1_12, s1_13, s1_14, s1_keep, _, s1_wR,
    s1_wI⟩ := mergeBlockInit_exitsAt hs hh h0 h4 h5 h7
  dsimp only at s1_9 s1_10 s1_11 s1_12 s1_13 s1_14
  have hdisj_r : arrBase + right ≤ tmpBase ∨ tmpBase + right ≤ arrBase := by
    rcases hdisj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  have hs1_hh : ({ s1 with pc := 0 } : State).halted = false := hInit.right.right.right
  have s1_arr : ∀ p, left ≤ p → p < right → s1.rmem (arrBase + p) = rm0 (arrBase + p) :=
    fun p _ hpr ↦ by rw [s1_wR]; exact harr p (lt_of_lt_of_le hpr hrn)
  obtain ⟨t2, s2, hMain, ht2, s2_1, s2_2, s2_3, s2_9, s2_10, s2_keep, _,
    ⟨i, j, k, hli, him, hmj, hjr, hdone, hlk, hkr, hk_eq, s2_11, s2_12, s2_13,
      hSortT2, hPerm2, hFront2⟩, s2_frame, s2_wR, s2_wI⟩ :=
    mainMerge_exitsAt harr1 htmp1 hdisj_r hlm hmr hSortL hSortR
      (s := { s1 with pc := 0 }) rfl hs1_hh
      (s1_keep 1 (by decide) |>.trans h1) (s1_keep 2 (by decide) |>.trans h2)
      (s1_keep 3 (by decide) |>.trans h3) s1_9 s1_10 s1_11 s1_12 s1_13 s1_14 s1_arr
  have s2_arr : ∀ p, left ≤ p → p < right → s2.rmem (arrBase + p) = rm0 (arrBase + p) :=
    fun p hlp hpr ↦ by
      rw [s2_frame _ (notMem_writeR_of_disj harr1 hdisj_r hpr)]; exact s1_arr p hlp hpr
  obtain ⟨t3, s3, hLeftT, ht3, s3_1, s3_2, s3_3, s3_9, s3_10, s3_keep,
    ⟨k3, hlk3, hkr3, hk3_eq, s3_11, s3_12, s3_13, hSortT3, hPerm3, hFront3⟩,
    s3_frame, s3_wR, s3_wI⟩ :=
    leftTail_exitsAt harr1 htmp1 hdisj_r hmr hSortL hli him hdone hlk hkr hk_eq
      (s := { s2 with pc := 0 }) rfl hMain.right.right.right s2_1 s2_2 s2_3 s2_9 s2_10
      s2_11 s2_12 s2_13 hSortT2 hPerm2 hFront2 s2_arr
  have s3_arr : ∀ p, left ≤ p → p < right → s3.rmem (arrBase + p) = rm0 (arrBase + p) :=
    fun p hlp hpr ↦ by
      rw [s3_frame _ (notMem_writeR_of_disj harr1 hdisj_r hpr)]; exact s2_arr p hlp hpr
  obtain ⟨t4, s4, hRightT, ht4, _, _, _, _, s4_10, s4_keep,
    hSortT4, hPerm4, s4_frame, s4_wR, s4_wI⟩ :=
    rightTail_exitsAt harr1 htmp1 hdisj_r hlm hmr hSortR hmj hjr hlk3 hkr3 hk3_eq
      (s := { s3 with pc := 0 }) rfl hLeftT.right.right.right s3_1 s3_2 s3_3 s3_9 s3_10
      s3_11 s3_12 s3_13 hSortT3 hPerm3 hFront3 s3_arr
  let s5 := execList mergeBlockEnd { s4 with pc := 0 }
  have hEnd : ExitsAt mergeBlockEnd { s4 with pc := 0 } 2 s5 :=
    exitsAt_of_isStraightLine (by trivial) rfl hRightT.right.right.right
  have hfull := seq_exitsAt hs hInit
    (seq_exitsAt (s := { s1 with pc := 0 }) rfl hMain
      (seq_exitsAt (s := { s2 with pc := 0 }) rfl hLeftT
        (seq_exitsAt (s := { s3 with pc := 0 }) rfl hRightT hEnd)))
  have hs4_keep8 : ∀ r ≤ 8, s4.imem r = s.imem r := fun r hr ↦
    (s4_keep r (by omega)).trans ((s3_keep r (by omega)).trans
      ((s2_keep r (by omega)).trans (s1_keep r hr)))
  have hWR_sub : ({0} ∪ Finset.Ico (tmpBase + left) (tmpBase + right) : Finset ℕ) ⊆
      {0} ∪ Finset.Ico tmpBase (tmpBase + n) :=
    Finset.union_subset_union_right (Finset.Ico_subset_Ico (by omega) (by omega))
  refine ⟨t1 + (t2 + (t3 + (t4 + 2))), { s5 with pc := mergeBlockBody.length }, hfull,
    by
      rw [← hright_eq]
      linarith only [ht1, ht2, ht3, ht4, Nat.sub_add_cancel hlm, Nat.sub_add_cancel hmr,
        Nat.sub_add_cancel (hlm.trans hmr), Nat.sub_add_cancel hli, Nat.sub_add_cancel him,
        Nat.sub_add_cancel hmj, Nat.sub_add_cancel hjr],
    by simp [s5, mergeBlockEnd_def, s4_10, hright_eq],
    ?_,
    fun r hr ↦ by simp [s5, mergeBlockEnd_def, show r ≠ 7 by omega, show r ≠ 8 by omega,
      hs4_keep8 r (by omega)],
    by simpa [s5, mergeBlockEnd_def, hright_eq] using hSortT4,
    by simpa [s5, mergeBlockEnd_def, hright_eq] using hPerm4,
    ?_, ?_, ?_⟩
  · simp only [s5, mergeBlockEnd_def, execList_cons, execList_nil, execInstr_iMov, execInstr_iLt,
      State.writeI_imem, Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 7)]
    rw [s4_10, hs4_keep8 0 (by decide), h0, hright_eq]; norm_cast
  · intro x hx
    simp only [← hright_eq] at hx
    simp only [s5, mergeBlockEnd_def, execList_cons, execList_nil, execInstr_iMov, execInstr_iLt,
      State.writeI_rmem]
    rw [s4_frame x hx, s3_frame x hx, s2_frame x hx, s1_wR]
  · have hw1 : s1.writtenR ⊆ s.writtenR ∪ ({0} ∪ Finset.Ico tmpBase (tmpBase + n)) := by
      rw [s1_wI.left]; exact Finset.subset_union_left
    have hw2 := subset_union_chain hw1 s2_wR hWR_sub
    have hw3 := subset_union_chain hw2 s3_wR hWR_sub
    have hw4 := subset_union_chain hw3 s4_wR hWR_sub
    simpa [s5, mergeBlockEnd_def] using hw4
  · have hw1 : s1.writtenI ⊆ s.writtenI ∪ Finset.Icc 7 17 :=
      s1_wI.right.trans (Finset.union_subset_union_right (by decide))
    have hw2 := subset_union_chain hw1 s2_wI (by decide)
    have hw3 := subset_union_chain hw2 s3_wI (by decide)
    have hw4 := subset_union_chain hw3 s4_wI (by decide)
    exact subset_union_chain hw4 (A := {7, 8}) (by
      simp only [s5, mergeBlockEnd_def, execList_cons, execList_nil, execInstr_iMov, execInstr_iLt,
        State.writeI_writtenI]
      repeat apply insert_subset_union (by decide)
      exact Finset.subset_union_left) (by decide)

private lemma innerLoop_exitsAt {rm0 : ℕ → ℝ} {n arrBase tmpBase width : ℕ}
    (harr1 : 1 ≤ arrBase) (htmp1 : 1 ≤ tmpBase) (hw1 : 1 ≤ width)
    (hdisj : arrBase + n ≤ tmpBase ∨ tmpBase + n ≤ arrBase)
    (hBS : BlockSorted rm0 arrBase n width)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (h0 : s.imem 0 = n) (h1 : s.imem 1 = arrBase) (h2 : s.imem 2 = tmpBase)
    (h3 : s.imem 3 = 1) (h4 : s.imem 4 = 2) (h5 : s.imem 5 = width)
    (h7 : s.imem 7 = 0) (h8 : s.imem 8 = if 0 < n then 1 else 0)
    (harr : ∀ p < n, s.rmem (arrBase + p) = rm0 (arrBase + p)) :
    let W_R : Finset ℕ := {0} ∪ Finset.Ico tmpBase (tmpBase + n)
    let W_I : Finset ℕ := Finset.Icc 7 17
    ∃ t s',
      ExitsAt (whileNZ 8 mergeBlockBody) s t s' ∧
      t ≤ 59 * n + 1 ∧
      (∀ r ≤ 6, s'.imem r = s.imem r) ∧
      BlockSorted s'.rmem tmpBase n (2 * width) ∧
      arrSlice s'.rmem tmpBase 0 n ~ arrSlice rm0 arrBase 0 n ∧
      (∀ x ∉ W_R, s'.rmem x = s.rmem x) ∧
      s'.writtenR ⊆ s.writtenR ∪ W_R ∧
      s'.writtenI ⊆ s.writtenI ∪ W_I := by
  let W_R : Finset ℕ := {0} ∪ Finset.Ico tmpBase (tmpBase + n)
  let W_I : Finset ℕ := Finset.Icc 7 17
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    (∀ r ≤ 6, im r = s.imem r) ∧
    (∀ x ∉ W_R, rm x = s.rmem x) ∧
    (∃ q : ℕ,
      let left := min (q * (2 * width)) n
      im 7 = left ∧
      im 8 = (if left < n then 1 else 0) ∧
      (∀ q' < q,
        (arrSlice rm tmpBase (q' * (2 * width)) (min ((q' + 1) * (2 * width)) n)).Pairwise
          (· ≤ ·)) ∧
      arrSlice rm tmpBase 0 left ~ arrSlice rm0 arrBase 0 left)
  let pot : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ 59 * (n - (im 7).natAbs)
  have hInv0 : Inv s.rmem s.imem :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, 0, by simpa using h7, by simpa using h8,
      fun q' hq ↦ absurd hq (Nat.not_lt_zero q'), by simp⟩
  obtain ⟨t, s', hExit, ht, hInv', hcond, hwR, hwI⟩ :=
    whileNZ_exitsAt_of_potential 8 mergeBlockBody Inv pot W_R W_I
      (fun st _ hsh hInvS hne ↦ by
        rcases hInvS with ⟨sikeep, st_frame, q, h7q, h8q, hPrev, hPerm⟩
        have hlt_left : min (q * (2 * width)) n < n := lt_of_ite_ne_zero (h8q ▸ hne)
        have hqn : q * (2 * width) < n := lt_of_not_ge fun hge ↦ by
          rw [min_eq_right hge] at hlt_left; exact lt_irrefl _ hlt_left
        have h7_exact : st.imem 7 = ((q * (2 * width) : ℕ) : ℤ) := by
          rw [h7q, min_eq_left (le_of_lt hqn)]
        have st_arr : ∀ p < n, st.rmem (arrBase + p) = rm0 (arrBase + p) := fun p hpn ↦ by
          have hnm := notMem_writeR_of_disj (l := 0) harr1 hdisj hpn
          rw [Nat.add_zero] at hnm
          rw [st_frame _ hnm]; exact harr p hpn
        have hleft_lt_raw : q * (2 * width) < min ((q + 1) * (2 * width)) n :=
          lt_min (by rw [Nat.add_mul, Nat.one_mul]; omega) hqn
        obtain ⟨tB, s', hBody, htB, s'7, s'8, s'keep, hSortB, hPermB, s'frame, s'wR, s'wI⟩ :=
          mergeBlockBody_exitsAt harr1 htmp1 hw1 hdisj hBS hqn
            (s := { st with pc := 0, steps := st.steps + 1 }) rfl hsh
            ((sikeep 0 (by decide)).trans h0) ((sikeep 1 (by decide)).trans h1)
            ((sikeep 2 (by decide)).trans h2) ((sikeep 3 (by decide)).trans h3)
            ((sikeep 4 (by decide)).trans h4) ((sikeep 5 (by decide)).trans h5)
            h7_exact st_arr
        let left := q * (2 * width)
        let right := min ((q + 1) * (2 * width)) n
        have hright_le : right ≤ n := min_le_right _ _
        have h_before_left : arrSlice s'.rmem tmpBase 0 left = arrSlice st.rmem tmpBase 0 left :=
          arrSlice_eq_of_eq tmpBase 0 left fun p _ hp ↦ s'frame (tmpBase + p) (by
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega)
        have h_prev_preserved : ∀ q' < q,
            (arrSlice s'.rmem tmpBase (q' * (2 * width))
              (min ((q' + 1) * (2 * width)) n)).Pairwise (· ≤ ·) := fun q' hq' ↦ by
          have hle_left : min ((q' + 1) * (2 * width)) n ≤ left :=
            le_trans (min_le_left _ _) (Nat.mul_le_mul_right _ hq')
          rw [← arrSlice_eq_of_eq tmpBase (q' * (2 * width)) (min ((q' + 1) * (2 * width)) n)
            (fun p _ hp ↦ (s'frame (tmpBase + p) (by
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega)).symm)]
          exact hPrev q' hq'
        have hWR_sub : ({0} ∪ Finset.Ico (tmpBase + left) (tmpBase + right) : Finset ℕ) ⊆ W_R :=
          Finset.union_subset_union_right (Finset.Ico_subset_Ico (by omega) (by omega))
        refine ⟨tB, s', hBody, ⟨fun r hr ↦ (s'keep r hr).trans (sikeep r hr),
          fun x hx ↦ (s'frame x fun hmem ↦ hx (hWR_sub hmem)).trans (st_frame x hx), q + 1,
          s'7, s'8, fun q' hq' ↦ (Nat.lt_succ_iff_lt_or_eq.mp hq').elim (h_prev_preserved q')
            (fun h ↦ h ▸ hSortB), ?_⟩, ?_, s'wR, s'wI⟩
        · rw [min_eq_left (le_of_lt hqn)] at hPerm
          rw [arrSlice_append s'.rmem tmpBase (Nat.zero_le _) (le_of_lt hleft_lt_raw),
            arrSlice_append rm0 arrBase (Nat.zero_le _) (le_of_lt hleft_lt_raw), h_before_left]
          exact hPerm.append hPermB
        · dsimp only [pot]
          rw [s'7, h7_exact, Int.natAbs_natCast, Int.natAbs_natCast]
          have _hleft_lt : left < right := hleft_lt_raw
          omega)
      hs hh hInv0
  rcases hInv' with ⟨s'keep, s'frame, q, _, h8q, hPrev, hPerm⟩
  have hleft_n : min (q * (2 * width)) n = n :=
    le_antisymm (min_le_right _ _) (not_lt.mp (not_lt_of_ite_eq_zero (h8q.symm.trans hcond)))
  have hnq : n ≤ q * (2 * width) := hleft_n ▸ min_le_left (q * (2 * width)) n
  have hBS' : BlockSorted s'.rmem tmpBase n (2 * width) := fun q' hq' ↦ hPrev q' <| by
    by_contra hge
    have : n ≤ q' * (2 * width) := le_trans hnq (Nat.mul_le_mul_right _ (not_lt.mp hge))
    omega
  have hpot0 : pot s.rmem s.imem = 59 * n := by dsimp only [pot]; rw [h7]; simp
  refine ⟨t, s', hExit, by rw [hpot0] at ht; exact ht, s'keep, hBS',
    by simpa [hleft_n] using hPerm, s'frame, hwR, hwI⟩

end TailDrains

section CopyAndSort

private lemma execList_copyBackBody (st : State) :
    let s' := execList copyBackBody st
    let src := (st.imem 2 + st.imem 11).natAbs
    let dst := (st.imem 1 + st.imem 11).natAbs
    (∀ x, s'.rmem x =
      Function.update (Function.update st.rmem 0 (st.rmem src)) dst (st.rmem src) x) ∧
    (∀ r ≤ 10, s'.imem r = st.imem r) ∧
    s'.imem 11 = st.imem 11 + st.imem 3 ∧
    s'.imem 14 = (if st.imem 11 + st.imem 3 < st.imem 0 then 1 else 0) ∧
    s'.writtenR ⊆ st.writtenR ∪ {0, dst} ∧
    s'.writtenI ⊆ st.writtenI ∪ {11, 14, 15, 16} := by
  refine ⟨fun x ↦ ?_, fun r hr ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simp [copyBackBody_def]
  · simp only [copyBackBody_def, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad,
      execInstr_rStore, execInstr_iLt, State.writeI_imem, State.writeR_imem]
    update_simp
  · simp only [copyBackBody_def, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad,
      execInstr_rStore, execInstr_iLt, State.writeI_imem, State.writeR_imem]
    update_simp
  · simp only [copyBackBody_def, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad,
      execInstr_rStore, execInstr_iLt, State.writeI_imem, State.writeR_imem]
    update_simp
  · simp only [copyBackBody_def, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad,
      execInstr_rStore, execInstr_iLt, State.writeI_writtenR, State.writeR_writtenR,
      State.writeI_imem, State.writeR_imem]
    update_simp
    exact insert_subset_union (by simp) (insert_subset_union (by simp) Finset.subset_union_left)
  · simp only [copyBackBody_def, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad,
      execInstr_rStore, execInstr_iLt, State.writeI_writtenI, State.writeR_writtenI]
    repeat apply insert_subset_union (by decide)
    exact Finset.subset_union_left

private lemma copyBackProg_exitsAt {rm0 : ℕ → ℝ} {n arrBase tmpBase : ℕ}
    (harr1 : 1 ≤ arrBase) (htmp1 : 1 ≤ tmpBase)
    (hdisj : arrBase + n ≤ tmpBase ∨ tmpBase + n ≤ arrBase)
    {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (h0 : s.imem 0 = n) (h1 : s.imem 1 = arrBase) (h2 : s.imem 2 = tmpBase) (h3 : s.imem 3 = 1)
    (htmp : ∀ p < n, s.rmem (tmpBase + p) = rm0 (tmpBase + p)) :
    let W_R : Finset ℕ := {0} ∪ Finset.Ico arrBase (arrBase + n)
    let W_I : Finset ℕ := {11, 14, 15, 16}
    ∃ t s',
      ExitsAt copyBackProg s t s' ∧
      t ≤ 8 * n + 3 ∧
      (∀ r ≤ 10, s'.imem r = s.imem r) ∧
      (∀ p < n, s'.rmem (arrBase + p) = rm0 (tmpBase + p)) ∧
      (∀ x ∉ W_R, s'.rmem x = s.rmem x) ∧
      s'.writtenR ⊆ s.writtenR ∪ W_R ∧
      s'.writtenI ⊆ s.writtenI ∪ W_I := by
  have hInit : ExitsAt copyBackInit s 2 (execList copyBackInit s) :=
    exitsAt_of_isStraightLine (by trivial) hs hh
  let s1 := execList copyBackInit s
  have hs1_hh : ({ s1 with pc := 0 } : State).halted = false := by simp [s1, copyBackInit_def, hh]
  let W_R : Finset ℕ := {0} ∪ Finset.Ico arrBase (arrBase + n)
  let W_I : Finset ℕ := {11, 14, 15, 16}
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    (∀ r ≤ 10, im r = s.imem r) ∧ (∀ x ∉ W_R, rm x = s.rmem x) ∧
    (∃ c ≤ n, im 11 = c ∧ im 14 = (if c < n then 1 else 0) ∧
      (∀ p < c, rm (arrBase + p) = rm0 (tmpBase + p)))
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ n - (im 11).natAbs
  have hInv1 : Inv s1.rmem s1.imem :=
    ⟨fun r hr ↦ by simp [s1, copyBackInit_def, show r ≠ 11 by omega, show r ≠ 14 by omega],
      fun _ _ ↦ by simp [s1, copyBackInit_def],
      0, Nat.zero_le n, by simp [s1, copyBackInit_def], by simp [s1, copyBackInit_def, h0],
      fun _ hp ↦ by omega⟩
  obtain ⟨t2, s2, hLoop, ht2, hInv2, hcond, hwR2, hwI2⟩ :=
    whileNZ_exitsAt_of_variant 14 copyBackBody Inv variant 6 W_R W_I
      (fun st _ hsh hInvS hne ↦ by
        rcases hInvS with ⟨sikeep, st_frame, c, hcn, si11, si14, hpref⟩
        have hcn_lt : c < n := lt_of_ite_ne_zero (si14 ▸ hne)
        let s' := execList copyBackBody { st with pc := 0, steps := st.steps + 1 }
        have hBody : ExitsAt copyBackBody { st with pc := 0, steps := st.steps + 1 } 6 s' :=
          exitsAt_of_isStraightLine (by trivial) rfl hsh
        obtain ⟨hs'rm_raw, hs'keep_raw, hs'11_raw, hs'14_raw, hs'wR, hs'wI⟩ :=
          execList_copyBackBody { st with pc := 0, steps := st.steps + 1 }
        have si0 : st.imem 0 = n := (sikeep 0 (by decide)).trans h0
        have si1 : st.imem 1 = arrBase := (sikeep 1 (by decide)).trans h1
        have si2 : st.imem 2 = tmpBase := (sikeep 2 (by decide)).trans h2
        have si3 : st.imem 3 = 1 := (sikeep 3 (by decide)).trans h3
        have hsrc : (st.imem 2 + st.imem 11).natAbs = tmpBase + c := by
          rw [si2, si11]; exact Int.natAbs_natCast _
        have hdst : (st.imem 1 + st.imem 11).natAbs = arrBase + c := by
          rw [si1, si11]; exact Int.natAbs_natCast _
        have hsrc_not : tmpBase + c ∉ W_R := by
          have h := notMem_writeR_of_disj (l := 0) htmp1 hdisj.symm hcn_lt
          rwa [Nat.add_zero] at h
        have hsrc_val : st.rmem (tmpBase + c) = rm0 (tmpBase + c) := by
          rw [st_frame _ hsrc_not]; exact htmp c hcn_lt
        have hdst_mem : arrBase + c ∈ W_R := by
          simp only [W_R, Finset.mem_union, Finset.mem_Ico]; right; omega
        have hs'11 : s'.imem 11 = ((c + 1 : ℕ) : ℤ) := by
          rw [hs'11_raw, si11, si3]; norm_cast
        have hs'14 : s'.imem 14 = if c + 1 < n then 1 else 0 := by
          rw [hs'14_raw, si11, si3, si0]; norm_cast
        have hs'rm : ∀ x, s'.rmem x =
            Function.update (Function.update st.rmem 0 (rm0 (tmpBase + c)))
              (arrBase + c) (rm0 (tmpBase + c)) x := fun x ↦ by
          simpa only [s', hsrc, hdst, hsrc_val] using hs'rm_raw x
        refine ⟨6, s', hBody, le_rfl,
          ⟨fun r hr ↦ (hs'keep_raw r hr).trans (sikeep r hr), fun x hx ↦ ?_,
            c + 1, hcn_lt, hs'11, hs'14, fun p hp ↦ ?_⟩, ?_, ?_, hs'wI⟩
        · have hx0 : x ≠ 0 := fun h ↦ hx (by simp [W_R, h])
          have hxc : x ≠ arrBase + c := fun h ↦ hx (h ▸ hdst_mem)
          rw [hs'rm x, Function.update_of_ne hxc, Function.update_of_ne hx0, st_frame x hx]
        · rw [hs'rm]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hplt | rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hpref p hplt]
          · rw [Function.update_self]
        · dsimp only [variant]; rw [hs'11, si11, Int.natAbs_natCast, Int.natAbs_natCast]; omega
        · exact writtenR_insert_subset hs'wR hdst hdst_mem)
      rfl hs1_hh hInv1
  rcases hInv2 with ⟨s2_keep, s2_frame, c2, hcn2, _, s2_14, hpref2⟩
  have hc2_eq : c2 = n :=
    le_antisymm hcn2 (not_lt.mp (not_lt_of_ite_eq_zero (s2_14.symm.trans hcond)))
  subst c2
  have hvar1 : variant s1.rmem s1.imem = n := by
    dsimp only [variant]; simp [s1, copyBackInit_def, h0]
  have hs1_wR : s1.writtenR = s.writtenR := by simp [s1, copyBackInit_def]
  refine ⟨2 + t2, { s2 with pc := copyBackProg.length }, seq_exitsAt hs hInit hLoop,
    by rw [hvar1] at ht2; omega, s2_keep, hpref2, s2_frame, hs1_wR ▸ hwR2,
    subset_union_of_pre (A := {11, 14}) (by
      simp only [s1, copyBackInit_def, execList_cons, execList_nil, execInstr_iConst,
        execInstr_iLt, State.writeI_writtenI]
      repeat apply insert_subset_union (by decide)
      exact Finset.subset_union_left) hwI2 (by decide)⟩

private lemma exitsAt_of_clearWritten {P : List Instr} {s s' : State} {t : ℕ}
    (h : ExitsAt P s.clearWritten t s') :
    ExitsAt P s t
      { s' with
        writtenR := s.writtenR ∪ s'.writtenR
        writtenI := s.writtenI ∪ s'.writtenI } := by
  obtain ⟨hmid, hrun, hpc', hhalted'⟩ := h
  refine ⟨fun k hk ↦ ?_, ?_, hpc', hhalted'⟩
  · obtain ⟨hk1, hk2⟩ := hmid k hk
    rw [run_clearWritten]; exact ⟨hk1, hk2⟩
  · rw [run_clearWritten, hrun]

private lemma imem_eq_of_exitsAt_clearWritten {P : List Instr} {s s' : State} {t : ℕ}
    {W : Finset ℕ} (h : ExitsAt P s.clearWritten t s')
    (hw : s'.writtenI ⊆ s.clearWritten.writtenI ∪ W) {r : ℕ} (hr : r ∉ W) :
    s'.imem r = s.imem r := by
  rw [← h.right.left]
  exact imem_run_eq_of_not_mem_writtenI P t s.clearWritten fun hmem ↦
    hr (by simpa [State.clearWritten_writtenI] using hw (h.right.left ▸ hmem))

private lemma mergeSortOuterBody_exitsAt {r0 : ℕ → ℝ} {i0 : ℕ → ℤ} {n arrBase tmpBase p : ℕ}
    (harr1 : 1 ≤ arrBase) (htmp1 : 1 ≤ tmpBase)
    (hdisj : arrBase + n ≤ tmpBase ∨ tmpBase + n ≤ arrBase)
    {st : State} (hspc : st.pc = 0) (hsh : st.halted = false)
    (si0 : st.imem 0 = n) (si1 : st.imem 1 = arrBase) (si2 : st.imem 2 = tmpBase)
    (si3 : st.imem 3 = 1) (si4 : st.imem 4 = 2) (si5 : st.imem 5 = (2 ^ p : ℕ))
    (st_frameR : ∀ x ∉ ({0} ∪ Finset.Ico arrBase (arrBase + n) ∪
      Finset.Ico tmpBase (tmpBase + n) : Finset ℕ), st.rmem x = r0 x)
    (st_frameI : ∀ r ∉ Finset.Icc 3 17, st.imem r = i0 r)
    (hBS : BlockSorted st.rmem arrBase n (2 ^ p))
    (hPerm : arrSlice st.rmem arrBase 0 n ~ arrSlice r0 arrBase 0 n) :
    let W_R : Finset ℕ :=
      {0} ∪ Finset.Ico arrBase (arrBase + n) ∪ Finset.Ico tmpBase (tmpBase + n)
    let W_I : Finset ℕ := Finset.Icc 3 17
    ∃ t s',
      ExitsAt mergeSortOuterBody st t s' ∧
      t ≤ 67 * n + 8 ∧
      s'.imem 0 = n ∧ s'.imem 1 = arrBase ∧ s'.imem 2 = tmpBase ∧
      s'.imem 3 = 1 ∧ s'.imem 4 = 2 ∧
      (∀ x ∉ W_R, s'.rmem x = r0 x) ∧
      (∀ r ∉ W_I, s'.imem r = i0 r) ∧
      s'.imem 5 = (2 ^ (p + 1) : ℕ) ∧
      s'.imem 6 = (if 2 ^ (p + 1) < n then 1 else 0) ∧
      BlockSorted s'.rmem arrBase n (2 ^ (p + 1)) ∧
      arrSlice s'.rmem arrBase 0 n ~ arrSlice r0 arrBase 0 n ∧
      s'.writtenR ⊆ st.writtenR ∪ W_R ∧
      s'.writtenI ⊆ st.writtenI ∪ W_I := by
  let W_R : Finset ℕ :=
    {0} ∪ Finset.Ico arrBase (arrBase + n) ∪ Finset.Ico tmpBase (tmpBase + n)
  let W_I : Finset ℕ := Finset.Icc 3 17
  let w : ℕ := 2 ^ p
  have hw_pos : 1 ≤ w := Nat.one_le_pow p 2 (by decide)
  let pPre : List Instr := [.iConst 7 0, .iLt 8 7 0]
  have hPre : ExitsAt pPre st 2 (execList pPre st) :=
    exitsAt_of_isStraightLine (by trivial) hspc hsh
  let sa := execList pPre st
  have hsa_hh : ({ sa with pc := 0 } : State).clearWritten.halted = false := by
    simp [sa, pPre, hsh]
  have hsa_arr : ∀ q < n, sa.rmem (arrBase + q) = st.rmem (arrBase + q) := fun _ _ ↦ by
    simp [sa, pPre]
  obtain ⟨tb, sb0, hInner0, htb, sb_keep, hBS_tmp, hPerm_tmp, sb_frame, sb_wR0, sb_wI0⟩ :=
    innerLoop_exitsAt harr1 htmp1 hw_pos hdisj hBS (s := { sa with pc := 0 }.clearWritten)
      rfl hsa_hh
      (by simp [sa, pPre, si0]) (by simp [sa, pPre, si1]) (by simp [sa, pPre, si2])
      (by simp [sa, pPre, si3]) (by simp [sa, pPre, si4]) (by simp [sa, pPre, si5]; rfl)
      (by simp [sa, pPre]) (by simp [sa, pPre, si0]) hsa_arr
  have hInner := exitsAt_of_clearWritten hInner0
  let sb : State :=
    { sb0 with writtenR := sa.writtenR ∪ sb0.writtenR, writtenI := sa.writtenI ∪ sb0.writtenI }
  have sb_wR : sb.writtenR ⊆ sa.writtenR ∪ ({0} ∪ Finset.Ico tmpBase (tmpBase + n)) :=
    Finset.union_subset_union_right (by simpa [State.clearWritten_writtenR] using sb_wR0)
  have sb_wI : sb.writtenI ⊆ sa.writtenI ∪ Finset.Icc 7 17 :=
    Finset.union_subset_union_right (by simpa [State.clearWritten_writtenI] using sb_wI0)
  obtain ⟨tc, sc0, hCopy0, htc, sc_keep, sc_arr, sc_frame, sc_wR0, sc_wI0⟩ :=
    copyBackProg_exitsAt harr1 htmp1 hdisj (s := { sb with pc := 0 }.clearWritten) rfl
      hInner0.right.right.right
      ((sb_keep 0 (by decide)).trans (by simp [sa, pPre, si0]))
      ((sb_keep 1 (by decide)).trans (by simp [sa, pPre, si1]))
      ((sb_keep 2 (by decide)).trans (by simp [sa, pPre, si2]))
      ((sb_keep 3 (by decide)).trans (by simp [sa, pPre, si3])) (fun _ _ ↦ rfl)
  have hCopy := exitsAt_of_clearWritten hCopy0
  let sc : State :=
    { sc0 with writtenR := sb.writtenR ∪ sc0.writtenR, writtenI := sb.writtenI ∪ sc0.writtenI }
  have sc_wR : sc.writtenR ⊆ sb.writtenR ∪ ({0} ∪ Finset.Ico arrBase (arrBase + n)) :=
    Finset.union_subset_union_right (by simpa [State.clearWritten_writtenR] using sc_wR0)
  have sc_wI : sc.writtenI ⊆ sb.writtenI ∪ {11, 14, 15, 16} :=
    Finset.union_subset_union_right (by simpa [State.clearWritten_writtenI] using sc_wI0)
  let pPost : List Instr := [.iMul 5 5 4, .iLt 6 5 0]
  let sd := execList pPost { sc with pc := 0 }
  have hPost : ExitsAt pPost { sc with pc := 0 } 2 sd :=
    exitsAt_of_isStraightLine (by trivial) rfl hCopy.right.right.right
  have hfull := seq_exitsAt hspc (seq_exitsAt hspc hPre hInner)
    (seq_exitsAt (s := { sb with pc := 0 }) rfl hCopy hPost)
  have hsc_keep6 : ∀ r ≤ 6, sc.imem r = st.imem r := fun r hr ↦
    (sc_keep r (by omega)).trans ((sb_keep r hr).trans
      (by simp [sa, pPre, show r ≠ 7 by omega, show r ≠ 8 by omega]))
  have hsd_5 : sd.imem 5 = ((2 ^ (p + 1) : ℕ) : ℤ) := by
    simp only [sd, pPost, execList_cons, execList_nil, execInstr_iMul, execInstr_iLt,
      State.writeI_imem, Function.update_of_ne (by decide : (5 : ℕ) ≠ 6), Function.update_self]
    rw [hsc_keep6 5 (by decide), hsc_keep6 4 (by decide), si5, si4]
    push_cast; rw [← pow_succ]
  have hsd_6 : sd.imem 6 = if 2 ^ (p + 1) < n then 1 else 0 := by
    simp only [sd, pPost, execList_cons, execList_nil, execInstr_iMul, execInstr_iLt,
      State.writeI_imem, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 5)]
    rw [hsc_keep6 0 (by decide), hsc_keep6 5 (by decide), hsc_keep6 4 (by decide),
      si0, si5, si4, show (w : ℤ) * 2 = ((2 ^ (p + 1) : ℕ) : ℤ) by
        dsimp only [w]; rw [pow_succ]; push_cast; rfl]
    norm_cast
  have hsd_slice : ∀ l r, r ≤ n →
      arrSlice sd.rmem arrBase l r = arrSlice sb.rmem tmpBase l r := fun l r hrn ↦ by
    simp only [arrSlice_def]
    refine List.map_congr_left fun t ht ↦ ?_
    rw [List.mem_range] at ht
    simpa [sd, pPost] using sc_arr (l + t) (by omega)
  have hBS_sd : BlockSorted sd.rmem arrBase n (2 ^ (p + 1)) := fun q hq ↦ by
    rw [hsd_slice _ _ (min_le_right _ _), pow_succ' 2 p]
    exact hBS_tmp q (by rwa [← pow_succ' 2 p])
  have hPerm_sd : arrSlice sd.rmem arrBase 0 n ~ arrSlice r0 arrBase 0 n := by
    rw [hsd_slice 0 n le_rfl]
    exact hPerm_tmp.trans (by
      rw [arrSlice_eq_of_eq arrBase 0 n (fun q _ hq ↦ (hsa_arr q hq).symm)]; exact hPerm)
  have hWR_tmp : ({0} ∪ Finset.Ico tmpBase (tmpBase + n) : Finset ℕ) ⊆ W_R :=
    Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      Finset.subset_union_right
  have hWR_arr : ({0} ∪ Finset.Ico arrBase (arrBase + n) : Finset ℕ) ⊆ W_R :=
    Finset.subset_union_left
  refine ⟨2 + tb + (tc + 2), { sd with pc := mergeSortOuterBody.length },
    hfull, by linarith only [htb, htc],
    by simp [sd, pPost, hsc_keep6 0 (by decide), si0],
    by simp [sd, pPost, hsc_keep6 1 (by decide), si1],
    by simp [sd, pPost, hsc_keep6 2 (by decide), si2],
    by simp [sd, pPost, hsc_keep6 3 (by decide), si3],
    by simp [sd, pPost, hsc_keep6 4 (by decide), si4],
    fun x hx ↦ by
      simpa [sd, pPost] using (sc_frame x fun h ↦ hx (hWR_arr h)).trans
        ((sb_frame x fun h ↦ hx (hWR_tmp h)).trans (by simp [sa, pPre, st_frameR x hx])),
    fun r hr ↦ ?_, hsd_5, hsd_6, hBS_sd, hPerm_sd, ?_, ?_⟩
  · have hr_not : r ∉ ({5, 6, 7, 8} : Finset ℕ) := fun h ↦ hr ((by decide : {5, 6, 7, 8} ⊆ W_I) h)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr_not
    have hsd_sc : sd.imem r = sc.imem r := by simp [sd, pPost, hr_not.left, hr_not.right.left]
    have hsc_sb : sc.imem r = sb.imem r := imem_eq_of_exitsAt_clearWritten hCopy0 sc_wI0
      (fun h ↦ hr ((by decide : ({11, 14, 15, 16} : Finset ℕ) ⊆ W_I) h))
    have hsb_sa : sb.imem r = sa.imem r := imem_eq_of_exitsAt_clearWritten hInner0 sb_wI0
      (fun h ↦ hr ((by decide : Finset.Icc 7 17 ⊆ W_I) h))
    have hsa_st : sa.imem r = st.imem r := by
      simp [sa, pPre, hr_not.right.right.left, hr_not.right.right.right]
    rw [hsd_sc, hsc_sb, hsb_sa, hsa_st, st_frameI r hr]
  · have hwa : sa.writtenR ⊆ st.writtenR ∪ W_R := by simp [sa, pPre]
    have hwc := subset_union_chain (subset_union_chain hwa sb_wR hWR_tmp) sc_wR hWR_arr
    have hsd_wR : sd.writtenR = sc.writtenR := by simp [sd, pPost]
    exact hsd_wR ▸ hwc
  · have hwa : sa.writtenI ⊆ st.writtenI ∪ W_I :=
      subset_union_chain Finset.subset_union_left (A := {7, 8}) (by
        simp only [sa, pPre, execList_cons, execList_nil, execInstr_iConst, execInstr_iLt,
          State.writeI_writtenI]
        repeat apply insert_subset_union (by decide)
        exact Finset.subset_union_left) (by decide)
    have hwb := subset_union_chain hwa sb_wI (by decide)
    have hwc := subset_union_chain hwb sc_wI (by decide)
    exact subset_union_chain hwc (A := {5, 6}) (by
      simp only [sd, pPost, execList_cons, execList_nil, execInstr_iMul, execInstr_iLt,
        State.writeI_writtenI]
      repeat apply insert_subset_union (by decide)
      exact Finset.subset_union_left) (by decide)

/-- Relocatable normal-exit specification (`ExitsAt`) for the halt-free merge-sort body
`seq mergeSortInit (whileNZ 6 mergeSortOuterBody)` starting from any non-halted state `st` at
`pc = 0`. -/
theorem mergeSortBody_exitsAt {n arrBase tmpBase : ℕ}
    (harr1 : 1 ≤ arrBase) (htmp1 : 1 ≤ tmpBase)
    (hdisj : arrBase + n ≤ tmpBase ∨ tmpBase + n ≤ arrBase)
    {st : State} (hspc : st.pc = 0) (hsh : st.halted = false)
    (hn : st.imem 0 = n) (harr : st.imem 1 = arrBase) (htmp : st.imem 2 = tmpBase) :
    let W_R : Finset ℕ :=
      {0} ∪ Finset.Ico arrBase (arrBase + n) ∪ Finset.Ico tmpBase (tmpBase + n)
    let W_I : Finset ℕ := Finset.Icc 3 17
    ∃ t s',
      ExitsAt (seq mergeSortInit (whileNZ 6 mergeSortOuterBody)) st t s' ∧
      t ≤ 77 * n * (Nat.log 2 n + 1) + 5 ∧
      (arrSlice s'.rmem arrBase 0 n).Pairwise (· ≤ ·) ∧
      (∀ i j, i ≤ j → j < n → s'.rmem (arrBase + i) ≤ s'.rmem (arrBase + j)) ∧
      arrSlice s'.rmem arrBase 0 n ~ arrSlice st.rmem arrBase 0 n ∧
      (∀ addr ∉ W_R, s'.rmem addr = st.rmem addr) ∧
      (∀ addr ∉ W_I, s'.imem addr = st.imem addr) ∧
      s'.writtenR ⊆ st.writtenR ∪ W_R ∧
      s'.writtenI ⊆ st.writtenI ∪ W_I := by
  have hInit : ExitsAt mergeSortInit st 4 (execList mergeSortInit st) :=
    exitsAt_of_isStraightLine (by trivial) hspc hsh
  let s1 := execList mergeSortInit st
  let W_R : Finset ℕ :=
    {0} ∪ Finset.Ico arrBase (arrBase + n) ∪ Finset.Ico tmpBase (tmpBase + n)
  let W_I : Finset ℕ := Finset.Icc 3 17
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    im 0 = n ∧ im 1 = arrBase ∧ im 2 = tmpBase ∧ im 3 = 1 ∧ im 4 = 2 ∧
    (∀ x ∉ W_R, rm x = st.rmem x) ∧
    (∀ r ∉ W_I, im r = st.imem r) ∧
    (∃ p : ℕ,
      let w : ℕ := 2 ^ p
      im 5 = w ∧
      im 6 = (if w < n then 1 else 0) ∧
      BlockSorted rm arrBase n w ∧
      arrSlice rm arrBase 0 n ~ arrSlice st.rmem arrBase 0 n)
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦
    if (im 5).natAbs < n then Nat.log 2 n + 1 - Nat.log 2 (im 5).natAbs else 0
  have hs1_hh : ({ s1 with pc := 0 } : State).halted = false := by
    simp [s1, mergeSortInit_def, hsh]
  have hInv1 : Inv s1.rmem s1.imem := by
    refine ⟨by simp [s1, mergeSortInit_def, hn], by simp [s1, mergeSortInit_def, harr],
      by simp [s1, mergeSortInit_def, htmp], by simp [s1, mergeSortInit_def],
      by simp [s1, mergeSortInit_def], fun _ _ ↦ by simp [s1, mergeSortInit_def],
      fun r hr ↦ by
        have hr_not : r ∉ ({3, 4, 5, 6} : Finset ℕ) :=
          fun h ↦ hr ((by decide : {3, 4, 5, 6} ⊆ W_I) h)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr_not
        simp only [s1, mergeSortInit_def, execList_cons, execList_nil, execInstr_iConst,
          execInstr_iLt, State.writeI_imem, Function.update_of_ne hr_not.left,
          Function.update_of_ne hr_not.right.left, Function.update_of_ne hr_not.right.right.left,
          Function.update_of_ne hr_not.right.right.right],
      0, by simp [s1, mergeSortInit_def], by simp [s1, mergeSortInit_def, hn],
      blockSorted_one _ _ _, List.Perm.refl _⟩
  obtain ⟨t2, s2, hLoop, ht2, hInv2, hcond, hwR2, hwI2⟩ :=
    whileNZ_exitsAt_of_variant 6 mergeSortOuterBody Inv variant (67 * n + 8) W_R W_I
      (fun sb _ hsb_hh hInvS hne ↦ by
        rcases hInvS with ⟨si0, si1, si2, si3, si4, sb_frameR, sb_frameI,
          p, si5, si6, hBS, hPerm⟩
        have hwn : 2 ^ p < n := lt_of_ite_ne_zero (si6 ▸ hne)
        obtain ⟨t, s', hExit, ht, s'0, s'1, s'2, s'3, s'4, s'frameR, s'frameI,
          s'5, s'6, hBS', hPerm', hwR, hwI⟩ :=
          mergeSortOuterBody_exitsAt (st := { sb with pc := 0, steps := sb.steps + 1 })
            harr1 htmp1 hdisj rfl hsb_hh
            si0 si1 si2 si3 si4 si5 sb_frameR sb_frameI hBS hPerm
        refine ⟨t, s', hExit, ht,
          ⟨s'0, s'1, s'2, s'3, s'4, s'frameR, s'frameI, p + 1, s'5, s'6, hBS', hPerm'⟩,
          ?_, hwR, hwI⟩
        dsimp only [variant]
        rw [s'5, si5, Int.natAbs_natCast, Int.natAbs_natCast,
          Nat.log_pow (by decide : 1 < 2) (p + 1), Nat.log_pow (by decide : 1 < 2) p,
          ite_eq_left_iff.mpr fun h ↦ absurd hwn h]
        have hp_le : p ≤ Nat.log 2 n :=
          Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_lt hwn)
        split_ifs
        · exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le hp_le) (Nat.lt_succ_self p)
        · exact Nat.sub_pos_of_lt (Nat.lt_succ_of_le hp_le))
      rfl hs1_hh hInv1
  rcases hInv2 with ⟨_, _, _, _, _, s2_frameR, s2_frameI, p2, _, s2_6, hBS2, hPerm2⟩
  have hn_le_w2 : n ≤ 2 ^ p2 := not_lt.mp (not_lt_of_ite_eq_zero (s2_6.symm.trans hcond))
  let p1 := seq mergeSortInit (whileNZ 6 mergeSortOuterBody)
  have ht2_bound : 4 + t2 ≤ 77 * n * (Nat.log 2 n + 1) + 5 := by
    have hvar1 : variant s1.rmem s1.imem = if 1 < n then Nat.log 2 n + 1 else 0 := by
      dsimp only [variant]; simp [s1, mergeSortInit_def]
    rw [hvar1] at ht2
    split_ifs at ht2 with hn1
    · have h67 : (Nat.log 2 n + 1) * (67 * n + 8 + 2) ≤ 77 * n * (Nat.log 2 n + 1) :=
        (Nat.mul_le_mul_left _ (by omega : 67 * n + 8 + 2 ≤ 77 * n)).trans_eq (Nat.mul_comm _ _)
      omega
    · omega
  have hSort_final : (arrSlice s2.rmem arrBase 0 n).Pairwise (· ≤ ·) :=
    arrSlice_pairwise_of_blockSorted hn_le_w2 hBS2
  have hs1_wR : s1.writtenR = st.writtenR := by simp [s1, mergeSortInit_def]
  refine ⟨4 + t2, { s2 with pc := p1.length }, seq_exitsAt hspc hInit hLoop, ht2_bound,
    hSort_final,
    fun i j hij hjn ↦ arrSlice_pairwise_iff_monotone.mp hSort_final i j (Nat.zero_le i) hij hjn,
    hPerm2, s2_frameR, s2_frameI, hs1_wR ▸ hwR2,
    subset_union_of_pre (A := {3, 4, 5, 6}) (by
      simp only [s1, mergeSortInit_def, execList_cons, execList_nil, execInstr_iConst,
        execInstr_iLt, State.writeI_writtenI]
      repeat apply insert_subset_union (by decide)
      exact Finset.subset_union_left) hwI2 (by decide)⟩

/-- Correctness, exact $O(n \log n)$ step bound (`≤ 77 * n * (Nat.log 2 n + 1) + 6`),
$O(n)$ space usage (`≤ 2 * n + 16`), and full memory framing for `mergeSortProg`. -/
theorem mergeSortProg_correct (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) (n arrBase tmpBase : ℕ)
    (hn : i0 0 = n) (harr : i0 1 = arrBase) (htmp : i0 2 = tmpBase)
    (harr1 : 1 ≤ arrBase) (htmp1 : 1 ≤ tmpBase)
    (hdisj : arrBase + n ≤ tmpBase ∨ tmpBase + n ≤ arrBase) :
    let budget := 77 * n * (Nat.log 2 n + 1) + 6
    let sf := run mergeSortProg budget (State.init r0 i0)
    sf.halted = true ∧
    sf.steps ≤ budget ∧
    (arrSlice sf.rmem arrBase 0 n).Pairwise (· ≤ ·) ∧
    (∀ i j, i ≤ j → j < n → sf.rmem (arrBase + i) ≤ sf.rmem (arrBase + j)) ∧
    arrSlice sf.rmem arrBase 0 n ~ arrSlice r0 arrBase 0 n ∧
    sf.writtenR ⊆ {0} ∪ Finset.Ico arrBase (arrBase + n) ∪ Finset.Ico tmpBase (tmpBase + n) ∧
    sf.writtenI ⊆ Finset.Icc 3 17 ∧
    (sf.writtenR \ (Finset.Ico arrBase (arrBase + n) ∪ Finset.Ico tmpBase (tmpBase + n))).card +
      sf.writtenI.card ≤ 16 ∧
    sf.spaceUsed ≤ 2 * n + 16 ∧
    (∀ addr ∉ ({0} : Finset ℕ) ∪ Finset.Ico arrBase (arrBase + n) ∪
        Finset.Ico tmpBase (tmpBase + n), sf.rmem addr = r0 addr) ∧
    (∀ addr ∉ Finset.Icc 3 17, sf.imem addr = i0 addr) := by
  set s0 := State.init r0 i0
  let p1 := seq mergeSortInit (whileNZ 6 mergeSortOuterBody)
  let W_R : Finset ℕ :=
    {0} ∪ Finset.Ico arrBase (arrBase + n) ∪ Finset.Ico tmpBase (tmpBase + n)
  let W_I : Finset ℕ := Finset.Icc 3 17
  obtain ⟨t1, s3, hSeq1, ht1, hSort, hMono, hPerm, hFrameR, hFrameI, hwR0, hwI0⟩ :=
    mergeSortBody_exitsAt (st := s0) harr1 htmp1 hdisj rfl rfl hn harr htmp
  have hwR : s3.writtenR ⊆ W_R := by
    dsimp [W_R]
    simpa [s0, State.init_writtenR] using hwR0
  have hwI : s3.writtenI ⊆ W_I := by simpa [s0, State.init_writtenI] using hwI0
  have hs3_pc : s3.pc = p1.length := hSeq1.2.2.1
  have hs3_hh : s3.halted = false := hSeq1.2.2.2
  have hs3_eq : ({ s3 with pc := p1.length } : State) = s3 := by
    rcases s3 with ⟨pc, rmem, imem, steps, writtenR, writtenI, halted⟩
    simp only at hs3_pc
    subst hs3_pc
    rfl
  have hrun_p1 : run mergeSortProg t1 s0 = s3 := by
    rw [mergeSortProg_def, ← hs3_eq]
    have hEmb := embedsAt_progConcat_left p1 [.halt]
    simpa [s0, seq_def, p1, State.init_def] using run_embedsAt_of_exitsAt hEmb hSeq1
  have hget_halt : mergeSortProg[p1.length]? = some .halt := by
    rw [mergeSortProg_def]
    have hlt : p1.length < (seq p1 [.halt]).length := by simp
    rw [List.getElem?_eq_getElem hlt]
    have hEmb := embedsAt_progConcat_right p1 [.halt] 0 (by simp)
    rw [← seq_def] at hEmb
    exact hEmb
  let s4 : State := { s3 with steps := s3.steps + 1, halted := true }
  have hstep_halt : step mergeSortProg s3 = s4 := by
    have hget' : mergeSortProg[s3.pc]? = some .halt := hs3_pc ▸ hget_halt
    rw [step_of_getElem?_some (instr := .halt) hs3_hh hget']
    simp [execInstr_halt, s4]
  have hrun_halt : run mergeSortProg (t1 + 1) s0 = s4 := by
    rw [run_add, hrun_p1, run_succ, run_zero, hstep_halt]
  have hHalts : HaltsIn mergeSortProg s0 (t1 + 1) := by
    rw [haltsIn_def, hrun_halt]
  have hsf_eq : run mergeSortProg (77 * n * (Nat.log 2 n + 1) + 6) s0 = s4 :=
    (HaltsIn.run_eq_of_le hHalts (by omega)).trans hrun_halt
  have haux_card :
      (s3.writtenR \ (Finset.Ico arrBase (arrBase + n) ∪ Finset.Ico tmpBase (tmpBase + n))).card +
        s3.writtenI.card ≤ 16 := by
    have h1 :
        (s3.writtenR \ (Finset.Ico arrBase (arrBase + n) ∪ Finset.Ico tmpBase (tmpBase + n))).card ≤
          1 := by
      dsimp only [W_R] at hwR; clear hwI; finset_card
    have hWI_card : W_I.card = 15 := by decide
    have h2 : s3.writtenI.card ≤ 15 := by clear hwR; finset_card
    omega
  have hspace_final : s3.spaceUsed ≤ 2 * n + 16 := by
    rw [State.spaceUsed_def]
    have hA : (Finset.Ico arrBase (arrBase + n)).card = n := by simp
    have hT : (Finset.Ico tmpBase (tmpBase + n)).card = n := by simp
    have h1 : s3.writtenR.card ≤ 2 * n + 1 := by
      dsimp only [W_R] at hwR; clear hwI; finset_card
    have hWI_card : W_I.card = 15 := by decide
    have h2 : s3.writtenI.card ≤ 15 := by clear hwR; finset_card
    omega
  dsimp only
  rw [hsf_eq]
  refine ⟨rfl, ?_, hSort, hMono, hPerm, hwR, hwI, haux_card, hspace_final, hFrameR, hFrameI⟩
  have hsteps3 : s3.steps ≤ t1 := by
    have hst := steps_run_le mergeSortProg t1 s0
    rw [hrun_p1] at hst
    simpa [s0] using hst
  dsimp [s4]
  omega

end CopyAndSort

end PaperLib.Computability.RealRAM
