/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.EdelmanGreene.Insertion
public import PaperLib.Combinatorics.Young.EdelmanGreene.TripleBump

/-!
# Coxeter--Knuth Invariance of Edelman--Greene Insertion

This module completes the single-row Coxeter--Knuth bumping invariance for Edelman--Greene
insertion and lifts three-letter moves down all rows of an Edelman--Greene tableau to prove
Coxeter--Knuth invariance on reduced words in `Equiv.Perm (Fin n)`. All results are proved
unconditionally under standard Lean axioms.

## Main results

- `PaperLib.EdelmanGreene.egBumpWord_knuth₁`: single-row invariance up to output `IsCK3` for the
  first Knuth move `[x, z, y] ↔ [z, x, y]` (`x < y < z`).
- `PaperLib.EdelmanGreene.egBumpWord_isCK3`: full single-row invariance up to output `IsCK3` for
  any elementary three-letter Coxeter--Knuth move `IsCK3 t₁ t₂`.
- `PaperLib.EdelmanGreene.wordProd_egBumpWord`: Coxeter product and total length conservation for
  `egBumpWord` on reduced inputs.
- `PaperLib.EdelmanGreene.foldl_egRowInsert_eq_of_isCK3`,
  `PaperLib.EdelmanGreene.egInsertList_append`: full-tableau invariance under elementary
  three-letter moves `IsCK3` and the append formula for `egInsertList`.
- `PaperLib.EdelmanGreene.isCoxeterKnuthStep_wordProd_and_length`,
  `PaperLib.EdelmanGreene.isCoxeterKnuth_wordProd_and_length`,
  `PaperLib.EdelmanGreene.isReduced_iff_of_isCoxeterKnuth`: Coxeter product, word length, and
  reducedness invariance under Coxeter--Knuth equivalence.
- `PaperLib.EdelmanGreene.egInsert_fst_eq_of_isCoxeterKnuthStep`,
  `PaperLib.EdelmanGreene.egInsert_fst_eq_of_isCoxeterKnuth`,
  `PaperLib.EdelmanGreene.egInsertTableau_eq_of_isCoxeterKnuth`: Coxeter--Knuth invariance of the
  Edelman--Greene insertion tableau on reduced words.

## References

* [A. Björner and F. Brenti, *Combinatorics of Coxeter groups*][bjorner2005] (2005), Graduate Texts
  in Mathematics 231, ISBN 3-540-44238-3, MR2133266.
* P. Edelman and C. Greene, *Balanced tableaux*, Adv. Math. 63 (1987), 42--99, Theorem 6.24.
* R. P. Stanley, *On the number of reduced decompositions of elements of Coxeter groups*,
  European J. Combin. 5 (1984), 359--372.

## Tags

Edelman-Greene insertion, Coxeter-Knuth equivalence, symmetric group, reduced word, Young tableau
-/

public section

open List TauCeti
open _root_.EdelmanGreene

namespace PaperLib.EdelmanGreene

/-! ### Single-Row First Knuth Preservation -/

section SingleRowKnuth

private theorem isReduced_toFinWord_append_of_isCK3 {n : ℕ} {row u v : List ℕ}
    (hb : ∀ w ∈ row, w < n - 1) (hu : ∀ w ∈ u, w < n - 1) (hck : IsCK3 u v)
    (hred : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ u))) :
    (permCoxeterSystem n).IsReduced (toFinWord n (row ++ v)) := by
  refine isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred ?_ ?_
  · rw [toFinWord_append, toFinWord_append, (permCoxeterSystem n).wordProd_append,
      (permCoxeterSystem n).wordProd_append, isCK3_wordProd_eq hck.symm (isCK3_bound hck hu)]
  · have hv : ∀ w ∈ v, w < n - 1 := isCK3_bound hck hu
    have hb1 : ∀ w ∈ row ++ v, w < n - 1 := fun w hw ↦
      (mem_append.mp hw).elim (hb w) (hv w)
    have hb2 : ∀ w ∈ row ++ u, w < n - 1 := fun w hw ↦
      (mem_append.mp hw).elim (hb w) (hu w)
    rw [length_toFinWord hb1, length_toFinWord hb2, length_append, length_append,
      isCK3_length_eq hck]

private theorem egRowBump_snd_le_of_mem {y z : ℕ} {row : List ℕ}
    (hrow : row.Pairwise (· < ·)) (hyz : y < z) (hz : z ∈ row) :
    ∃ by_, (egRowBump y row).2 = some by_ ∧ by_ ≤ z := by
  have hne : (egRowBump y row).2 ≠ none := by
    rw [ne_eq, egRowBump_snd_eq_none_iff]
    exact fun hall ↦ absurd (hall z hz) (not_le.mpr hyz)
  obtain ⟨by_, hby_eq⟩ := Option.ne_none_iff_exists'.mp hne
  refine ⟨by_, hby_eq, ?_⟩
  obtain ⟨py, qy, hrow_y, hpy_le, _, _⟩ :=
    (egRowBump_eq_some_iff y by_ row (egRowBump y row).1).mp (Prod.ext rfl hby_eq)
  by_contra hgt
  have hlt : z < by_ := not_le.mp hgt
  have hz_mem : z ∈ py ++ by_ :: qy := hrow_y ▸ hz
  rcases mem_append.mp hz_mem with h | h
  · exact absurd (hpy_le z h) (not_le.mpr hyz)
  · rcases mem_cons.mp h with rfl | hq
    · exact lt_irrefl _ hlt
    · have hpw := pairwise_append.mp (hrow_y ▸ hrow)
      have := (pairwise_cons.mp hpw.2.1).1 z hq
      omega

private theorem egBumpWord_knuth₁_of_forall_le {n x y z : ℕ} {row : List ℕ}
    (hrow : row.Pairwise (· < ·)) (hb : ∀ w ∈ row, w < n - 1)
    (hxy : x < y) (hyz : y < z)
    (hred_z : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [z])))
    (hle_z : ∀ w ∈ row, w ≤ z) :
    (egBumpWord [x, z, y] row).1 = (egBumpWord [z, x, y] row).1 ∧
      ((egBumpWord [x, z, y] row).2 = (egBumpWord [z, x, y] row).2 ∨
        IsCK3 (egBumpWord [x, z, y] row).2 (egBumpWord [z, x, y] row).2) := by
  have hz1_not : z + 1 ∉ row := fun hm ↦ by have := hle_z (z + 1) hm; omega
  have hz_not : z ∉ row := not_mem_of_not_succ_mem_ck hrow hb hred_z hz1_not
  have hlt_z : ∀ w ∈ row, w < z := fun w hw ↦
    lt_of_le_of_ne (hle_z w hw) (fun hwz ↦ hz_not (hwz ▸ hw))
  have hz_row : egRowBump z row = (row ++ [z], none) := egRowBump_of_forall_le z row hle_z
  rcases egRowBump_cases_ck x row with
      ⟨hle_x, hbx⟩ | ⟨_, _, bx, _, _, _, hbx⟩
  · have hy_not_row : y ∉ row ++ [x, z] := fun hm ↦ by
      rcases mem_append.mp hm with h | h
      · exact absurd (hle_x y h) (not_le.mpr hxy)
      · simp at h; omega
    have hy_rowx : egRowBump y (row ++ [x, z]) = (row ++ [x, y], some z) :=
      (egRowBump_eq_some_iff y z (row ++ [x, z]) (row ++ [x, y])).mpr
        ⟨row ++ [x], [], by simp, fun w hw ↦ by
          rcases mem_append.mp hw with h | h
          · exact (hle_x w h).trans hxy.le
          · simp only [mem_singleton] at h; subst h; exact hxy.le,
         hyz, by simp [hy_not_row]⟩
    have hx_rowz : egRowBump x (row ++ [z]) = (row ++ [x], some z) :=
      (egRowBump_eq_some_iff x z (row ++ [z]) (row ++ [x])).mpr
        ⟨row, [], rfl, hle_x, hxy.trans hyz, by simp [show z ≠ x + 1 by omega]⟩
    have hxz : egRowBump z (row ++ [x]) = (row ++ [x, z], none) := by
      simpa [append_assoc] using egRowBump_of_forall_le z (row ++ [x]) fun w hw ↦ by
        rcases mem_append.mp hw with h | h
        · exact hle_z w h
        · simp only [mem_singleton] at h; omega
    have hy_rx : egRowBump y (row ++ [x]) = (row ++ [x, y], none) := by
      simpa [append_assoc] using egRowBump_of_forall_le y (row ++ [x]) fun w hw ↦ by
        rcases mem_append.mp hw with h | h
        · exact (hle_x w h).trans hxy.le
        · simp only [mem_singleton] at h; omega
    refine ⟨?_, Or.inl ?_⟩
    · simp only [egBumpWord_cons, egBumpWord_nil, hbx, hxz, hy_rowx, hz_row, hx_rowz, hy_rx]
    · simp only [egBumpWord_cons, egBumpWord_nil, hbx, hxz, hy_rowx, hz_row, hx_rowz, hy_rx]
      simp only [Option.toList_none, Option.toList_some, nil_append, append_nil]
  · have hbx_eq : egRowBump x row = ((egRowBump x row).1, some bx) :=
      Prod.ext rfl (by rw [hbx])
    have hrx_lt_z : ∀ w ∈ (egRowBump x row).1, w < z := fun w hw ↦ by
      rcases mem_egRowBump_fst_subset hw with rfl | h
      · exact hxy.trans hyz
      · exact hlt_z w h
    have hz_rx : egRowBump z (egRowBump x row).1 = ((egRowBump x row).1 ++ [z], none) :=
      egRowBump_of_forall_le z _ (fun w hw ↦ (hrx_lt_z w hw).le)
    have hx_rowz : egRowBump x (row ++ [z]) = ((egRowBump x row).1 ++ [z], some bx) :=
      egRowBump_append_right_of_exists_lt_ck hbx_eq fun w hw ↦ by
        simp only [mem_singleton] at hw; subst hw; exact hxy.trans hyz
    refine ⟨?_, Or.inl ?_⟩
    · simp only [egBumpWord_cons, egBumpWord_nil]
      rw [hbx_eq, hz_rx, hz_row, hx_rowz]
    · simp only [egBumpWord_cons, egBumpWord_nil]
      rw [hbx_eq, hz_rx, hz_row, hx_rowz]
      simp only [Option.toList_some, Option.toList_none, append_nil, nil_append]

private theorem egBumpWord_knuth₁_of_split_le {x y z bz : ℕ} {L R : List ℕ}
    (hrow : (L ++ bz :: R).Pairwise (· < ·)) (hxy : x < y) (hyz : y < z) (hbz_gt : z < bz)
    (hL_le_x : ∀ w ∈ L, w ≤ x) :
    (egBumpWord [x, z, y] (L ++ bz :: R)).1 = (egBumpWord [z, x, y] (L ++ bz :: R)).1 ∧
      ((egBumpWord [x, z, y] (L ++ bz :: R)).2 = (egBumpWord [z, x, y] (L ++ bz :: R)).2 ∨
        IsCK3 (egBumpWord [x, z, y] (L ++ bz :: R)).2
          (egBumpWord [z, x, y] (L ++ bz :: R)).2) := by
  have hL_lt_z : ∀ w ∈ L, w < z := fun w hw ↦ (hL_le_x w hw).trans_lt (hxy.trans hyz)
  have hR_gt_z : ∀ w ∈ R, z < w := fun w hw ↦
    hbz_gt.trans ((pairwise_cons.mp (pairwise_append.mp hrow).2.1).1 w hw)
  have hz_not_row : z ∉ L ++ bz :: R := fun hm ↦ by
    rcases mem_append.mp hm with h | h
    · exact absurd (hL_lt_z z h) (lt_irrefl z)
    · rcases mem_cons.mp h with rfl | h2
      · exact absurd hbz_gt (lt_irrefl z)
      · exact absurd (hR_gt_z z h2) (lt_irrefl z)
  have hz_row : egRowBump z (L ++ bz :: R) = (L ++ z :: R, some bz) :=
    (egRowBump_eq_some_iff z bz (L ++ bz :: R) (L ++ z :: R)).mpr
      ⟨L, R, rfl, fun w hw ↦ (hL_lt_z w hw).le, hbz_gt, by simp [hz_not_row]⟩
  have hx_row : egRowBump x (L ++ bz :: R) = (L ++ x :: R, some bz) :=
    (egRowBump_eq_some_iff x bz (L ++ bz :: R) (L ++ x :: R)).mpr
      ⟨L, R, rfl, hL_le_x, hxy.trans (hyz.trans hbz_gt), by simp [show bz ≠ x + 1 by omega]⟩
  have hx_rz : egRowBump x (L ++ z :: R) = (L ++ x :: R, some z) :=
    (egRowBump_eq_some_iff x z (L ++ z :: R) (L ++ x :: R)).mpr
      ⟨L, R, rfl, hL_le_x, hxy.trans hyz, by simp [show z ≠ x + 1 by omega]⟩
  cases R with
  | nil =>
    have hz_rx : egRowBump z (L ++ [x]) = (L ++ [x, z], none) := by
      simpa [append_assoc] using egRowBump_of_forall_le z (L ++ [x]) fun w hw ↦ by
        rcases mem_append.mp hw with h | h
        · exact (hL_lt_z w h).le
        · simp only [mem_singleton] at h; omega
    have hy_not : y ∉ L ++ [x, z] := fun hm ↦ by
      rcases mem_append.mp hm with h | h
      · exact absurd (hL_le_x y h) (not_le.mpr hxy)
      · simp at h; omega
    have hy_rxz : egRowBump y (L ++ [x, z]) = (L ++ [x, y], some z) :=
      (egRowBump_eq_some_iff y z (L ++ [x, z]) (L ++ [x, y])).mpr
        ⟨L ++ [x], [], by simp, fun w hw ↦ by
          rcases mem_append.mp hw with h | h
          · exact (hL_le_x w h).trans hxy.le
          · simp only [mem_singleton] at h; subst h; exact hxy.le,
         hyz, by simp [hy_not]⟩
    have hy_rx : egRowBump y (L ++ [x]) = (L ++ [x, y], none) := by
      simpa [append_assoc] using egRowBump_of_forall_le y (L ++ [x]) fun w hw ↦ by
        rcases mem_append.mp hw with h | h
        · exact (hL_le_x w h).trans hxy.le
        · simp only [mem_singleton] at h; omega
    refine ⟨?_, Or.inl ?_⟩
    · simp only [egBumpWord_cons, egBumpWord_nil]
      rw [hx_row, hz_rx, hy_rxz, hz_row, hx_rz, hy_rx]
    · simp only [egBumpWord_cons, egBumpWord_nil]
      rw [hx_row, hz_rx, hy_rxz, hz_row, hx_rz, hy_rx]
      simp only [Option.toList_some, Option.toList_none, nil_append, append_nil]
  | cons w R' =>
    have hbzw : bz < w :=
      (pairwise_cons.mp (pairwise_append.mp hrow).2.1).1 w mem_cons_self
    have hz_not_xR : z ∉ L ++ x :: w :: R' := fun hm ↦ by
      rcases mem_append.mp hm with h | h
      · exact absurd (hL_lt_z z h) (lt_irrefl z)
      · rcases mem_cons.mp h with rfl | h2
        · omega
        · rcases mem_cons.mp h2 with rfl | h4
          · omega
          · exact absurd (hR_gt_z z (mem_cons_of_mem _ h4)) (lt_irrefl z)
    have hz_rx : egRowBump z (L ++ x :: w :: R') = (L ++ x :: z :: R', some w) :=
      (egRowBump_eq_some_iff z w _ _).mpr
        ⟨L ++ [x], R', by simp, fun u hu ↦ by
          rcases mem_append.mp hu with h | h
          · exact (hL_lt_z u h).le
          · simp only [mem_singleton] at h; omega,
         hbz_gt.trans hbzw, by simp [hz_not_xR]⟩
    have hy_not_tail : ∀ a ∈ R', a ≠ y := fun a ha heq ↦ by
      have := hR_gt_z a (mem_cons_of_mem _ ha); omega
    have hy_not_zR : y ∉ L ++ x :: z :: R' := fun hm ↦ by
      rcases mem_append.mp hm with h | h
      · exact absurd (hL_le_x y h) (not_le.mpr hxy)
      · rcases mem_cons.mp h with rfl | h2
        · omega
        · rcases mem_cons.mp h2 with rfl | h4
          · omega
          · exact hy_not_tail y h4 rfl
    have hy_rxz : egRowBump y (L ++ x :: z :: R') = (L ++ x :: y :: R', some z) :=
      (egRowBump_eq_some_iff y z _ _).mpr
        ⟨L ++ [x], R', by simp, fun u hu ↦ by
          rcases mem_append.mp hu with h | h
          · exact (hL_le_x u h).trans hxy.le
          · simp only [mem_singleton] at h; omega,
         hyz, by simp [hy_not_zR]⟩
    have hy_not_wR : y ∉ L ++ x :: w :: R' := fun hm ↦ by
      rcases mem_append.mp hm with h | h
      · exact absurd (hL_le_x y h) (not_le.mpr hxy)
      · rcases mem_cons.mp h with rfl | h2
        · omega
        · rcases mem_cons.mp h2 with rfl | h4
          · omega
          · exact hy_not_tail y h4 rfl
    have hy_rxw : egRowBump y (L ++ x :: w :: R') = (L ++ x :: y :: R', some w) :=
      (egRowBump_eq_some_iff y w _ _).mpr
        ⟨L ++ [x], R', by simp, fun u hu ↦ by
          rcases mem_append.mp hu with h | h
          · exact (hL_le_x u h).trans hxy.le
          · simp only [mem_singleton] at h; omega,
         hyz.trans (hbz_gt.trans hbzw), by simp [hy_not_wR]⟩
    refine ⟨?_, Or.inr ?_⟩
    · simp only [egBumpWord_cons, egBumpWord_nil]
      rw [hx_row, hz_rx, hy_rxz, hz_row, hx_rz, hy_rxw]
    · simp only [egBumpWord_cons, egBumpWord_nil]
      rw [hx_row, hz_rx, hy_rxz, hz_row, hx_rz, hy_rxw]
      simp only [Option.toList_some, append_nil]
      exact (IsCK3.knuth₂ hbz_gt hbzw).symm

private theorem egBumpWord_knuth₁_of_mem_left {n x y z bz : ℕ} {L' R : List ℕ}
    (hrow : (L' ++ z :: bz :: R).Pairwise (· < ·)) (hb : ∀ w ∈ L' ++ z :: bz :: R, w < n - 1)
    (hx : x < n - 1) (hxy : x < y) (hyz : y < z) (hbz_eq1 : bz = z + 1)
    (hred_x : (permCoxeterSystem n).IsReduced (toFinWord n ((L' ++ z :: bz :: R) ++ [x]))) :
    (egBumpWord [x, z, y] (L' ++ z :: bz :: R)).1 =
        (egBumpWord [z, x, y] (L' ++ z :: bz :: R)).1 ∧
      ((egBumpWord [x, z, y] (L' ++ z :: bz :: R)).2 =
          (egBumpWord [z, x, y] (L' ++ z :: bz :: R)).2 ∨
        IsCK3 (egBumpWord [x, z, y] (L' ++ z :: bz :: R)).2
          (egBumpWord [z, x, y] (L' ++ z :: bz :: R)).2) := by
  have hL'_lt : ∀ w ∈ L', w < z := fun w hw ↦
    (pairwise_append.mp hrow).2.2 w hw z mem_cons_self
  have hz_row : egRowBump z (L' ++ z :: bz :: R) = (L' ++ z :: bz :: R, some (z + 1)) :=
    (egRowBump_eq_some_iff z (z + 1) (L' ++ z :: bz :: R) (L' ++ z :: bz :: R)).mpr
      ⟨L' ++ [z], R, by simp [hbz_eq1], fun w hw ↦ by
        rcases mem_append.mp hw with h | h
        · exact (hL'_lt w h).le
        · simp only [mem_singleton] at h; subst h; rfl,
       Nat.lt_succ_self z, by simp⟩
  have hR_gt_bz : ∀ w ∈ R, bz < w := fun w hw ↦
    (pairwise_cons.mp (pairwise_cons.mp (pairwise_append.mp hrow).2.1).2).1 w hw
  by_cases hL'_le_x : ∀ w ∈ L', w ≤ x
  · have hx_row : egRowBump x (L' ++ z :: bz :: R) = (L' ++ x :: bz :: R, some z) :=
      (egRowBump_eq_some_iff x z (L' ++ z :: bz :: R) (L' ++ x :: bz :: R)).mpr
        ⟨L', bz :: R, rfl, hL'_le_x, hxy.trans hyz, by simp [show z ≠ x + 1 by omega]⟩
    have hz_not_Lx : z ∉ L' ++ x :: bz :: R := fun hm ↦ by
      rcases mem_append.mp hm with h | h
      · exact absurd (hL'_lt z h) (lt_irrefl z)
      · rcases mem_cons.mp h with rfl | h2
        · omega
        · rcases mem_cons.mp h2 with rfl | h4
          · omega
          · have := hR_gt_bz z h4; omega
    have hz_rx : egRowBump z (L' ++ x :: bz :: R) = (L' ++ x :: z :: R, some (z + 1)) :=
      (egRowBump_eq_some_iff z (z + 1) _ _).mpr
        ⟨L' ++ [x], R, by simp [hbz_eq1], fun u hu ↦ by
          rcases mem_append.mp hu with h | h
          · exact (hL'_lt u h).le
          · simp only [mem_singleton] at h; omega,
         Nat.lt_succ_self z, by simp [hz_not_Lx]⟩
    have hy_not_tail : ∀ a ∈ R, a ≠ y := fun a ha heq ↦ by
      have := hR_gt_bz a ha; omega
    have hy_not_Lxz : y ∉ L' ++ x :: z :: R := fun hm ↦ by
      rcases mem_append.mp hm with h | h
      · exact absurd (hL'_le_x y h) (not_le.mpr hxy)
      · rcases mem_cons.mp h with rfl | h2
        · omega
        · rcases mem_cons.mp h2 with rfl | h4
          · omega
          · exact hy_not_tail y h4 rfl
    have hy_rxz : egRowBump y (L' ++ x :: z :: R) = (L' ++ x :: y :: R, some z) :=
      (egRowBump_eq_some_iff y z _ _).mpr
        ⟨L' ++ [x], R, by simp, fun u hu ↦ by
          rcases mem_append.mp hu with h | h
          · exact (hL'_le_x u h).trans hxy.le
          · simp only [mem_singleton] at h; omega,
         hyz, by simp [hy_not_Lxz]⟩
    have hy_not_Lxw : y ∉ L' ++ x :: bz :: R := fun hm ↦ by
      rcases mem_append.mp hm with h | h
      · exact absurd (hL'_le_x y h) (not_le.mpr hxy)
      · rcases mem_cons.mp h with rfl | h2
        · omega
        · rcases mem_cons.mp h2 with rfl | h4
          · omega
          · exact hy_not_tail y h4 rfl
    have hy_rxw : egRowBump y (L' ++ x :: bz :: R) = (L' ++ x :: y :: R, some (z + 1)) :=
      (egRowBump_eq_some_iff y (z + 1) _ _).mpr
        ⟨L' ++ [x], R, by simp [hbz_eq1], fun u hu ↦ by
          rcases mem_append.mp hu with h | h
          · exact (hL'_le_x u h).trans hxy.le
          · simp only [mem_singleton] at h; omega,
         hyz.trans (Nat.lt_succ_self z), by simp [hy_not_Lxw]⟩
    refine ⟨?_, Or.inr ?_⟩
    · simp only [egBumpWord_cons, egBumpWord_nil]
      rw [hx_row, hz_rx, hy_rxz, hz_row, hx_row, hy_rxw]
    · simp only [egBumpWord_cons, egBumpWord_nil]
      rw [hx_row, hz_rx, hy_rxz, hz_row, hx_row, hy_rxw]
      simp only [Option.toList_some, append_nil]
      exact IsCK3.braid z
  · have hne_x_L' : (egRowBump x L').2 ≠ none := by
      rw [ne_eq, egRowBump_snd_eq_none_iff]; exact hL'_le_x
    obtain ⟨bx, hbx_L'⟩ := Option.ne_none_iff_exists'.mp hne_x_L'
    have hL'_x_lt_z : ∀ w ∈ (egRowBump x L').1, w < z := fun w hw ↦ by
      rcases mem_egRowBump_fst_subset hw with rfl | h
      · exact hxy.trans hyz
      · exact hL'_lt w h
    have hx_row : egRowBump x (L' ++ z :: bz :: R) =
        ((egRowBump x L').1 ++ z :: bz :: R, some bx) := by
      refine egRowBump_append_right_of_exists_lt_ck (Prod.ext rfl hbx_L') fun w hw ↦ ?_
      rcases mem_cons.mp hw with rfl | h1
      · exact hxy.trans hyz
      · rcases mem_cons.mp h1 with rfl | h2
        · omega
        · have := hR_gt_bz w h2; omega
    have hz_rx : egRowBump z ((egRowBump x L').1 ++ z :: bz :: R) =
        ((egRowBump x L').1 ++ z :: bz :: R, some (z + 1)) := by
      rw [egRowBump_append_left_of_forall_lt_ck hL'_x_lt_z]
      have hz_R : egRowBump z (z :: bz :: R) = (z :: bz :: R, some (z + 1)) :=
        (egRowBump_eq_some_iff z (z + 1) _ _).mpr
          ⟨[z], R, by simp [hbz_eq1],
            fun w hw ↦ by simp only [mem_singleton] at hw; subst hw; rfl,
            Nat.lt_succ_self z, by simp⟩
      rw [hz_R]
    have hpw_x : ((egRowBump x L').1 ++ z :: bz :: R).Pairwise (· < ·) := by
      have hp := pairwise_lt_egRowBump_of_isReduced hx hrow hb hred_x
      rwa [hx_row] at hp
    obtain ⟨by_, hby_eq, hby_le_z⟩ :=
      egRowBump_snd_le_of_mem hpw_x hyz (mem_append_right _ mem_cons_self)
    have hby_pair : egRowBump y ((egRowBump x L').1 ++ z :: bz :: R) =
        ((egRowBump y ((egRowBump x L').1 ++ z :: bz :: R)).1, some by_) :=
      Prod.ext rfl hby_eq
    have hbx_lt_by : bx < by_ := bx_lt_by_of_egRowBump_ck hrow hxy hx_row hby_eq
    refine ⟨?_, Or.inr ?_⟩
    · simp only [egBumpWord_cons, egBumpWord_nil]
      rw [hx_row, hz_rx, hz_row, hx_row, hby_pair]
    · simp only [egBumpWord_cons, egBumpWord_nil]
      rw [hx_row, hz_rx, hz_row, hx_row, hby_pair]
      simp only [Option.toList_some, append_nil]
      exact IsCK3.knuth₁ hbx_lt_by (hby_le_z.trans_lt (Nat.lt_succ_self z))

private theorem egBumpWord_knuth₁_of_not_mem_left {n x y z bz : ℕ} {L R : List ℕ}
    (hrow : (L ++ bz :: R).Pairwise (· < ·)) (hb : ∀ w ∈ L ++ bz :: R, w < n - 1)
    (hx : x < n - 1) (hxy : x < y) (hyz : y < z) (hbz_gt : z < bz)
    (hL_le : ∀ w ∈ L, w ≤ z) (hzL : z ∉ L) (hL_not_le_x : ¬ ∀ w ∈ L, w ≤ x)
    (hred_x : (permCoxeterSystem n).IsReduced (toFinWord n ((L ++ bz :: R) ++ [x]))) :
    (egBumpWord [x, z, y] (L ++ bz :: R)).1 = (egBumpWord [z, x, y] (L ++ bz :: R)).1 ∧
      ((egBumpWord [x, z, y] (L ++ bz :: R)).2 = (egBumpWord [z, x, y] (L ++ bz :: R)).2 ∨
        IsCK3 (egBumpWord [x, z, y] (L ++ bz :: R)).2
          (egBumpWord [z, x, y] (L ++ bz :: R)).2) := by
  have hL_lt : ∀ w ∈ L, w < z := fun w hw ↦
    lt_of_le_of_ne (hL_le w hw) (fun h ↦ hzL (h ▸ hw))
  have hL_pw : L.Pairwise (· < ·) := (pairwise_append.mp hrow).1
  have hne_x_L : (egRowBump x L).2 ≠ none := by
    rw [ne_eq, egRowBump_snd_eq_none_iff]; exact hL_not_le_x
  obtain ⟨bx, hbx_L⟩ := Option.ne_none_iff_exists'.mp hne_x_L
  have hbx_lt_z : bx < z := hL_lt bx (mem_of_egRowBump_snd_eq_some hbx_L)
  have hL_x_lt_z : ∀ w ∈ (egRowBump x L).1, w < z := fun w hw ↦ by
    rcases mem_egRowBump_fst_subset hw with rfl | h
    · exact hxy.trans hyz
    · exact hL_lt w h
  have hR_gt_z : ∀ w ∈ R, z < w := fun w hw ↦
    hbz_gt.trans ((pairwise_cons.mp (pairwise_append.mp hrow).2.1).1 w hw)
  have hz_not_row : z ∉ L ++ bz :: R := fun hm ↦ by
    rcases mem_append.mp hm with h | h
    · exact hzL h
    · rcases mem_cons.mp h with rfl | h2
      · exact absurd hbz_gt (lt_irrefl z)
      · exact absurd (hR_gt_z z h2) (lt_irrefl z)
  have hz_row : egRowBump z (L ++ bz :: R) = (L ++ z :: R, some bz) :=
    (egRowBump_eq_some_iff z bz (L ++ bz :: R) (L ++ z :: R)).mpr
      ⟨L, R, rfl, hL_le, hbz_gt, by simp [hz_not_row]⟩
  have hx_row : egRowBump x (L ++ bz :: R) = ((egRowBump x L).1 ++ bz :: R, some bx) := by
    refine egRowBump_append_right_of_exists_lt_ck (Prod.ext rfl hbx_L) fun w hw ↦ ?_
    rcases mem_cons.mp hw with rfl | h1
    · exact hxy.trans (hyz.trans hbz_gt)
    · exact hxy.trans (hyz.trans (hR_gt_z w h1))
  have hz_rx : egRowBump z ((egRowBump x L).1 ++ bz :: R) =
      ((egRowBump x L).1 ++ z :: R, some bz) := by
    rw [egRowBump_append_left_of_forall_lt_ck hL_x_lt_z]
    have hz_not_bzR : z ∉ bz :: R := fun hm ↦ by
      rcases mem_cons.mp hm with rfl | h2
      · omega
      · exact absurd (hR_gt_z z h2) (lt_irrefl z)
    have hz_R : egRowBump z (bz :: R) = (z :: R, some bz) :=
      (egRowBump_eq_some_iff z bz (bz :: R) (z :: R)).mpr
        ⟨[], R, rfl, by simp, hbz_gt, by simp [hz_not_bzR]⟩
    rw [hz_R]
  have hx_rz : egRowBump x (L ++ z :: R) = ((egRowBump x L).1 ++ z :: R, some bx) := by
    refine egRowBump_append_right_of_exists_lt_ck (Prod.ext rfl hbx_L) fun w hw ↦ ?_
    rcases mem_cons.mp hw with rfl | h1
    · exact hxy.trans hyz
    · exact hxy.trans (hyz.trans (hR_gt_z w h1))
  have hpw_rxz : ((egRowBump x L).1 ++ z :: R).Pairwise (· < ·) := by
    have hpw_x := pairwise_lt_egRowBump_of_isReduced hx hrow hb hred_x
    rw [hx_row] at hpw_x
    have hpw_split := pairwise_append.mp hpw_x
    have hpw_zR : (z :: R).Pairwise (· < ·) :=
      pairwise_cons.mpr ⟨hR_gt_z, (pairwise_cons.mp hpw_split.2.1).2⟩
    exact pairwise_append.mpr ⟨hpw_split.1, hpw_zR, fun a ha b hb' ↦ by
      have := hL_x_lt_z a ha
      rcases mem_cons.mp hb' with rfl | hbR
      · exact this
      · exact this.trans (hR_gt_z b hbR)⟩
  obtain ⟨by_, hby_eq, hby_le_z⟩ :=
    egRowBump_snd_le_of_mem hpw_rxz hyz (mem_append_right _ mem_cons_self)
  have hby_pair : egRowBump y ((egRowBump x L).1 ++ z :: R) =
      ((egRowBump y ((egRowBump x L).1 ++ z :: R)).1, some by_) :=
    Prod.ext rfl hby_eq
  have hbx_lt_by : bx < by_ := by
    by_cases hLx_le_y : ∀ w ∈ (egRowBump x L).1, w ≤ y
    · have hbump_z := (egRowBump_eq_some_iff y z ((egRowBump x L).1 ++ z :: R)
        (if z = y + 1 ∧ y ∈ (egRowBump x L).1 ++ z :: R then (egRowBump x L).1 ++ z :: R
          else (egRowBump x L).1 ++ y :: R)).mpr ⟨(egRowBump x L).1, R, rfl, hLx_le_y, hyz, rfl⟩
      have hsnd := congrArg Prod.snd hbump_z
      rw [hby_eq, Option.some.injEq] at hsnd
      exact hsnd ▸ hbx_lt_z
    · have hy_L_ne : (egRowBump y (egRowBump x L).1).2 ≠ none := by
        rw [ne_eq, egRowBump_snd_eq_none_iff]; exact hLx_le_y
      obtain ⟨by', hby'⟩ := Option.ne_none_iff_exists'.mp hy_L_ne
      have hboth := egRowBump_append_right_of_exists_lt_ck (Prod.ext rfl hby') fun w hw ↦ by
        rcases mem_cons.mp hw with rfl | hw'
        · exact hyz
        · exact hyz.trans (hR_gt_z w hw')
      rw [hby_pair] at hboth
      have heq_snd := congrArg Prod.snd hboth
      simp only [Option.some.injEq] at heq_snd
      rw [← heq_snd] at hby'
      exact bx_lt_by_of_egRowBump_ck hL_pw hxy (Prod.ext rfl hbx_L) hby'
  refine ⟨?_, Or.inr ?_⟩
  · simp only [egBumpWord_cons, egBumpWord_nil]
    rw [hx_row, hz_rx, hz_row, hx_rz, hby_pair]
  · simp only [egBumpWord_cons, egBumpWord_nil]
    rw [hx_row, hz_rx, hz_row, hx_rz, hby_pair]
    simp only [Option.toList_some, append_nil]
    exact IsCK3.knuth₁ hbx_lt_by (hby_le_z.trans_lt hbz_gt)

/-- Single-row preservation under the first Knuth move `[x, z, y] ↔ [z, x, y]` (`x < y < z`):
when `row ++ [x, z, y]` is reduced in `Equiv.Perm (Fin n)`, feeding `[x, z, y]` and `[z, x, y]`
through `row` produces the same updated row and bumped output lists that are either equal or
related by `IsCK3`. -/
theorem egBumpWord_knuth₁ {n x y z : ℕ} {row : List ℕ} (hrow : row.Pairwise (· < ·))
    (hb : ∀ w ∈ row, w < n - 1) (hz : z < n - 1) (hxy : x < y) (hyz : y < z)
    (hred : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [x, z, y]))) :
    (egBumpWord [x, z, y] row).1 = (egBumpWord [z, x, y] row).1 ∧
      ((egBumpWord [x, z, y] row).2 = (egBumpWord [z, x, y] row).2 ∨
        IsCK3 (egBumpWord [x, z, y] row).2 (egBumpWord [z, x, y] row).2) := by
  have hy : y < n - 1 := hyz.trans hz
  have hx : x < n - 1 := hxy.trans hy
  have hred_zxy : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [z, x, y])) :=
    isReduced_toFinWord_append_of_isCK3 hb (fun w hw ↦ by
      simp only [mem_cons, mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> assumption) (IsCK3.knuth₁ hxy hyz) hred
  have hred_z : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [z])) := by
    rw [show row ++ [z, x, y] = (row ++ [z]) ++ [x, y] by simp, toFinWord_append] at hred_zxy
    exact isReduced_take_prefix_ck hred_zxy
  by_cases hle_z : ∀ w ∈ row, w ≤ z
  · exact egBumpWord_knuth₁_of_forall_le hrow hb hxy hyz hred_z hle_z
  · push Not at hle_z
    obtain ⟨w_gt, hw_gt_mem, hzw⟩ := hle_z
    have hne_z_row : (egRowBump z row).2 ≠ none := by
      rw [ne_eq, egRowBump_snd_eq_none_iff]
      exact fun h ↦ absurd (h w_gt hw_gt_mem) (not_le.mpr hzw)
    obtain ⟨bz, hbz_eq⟩ := Option.ne_none_iff_exists'.mp hne_z_row
    have hbz_gt : z < bz := lt_of_egRowBump_snd_eq_some hbz_eq
    obtain ⟨L, R, hrow_L, hL_le, _, _⟩ :=
      (egRowBump_eq_some_iff z bz row (egRowBump z row).1).mp (Prod.ext rfl hbz_eq)
    subst hrow_L
    by_cases hL_le_x : ∀ w ∈ L, w ≤ x
    · exact egBumpWord_knuth₁_of_split_le hrow hxy hyz hbz_gt hL_le_x
    · have hred_x : (permCoxeterSystem n).IsReduced (toFinWord n ((L ++ bz :: R) ++ [x])) := by
        rw [show L ++ bz :: R ++ [x, z, y] = ((L ++ bz :: R) ++ [x]) ++ [z, y] by simp,
          toFinWord_append] at hred
        exact isReduced_take_prefix_ck hred
      by_cases hzL : z ∈ L
      · obtain ⟨L', suff_L, hL_eq⟩ := append_of_mem hzL
        have hsuff_nil : suff_L = [] := by
          cases suff_L with
          | nil => rfl
          | cons u us =>
            have hpw_z := pairwise_append.mp hrow
            have hpw_L := pairwise_append.mp (hL_eq ▸ hpw_z.1)
            have h1 := (pairwise_cons.mp hpw_L.2.1).1 u mem_cons_self
            have h2 := hL_le u (by rw [hL_eq]; simp)
            omega
        subst hsuff_nil
        have hbz_eq1 : bz = z + 1 := by
          by_contra hne_z1
          have hz1_not : z + 1 ∉ L ++ bz :: R := by
            intro hm
            rcases mem_append.mp hm with h | h
            · have := hL_le (z + 1) h; omega
            · rcases mem_cons.mp h with h' | h'
              · exact hne_z1 h'.symm
              · have hpw_z := pairwise_append.mp hrow
                have := (pairwise_cons.mp hpw_z.2.1).1 (z + 1) h'; omega
          exact not_mem_of_not_succ_mem_ck hrow hb hred_z hz1_not (by simp [hzL])
        subst hL_eq
        simp only [append_assoc, cons_append, nil_append] at hrow hb hred_x ⊢
        exact egBumpWord_knuth₁_of_mem_left hrow hb hx hxy hyz hbz_eq1
          (by simpa [append_assoc] using hred_x)
      · exact egBumpWord_knuth₁_of_not_mem_left hrow hb hx hxy hyz hbz_gt hL_le hzL hL_le_x hred_x

/-- Single-row preservation under any elementary three-letter Coxeter--Knuth move `IsCK3 t₁ t₂`:
if `row ++ t₁` is reduced in `Equiv.Perm (Fin n)`, feeding `t₁` and `t₂` through `row` produces
the same updated row and bumped output lists that are either equal or `IsCK3`-related. -/
theorem egBumpWord_isCK3 {n : ℕ} {row t₁ t₂ : List ℕ} (hrow : row.Pairwise (· < ·))
    (hb : ∀ w ∈ row, w < n - 1) (ht : ∀ w ∈ t₁, w < n - 1) (hck : IsCK3 t₁ t₂)
    (hred : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ t₁))) :
    (egBumpWord t₁ row).1 = (egBumpWord t₂ row).1 ∧
      ((egBumpWord t₁ row).2 = (egBumpWord t₂ row).2 ∨
        IsCK3 (egBumpWord t₁ row).2 (egBumpWord t₂ row).2) := by
  induction hck with
  | braid a =>
    exact egBumpWord_braid hrow hb (ht (a + 1) (by simp)) hred
  | knuth₁ hxy hyz =>
    exact egBumpWord_knuth₁ hrow hb (ht _ (by simp)) hxy hyz hred
  | knuth₂ hxy hyz =>
    exact egBumpWord_knuth₂ hrow hb (ht _ (by simp)) (ht _ (by simp)) (ht _ (by simp))
      hxy hyz hred
  | symm hck' ih =>
    rename_i u v
    have ht2 := isCK3_bound hck'.symm ht
    have hred2 := isReduced_toFinWord_append_of_isCK3 hb ht hck'.symm hred
    obtain ⟨h1, h2⟩ := ih ht2 hred2
    exact ⟨h1.symm, h2.elim (fun he ↦ Or.inl he.symm) (fun hc ↦ Or.inr hc.symm)⟩

end SingleRowKnuth

/-! ### Tableau Lifting and Word-Product Conservation -/

section TableauLifting

private theorem foldl_egRowInsert_nil_of_isCK3 {t₁ t₂ : List ℕ} (hck : IsCK3 t₁ t₂) :
    t₁.foldl (fun acc x ↦ egRowInsert x acc) [] =
      t₂.foldl (fun acc x ↦ egRowInsert x acc) [] := by
  have hnil : ∀ a b c : ℕ,
      [a, b, c].foldl (fun acc x ↦ egRowInsert x acc) [] = egRowInsert c (egRowInsert b [[a]]) :=
    fun a b c ↦ by simp [foldl_cons, egRowInsert_nil]
  induction hck with
  | braid a =>
    rw [hnil, hnil]
    have h1 : egRowBump (a + 1) [a] = ([a, a + 1], none) :=
      egRowBump_of_forall_le (a + 1) [a] (by simp)
    have h2 : egRowBump a [a, a + 1] = ([a, a + 1], some (a + 1)) :=
      (egRowBump_eq_some_iff a (a + 1) [a, a + 1] [a, a + 1]).mpr
        ⟨[a], [], by simp, by simp, Nat.lt_succ_self a, by simp⟩
    have h3 : egRowBump a [a + 1] = ([a], some (a + 1)) :=
      (egRowBump_eq_some_iff a (a + 1) [a + 1] [a]).mpr
        ⟨[], [], rfl, by simp, Nat.lt_succ_self a, by simp⟩
    rw [egRowInsert_cons_of_eq_none [] (congrArg Prod.snd h1), congrArg Prod.fst h1,
      egRowInsert_cons_of_eq_some [] (congrArg Prod.snd h2), congrArg Prod.fst h2,
      egRowInsert_cons_of_eq_some [] (congrArg Prod.snd h3), congrArg Prod.fst h3, egRowInsert_nil,
      egRowInsert_cons_of_eq_none [[a + 1]] (congrArg Prod.snd h1), congrArg Prod.fst h1]
  | knuth₁ hxy hyz =>
    rename_i x y z
    rw [hnil, hnil]
    have h1 : egRowBump z [x] = ([x, z], none) :=
      egRowBump_of_forall_le z [x] (fun w hw ↦ by
        simp only [mem_singleton] at hw; subst hw; omega)
    have hy_not_xz : y ∉ [x, z] := by simp; omega
    have h2 : egRowBump y [x, z] = ([x, y], some z) :=
      (egRowBump_eq_some_iff y z [x, z] [x, y]).mpr
        ⟨[x], [], by simp, fun w hw ↦ by
          simp only [mem_singleton] at hw; subst hw; exact hxy.le, hyz, by simp [hy_not_xz]⟩
    have h3 : egRowBump x [z] = ([x], some z) :=
      (egRowBump_eq_some_iff x z [z] [x]).mpr
        ⟨[], [], rfl, by simp, hxy.trans hyz, by simp [show z ≠ x + 1 by omega]⟩
    have h4 : egRowBump y [x] = ([x, y], none) :=
      egRowBump_of_forall_le y [x] (fun w hw ↦ by
        simp only [mem_singleton] at hw; subst hw; exact hxy.le)
    rw [egRowInsert_cons_of_eq_none [] (congrArg Prod.snd h1), congrArg Prod.fst h1,
      egRowInsert_cons_of_eq_some [] (congrArg Prod.snd h2), congrArg Prod.fst h2,
      egRowInsert_cons_of_eq_some [] (congrArg Prod.snd h3), congrArg Prod.fst h3, egRowInsert_nil,
      egRowInsert_cons_of_eq_none [[z]] (congrArg Prod.snd h4), congrArg Prod.fst h4]
  | knuth₂ hxy hyz =>
    rename_i x y z
    rw [hnil, hnil]
    have h1 : egRowBump x [y] = ([x], some y) :=
      (egRowBump_eq_some_iff x y [y] [x]).mpr
        ⟨[], [], rfl, by simp, hxy, by simp [show x ≠ y by omega]⟩
    have h2 : egRowBump z [x] = ([x, z], none) :=
      egRowBump_of_forall_le z [x] (fun w hw ↦ by
        simp only [mem_singleton] at hw; subst hw; omega)
    have h3 : egRowBump z [y] = ([y, z], none) :=
      egRowBump_of_forall_le z [y] (fun w hw ↦ by
        simp only [mem_singleton] at hw; subst hw; exact hyz.le)
    have hx_not_yz : x ∉ [y, z] := by simp; omega
    have h4 : egRowBump x [y, z] = ([x, z], some y) :=
      (egRowBump_eq_some_iff x y [y, z] [x, z]).mpr
        ⟨[], [z], rfl, by simp, hxy, by simp [hx_not_yz]⟩
    rw [egRowInsert_cons_of_eq_some [] (congrArg Prod.snd h1), congrArg Prod.fst h1,
      egRowInsert_nil,
      egRowInsert_cons_of_eq_none [[y]] (congrArg Prod.snd h2), congrArg Prod.fst h2,
      egRowInsert_cons_of_eq_none [] (congrArg Prod.snd h3), congrArg Prod.fst h3,
      egRowInsert_cons_of_eq_some [] (congrArg Prod.snd h4), congrArg Prod.fst h4,
      egRowInsert_nil]
  | symm _ ih => exact ih.symm

private theorem mem_egBumpWord_subset {ws row : List ℕ} {a : ℕ}
    (ha : a ∈ (egBumpWord ws row).2 ++ (egBumpWord ws row).1) : a ∈ row ∨ a ∈ ws := by
  induction ws generalizing row with
  | nil => simp only [egBumpWord_nil, nil_append] at ha; exact Or.inl ha
  | cons x xs ih =>
    simp only [egBumpWord_cons, append_assoc, mem_append] at ha
    rcases ha with hx_s | hrest
    · cases h2 : (egRowBump x row).2 with
      | none => rw [h2] at hx_s; simp at hx_s
      | some b =>
        rw [h2, Option.toList_some, mem_singleton] at hx_s
        subst hx_s
        exact Or.inl (mem_of_egRowBump_snd_eq_some h2)
    · rcases ih (by simpa [mem_append] using hrest) with hr' | hxs
      · rcases mem_egRowBump_fst_subset hr' with rfl | hr
        · exact Or.inr mem_cons_self
        · exact Or.inl hr
      · exact Or.inr (mem_cons_of_mem _ hxs)

/-- Feeding a word `ws` through a strictly increasing row `row` via `egBumpWord` preserves both
the Coxeter word product (with bumped letters placed before the updated row) and total length
whenever `row ++ ws` is reduced. -/
theorem wordProd_egBumpWord {n : ℕ} {row ws : List ℕ} (hrow : row.Pairwise (· < ·))
    (hb : ∀ w ∈ row, w < n - 1) (hws : ∀ w ∈ ws, w < n - 1)
    (hred : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ ws))) :
    (permCoxeterSystem n).wordProd (toFinWord n (row ++ ws)) =
      (permCoxeterSystem n).wordProd
        (toFinWord n ((egBumpWord ws row).2 ++ (egBumpWord ws row).1)) ∧
      (egBumpWord ws row).2.length + (egBumpWord ws row).1.length = row.length + ws.length := by
  induction ws generalizing row with
  | nil => simp
  | cons x ws ih =>
    have hx : x < n - 1 := hws x mem_cons_self
    have hws' : ∀ w ∈ ws, w < n - 1 := fun w hw ↦ hws w (mem_cons_of_mem _ hw)
    have hred_x : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [x])) := by
      rw [show row ++ x :: ws = (row ++ [x]) ++ ws by simp, toFinWord_append] at hred
      exact isReduced_take_prefix_ck hred
    have hpw_x := pairwise_lt_egRowBump_of_isReduced hx hrow hb hred_x
    have hb_x : ∀ w ∈ (egRowBump x row).1, w < n - 1 := fun w hw ↦ by
      rcases mem_egRowBump_fst_subset hw with rfl | h
      · exact hx
      · exact hb w h
    have hstep_wp : (permCoxeterSystem n).wordProd (toFinWord n (row ++ [x])) =
        (permCoxeterSystem n).wordProd
          (toFinWord n ((egRowBump x row).2.toList ++ (egRowBump x row).1)) := by
      cases hb_snd : (egRowBump x row).2 with
      | none =>
        rw [egRowBump_of_forall_le x row ((egRowBump_snd_eq_none_iff x row).mp hb_snd)]
        simp
      | some y =>
        rw [Option.toList_some, singleton_append]
        exact (wordProd_toFinWord_cons_egRowBump hx hrow hb hb_snd).symm
    have hstep_len := length_egRowBump x row
    -- Step: verify reducedness of `(egRowBump x row).1 ++ ws` by comparing word product and length.
    have hred_next : (permCoxeterSystem n).IsReduced (toFinWord n ((egRowBump x row).1 ++ ws)) := by
      have hred_mid : (permCoxeterSystem n).IsReduced
          (toFinWord n ((egRowBump x row).2.toList ++ (egRowBump x row).1 ++ ws)) := by
        refine isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred ?_ ?_
        · calc (permCoxeterSystem n).wordProd
                (toFinWord n ((egRowBump x row).2.toList ++ (egRowBump x row).1 ++ ws))
              = (permCoxeterSystem n).wordProd
                  (toFinWord n ((egRowBump x row).2.toList ++ (egRowBump x row).1)) *
                  (permCoxeterSystem n).wordProd (toFinWord n ws) := by
                rw [toFinWord_append, (permCoxeterSystem n).wordProd_append]
            _ = (permCoxeterSystem n).wordProd (toFinWord n (row ++ [x])) *
                  (permCoxeterSystem n).wordProd (toFinWord n ws) := by rw [← hstep_wp]
            _ = (permCoxeterSystem n).wordProd (toFinWord n (row ++ x :: ws)) := by
                rw [← (permCoxeterSystem n).wordProd_append, ← toFinWord_append]
                simp
        · have hb1 : ∀ w ∈ row ++ x :: ws, w < n - 1 := fun w hw ↦ by
            rcases mem_append.mp hw with h | h <;> [exact hb w h; exact hws w h]
          have hb2 : ∀ w ∈ (egRowBump x row).2.toList ++ (egRowBump x row).1 ++ ws, w < n - 1 := by
            intro w hw
            rcases mem_append.mp hw with h | h
            · rcases mem_append.mp h with h1 | h2
              · cases hb_s : (egRowBump x row).2 with
                | none => rw [hb_s] at h1; simp at h1
                | some y =>
                  rw [hb_s, Option.toList_some, mem_singleton] at h1
                  subst h1; exact hb _ (mem_of_egRowBump_snd_eq_some hb_s)
              · exact hb_x w h2
            · exact hws' w h
          rw [length_toFinWord hb1, length_toFinWord hb2]
          simp only [length_append, length_cons] at hstep_len ⊢
          omega
      rw [append_assoc, toFinWord_append] at hred_mid
      exact isReduced_drop_suffix_ck hred_mid
    obtain ⟨ih_wp, ih_len⟩ := ih hpw_x hb_x hws' hred_next
    simp only [egBumpWord_cons]
    constructor
    · calc (permCoxeterSystem n).wordProd (toFinWord n (row ++ x :: ws))
          = (permCoxeterSystem n).wordProd (toFinWord n (row ++ [x])) *
              (permCoxeterSystem n).wordProd (toFinWord n ws) := by
            rw [show row ++ x :: ws = (row ++ [x]) ++ ws by simp, toFinWord_append,
              (permCoxeterSystem n).wordProd_append]
        _ = (permCoxeterSystem n).wordProd (toFinWord n ((egRowBump x row).2.toList)) *
              ((permCoxeterSystem n).wordProd (toFinWord n (egRowBump x row).1) *
                (permCoxeterSystem n).wordProd (toFinWord n ws)) := by
            rw [hstep_wp, toFinWord_append, (permCoxeterSystem n).wordProd_append, mul_assoc]
        _ = (permCoxeterSystem n).wordProd (toFinWord n ((egRowBump x row).2.toList)) *
              (permCoxeterSystem n).wordProd
                (toFinWord n ((egBumpWord ws (egRowBump x row).1).2 ++
                  (egBumpWord ws (egRowBump x row).1).1)) := by
            rw [← (permCoxeterSystem n).wordProd_append, ← toFinWord_append, ih_wp]
        _ = (permCoxeterSystem n).wordProd
              (toFinWord n ((egRowBump x row).2.toList ++ (egBumpWord ws (egRowBump x row).1).2 ++
                (egBumpWord ws (egRowBump x row).1).1)) := by
            rw [append_assoc, ← (permCoxeterSystem n).wordProd_append, ← toFinWord_append]
    · simp only [length_append, length_cons] at ih_len hstep_len ⊢
      omega

/-- Full-tableau preservation under any elementary three-letter Coxeter--Knuth move `IsCK3 t₁ t₂`:
if `T` is a strictly increasing tableau whose reading word followed by `t₁` is reduced, then
inserting `t₁` and `t₂` into `T` yield identical tableaux. -/
theorem foldl_egRowInsert_eq_of_isCK3 {n : ℕ} {T : List (List ℕ)} {t₁ t₂ : List ℕ}
    (hT : T.IsEGTableauRows) (hTb : ∀ a ∈ T.flatten, a < n - 1)
    (ht₁ : ∀ a ∈ t₁, a < n - 1) (hck : IsCK3 t₁ t₂)
    (hred : (permCoxeterSystem n).IsReduced (egFinRowWord n T ++ toFinWord n t₁)) :
    t₁.foldl (fun acc x ↦ egRowInsert x acc) T =
      t₂.foldl (fun acc x ↦ egRowInsert x acc) T := by
  induction T generalizing t₁ t₂ with
  | nil => exact foldl_egRowInsert_nil_of_isCK3 hck
  | cons row rows ih =>
    obtain ⟨_, hpw, _, hrows⟩ := isEGTableauRows_cons.mp hT
    have hrow_b : ∀ a ∈ row, a < n - 1 := fun a ha ↦
      hTb a (mem_flatten_of_mem mem_cons_self ha)
    have hrows_b : ∀ a ∈ rows.flatten, a < n - 1 := fun a ha ↦
      hTb a (by simp [ha])
    have hred_row : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ t₁)) := by
      rw [egFinRowWord_cons, append_assoc, ← toFinWord_append] at hred
      exact isReduced_drop_suffix_ck hred
    obtain ⟨hfst, hsnd⟩ := egBumpWord_isCK3 hpw hrow_b ht₁ hck hred_row
    rw [foldl_egRowInsert_cons, foldl_egRowInsert_cons, hfst]
    congr 1
    rcases hsnd with heq_out | hck_out
    · rw [heq_out]
    · obtain ⟨hwp_bump, hlen_bump⟩ := wordProd_egBumpWord hpw hrow_b ht₁ hred_row
      have hb_out : ∀ a ∈ (egBumpWord t₁ row).2 ++ (egBumpWord t₁ row).1, a < n - 1 :=
        fun a ha ↦ (mem_egBumpWord_subset ha).elim (hrow_b a) (ht₁ a)
      -- Step: transfer reducedness to `egFinRowWord n rows ++ toFinWord n (egBumpWord t₁ row).2`.
      have hred_rows : (permCoxeterSystem n).IsReduced
          (egFinRowWord n rows ++ toFinWord n (egBumpWord t₁ row).2) := by
        have hred_split : (permCoxeterSystem n).IsReduced
            ((egFinRowWord n rows ++ toFinWord n (egBumpWord t₁ row).2) ++
              toFinWord n (egBumpWord t₁ row).1) := by
          refine isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred ?_ ?_
          · calc (permCoxeterSystem n).wordProd
                  ((egFinRowWord n rows ++ toFinWord n (egBumpWord t₁ row).2) ++
                    toFinWord n (egBumpWord t₁ row).1)
                = (permCoxeterSystem n).wordProd (egFinRowWord n rows) *
                    (permCoxeterSystem n).wordProd
                      (toFinWord n ((egBumpWord t₁ row).2 ++ (egBumpWord t₁ row).1)) := by
                  rw [append_assoc, (permCoxeterSystem n).wordProd_append, toFinWord_append]
              _ = (permCoxeterSystem n).wordProd (egFinRowWord n rows) *
                    (permCoxeterSystem n).wordProd (toFinWord n (row ++ t₁)) := by
                  rw [← hwp_bump]
              _ = (permCoxeterSystem n).wordProd
                    (egFinRowWord n (row :: rows) ++ toFinWord n t₁) := by
                  rw [egFinRowWord_cons, append_assoc, ← toFinWord_append,
                    (permCoxeterSystem n).wordProd_append]
          · have hb_2 : ∀ a ∈ (egBumpWord t₁ row).2, a < n - 1 := fun a ha ↦
              hb_out a (mem_append_left _ ha)
            have hb_1 : ∀ a ∈ (egBumpWord t₁ row).1, a < n - 1 := fun a ha ↦
              hb_out a (mem_append_right _ ha)
            rw [egFinRowWord_cons, length_append, length_append, length_append, length_append,
              length_toFinWord hrow_b, length_toFinWord ht₁, length_toFinWord hb_2,
              length_toFinWord hb_1]
            omega
        exact isReduced_take_prefix_ck hred_split
      exact ih hrows hrows_b (fun a ha ↦ hb_out a (mem_append_left _ ha)) hck_out hred_rows

/-- Insertion tableau of a concatenated natural-number word `w₁ ++ w₂` equals folding `w₂`
through `egRowInsert` starting from `(egInsertList w₁).1`. -/
theorem egInsertList_append (w₁ w₂ : List ℕ) :
    (egInsertList (w₁ ++ w₂)).1 =
      w₂.foldl (fun acc x ↦ egRowInsert x acc) (egInsertList w₁).1 := by
  induction w₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton w₂ x ih =>
    rw [← append_assoc, egInsertList_append_singleton, ih, foldl_append, foldl_cons, foldl_nil]

end TableauLifting

/-! ### Full Word Coxeter--Knuth Invariance -/

section CoxeterKnuthInvariance

/-- A single Coxeter--Knuth step preserves the Coxeter product in `Equiv.Perm (Fin n)` and word
length. -/
theorem isCoxeterKnuthStep_wordProd_and_length {n : ℕ} {ω₁ ω₂ : List (Fin (n - 1))}
    (hstep : IsCoxeterKnuthStep n ω₁ ω₂) :
    (permCoxeterSystem n).wordProd ω₁ = (permCoxeterSystem n).wordProd ω₂ ∧
      ω₁.length = ω₂.length := by
  induction hstep with
  | braid u v a ha =>
    have ha0 : a < n - 1 := by omega
    have hck : IsCK3 [a, a + 1, a] [a + 1, a, a + 1] := IsCK3.braid a
    have ht1 : ∀ w ∈ ([a, a + 1, a] : List ℕ), w < n - 1 := by simp; omega
    have hmid : (permCoxeterSystem n).wordProd [⟨a, ha0⟩, ⟨a + 1, ha⟩, ⟨a, ha0⟩] =
        (permCoxeterSystem n).wordProd [⟨a + 1, ha⟩, ⟨a, ha0⟩, ⟨a + 1, ha⟩] := by
      simpa [toFinWord_cons_of_lt ha0, toFinWord_cons_of_lt ha, toFinWord_nil] using
        isCK3_wordProd_eq hck ht1
    refine ⟨?_, by simp⟩
    rw [(permCoxeterSystem n).wordProd_append, (permCoxeterSystem n).wordProd_append,
      (permCoxeterSystem n).wordProd_append, (permCoxeterSystem n).wordProd_append, hmid]
  | knuth₁ u v x y z hxy hyz =>
    have hck : IsCK3 [x.1, z.1, y.1] [z.1, x.1, y.1] := IsCK3.knuth₁ hxy hyz
    have ht1 : ∀ w ∈ ([x.1, z.1, y.1] : List ℕ), w < n - 1 := by
      intro w hw
      simp only [mem_cons, mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact x.isLt
      · exact z.isLt
      · exact y.isLt
    have hmid : (permCoxeterSystem n).wordProd [x, z, y] =
        (permCoxeterSystem n).wordProd [z, x, y] := by
      simpa [toFinWord_cons_of_lt x.isLt, toFinWord_cons_of_lt y.isLt,
        toFinWord_cons_of_lt z.isLt, toFinWord_nil] using isCK3_wordProd_eq hck ht1
    refine ⟨?_, by simp⟩
    rw [(permCoxeterSystem n).wordProd_append, (permCoxeterSystem n).wordProd_append,
      (permCoxeterSystem n).wordProd_append, (permCoxeterSystem n).wordProd_append, hmid]
  | knuth₂ u v x y z hxy hyz =>
    have hck : IsCK3 [y.1, x.1, z.1] [y.1, z.1, x.1] := IsCK3.knuth₂ hxy hyz
    have ht1 : ∀ w ∈ ([y.1, x.1, z.1] : List ℕ), w < n - 1 := by
      intro w hw
      simp only [mem_cons, mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact y.isLt
      · exact x.isLt
      · exact z.isLt
    have hmid : (permCoxeterSystem n).wordProd [y, x, z] =
        (permCoxeterSystem n).wordProd [y, z, x] := by
      simpa [toFinWord_cons_of_lt x.isLt, toFinWord_cons_of_lt y.isLt,
        toFinWord_cons_of_lt z.isLt, toFinWord_nil] using isCK3_wordProd_eq hck ht1
    refine ⟨?_, by simp⟩
    rw [(permCoxeterSystem n).wordProd_append, (permCoxeterSystem n).wordProd_append,
      (permCoxeterSystem n).wordProd_append, (permCoxeterSystem n).wordProd_append, hmid]
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩

/-- Coxeter--Knuth equivalence preserves the Coxeter product in `Equiv.Perm (Fin n)` and word
length. -/
theorem isCoxeterKnuth_wordProd_and_length {n : ℕ} {ω₁ ω₂ : List (Fin (n - 1))}
    (hck : IsCoxeterKnuth n ω₁ ω₂) :
    (permCoxeterSystem n).wordProd ω₁ = (permCoxeterSystem n).wordProd ω₂ ∧
      ω₁.length = ω₂.length := by
  rw [isCoxeterKnuth_def] at hck
  induction hck with
  | rel _ _ h => exact isCoxeterKnuthStep_wordProd_and_length h
  | refl _ => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩

/-- Coxeter--Knuth equivalent words are reduced simultaneously. -/
theorem isReduced_iff_of_isCoxeterKnuth {n : ℕ} {ω₁ ω₂ : List (Fin (n - 1))}
    (hck : IsCoxeterKnuth n ω₁ ω₂) :
    (permCoxeterSystem n).IsReduced ω₁ ↔ (permCoxeterSystem n).IsReduced ω₂ := by
  obtain ⟨hwp, hlen⟩ := isCoxeterKnuth_wordProd_and_length hck
  exact ⟨fun h ↦ isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) h hwp.symm hlen.symm,
    fun h ↦ isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) h hwp hlen⟩

private theorem egInsert_fst_eq_of_isCK3_ctx {n : ℕ} {u t₁ t₂ v : List (Fin (n - 1))}
    (hck : IsCK3 (t₁.map Fin.val) (t₂.map Fin.val))
    (hred : (permCoxeterSystem n).IsReduced (u ++ t₁ ++ v)) :
    (egInsert (u ++ t₁ ++ v)).1 = (egInsert (u ++ t₂ ++ v)).1 := by
  change (egInsertList ((u ++ t₁ ++ v).map Fin.val)).1 =
    (egInsertList ((u ++ t₂ ++ v).map Fin.val)).1
  simp only [List.map_append, egInsertList_append]
  have hred_u : (permCoxeterSystem n).IsReduced u := by
    rw [append_assoc] at hred; exact isReduced_take_prefix_ck hred
  have hred_ut1 : (permCoxeterSystem n).IsReduced (u ++ t₁) := isReduced_take_prefix_ck hred
  have hT := isEGTableauRows_egInsert_fst hred_u
  have hTb := lt_sub_one_egInsert_fst u
  have ht1 : ∀ w ∈ t₁.map Fin.val, w < n - 1 := fun w hw ↦ by
    obtain ⟨a, _, rfl⟩ := mem_map.mp hw; exact a.isLt
  have hT_red : (permCoxeterSystem n).IsReduced
      (egFinRowWord n (egInsert u).1 ++ toFinWord n (t₁.map Fin.val)) := by
    rw [toFinWord_map_val]
    refine isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred_ut1 ?_ ?_
    · rw [(permCoxeterSystem n).wordProd_append, (permCoxeterSystem n).wordProd_append,
        wordProd_egFinRowWord_egInsert_fst hred_u]
    · rw [length_append, length_append,
        ← (isReduced_egFinRowWord_egInsert_fst hred_u).eq,
        wordProd_egFinRowWord_egInsert_fst hred_u, hred_u.eq]
  have hmid := foldl_egRowInsert_eq_of_isCK3 hT hTb ht1 hck hT_red
  exact congrArg (fun T ↦ (v.map Fin.val).foldl (fun acc x ↦ egRowInsert x acc) T) hmid

private theorem egInsert_fst_eq_of_isCoxeterKnuthStep_aux {n : ℕ} {ω₁ ω₂ : List (Fin (n - 1))}
    (hstep : IsCoxeterKnuthStep n ω₁ ω₂) (hred : (permCoxeterSystem n).IsReduced ω₁) :
    (egInsert ω₁).1 = (egInsert ω₂).1 := by
  induction hstep with
  | braid u v a ha =>
    exact egInsert_fst_eq_of_isCK3_ctx (IsCK3.braid a) hred
  | knuth₁ u v x y z hxy hyz =>
    exact egInsert_fst_eq_of_isCK3_ctx (IsCK3.knuth₁ hxy hyz) hred
  | knuth₂ u v x y z hxy hyz =>
    exact egInsert_fst_eq_of_isCK3_ctx (IsCK3.knuth₂ hxy hyz) hred
  | symm hstep' ih =>
    rename_i a b
    obtain ⟨hwp', hlen'⟩ := isCoxeterKnuthStep_wordProd_and_length hstep'
    have hred2 : (permCoxeterSystem n).IsReduced a :=
      isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred hwp' hlen'
    exact (ih hred2).symm

/-- A single Coxeter--Knuth step preserves reducedness, Coxeter product, and the Edelman--Greene
insertion tableau. -/
theorem egInsert_fst_eq_of_isCoxeterKnuthStep {n : ℕ} {ω₁ ω₂ : List (Fin (n - 1))}
    (hred : (permCoxeterSystem n).IsReduced ω₁) (hstep : IsCoxeterKnuthStep n ω₁ ω₂) :
    (permCoxeterSystem n).IsReduced ω₂ ∧
      (permCoxeterSystem n).wordProd ω₁ = (permCoxeterSystem n).wordProd ω₂ ∧
      (egInsert ω₁).1 = (egInsert ω₂).1 := by
  obtain ⟨hwp, hlen⟩ := isCoxeterKnuthStep_wordProd_and_length hstep
  exact ⟨isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred hwp.symm hlen.symm,
    hwp, egInsert_fst_eq_of_isCoxeterKnuthStep_aux hstep hred⟩

/-- **Coxeter--Knuth invariance of Edelman--Greene insertion**: if `ω₁` is reduced and
`IsCoxeterKnuth n ω₁ ω₂`, then `ω₂` is reduced with the same Coxeter product and identical
insertion tableau `(egInsert ω₁).1 = (egInsert ω₂).1`. -/
theorem egInsert_fst_eq_of_isCoxeterKnuth {n : ℕ} {ω₁ ω₂ : List (Fin (n - 1))}
    (hred : (permCoxeterSystem n).IsReduced ω₁) (hck : IsCoxeterKnuth n ω₁ ω₂) :
    (permCoxeterSystem n).IsReduced ω₂ ∧
      (permCoxeterSystem n).wordProd ω₁ = (permCoxeterSystem n).wordProd ω₂ ∧
      (egInsert ω₁).1 = (egInsert ω₂).1 := by
  rw [isCoxeterKnuth_def] at hck
  induction hck with
  | rel _ _ hab => exact egInsert_fst_eq_of_isCoxeterKnuthStep hred hab
  | refl _ => exact ⟨hred, rfl, rfl⟩
  | symm a b hck' ih =>
    obtain ⟨hwp, hlen⟩ := isCoxeterKnuth_wordProd_and_length hck'
    have hred_a : (permCoxeterSystem n).IsReduced a :=
      isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred hwp hlen
    obtain ⟨_, hwp_ab, hins_ab⟩ := ih hred_a
    exact ⟨hred_a, hwp_ab.symm, hins_ab.symm⟩
  | trans _ _ _ _ _ ih1 ih2 =>
    obtain ⟨hred_b, hwp_ab, hins_ab⟩ := ih1 hred
    obtain ⟨hred_c, hwp_bc, hins_bc⟩ := ih2 hred_b
    exact ⟨hred_c, hwp_ab.trans hwp_bc, hins_ab.trans hins_bc⟩

/-- Coxeter--Knuth equivalent reduced words produce equal bundled Edelman--Greene insertion
tableaux `egInsertTableau`. -/
theorem egInsertTableau_eq_of_isCoxeterKnuth {n : ℕ} {ω₁ ω₂ : List (Fin (n - 1))}
    (hred : (permCoxeterSystem n).IsReduced ω₁) (hck : IsCoxeterKnuth n ω₁ ω₂) :
    egInsertTableau ω₁ hred =
      egInsertTableau ω₂ (egInsert_fst_eq_of_isCoxeterKnuth hred hck).1 := by
  ext1
  simp only [rows_egInsertTableau, (egInsert_fst_eq_of_isCoxeterKnuth hred hck).2.2]

end CoxeterKnuthInvariance

-- Sanity check verifying `egInsertTableau_eq_of_isCoxeterKnuth` on the braid move in `Fin 3`.
example :
    let hred := egInsert_revPerm_words_three.1
    let hck : IsCoxeterKnuth 3 [0, 1, 0] [1, 0, 1] :=
      Relation.EqvGen.rel _ _ (IsCoxeterKnuthStep.braid [] [] 0 (by omega))
    egInsertTableau [0, 1, 0] hred =
      egInsertTableau [1, 0, 1] (egInsert_fst_eq_of_isCoxeterKnuth hred hck).1 := by
  intro hred hck
  exact egInsertTableau_eq_of_isCoxeterKnuth hred hck

end PaperLib.EdelmanGreene
