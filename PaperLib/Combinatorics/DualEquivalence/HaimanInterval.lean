/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DualEquivalence.Haiman
public import TauCeti.Combinatorics.Young.RSK
import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.Young.Schensted.Bumping
import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# RSK–Knuth Compatibility and Full Interval Minimality for Dual Equivalence

Building on Haiman's elementary dual equivalence involutions `permDualEquiv` and `sytDualEquiv`
(`PaperLib.Combinatorics.DualEquivalence.Haiman`) and `TauCeti`'s Robinson--Schensted
correspondence (`TauCeti.rsk` and `TauCeti.robinsonSchensted`), this module establishes the
compatibility of elementary Knuth transformations with Robinson--Schensted insertion and deduces
full interval minimality for Haiman's dual equivalence on both permutations and standard Young
tableaux.

For a permutation `w : Equiv.Perm (Fin n)` and a color `k` with `1 ≤ k` and `k + 1 < n`, applying
`permDualEquiv k` to `w` performs an elementary Knuth move at positions `(k - 1, k, k + 1)` of
the inverse permutation `w.symm`. Under `TauCeti.rsk n`, this leaves the shape and insertion
tableau invariant while transforming the recording tableau by `sytDualEquiv k`. Combined with
straight-shape top-color minimality (`sytDualEquiv_top_minimal`), this characterizes the dual
equivalence classes on `Equiv.Perm (Fin n)` as fibers of the insertion tableau and yields
top-color minimality on permutations. Finally, standardizing the contiguous index window
`[h - 1, …, i + 1]` of `w.symm` reduces arbitrary color intervals `{h, …, i}` to the top-color
case, proving full interval minimality on both `Equiv.Perm (Fin n)` and
`TauCeti.StandardYoungTableau μ`.

## Main declarations

* `DualEquivalence.rsk_permDualEquiv_symm`: applying `permDualEquiv k` to `w` leaves the shape
  and insertion tableau of `TauCeti.rsk n w.symm` invariant and transforms its recording tableau
  by `sytDualEquiv k`.
* `DualEquivalence.robinsonSchensted_fst_permDualEquiv_symm`: elementary Knuth moves leave the
  word-level insertion tableau `(TauCeti.robinsonSchensted (List.ofFn w.symm)).1` invariant.
* `DualEquivalence.rsk_permDualWord_symm`,
  `DualEquivalence.robinsonSchensted_fst_permDualWord_symm`: iterated RSK compatibility for
  `permDualWord`.
* `DualEquivalence.exists_permDualWord_eq_iff_robinsonSchensted_fst_eq`: two permutations are
  connected by elementary dual equivalence involutions if and only if their inverses have the
  same Robinson--Schensted insertion tableau.
* `DualEquivalence.permDualEquiv_top_minimal`: permutations with the same inverse insertion
  tableau are connected using the top color `n - 2` at most once.
* `DualEquivalence.permDualEquiv_interval_minimal`: full interval minimality for `permDualWord`
  on any color interval `{h, …, i}`.
* `DualEquivalence.sytDualEquiv_interval_minimal`: full interval minimality for `sytDualWord` on
  any straight-shape standard Young tableau and color interval `{h, …, i}`.
* `DualEquivalence.permDualEquiv_interval_minimal_witness`,
  `DualEquivalence.sytDualEquiv_interval_minimal_witness`: concrete witnesses for `h = 2, i = 3`
  on `Equiv.Perm (Fin 5)` and shape `(3, 2)` where one occurrence of the top color `3` is both
  necessary and achieved.
-/

public section

namespace DualEquivalence

open TauCeti

/-! ### Elementary Knuth moves on Schensted row insertion -/

section KnuthInsertion

private theorem rowBump_knuth_yxz {α : Type*} [LinearOrder α] {x y z : α}
    (hxy : x < y) (hyz : y ≤ z) (row : List α) (hrow : row.SortedLE) :
    (rowBump z (rowBump x (rowBump y row).1).1).1 =
        (rowBump x (rowBump z (rowBump y row).1).1).1 ∧
      ((∃ u, (rowBump y row).2 = none ∧ (rowBump x (rowBump y row).1).2 = some u ∧
          (rowBump z (rowBump x (rowBump y row).1).1).2 = none ∧
          (rowBump z (rowBump y row).1).2 = none ∧
          (rowBump x (rowBump z (rowBump y row).1).1).2 = some u) ∨
       (∃ u v, (rowBump y row).2 = some v ∧ (rowBump x (rowBump y row).1).2 = some u ∧
          (rowBump z (rowBump x (rowBump y row).1).1).2 = none ∧
          (rowBump z (rowBump y row).1).2 = none ∧
          (rowBump x (rowBump z (rowBump y row).1).1).2 = some u) ∨
       (∃ u v w, (rowBump y row).2 = some v ∧ (rowBump x (rowBump y row).1).2 = some u ∧
          (rowBump z (rowBump x (rowBump y row).1).1).2 = some w ∧
          (rowBump z (rowBump y row).1).2 = some w ∧
          (rowBump x (rowBump z (rowBump y row).1).1).2 = some u ∧ u < v ∧ v ≤ w)) := by
  induction row with
  | nil =>
    have hxz : x < z := hxy.trans_le hyz
    simp [rowBump_nil, rowBump_cons_of_lt [] hxy, rowBump_cons_of_le [] hxz.le,
      rowBump_cons_of_le [] hyz, rowBump_cons_of_lt [z] hxy]
  | cons a row ih =>
    have hrow' : row.SortedLE := (List.sortedLE_cons.mp hrow).2
    have hxz : x < z := hxy.trans_le hyz
    rcases lt_or_ge y a with hya | hay
    · rcases lt_or_ge z a with hza | haz
      · simp only [rowBump_cons_of_lt row hya, rowBump_cons_of_lt row hxy,
          rowBump_cons_of_le row hxz.le, rowBump_cons_of_le row hyz]
        cases hbz : (rowBump z row).2 with
        | none =>
          have hle := (rowBump_snd_eq_none_iff z row).mp hbz
          simp [rowBump_of_forall_le z row hle, rowBump_cons_of_lt _ hxy]
        | some w =>
          have hwr : w ∈ row := mem_of_rowBump_snd_eq_some hbz
          have haw : a ≤ w := (List.sortedLE_cons.mp hrow).1 w hwr
          simp [rowBump_cons_of_lt _ hxy, hya, haw]
      · cases hbz : (rowBump z row).2 with
        | none =>
          have hle := (rowBump_snd_eq_none_iff z row).mp hbz
          simp [rowBump_cons_of_lt row hya, rowBump_cons_of_lt row hxy,
            rowBump_cons_of_le _ hxz.le, rowBump_of_forall_le z row hle,
            rowBump_cons_of_le row hyz, rowBump_cons_of_lt _ hxy]
        | some w =>
          have hw_gt : z < w := lt_of_rowBump_snd_eq_some hbz
          simp [rowBump_cons_of_lt row hya, rowBump_cons_of_lt row hxy,
            rowBump_cons_of_le _ hxz.le, rowBump_cons_of_le row hyz,
            rowBump_cons_of_lt _ hxy, hbz, hya, (haz.trans_lt hw_gt).le]
    · rcases lt_or_ge x a with hxa | hax
      · have haz : a ≤ z := hay.trans hyz
        cases hby : (rowBump y row).2 with
        | none =>
          have hle := (rowBump_snd_eq_none_iff y row).mp hby
          have hle_z : ∀ t ∈ row ++ [y], t ≤ z := fun t ht => by
            rcases List.mem_append.mp ht with ht | ht
            · exact (hle t ht).trans hyz
            · simp only [List.mem_singleton] at ht; exact ht ▸ hyz
          simp [rowBump_cons_of_le row hay, rowBump_of_forall_le y row hle,
            rowBump_cons_of_lt _ hxa, rowBump_cons_of_le _ hxz.le,
            rowBump_of_forall_le z (row ++ [y]) hle_z, rowBump_cons_of_le _ haz]
        | some v =>
          have hv_gt : y < v := lt_of_rowBump_snd_eq_some hby
          cases hbz : (rowBump z (rowBump y row).1).2 with
          | none =>
            have hle_z := (rowBump_snd_eq_none_iff z (rowBump y row).1).mp hbz
            simp [rowBump_cons_of_le row hay, rowBump_cons_of_lt _ hxa,
              rowBump_cons_of_le _ hxz.le, rowBump_of_forall_le z _ hle_z,
              rowBump_cons_of_le _ haz, hby]
          | some w =>
            have hvw : v ≤ w := rowBump_bumped_le_of_le hrow' hyz hby hbz
            simp [rowBump_cons_of_le row hay, rowBump_cons_of_lt _ hxa,
              rowBump_cons_of_le _ hxz.le, rowBump_cons_of_le _ haz, hby, hbz,
              hay.trans_lt hv_gt, hvw]
      · have haz : a ≤ z := hax.trans hxz.le
        obtain ⟨heq, hcases⟩ := ih hrow'
        simp only [rowBump_cons_of_le _ hay, rowBump_cons_of_le _ hax, rowBump_cons_of_le _ haz]
        exact ⟨congrArg (a :: ·) heq, hcases⟩

private theorem rowInsert_knuth_yxz {α : Type*} [LinearOrder α] {x y z : α}
    (hxy : x < y) (hyz : y ≤ z) {rows : List (List α)} (hrows : rows.IsTableauRows) :
    rowInsert z (rowInsert x (rowInsert y rows)) =
        rowInsert x (rowInsert z (rowInsert y rows)) ∧
      rowInsertIndex z (rowInsert x (rowInsert y rows)) =
        rowInsertIndex z (rowInsert y rows) ∧
      rowInsertIndex x (rowInsert y rows) =
        rowInsertIndex x (rowInsert z (rowInsert y rows)) := by
  induction rows generalizing x y z with
  | nil =>
    have hxz : x < z := hxy.trans_le hyz
    have hb1 : (rowBump x [y]).2 = some y := by rw [rowBump_cons_of_lt [] hxy]
    have hb1_1 : (rowBump x [y]).1 = [x] := by rw [rowBump_cons_of_lt [] hxy]
    have hb2 : (rowBump z [x]).2 = none := by rw [rowBump_cons_of_le [] hxz.le, rowBump_nil]
    have hb2_1 : (rowBump z [x]).1 = [x, z] := by rw [rowBump_cons_of_le [] hxz.le, rowBump_nil]
    have hc1 : (rowBump z [y]).2 = none := by rw [rowBump_cons_of_le [] hyz, rowBump_nil]
    have hc1_1 : (rowBump z [y]).1 = [y, z] := by rw [rowBump_cons_of_le [] hyz, rowBump_nil]
    have hc2 : (rowBump x [y, z]).2 = some y := by rw [rowBump_cons_of_lt [z] hxy]
    have hc2_1 : (rowBump x [y, z]).1 = [x, z] := by rw [rowBump_cons_of_lt [z] hxy]
    rw [rowInsert_nil, rowInsert_cons_of_eq_some [] hb1, rowInsertIndex_cons_of_eq_some [] hb1,
      hb1_1, rowInsert_nil, rowInsertIndex_nil, rowInsert_cons_of_eq_none _ hb2,
      rowInsertIndex_cons_of_eq_none _ hb2, hb2_1,
      rowInsert_cons_of_eq_none [] hc1, rowInsertIndex_cons_of_eq_none [] hc1, hc1_1,
      rowInsert_cons_of_eq_some [] hc2, rowInsertIndex_cons_of_eq_some [] hc2, hc2_1,
      rowInsert_nil, rowInsertIndex_nil]
    exact ⟨rfl, rfl, rfl⟩
  | cons row rows ih =>
    obtain ⟨_, hs, _, htail⟩ := List.isTableauRows_cons.mp hrows
    obtain ⟨h1, hcases⟩ := rowBump_knuth_yxz hxy hyz row hs
    rcases hcases with ⟨u, hb1, hb2, hb3, hc2, hc3⟩ |
      ⟨u, v, hb1, hb2, hb3, hc2, hc3⟩ |
      ⟨u, v, w, hb1, hb2, hb3, hc2, hc3, huv, hvw⟩
    · rw [rowInsert_cons_of_eq_none _ hb1,
        rowInsert_cons_of_eq_some _ hb2, rowInsertIndex_cons_of_eq_some _ hb2,
        rowInsert_cons_of_eq_none _ hb3, rowInsertIndex_cons_of_eq_none _ hb3,
        rowInsert_cons_of_eq_none _ hc2, rowInsertIndex_cons_of_eq_none _ hc2,
        rowInsert_cons_of_eq_some _ hc3, rowInsertIndex_cons_of_eq_some _ hc3, h1]
      exact ⟨rfl, rfl, rfl⟩
    · rw [rowInsert_cons_of_eq_some _ hb1,
        rowInsert_cons_of_eq_some _ hb2, rowInsertIndex_cons_of_eq_some _ hb2,
        rowInsert_cons_of_eq_none _ hb3, rowInsertIndex_cons_of_eq_none _ hb3,
        rowInsert_cons_of_eq_none _ hc2, rowInsertIndex_cons_of_eq_none _ hc2,
        rowInsert_cons_of_eq_some _ hc3, rowInsertIndex_cons_of_eq_some _ hc3, h1]
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨ih1, ih2, ih3⟩ := ih huv hvw htail
      rw [rowInsert_cons_of_eq_some _ hb1,
        rowInsert_cons_of_eq_some _ hb2, rowInsertIndex_cons_of_eq_some _ hb2,
        rowInsert_cons_of_eq_some _ hb3, rowInsertIndex_cons_of_eq_some _ hb3,
        rowInsert_cons_of_eq_some _ hc2, rowInsertIndex_cons_of_eq_some _ hc2,
        rowInsert_cons_of_eq_some _ hc3, rowInsertIndex_cons_of_eq_some _ hc3,
        h1, ih1, ih2, ih3]
      exact ⟨rfl, rfl, rfl⟩

private theorem rowBump_knuth_xzy {α : Type*} [LinearOrder α] {x y z : α}
    (hxy : x ≤ y) (hyz : y < z) (row : List α) (hrow : row.SortedLE) :
    (rowBump y (rowBump z (rowBump x row).1).1).1 =
        (rowBump y (rowBump x (rowBump z row).1).1).1 ∧
      ((∃ w, (rowBump x row).2 = none ∧ (rowBump z (rowBump x row).1).2 = none ∧
          (rowBump y (rowBump z (rowBump x row).1).1).2 = some w ∧
          (rowBump z row).2 = none ∧ (rowBump x (rowBump z row).1).2 = some w ∧
          (rowBump y (rowBump x (rowBump z row).1).1).2 = none) ∨
       (∃ u w, (rowBump x row).2 = some u ∧ (rowBump z (rowBump x row).1).2 = none ∧
          (rowBump y (rowBump z (rowBump x row).1).1).2 = some w ∧
          (rowBump z row).2 = none ∧ (rowBump x (rowBump z row).1).2 = some u ∧
          (rowBump y (rowBump x (rowBump z row).1).1).2 = some w ∧ u ≤ w) ∨
       (∃ u w, (rowBump x row).2 = some u ∧ (rowBump z (rowBump x row).1).2 = none ∧
          (rowBump y (rowBump z (rowBump x row).1).1).2 = some w ∧
          (rowBump z row).2 = some u ∧ (rowBump x (rowBump z row).1).2 = some w ∧
          (rowBump y (rowBump x (rowBump z row).1).1).2 = none ∧ w < u) ∨
       (∃ u v w, (rowBump x row).2 = some u ∧ (rowBump z (rowBump x row).1).2 = some w ∧
          (rowBump y (rowBump z (rowBump x row).1).1).2 = some v ∧
          (rowBump z row).2 = some u ∧ (rowBump x (rowBump z row).1).2 = some v ∧
          (rowBump y (rowBump x (rowBump z row).1).1).2 = some w ∧ v < u ∧ u ≤ w) ∨
       (∃ u v w, (rowBump x row).2 = some u ∧ (rowBump z (rowBump x row).1).2 = some w ∧
          (rowBump y (rowBump z (rowBump x row).1).1).2 = some v ∧
          (rowBump z row).2 = some w ∧ (rowBump x (rowBump z row).1).2 = some u ∧
          (rowBump y (rowBump x (rowBump z row).1).1).2 = some v ∧ u ≤ v ∧ v < w)) := by
  induction row with
  | nil =>
    have hxz : x < z := hxy.trans_lt hyz
    simp [rowBump_nil, rowBump_cons_of_le [] hxz.le, rowBump_cons_of_le _ hxy,
      rowBump_cons_of_lt [] hyz, rowBump_cons_of_lt [] hxz]
  | cons a row ih =>
    have hrow' : row.SortedLE := (List.sortedLE_cons.mp hrow).2
    have hxz : x < z := hxy.trans_lt hyz
    rcases lt_or_ge z a with hza | haz
    · have hxa : x < a := hxz.trans hza
      cases row with
      | nil =>
        simp [rowBump_cons_of_lt [] hxa, rowBump_cons_of_le [] hxz.le, rowBump_nil,
          rowBump_cons_of_le _ hxy, rowBump_cons_of_lt [] hyz, rowBump_cons_of_lt [] hza,
          rowBump_cons_of_lt [] hxz, hza]
      | cons b rs =>
        have hab : a ≤ b := (List.sortedLE_cons.mp hrow).1 b List.mem_cons_self
        have hzb : z < b := hza.trans_le hab
        have hyb : y < b := hyz.trans hzb
        simp [rowBump_cons_of_lt (b :: rs) hxa, rowBump_cons_of_le (b :: rs) hxz.le,
          rowBump_cons_of_lt rs hzb, rowBump_cons_of_le (z :: rs) hxy, rowBump_cons_of_lt rs hyz,
          rowBump_cons_of_lt (b :: rs) hza, rowBump_cons_of_lt (b :: rs) hxz,
          rowBump_cons_of_le (b :: rs) hxy, rowBump_cons_of_lt rs hyb, hza, hab]
    · rcases lt_or_ge x a with hxa | hax
      · cases hbz : (rowBump z row).2 with
        | none =>
          have hle := (rowBump_snd_eq_none_iff z row).mp hbz
          cases h : (rowBump y row).2 with
          | none =>
            have hyr := (rowBump_snd_eq_none_iff y row).mp h
            simp [rowBump_cons_of_lt row hxa, rowBump_cons_of_le row hxz.le,
              rowBump_of_forall_le z row hle, rowBump_cons_of_le _ hxy,
              rowBump_append y row [z] hyr, rowBump_cons_of_lt [] hyz,
              rowBump_cons_of_le row haz, rowBump_cons_of_lt _ hxa, haz]
          | some v =>
            have ha_le_v : a ≤ v := (List.sortedLE_cons.mp hrow).1 v (mem_of_rowBump_snd_eq_some h)
            simp [rowBump_cons_of_lt row hxa, rowBump_cons_of_le row hxz.le,
              rowBump_of_forall_le z row hle, rowBump_cons_of_le _ hxy,
              rowBump_append_of_snd_eq_some h [z], rowBump_cons_of_le row haz,
              rowBump_cons_of_lt _ hxa, ha_le_v]
        | some w =>
          have hw_gt : z < w := lt_of_rowBump_snd_eq_some hbz
          obtain ⟨v, hv, hvz⟩ := exists_rowBump_snd_eq_some_le_of_lt hyz row
          have ha_le_v : a ≤ v := by
            have hp := (rowBump_perm z row).subset
              (List.mem_append_left _ (mem_of_rowBump_snd_eq_some hv))
            rcases List.mem_cons.mp hp with rfl | hvr
            · exact haz
            · exact (List.sortedLE_cons.mp hrow).1 v hvr
          simp [rowBump_cons_of_lt row hxa, rowBump_cons_of_le row hxz.le,
            rowBump_cons_of_le _ hxy, rowBump_cons_of_le row haz, rowBump_cons_of_lt _ hxa,
            hbz, hv, ha_le_v, hvz.trans_lt hw_gt]
      · have hay : a ≤ y := hax.trans hxy
        obtain ⟨heq, hcases⟩ := ih hrow'
        simp only [rowBump_cons_of_le _ hax, rowBump_cons_of_le _ haz, rowBump_cons_of_le _ hay]
        exact ⟨congrArg (a :: ·) heq, hcases⟩

private theorem rowInsert_knuth_xzy {α : Type*} [LinearOrder α] {x y z : α}
    (hxy : x ≤ y) (hyz : y < z) {rows : List (List α)} (hrows : rows.IsTableauRows) :
    rowInsert y (rowInsert z (rowInsert x rows)) =
        rowInsert y (rowInsert x (rowInsert z rows)) ∧
      (if rowInsertIndex x rows < rowInsertIndex y (rowInsert z (rowInsert x rows)) then
        rowInsertIndex z rows = rowInsertIndex x rows ∧
        rowInsertIndex x (rowInsert z rows) = rowInsertIndex y (rowInsert z (rowInsert x rows)) ∧
        rowInsertIndex y (rowInsert x (rowInsert z rows)) = rowInsertIndex z (rowInsert x rows)
      else
        rowInsertIndex z rows = rowInsertIndex z (rowInsert x rows) ∧
        rowInsertIndex x (rowInsert z rows) = rowInsertIndex x rows ∧
        rowInsertIndex y (rowInsert x (rowInsert z rows)) =
          rowInsertIndex y (rowInsert z (rowInsert x rows))) := by
  induction rows generalizing x y z with
  | nil =>
    have hxz : x < z := hxy.trans_lt hyz
    have hb1 : (rowBump z [x]).2 = none := by rw [rowBump_cons_of_le [] hxz.le, rowBump_nil]
    have hb1_1 : (rowBump z [x]).1 = [x, z] := by rw [rowBump_cons_of_le [] hxz.le, rowBump_nil]
    have hb2 : (rowBump y [x, z]).2 = some z := by
      rw [rowBump_cons_of_le [z] hxy, rowBump_cons_of_lt [] hyz]
    have hb2_1 : (rowBump y [x, z]).1 = [x, y] := by
      rw [rowBump_cons_of_le [z] hxy, rowBump_cons_of_lt [] hyz]
    have hc1 : (rowBump x [z]).2 = some z := by rw [rowBump_cons_of_lt [] hxz]
    have hc1_1 : (rowBump x [z]).1 = [x] := by rw [rowBump_cons_of_lt [] hxz]
    have hc2 : (rowBump y [x]).2 = none := by rw [rowBump_cons_of_le [] hxy, rowBump_nil]
    have hc2_1 : (rowBump y [x]).1 = [x, y] := by rw [rowBump_cons_of_le [] hxy, rowBump_nil]
    rw [rowInsert_nil, rowInsertIndex_nil, rowInsert_nil, rowInsertIndex_nil,
      rowInsert_cons_of_eq_none [] hb1, rowInsertIndex_cons_of_eq_none [] hb1, hb1_1,
      rowInsert_cons_of_eq_some [] hb2, rowInsertIndex_cons_of_eq_some [] hb2, hb2_1,
      rowInsert_nil, rowInsertIndex_nil,
      rowInsert_cons_of_eq_some [] hc1, rowInsertIndex_cons_of_eq_some [] hc1, hc1_1,
      rowInsert_nil, rowInsertIndex_nil,
      rowInsert_cons_of_eq_none _ hc2, rowInsertIndex_cons_of_eq_none _ hc2, hc2_1]
    simp
  | cons row rows ih =>
    obtain ⟨_, hs, _, htail⟩ := List.isTableauRows_cons.mp hrows
    obtain ⟨h1, hcases⟩ := rowBump_knuth_xzy hxy hyz row hs
    rcases hcases with ⟨w, hb1, hb2, hb3, hc1, hc2, hc3⟩ |
      ⟨u, w, hb1, hb2, hb3, hc1, hc2, hc3, huw⟩ |
      ⟨u, w, hb1, hb2, hb3, hc1, hc2, hc3, hwu⟩ |
      ⟨u, v, w, hb1, hb2, hb3, hc1, hc2, hc3, hvu, huw⟩ |
      ⟨u, v, w, hb1, hb2, hb3, hc1, hc2, hc3, huv, hvw⟩
    · rw [rowInsert_cons_of_eq_none _ hb1, rowInsertIndex_cons_of_eq_none _ hb1,
        rowInsert_cons_of_eq_none _ hb2, rowInsertIndex_cons_of_eq_none _ hb2,
        rowInsert_cons_of_eq_some _ hb3, rowInsertIndex_cons_of_eq_some _ hb3,
        rowInsert_cons_of_eq_none _ hc1, rowInsertIndex_cons_of_eq_none _ hc1,
        rowInsert_cons_of_eq_some _ hc2, rowInsertIndex_cons_of_eq_some _ hc2,
        rowInsert_cons_of_eq_none _ hc3, rowInsertIndex_cons_of_eq_none _ hc3, h1]
      simp
    · have hle : rowInsertIndex w (rowInsert u rows) ≤ rowInsertIndex u rows :=
        rowInsertIndex_le_of_le htail.sortedLE huw
      rw [rowInsert_cons_of_eq_some _ hb1, rowInsertIndex_cons_of_eq_some _ hb1,
        rowInsert_cons_of_eq_none _ hb2, rowInsertIndex_cons_of_eq_none _ hb2,
        rowInsert_cons_of_eq_some _ hb3, rowInsertIndex_cons_of_eq_some _ hb3,
        rowInsert_cons_of_eq_none _ hc1, rowInsertIndex_cons_of_eq_none _ hc1,
        rowInsert_cons_of_eq_some _ hc2, rowInsertIndex_cons_of_eq_some _ hc2,
        rowInsert_cons_of_eq_some _ hc3, rowInsertIndex_cons_of_eq_some _ hc3, h1]
      rw [ite_eq_right (by omega)]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have hlt : rowInsertIndex u rows < rowInsertIndex w (rowInsert u rows) :=
        rowInsertIndex_lt_of_lt hwu
      rw [rowInsert_cons_of_eq_some _ hb1, rowInsertIndex_cons_of_eq_some _ hb1,
        rowInsert_cons_of_eq_none _ hb2, rowInsertIndex_cons_of_eq_none _ hb2,
        rowInsert_cons_of_eq_some _ hb3, rowInsertIndex_cons_of_eq_some _ hb3,
        rowInsert_cons_of_eq_some _ hc1, rowInsertIndex_cons_of_eq_some _ hc1,
        rowInsert_cons_of_eq_some _ hc2, rowInsertIndex_cons_of_eq_some _ hc2,
        rowInsert_cons_of_eq_none _ hc3, rowInsertIndex_cons_of_eq_none _ hc3, h1]
      rw [ite_eq_left (by omega)]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨ky1, ky2, ky3⟩ := rowInsert_knuth_yxz hvu huw htail
      have hlt : rowInsertIndex u rows < rowInsertIndex v (rowInsert u rows) :=
        rowInsertIndex_lt_of_lt hvu
      rw [rowInsert_cons_of_eq_some _ hb1, rowInsertIndex_cons_of_eq_some _ hb1,
        rowInsert_cons_of_eq_some _ hb2, rowInsertIndex_cons_of_eq_some _ hb2,
        rowInsert_cons_of_eq_some _ hb3, rowInsertIndex_cons_of_eq_some _ hb3,
        rowInsert_cons_of_eq_some _ hc1, rowInsertIndex_cons_of_eq_some _ hc1,
        rowInsert_cons_of_eq_some _ hc2, rowInsertIndex_cons_of_eq_some _ hc2,
        rowInsert_cons_of_eq_some _ hc3, rowInsertIndex_cons_of_eq_some _ hc3,
        h1, ← ky1, ← ky2, ← ky3]
      rw [ite_eq_left (by omega)]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨ih1, ih2⟩ := ih huv hvw htail
      rw [rowInsert_cons_of_eq_some _ hb1, rowInsertIndex_cons_of_eq_some _ hb1,
        rowInsert_cons_of_eq_some _ hb2, rowInsertIndex_cons_of_eq_some _ hb2,
        rowInsert_cons_of_eq_some _ hb3, rowInsertIndex_cons_of_eq_some _ hb3,
        rowInsert_cons_of_eq_some _ hc1, rowInsertIndex_cons_of_eq_some _ hc1,
        rowInsert_cons_of_eq_some _ hc2, rowInsertIndex_cons_of_eq_some _ hc2,
        rowInsert_cons_of_eq_some _ hc3, rowInsertIndex_cons_of_eq_some _ hc3, h1, ih1]
      refine ⟨rfl, ?_⟩
      split_ifs at ih2 ⊢ with hcmp hcmp'
      · exact ⟨congrArg (· + 1) ih2.1, congrArg (· + 1) ih2.2.1, congrArg (· + 1) ih2.2.2⟩
      · omega
      · omega
      · exact ⟨congrArg (· + 1) ih2.1, congrArg (· + 1) ih2.2.1, congrArg (· + 1) ih2.2.2⟩

end KnuthInsertion

/-! ### RSK compatibility with Haiman's dual equivalence -/

section RSKBridge

private theorem permDualEquiv_symm_eq {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    (w : Equiv.Perm (Fin n)) :
    (permDualEquiv i hi1 hi2 w).symm =
      if (w.symm ⟨i, by omega⟩ < w.symm ⟨i - 1, by omega⟩ ∧
          w.symm ⟨i - 1, by omega⟩ < w.symm ⟨i + 1, hi2⟩) ∨
         (w.symm ⟨i + 1, hi2⟩ < w.symm ⟨i - 1, by omega⟩ ∧
          w.symm ⟨i - 1, by omega⟩ < w.symm ⟨i, by omega⟩) then
        w.symm * Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi2⟩
      else if (w.symm ⟨i - 1, by omega⟩ < w.symm ⟨i + 1, hi2⟩ ∧
          w.symm ⟨i + 1, hi2⟩ < w.symm ⟨i, by omega⟩) ∨
         (w.symm ⟨i, by omega⟩ < w.symm ⟨i + 1, hi2⟩ ∧
          w.symm ⟨i + 1, hi2⟩ < w.symm ⟨i - 1, by omega⟩) then
        w.symm * Equiv.swap (⟨i - 1, by omega⟩ : Fin n) ⟨i, by omega⟩
      else
        w.symm := by
  rw [permDualEquiv_def]
  split_ifs <;> ext x <;> simp [Equiv.Perm.mul_def]

private theorem sytReadingWord_symm_lt_iff_of_lt {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {a b : Fin μ.card} (hab : a < b) :
    (sytReadingWord T).symm a < (sytReadingWord T).symm b ↔
      YoungTableau.rowIndex T.toTableau b ≤ YoungTableau.rowIndex T.toTableau a := by
  rw [Fin.lt_def, sytReadingWord_symm_apply_val, sytReadingWord_symm_apply_val,
    sytReadingPos_lt_iff (YoungTableau.rowIndex_colIndex_mem T.toTableau a)
      (YoungTableau.rowIndex_colIndex_mem T.toTableau b)]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.symm.le
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, (T.lt_iff_colIndex_lt heq.symm).mp hab⟩

private theorem sytReadingWord_symm_lt_iff_of_gt {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {a b : Fin μ.card} (hab : a < b) :
    (sytReadingWord T).symm b < (sytReadingWord T).symm a ↔
      YoungTableau.rowIndex T.toTableau a < YoungTableau.rowIndex T.toTableau b := by
  have hne : (sytReadingWord T).symm a ≠ (sytReadingWord T).symm b :=
    (sytReadingWord T).symm.injective.ne hab.ne
  have hflip : (sytReadingWord T).symm b < (sytReadingWord T).symm a ↔
      ¬ (sytReadingWord T).symm a < (sytReadingWord T).symm b := by
    rcases lt_trichotomy ((sytReadingWord T).symm a) ((sytReadingWord T).symm b) with
      hlt | heq | hgt
    · simp [hlt, hlt.asymm]
    · exact absurd heq hne
    · simp [hgt, hgt.asymm]
  rw [hflip, sytReadingWord_symm_lt_iff_of_lt T hab, not_le]

private theorem rowIndex_of_sytReadingWord_eq_mul {μ : YoungDiagram}
    {T U : StandardYoungTableau μ} {σ : Equiv.Perm (Fin μ.card)}
    (h : sytReadingWord U = σ * sytReadingWord T) (x : Fin μ.card) :
    YoungTableau.rowIndex U.toTableau x = YoungTableau.rowIndex T.toTableau (σ.symm x) := by
  have hsym : (sytReadingWord U).symm x = (sytReadingWord T).symm (σ.symm x) := by
    rw [h]; rfl
  simp only [sytReadingWord_def, Equiv.symm_trans_apply, Equiv.symm_symm] at hsym
  have hcell : U.toTableau.symm x = T.toTableau.symm (σ.symm x) :=
    (sytReadingEquiv μ).injective hsym
  simp only [YoungTableau.rowIndex_def, hcell]

private theorem rowIndex_sytDualEquiv {μ : YoungDiagram} (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k + 1 < μ.card) (T : StandardYoungTableau μ) (x : Fin μ.card) :
    let r₀ := YoungTableau.rowIndex T.toTableau ⟨k - 1, by omega⟩
    let r₁ := YoungTableau.rowIndex T.toTableau ⟨k, by omega⟩
    let r₂ := YoungTableau.rowIndex T.toTableau ⟨k + 1, hk2⟩
    YoungTableau.rowIndex (sytDualEquiv k hk1 hk2 T).toTableau x =
      if (r₀ < r₁ ∧ r₂ ≤ r₀) ∨ (r₀ < r₂ ∧ r₁ ≤ r₀) then
        YoungTableau.rowIndex T.toTableau (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk2⟩ x)
      else if (r₂ ≤ r₀ ∧ r₁ < r₂) ∨ (r₂ ≤ r₁ ∧ r₀ < r₂) then
        YoungTableau.rowIndex T.toTableau (Equiv.swap ⟨k - 1, by omega⟩ ⟨k, by omega⟩ x)
      else
        YoungTableau.rowIndex T.toTableau x := by
  have hlt01 : (⟨k - 1, by omega⟩ : Fin μ.card) < ⟨k, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
  have hlt12 : (⟨k, by omega⟩ : Fin μ.card) < ⟨k + 1, hk2⟩ := Fin.lt_def.mpr (by dsimp; omega)
  have hlt02 : (⟨k - 1, by omega⟩ : Fin μ.card) < ⟨k + 1, hk2⟩ := Fin.lt_def.mpr (by dsimp; omega)
  have hrw := permDualEquiv_sytReadingWord k hk1 hk2 T
  rw [permDualEquiv_def] at hrw
  simp only [sytReadingWord_symm_lt_iff_of_gt T hlt01, sytReadingWord_symm_lt_iff_of_lt T hlt02,
    sytReadingWord_symm_lt_iff_of_gt T hlt02, sytReadingWord_symm_lt_iff_of_lt T hlt01,
    sytReadingWord_symm_lt_iff_of_gt T hlt12, sytReadingWord_symm_lt_iff_of_lt T hlt12] at hrw
  dsimp only
  split_ifs at hrw ⊢ with h1 h2
  · simpa using rowIndex_of_sytReadingWord_eq_mul hrw x
  · simpa using rowIndex_of_sytReadingWord_eq_mul hrw x
  · have h1' : sytReadingWord (sytDualEquiv k hk1 hk2 T) = 1 * sytReadingWord T := by
      simpa using hrw
    exact rowIndex_of_sytReadingWord_eq_mul h1' x

private theorem rsk_sigma_ext {n : ℕ}
    {x y : Σ μ : n.Partition,
      StandardYoungTableau (YoungDiagram.ofPartition μ) ×
        StandardYoungTableau (YoungDiagram.ofPartition μ)}
    (hP : x.2.1.toRows.map (List.map Fin.val) = y.2.1.toRows.map (List.map Fin.val))
    (hQ : x.2.2.rowWord = y.2.2.rowWord) : x = y := by
  rcases x with ⟨μ, P, Q⟩
  rcases y with ⟨ν, R, S⟩
  dsimp only at hP hQ
  have hrowLens : (YoungDiagram.ofPartition μ).rowLens = (YoungDiagram.ofPartition ν).rowLens := by
    have hlen := congrArg (List.map List.length) hP
    simpa [List.map_map, Function.comp_def] using hlen
  have hμ : μ = ν := YoungDiagram.ofPartition_injective
    (YoungDiagram.equivListRowLens.injective (Subtype.ext hrowLens))
  subst hμ
  have hPR : P = R := StandardYoungTableau.toRows_injective
    ((List.map_injective_iff.mpr (List.map_injective_iff.mpr Fin.val_injective)) hP)
  have hQS : Q = S := StandardYoungTableau.rowWord_injective hQ
  subst hPR; subst hQS; rfl

private theorem robinsonSchensted_append_triple {α : Type*} [LinearOrder α]
    (p : List α) (a b c : α) :
    robinsonSchensted (p ++ [a, b, c]) =
      (rowInsert c (rowInsert b (rowInsert a (robinsonSchensted p).1)),
        (robinsonSchensted p).2 ++
          [rowInsertIndex a (robinsonSchensted p).1,
           rowInsertIndex b (rowInsert a (robinsonSchensted p).1),
           rowInsertIndex c (rowInsert b (rowInsert a (robinsonSchensted p).1))]) := by
  have h : p ++ [a, b, c] = ((p ++ [a]) ++ [b]) ++ [c] := by simp
  rw [h, robinsonSchensted_append_singleton, robinsonSchensted_append_singleton,
    robinsonSchensted_append_singleton]
  simp [List.append_assoc]

private theorem robinsonSchensted_append_of_fst_eq {α : Type*} [LinearOrder α]
    {u₁ u₂ : List α} (h : (robinsonSchensted u₁).1 = (robinsonSchensted u₂).1) (s : List α) :
    (robinsonSchensted (u₁ ++ s)).1 = (robinsonSchensted (u₂ ++ s)).1 ∧
      ∃ t : List ℕ, (robinsonSchensted (u₁ ++ s)).2 = (robinsonSchensted u₁).2 ++ t ∧
        (robinsonSchensted (u₂ ++ s)).2 = (robinsonSchensted u₂).2 ++ t := by
  induction s using List.reverseRecOn with
  | nil => exact ⟨by simpa using h, [], by simp, by simp⟩
  | append_singleton s x ih =>
    obtain ⟨hfst, t, ht₁, ht₂⟩ := ih
    rw [← List.append_assoc, ← List.append_assoc, robinsonSchensted_append_singleton,
      robinsonSchensted_append_singleton, hfst, ht₁, ht₂]
    exact ⟨rfl, t ++ [rowInsertIndex x (robinsonSchensted (u₂ ++ s)).1],
      by simp [List.append_assoc], by simp [List.append_assoc]⟩

private theorem ofFn_split_triple {α : Type*} {n : ℕ} (f : Fin n → α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < n) :
    List.ofFn f =
      (List.ofFn f).take (k - 1) ++
        [f ⟨k - 1, by omega⟩, f ⟨k, by omega⟩, f ⟨k + 1, hk2⟩] ++
        (List.ofFn f).drop (k + 2) := by
  refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ => ?_
  simp only [List.length_ofFn] at hj₁
  rw [List.getElem_ofFn]
  have hlen : ((List.ofFn f).take (k - 1)).length = k - 1 := by simp; omega
  by_cases hjlt : j < k - 1
  · rw [List.getElem_append_left (by simp [hlen]; omega),
      List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
  · by_cases hjmid : j < k + 2
    · rw [List.getElem_append_left (by simp [hlen]; omega),
        List.getElem_append_right (by omega)]
      simp only [hlen]
      have hcases : j = k - 1 ∨ j = k ∨ j = k + 1 := by omega
      rcases hcases with h0 | h1 | h2
      · simp [h0]
      · simp only [h1, show k - (k - 1) = 1 by omega]; rfl
      · simp only [h2, show k + 1 - (k - 1) = 2 by omega]; rfl
    · rw [List.getElem_append_right (by simp [hlen]; omega), List.getElem_drop,
        List.getElem_ofFn]
      congr 1; ext; simp [hlen]; omega

private theorem take_ofFn_eq {α : Type*} {n : ℕ} {f g : Fin n → α} {m : ℕ}
    (h : ∀ j : Fin n, j.val < m → f j = g j) :
    (List.ofFn f).take m = (List.ofFn g).take m := by
  refine List.ext_getElem (by simp) fun j hj₁ _ => ?_
  rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  exact h _ (by simp only [List.length_take, List.length_ofFn, lt_min_iff] at hj₁; exact hj₁.1)

private theorem drop_ofFn_eq {α : Type*} {n : ℕ} {f g : Fin n → α} {m : ℕ}
    (h : ∀ j : Fin n, m ≤ j.val → f j = g j) :
    (List.ofFn f).drop m = (List.ofFn g).drop m := by
  refine List.ext_getElem (by simp) fun j hj₁ _ => ?_
  rw [List.getElem_drop, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
  exact h _ (by dsimp; omega)

private theorem getElem_append_triple_append {α : Type*} {p t : List α} {a b c : α}
    {k : ℕ} (hk1 : 1 ≤ k) (hp : p.length = k - 1) (j : ℕ) (hj : j < (p ++ [a, b, c] ++ t).length) :
    (p ++ [a, b, c] ++ t)[j] =
      if h1 : j < k - 1 then p[j]'(by omega)
      else if h2 : j = k - 1 then a
      else if h3 : j = k then b
      else if h4 : j = k + 1 then c
      else t[j - (k + 2)]'(by simp only [List.length_append, List.length_cons,
        List.length_nil, hp] at hj; omega) := by
  by_cases h1 : j < k - 1
  · rw [dite_eq_left h1, List.getElem_append_left (by simp [hp]; omega),
      List.getElem_append_left (by omega)]
  · rw [dite_eq_right h1]
    by_cases h2 : j = k - 1
    · rw [dite_eq_left h2, List.getElem_append_left (by simp [hp]; omega),
        List.getElem_append_right (by omega)]
      simp [hp, h2]
    · rw [dite_eq_right h2]
      by_cases h3 : j = k
      · rw [dite_eq_left h3, List.getElem_append_left (by simp [hp]; omega),
          List.getElem_append_right (by omega)]
        have hsub : j - (k - 1) = 1 := by omega
        simp [hp, hsub]
      · rw [dite_eq_right h3]
        by_cases h4 : j = k + 1
        · rw [dite_eq_left h4, List.getElem_append_left (by simp [hp]; omega),
            List.getElem_append_right (by omega)]
          have hsub : j - (k - 1) = 2 := by omega
          simp [hp, hsub]
        · rw [dite_eq_right h4, List.getElem_append_right (by simp [hp]; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil, hp]
          congr 1; omega

/-- Applying Haiman's elementary dual equivalence involution `permDualEquiv k` to a permutation
`w : Equiv.Perm (Fin n)` leaves the shape and insertion tableau of `TauCeti.rsk n w.symm`
invariant and transforms its recording tableau by `sytDualEquiv k`. -/
theorem rsk_permDualEquiv_symm {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n)
    (w : Equiv.Perm (Fin n)) :
    rsk n (permDualEquiv k hk1 hk2 w).symm =
      ⟨(rsk n w.symm).1,
        (rsk n w.symm).2.1,
        sytDualEquiv k hk1 (by rw [YoungDiagram.card_ofPartition]; exact hk2)
          (rsk n w.symm).2.2⟩ := by
  set v := w.symm
  set w' := permDualEquiv k hk1 hk2 w
  set v' := w'.symm
  set μ := YoungDiagram.ofPartition (rsk n v).1
  have hcard : μ.card = n := YoungDiagram.card_ofPartition (rsk n v).1
  set Q : StandardYoungTableau μ := (rsk n v).2.2
  set Q' : StandardYoungTableau μ := sytDualEquiv k hk1 (by omega) Q
  set i₀ : Fin n := ⟨k - 1, by omega⟩
  set i₁ : Fin n := ⟨k, by omega⟩
  set i₂ : Fin n := ⟨k + 1, hk2⟩
  set a := v i₀; set b := v i₁; set c := v i₂
  have hab : a ≠ b :=
    v.injective.ne (fun h => by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega)
  have hbc : b ≠ c :=
    v.injective.ne (fun h => by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega)
  have hac : a ≠ c :=
    v.injective.ne (fun h => by have := congrArg Fin.val h; dsimp [i₀, i₂] at this; omega)
  set p := (List.ofFn v).take (k - 1)
  set s := (List.ofFn v).drop (k + 2)
  set P := (robinsonSchensted p).1
  have hPtab : P.IsTableauRows := isTableauRows_robinsonSchensted_fst p
  have hv_split : List.ofFn v = p ++ [a, b, c] ++ s := ofFn_split_triple v hk1 hk2
  have hp_len : (robinsonSchensted p).2.length = k - 1 := by
    rw [length_robinsonSchensted_snd]; simp [p]; omega
  set r₀ := rowInsertIndex a P
  set r₁ := rowInsertIndex b (rowInsert a P)
  set r₂ := rowInsertIndex c (rowInsert b (rowInsert a P))
  have hQword : Q.rowWord = (robinsonSchensted (List.ofFn v)).2 := Equiv.Perm.rowWord_rsk_apply v
  have hfinish : ∀ (a' b' c' : Fin n) (r₀' r₁' r₂' : ℕ),
      List.ofFn v' = p ++ [a', b', c'] ++ s →
      rowInsert c' (rowInsert b' (rowInsert a' P)) =
        rowInsert c (rowInsert b (rowInsert a P)) →
      rowInsertIndex a' P = r₀' →
      rowInsertIndex b' (rowInsert a' P) = r₁' →
      rowInsertIndex c' (rowInsert b' (rowInsert a' P)) = r₂' →
      ((r₀ < r₁ ∧ r₂ ≤ r₀) ∨ (r₀ < r₂ ∧ r₁ ≤ r₀) → r₀' = r₀ ∧ r₁' = r₂ ∧ r₂' = r₁) →
      (¬ ((r₀ < r₁ ∧ r₂ ≤ r₀) ∨ (r₀ < r₂ ∧ r₁ ≤ r₀)) →
        (r₂ ≤ r₀ ∧ r₁ < r₂) ∨ (r₂ ≤ r₁ ∧ r₀ < r₂) → r₀' = r₁ ∧ r₁' = r₀ ∧ r₂' = r₂) →
      (¬ ((r₀ < r₁ ∧ r₂ ≤ r₀) ∨ (r₀ < r₂ ∧ r₁ ≤ r₀)) →
        ¬ ((r₂ ≤ r₀ ∧ r₁ < r₂) ∨ (r₂ ≤ r₁ ∧ r₀ < r₂)) → r₀' = r₀ ∧ r₁' = r₁ ∧ r₂' = r₂) →
      rsk n v' = ⟨(rsk n v).1, (rsk n v).2.1, Q'⟩ := by
    intro a' b' c' r₀' r₁' r₂' hv'_split hins hr0' hr1' hr2' hc1 hc2 hc3
    have hmid_fst : (robinsonSchensted (p ++ [a', b', c'])).1 =
        (robinsonSchensted (p ++ [a, b, c])).1 := by
      rw [robinsonSchensted_append_triple, robinsonSchensted_append_triple, hins]
    obtain ⟨hfst_all, t, ht', ht⟩ := robinsonSchensted_append_of_fst_eq hmid_fst s
    rw [← hv'_split, ← hv_split] at hfst_all
    rw [← hv'_split, robinsonSchensted_append_triple] at ht'
    rw [← hv_split, robinsonSchensted_append_triple] at ht
    dsimp only at ht' ht
    rw [hr0', hr1', hr2'] at ht'
    apply rsk_sigma_ext
    · simp only [Equiv.Perm.map_val_toRows_rsk_apply, hfst_all]
    · rw [Equiv.Perm.rowWord_rsk_apply]
      have hlen_v : ((robinsonSchensted p).2 ++ [r₀, r₁, r₂] ++ t).length = n := by
        rw [← ht, length_robinsonSchensted_snd, List.length_ofFn]
      have hlen_v' : ((robinsonSchensted p).2 ++ [r₀', r₁', r₂'] ++ t).length = n := by
        rw [← ht', length_robinsonSchensted_snd, List.length_ofFn]
      have hQrow : ∀ (j : ℕ) (hj : j < μ.card),
          YoungTableau.rowIndex Q.toTableau ⟨j, hj⟩ =
            ((robinsonSchensted p).2 ++ [r₀, r₁, r₂] ++ t)[j]'(by omega) := fun j hj => by
        have hget := Q.getElem_rowWord j (by rw [Q.length_rowWord]; exact hj)
        rw [← hget]
        simp only [hQword, ht]; rfl
      have hQr0 : YoungTableau.rowIndex Q.toTableau ⟨k - 1, by omega⟩ = r₀ := by
        rw [hQrow (k - 1) (by omega), getElem_append_triple_append hk1 hp_len]
        simp
      have hQr1 : YoungTableau.rowIndex Q.toTableau ⟨k, by omega⟩ = r₁ := by
        rw [hQrow k (by omega), getElem_append_triple_append hk1 hp_len]
        have : ¬ k < k - 1 := by omega
        have : k ≠ k - 1 := by omega
        simp [*]
      have hQr2 : YoungTableau.rowIndex Q.toTableau ⟨k + 1, by omega⟩ = r₂ := by
        rw [hQrow (k + 1) (by omega), getElem_append_triple_append hk1 hp_len]
        have : ¬ k + 1 < k - 1 := by omega
        have : k + 1 ≠ k - 1 := by omega
        have : k + 1 ≠ k := by omega
        simp [*]
      refine List.ext_getElem (by rw [length_robinsonSchensted_snd, List.length_ofFn,
        Q'.length_rowWord, hcard]) fun j hj₁ hj₂ => ?_
      rw [Q'.getElem_rowWord j hj₂]
      simp only [ht', getElem_append_triple_append hk1 hp_len]
      have hjcard : j < μ.card := by rw [Q'.length_rowWord] at hj₂; exact hj₂
      have hri := rowIndex_sytDualEquiv k hk1 (by omega) Q ⟨j, hjcard⟩
      dsimp only at hri
      rw [hQr0, hQr1, hQr2] at hri
      rw [hri]
      by_cases hcond1 : (r₀ < r₁ ∧ r₂ ≤ r₀) ∨ (r₀ < r₂ ∧ r₁ ≤ r₀)
      · rw [ite_eq_left hcond1]
        obtain ⟨e0, e1, e2⟩ := hc1 hcond1
        by_cases hj1 : j < k - 1
        · rw [dite_eq_left hj1,
            Equiv.swap_apply_of_ne_of_ne
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
            hQrow j hjcard, getElem_append_triple_append hk1 hp_len, dite_eq_left hj1]
        · rw [dite_eq_right hj1]
          by_cases hj2' : j = k - 1
          · rw [dite_eq_left hj2']
            refine e0.trans ?_
            rw [Equiv.swap_apply_of_ne_of_ne
                (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
              show (⟨j, hjcard⟩ : Fin μ.card) = ⟨k - 1, by omega⟩ from Fin.ext hj2', hQr0]
          · rw [dite_eq_right hj2']
            by_cases hj3 : j = k
            · rw [dite_eq_left hj3]
              refine e1.trans ?_
              rw [show (⟨j, hjcard⟩ : Fin μ.card) = ⟨k, by omega⟩ from Fin.ext hj3,
                Equiv.swap_apply_left, hQr2]
            · rw [dite_eq_right hj3]
              by_cases hj4 : j = k + 1
              · rw [dite_eq_left hj4]
                refine e2.trans ?_
                rw [show (⟨j, hjcard⟩ : Fin μ.card) = ⟨k + 1, by omega⟩ from Fin.ext hj4,
                  Equiv.swap_apply_right, hQr1]
              · rw [dite_eq_right hj4,
                  Equiv.swap_apply_of_ne_of_ne
                    (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                    (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
                  hQrow j hjcard, getElem_append_triple_append hk1 hp_len, dite_eq_right hj1,
                  dite_eq_right hj2', dite_eq_right hj3, dite_eq_right hj4]
      · rw [ite_eq_right hcond1]
        by_cases hcond2 : (r₂ ≤ r₀ ∧ r₁ < r₂) ∨ (r₂ ≤ r₁ ∧ r₀ < r₂)
        · rw [ite_eq_left hcond2]
          obtain ⟨e0, e1, e2⟩ := hc2 hcond1 hcond2
          by_cases hj1 : j < k - 1
          · rw [dite_eq_left hj1,
              Equiv.swap_apply_of_ne_of_ne
                (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
              hQrow j hjcard, getElem_append_triple_append hk1 hp_len, dite_eq_left hj1]
          · rw [dite_eq_right hj1]
            by_cases hj2' : j = k - 1
            · rw [dite_eq_left hj2']
              refine e0.trans ?_
              rw [show (⟨j, hjcard⟩ : Fin μ.card) = ⟨k - 1, by omega⟩ from Fin.ext hj2',
                Equiv.swap_apply_left, hQr1]
            · rw [dite_eq_right hj2']
              by_cases hj3 : j = k
              · rw [dite_eq_left hj3]
                refine e1.trans ?_
                rw [show (⟨j, hjcard⟩ : Fin μ.card) = ⟨k, by omega⟩ from Fin.ext hj3,
                  Equiv.swap_apply_right, hQr0]
              · rw [dite_eq_right hj3]
                by_cases hj4 : j = k + 1
                · rw [dite_eq_left hj4]
                  refine e2.trans ?_
                  rw [Equiv.swap_apply_of_ne_of_ne
                      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                      (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
                    show (⟨j, hjcard⟩ : Fin μ.card) = ⟨k + 1, by omega⟩ from Fin.ext hj4, hQr2]
                · rw [dite_eq_right hj4,
                    Equiv.swap_apply_of_ne_of_ne
                      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                      (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
                    hQrow j hjcard, getElem_append_triple_append hk1 hp_len, dite_eq_right hj1,
                    dite_eq_right hj2', dite_eq_right hj3, dite_eq_right hj4]
        · rw [ite_eq_right hcond2]
          obtain ⟨e0, e1, e2⟩ := hc3 hcond1 hcond2
          rw [hQrow j hjcard, getElem_append_triple_append hk1 hp_len]
          split_ifs
          · rfl
          · exact e0
          · exact e1
          · exact e2
          · rfl
  have hv'_eq := permDualEquiv_symm_eq k hk1 hk2 w
  change v' = _ at hv'_eq
  split_ifs at hv'_eq with hcase1 hcase2
  · have hv'_split : List.ofFn v' = p ++ [a, c, b] ++ s := by
      have hp' : (List.ofFn v').take (k - 1) = p := take_ofFn_eq fun j hj => by
        rw [hv'_eq, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      have hs' : (List.ofFn v').drop (k + 2) = s := drop_ofFn_eq fun j hj => by
        rw [hv'_eq, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      have ha' : v' i₀ = a := by
        rw [hv'_eq, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega)]
      have hb' : v' i₁ = c := by rw [hv'_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have hc' : v' i₂ = b := by rw [hv'_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      rw [ofFn_split_triple v' hk1 hk2, hp', hs', ha', hb', hc']
    rcases hcase1 with ⟨hba, hac'⟩ | ⟨hca, hab'⟩
    · obtain ⟨hins, hr2, hr1⟩ := rowInsert_knuth_yxz (x := b) (y := a) (z := c) hba hac'.le hPtab
      have hr01 : r₀ < r₁ := rowInsertIndex_lt_of_lt hba
      have hr20 : r₂ ≤ r₀ :=
        le_of_eq_of_le hr2 (rowInsertIndex_le_of_le hPtab.sortedLE hac'.le)
      exact hfinish a c b r₀ r₂ r₁ hv'_split hins.symm rfl hr2.symm hr1.symm
        (fun _ => ⟨rfl, rfl, rfl⟩) (fun hn _ => absurd (Or.inl ⟨hr01, hr20⟩) hn)
        (fun hn _ => absurd (Or.inl ⟨hr01, hr20⟩) hn)
    · obtain ⟨hins, hr2, hr1⟩ := rowInsert_knuth_yxz (x := c) (y := a) (z := b) hca hab'.le hPtab
      have hr10 : r₁ ≤ r₀ := rowInsertIndex_le_of_le hPtab.sortedLE hab'.le
      have hr02 : r₀ < r₂ := by
        change rowInsertIndex a P < rowInsertIndex c (rowInsert b (rowInsert a P))
        rw [← hr1]
        exact rowInsertIndex_lt_of_lt hca
      exact hfinish a c b r₀ r₂ r₁ hv'_split hins rfl hr1 hr2
        (fun _ => ⟨rfl, rfl, rfl⟩) (fun hn _ => absurd (Or.inr ⟨hr02, hr10⟩) hn)
        (fun hn _ => absurd (Or.inr ⟨hr02, hr10⟩) hn)
  · have hv'_split : List.ofFn v' = p ++ [b, a, c] ++ s := by
      have hp' : (List.ofFn v').take (k - 1) = p := take_ofFn_eq fun j hj => by
        rw [hv'_eq, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      have hs' : (List.ofFn v').drop (k + 2) = s := drop_ofFn_eq fun j hj => by
        rw [hv'_eq, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      have ha' : v' i₀ = b := by rw [hv'_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have hb' : v' i₁ = a := by rw [hv'_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hc' : v' i₂ = c := by
        rw [hv'_eq, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; dsimp [i₂] at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp [i₂] at this; omega)]
      rw [ofFn_split_triple v' hk1 hk2, hp', hs', ha', hb', hc']
    rcases hcase2 with ⟨hac', hcb⟩ | ⟨hbc', hca⟩
    · obtain ⟨hins, hite⟩ := rowInsert_knuth_xzy (x := a) (y := c) (z := b) hac'.le hcb hPtab
      have hr10 : r₁ ≤ r₀ := rowInsertIndex_le_of_le hPtab.sortedLE (hac'.trans hcb).le
      have hr12 : r₁ < r₂ := rowInsertIndex_lt_of_lt hcb
      split_ifs at hite with hcmp
      · obtain ⟨e0, e1, e2⟩ := hite
        exact hfinish b a c r₀ r₂ r₁ hv'_split hins.symm e0 e1 e2
          (fun _ => ⟨rfl, rfl, rfl⟩) (fun hn _ => absurd (Or.inr ⟨hcmp, hr10⟩) hn)
          (fun hn _ => absurd (Or.inr ⟨hcmp, hr10⟩) hn)
      · obtain ⟨e0, e1, e2⟩ := hite
        have hr20 : r₂ ≤ r₀ := Nat.le_of_not_lt hcmp
        exact hfinish b a c r₁ r₀ r₂ hv'_split hins.symm e0 e1 e2
          (fun h1 => by omega) (fun _ _ => ⟨rfl, rfl, rfl⟩)
          (fun _ hn => absurd (Or.inl ⟨hr20, hr12⟩) hn)
    · obtain ⟨hins, hite⟩ := rowInsert_knuth_xzy (x := b) (y := c) (z := a) hbc'.le hca hPtab
      have hr10_b : rowInsertIndex a (rowInsert b P) ≤ rowInsertIndex b P :=
        rowInsertIndex_le_of_le hPtab.sortedLE (hbc'.trans hca).le
      have hr12_b : rowInsertIndex a (rowInsert b P) <
          rowInsertIndex c (rowInsert a (rowInsert b P)) := rowInsertIndex_lt_of_lt hca
      split_ifs at hite with hcmp
      · obtain ⟨e0, e1, e2⟩ := hite
        have hr01 : r₀ < r₁ := by
          change rowInsertIndex a P < rowInsertIndex b (rowInsert a P)
          rw [e0, e1]; exact hcmp
        have hr20 : r₂ ≤ r₀ := by
          change rowInsertIndex c (rowInsert b (rowInsert a P)) ≤ rowInsertIndex a P
          rw [e2, e0]; exact hr10_b
        exact hfinish b a c r₀ r₂ r₁ hv'_split hins e0.symm e2.symm e1.symm
          (fun _ => ⟨rfl, rfl, rfl⟩) (fun hn _ => absurd (Or.inl ⟨hr01, hr20⟩) hn)
          (fun hn _ => absurd (Or.inl ⟨hr01, hr20⟩) hn)
      · obtain ⟨e0, e1, e2⟩ := hite
        have hr21 : r₂ ≤ r₁ := by
          change rowInsertIndex c (rowInsert b (rowInsert a P)) ≤ rowInsertIndex b (rowInsert a P)
          rw [e2, e1]; exact Nat.le_of_not_lt hcmp
        have hr02 : r₀ < r₂ := by
          change rowInsertIndex a P < rowInsertIndex c (rowInsert b (rowInsert a P))
          rw [e0, e2]; exact hr12_b
        exact hfinish b a c r₁ r₀ r₂ hv'_split hins e1.symm e0.symm e2.symm
          (fun h1 => by omega) (fun _ _ => ⟨rfl, rfl, rfl⟩)
          (fun _ hn => absurd (Or.inr ⟨hr21, hr02⟩) hn)
  · have hmono : (a < b ∧ b < c) ∨ (c < b ∧ b < a) := by
      rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · rcases lt_or_gt_of_ne hac with h3 | h3
        · exact absurd (Or.inl ⟨h3, h2⟩) hcase2
        · exact absurd (Or.inr ⟨h3, h1⟩) hcase1
      · rcases lt_or_gt_of_ne hac with h3 | h3
        · exact absurd (Or.inl ⟨h1, h3⟩) hcase1
        · exact absurd (Or.inr ⟨h2, h3⟩) hcase2
      · exact Or.inr ⟨h2, h1⟩
    have hrmono : (r₂ ≤ r₁ ∧ r₁ ≤ r₀) ∨ (r₀ < r₁ ∧ r₁ < r₂) := by
      rcases hmono with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨rowInsertIndex_le_of_le (hPtab.rowInsert a).sortedLE h2.le,
          rowInsertIndex_le_of_le hPtab.sortedLE h1.le⟩
      · exact Or.inr ⟨rowInsertIndex_lt_of_lt h2, rowInsertIndex_lt_of_lt h1⟩
    exact hfinish a b c r₀ r₁ r₂ (by rw [hv'_eq]; exact hv_split) rfl rfl rfl rfl
      (fun h1 => by omega) (fun _ h2 => by omega) (fun _ _ => ⟨rfl, rfl, rfl⟩)

/-- Elementary Knuth moves leave the word-level Robinson--Schensted insertion tableau invariant. -/
@[simp]
theorem robinsonSchensted_fst_permDualEquiv_symm {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n)
    (w : Equiv.Perm (Fin n)) :
    (robinsonSchensted (List.ofFn (permDualEquiv k hk1 hk2 w).symm)).1 =
      (robinsonSchensted (List.ofFn w.symm)).1 := by
  have h := congrArg (fun x => x.2.1.toRows.map (List.map Fin.val))
    (rsk_permDualEquiv_symm k hk1 hk2 w)
  simp only [Equiv.Perm.map_val_toRows_rsk_apply] at h
  exact (List.map_injective_iff.mpr (List.map_injective_iff.mpr Fin.val_injective)) h

/-- Iterated RSK compatibility: applying a sequence of dual equivalence involutions `permDualWord`
to `w` preserves the shape and insertion tableau of `TauCeti.rsk n w.symm` and applies
`sytDualWord` to its recording tableau. -/
theorem rsk_permDualWord_symm {n : ℕ} (ls : List ℕ) (w : Equiv.Perm (Fin n)) :
    rsk n (permDualWord ls w).symm =
      ⟨(rsk n w.symm).1,
        (rsk n w.symm).2.1,
        sytDualWord ls (rsk n w.symm).2.2⟩ := by
  induction ls generalizing w with
  | nil => simp
  | cons k ls ih =>
    simp only [permDualWord_cons, sytDualWord_cons]
    have hcard : (YoungDiagram.ofPartition (rsk n w.symm).1).card = n :=
      YoungDiagram.card_ofPartition _
    by_cases hk : 1 ≤ k ∧ k + 1 < n
    · rw [dite_eq_left hk, dite_eq_left (by omega : 1 ≤ k ∧ k + 1 < _)]
      rw [ih (permDualEquiv k hk.1 hk.2 w), rsk_permDualEquiv_symm k hk.1 hk.2 w]
    · rw [dite_eq_right hk, dite_eq_right (by omega : ¬ (1 ≤ k ∧ k + 1 < _))]
      exact ih w

/-- Applying any sequence of dual equivalence involutions leaves the word-level insertion tableau
of `w.symm` invariant. -/
@[simp]
theorem robinsonSchensted_fst_permDualWord_symm {n : ℕ} (ls : List ℕ) (w : Equiv.Perm (Fin n)) :
    (robinsonSchensted (List.ofFn (permDualWord ls w).symm)).1 =
      (robinsonSchensted (List.ofFn w.symm)).1 := by
  have h := congrArg (fun x => x.2.1.toRows.map (List.map Fin.val))
    (rsk_permDualWord_symm ls w)
  simp only [Equiv.Perm.map_val_toRows_rsk_apply] at h
  exact (List.map_injective_iff.mpr (List.map_injective_iff.mpr Fin.val_injective)) h

private theorem rowWord_eqRec {μ ν : YoungDiagram} (h : μ = ν) (T : StandardYoungTableau μ) :
    (h ▸ T : StandardYoungTableau ν).rowWord = T.rowWord := by
  subst h; rfl

/-- Top-color minimality on permutations: if `w₁.symm` and `w₂.symm` have the same
Robinson--Schensted insertion tableau, then `w₁` and `w₂` are connected by a sequence of
elementary dual equivalence involutions using the top color `n - 2` at most once. -/
theorem permDualEquiv_top_minimal {n : ℕ} {w₁ w₂ : Equiv.Perm (Fin n)}
    (hP : (robinsonSchensted (List.ofFn w₁.symm)).1 =
      (robinsonSchensted (List.ofFn w₂.symm)).1) :
    ∃ ls : List ℕ, (∀ k ∈ ls, 1 ≤ k ∧ k + 1 < n) ∧
      ls.count (n - 2) ≤ 1 ∧ permDualWord ls w₁ = w₂ := by
  have hrowLens : (YoungDiagram.ofPartition (rsk n w₁.symm).1).rowLens =
      (YoungDiagram.ofPartition (rsk n w₂.symm).1).rowLens := by
    rw [Equiv.Perm.rowLens_ofPartition_rsk_apply, Equiv.Perm.rowLens_ofPartition_rsk_apply, hP]
  have hμ : (rsk n w₂.symm).1 = (rsk n w₁.symm).1 :=
    YoungDiagram.ofPartition_injective
      (YoungDiagram.equivListRowLens.injective (Subtype.ext hrowLens.symm))
  have hD : YoungDiagram.ofPartition (rsk n w₂.symm).1 =
      YoungDiagram.ofPartition (rsk n w₁.symm).1 := congrArg YoungDiagram.ofPartition hμ
  have hcard : (YoungDiagram.ofPartition (rsk n w₁.symm).1).card = n :=
    YoungDiagram.card_ofPartition _
  let Q₂ : StandardYoungTableau (YoungDiagram.ofPartition (rsk n w₁.symm).1) :=
    hD ▸ (rsk n w₂.symm).2.2
  obtain ⟨ls, hls, hcnt, hQeq⟩ :=
    sytDualEquiv_top_minimal (YoungDiagram.ofPartition (rsk n w₁.symm).1)
      (rsk n w₁.symm).2.2 Q₂
  refine ⟨ls, fun k hk => ⟨(hls k hk).1, hcard ▸ (hls k hk).2⟩, hcard ▸ hcnt, ?_⟩
  apply Equiv.symm_bijective.injective
  apply (rsk n).injective
  rw [rsk_permDualWord_symm, hQeq]
  apply rsk_sigma_ext
  · simp only [Equiv.Perm.map_val_toRows_rsk_apply, hP]
  · exact rowWord_eqRec hD (rsk n w₂.symm).2.2

/-- Orbit characterization of Haiman's dual equivalence on `Equiv.Perm (Fin n)`: two permutations
are connected by elementary dual equivalence involutions if and only if their inverses have the
same Robinson--Schensted insertion tableau. -/
theorem exists_permDualWord_eq_iff_robinsonSchensted_fst_eq {n : ℕ}
    (w₁ w₂ : Equiv.Perm (Fin n)) :
    (∃ ls : List ℕ, (∀ k ∈ ls, 1 ≤ k ∧ k + 1 < n) ∧ permDualWord ls w₁ = w₂) ↔
      (robinsonSchensted (List.ofFn w₁.symm)).1 =
        (robinsonSchensted (List.ofFn w₂.symm)).1 := by
  constructor
  · rintro ⟨ls, _, rfl⟩
    exact (robinsonSchensted_fst_permDualWord_symm ls w₁).symm
  · intro hP
    obtain ⟨ls, hls, _, heq⟩ := permDualEquiv_top_minimal hP
    exact ⟨ls, hls, heq⟩

end RSKBridge

/-! ### Window standardization and full interval minimality -/

section IntervalMinimality

private def windowSet {n : ℕ} (h i : ℕ) (hh : 1 ≤ h) (hhi : h ≤ i) (hi : i + 1 < n)
    (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin (i - h + 3) => w.symm ⟨h - 1 + j.val, by omega⟩

private theorem card_windowSet {n : ℕ} (h i : ℕ) (hh : 1 ≤ h) (hhi : h ≤ i) (hi : i + 1 < n)
    (w : Equiv.Perm (Fin n)) : (windowSet h i hh hhi hi w).card = i - h + 3 := by
  unfold windowSet
  rw [Finset.card_image_of_injective _ (fun j₁ j₂ hj => Fin.ext (by
    have := congrArg Fin.val (w.symm.injective hj)
    dsimp at this; omega)), Finset.card_fin]

private theorem mem_windowSet {n : ℕ} (h i : ℕ) (hh : 1 ≤ h) (hhi : h ≤ i) (hi : i + 1 < n)
    (w : Equiv.Perm (Fin n)) (j : Fin (i - h + 3)) :
    w.symm ⟨h - 1 + j.val, by omega⟩ ∈ windowSet h i hh hhi hi w :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

private noncomputable def windowPermInv {n : ℕ} (h i : ℕ) (hh : 1 ≤ h) (hhi : h ≤ i)
    (hi : i + 1 < n) (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (i - h + 3)) :=
  Equiv.ofBijective
    (fun j => ((windowSet h i hh hhi hi w).orderIsoOfFin (card_windowSet h i hh hhi hi w)).symm
      ⟨w.symm ⟨h - 1 + j.val, by omega⟩, mem_windowSet h i hh hhi hi w j⟩)
    ((Finite.injective_iff_bijective).mp fun j₁ j₂ hj => by
      have h1 := congrArg Subtype.val
        (((windowSet h i hh hhi hi w).orderIsoOfFin (card_windowSet h i hh hhi hi w)).symm.injective
          hj)
      have h2 := congrArg Fin.val (w.symm.injective h1)
      exact Fin.ext (by dsimp at h2; omega))

private noncomputable def windowPerm {n : ℕ} (h i : ℕ) (hh : 1 ≤ h) (hhi : h ≤ i)
    (hi : i + 1 < n) (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (i - h + 3)) :=
  (windowPermInv h i hh hhi hi w).symm

private theorem windowPerm_symm_apply {n : ℕ} (h i : ℕ) (hh : 1 ≤ h) (hhi : h ≤ i)
    (hi : i + 1 < n) (w : Equiv.Perm (Fin n)) (j : Fin (i - h + 3)) :
    (windowPerm h i hh hhi hi w).symm j =
      ((windowSet h i hh hhi hi w).orderIsoOfFin (card_windowSet h i hh hhi hi w)).symm
        ⟨w.symm ⟨h - 1 + j.val, by omega⟩, mem_windowSet h i hh hhi hi w j⟩ := by
  simp [windowPerm, windowPermInv]

private theorem windowPerm_symm_lt_iff {n : ℕ} (h i : ℕ) (hh : 1 ≤ h) (hhi : h ≤ i)
    (hi : i + 1 < n) (w : Equiv.Perm (Fin n)) (j₁ j₂ : Fin (i - h + 3)) :
    (windowPerm h i hh hhi hi w).symm j₁ < (windowPerm h i hh hhi hi w).symm j₂ ↔
      w.symm ⟨h - 1 + j₁.val, by omega⟩ < w.symm ⟨h - 1 + j₂.val, by omega⟩ := by
  rw [windowPerm_symm_apply, windowPerm_symm_apply, OrderIso.lt_iff_lt]
  exact Subtype.mk_lt_mk

private theorem orderIsoOfFin_symm_eq_of_val {α : Type*} [LinearOrder α] {m : ℕ}
    {s t : Finset α} (hst : s = t) (hs : s.card = m) (ht : t.card = m)
    {x y : α} (hx : x ∈ s) (hy : y ∈ t) (hxy : x = y) :
    (s.orderIsoOfFin hs).symm ⟨x, hx⟩ = (t.orderIsoOfFin ht).symm ⟨y, hy⟩ := by
  subst hst; subst hxy; rfl

private theorem eq_of_orderIsoOfFin_symm_eq {α : Type*} [LinearOrder α] {m : ℕ}
    {s t : Finset α} (hst : s = t) (hs : s.card = m) (ht : t.card = m)
    {x y : α} (hx : x ∈ s) (hy : y ∈ t)
    (heq : (s.orderIsoOfFin hs).symm ⟨x, hx⟩ = (t.orderIsoOfFin ht).symm ⟨y, hy⟩) :
    x = y := by
  subst hst
  exact congrArg Subtype.val ((s.orderIsoOfFin hs).symm.injective heq)

private theorem permDualEquiv_symm_eq_of_outside {n : ℕ} {h i k : ℕ} (hh : 1 ≤ h)
    (hi : i + 1 < n) (hkh : h ≤ k) (hki : k ≤ i)
    (w : Equiv.Perm (Fin n)) {a : Fin n} (ha : a.val < h - 1 ∨ i + 1 < a.val) :
    (permDualEquiv k (by omega) (by omega) w).symm a = w.symm a := by
  rw [permDualEquiv_symm_eq]
  split_ifs
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
  · rfl

private theorem windowSet_permDualEquiv {n : ℕ} {h i k : ℕ} (hh : 1 ≤ h)
    (hhi : h ≤ i) (hi : i + 1 < n) (hkh : h ≤ k) (hki : k ≤ i)
    (w : Equiv.Perm (Fin n)) :
    windowSet h i hh hhi hi (permDualEquiv k (by omega) (by omega) w) =
      windowSet h i hh hhi hi w := by
  have hswap_in : ∀ (a b : Fin n),
      (h - 1 ≤ a.val ∧ a.val ≤ i + 1) → (h - 1 ≤ b.val ∧ b.val ≤ i + 1) →
      ∀ j : Fin (i - h + 3),
        h - 1 ≤ (Equiv.swap a b ⟨h - 1 + j.val, by omega⟩).val ∧
          (Equiv.swap a b ⟨h - 1 + j.val, by omega⟩).val ≤ i + 1 := fun a b ha hb j => by
    by_cases hja : (⟨h - 1 + j.val, by omega⟩ : Fin n) = a
    · rw [hja, Equiv.swap_apply_left]; exact hb
    · by_cases hjb : (⟨h - 1 + j.val, by omega⟩ : Fin n) = b
      · rw [hjb, Equiv.swap_apply_right]; exact ha
      · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]; dsimp; omega
  have hperm_step : ∀ (a b : Fin n),
      (h - 1 ≤ a.val ∧ a.val ≤ i + 1) → (h - 1 ≤ b.val ∧ b.val ≤ i + 1) →
      (Finset.univ.image fun j : Fin (i - h + 3) =>
        (w.symm * Equiv.swap a b) ⟨h - 1 + j.val, by omega⟩) =
      windowSet h i hh hhi hi w := fun a b ha hb => by
    ext x
    simp only [windowSet, Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨j, rfl⟩
      have hy := hswap_in a b ha hb j
      refine ⟨⟨(Equiv.swap a b ⟨h - 1 + j.val, by omega⟩).val - (h - 1), by omega⟩,
        congrArg w.symm (Fin.ext (by dsimp; omega))⟩
    · rintro ⟨j, rfl⟩
      have hy := hswap_in a b ha hb j
      refine ⟨⟨(Equiv.swap a b ⟨h - 1 + j.val, by omega⟩).val - (h - 1), by omega⟩, ?_⟩
      have hy' : (⟨h - 1 + ((Equiv.swap a b ⟨h - 1 + j.val, by omega⟩).val - (h - 1)),
          by omega⟩ : Fin n) = Equiv.swap a b ⟨h - 1 + j.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hy', Equiv.swap_apply_self]
  unfold windowSet
  rw [permDualEquiv_symm_eq]
  split_ifs
  · exact hperm_step ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  · exact hperm_step ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  · rfl

private theorem windowPerm_permDualEquiv {n : ℕ} {h i k : ℕ} (hh : 1 ≤ h)
    (hhi : h ≤ i) (hi : i + 1 < n) (hkh : h ≤ k) (hki : k ≤ i)
    (w : Equiv.Perm (Fin n)) :
    windowPerm h i hh hhi hi (permDualEquiv k (by omega) (by omega) w) =
      permDualEquiv (k - (h - 1)) (by omega) (by omega) (windowPerm h i hh hhi hi w) := by
  apply Equiv.symm_bijective.injective
  ext j
  have hws := windowSet_permDualEquiv hh hhi hi hkh hki w
  have hk0 : (⟨h - 1 + (k - (h - 1) - 1), by omega⟩ : Fin n) = ⟨k - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hk1 : (⟨h - 1 + (k - (h - 1)), by omega⟩ : Fin n) = ⟨k, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hk2 : (⟨h - 1 + (k - (h - 1) + 1), by omega⟩ : Fin n) = ⟨k + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hswap_shift : ∀ (a b : Fin n) (a' b' : Fin (i - h + 3)),
      a.val = h - 1 + a'.val → b.val = h - 1 + b'.val →
      Equiv.swap a b ⟨h - 1 + j.val, by omega⟩ =
        ⟨h - 1 + (Equiv.swap a' b' j).val, by omega⟩ := fun a b a' b' ha hb => by
    apply Fin.ext; dsimp only
    by_cases hja : j = a'
    · subst hja
      rw [Equiv.swap_apply_left, show (⟨h - 1 + j.val, by omega⟩ : Fin n) = a from
        Fin.ext ha.symm, Equiv.swap_apply_left, hb]
    · by_cases hjb : j = b'
      · subst hjb
        rw [Equiv.swap_apply_right, show (⟨h - 1 + j.val, by omega⟩ : Fin n) = b from
          Fin.ext hb.symm, Equiv.swap_apply_right, ha]
      · rw [Equiv.swap_apply_of_ne_of_ne hja hjb,
          Equiv.swap_apply_of_ne_of_ne
            (fun h => hja (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
            (fun h => hjb (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))]
  rw [windowPerm_symm_apply]
  conv_rhs => rw [permDualEquiv_symm_eq]
  simp only [windowPerm_symm_lt_iff, hk0, hk1, hk2]
  have hsym := permDualEquiv_symm_eq k (by omega) (by omega) w
  split_ifs at hsym ⊢
  · rw [Equiv.Perm.mul_apply, windowPerm_symm_apply]
    exact congrArg Fin.val (orderIsoOfFin_symm_eq_of_val hws _ _ _ _ (by
      rw [hsym, Equiv.Perm.mul_apply,
        hswap_shift ⟨k, by omega⟩ ⟨k + 1, by omega⟩
          ⟨k - (h - 1), by omega⟩ ⟨k - (h - 1) + 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega)]))
  · rw [Equiv.Perm.mul_apply, windowPerm_symm_apply]
    exact congrArg Fin.val (orderIsoOfFin_symm_eq_of_val hws _ _ _ _ (by
      rw [hsym, Equiv.Perm.mul_apply,
        hswap_shift ⟨k - 1, by omega⟩ ⟨k, by omega⟩
          ⟨k - (h - 1) - 1, by omega⟩ ⟨k - (h - 1), by omega⟩
          (by dsimp; omega) (by dsimp; omega)]))
  · rw [windowPerm_symm_apply]
    exact congrArg Fin.val (orderIsoOfFin_symm_eq_of_val hws _ _ _ _ (by rw [hsym]))

private theorem windowPerm_permDualWord {n : ℕ} {h i : ℕ} (hh : 1 ≤ h) (hhi : h ≤ i)
    (hi : i + 1 < n) (ls : List ℕ) (hls : ∀ k ∈ ls, h ≤ k ∧ k ≤ i)
    (w : Equiv.Perm (Fin n)) :
    windowPerm h i hh hhi hi (permDualWord ls w) =
        permDualWord (ls.map (· - (h - 1))) (windowPerm h i hh hhi hi w) ∧
      windowSet h i hh hhi hi (permDualWord ls w) = windowSet h i hh hhi hi w ∧
      (∀ a : Fin n, a.val < h - 1 ∨ i + 1 < a.val →
        (permDualWord ls w).symm a = w.symm a) := by
  induction ls generalizing w with
  | nil => exact ⟨by simp, by simp, fun _ _ => by simp⟩
  | cons k ls ih =>
    have hk := hls k List.mem_cons_self
    have hls' : ∀ j ∈ ls, h ≤ j ∧ j ≤ i := fun j hj => hls j (List.mem_cons_of_mem _ hj)
    simp only [permDualWord_cons, List.map_cons,
      dite_eq_left (⟨by omega, by omega⟩ : 1 ≤ k ∧ k + 1 < n),
      dite_eq_left (⟨by omega, by omega⟩ : 1 ≤ k - (h - 1) ∧ k - (h - 1) + 1 < i - h + 3)]
    obtain ⟨hwp, hws, hout⟩ := ih hls' (permDualEquiv k (by omega) (by omega) w)
    refine ⟨?_, ?_, fun a ha => ?_⟩
    · rw [hwp, windowPerm_permDualEquiv hh hhi hi hk.1 hk.2]
    · rw [hws, windowSet_permDualEquiv hh hhi hi hk.1 hk.2]
    · rw [hout a ha, permDualEquiv_symm_eq_of_outside hh hi hk.1 hk.2 w ha]

private theorem eq_of_windowPerm_eq {n : ℕ} {h i : ℕ} (hh : 1 ≤ h) (hhi : h ≤ i)
    (hi : i + 1 < n) {w₁ w₂ : Equiv.Perm (Fin n)}
    (hws : windowSet h i hh hhi hi w₁ = windowSet h i hh hhi hi w₂)
    (hout : ∀ a : Fin n, a.val < h - 1 ∨ i + 1 < a.val → w₁.symm a = w₂.symm a)
    (hwp : windowPerm h i hh hhi hi w₁ = windowPerm h i hh hhi hi w₂) :
    w₁ = w₂ := by
  apply Equiv.symm_bijective.injective
  ext a
  by_cases ha : a.val < h - 1 ∨ i + 1 < a.val
  · exact congrArg Fin.val (hout a ha)
  · set j : Fin (i - h + 3) := ⟨a.val - (h - 1), by omega⟩
    have hj : (⟨h - 1 + j.val, by omega⟩ : Fin n) = a := Fin.ext (by dsimp [j]; omega)
    have heq := congrArg (fun e : Equiv.Perm (Fin (i - h + 3)) => e.symm j) hwp
    rw [windowPerm_symm_apply, windowPerm_symm_apply] at heq
    have hval := eq_of_orderIsoOfFin_symm_eq hws (card_windowSet h i hh hhi hi w₁)
      (card_windowSet h i hh hhi hi w₂)
      (mem_windowSet h i hh hhi hi w₁ j)
      (mem_windowSet h i hh hhi hi w₂ j) heq
    rw [hj] at hval
    exact congrArg Fin.val hval

/-- Full interval minimality on permutations: if `w₁` and `w₂` are connected by a sequence of
Haiman's elementary dual equivalence involutions in the color interval `{h, …, i}`, then they are
connected by a sequence in `{h, …, i}` using the top color `i` at most once. -/
theorem permDualEquiv_interval_minimal {n : ℕ} {h i : ℕ} (hh : 1 ≤ h) (hhi : h ≤ i)
    (hi : i + 1 < n) {w₁ w₂ : Equiv.Perm (Fin n)}
    (hconn : ∃ ls : List ℕ, (∀ k ∈ ls, h ≤ k ∧ k ≤ i) ∧ permDualWord ls w₁ = w₂) :
    ∃ ls' : List ℕ, (∀ k ∈ ls', h ≤ k ∧ k ≤ i) ∧ ls'.count i ≤ 1 ∧
      permDualWord ls' w₁ = w₂ := by
  obtain ⟨ls, hls, rfl⟩ := hconn
  obtain ⟨hwp, hws, hout⟩ := windowPerm_permDualWord hh hhi hi ls hls w₁
  have hP : (robinsonSchensted (List.ofFn (windowPerm h i hh hhi hi w₁).symm)).1 =
      (robinsonSchensted (List.ofFn (windowPerm h i hh hhi hi (permDualWord ls w₁)).symm)).1 := by
    rw [hwp, robinsonSchensted_fst_permDualWord_symm]
  obtain ⟨ls₀, hls₀, hcnt₀, heq₀⟩ := permDualEquiv_top_minimal hP
  refine ⟨ls₀.map (· + (h - 1)), ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
    have := hls₀ k' hk'; omega
  · have hcount : (ls₀.map (· + (h - 1))).count i = ls₀.count (i - h + 3 - 2) := by
      have hiff : ∀ k' : ℕ, (k' + (h - 1) == i) = (k' == i - h + 3 - 2) := fun k' => by
        simp only [beq_eq_beq]; omega
      rw [List.count, List.count, List.countP_map]
      exact congrArg (fun p => List.countP p ls₀) (funext hiff)
    rw [hcount]; exact hcnt₀
  · have hls' : ∀ k ∈ ls₀.map (· + (h - 1)), h ≤ k ∧ k ≤ i := fun k hk => by
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
      have := hls₀ k' hk'; omega
    obtain ⟨hwp', hws', hout'⟩ := windowPerm_permDualWord hh hhi hi _ hls' w₁
    apply eq_of_windowPerm_eq hh hhi hi (hws'.trans hws.symm)
      (fun a ha => (hout' a ha).trans (hout a ha).symm)
    have hmap : (ls₀.map (· + (h - 1))).map (· - (h - 1)) = ls₀ := by
      rw [List.map_map]
      exact List.map_id'' (fun k' => Nat.add_sub_cancel k' (h - 1)) ls₀
    rw [hwp', hmap, heq₀]

/-- Full interval minimality on standard Young tableaux: if `T₁` and `T₂` of the same straight
shape `μ` are connected by a sequence of Haiman's elementary dual equivalence involutions in the
color interval `{h, …, i}`, then they are connected by a sequence in `{h, …, i}` using the top
color `i` at most once. -/
theorem sytDualEquiv_interval_minimal {μ : YoungDiagram} {h i : ℕ} (hh : 1 ≤ h) (hhi : h ≤ i)
    (hi : i + 1 < μ.card) {T₁ T₂ : StandardYoungTableau μ}
    (hconn : ∃ ls : List ℕ, (∀ k ∈ ls, h ≤ k ∧ k ≤ i) ∧ sytDualWord ls T₁ = T₂) :
    ∃ ls' : List ℕ, (∀ k ∈ ls', h ≤ k ∧ k ≤ i) ∧ ls'.count i ≤ 1 ∧
      sytDualWord ls' T₁ = T₂ := by
  obtain ⟨ls, hls, rfl⟩ := hconn
  obtain ⟨ls', hls', hcnt, heq⟩ := permDualEquiv_interval_minimal hh hhi hi
    ⟨ls, hls, (permDualWord_sytReadingWord ls T₁).symm⟩
  rw [← permDualWord_sytReadingWord] at heq
  exact ⟨ls', hls', hcnt, sytReadingWord_injective heq⟩

end IntervalMinimality

/-! ### Concrete interval minimality witnesses -/

section Witnesses

private theorem permDualWord_symm_eq_of_lt {n : ℕ} (ls : List ℕ) (w : Equiv.Perm (Fin n))
    {x : Fin n} (hx : ∀ k ∈ ls, k + 1 < x.val) :
    (permDualWord ls w).symm x = w.symm x := by
  induction ls generalizing w with
  | nil => simp
  | cons k ls ih =>
    have hk := hx k List.mem_cons_self
    simp only [permDualWord_cons]
    split_ifs with hkn
    · rw [ih _ (fun j hj => hx j (List.mem_cons_of_mem _ hj)), permDualEquiv_symm_eq]
      split_ifs
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      · rfl
    · exact ih _ (fun j hj => hx j (List.mem_cons_of_mem _ hj))

/-- Concrete sharpness witness for `permDualEquiv_interval_minimal` on `Equiv.Perm (Fin 5)` with
the proper color interval `h = 2, i = 3`: there exist permutations `w₁, w₂` connected in `{2, 3}`
by a sequence using color `3` exactly once, and every connecting sequence in `{2, 3}` must use
color `3` at least once. -/
theorem permDualEquiv_interval_minimal_witness :
    ∃ w₁ w₂ : Equiv.Perm (Fin 5),
      (∃ ls : List ℕ, (∀ k ∈ ls, 2 ≤ k ∧ k ≤ 3) ∧ ls.count 3 = 1 ∧
        permDualWord ls w₁ = w₂) ∧
      (∀ ls : List ℕ, (∀ k ∈ ls, 2 ≤ k ∧ k ≤ 3) → permDualWord ls w₁ = w₂ →
        1 ≤ ls.count 3) := by
  let w₁ : Equiv.Perm (Fin 5) := Equiv.swap 3 4 * Equiv.swap 1 3
  let w₂ : Equiv.Perm (Fin 5) := permDualWord [3, 2] w₁
  refine ⟨w₁, w₂, ⟨[3, 2], by decide, by decide, rfl⟩, fun ls hls heq => ?_⟩
  by_contra hzero
  have hnot3 : 3 ∉ ls := fun hm => hzero (List.count_pos_iff.mpr hm)
  have hfix : (permDualWord ls w₁).symm 4 = w₁.symm 4 :=
    permDualWord_symm_eq_of_lt ls w₁ (fun k hk => by
      have := hls k hk; have : k ≠ 3 := fun h => hnot3 (h ▸ hk); change k + 1 < 4; omega)
  rw [heq] at hfix
  have hw1_symm : ∀ x : Fin 5,
      w₁.symm x = (Equiv.swap (1 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4) x := fun x => by
    simp [w₁, Equiv.Perm.mul_def]
  have hstep3 : (permDualEquiv 3 (by decide) (by decide) w₁).symm 4 = 4 := by
    rw [permDualEquiv_symm_eq]
    have h1 : w₁.symm ⟨3, by decide⟩ < w₁.symm ⟨2, by decide⟩ ∧
        w₁.symm ⟨2, by decide⟩ < w₁.symm ⟨4, by decide⟩ ∨
        w₁.symm ⟨4, by decide⟩ < w₁.symm ⟨2, by decide⟩ ∧
        w₁.symm ⟨2, by decide⟩ < w₁.symm ⟨3, by decide⟩ := by
      right; simp only [hw1_symm]; decide
    rw [ite_eq_left h1, Equiv.Perm.mul_apply]
    change w₁.symm (Equiv.swap (3 : Fin 5) 4 4) = 4
    rw [Equiv.swap_apply_right, hw1_symm]; decide
  have hw2_4 : w₂.symm 4 = 4 := by
    have hw2_eq : w₂ = permDualWord [2] (permDualEquiv 3 (by decide) (by decide) w₁) := by
      simp [w₂]
    rw [hw2_eq,
      permDualWord_symm_eq_of_lt [2] _ (fun k hk => by simp at hk; change k + 1 < 4; omega)]
    exact hstep3
  have hw1_4 : w₁.symm 4 = 1 := by rw [hw1_symm]; decide
  rw [hw2_4, hw1_4] at hfix
  exact absurd hfix (by decide)

/-- Concrete sharpness witness for `sytDualEquiv_interval_minimal` on the Young diagram `(3, 2)`
of size `5` with color interval `h = 2, i = 3`: there exist standard Young tableaux `T₁, T₂`
connected in `{2, 3}` using color `3` exactly once, and every connecting sequence in `{2, 3}`
must use color `3` at least once. -/
theorem sytDualEquiv_interval_minimal_witness :
    let μ : YoungDiagram := YoungDiagram.ofRowLens [3, 2] (by decide)
    ∃ T₁ T₂ : StandardYoungTableau μ,
      (∃ ls : List ℕ, (∀ k ∈ ls, 2 ≤ k ∧ k ≤ 3) ∧ ls.count 3 = 1 ∧
        sytDualWord ls T₁ = T₂) ∧
      (∀ ls : List ℕ, (∀ k ∈ ls, 2 ≤ k ∧ k ≤ 3) → sytDualWord ls T₁ = T₂ →
        1 ≤ ls.count 3) := by
  intro μ
  have hcells : μ.cells = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, μ, YoungDiagram.mem_ofRowLens, List.length_cons,
      List.length_nil, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases r with _ | _ | r <;> simp <;> omega
  have hcard : μ.card = 5 := by change μ.cells.card = 5; rw [hcells]; decide
  let T₁ : StandardYoungTableau μ := StandardYoungTableau.colSuperstandard μ
  let T₂ : StandardYoungTableau μ := sytDualWord [3, 2] T₁
  refine ⟨T₁, T₂, ⟨[3, 2], by decide, by decide, rfl⟩, fun ls hls heq => ?_⟩
  by_contra hzero
  have hnot3 : 3 ∉ ls := fun hm => hzero (List.count_pos_iff.mpr hm)
  have hread : permDualWord ls (sytReadingWord T₁) = sytReadingWord T₂ := by
    rw [← permDualWord_sytReadingWord, heq]
  have hfix : (sytReadingWord T₂).symm ⟨4, by omega⟩ =
      (sytReadingWord T₁).symm ⟨4, by omega⟩ := by
    rw [← hread, permDualWord_symm_eq_of_lt ls _ (fun k hk => by
      have := hls k hk; have : k ≠ 3 := fun h => hnot3 (h ▸ hk); dsimp; omega)]
  have hmem : ∀ c ∈ ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} : Finset (ℕ × ℕ)), c ∈ μ :=
    fun c hc => by change c ∈ μ.cells; rw [hcells]; exact hc
  have hcl : ∀ j < 2, μ.colLen j = 2 := fun j hj => by
    have hge : 1 < μ.colLen j := by
      rw [← YoungDiagram.mem_iff_lt_colLen]
      exact hmem (1, j) (by rcases j with _ | _ | j <;> simp; omega)
    have hlt : ¬ (2 < μ.colLen j) := by
      rw [← YoungDiagram.mem_iff_lt_colLen]
      intro h2
      have h2' : (2, j) ∈ μ.cells := h2
      rw [hcells] at h2'; simp at h2'
    omega
  have hpos : ∀ (c : ℕ × ℕ) (hc : c ∈ μ) (k : ℕ) (hk : k < μ.card),
      (T₁ ⟨c, hc⟩).val = k → ((sytReadingWord T₁).symm ⟨k, hk⟩).val = sytReadingPos μ c :=
    fun c hc k hk hv => by
      rw [sytReadingWord_symm_apply_val]
      have hsym : (T₁.toTableau.symm ⟨k, hk⟩ : ℕ × ℕ) = c :=
        congrArg Subtype.val ((Equiv.symm_apply_apply T₁.toTableau ⟨c, hc⟩).symm.trans
          (congrArg T₁.toTableau.symm (Fin.ext hv))).symm
      simp only [YoungTableau.rowIndex_def, YoungTableau.colIndex_def, Prod.mk.eta, hsym]
  have hp2 : ((sytReadingWord T₁).symm ⟨2, by omega⟩).val = 3 := by
    rw [hpos (0, 1) (hmem _ (by decide)) 2 (by omega) (by
      rw [StandardYoungTableau.colSuperstandard_apply_val, YoungDiagram.readingIndex_def]
      simp [YoungDiagram.rowLen_transpose, hcl 0 (by decide)])]
    simp only [sytReadingPos_def, hcells]; decide
  have hp3 : ((sytReadingWord T₁).symm ⟨3, by omega⟩).val = 1 := by
    rw [hpos (1, 1) (hmem _ (by decide)) 3 (by omega) (by
      rw [StandardYoungTableau.colSuperstandard_apply_val, YoungDiagram.readingIndex_def]
      simp [YoungDiagram.rowLen_transpose, hcl 0 (by decide)])]
    simp only [sytReadingPos_def, hcells]; decide
  have hp4 : ((sytReadingWord T₁).symm ⟨4, by omega⟩).val = 4 := by
    rw [hpos (0, 2) (hmem _ (by decide)) 4 (by omega) (by
      rw [StandardYoungTableau.colSuperstandard_apply_val, YoungDiagram.readingIndex_def]
      simp [Finset.sum_range_succ, YoungDiagram.rowLen_transpose,
        hcl 0 (by decide), hcl 1 (by decide)])]
    simp only [sytReadingPos_def, hcells]; decide
  have hT2_4 : ((sytReadingWord T₂).symm ⟨4, by omega⟩).val = 1 := by
    have hT2_read : sytReadingWord T₂ =
        permDualWord [2] (permDualEquiv 3 (by decide) (by omega) (sytReadingWord T₁)) := by
      simp only [T₂, permDualWord_sytReadingWord, permDualWord_cons,
        dite_eq_left (⟨by omega, by omega⟩ : 1 ≤ 3 ∧ 3 + 1 < μ.card)]
    rw [hT2_read, permDualWord_symm_eq_of_lt [2] _ (fun k hk => by simp at hk; dsimp; omega),
      permDualEquiv_symm_eq]
    have hcond : (sytReadingWord T₁).symm ⟨3, by omega⟩ < (sytReadingWord T₁).symm ⟨2, by omega⟩ ∧
        (sytReadingWord T₁).symm ⟨2, by omega⟩ < (sytReadingWord T₁).symm ⟨4, by omega⟩ ∨
        (sytReadingWord T₁).symm ⟨4, by omega⟩ < (sytReadingWord T₁).symm ⟨2, by omega⟩ ∧
        (sytReadingWord T₁).symm ⟨2, by omega⟩ < (sytReadingWord T₁).symm ⟨3, by omega⟩ := by
      left; simp only [Fin.lt_def, hp2, hp3, hp4]; decide
    rw [ite_eq_left hcond, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hp3]
  have h1 := congrArg Fin.val hfix
  omega

end Witnesses

end DualEquivalence
