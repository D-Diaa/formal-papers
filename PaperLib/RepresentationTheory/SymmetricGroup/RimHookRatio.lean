/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.MurnaghanNakayama
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Young.SkewRibbonTableau
import TauCeti.Combinatorics.Young.HookLength.Erase
import TauCeti.Combinatorics.Young.StandardTableau.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

/-!
# Exact Hook-Length Degree Ratio Formula for Arbitrary Rim Hooks

This module proves the exact Frame--Robinson--Thrall hook-length degree ratio formula under
arbitrary cell-indexed rim-hook removal on `YoungDiagram` and `Nat.Partition`, together with
standard-tableau degree bounds under top-row erasure. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.SymmetricGroup.shiftRowsDiag`: the Young diagram obtained by
  erasing row `0` and shifting rows `i + 1 ↦ i`.

## Main results

* `PaperLib.RepresentationTheory.SymmetricGroup.prod_hookLength_removeRimHook_mul`,
  `PaperLib.RepresentationTheory.SymmetricGroup.cast_standardCount_removeRimHook_div`,
  `PaperLib.RepresentationTheory.SymmetricGroup.cast_spechtChar_one_removeRimHook_div`:
  exact hook-length product identity and degree ratio formula for `D.removeRimHook x`.
* `PaperLib.RepresentationTheory.SymmetricGroup.card_shiftRowsDiag`,
  `PaperLib.RepresentationTheory.SymmetricGroup.shiftRowsDiag_mono`,
  `PaperLib.RepresentationTheory.SymmetricGroup.standardCount_ge_choose_mul_shiftRowsDiag`,
  `PaperLib.RepresentationTheory.SymmetricGroup.standardCount_le_two_pow_mul_shiftRowsDiag`:
  cardinality, monotonicity, and standard-tableau degree bounds under top-row erasure.

## References

* J. S. Frame, G. de B. Robinson, and R. M. Thrall, *The Hook Graphs of the Symmetric Group*,
  Canad. J. Math. **6** (1954), 316–324. DOI: `10.4153/cjm-1954-030-1`.
* Y. Roichman, *Upper bound on the characters of the symmetric groups*, Invent. Math. **125**
  (1996), 451–485. DOI: `10.1007/s002220050083`.
-/

public section

open scoped BigOperators
open TauCeti (spechtChar standardCount)
open TauCeti.Nat.Partition (singletonSecondRow)
open YoungDiagram (ofPartition)

namespace PaperLib.RepresentationTheory.SymmetricGroup

/-! ### Exact Hook-Length Degree Ratio Formula for Arbitrary Rim Hooks -/

private theorem rowLen_removeRimHook_eq {D : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ D) (i : ℕ) :
    (D.removeRimHook x).rowLen i = if i < x.1 then D.rowLen i
      else if i < x.1 + D.legLength x then D.rowLen (i + 1) - 1
      else if i = x.1 + D.legLength x then x.2 else D.rowLen i := by
  have := YoungDiagram.mem_iff_lt_colLen.mp hx
  rw [YoungDiagram.rowLen_removeRimHook hx, YoungDiagram.removeRimHookRowLen_def,
    YoungDiagram.legLength_def]; split_ifs <;> omega

private theorem colLen_removeRimHook_eq {D : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ D) (j : ℕ) :
    (D.removeRimHook x).colLen j = if j < x.2 then D.colLen j
      else if j < x.2 + D.armLength x then D.colLen (j + 1) - 1
      else if j = x.2 + D.armLength x then x.1 else D.colLen j := by
  have hx' : x.swap ∈ D.transpose := by simpa [YoungDiagram.mem_transpose] using hx
  rw [← YoungDiagram.rowLen_transpose, PaperLib.YoungDiagram.removeRimHook_transpose,
    rowLen_removeRimHook_eq hx' j]
  simp only [YoungDiagram.rowLen_transpose, YoungDiagram.legLength_transpose,
    Prod.fst_swap, Prod.snd_swap, Prod.swap_swap]

private theorem hookLength_removeRimHook_bottom {D : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ D)
    {j : ℕ} (hj : j < x.2) :
    (D.removeRimHook x).hookLength (x.1 + D.legLength x, j) + D.hookLength x =
      D.hookLength (x.1, j) ∧ D.hookLength x < D.hookLength (x.1, j) := by
  have hx_col := YoungDiagram.mem_iff_lt_colLen.mp hx
  have hx_row := YoungDiagram.mem_iff_lt_rowLen.mp hx
  have hcol_j := D.colLen_anti j x.2 hj.le
  have hrow_r : (D.removeRimHook x).rowLen (x.1 + D.legLength x) = x.2 := by
    rw [rowLen_removeRimHook_eq hx]; split_ifs <;> omega
  have hcol_r : (D.removeRimHook x).colLen j = D.colLen j := by
    rw [colLen_removeRimHook_eq hx]; simp only [hj, ↓reduceIte]
  rw [YoungDiagram.legLength_def] at hrow_r
  simp only [YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
    YoungDiagram.legLength_def] at hrow_r hcol_r ⊢; rw [hrow_r, hcol_r]; omega

private theorem hookLength_removeRimHook_right {D : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ D)
    {i : ℕ} (hi : i < x.1) :
    (D.removeRimHook x).hookLength (i, x.2 + D.armLength x) + D.hookLength x =
      D.hookLength (i, x.2) ∧ D.hookLength x < D.hookLength (i, x.2) := by
  have hx' : x.swap ∈ D.transpose := by simpa [YoungDiagram.mem_transpose] using hx
  have h := hookLength_removeRimHook_bottom hx' (j := i) hi
  simp only [YoungDiagram.legLength_transpose, Prod.fst_swap,
    YoungDiagram.hookLength_transpose, Prod.swap_swap] at h
  have hL : (D.removeRimHook x).hookLength (i, x.2 + D.armLength x) =
      (D.transpose.removeRimHook x.swap).hookLength (x.2 + D.armLength x, i) := by
    rw [← PaperLib.YoungDiagram.removeRimHook_transpose, YoungDiagram.hookLength_transpose]; rfl
  rwa [← hL] at h

private def rimHookShiftFwd (x : ℕ × ℕ) (a b : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  if c.1 < x.1 then (if x.2 ≤ c.2 ∧ c.2 < x.2 + a then (c.1, c.2 + 1) else c)
  else if c.1 < x.1 + b then
    (if c.2 < x.2 then (c.1 + 1, c.2) else if c.2 < x.2 + a then (c.1 + 1, c.2 + 1) else c)
  else c

private def rimHookShiftBwd (x : ℕ × ℕ) (a b : ℕ) (d : ℕ × ℕ) : ℕ × ℕ :=
  if d.1 < x.1 then (if x.2 < d.2 ∧ d.2 ≤ x.2 + a then (d.1, d.2 - 1) else d)
  else if d.2 < x.2 then (if x.1 < d.1 ∧ d.1 ≤ x.1 + b then (d.1 - 1, d.2) else d)
  else if d.1 ≤ x.1 + b ∧ d.2 ≤ x.2 + a then (d.1 - 1, d.2 - 1) else d

private def rimHookRestCells (D : YoungDiagram) (x : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (D.removeRimHook x).cells \ (((Finset.range x.2).image fun j ↦ (x.1 + D.legLength x, j)) ∪
    ((Finset.range x.1).image fun i ↦ (i, x.2 + D.armLength x)))

private def diagramRestCells (D : YoungDiagram) (x : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  D.cells \ ((((Finset.Icc x.2 (x.2 + D.armLength x)).image fun j ↦ (x.1, j)) ∪
    ((Finset.Icc (x.1 + 1) (x.1 + D.legLength x)).image fun i ↦ (i, x.2))) ∪
    ((Finset.range x.2).image fun j ↦ (x.1, j)) ∪ ((Finset.range x.1).image fun i ↦ (i, x.2)))

private lemma mem_rimHookRestCells_iff {D : YoungDiagram} {x c : ℕ × ℕ} :
    c ∈ rimHookRestCells D x ↔ c ∈ D.removeRimHook x ∧
      ¬ (c.1 = x.1 + D.legLength x ∧ c.2 < x.2) ∧
      ¬ (c.1 < x.1 ∧ c.2 = x.2 + D.armLength x) := by
  simp only [rimHookRestCells, Finset.mem_sdiff, YoungDiagram.mem_cells, Finset.mem_union,
    Finset.mem_image, Finset.mem_range, not_or]
  refine ⟨fun ⟨hc, h1, h2⟩ ↦ ⟨hc, fun ⟨ha, hb⟩ ↦ h1 ⟨c.2, hb, Prod.ext ha.symm rfl⟩,
    fun ⟨ha, hb⟩ ↦ h2 ⟨c.1, ha, Prod.ext rfl hb.symm⟩⟩, fun ⟨hc, h1, h2⟩ ↦ ⟨hc, ?_, ?_⟩⟩
  · rintro ⟨j, hj, rfl⟩; exact h1 ⟨rfl, hj⟩
  · rintro ⟨i, hi, rfl⟩; exact h2 ⟨hi, rfl⟩

private lemma mem_diagramRestCells_iff {D : YoungDiagram} {x d : ℕ × ℕ} :
    d ∈ diagramRestCells D x ↔ d ∈ D ∧
      ¬ (d.1 = x.1 ∧ d.2 ≤ x.2 + D.armLength x) ∧
      ¬ (d.2 = x.2 ∧ d.1 ≤ x.1 + D.legLength x) := by
  simp only [diagramRestCells, Finset.mem_sdiff, YoungDiagram.mem_cells, Finset.mem_union,
    Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
  refine ⟨fun ⟨hd, hn⟩ ↦ ⟨hd, fun ⟨h1, h2⟩ ↦ hn ?_, fun ⟨h1, h2⟩ ↦ hn ?_⟩,
    fun ⟨hd, h1, h2⟩ ↦ ⟨hd, by
      rintro (((⟨j, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨i, _, rfl⟩) <;> simp_all <;> omega⟩⟩
  · by_cases hj : d.2 < x.2
    · exact Or.inl (Or.inr ⟨d.2, hj, Prod.ext h1.symm rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨d.2, ⟨by omega, h2⟩, Prod.ext h1.symm rfl⟩))
  · by_cases hi : d.1 < x.1
    · exact Or.inr ⟨d.1, hi, Prod.ext rfl h1.symm⟩
    · by_cases hi0 : d.1 = x.1
      · exact Or.inl (Or.inl (Or.inl ⟨x.2, ⟨le_rfl, Nat.le_add_right _ _⟩,
          Prod.ext hi0.symm h1.symm⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨d.1, ⟨by omega, h2⟩, Prod.ext rfl h1.symm⟩))

private lemma rimHookRest_bounds {D : YoungDiagram} {x c : ℕ × ℕ} (hx : x ∈ D)
    (hc : c ∈ rimHookRestCells D x) :
    (x.1 ≤ c.1 → c.1 < x.1 + D.legLength x → c.2 < x.2 + D.armLength x) ∧
    (x.1 + D.legLength x ≤ c.1 → x.1 + D.legLength x < c.1 ∧ c.2 < x.2) := by
  obtain ⟨hmem, hnr, _⟩ := mem_rimHookRestCells_iff.mp hc
  have := YoungDiagram.mem_iff_lt_colLen.mp hx; have := YoungDiagram.mem_iff_lt_rowLen.mp hx
  have ha : D.rowLen x.1 = x.2 + D.armLength x + 1 := by rw [YoungDiagram.armLength_def]; omega
  have hb : D.colLen x.2 = x.1 + D.legLength x + 1 := by rw [YoungDiagram.legLength_def]; omega
  have hcr := YoungDiagram.mem_iff_lt_rowLen.mp hmem
  have hcc := YoungDiagram.mem_iff_lt_colLen.mp hmem
  have hcD := YoungDiagram.removeRimHook_le D x hmem
  rw [colLen_removeRimHook_eq hx] at hcc; rw [rowLen_removeRimHook_eq hx] at hcr
  refine ⟨fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
  · by_contra hge
    by_cases heq : c.2 = x.2 + D.armLength x
    · simp only [heq, show ¬ x.2 + D.armLength x < x.2 from by omega,
        lt_irrefl, ↓reduceIte] at hcc
      omega
    · have := D.rowLen_anti x.1 c.1 h1; have := YoungDiagram.mem_iff_lt_rowLen.mp hcD; omega
  · have hgt : x.1 + D.legLength x < c.1 := by
      by_contra hle; have heq : c.1 = x.1 + D.legLength x := by omega
      simp only [heq, show ¬ x.1 + D.legLength x < x.1 from by omega,
        lt_irrefl, ↓reduceIte] at hcr
      exact hnr ⟨heq, hcr⟩
    refine ⟨hgt, ?_⟩; by_contra hc2
    have := D.colLen_anti x.2 c.2 (by omega); have := YoungDiagram.mem_iff_lt_colLen.mp hcD; omega

private lemma rimHookShiftFwd_mem_and_hookLength {D : YoungDiagram} {x c : ℕ × ℕ} (hx : x ∈ D)
    (hc : c ∈ rimHookRestCells D x) :
    rimHookShiftFwd x (D.armLength x) (D.legLength x) c ∈ diagramRestCells D x ∧
      (D.removeRimHook x).hookLength c =
        D.hookLength (rimHookShiftFwd x (D.armLength x) (D.legLength x) c) := by
  obtain ⟨hmem, _, hnc⟩ := mem_rimHookRestCells_iff.mp hc
  obtain ⟨hb1, hb2⟩ := rimHookRest_bounds hx hc
  have := YoungDiagram.mem_iff_lt_colLen.mp hx; have := YoungDiagram.mem_iff_lt_rowLen.mp hx
  have ha : D.rowLen x.1 = x.2 + D.armLength x + 1 := by rw [YoungDiagram.armLength_def]; omega
  have hb : D.colLen x.2 = x.1 + D.legLength x + 1 := by rw [YoungDiagram.legLength_def]; omega
  have hcr := YoungDiagram.mem_iff_lt_rowLen.mp hmem
  have hcD := YoungDiagram.removeRimHook_le D x hmem
  rw [mem_diagramRestCells_iff, YoungDiagram.hookLength_def, YoungDiagram.hookLength_def]
  have hrow := rowLen_removeRimHook_eq hx c.1; have hcol := colLen_removeRimHook_eq hx c.2
  by_cases h1 : c.1 < x.1
  · by_cases h2 : x.2 ≤ c.2 ∧ c.2 < x.2 + D.armLength x
    · have hD1 : (c.1, c.2 + 1) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr
        ((by omega : c.2 + 1 < D.rowLen x.1).trans_le (D.rowLen_anti c.1 x.1 h1.le))
      have := YoungDiagram.mem_iff_lt_rowLen.mp hD1; have := YoungDiagram.mem_iff_lt_colLen.mp hD1
      have := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : c.2 + 1 < D.rowLen x.1))
      rw [show rimHookShiftFwd x (D.armLength x) (D.legLength x) c = (c.1, c.2 + 1) from by
        simp [rimHookShiftFwd, h1, h2]]
      simp_rw [YoungDiagram.armLength_def, YoungDiagram.legLength_def]; rw [hrow, hcol]
      simp only [h1, show ¬ c.2 < x.2 from by omega, h2.2, ↓reduceIte]
      exact ⟨⟨hD1, by omega, by omega⟩, by omega⟩
    · have hne : c.2 ≠ x.2 + D.armLength x := fun he ↦ hnc ⟨h1, he⟩
      have := YoungDiagram.mem_iff_lt_rowLen.mp hcD; have := YoungDiagram.mem_iff_lt_colLen.mp hcD
      rw [show rimHookShiftFwd x (D.armLength x) (D.legLength x) c = c from by
        simp [rimHookShiftFwd, h1, h2]]
      simp_rw [YoungDiagram.armLength_def, YoungDiagram.legLength_def]; rw [hrow, hcol]
      simp only [h1, ↓reduceIte]; split_ifs <;> exact ⟨⟨hcD, by omega, by omega⟩, by omega⟩
  · by_cases h2 : c.1 < x.1 + D.legLength x
    · by_cases h3 : c.2 < x.2
      · have hD1 : (c.1 + 1, c.2) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr
          ((by omega : c.1 + 1 < D.colLen x.2).trans_le (D.colLen_anti c.2 x.2 h3.le))
        have := YoungDiagram.mem_iff_lt_rowLen.mp hD1; have := YoungDiagram.mem_iff_lt_colLen.mp hD1
        have := YoungDiagram.mem_iff_lt_rowLen.mp
          (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : c.1 + 1 < D.colLen x.2))
        rw [show rimHookShiftFwd x (D.armLength x) (D.legLength x) c = (c.1 + 1, c.2) from by
          simp [rimHookShiftFwd, h1, h2, h3]]
        simp_rw [YoungDiagram.armLength_def, YoungDiagram.legLength_def]; rw [hrow, hcol]
        simp only [h1, h2, h3, ↓reduceIte]; exact ⟨⟨hD1, by omega, by omega⟩, by omega⟩
      · have hc2 := hb1 (not_lt.mp h1) h2
        simp only [hrow, h1, h2, ↓reduceIte] at hcr
        have hD1 : (c.1 + 1, c.2 + 1) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have := YoungDiagram.mem_iff_lt_rowLen.mp hD1; have := YoungDiagram.mem_iff_lt_colLen.mp hD1
        rw [show rimHookShiftFwd x (D.armLength x) (D.legLength x) c = (c.1 + 1, c.2 + 1) from by
          simp [rimHookShiftFwd, h1, h2, h3, hc2]]
        simp_rw [YoungDiagram.armLength_def, YoungDiagram.legLength_def]; rw [hrow, hcol]
        simp only [h1, h2, h3, hc2, ↓reduceIte]; exact ⟨⟨hD1, by omega, by omega⟩, by omega⟩
    · obtain ⟨hgt, hc2⟩ := hb2 (not_lt.mp h2)
      have := YoungDiagram.mem_iff_lt_rowLen.mp hcD; have := YoungDiagram.mem_iff_lt_colLen.mp hcD
      have he1 : (D.removeRimHook x).rowLen c.1 = D.rowLen c.1 := by rw [hrow]; split_ifs <;> omega
      have he2 : (D.removeRimHook x).colLen c.2 = D.colLen c.2 := by
        rw [hcol]; simp only [hc2, ↓reduceIte]
      rw [show rimHookShiftFwd x (D.armLength x) (D.legLength x) c = c from by
        simp [rimHookShiftFwd, h1, h2]]
      simp_rw [YoungDiagram.armLength_def, YoungDiagram.legLength_def]; rw [he1, he2]
      exact ⟨⟨hcD, fun ⟨_, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ by omega⟩, rfl⟩

private lemma rimHookShiftBwd_mem_and_fwd {D : YoungDiagram} {x d : ℕ × ℕ} (hx : x ∈ D)
    (hd : d ∈ diagramRestCells D x) :
    rimHookShiftBwd x (D.armLength x) (D.legLength x) d ∈ rimHookRestCells D x ∧
      rimHookShiftFwd x (D.armLength x) (D.legLength x)
        (rimHookShiftBwd x (D.armLength x) (D.legLength x) d) = d := by
  obtain ⟨hdD, hnr, hnc⟩ := mem_diagramRestCells_iff.mp hd
  have := YoungDiagram.mem_iff_lt_colLen.mp hx; have := YoungDiagram.mem_iff_lt_rowLen.mp hx
  have ha : D.rowLen x.1 = x.2 + D.armLength x + 1 := by rw [YoungDiagram.armLength_def]; omega
  have hb : D.colLen x.2 = x.1 + D.legLength x + 1 := by rw [YoungDiagram.legLength_def]; omega
  have hd_row := YoungDiagram.mem_iff_lt_rowLen.mp hdD
  have hd_col := YoungDiagram.mem_iff_lt_colLen.mp hdD
  rw [mem_rimHookRestCells_iff, YoungDiagram.mem_iff_lt_rowLen]
  by_cases h1 : d.1 < x.1
  · by_cases h2 : x.2 < d.2 ∧ d.2 ≤ x.2 + D.armLength x
    · rw [show rimHookShiftBwd x (D.armLength x) (D.legLength x) d = (d.1, d.2 - 1) from by
        simp [rimHookShiftBwd, h1, h2],
        show rimHookShiftFwd x (D.armLength x) (D.legLength x) (d.1, d.2 - 1) = (d.1, d.2 - 1 + 1)
          from by simp [rimHookShiftFwd, h1,
            show x.2 ≤ d.2 - 1 ∧ d.2 - 1 < x.2 + D.armLength x from by omega],
        rowLen_removeRimHook_eq hx]
      simp only [h1, ↓reduceIte]; exact ⟨⟨by omega, by omega, by omega⟩, Prod.ext rfl (by omega)⟩
    · have hne : d.2 ≠ x.2 := fun he ↦ hnc ⟨he, by omega⟩
      rw [show rimHookShiftBwd x (D.armLength x) (D.legLength x) d = d from by
        simp [rimHookShiftBwd, h1, h2],
        show rimHookShiftFwd x (D.armLength x) (D.legLength x) d = d from by
          simp [rimHookShiftFwd, h1, show ¬ (x.2 ≤ d.2 ∧ d.2 < x.2 + D.armLength x) from by omega],
        rowLen_removeRimHook_eq hx]
      simp only [h1, ↓reduceIte]; exact ⟨⟨hd_row, by omega, by omega⟩, trivial⟩
  · by_cases h2 : d.2 < x.2
    · by_cases h3 : x.1 < d.1 ∧ d.1 ≤ x.1 + D.legLength x
      · have := YoungDiagram.mem_iff_lt_rowLen.mp
          (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : d.1 < D.colLen x.2))
        have hr1 : d.1 - 1 + 1 = d.1 := by omega
        rw [show rimHookShiftBwd x (D.armLength x) (D.legLength x) d = (d.1 - 1, d.2) from by
          simp [rimHookShiftBwd, h1, h2, h3],
          show rimHookShiftFwd x (D.armLength x) (D.legLength x) (d.1 - 1, d.2) =
            (d.1 - 1 + 1, d.2) from by
          simp [rimHookShiftFwd, show ¬ d.1 - 1 < x.1 from by omega,
            show d.1 - 1 < x.1 + D.legLength x from by omega, h2],
          rowLen_removeRimHook_eq hx]
        simp only [show ¬ d.1 - 1 < x.1 from by omega,
          show d.1 - 1 < x.1 + D.legLength x from by omega, ↓reduceIte, hr1]
        exact ⟨⟨by omega, by omega, by omega⟩, trivial⟩
      · have hd1 : d.1 ≠ x.1 := fun he ↦ hnr ⟨he, by omega⟩
        have hgt : x.1 + D.legLength x < d.1 := by by_contra hle; exact h3 ⟨by omega, by omega⟩
        rw [show rimHookShiftBwd x (D.armLength x) (D.legLength x) d = d from by
          simp [rimHookShiftBwd, h1, h2, h3],
          show rimHookShiftFwd x (D.armLength x) (D.legLength x) d = d from by
          simp [rimHookShiftFwd, h1, show ¬ d.1 < x.1 + D.legLength x from by omega],
          rowLen_removeRimHook_eq hx]
        simp only [h1, show ¬ d.1 < x.1 + D.legLength x from by omega, hgt.ne', ↓reduceIte]
        exact ⟨⟨hd_row, fun ⟨_, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ by omega⟩, trivial⟩
    · have hx1 : x.1 < d.1 := by
        by_contra hle; have hdx : d.1 = x.1 := by omega
        rw [hdx] at hd_row; exact hnr ⟨hdx, by omega⟩
      have hx2 : x.2 < d.2 := by
        by_contra hle; have hdy : d.2 = x.2 := by omega
        rw [hdy] at hd_col; exact hnc ⟨hdy, by omega⟩
      have hd1_le : d.1 ≤ x.1 + D.legLength x := by
        have := D.colLen_anti x.2 d.2 (not_lt.mp h2); omega
      have hd2_le : d.2 ≤ x.2 + D.armLength x := by
        have := D.rowLen_anti x.1 d.1 (not_lt.mp h1); omega
      have hr1 : d.1 - 1 + 1 = d.1 := by omega
      rw [show rimHookShiftBwd x (D.armLength x) (D.legLength x) d = (d.1 - 1, d.2 - 1) from by
        simp [rimHookShiftBwd, h1, h2, hd1_le, hd2_le],
        show rimHookShiftFwd x (D.armLength x) (D.legLength x) (d.1 - 1, d.2 - 1) =
          (d.1 - 1 + 1, d.2 - 1 + 1) from by
        simp [rimHookShiftFwd, show ¬ d.1 - 1 < x.1 from by omega,
          show d.1 - 1 < x.1 + D.legLength x from by omega,
          show ¬ d.2 - 1 < x.2 from by omega, show d.2 - 1 < x.2 + D.armLength x from by omega],
        rowLen_removeRimHook_eq hx]
      simp only [show ¬ d.1 - 1 < x.1 from by omega,
        show d.1 - 1 < x.1 + D.legLength x from by omega, ↓reduceIte, hr1]
      exact ⟨⟨by omega, by omega, by omega⟩, Prod.ext rfl (by omega)⟩

private lemma rimHookShiftBwd_fwd {D : YoungDiagram} {x c : ℕ × ℕ} (hx : x ∈ D)
    (hc : c ∈ rimHookRestCells D x) :
    rimHookShiftBwd x (D.armLength x) (D.legLength x)
      (rimHookShiftFwd x (D.armLength x) (D.legLength x) c) = c := by
  obtain ⟨_, _, hnc⟩ := mem_rimHookRestCells_iff.mp hc
  obtain ⟨hb1, hb2⟩ := rimHookRest_bounds hx hc
  by_cases h1 : c.1 < x.1
  · by_cases h2 : x.2 ≤ c.2 ∧ c.2 < x.2 + D.armLength x
    · simp [rimHookShiftFwd, rimHookShiftBwd, h1, h2,
        show x.2 < c.2 + 1 ∧ c.2 + 1 ≤ x.2 + D.armLength x from by omega]
    · have hne : c.2 ≠ x.2 + D.armLength x := fun he ↦ hnc ⟨h1, he⟩
      simp [rimHookShiftFwd, rimHookShiftBwd, h1, h2,
        show ¬ (x.2 < c.2 ∧ c.2 ≤ x.2 + D.armLength x) from by omega]
  · by_cases h2 : c.1 < x.1 + D.legLength x
    · by_cases h3 : c.2 < x.2
      · simp [rimHookShiftFwd, rimHookShiftBwd, h1, h2, h3, show ¬ c.1 + 1 < x.1 from by omega,
          show x.1 < c.1 + 1 ∧ c.1 + 1 ≤ x.1 + D.legLength x from by omega]
      · have hc2 := hb1 (not_lt.mp h1) h2
        simp [rimHookShiftFwd, rimHookShiftBwd, h1, h2, h3, hc2, show ¬ c.1 + 1 < x.1 from by omega,
          show ¬ c.2 + 1 < x.2 from by omega,
          show c.1 + 1 ≤ x.1 + D.legLength x ∧ c.2 + 1 ≤ x.2 + D.armLength x from by omega]
    · obtain ⟨_, hc2⟩ := hb2 (not_lt.mp h2)
      simp [rimHookShiftFwd, rimHookShiftBwd, h1, h2, hc2,
        show ¬ (x.1 < c.1 ∧ c.1 ≤ x.1 + D.legLength x) from by omega]

/-- **Rim-hook hook-length product identity**: removing the rim hook indexed by `x ∈ D`
(of arm `a`, leg `b`, and hook length `r = a + b + 1`) relates the global hook-length products of
`D.removeRimHook x` and `D`. -/
theorem prod_hookLength_removeRimHook_mul {D : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ D) :
    let a := D.armLength x; let b := D.legLength x
    let r := D.hookLength x; let ν := D.removeRimHook x
    (∏ c ∈ ν.cells, ν.hookLength c) *
        (∏ j ∈ Finset.range x.2, D.hookLength (x.1, j)) *
        (∏ i ∈ Finset.range x.1, D.hookLength (i, x.2)) *
        (∏ j ∈ Finset.Icc x.2 (x.2 + a), D.hookLength (x.1, j)) *
        (∏ i ∈ Finset.Icc (x.1 + 1) (x.1 + b), D.hookLength (i, x.2)) =
      (∏ c ∈ D.cells, D.hookLength c) *
        (∏ j ∈ Finset.range x.2, (D.hookLength (x.1, j) - r)) *
        (∏ i ∈ Finset.range x.1, (D.hookLength (i, x.2) - r)) := by
  intro a b r ν
  have := YoungDiagram.mem_iff_lt_colLen.mp hx; have := YoungDiagram.mem_iff_lt_rowLen.mp hx
  have ha : D.rowLen x.1 = x.2 + D.armLength x + 1 := by rw [YoungDiagram.armLength_def]; omega
  have hb : D.colLen x.2 = x.1 + D.legLength x + 1 := by rw [YoungDiagram.legLength_def]; omega
  let Srow := (Finset.range x.2).image fun j ↦ (x.1 + b, j)
  let Scol := (Finset.range x.1).image fun i ↦ (i, x.2 + a)
  let H1 := (Finset.Icc x.2 (x.2 + a)).image fun j ↦ (x.1, j)
  let H2 := (Finset.Icc (x.1 + 1) (x.1 + b)).image fun i ↦ (i, x.2)
  let SDrow := (Finset.range x.2).image fun j ↦ (x.1, j)
  let SDcol := (Finset.range x.1).image fun i ↦ (i, x.2)
  have hSsub : Srow ∪ Scol ⊆ ν.cells := Finset.union_subset
    (Finset.image_subset_iff.mpr fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, rowLen_removeRimHook_eq hx]
      dsimp only [b]; split_ifs <;> omega)
    (Finset.image_subset_iff.mpr fun i hi ↦ by
      rw [Finset.mem_range] at hi
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, colLen_removeRimHook_eq hx]
      dsimp only [a]; split_ifs <;> omega)
  have hSdisj : Disjoint Srow Scol := Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
    simp only [Srow, Scol, Finset.mem_image, Finset.mem_range] at hc1 hc2
    rcases hc1, hc2 with ⟨⟨_, _, rfl⟩, ⟨_, _, he⟩⟩; cases he; omega
  have hν_split : ∏ c ∈ ν.cells, ν.hookLength c =
      (∏ c ∈ rimHookRestCells D x, ν.hookLength c) *
        (∏ c ∈ Srow, ν.hookLength c) * (∏ c ∈ Scol, ν.hookLength c) := by
    change _ = (∏ c ∈ ν.cells \ (Srow ∪ Scol), ν.hookLength c) * _ * _
    rw [← Finset.prod_sdiff hSsub, Finset.prod_union hSdisj]; ring
  have hSrow_prod : ∏ c ∈ Srow, ν.hookLength c =
      ∏ j ∈ Finset.range x.2, (D.hookLength (x.1, j) - r) := by
    rw [Finset.prod_image fun _ _ _ _ h ↦ congrArg Prod.snd h]
    exact Finset.prod_congr rfl fun j hj ↦ by
      have h := (hookLength_removeRimHook_bottom hx (Finset.mem_range.mp hj)).1
      dsimp only [ν, b, r]; omega
  have hScol_prod : ∏ c ∈ Scol, ν.hookLength c =
      ∏ i ∈ Finset.range x.1, (D.hookLength (i, x.2) - r) := by
    rw [Finset.prod_image fun _ _ _ _ h ↦ congrArg Prod.fst h]
    exact Finset.prod_congr rfl fun i hi ↦ by
      have h := (hookLength_removeRimHook_right hx (Finset.mem_range.mp hi)).1
      dsimp only [ν, a, r]; omega
  have hDsub : (H1 ∪ H2) ∪ SDrow ∪ SDcol ⊆ D.cells := fun c hc ↦ by
    simp only [H1, H2, SDrow, SDcol, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_range, YoungDiagram.mem_cells] at hc ⊢
    rcases hc with ((⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨i, hi, rfl⟩
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp only [a] at hj; omega)
    · exact YoungDiagram.mem_iff_lt_colLen.mpr (by dsimp only [b] at hi; omega)
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    · exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hHdisj : Disjoint H1 H2 := Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
    simp only [H1, H2, Finset.mem_image, Finset.mem_Icc] at hc1 hc2
    rcases hc1, hc2 with ⟨⟨_, _, rfl⟩, ⟨_, hi, he⟩⟩; cases he; omega
  have hHSDrow_disj : Disjoint (H1 ∪ H2) SDrow := Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
    simp only [H1, H2, SDrow, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_range] at hc1 hc2
    rcases hc2 with ⟨_, _, rfl⟩; rcases hc1 with ⟨_, _, he⟩ | ⟨_, hi, he⟩ <;> (cases he; omega)
  have hHSDcol_disj : Disjoint ((H1 ∪ H2) ∪ SDrow) SDcol :=
      Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
    simp only [H1, H2, SDrow, SDcol, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_range] at hc1 hc2
    rcases hc2 with ⟨_, _, rfl⟩
    rcases hc1 with (⟨_, _, he⟩ | ⟨_, hi, he⟩) | ⟨_, _, he⟩ <;> (cases he; omega)
  have hD_split : ∏ c ∈ D.cells, D.hookLength c =
      (∏ c ∈ diagramRestCells D x, D.hookLength c) *
        (∏ j ∈ Finset.Icc x.2 (x.2 + a), D.hookLength (x.1, j)) *
        (∏ i ∈ Finset.Icc (x.1 + 1) (x.1 + b), D.hookLength (i, x.2)) *
        (∏ j ∈ Finset.range x.2, D.hookLength (x.1, j)) *
        (∏ i ∈ Finset.range x.1, D.hookLength (i, x.2)) := by
    change _ = (∏ c ∈ D.cells \ ((H1 ∪ H2) ∪ SDrow ∪ SDcol), D.hookLength c) * _ * _ * _ * _
    rw [← Finset.prod_sdiff hDsub, Finset.prod_union hHSDcol_disj, Finset.prod_union hHSDrow_disj,
      Finset.prod_union hHdisj,
      Finset.prod_image (fun _ _ _ _ h ↦ congrArg Prod.snd h),
      Finset.prod_image (fun _ _ _ _ h ↦ congrArg Prod.fst h),
      Finset.prod_image (fun _ _ _ _ h ↦ congrArg Prod.snd h),
      Finset.prod_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)]; ring
  have hbij : ∏ c ∈ rimHookRestCells D x, ν.hookLength c =
      ∏ d ∈ diagramRestCells D x, D.hookLength d :=
    Finset.prod_bij (fun c _ ↦ rimHookShiftFwd x a b c)
      (fun _ hc ↦ (rimHookShiftFwd_mem_and_hookLength hx hc).1)
      (fun c₁ hc₁ c₂ hc₂ heq ↦ by
        rw [← rimHookShiftBwd_fwd hx hc₁, ← rimHookShiftBwd_fwd hx hc₂, heq])
      (fun d hd ↦ ⟨rimHookShiftBwd x a b d, (rimHookShiftBwd_mem_and_fwd hx hd).1,
        (rimHookShiftBwd_mem_and_fwd hx hd).2⟩)
      (fun _ hc ↦ (rimHookShiftFwd_mem_and_hookLength hx hc).2)
  rw [hν_split, hSrow_prod, hScol_prod, hD_split, hbij]; ring

/-- **Rim-hook degree ratio formula**: over any characteristic-zero field `K`, removing the rim
hook indexed by `x ∈ D` gives `f^{D.removeRimHook x} / f^D` explicitly in terms of hook lengths
in row `x.1` and column `x.2`. -/
theorem cast_standardCount_removeRimHook_div {K : Type*} [Field K] [CharZero K]
    {D : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ D) :
    let a := D.armLength x; let b := D.legLength x
    let r := D.hookLength x; let ν := D.removeRimHook x
    (standardCount ν : K) / (standardCount D : K) =
      ((D.card - r).factorial : K) / (D.card.factorial : K) *
        (∏ j ∈ Finset.Icc x.2 (x.2 + a), (D.hookLength (x.1, j) : K)) *
        (∏ i ∈ Finset.Icc (x.1 + 1) (x.1 + b), (D.hookLength (i, x.2) : K)) *
        (∏ j ∈ Finset.range x.2,
          (D.hookLength (x.1, j) : K) / ((D.hookLength (x.1, j) - r : ℕ) : K)) *
        (∏ i ∈ Finset.range x.1,
          (D.hookLength (i, x.2) : K) / ((D.hookLength (i, x.2) - r : ℕ) : K)) := by
  intro a b r ν
  let PD : K := ∏ c ∈ D.cells, (D.hookLength c : K)
  let Pν : K := ∏ c ∈ ν.cells, (ν.hookLength c : K)
  let R : K := ∏ j ∈ Finset.range x.2, (D.hookLength (x.1, j) : K)
  let R' : K := ∏ j ∈ Finset.range x.2, ((D.hookLength (x.1, j) - r : ℕ) : K)
  let C : K := ∏ i ∈ Finset.range x.1, (D.hookLength (i, x.2) : K)
  let C' : K := ∏ i ∈ Finset.range x.1, ((D.hookLength (i, x.2) - r : ℕ) : K)
  let H1 : K := ∏ j ∈ Finset.Icc x.2 (x.2 + a), (D.hookLength (x.1, j) : K)
  let H2 : K := ∏ i ∈ Finset.Icc (x.1 + 1) (x.1 + b), (D.hookLength (i, x.2) : K)
  have hhl_D : (standardCount D : K) * PD = (D.card.factorial : K) := by
    dsimp only [PD]; exact_mod_cast TauCeti.standardCount_mul_prod_hookLength D
  have hhl_ν : (standardCount ν : K) * Pν = ((D.card - r).factorial : K) := by
    have hcard := YoungDiagram.card_removeRimHook_add_hookLength hx
    rw [← show ν.card = D.card - r from by dsimp only [ν, r]; omega]
    dsimp only [Pν]; exact_mod_cast TauCeti.standardCount_mul_prod_hookLength ν
  have hprod : Pν * R * C * H1 * H2 = PD * R' * C' := by
    dsimp only [PD, Pν, R, R', C, C', H1, H2]; exact_mod_cast prod_hookLength_removeRimHook_mul hx
  have hf_ne : (standardCount D : K) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.standardCount_pos D).ne'
  have hDfac_ne : (D.card.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hPν_ne : Pν ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hhl_ν; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) hhl_ν.symm
  have hR'_ne : R' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ Nat.cast_ne_zero.mpr <| by
    have := (hookLength_removeRimHook_bottom hx (Finset.mem_range.mp hj)).2; dsimp only [r]; omega
  have hC'_ne : C' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ Nat.cast_ne_zero.mpr <| by
    have := (hookLength_removeRimHook_right hx (Finset.mem_range.mp hi)).2; dsimp only [r]; omega
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  change (standardCount ν : K) / (standardCount D : K) =
    ((D.card - r).factorial : K) / (D.card.factorial : K) * H1 * H2 * (R / R') * (C / C')
  field_simp [hf_ne, hDfac_ne, hR'_ne, hC'_ne]; apply mul_right_cancel₀ hPν_ne
  calc (standardCount ν : K) * (D.card.factorial : K) * R' * C' * Pν
      = ((standardCount ν : K) * Pν) * ((standardCount D : K) * PD) * R' * C' := by rw [hhl_D]; ring
    _ = ((D.card - r).factorial : K) * (standardCount D : K) * (PD * R' * C') := by rw [hhl_ν]; ring
    _ = ((D.card - r).factorial : K) * (standardCount D : K) * (Pν * R * C * H1 * H2) := by
          rw [hprod]
    _ = (standardCount D : K) * ((D.card - r).factorial : K) * H1 * H2 * R * C * Pν := by ring

/-- **Rim-hook Specht character degree ratio formula**: over any characteristic-zero field `K`,
for `x ∈ ofPartition lam`, the Specht character degree ratio `χ^ν(1) / χ^λ(1)` equals the
hook-length degree ratio formula of `(ofPartition lam).removeRimHook x`. -/
theorem cast_spechtChar_one_removeRimHook_div {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {lam : n.Partition} {x : ℕ × ℕ} (hx : x ∈ ofPartition lam) :
    let D := ofPartition lam; let a := D.armLength x
    let b := D.legLength x; let r := D.hookLength x; let ν := D.removeRimHook x
    (spechtChar (ν.toPartition (n := n - r) (by
        have h := YoungDiagram.card_removeRimHook_add_hookLength hx
        rw [YoungDiagram.card_ofPartition] at h; dsimp only [D, ν, r] at h ⊢; omega)) 1 : K) /
        (spechtChar lam 1 : K) =
      ((n - r).factorial : K) / (n.factorial : K) *
        (∏ j ∈ Finset.Icc x.2 (x.2 + a), (D.hookLength (x.1, j) : K)) *
        (∏ i ∈ Finset.Icc (x.1 + 1) (x.1 + b), (D.hookLength (i, x.2) : K)) *
        (∏ j ∈ Finset.range x.2,
          (D.hookLength (x.1, j) : K) / ((D.hookLength (x.1, j) - r : ℕ) : K)) *
        (∏ i ∈ Finset.range x.1,
          (D.hookLength (i, x.2) : K) / ((D.hookLength (i, x.2) - r : ℕ) : K)) := by
  intro D a b r ν
  rw [spechtChar_one_eq_standardCount, spechtChar_one_eq_standardCount]; push_cast
  simp only [YoungDiagram.ofPartition_toPartition]
  simpa [D, YoungDiagram.card_ofPartition] using cast_standardCount_removeRimHook_div (K := K) hx

/-- Concrete non-degenerate `S_3` witness for `cast_spechtChar_one_removeRimHook_div` at
`λ = (2, 1)` and `x = (0, 0)` (removing a rim hook of size `3`). -/
example :
    let D := ofPartition (singletonSecondRow 1)
    (standardCount (D.removeRimHook (0, 0)) : ℚ) / (standardCount D : ℚ) = 1 / 2 := by
  intro D
  have h1 : (0, 0) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (by
    rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; simp)
  have hdiv := cast_standardCount_removeRimHook_div (K := ℚ) h1
  have hrow0 : D.rowLen 0 = 2 := by
    rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; simp
  have hrow1 : D.rowLen 1 = 1 := by
    rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; simp
  have hcol0 : D.colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]; simp
  have ha : D.armLength (0, 0) = 1 := by rw [YoungDiagram.armLength_def, hrow0]; rfl
  have hb : D.legLength (0, 0) = 1 := by rw [YoungDiagram.legLength_def, hcol0]; rfl
  have hr : D.hookLength (0, 0) = 3 := by rw [YoungDiagram.hookLength_def, ha, hb]
  have hcard : D.card = 3 := YoungDiagram.card_ofPartition _
  have hhl01 : D.hookLength (0, 1) = 1 := by
    have h1c : D.colLen 1 = 1 := le_antisymm (by
      by_contra h; have := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 1 < D.colLen 1)); omega)
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)))
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      hrow0, h1c]; rfl
  have hhl10 : D.hookLength (1, 0) = 1 := by
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      hrow1, hcol0]; rfl
  dsimp only at hdiv
  rw [hcard, ha, hb, hr] at hdiv
  rw [show Finset.Icc (0 : ℕ) 1 = {0, 1} from by decide, Finset.prod_pair (by decide),
    Finset.Icc_self, Finset.prod_singleton, Finset.range_zero, Finset.prod_empty,
    hr, hhl01, hhl10] at hdiv
  norm_num at hdiv; exact hdiv

/-! ### Top-Row Erasure and Standard-Tableau Degree Bounds -/

private lemma rowLen_zero_le_card_aux (D : YoungDiagram) : D.rowLen 0 ≤ D.card := by
  have hsub : (Finset.range (D.rowLen 0)).image (fun j ↦ (0, j)) ⊆ D.cells := fun c hc ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    exact (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))
  simpa [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    YoungDiagram.card] using Finset.card_le_card hsub

/-- The **top-row-erased Young diagram** `shiftRowsDiag D` obtained from `D` by deleting row `0`
and shifting each cell `(i + 1, j) ∈ D` to `(i, j)`. -/
def shiftRowsDiag (D : YoungDiagram) : YoungDiagram where
  cells := (D.cells.filter (1 ≤ ·.1)).image fun c ↦ (c.1 - 1, c.2)
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hmem
    obtain ⟨⟨a, b⟩, hab, hmk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
    obtain ⟨haD, ha1⟩ := Finset.mem_filter.mp hab
    have h1 := congrArg Prod.fst hmk; have h2 := congrArg Prod.snd hmk
    have hmem' : (i₁ + 1, j₁) ∈ D := D.isLowerSet
      (Prod.mk_le_mk.mpr ⟨Nat.add_le_add_right hi 1, hj⟩)
      ((show (a, b) = (i₂ + 1, j₂) from Prod.ext (by omega) h2) ▸
        (YoungDiagram.mem_cells _).mp haD)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i₁ + 1, j₁),
      Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hmem', Nat.le_add_left 1 i₁⟩, rfl⟩)

/-- Membership characterization for `PaperLib.RepresentationTheory.SymmetricGroup.shiftRowsDiag`. -/
@[simp, grind =]
theorem mem_shiftRowsDiag_iff {D : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ shiftRowsDiag D ↔ (i + 1, j) ∈ D := by
  rw [← YoungDiagram.mem_cells, shiftRowsDiag]
  simp only [Finset.mem_image, Finset.mem_filter, YoungDiagram.mem_cells]
  exact ⟨fun ⟨⟨a, b⟩, ⟨hab, _⟩, hmk⟩ ↦
    (show (a, b) = (i + 1, j) from Prod.ext (by have := congrArg Prod.fst hmk; omega)
      (by have := congrArg Prod.snd hmk; exact this)) ▸ hab,
    fun h ↦ ⟨(i + 1, j), ⟨h, Nat.le_add_left 1 i⟩, rfl⟩⟩

private def rowZeroSplitEquiv (D : YoungDiagram) :
    Fin (D.rowLen 0) ⊕ ↥(shiftRowsDiag D).cells ≃ ↥D.cells where
  toFun
    | Sum.inl j => ⟨(0, j.1),
        (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr j.2)⟩
    | Sum.inr c => ⟨(c.1.1 + 1, c.1.2),
        (YoungDiagram.mem_cells _).mpr
          (mem_shiftRowsDiag_iff.mp ((YoungDiagram.mem_cells _).mp c.2))⟩
  invFun c :=
    if h0 : c.1.1 = 0 then
      Sum.inl ⟨c.1.2, by
        have := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp c.2)
        rwa [h0] at this⟩
    else Sum.inr ⟨(c.1.1 - 1, c.1.2), (YoungDiagram.mem_cells _).mpr
      (mem_shiftRowsDiag_iff.mpr (by
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)]
        exact (YoungDiagram.mem_cells _).mp c.2))⟩
  left_inv | Sum.inl _ => by simp | Sum.inr _ => by simp
  right_inv c := by
    by_cases h0 : c.1.1 = 0
    · simp only [h0, ↓reduceDIte, Subtype.ext_iff]; exact Prod.ext h0.symm rfl
    · simp only [h0, ↓reduceDIte, Subtype.ext_iff]
      exact Prod.ext (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)) rfl

/-- Cardinality of `shiftRowsDiag D`: `|shiftRowsDiag D| = |D| - D_0`. -/
@[simp, grind =]
theorem card_shiftRowsDiag (D : YoungDiagram) :
    (shiftRowsDiag D).card = D.card - D.rowLen 0 := by
  have h := Fintype.card_congr (rowZeroSplitEquiv D)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    ← YoungDiagram.card, ← YoungDiagram.card] at h; omega

/-- Monotonicity of top-row erasure: `ν ≤ D → shiftRowsDiag ν ≤ shiftRowsDiag D`. -/
theorem shiftRowsDiag_mono {ν D : YoungDiagram} (hle : ν ≤ D) :
    shiftRowsDiag ν ≤ shiftRowsDiag D :=
  fun ⟨_, _⟩ h ↦ mem_shiftRowsDiag_iff.mpr (hle (mem_shiftRowsDiag_iff.mp h))

/-- Binomial lower bound on `f^D` from top-row erasure:
`(D.card - D.rowLen 1).choose (shiftRowsDiag D).card * f^{shiftRowsDiag D} ≤ f^D`. -/
theorem standardCount_ge_choose_mul_shiftRowsDiag (D : YoungDiagram) :
    (D.card - D.rowLen 1).choose (shiftRowsDiag D).card * standardCount (shiftRowsDiag D) ≤
      standardCount D := by
  let μ := shiftRowsDiag D; let k := μ.card; let D₁ := D.rowLen 1
  let U : Finset (Fin D.card) := Finset.univ.filter fun a ↦ D₁ ≤ a.1
  have hU_card : U.card = D.card - D₁ := by
    rw [← Nat.card_Ico D₁ D.card]
    exact Finset.card_bij (fun a _ ↦ a.1)
      (fun a ha ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ha).2, a.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
  let P := U.powersetCard k
  have hP : P.card = (D.card - D₁).choose k := by rw [Finset.card_powersetCard, hU_card]
  have hk_eq : k = D.card - D.rowLen 0 := card_shiftRowsDiag D
  have hcard_D : D.rowLen 0 + k = D.card := by have := rowLen_zero_le_card_aux D; omega
  let eD := rowZeroSplitEquiv D
  let f : P × TauCeti.StandardYoungTableau μ → TauCeti.StandardYoungTableau D := fun ⟨S, Tμ⟩ ↦
    let R : Finset (Fin D.card) := Finset.univ \ S.1
    have hS_sub : S.1 ⊆ U := (Finset.mem_powersetCard.mp S.2).1
    have hS_card : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
    have hR_card : R.card = D.rowLen 0 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hS_card]; omega
    let oS := S.1.orderIsoOfFin hS_card; let oR := R.orderIsoOfFin hR_card
    let tabFun : ↥D.cells → Fin D.card := fun c ↦ match eD.symm c with
      | Sum.inl j => (oR j).1 | Sum.inr c' => (oS (Tμ.toTableau c')).1
    have htab_inj : Function.Injective tabFun := fun c₁ c₂ heq ↦ eD.symm.injective <| by
      rcases h1 : eD.symm c₁ with j₁ | d₁ <;> rcases h2 : eD.symm c₂ with j₂ | d₂ <;>
        simp only [tabFun, h1, h2] at heq
      · exact congrArg Sum.inl (oR.injective (Subtype.ext heq))
      · exact absurd (heq ▸ (oS (Tμ.toTableau d₂)).2) (Finset.mem_sdiff.mp (oR j₁).2).2
      · exact absurd (heq.symm ▸ (oS (Tμ.toTableau d₁)).2) (Finset.mem_sdiff.mp (oR j₂).2).2
      · exact congrArg Sum.inr (Tμ.toTableau.injective (oS.injective (Subtype.ext heq)))
    have hbij : Function.Bijective tabFun := (Fintype.bijective_iff_injective_and_card tabFun).mpr
      ⟨htab_inj, by rw [Fintype.card_coe, Fintype.card_fin, ← YoungDiagram.card]⟩
    have h_inl (j : Fin (D.rowLen 0)) : eD.symm ⟨(0, j.1), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr j.2)⟩ = Sum.inl j :=
      eD.symm_apply_apply (Sum.inl j)
    have h_inr {i j : ℕ} (h : (i, j) ∈ μ) :
        eD.symm ⟨(i + 1, j), (YoungDiagram.mem_cells _).mpr (mem_shiftRowsDiag_iff.mp h)⟩ =
          Sum.inr ⟨(i, j), (YoungDiagram.mem_cells _).mpr h⟩ :=
      eD.symm_apply_apply (Sum.inr ⟨(i, j), (YoungDiagram.mem_cells _).mpr h⟩)
    { toTableau := Equiv.ofBijective tabFun hbij
      row_strict' := fun {i j₁ j₂} hj hc ↦ by
        simp only [Equiv.ofBijective_apply]; dsimp only [tabFun]
        cases i with
        | zero =>
          have hj2 := YoungDiagram.mem_iff_lt_rowLen.mp hc
          rw [h_inl ⟨j₁, hj.trans hj2⟩, h_inl ⟨j₂, hj2⟩]
          exact oR.strictMono (Fin.mk_lt_mk.mpr hj)
        | succ i' =>
          have hc2' : (i', j₂) ∈ μ := mem_shiftRowsDiag_iff.mpr hc
          have hc1' : (i', j₁) ∈ μ := μ.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, hj.le⟩) hc2'
          rw [h_inr hc1', h_inr hc2']
          exact oS.strictMono (Tμ.row_strict hj hc2')
      col_strict' := fun {i₁ i₂ j} hi hc ↦ by
        simp only [Equiv.ofBijective_apply]; dsimp only [tabFun]
        cases i₂ with
        | zero => omega
        | succ i₂' =>
          have hc2' : (i₂', j) ∈ μ := mem_shiftRowsDiag_iff.mpr hc
          let d₂ : ↥μ.cells := ⟨(i₂', j), (YoungDiagram.mem_cells _).mpr hc2'⟩
          cases i₁ with
          | zero =>
            have hj1 : j < D₁ := YoungDiagram.mem_iff_lt_rowLen.mp
              (D.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.succ_pos _, le_rfl⟩) hc)
            have hj0 : j < D.rowLen 0 := hj1.trans_le (D.rowLen_anti 0 1 (Nat.zero_le _))
            rw [h_inl ⟨j, hj0⟩, h_inr hc2']
            have hS_ge : D₁ ≤ (oS (Tμ.toTableau d₂)).1.1 :=
              (Finset.mem_filter.mp (hS_sub (oS (Tμ.toTableau d₂)).2)).2
            have hR_lt : (oR ⟨j, hj0⟩).1.1 < D₁ := by
              by_contra hge; push Not at hge
              have hD1_le : D₁ ≤ D.card :=
                (D.rowLen_anti 0 1 (Nat.zero_le _)).trans (rowLen_zero_le_card_aux D)
              let g : Fin D₁ → Fin j := fun a ↦
                let haR : (⟨a.1, a.2.trans_le hD1_le⟩ : Fin D.card) ∈ R := Finset.mem_sdiff.mpr
                  ⟨Finset.mem_univ _, fun hm ↦ absurd
                    ((Finset.mem_filter.mp (hS_sub hm)).2.trans_lt a.2) (lt_irrefl _)⟩
                ⟨(oR.symm ⟨⟨a.1, a.2.trans_le hD1_le⟩, haR⟩).1, by
                  have hlt : a.1 < (oR ⟨j, hj0⟩).1.1 := lt_of_lt_of_le a.2 hge
                  have hs : oR.symm ⟨⟨a.1, a.2.trans_le hD1_le⟩, haR⟩ < oR.symm (oR ⟨j, hj0⟩) :=
                    oR.symm.strictMono (Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr hlt))
                  rwa [oR.symm_apply_apply] at hs⟩
              have hg_inj : Function.Injective g := fun a b hab ↦ Fin.ext <| by
                have hval : (g a).1 = (g b).1 := congrArg Fin.val hab
                have h1 := oR.symm.injective (Fin.ext hval)
                exact @congrArg (Fin D.card) ℕ _ _ Fin.val (Subtype.ext_iff.mp h1)
              have hcard := Fintype.card_le_of_injective g hg_inj
              simp only [Fintype.card_fin] at hcard; omega
            exact Fin.mk_lt_mk.mpr (hR_lt.trans_le hS_ge)
          | succ i₁' =>
            have hi' : i₁' < i₂' := Nat.succ_lt_succ_iff.mp hi
            have hc1' : (i₁', j) ∈ μ := μ.isLowerSet (Prod.mk_le_mk.mpr ⟨hi'.le, le_rfl⟩) hc2'
            rw [h_inr hc1', h_inr hc2']
            exact oS.strictMono (Tμ.col_strict hi' hc2') }
  have hf_inj : Function.Injective f := fun ⟨S₁, T₁⟩ ⟨S₂, T₂⟩ heq ↦ by
    have hval (S : P) (T : TauCeti.StandardYoungTableau μ) (c : ↥μ.cells) :
        (f ⟨S, T⟩).toTableau (eD (Sum.inr c)) =
          (S.1.orderIsoOfFin (Finset.mem_powersetCard.mp S.2).2 (T.toTableau c)).1 := by
      dsimp only [f]; simp [Equiv.ofBijective_apply, eD.symm_apply_apply]
    have himg (S : P) (T : TauCeti.StandardYoungTableau μ) :
        Finset.univ.image (fun c : ↥μ.cells ↦ (f ⟨S, T⟩).toTableau (eD (Sum.inr c))) = S.1 := by
      let oS := S.1.orderIsoOfFin (Finset.mem_powersetCard.mp S.2).2
      ext a; simp only [hval, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ (oS (T.toTableau c)).2, fun ha ↦
        ⟨T.toTableau.symm (oS.symm ⟨a, ha⟩), by simp [oS]⟩⟩
    have hS_eq : S₁ = S₂ := Subtype.ext <| by rw [← himg S₁ T₁, ← himg S₂ T₂, heq]
    subst hS_eq; congr 1; apply TauCeti.StandardYoungTableau.ext; intro c
    have hc_eq := congrArg (fun T : TauCeti.StandardYoungTableau D ↦
      T.toTableau (eD (Sum.inr c))) heq
    rw [hval S₁ T₁ c, hval S₁ T₂ c] at hc_eq
    exact RelIso.injective _ (Subtype.ext hc_eq)
  simpa only [Fintype.card_prod, Fintype.card_coe, hP, TauCeti.standardCount_def] using
    Fintype.card_le_of_injective f hf_inj

private lemma eq_of_strictMono_image_eq {m : ℕ} {α : Type*} [LinearOrder α]
    {f₁ f₂ : Fin m → α} (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    (himg : Finset.univ.image f₁ = Finset.univ.image f₂) : f₁ = f₂ := by
  ext i
  suffices h : ∀ n (hn : n < m), f₁ ⟨n, hn⟩ ≤ f₂ ⟨n, hn⟩ ∧ f₂ ⟨n, hn⟩ ≤ f₁ ⟨n, hn⟩ from
    le_antisymm (h i.1 i.2).1 (h i.1 i.2).2
  intro n; induction n using Nat.strong_induction_on with | ind n ih => ?_
  intro hn
  obtain ⟨j₁, _, hj₁⟩ :=
    Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ (⟨n, hn⟩ : Fin m)))
  obtain ⟨j₂, _, hj₂⟩ :=
    Finset.mem_image.mp (himg.symm ▸ Finset.mem_image_of_mem f₂ (Finset.mem_univ (⟨n, hn⟩ : Fin m)))
  have hle1 : (⟨n, hn⟩ : Fin m) ≤ j₁ := by
    by_contra hlt; push Not at hlt
    exact absurd (hj₁ ▸ (ih j₁.1 hlt j₁.2).2) (not_le_of_gt (hf₁ hlt))
  have hle2 : (⟨n, hn⟩ : Fin m) ≤ j₂ := by
    by_contra hlt; push Not at hlt
    exact absurd (hj₂ ▸ (ih j₂.1 hlt j₂.2).1) (not_le_of_gt (hf₂ hlt))
  exact ⟨hj₂ ▸ hf₁.monotone hle2, hj₁ ▸ hf₂.monotone hle1⟩

/-- Upper bound on `f^ν` from top-row erasure: `f^ν ≤ 2^{|ν|} · f^{shiftRowsDiag ν}`. -/
theorem standardCount_le_two_pow_mul_shiftRowsDiag (ν : YoungDiagram) :
    standardCount ν ≤ 2 ^ ν.card * standardCount (shiftRowsDiag ν) := by
  let ν₁ := shiftRowsDiag ν; let eν := rowZeroSplitEquiv ν
  have hS_card (T : TauCeti.StandardYoungTableau ν) :
      (Finset.univ.image fun j : Fin (ν.rowLen 0) ↦ T.toTableau (eν (Sum.inl j))).card =
        ν.rowLen 0 := by
    rw [Finset.card_image_of_injective _
        (fun _ _ h ↦ Sum.inl.inj (eν.injective (T.toTableau.injective h))),
      Finset.card_univ, Fintype.card_fin]
  have hR_card (T : TauCeti.StandardYoungTableau ν) :
      (Finset.univ \ Finset.univ.image fun j : Fin (ν.rowLen 0) ↦
        T.toTableau (eν (Sum.inl j))).card = ν₁.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hS_card T, card_shiftRowsDiag]
  have hmemR (T : TauCeti.StandardYoungTableau ν) (c : ↥ν₁.cells) :
      T.toTableau (eν (Sum.inr c)) ∈ Finset.univ \
        Finset.univ.image fun j : Fin (ν.rowLen 0) ↦ T.toTableau (eν (Sum.inl j)) := by
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hm ↦ ?_⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm; cases eν.injective (T.toTableau.injective hj)
  let g : TauCeti.StandardYoungTableau ν →
      Finset (Fin ν.card) × TauCeti.StandardYoungTableau ν₁ := fun T ↦
    let S := Finset.univ.image fun j : Fin (ν.rowLen 0) ↦ T.toTableau (eν (Sum.inl j))
    let oR := (Finset.univ \ S).orderIsoOfFin (hR_card T)
    let tabFun : ↥ν₁.cells → Fin ν₁.card :=
      fun c ↦ oR.symm ⟨T.toTableau (eν (Sum.inr c)), hmemR T c⟩
    have htab_inj : Function.Injective tabFun := fun _ _ h ↦
      Sum.inr.inj (eν.injective (T.toTableau.injective (Subtype.ext_iff.mp (oR.symm.injective h))))
    have hbij : Function.Bijective tabFun := (Fintype.bijective_iff_injective_and_card tabFun).mpr
      ⟨htab_inj, by rw [Fintype.card_coe, Fintype.card_fin, ← YoungDiagram.card]⟩
    ⟨S, { toTableau := Equiv.ofBijective tabFun hbij
          row_strict' := fun hj hc ↦ oR.symm.strictMono
            (Subtype.mk_lt_mk.mpr (T.row_strict hj (mem_shiftRowsDiag_iff.mp hc)))
          col_strict' := fun hi hc ↦ oR.symm.strictMono
            (Subtype.mk_lt_mk.mpr (T.col_strict (Nat.add_lt_add_right hi 1)
              (mem_shiftRowsDiag_iff.mp hc))) }⟩
  have hg_inj : Function.Injective g := fun T₁ T₂ heq ↦ by
    have hS_eq := congrArg Prod.fst heq; have hT_eq := congrArg Prod.snd heq
    apply TauCeti.StandardYoungTableau.ext; intro c
    rcases hc : eν.symm c with j | c'
    · rw [(eν.apply_symm_apply c).symm.trans (congrArg eν hc)]
      have hsm (T : TauCeti.StandardYoungTableau ν) :
          StrictMono (fun k : Fin (ν.rowLen 0) ↦ T.toTableau (eν (Sum.inl k))) := fun _ b hab ↦
        T.row_strict (Fin.mk_lt_mk.mp hab) (YoungDiagram.mem_iff_lt_rowLen.mpr b.2)
      exact congrFun (eq_of_strictMono_image_eq (hsm T₁) (hsm T₂) hS_eq) j
    · rw [(eν.apply_symm_apply c).symm.trans (congrArg eν hc)]
      have hev := congrArg (fun T : TauCeti.StandardYoungTableau ν₁ ↦ T.toTableau c') hT_eq
      have hval (T : TauCeti.StandardYoungTableau ν) :
          ((Finset.univ \ (g T).1).orderIsoOfFin (hR_card T) ((g T).2.toTableau c')).1 =
            T.toTableau (eν (Sum.inr c')) := by
        change ((Finset.univ \ (g T).1).orderIsoOfFin (hR_card T)
          ((Finset.univ \ (g T).1).orderIsoOfFin (hR_card T) |>.symm
            ⟨T.toTableau (eν (Sum.inr c')), hmemR T c'⟩)).1 = _
        rw [OrderIso.apply_symm_apply]
      have hcongr : ∀ {R₁ R₂ : Finset (Fin ν.card)} (_ : R₁ = R₂)
          (h1 : R₁.card = ν₁.card) (h2 : R₂.card = ν₁.card) (x : Fin ν₁.card),
          (R₁.orderIsoOfFin h1 x).1 = (R₂.orderIsoOfFin h2 x).1 := by
        rintro R₁ _ rfl _ _ _; rfl
      change T₁.toTableau (eν (Sum.inr c')) = T₂.toTableau (eν (Sum.inr c'))
      rw [← hval T₁, ← hval T₂, hev]; exact hcongr (by rw [hS_eq]) _ _ _
  simpa only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
    TauCeti.standardCount_def] using Fintype.card_le_of_injective g hg_inj

end PaperLib.RepresentationTheory.SymmetricGroup
