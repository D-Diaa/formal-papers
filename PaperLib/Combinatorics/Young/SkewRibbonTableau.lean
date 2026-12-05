/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.RimHookRemoval
public import PaperLib.RepresentationTheory.WreathProduct.RibbonTableau
public import TauCeti.Combinatorics.Young.HookLength.Formula

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.HookLength.Erase

/-!
# Rim-Hook Geometry, Corner Hook-Length Ratios, and Skew Border-Strip Tableaux

This module develops the combinatorial geometry of rim hooks (border strips) under transposition,
hook-length monotonicity and corner-erasure product ratios, and the general theory of skew
border-strip (rim-hook) tableaux on `YoungDiagram`. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.YoungDiagram.rimHookCols`, `PaperLib.YoungDiagram.rimHookWidth`: the occupied columns
  and width of a rim hook `μ / ν`, defined via transposition duality.
* `PaperLib.YoungDiagram.SkewRibbonTableau`: chains `D₀ ⊂ D₁ ⊂ ⋯ ⊂ Dₜ` of Young diagrams from
  `inner` to `outer` in which each step `D_{i+1} / D_i` is a rim hook, together with
  `SkewRibbonTableau.stepLen`, `SkewRibbonTableau.stepHeight`, `SkewRibbonTableau.height`,
  `SkewRibbonTableau.sign`, `SkewRibbonTableau.castShape`, and constructive `DecidableEq` and
  `Fintype` instances.
* `PaperLib.YoungDiagram.skewRibbonTableauZeroEquiv`,
  `PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv`,
  `PaperLib.YoungDiagram.skewRibbonTableauBotEquiv`,
  `PaperLib.YoungDiagram.skewRibbonTableauSplitEquiv`,
  `PaperLib.YoungDiagram.skewRibbonTableauTransposeEquiv`: canonical structural equivalences for
  skew border-strip tableaux (length-`0`, step-peeling, straight-shape specialization, splitting /
  concatenation, and transposition).

## Main results

* `PaperLib.YoungDiagram.mem_rimHookCells_iff`, `PaperLib.YoungDiagram.removeRimHook_transpose`,
  `PaperLib.YoungDiagram.isRimHook_transpose`,
  `PaperLib.YoungDiagram.rimHookWidth_eq_card_rimHookCols_sub_one`: geometric characterization of
  the removed rim-hook cell set `μ.rimHookCells x` and commutation of rim-hook removal with
  transposition.
* `PaperLib.YoungDiagram.rimHookWidth_removeRimHook`,
  `PaperLib.YoungDiagram.rimHookHeight_add_rimHookWidth_add_one`,
  `PaperLib.YoungDiagram.rimHookHeight_transpose_add`,
  `PaperLib.YoungDiagram.neg_one_pow_rimHookHeight_transpose`: height–width–size and transpose
  sign identities for rim hooks.
* `PaperLib.YoungDiagram.armLength_le_of_le`, `PaperLib.YoungDiagram.legLength_le_of_le`,
  `PaperLib.YoungDiagram.hookLength_le_of_le`,
  `PaperLib.YoungDiagram.hookLength_erase_of_ne`,
  `PaperLib.YoungDiagram.hookLength_erase_same_row`,
  `PaperLib.YoungDiagram.hookLength_erase_same_col`,
  `PaperLib.YoungDiagram.prod_hookLength_erase_mul`,
  `PaperLib.YoungDiagram.cast_standardCount_erase_div`: hook-length monotonicity, corner-erasure
  hook-length shifts, and the Frame–Robinson–Thrall standard-tableau degree ratio formula.
* `PaperLib.YoungDiagram.height_skewRibbonTableauTransposeEquiv_add`,
  `PaperLib.YoungDiagram.sign_skewRibbonTableauTransposeEquiv`: global height and sign
  transformation laws of skew border-strip tableaux under transposition.

## References

* J. S. Frame, G. de B. Robinson, and R. M. Thrall, *The Hook Graphs of the Symmetric Group*,
  Canad. J. Math. **6** (1954), 316–324. DOI: `10.4153/cjm-1954-030-1`.
* G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, Encyclopedia of
  Mathematics and its Applications **16**, Cambridge University Press, 1984.
  DOI: `10.1017/cbo9781107340732`.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999.
  DOI: `10.1017/cbo9780511609589`.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics **203**, Springer, New York, 2001.
  DOI: `10.1007/978-1-4757-6804-6`.
-/

public section

open scoped BigOperators

namespace PaperLib.YoungDiagram

open _root_.YoungDiagram

private theorem neg_one_pow_add_mul_pow (a b : ℕ) :
    (-1 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b = (-1 : ℤ) ^ a := by
  rw [pow_add, mul_assoc, ← mul_pow]; norm_num

private theorem add_sum_fin_eq {t : ℕ} (g : Fin (t + 1) → ℕ) (d : Fin t → ℕ)
    (hstep : ∀ i : Fin t, g i.succ = g i.castSucc + d i) :
    g 0 + ∑ i : Fin t, d i = g (Fin.last t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h0 : (0 : Fin (t + 2)) = (0 : Fin (t + 1)).castSucc := rfl
    rw [Fin.sum_univ_castSucc, ← add_assoc, h0,
      ih (fun j ↦ g j.castSucc) (fun j ↦ d j.castSucc) (fun j ↦ by
        simpa [Fin.castSucc_succ] using hstep j.castSucc)]
    simpa [Fin.succ_last] using (hstep (Fin.last t)).symm

/-! ### Rim-hook columns, width, cell characterization, and transpose duality -/

/-- The finite set of columns occupied by the skew shape `μ / ν`, defined by transposition duality
as `μ.transpose.rimHookRows ν.transpose`. -/
def rimHookCols (μ ν : YoungDiagram) : Finset ℕ := μ.transpose.rimHookRows ν.transpose

/-- Explicit defining formula for `PaperLib.YoungDiagram.rimHookCols`. -/
theorem rimHookCols_def (μ ν : YoungDiagram) :
    rimHookCols μ ν = μ.transpose.rimHookRows ν.transpose := (rfl)

/-- A column index `j` belongs to `rimHookCols μ ν` if and only if `ν.colLen j < μ.colLen j`. -/
@[simp, grind =]
theorem mem_rimHookCols {μ ν : YoungDiagram} {j : ℕ} :
    j ∈ rimHookCols μ ν ↔ ν.colLen j < μ.colLen j := by
  rw [rimHookCols_def, mem_rimHookRows, rowLen_transpose, rowLen_transpose]

/-- Transposing both diagrams exchanges `rimHookCols` with `YoungDiagram.rimHookRows`. -/
@[simp, grind =]
theorem rimHookCols_transpose (μ ν : YoungDiagram) :
    rimHookCols μ.transpose ν.transpose = μ.rimHookRows ν := by
  rw [rimHookCols_def, transpose_transpose, transpose_transpose]

/-- The width of a rim hook `μ / ν`, defined via transposition duality as the height of
`μ.transpose / ν.transpose`. For any rim hook `μ.IsRimHook ν`, this equals
`(rimHookCols μ ν).card - 1`. -/
def rimHookWidth (μ ν : YoungDiagram) : ℕ := μ.transpose.rimHookHeight ν.transpose

/-- Explicit defining formula for `PaperLib.YoungDiagram.rimHookWidth`. -/
theorem rimHookWidth_def (μ ν : YoungDiagram) :
    rimHookWidth μ ν = μ.transpose.rimHookHeight ν.transpose := (rfl)

/-- The rim-hook width of `μ / ν` equals the rim-hook height of `μ.transpose / ν.transpose`. -/
theorem rimHookWidth_eq_rimHookHeight_transpose (μ ν : YoungDiagram) :
    rimHookWidth μ ν = μ.transpose.rimHookHeight ν.transpose := (rfl)

/-- The rim-hook height of `μ.transpose / ν.transpose` equals `rimHookWidth μ ν`. -/
theorem rimHookHeight_transpose_eq_rimHookWidth (μ ν : YoungDiagram) :
    μ.transpose.rimHookHeight ν.transpose = rimHookWidth μ ν := (rfl)

/-- **Geometric cell characterization of rim-hook removal**: for `x ∈ μ`, a cell `c` lies in the
removed rim hook `μ.rimHookCells x` if and only if `c ∈ μ`, `x.1 ≤ c.1`, `x.2 ≤ c.2`, and
`(c.1 + 1, c.2 + 1) ∉ μ`. -/
theorem mem_rimHookCells_iff {μ : YoungDiagram} {x c : ℕ × ℕ} (hx : x ∈ μ) :
    c ∈ μ.rimHookCells x ↔ c ∈ μ ∧ x.1 ≤ c.1 ∧ x.2 ≤ c.2 ∧ (c.1 + 1, c.2 + 1) ∉ μ := by
  rcases x with ⟨a, b⟩; rcases c with ⟨i, j⟩
  rw [mem_rimHookCells]
  refine ⟨fun ⟨_, hc, hnot⟩ ↦ ?_, fun ⟨hc, hai, hbj, hdiag⟩ ↦ ⟨hx, hc, ?_⟩⟩
  · have hrow : μ.removeRimHookRowLen (a, b) i ≤ j := by
      have h' : ¬ j < (μ.removeRimHook (a, b)).rowLen i := by
        simpa [mem_iff_lt_rowLen] using hnot
      rw [rowLen_removeRimHook hx] at h'; omega
    have hj_lt : j < μ.rowLen i := mem_iff_lt_rowLen.mp hc
    rw [removeRimHookRowLen_def] at hrow; simp only at hrow
    by_cases hia : i < a
    · simp only [hia, ↓reduceIte] at hrow; omega
    · simp only [hia, ↓reduceIte] at hrow
      have hai : a ≤ i := by omega
      by_cases hic : i + 1 < μ.colLen b
      · simp only [hic, ↓reduceIte] at hrow
        have hb_lt : b < μ.rowLen (i + 1) := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hic)
        refine ⟨hc, hai, by omega, ?_⟩
        simp only [mem_iff_lt_rowLen]; omega
      · simp only [hic, ↓reduceIte] at hrow
        by_cases hceq : i + 1 = μ.colLen b
        · simp only [hceq, ↓reduceIte] at hrow
          refine ⟨hc, hai, hrow, fun hmem ↦ ?_⟩
          have hib : (i + 1, b) ∈ μ :=
            μ.isLowerSet (show ((i + 1, b) : ℕ × ℕ) ≤ (i + 1, j + 1) from ⟨le_rfl, by omega⟩)
              hmem
          have : i + 1 < μ.colLen b := mem_iff_lt_colLen.mp hib; omega
        · simp only [hceq, ↓reduceIte] at hrow; omega
  · rw [mem_iff_lt_rowLen, rowLen_removeRimHook hx, removeRimHookRowLen_def]
    simp only [not_lt]
    have hia : ¬ i < a := by omega
    simp only [hia, ↓reduceIte]
    have hi_lt : i < μ.colLen b := mem_iff_lt_colLen.mp <|
      μ.isLowerSet (show ((i, b) : ℕ × ℕ) ≤ (i, j) from ⟨le_rfl, hbj⟩) hc
    by_cases hic : i + 1 < μ.colLen b
    · simp only [hic, ↓reduceIte]
      have : ¬ j + 1 < μ.rowLen (i + 1) := by simpa [mem_iff_lt_rowLen] using hdiag
      omega
    · simp only [hic, ↓reduceIte]
      have hceq : i + 1 = μ.colLen b := by omega
      simp only [hceq, ↓reduceIte]; exact hbj

/-- **Transpose commutation of cell-indexed rim-hook removal**:
`(μ.removeRimHook x).transpose = μ.transpose.removeRimHook x.swap`. -/
theorem removeRimHook_transpose (μ : YoungDiagram) (x : ℕ × ℕ) :
    (μ.removeRimHook x).transpose = μ.transpose.removeRimHook x.swap := by
  by_cases hx : x ∈ μ
  · have hx' : x.swap ∈ μ.transpose := by simpa [mem_transpose] using hx
    ext c
    by_cases hc : c ∈ μ.transpose
    · have hc' : c.swap ∈ μ := mem_transpose.mp hc
      have hiff : c.swap ∈ μ.rimHookCells x ↔ c ∈ μ.transpose.rimHookCells x.swap := by
        rw [mem_rimHookCells_iff hx, mem_rimHookCells_iff hx']
        simp [mem_transpose, Prod.swap, and_left_comm]
      have hL : c ∈ (μ.removeRimHook x).transpose ↔ c.swap ∉ μ.rimHookCells x := by
        rw [mem_transpose, mem_rimHookCells]; simp [hx, hc']
      have hR : c ∈ μ.transpose.removeRimHook x.swap ↔ c ∉ μ.transpose.rimHookCells x.swap := by
        rw [mem_rimHookCells]; simp [hx', hc]
      rw [mem_cells, mem_cells, hL, hR, hiff]
    · have hL : c ∉ (μ.removeRimHook x).transpose := fun h ↦
        hc (mem_transpose.mpr (μ.removeRimHook_le x (mem_transpose.mp h)))
      have hR : c ∉ μ.transpose.removeRimHook x.swap := fun h ↦
        hc (μ.transpose.removeRimHook_le x.swap h)
      rw [mem_cells, mem_cells]; exact iff_of_false hL hR
  · have hx' : x.swap ∉ μ.transpose := by simpa [mem_transpose] using hx
    rw [removeRimHook_of_notMem hx, removeRimHook_of_notMem hx']

/-- Transposition preserves the rim-hook relation `YoungDiagram.IsRimHook`. -/
theorem isRimHook_transpose {μ ν : YoungDiagram} (h : μ.IsRimHook ν) :
    μ.transpose.IsRimHook ν.transpose := by
  let x : ℕ × ℕ := (rimHookTopLeftCell h : ℕ × ℕ)
  have hx : x ∈ μ := (mem_cells _).mp (rimHookTopLeftCell h).2
  have hx' : x.swap ∈ μ.transpose := by simpa [mem_transpose] using hx
  rw [← removeRimHook_rimHookTopLeftCell h, removeRimHook_transpose]
  exact isRimHook_removeRimHook hx'

/-- Transposition is an equivalence on the rim-hook relation `YoungDiagram.IsRimHook`. -/
theorem isRimHook_transpose_iff {μ ν : YoungDiagram} :
    μ.transpose.IsRimHook ν.transpose ↔ μ.IsRimHook ν :=
  ⟨fun h ↦ by
    have h' := isRimHook_transpose h
    rwa [transpose_transpose, transpose_transpose] at h', isRimHook_transpose⟩

/-- For any rim hook `μ / ν`, its width equals `(rimHookCols μ ν).card - 1`. -/
theorem rimHookWidth_eq_card_rimHookCols_sub_one {μ ν : YoungDiagram} (h : μ.IsRimHook ν) :
    rimHookWidth μ ν = (rimHookCols μ ν).card - 1 := by
  obtain ⟨a, b, hab, hIcc⟩ := (isRimHook_transpose h).exists_rimHookRows_eq_Icc
  rw [rimHookWidth_def, rimHookCols_def, rimHookHeight_eq_sub hIcc, hIcc, Nat.card_Icc]; omega

/-- For `x ∈ μ`, the width of the rim hook `μ / (μ.removeRimHook x)` equals the arm length
`μ.armLength x`. -/
@[simp, grind =]
theorem rimHookWidth_removeRimHook {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    rimHookWidth μ (μ.removeRimHook x) = μ.armLength x := by
  have hx' : x.swap ∈ μ.transpose := by simpa [mem_transpose] using hx
  rw [rimHookWidth_eq_rimHookHeight_transpose, removeRimHook_transpose,
    rimHookHeight_removeRimHook hx', legLength_transpose, Prod.swap_swap]

/-- **Height–width–size identity for rim hooks**: for every rim hook `μ / ν`,
`μ.rimHookHeight ν + rimHookWidth μ ν + 1 = μ.card - ν.card`. -/
theorem rimHookHeight_add_rimHookWidth_add_one {μ ν : YoungDiagram} (h : μ.IsRimHook ν) :
    μ.rimHookHeight ν + rimHookWidth μ ν + 1 = μ.card - ν.card := by
  let x : ℕ × ℕ := (rimHookTopLeftCell h : ℕ × ℕ)
  have hx : x ∈ μ := (mem_cells _).mp (rimHookTopLeftCell h).2
  have hν : μ.removeRimHook x = ν := removeRimHook_rimHookTopLeftCell h
  have hcard := card_removeRimHook_add_hookLength hx
  rw [hν, hookLength_def] at hcard
  rw [← hν, rimHookHeight_removeRimHook hx, rimHookWidth_removeRimHook hx, hν]; omega

/-- **Transpose height identity for rim hooks**: for every rim hook `μ / ν`,
`μ.transpose.rimHookHeight ν.transpose + μ.rimHookHeight ν + 1 = μ.card - ν.card`. -/
theorem rimHookHeight_transpose_add {μ ν : YoungDiagram} (h : μ.IsRimHook ν) :
    μ.transpose.rimHookHeight ν.transpose + μ.rimHookHeight ν + 1 = μ.card - ν.card := by
  have hsum := rimHookHeight_add_rimHookWidth_add_one h
  rw [rimHookWidth_eq_rimHookHeight_transpose] at hsum; omega

/-- **Transpose sign identity for rim hooks**: for every rim hook `μ / ν`,
`(-1) ^ ht(μᵀ / νᵀ) = (-1) ^ (|μ| - |ν| - 1) * (-1) ^ ht(μ / ν)` in `ℤ`. -/
theorem neg_one_pow_rimHookHeight_transpose {μ ν : YoungDiagram} (h : μ.IsRimHook ν) :
    (-1 : ℤ) ^ (μ.transpose.rimHookHeight ν.transpose) =
      (-1 : ℤ) ^ (μ.card - ν.card - 1) * (-1 : ℤ) ^ (μ.rimHookHeight ν) := by
  have hadd := rimHookHeight_transpose_add h
  have hlt := h.card_lt
  have heq : μ.card - ν.card - 1 =
      μ.transpose.rimHookHeight ν.transpose + μ.rimHookHeight ν := by omega
  rw [heq, neg_one_pow_add_mul_pow]

/-! ### Hook-length monotonicity and corner-erasure ratios -/

/-- Arm length is monotone with respect to Young-diagram inclusion. -/
theorem armLength_le_of_le {ν μ : YoungDiagram} (h : ν ≤ μ) (c : ℕ × ℕ) :
    ν.armLength c ≤ μ.armLength c := by
  rw [armLength_def, armLength_def]; have := rowLen_le_of_le h c.1; omega

/-- Leg length is monotone with respect to Young-diagram inclusion. -/
theorem legLength_le_of_le {ν μ : YoungDiagram} (h : ν ≤ μ) (c : ℕ × ℕ) :
    ν.legLength c ≤ μ.legLength c := by
  rw [legLength_def, legLength_def]; have := colLen_le_of_le h c.2; omega

/-- Hook length is monotone with respect to Young-diagram inclusion. -/
theorem hookLength_le_of_le {ν μ : YoungDiagram} (h : ν ≤ μ) (c : ℕ × ℕ) :
    ν.hookLength c ≤ μ.hookLength c := by
  rw [hookLength_def, hookLength_def]
  have := armLength_le_of_le h c; have := legLength_le_of_le h c; omega

/-- Erasing a corner `c` leaves the hook length unchanged for every cell outside row `c.1` and
column `c.2`. -/
theorem hookLength_erase_of_ne {μ : YoungDiagram} {c d : ℕ × ℕ} (hc : μ.IsCorner c)
    (h1 : d.1 ≠ c.1) (h2 : d.2 ≠ c.2) :
    (μ.erase c).hookLength d = μ.hookLength d := by
  simp [hookLength_def, armLength_def, legLength_def, hc.rowLen_erase, hc.colLen_erase,
    h1.symm, h2.symm]

/-- Every cell `(c.1, j)` strictly to the left of a corner `c` has hook length at least `2`. -/
theorem two_le_hookLength_of_lt_corner_snd {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c)
    {j : ℕ} (hj : j < c.2) :
    2 ≤ μ.hookLength (c.1, j) := by
  rw [hookLength_def, armLength_def, hc.rowLen_eq_snd_add_one]; omega

/-- Every cell `(i, c.2)` strictly above a corner `c` has hook length at least `2`. -/
theorem two_le_hookLength_of_lt_corner_fst {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c)
    {i : ℕ} (hi : i < c.1) :
    2 ≤ μ.hookLength (i, c.2) := by
  rw [hookLength_def, legLength_def, hc.colLen_eq_fst_add_one]; omega

/-- Erasing a corner `c` decreases by `1` the hook length of `(c.1, j)` for `j < c.2`. -/
theorem hookLength_erase_same_row {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c)
    {j : ℕ} (hj : j < c.2) :
    (μ.erase c).hookLength (c.1, j) + 1 = μ.hookLength (c.1, j) := by
  simp only [hookLength_def, armLength_def, legLength_def, hc.rowLen_erase, hc.colLen_erase,
    ↓reduceIte, hj.ne', hc.rowLen_eq_snd_add_one]; omega

/-- Erasing a corner `c` decreases by `1` the hook length of `(i, c.2)` for `i < c.1`. -/
theorem hookLength_erase_same_col {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c)
    {i : ℕ} (hi : i < c.1) :
    (μ.erase c).hookLength (i, c.2) + 1 = μ.hookLength (i, c.2) := by
  simp only [hookLength_def, armLength_def, legLength_def, hc.rowLen_erase, hc.colLen_erase,
    ↓reduceIte, hi.ne', hc.colLen_eq_fst_add_one]; omega

private theorem filter_cells_erase_row {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c) :
    ((μ.erase c).cells.filter fun d ↦ d.1 = c.1) =
      (Finset.range c.2).map
        ⟨fun j ↦ (c.1, j), fun _ _ h ↦ by simpa using congrArg Prod.snd h⟩ := by
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, mem_cells, hc.mem_erase_iff, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨⟨hmem, hne⟩, rfl⟩
    have hj : j < μ.rowLen c.1 := mem_iff_lt_rowLen.mp hmem
    rw [hc.rowLen_eq_snd_add_one] at hj
    have hjne : j ≠ c.2 := fun h ↦ hne (Prod.ext rfl h)
    exact ⟨j, by omega, rfl⟩
  · rintro ⟨k, hk, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    refine ⟨⟨mem_iff_lt_rowLen.mpr ?_, fun h ↦ by have := congrArg Prod.snd h; omega⟩, rfl⟩
    rw [hc.rowLen_eq_snd_add_one]; omega

private theorem filter_cells_erase_col {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c) :
    (((μ.erase c).cells.filter fun d ↦ d.1 ≠ c.1).filter fun d ↦ d.2 = c.2) =
      (Finset.range c.1).map
        ⟨fun i ↦ (i, c.2), fun _ _ h ↦ by simpa using congrArg Prod.fst h⟩ := by
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, mem_cells, hc.mem_erase_iff, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨hmem, _⟩, hne1⟩, rfl⟩
    have hi : i < μ.colLen c.2 := mem_iff_lt_colLen.mp hmem
    rw [hc.colLen_eq_fst_add_one] at hi; exact ⟨i, by omega, rfl⟩
  · rintro ⟨k, hk, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    refine ⟨⟨⟨mem_iff_lt_colLen.mpr ?_, fun h ↦ by have := congrArg Prod.fst h; omega⟩,
      by omega⟩, rfl⟩
    rw [hc.colLen_eq_fst_add_one]; omega

private theorem prod_cells_erase_split {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c)
    (f : ℕ × ℕ → ℕ) :
    ∏ d ∈ (μ.erase c).cells, f d =
      (∏ j ∈ Finset.range c.2, f (c.1, j)) *
        (∏ i ∈ Finset.range c.1, f (i, c.2)) *
        (∏ d ∈ (((μ.erase c).cells.filter fun d ↦ d.1 ≠ c.1).filter fun d ↦ d.2 ≠ c.2), f d) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (μ.erase c).cells (fun d ↦ d.1 = c.1) f]
  rw [← Finset.prod_filter_mul_prod_filter_not ((μ.erase c).cells.filter fun d ↦ d.1 ≠ c.1)
    (fun d ↦ d.2 = c.2) f]
  rw [filter_cells_erase_row hc, filter_cells_erase_col hc, Finset.prod_map, Finset.prod_map,
    mul_assoc]; rfl

/-- **Corner-removal hook-length product identity**: erasing a corner `c` relates the global
hook-length products of `μ.erase c` and `μ` via the hook lengths in row `c.1` and column `c.2`. -/
theorem prod_hookLength_erase_mul {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c) :
    (∏ d ∈ (μ.erase c).cells, (μ.erase c).hookLength d) *
        (∏ j ∈ Finset.range c.2, μ.hookLength (c.1, j)) *
        (∏ i ∈ Finset.range c.1, μ.hookLength (i, c.2)) =
      (∏ d ∈ μ.cells, μ.hookLength d) *
        (∏ j ∈ Finset.range c.2, (μ.hookLength (c.1, j) - 1)) *
        (∏ i ∈ Finset.range c.1, (μ.hookLength (i, c.2) - 1)) := by
  have hcorner : μ.hookLength c = 1 := by
    rw [hookLength_def, armLength_def, legLength_def, hc.rowLen_eq_snd_add_one,
      hc.colLen_eq_fst_add_one]; omega
  have hμprod : ∏ d ∈ μ.cells, μ.hookLength d = ∏ d ∈ (μ.erase c).cells, μ.hookLength d := by
    rw [hc.cells_erase, ← Finset.mul_prod_erase μ.cells μ.hookLength ((mem_cells _).mpr hc.mem),
      hcorner, one_mul]
  rw [hμprod, prod_cells_erase_split hc (μ.erase c).hookLength,
    prod_cells_erase_split hc μ.hookLength]
  have hrow : ∏ j ∈ Finset.range c.2, (μ.erase c).hookLength (c.1, j) =
      ∏ j ∈ Finset.range c.2, (μ.hookLength (c.1, j) - 1) :=
    Finset.prod_congr rfl fun j hj ↦ by
      have := hookLength_erase_same_row hc (Finset.mem_range.mp hj); omega
  have hcol : ∏ i ∈ Finset.range c.1, (μ.erase c).hookLength (i, c.2) =
      ∏ i ∈ Finset.range c.1, (μ.hookLength (i, c.2) - 1) :=
    Finset.prod_congr rfl fun i hi ↦ by
      have := hookLength_erase_same_col hc (Finset.mem_range.mp hi); omega
  have hrest :
      ∏ d ∈ (((μ.erase c).cells.filter fun d ↦ d.1 ≠ c.1).filter fun d ↦ d.2 ≠ c.2),
        (μ.erase c).hookLength d =
      ∏ d ∈ (((μ.erase c).cells.filter fun d ↦ d.1 ≠ c.1).filter fun d ↦ d.2 ≠ c.2),
        μ.hookLength d :=
    Finset.prod_congr rfl fun d hd ↦ by
      simp only [Finset.mem_filter] at hd; exact hookLength_erase_of_ne hc hd.1.2 hd.2
  rw [hrow, hcol, hrest]; ring

/-- **Corner-removal degree ratio formula**: over any characteristic-zero field `K`, the ratio of
Frame–Robinson–Thrall standard-tableau counts `f^{μ⁻} / f^μ` at a corner `c` equals
`|μ|⁻¹` times the row-`c.1` and column-`c.2` products of `h_μ / (h_μ - 1)`. -/
theorem cast_standardCount_erase_div {K : Type*} [Field K] [CharZero K]
    {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c) :
    (TauCeti.standardCount (μ.erase c) : K) / (TauCeti.standardCount μ : K) =
      (μ.card : K)⁻¹ *
        (∏ j ∈ Finset.range c.2,
          (μ.hookLength (c.1, j) : K) / ((μ.hookLength (c.1, j) - 1 : ℕ) : K)) *
        (∏ i ∈ Finset.range c.1,
          (μ.hookLength (i, c.2) : K) / ((μ.hookLength (i, c.2) - 1 : ℕ) : K)) := by
  let Pμ : K := ∏ d ∈ μ.cells, (μ.hookLength d : K)
  let Pe : K := ∏ d ∈ (μ.erase c).cells, ((μ.erase c).hookLength d : K)
  let R : K := ∏ j ∈ Finset.range c.2, (μ.hookLength (c.1, j) : K)
  let R' : K := ∏ j ∈ Finset.range c.2, ((μ.hookLength (c.1, j) - 1 : ℕ) : K)
  let C : K := ∏ i ∈ Finset.range c.1, (μ.hookLength (i, c.2) : K)
  let C' : K := ∏ i ∈ Finset.range c.1, ((μ.hookLength (i, c.2) - 1 : ℕ) : K)
  have hhl_μ : (TauCeti.standardCount μ : K) * Pμ = (μ.card.factorial : K) := by
    dsimp only [Pμ]; exact_mod_cast TauCeti.standardCount_mul_prod_hookLength μ
  have hhl_e : (TauCeti.standardCount (μ.erase c) : K) * Pe = ((μ.erase c).card.factorial : K) := by
    dsimp only [Pe]; exact_mod_cast TauCeti.standardCount_mul_prod_hookLength (μ.erase c)
  have hprod : Pe * R * C = Pμ * R' * C' := by
    dsimp only [Pμ, Pe, R, R', C, C']; exact_mod_cast prod_hookLength_erase_mul hc
  have hfac : (μ.card.factorial : K) = (μ.card : K) * ((μ.erase c).card.factorial : K) := by
    have hnat : μ.card.factorial = μ.card * (μ.erase c).card.factorial := by
      rw [← hc.card_erase, Nat.factorial_succ]
    exact_mod_cast hnat
  have hcard_ne : (μ.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hc.card_erase; omega)
  have hf_ne : (TauCeti.standardCount μ : K) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hhl_μ
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero μ.card) hhl_μ.symm
  have hPe_ne : Pe ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hhl_e
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (μ.erase c).card) hhl_e.symm
  have hR'_ne : R' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ Nat.cast_ne_zero.mpr <| by
    have := two_le_hookLength_of_lt_corner_snd hc (Finset.mem_range.mp hj); omega
  have hC'_ne : C' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ Nat.cast_ne_zero.mpr <| by
    have := two_le_hookLength_of_lt_corner_fst hc (Finset.mem_range.mp hi); omega
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  change (TauCeti.standardCount (μ.erase c) : K) / (TauCeti.standardCount μ : K) =
    (μ.card : K)⁻¹ * (R / R') * (C / C')
  field_simp [hcard_ne, hf_ne, hR'_ne, hC'_ne]
  apply mul_right_cancel₀ hPe_ne
  linear_combination (μ.card : K) * R' * C' * hhl_e - R' * C' * hfac -
    R' * C' * hhl_μ - (TauCeti.standardCount μ : K) * hprod

/-! ### Skew border-strip (rim-hook) tableaux -/

/-- A **skew border-strip** (or **skew rim-hook**) **tableau** of shape `outer / inner` and length
`t`: a chain `inner = D₀ ⊂ D₁ ⊂ ⋯ ⊂ Dₜ = outer` of Young diagrams in which each consecutive skew
shape `D_{i+1} / D_i` is a rim hook (`YoungDiagram.IsRimHook`). -/
@[ext]
structure SkewRibbonTableau (inner outer : YoungDiagram) (t : ℕ) where
  /-- The sequence `D₀, D₁, …, Dₜ` of Young diagrams in the chain. -/
  chain : Fin (t + 1) → YoungDiagram
  /-- The chain begins at `inner`. -/
  chain_zero : chain 0 = inner
  /-- The chain terminates at `outer`. -/
  chain_last : chain (Fin.last t) = outer
  /-- Each consecutive skew shape `chain i.succ / chain i.castSucc` is a rim hook. -/
  isRimHook_step : ∀ i : Fin t, (chain i.succ).IsRimHook (chain i.castSucc)

attribute [simp, grind =] SkewRibbonTableau.chain_zero SkewRibbonTableau.chain_last

/-- Decidable equality on `PaperLib.YoungDiagram.SkewRibbonTableau inner outer t` via its
underlying chain. -/
instance instDecidableEqSkewRibbonTableau (inner outer : YoungDiagram) (t : ℕ) :
    DecidableEq (SkewRibbonTableau inner outer t) :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.chain = T₂.chain) SkewRibbonTableau.ext_iff.symm

namespace SkewRibbonTableau

section Basic

variable {inner outer : YoungDiagram} {t : ℕ} (T : SkewRibbonTableau inner outer t)

/-- Number of cells `(T.chain i.succ).card - (T.chain i.castSucc).card` added at step `i`. -/
def stepLen (i : Fin t) : ℕ := (T.chain i.succ).card - (T.chain i.castSucc).card

/-- Defining equation for `PaperLib.YoungDiagram.SkewRibbonTableau.stepLen`. -/
theorem stepLen_def (i : Fin t) :
    T.stepLen i = (T.chain i.succ).card - (T.chain i.castSucc).card := (rfl)

/-- Height `(T.chain i.succ).rimHookHeight (T.chain i.castSucc)` of the rim hook at step `i`. -/
def stepHeight (i : Fin t) : ℕ := (T.chain i.succ).rimHookHeight (T.chain i.castSucc)

/-- Defining equation for `PaperLib.YoungDiagram.SkewRibbonTableau.stepHeight`. -/
theorem stepHeight_def (i : Fin t) :
    T.stepHeight i = (T.chain i.succ).rimHookHeight (T.chain i.castSucc) := (rfl)

/-- Total height `∑ i : Fin t, T.stepHeight i` of a skew border-strip tableau. -/
def height : ℕ := ∑ i : Fin t, T.stepHeight i

/-- Defining equation for `PaperLib.YoungDiagram.SkewRibbonTableau.height`. -/
theorem height_def : T.height = ∑ i : Fin t, T.stepHeight i := (rfl)

/-- Sign `(-1 : ℤ) ^ T.height` of a skew border-strip tableau. -/
def sign : ℤ := (-1 : ℤ) ^ T.height

/-- Defining equation for `PaperLib.YoungDiagram.SkewRibbonTableau.sign`. -/
theorem sign_def : T.sign = (-1 : ℤ) ^ T.height := (rfl)

/-- The sign of a skew border-strip tableau factors as the product of step signs. -/
theorem sign_eq_prod : T.sign = ∏ i : Fin t, (-1 : ℤ) ^ T.stepHeight i := by
  rw [sign_def, height_def, Finset.prod_pow_eq_pow_sum]

/-- Every step of a skew border-strip tableau adds a positive number of cells. -/
theorem stepLen_pos (i : Fin t) : 0 < T.stepLen i := by
  have := (T.isRimHook_step i).card_lt; rw [stepLen_def]; omega

/-- Additive step-cardinality recurrence
`(T.chain i.succ).card = (T.chain i.castSucc).card + T.stepLen i`. -/
@[simp, grind =]
theorem card_chain_succ (i : Fin t) :
    (T.chain i.succ).card = (T.chain i.castSucc).card + T.stepLen i := by
  have := (T.isRimHook_step i).card_lt; rw [stepLen_def]; omega

/-- The diagram chain `T.chain` of a skew border-strip tableau is monotone. -/
theorem chain_mono : Monotone T.chain := by
  intro a b hab
  have haux : ∀ k : ℕ, ∀ (ha : a.val + k < t + 1), T.chain a ≤ T.chain ⟨a.val + k, ha⟩ := by
    intro k
    induction k with
    | zero =>
      intro ha; have : (⟨a.val + 0, ha⟩ : Fin (t + 1)) = a := Fin.ext (by simp)
      rw [this]
    | succ k ih =>
      intro ha; have ha' : a.val + k < t + 1 := by omega
      exact (ih ha').trans (T.isRimHook_step ⟨a.val + k, by omega⟩).le
  have hle := haux (b.val - a.val) (by omega)
  have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (t + 1)) = b := Fin.ext (by dsimp; omega)
  rwa [hb] at hle

/-- The step lengths of any skew border-strip tableau sum to `outer.card - inner.card`. -/
@[simp, grind =]
theorem sum_stepLen : ∑ i : Fin t, T.stepLen i = outer.card - inner.card := by
  have h := add_sum_fin_eq (fun k ↦ (T.chain k).card) T.stepLen T.card_chain_succ
  rw [T.chain_zero, T.chain_last] at h; omega

end Basic

/-- Existence of a skew border-strip tableau of shape `outer / inner` forces `inner ≤ outer`. -/
theorem inner_le_outer {inner outer : YoungDiagram} {t : ℕ}
    (T : SkewRibbonTableau inner outer t) : inner ≤ outer := by
  have hle := T.chain_mono (Fin.zero_le (Fin.last t))
  rwa [T.chain_zero, T.chain_last] at hle

/-- If `¬ inner ≤ outer`, then no skew border-strip tableau of shape `outer / inner` exists. -/
theorem isEmpty_of_not_le {inner outer : YoungDiagram} {t : ℕ} (h : ¬ inner ≤ outer) :
    IsEmpty (SkewRibbonTableau inner outer t) :=
  ⟨fun T ↦ h T.inner_le_outer⟩

section CastShape

variable {inner₁ inner₂ outer₁ outer₂ : YoungDiagram} {t : ℕ}
  (hi : inner₁ = inner₂) (ho : outer₁ = outer₂) (T : SkewRibbonTableau inner₁ outer₁ t)

/-- Transport a skew border-strip tableau along equalities of its inner and outer shapes without
altering its underlying chain. -/
def castShape : SkewRibbonTableau inner₂ outer₂ t :=
  ⟨T.chain, T.chain_zero.trans hi, T.chain_last.trans ho, T.isRimHook_step⟩

/-- Defining equation for `PaperLib.YoungDiagram.SkewRibbonTableau.castShape`. -/
theorem castShape_def :
    T.castShape hi ho = ⟨T.chain, T.chain_zero.trans hi, T.chain_last.trans ho,
      T.isRimHook_step⟩ := (rfl)

/-- `castShape` leaves the underlying diagram chain unchanged. -/
@[simp, grind =]
theorem chain_castShape : (T.castShape hi ho).chain = T.chain := (rfl)

/-- `castShape` preserves step lengths. -/
@[simp, grind =]
theorem stepLen_castShape : (T.castShape hi ho).stepLen = T.stepLen := (rfl)

/-- `castShape` preserves step heights. -/
@[simp, grind =]
theorem stepHeight_castShape : (T.castShape hi ho).stepHeight = T.stepHeight := (rfl)

/-- `castShape` preserves total height. -/
@[simp, grind =]
theorem height_castShape : (T.castShape hi ho).height = T.height := (rfl)

/-- `castShape` preserves sign. -/
@[simp, grind =]
theorem sign_castShape : (T.castShape hi ho).sign = T.sign := (rfl)

end CastShape

end SkewRibbonTableau

private theorem heq_skewRibbonTableau_of_chain_eq {inner₁ inner₂ outer₁ outer₂ : YoungDiagram}
    {t : ℕ} (hi : inner₁ = inner₂) (ho : outer₁ = outer₂)
    {T₁ : SkewRibbonTableau inner₁ outer₁ t} {T₂ : SkewRibbonTableau inner₂ outer₂ t}
    (hchain : T₁.chain = T₂.chain) : HEq T₁ T₂ := by
  subst hi; subst ho; exact heq_of_eq (SkewRibbonTableau.ext hchain)

/-! ### Structural equivalences and finiteness -/

/-- **Length-`0` equivalence**: skew border-strip tableaux of shape `outer / inner` and length `0`
are canonically equivalent to proofs `PLift (inner = outer)`. -/
def skewRibbonTableauZeroEquiv (inner outer : YoungDiagram) :
    SkewRibbonTableau inner outer 0 ≃ PLift (inner = outer) where
  toFun T := ⟨T.chain_zero.symm.trans T.chain_last⟩
  invFun h := ⟨fun _ ↦ inner, rfl, h.down, fun i ↦ Fin.elim0 i⟩
  left_inv T := SkewRibbonTableau.ext <| funext fun k ↦ by
    obtain rfl : k = 0 := Fin.eq_zero k; exact T.chain_zero.symm
  right_inv _ := Subsingleton.elim _ _

/-- The chain of `(skewRibbonTableauZeroEquiv inner outer).symm h` is constantly `inner`. -/
@[simp, grind =]
theorem skewRibbonTableauZeroEquiv_symm_chain (inner outer : YoungDiagram)
    (h : PLift (inner = outer)) (k : Fin 1) :
    ((skewRibbonTableauZeroEquiv inner outer).symm h).chain k = inner := (rfl)

/-- **Step-peeling equivalence**: splits a skew border-strip tableau
`T : SkewRibbonTableau inner outer (t + 1)` into its penultimate rim-hook subdiagram
`ν = T.chain (Fin.last t).castSucc` (satisfying `outer.IsRimHook ν` and `inner ≤ ν`) and the
prefix skew border-strip tableau `T' : SkewRibbonTableau inner ν t`. -/
def skewRibbonTableauSuccEquiv (inner outer : YoungDiagram) (t : ℕ) :
    SkewRibbonTableau inner outer (t + 1) ≃
      Σ ν : {ν : outer.rimHookSubdiagrams // inner ≤ ν.1},
        SkewRibbonTableau inner ν.1.1 t where
  toFun T :=
    ⟨⟨⟨T.chain (Fin.last t).castSucc, mem_rimHookSubdiagrams.mpr <| by
        have hstep := T.isRimHook_step (Fin.last t)
        rwa [Fin.succ_last, T.chain_last] at hstep⟩, by
        have hle := T.chain_mono (Fin.zero_le (Fin.last t).castSucc)
        rwa [T.chain_zero] at hle⟩,
      ⟨fun j ↦ T.chain j.castSucc, T.chain_zero, rfl, fun j ↦ T.isRimHook_step j.castSucc⟩⟩
  invFun p :=
    { chain := Fin.lastCases outer p.2.chain
      chain_zero := by
        have h0 : (0 : Fin (t + 2)) = (0 : Fin (t + 1)).castSucc := rfl
        rw [h0, Fin.lastCases_castSucc, p.2.chain_zero]
      chain_last := Fin.lastCases_last
      isRimHook_step := by
        intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, p.2.chain_last]
          exact mem_rimHookSubdiagrams.mp p.1.1.2
        · rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact p.2.isRimHook_step j }
  left_inv T := SkewRibbonTableau.ext <| funext fun k ↦
    Fin.lastCases (by simp) (fun j ↦ by simp) k
  right_inv p := by
    rcases p with ⟨ν, T'⟩
    have hν : Fin.lastCases outer T'.chain (Fin.last t).castSucc = ν.1.1 := by simp
    exact Sigma.ext (Subtype.ext (Subtype.ext hν))
      (heq_skewRibbonTableau_of_chain_eq rfl hν (funext fun j ↦ by simp))

section SuccEquiv

variable (inner outer : YoungDiagram) (t : ℕ)

/-- First projection of `skewRibbonTableauSuccEquiv` as a Young diagram. -/
@[simp, grind =]
theorem skewRibbonTableauSuccEquiv_fst_coe (T : SkewRibbonTableau inner outer (t + 1)) :
    ((skewRibbonTableauSuccEquiv inner outer t T).1.1 : YoungDiagram) =
      T.chain (Fin.last t).castSucc := (rfl)

/-- Chain of the prefix tableau produced by `skewRibbonTableauSuccEquiv`. -/
@[simp, grind =]
theorem skewRibbonTableauSuccEquiv_snd_chain (T : SkewRibbonTableau inner outer (t + 1))
    (j : Fin (t + 1)) :
    (skewRibbonTableauSuccEquiv inner outer t T).2.chain j = T.chain j.castSucc := (rfl)

/-- Step lengths of the prefix tableau under `skewRibbonTableauSuccEquiv`. -/
@[simp, grind =]
theorem stepLen_skewRibbonTableauSuccEquiv_snd (T : SkewRibbonTableau inner outer (t + 1))
    (j : Fin t) :
    (skewRibbonTableauSuccEquiv inner outer t T).2.stepLen j = T.stepLen j.castSucc := by
  rw [SkewRibbonTableau.stepLen_def, SkewRibbonTableau.stepLen_def,
    skewRibbonTableauSuccEquiv_snd_chain, skewRibbonTableauSuccEquiv_snd_chain, Fin.castSucc_succ]

/-- Step heights of the prefix tableau under `skewRibbonTableauSuccEquiv`. -/
@[simp, grind =]
theorem stepHeight_skewRibbonTableauSuccEquiv_snd (T : SkewRibbonTableau inner outer (t + 1))
    (j : Fin t) :
    (skewRibbonTableauSuccEquiv inner outer t T).2.stepHeight j = T.stepHeight j.castSucc := by
  rw [SkewRibbonTableau.stepHeight_def, SkewRibbonTableau.stepHeight_def,
    skewRibbonTableauSuccEquiv_snd_chain, skewRibbonTableauSuccEquiv_snd_chain, Fin.castSucc_succ]

variable (p : Σ ν : {ν : outer.rimHookSubdiagrams // inner ≤ ν.1}, SkewRibbonTableau inner ν.1.1 t)

/-- Last entry of the chain reconstructed by `(skewRibbonTableauSuccEquiv inner outer t).symm`. -/
@[grind =]
theorem skewRibbonTableauSuccEquiv_symm_chain_last :
    ((skewRibbonTableauSuccEquiv inner outer t).symm p).chain (Fin.last (t + 1)) = outer := by
  simp [skewRibbonTableauSuccEquiv]

/-- Prefix entries of the chain reconstructed by
`(skewRibbonTableauSuccEquiv inner outer t).symm`. -/
@[simp, grind =]
theorem skewRibbonTableauSuccEquiv_symm_chain_castSucc (j : Fin (t + 1)) :
    ((skewRibbonTableauSuccEquiv inner outer t).symm p).chain j.castSucc = p.2.chain j := by
  simp [skewRibbonTableauSuccEquiv]

/-- Prefix step lengths under `(skewRibbonTableauSuccEquiv inner outer t).symm`. -/
@[simp, grind =]
theorem stepLen_skewRibbonTableauSuccEquiv_symm_castSucc (j : Fin t) :
    ((skewRibbonTableauSuccEquiv inner outer t).symm p).stepLen j.castSucc = p.2.stepLen j := by
  rw [SkewRibbonTableau.stepLen_def, SkewRibbonTableau.stepLen_def, ← Fin.castSucc_succ,
    skewRibbonTableauSuccEquiv_symm_chain_castSucc, skewRibbonTableauSuccEquiv_symm_chain_castSucc]

/-- Final step length under `(skewRibbonTableauSuccEquiv inner outer t).symm`. -/
@[simp, grind =]
theorem stepLen_skewRibbonTableauSuccEquiv_symm_last :
    ((skewRibbonTableauSuccEquiv inner outer t).symm p).stepLen (Fin.last t) =
      outer.card - p.1.1.1.card := by
  rw [SkewRibbonTableau.stepLen_def, Fin.succ_last, skewRibbonTableauSuccEquiv_symm_chain_last,
    skewRibbonTableauSuccEquiv_symm_chain_castSucc, p.2.chain_last]

/-- Prefix step heights under `(skewRibbonTableauSuccEquiv inner outer t).symm`. -/
@[simp, grind =]
theorem stepHeight_skewRibbonTableauSuccEquiv_symm_castSucc (j : Fin t) :
    ((skewRibbonTableauSuccEquiv inner outer t).symm p).stepHeight j.castSucc =
      p.2.stepHeight j := by
  rw [SkewRibbonTableau.stepHeight_def, SkewRibbonTableau.stepHeight_def, ← Fin.castSucc_succ,
    skewRibbonTableauSuccEquiv_symm_chain_castSucc, skewRibbonTableauSuccEquiv_symm_chain_castSucc]

/-- Final step height under `(skewRibbonTableauSuccEquiv inner outer t).symm`. -/
@[simp, grind =]
theorem stepHeight_skewRibbonTableauSuccEquiv_symm_last :
    ((skewRibbonTableauSuccEquiv inner outer t).symm p).stepHeight (Fin.last t) =
      outer.rimHookHeight p.1.1.1 := by
  rw [SkewRibbonTableau.stepHeight_def, Fin.succ_last, skewRibbonTableauSuccEquiv_symm_chain_last,
    skewRibbonTableauSuccEquiv_symm_chain_castSucc, p.2.chain_last]

end SuccEquiv

/-- Constructive `Fintype` instance on `PaperLib.YoungDiagram.SkewRibbonTableau inner outer t`
by induction on `t` along `YoungDiagram.rimHookSubdiagrams`. -/
instance instFintypeSkewRibbonTableau (inner outer : YoungDiagram) (t : ℕ) :
    Fintype (SkewRibbonTableau inner outer t) := by
  induction t generalizing outer with
  | zero =>
    exact Fintype.ofEquiv (PLift (inner = outer)) (skewRibbonTableauZeroEquiv inner outer).symm
  | succ t ih =>
    let decLe : DecidablePred (fun ν : outer.rimHookSubdiagrams ↦ inner ≤ ν.1) :=
      fun ν ↦ decidable_of_iff (inner.cells ⊆ ν.1.cells) Iff.rfl
    let _ : Fintype {ν : outer.rimHookSubdiagrams // inner ≤ ν.1} :=
      @Subtype.fintype _ _ decLe inferInstance
    let _ : ∀ ν : {ν : outer.rimHookSubdiagrams // inner ≤ ν.1},
        Fintype (SkewRibbonTableau inner ν.1.1 t) := fun ν ↦ ih ν.1.1
    exact Fintype.ofEquiv
      (Σ ν : {ν : outer.rimHookSubdiagrams // inner ≤ ν.1}, SkewRibbonTableau inner ν.1.1 t)
      (skewRibbonTableauSuccEquiv inner outer t).symm

/-- **Straight-shape specialization**: skew border-strip tableaux of shape `outer / ⊥` and length
`t` identify canonically with straight-shape ribbon tableaux `outer.RibbonTableau t`. -/
def skewRibbonTableauBotEquiv (outer : YoungDiagram) (t : ℕ) :
    SkewRibbonTableau ⊥ outer t ≃ outer.RibbonTableau t where
  toFun T := ⟨T.chain, T.chain_zero, T.chain_last, T.isRimHook_step⟩
  invFun S := ⟨S.chain, S.chain_zero, S.chain_last, S.isRimHook_step⟩
  left_inv _ := rfl
  right_inv _ := rfl

section BotEquiv

variable (outer : YoungDiagram) (t : ℕ)

/-- `skewRibbonTableauBotEquiv` preserves the underlying chain. -/
@[simp, grind =]
theorem skewRibbonTableauBotEquiv_chain (T : SkewRibbonTableau ⊥ outer t) (k : Fin (t + 1)) :
    (skewRibbonTableauBotEquiv outer t T).chain k = T.chain k := (rfl)

/-- `(skewRibbonTableauBotEquiv outer t).symm` preserves the underlying chain. -/
@[simp, grind =]
theorem skewRibbonTableauBotEquiv_symm_chain (S : outer.RibbonTableau t) (k : Fin (t + 1)) :
    ((skewRibbonTableauBotEquiv outer t).symm S).chain k = S.chain k := (rfl)

/-- `skewRibbonTableauBotEquiv` preserves step lengths. -/
@[simp, grind =]
theorem stepLen_skewRibbonTableauBotEquiv (T : SkewRibbonTableau ⊥ outer t) (i : Fin t) :
    (skewRibbonTableauBotEquiv outer t T).stepLen i = T.stepLen i := by
  rw [_root_.YoungDiagram.RibbonTableau.stepLen_def, SkewRibbonTableau.stepLen_def]; rfl

/-- `skewRibbonTableauBotEquiv` preserves step heights. -/
@[simp, grind =]
theorem stepHeight_skewRibbonTableauBotEquiv (T : SkewRibbonTableau ⊥ outer t) (i : Fin t) :
    (skewRibbonTableauBotEquiv outer t T).stepHeight i = T.stepHeight i := by
  rw [_root_.YoungDiagram.RibbonTableau.stepHeight_def, SkewRibbonTableau.stepHeight_def]; rfl

/-- Under `skewRibbonTableauBotEquiv`, the sign of `T` equals the product of step signs of the
corresponding straight-shape ribbon tableau. -/
@[simp, grind =]
theorem sign_skewRibbonTableauBotEquiv (T : SkewRibbonTableau ⊥ outer t) :
    T.sign = ∏ i : Fin t, (-1 : ℤ) ^ (skewRibbonTableauBotEquiv outer t T).stepHeight i := by
  rw [T.sign_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ by rw [stepHeight_skewRibbonTableauBotEquiv]

end BotEquiv

/-- **Concatenation / splitting equivalence**: skew border-strip tableaux of shape `outer / inner`
and length `t₁ + t₂` correspond bijectively to triples `(mid, T₁, T₂)` with
`inner ≤ mid ≤ outer`, `T₁ : SkewRibbonTableau inner mid t₁`, and
`T₂ : SkewRibbonTableau mid outer t₂`. -/
def skewRibbonTableauSplitEquiv (inner outer : YoungDiagram) (t₁ t₂ : ℕ) :
    SkewRibbonTableau inner outer (t₁ + t₂) ≃
      Σ mid : {D : YoungDiagram // inner ≤ D ∧ D ≤ outer},
        SkewRibbonTableau inner mid.1 t₁ × SkewRibbonTableau mid.1 outer t₂ where
  toFun T :=
    let mid : YoungDiagram := T.chain ⟨t₁, by omega⟩
    have hmid_le : inner ≤ mid ∧ mid ≤ outer :=
      ⟨by have h := T.chain_mono (Fin.zero_le ⟨t₁, by omega⟩); rwa [T.chain_zero] at h,
       by have h := T.chain_mono (Fin.le_last ⟨t₁, by omega⟩); rwa [T.chain_last] at h⟩
    ⟨⟨mid, hmid_le⟩,
      ⟨⟨fun j ↦ T.chain ⟨j.val, by omega⟩, T.chain_zero, rfl, fun i ↦ by
          convert T.isRimHook_step ⟨i.val, by omega⟩ using 2 <;> exact Fin.ext rfl⟩,
       ⟨fun k ↦ T.chain ⟨t₁ + k.val, by omega⟩, rfl, by
          convert T.chain_last using 2; exact Fin.ext rfl, fun i ↦ by
          have h := T.isRimHook_step ⟨t₁ + i.val, by omega⟩
          convert h using 2 <;> exact Fin.ext (by simp [Nat.add_assoc])⟩⟩⟩
  invFun p :=
    let chainFn : Fin (t₁ + t₂ + 1) → YoungDiagram := fun m ↦
      if h : m.val ≤ t₁ then p.2.1.chain ⟨m.val, Nat.lt_succ_of_le h⟩
      else p.2.2.chain ⟨m.val - t₁, by omega⟩
    have hmid : p.2.1.chain (Fin.last t₁) = p.2.2.chain 0 :=
      p.2.1.chain_last.trans p.2.2.chain_zero.symm
    { chain := chainFn
      chain_zero := by simp [chainFn, p.2.1.chain_zero]
      chain_last := by
        simp only [chainFn, Fin.val_last]
        by_cases ht2 : t₂ = 0
        · subst ht2
          have h1 : t₁ + 0 ≤ t₁ := le_rfl
          simp only [h1, ↓reduceDIte]
          have hlast1 : (⟨t₁ + 0, Nat.lt_succ_of_le h1⟩ : Fin (t₁ + 1)) = Fin.last t₁ :=
            Fin.ext (by simp)
          have hlast2 : (0 : Fin (0 + 1)) = Fin.last 0 := Fin.ext rfl
          rw [hlast1, hmid, hlast2, p.2.2.chain_last]
        · have hnot : ¬ t₁ + t₂ ≤ t₁ := by omega
          simp only [hnot, ↓reduceDIte]
          have hlast : (⟨t₁ + t₂ - t₁, by omega⟩ : Fin (t₂ + 1)) = Fin.last t₂ :=
            Fin.ext (by dsimp; omega)
          rw [hlast, p.2.2.chain_last]
      isRimHook_step := by
        intro i
        by_cases hi : i.val < t₁
        · have h1 : i.val + 1 ≤ t₁ := by omega
          have h0 : i.val ≤ t₁ := by omega
          simp only [chainFn, Fin.val_succ, Fin.val_castSucc, h1, h0, ↓reduceDIte]
          exact p.2.1.isRimHook_step ⟨i.val, hi⟩
        · have h1 : ¬ i.val + 1 ≤ t₁ := by omega
          simp only [chainFn, Fin.val_succ, Fin.val_castSucc, h1, ↓reduceDIte]
          have hstep := p.2.2.isRimHook_step ⟨i.val - t₁, by omega⟩
          have hsucc : (⟨i.val + 1 - t₁, by omega⟩ : Fin (t₂ + 1)) =
              (⟨i.val - t₁, by omega⟩ : Fin t₂).succ := Fin.ext (by simp; omega)
          rw [hsucc]
          by_cases heq : i.val ≤ t₁
          · simp only [heq, ↓reduceDIte]
            have hlast1 : (⟨i.val, Nat.lt_succ_of_le heq⟩ : Fin (t₁ + 1)) = Fin.last t₁ :=
              Fin.ext (by simp; omega)
            have hzero2 : (⟨i.val - t₁, by omega⟩ : Fin t₂).castSucc = 0 :=
              Fin.ext (by simp; omega)
            rw [hlast1, hmid, ← hzero2]; exact hstep
          · simp only [heq, ↓reduceDIte]; exact hstep }
  left_inv T := SkewRibbonTableau.ext <| funext fun m ↦ by
    dsimp only
    by_cases hm : m.val ≤ t₁
    · simp only [hm, ↓reduceDIte]
    · simp only [hm, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := by
    rcases p with ⟨mid, T₁, T₂⟩
    have hmid : (if h : t₁ ≤ t₁ then T₁.chain ⟨t₁, Nat.lt_succ_of_le h⟩
        else T₂.chain ⟨t₁ - t₁, by omega⟩) = mid.1 := by
      simp only [le_refl, ↓reduceDIte]; exact T₁.chain_last
    refine Sigma.ext (Subtype.ext hmid) ?_
    have hT₁ : ∀ j : Fin (t₁ + 1),
        (if h : j.val ≤ t₁ then T₁.chain ⟨j.val, Nat.lt_succ_of_le h⟩
          else T₂.chain ⟨j.val - t₁, by omega⟩) = T₁.chain j := fun j ↦ by
      have hj : j.val ≤ t₁ := Nat.le_of_lt_succ j.isLt; simp only [hj, ↓reduceDIte]
    have hT₂ : ∀ k : Fin (t₂ + 1),
        (if h : t₁ + k.val ≤ t₁ then T₁.chain ⟨t₁ + k.val, Nat.lt_succ_of_le h⟩
          else T₂.chain ⟨t₁ + k.val - t₁, by omega⟩) = T₂.chain k := fun k ↦ by
      by_cases hk : k.val = 0
      · have hle : t₁ + k.val ≤ t₁ := by omega
        simp only [hle, ↓reduceDIte]
        have hlast : (⟨t₁ + k.val, Nat.lt_succ_of_le hle⟩ : Fin (t₁ + 1)) = Fin.last t₁ :=
          Fin.ext (by simp [hk])
        rw [hlast, T₁.chain_last, show k = 0 from Fin.ext hk, T₂.chain_zero]
      · have hnot : ¬ t₁ + k.val ≤ t₁ := by omega
        simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
    have hprod :
        ∀ {D : YoungDiagram} (hD : D = mid.1)
          (S₁ : SkewRibbonTableau inner D t₁) (S₂ : SkewRibbonTableau D outer t₂),
          S₁.chain = T₁.chain → S₂.chain = T₂.chain → HEq (S₁, S₂) (T₁, T₂) := by
      intro D hD S₁ S₂ h1 h2; subst hD
      exact heq_of_eq (Prod.ext (SkewRibbonTableau.ext h1) (SkewRibbonTableau.ext h2))
    exact hprod hmid _ _ (funext hT₁) (funext hT₂)

section SplitEquiv

variable (inner outer : YoungDiagram) (t₁ t₂ : ℕ) (T : SkewRibbonTableau inner outer (t₁ + t₂))

/-- The midpoint diagram produced by `skewRibbonTableauSplitEquiv` is `T.chain ⟨t₁, _⟩`. -/
@[simp, grind =]
theorem skewRibbonTableauSplitEquiv_fst_coe :
    ((skewRibbonTableauSplitEquiv inner outer t₁ t₂ T).1 : YoungDiagram) =
      T.chain ⟨t₁, by omega⟩ := (rfl)

/-- Chain of the prefix factor produced by `skewRibbonTableauSplitEquiv`. -/
@[simp, grind =]
theorem skewRibbonTableauSplitEquiv_snd_fst_chain (j : Fin (t₁ + 1)) :
    (skewRibbonTableauSplitEquiv inner outer t₁ t₂ T).2.1.chain j =
      T.chain ⟨j.val, by omega⟩ := (rfl)

/-- Chain of the suffix factor produced by `skewRibbonTableauSplitEquiv`. -/
@[simp, grind =]
theorem skewRibbonTableauSplitEquiv_snd_snd_chain (k : Fin (t₂ + 1)) :
    (skewRibbonTableauSplitEquiv inner outer t₁ t₂ T).2.2.chain k =
      T.chain ⟨t₁ + k.val, by omega⟩ := (rfl)

/-- **Height additivity under splitting**: the total height of `T` equals the sum of the heights of
its prefix and suffix factors under `skewRibbonTableauSplitEquiv`. -/
@[simp, grind =]
theorem height_skewRibbonTableauSplitEquiv :
    (skewRibbonTableauSplitEquiv inner outer t₁ t₂ T).2.1.height +
        (skewRibbonTableauSplitEquiv inner outer t₁ t₂ T).2.2.height = T.height := by
  rw [SkewRibbonTableau.height_def, SkewRibbonTableau.height_def, SkewRibbonTableau.height_def,
    Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  · simp only [SkewRibbonTableau.stepHeight_def, skewRibbonTableauSplitEquiv_snd_fst_chain,
      Fin.val_succ, Fin.val_castSucc]; congr 2
  · simp only [SkewRibbonTableau.stepHeight_def, skewRibbonTableauSplitEquiv_snd_snd_chain,
      Fin.val_succ, Fin.val_castSucc]; congr 2

/-- **Sign multiplicativity under splitting**: the sign of `T` equals the product of the signs of
its prefix and suffix factors under `skewRibbonTableauSplitEquiv`. -/
@[simp, grind =]
theorem sign_skewRibbonTableauSplitEquiv :
    (skewRibbonTableauSplitEquiv inner outer t₁ t₂ T).2.1.sign *
        (skewRibbonTableauSplitEquiv inner outer t₁ t₂ T).2.2.sign = T.sign := by
  rw [SkewRibbonTableau.sign_def, SkewRibbonTableau.sign_def, SkewRibbonTableau.sign_def,
    ← pow_add, height_skewRibbonTableauSplitEquiv]

end SplitEquiv

/-- **Transpose equivalence on skew border-strip tableaux**: applying `YoungDiagram.transpose`
entrywise gives a bijection `SkewRibbonTableau inner outer t ≃
SkewRibbonTableau inner.transpose outer.transpose t`. -/
def skewRibbonTableauTransposeEquiv (inner outer : YoungDiagram) (t : ℕ) :
    SkewRibbonTableau inner outer t ≃ SkewRibbonTableau inner.transpose outer.transpose t where
  toFun T :=
    { chain := fun k ↦ (T.chain k).transpose
      chain_zero := congrArg YoungDiagram.transpose T.chain_zero
      chain_last := congrArg YoungDiagram.transpose T.chain_last
      isRimHook_step := fun i ↦ isRimHook_transpose (T.isRimHook_step i) }
  invFun S :=
    { chain := fun k ↦ (S.chain k).transpose
      chain_zero := by rw [S.chain_zero, transpose_transpose]
      chain_last := by rw [S.chain_last, transpose_transpose]
      isRimHook_step := fun i ↦ isRimHook_transpose (S.isRimHook_step i) }
  left_inv T := SkewRibbonTableau.ext <| funext fun k ↦ transpose_transpose (T.chain k)
  right_inv S := SkewRibbonTableau.ext <| funext fun k ↦ transpose_transpose (S.chain k)

/-- Chain evaluation of `skewRibbonTableauTransposeEquiv`. -/
@[simp, grind =]
theorem skewRibbonTableauTransposeEquiv_chain (inner outer : YoungDiagram) (t : ℕ)
    (T : SkewRibbonTableau inner outer t) (k : Fin (t + 1)) :
    (skewRibbonTableauTransposeEquiv inner outer t T).chain k = (T.chain k).transpose := (rfl)

/-- Chain evaluation of `(skewRibbonTableauTransposeEquiv inner outer t).symm`. -/
@[simp, grind =]
theorem skewRibbonTableauTransposeEquiv_symm_chain (inner outer : YoungDiagram) (t : ℕ)
    (S : SkewRibbonTableau inner.transpose outer.transpose t) (k : Fin (t + 1)) :
    ((skewRibbonTableauTransposeEquiv inner outer t).symm S).chain k =
      (S.chain k).transpose := (rfl)

/-- Transposing a skew border-strip tableau preserves every step length. -/
@[simp, grind =]
theorem stepLen_skewRibbonTableauTransposeEquiv (inner outer : YoungDiagram) (t : ℕ)
    (T : SkewRibbonTableau inner outer t) (i : Fin t) :
    (skewRibbonTableauTransposeEquiv inner outer t T).stepLen i = T.stepLen i := by
  rw [SkewRibbonTableau.stepLen_def, SkewRibbonTableau.stepLen_def,
    skewRibbonTableauTransposeEquiv_chain, skewRibbonTableauTransposeEquiv_chain,
    card_transpose, card_transpose]

/-- **Global transpose height identity**: for any skew border-strip tableau `T` of shape
`outer / inner` and length `t`, `ht(Tᵀ) + ht(T) + t = |outer| - |inner|`. -/
theorem height_skewRibbonTableauTransposeEquiv_add (inner outer : YoungDiagram) (t : ℕ)
    (T : SkewRibbonTableau inner outer t) :
    (skewRibbonTableauTransposeEquiv inner outer t T).height + T.height + t =
      outer.card - inner.card := by
  have hsum :
      ∑ i : Fin t,
          ((skewRibbonTableauTransposeEquiv inner outer t T).stepHeight i + T.stepHeight i + 1) =
        ∑ i : Fin t, T.stepLen i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SkewRibbonTableau.stepHeight_def, SkewRibbonTableau.stepHeight_def,
      SkewRibbonTableau.stepLen_def, skewRibbonTableauTransposeEquiv_chain,
      skewRibbonTableauTransposeEquiv_chain]
    exact rimHookHeight_transpose_add (T.isRimHook_step i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, ← SkewRibbonTableau.height_def,
    ← SkewRibbonTableau.height_def, T.sum_stepLen] at hsum
  exact hsum

/-- **Global transpose sign identity**: for any skew border-strip tableau `T` of shape
`outer / inner` and length `t`, `sgn(Tᵀ) = (-1) ^ (|outer| - |inner| - t) * sgn(T)`. -/
theorem sign_skewRibbonTableauTransposeEquiv (inner outer : YoungDiagram) (t : ℕ)
    (T : SkewRibbonTableau inner outer t) :
    (skewRibbonTableauTransposeEquiv inner outer t T).sign =
      (-1 : ℤ) ^ (outer.card - inner.card - t) * T.sign := by
  have hadd := height_skewRibbonTableauTransposeEquiv_add inner outer t T
  have htle : t ≤ outer.card - inner.card := by
    calc
      t = ∑ _i : Fin t, 1 := by simp
      _ ≤ ∑ i : Fin t, T.stepLen i := Finset.sum_le_sum fun i _ ↦ T.stepLen_pos i
      _ = outer.card - inner.card := T.sum_stepLen
  have heq : outer.card - inner.card - t =
      (skewRibbonTableauTransposeEquiv inner outer t T).height + T.height := by omega
  rw [SkewRibbonTableau.sign_def, SkewRibbonTableau.sign_def, heq, neg_one_pow_add_mul_pow]

/-! ### Non-degenerate concrete witnesses on `(3, 2) / (1)` -/

private def diagram32 : YoungDiagram := ofRowLens [3, 2] (by decide)

private def diagram22 : YoungDiagram := ofRowLens [2, 2] (by decide)

private def diagram1 : YoungDiagram := ofRowLens [1] (by decide)

private theorem rowLen_ofRowLens_eq_getD {w : List ℕ} (hw : w.SortedGE) (i : ℕ) :
    (ofRowLens w hw).rowLen i = w.getD i 0 := by
  by_cases hi : i < w.length
  · simpa [List.getD_eq_getElem?_getD, hi] using rowLen_ofRowLens (⟨i, hi⟩ : Fin w.length)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    by_contra hne
    obtain ⟨hlt, _⟩ := mem_ofRowLens.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
    exact hi hlt

private theorem isRimHook_22_1 : diagram22.IsRimHook diagram1 := by
  have h22 : ∀ i, diagram22.rowLen i = [2, 2].getD i 0 := rowLen_ofRowLens_eq_getD _
  have h1 : ∀ i, diagram1.rowLen i = [1].getD i 0 := rowLen_ofRowLens_eq_getD _
  refine ⟨?_, ?_, Set.ordConnected_iff.mpr ?_, ?_⟩
  · rintro ⟨i, j⟩ hc; rw [mem_iff_lt_rowLen] at hc ⊢; rw [h1] at hc; rw [h22]
    rcases i with _ | _ | i <;> simp_all
  · intro heq; have h0 := congrArg (fun D : YoungDiagram ↦ D.rowLen 0) heq
    rw [h22, h1] at h0; simp at h0
  · rintro i hi k hk _ j ⟨hij, hjk⟩
    simp only [Set.mem_ofPred_eq, h22, h1] at hi hk ⊢
    rcases i with _ | _ | i <;> rcases k with _ | _ | k <;> rcases j with _ | _ | j <;> simp_all
  · intro i hi hi1; rw [h22, h1] at hi hi1 ⊢; rcases i with _ | _ | i <;> simp_all

private theorem isCorner_32_11 : diagram32.IsCorner (1, 1) := by
  rw [isCorner_def]; simp [diagram32, mem_ofRowLens]

private theorem isCorner_32_02 : diagram32.IsCorner (0, 2) := by
  rw [isCorner_def]; simp [diagram32, mem_ofRowLens]

private theorem erase_32_02 : diagram32.erase (0, 2) = diagram22 := by
  have h32 : ∀ i, diagram32.rowLen i = [3, 2].getD i 0 := rowLen_ofRowLens_eq_getD _
  have h22 : ∀ i, diagram22.rowLen i = [2, 2].getD i 0 := rowLen_ofRowLens_eq_getD _
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, isCorner_32_02.rowLen_erase,
    h32, h22]
  rcases i with _ | _ | i <;> simp

private def witnessTableau32 : SkewRibbonTableau diagram1 diagram32 2 where
  chain := ![diagram1, diagram22, diagram32]
  chain_zero := rfl
  chain_last := rfl
  isRimHook_step := by
    intro i; fin_cases i
    · exact isRimHook_22_1
    · simpa [erase_32_02] using isCorner_32_02.isRimHook_erase

example : Nonempty (SkewRibbonTableau diagram1 diagram32 2) := ⟨witnessTableau32⟩

example :
    (skewRibbonTableauTransposeEquiv diagram1 diagram32 2 witnessTableau32).height +
      witnessTableau32.height + 2 = diagram32.card - diagram1.card :=
  height_skewRibbonTableauTransposeEquiv_add diagram1 diagram32 2 witnessTableau32

example :
    (TauCeti.standardCount (diagram32.erase (1, 1)) : ℚ) /
        (TauCeti.standardCount diagram32 : ℚ) =
      (diagram32.card : ℚ)⁻¹ *
        (∏ j ∈ Finset.range 1,
          (diagram32.hookLength (1, j) : ℚ) / ((diagram32.hookLength (1, j) - 1 : ℕ) : ℚ)) *
        (∏ i ∈ Finset.range 1,
          (diagram32.hookLength (i, 1) : ℚ) / ((diagram32.hookLength (i, 1) - 1 : ℕ) : ℚ)) :=
  cast_standardCount_erase_div isCorner_32_11

end PaperLib.YoungDiagram
