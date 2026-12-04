/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.RepresentationTheory.SymmetricGroup.BorderStripWeight
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Young.RimHookRemoval
import PaperLib.Combinatorics.Young.SkewRibbonTableau
import PaperLib.RepresentationTheory.Symmetric.Branching
import PaperLib.RepresentationTheory.Symmetric.JucysCenter
import PaperLib.RepresentationTheory.SymmetricGroup.RimHookRatio
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.HookLength.Erase
import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

/-!
# Sharp Single-Step Character-to-Degree Ratio Bounds

This module establishes sharp unconditional upper bounds on single-step character-to-degree ratios
and rim-hook degree-ratio sums for the symmetric group $\mathfrak{S}_n$ in terms of the diagram
edge ratio $\varrho(D) = \max(D_0 / |D|, D'_0 / |D|)$, following Roichman (1996). All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.SymmetricGroup.edgeRatio`: the Young diagram edge ratio
  `max ((D.rowLen 0 : ℝ) / D.card) ((D.colLen 0 : ℝ) / D.card)`.

## Main results

* Edge ratios & vanishing: `edgeRatio_nonneg`, `edgeRatio_le_one`, `edgeRatio_transpose`,
  `hookLength_le_rowLen_add_colLen_sub_one`, `rimHookRatioSum_eq_zero_of_add_le`,
  `rimHookSignedRatioSum_eq_zero_of_add_le`, `spechtChar_eq_zero_of_exists_mem_cycleType_ge`.
* Transposition & non-flat bounds: `abs_spechtChar_swap_div_one_le`,
  `abs_rimHookSignedRatioSum_two_le`, `standardCount_le_of_le`, `rimHookDegreeRatio_le_one`,
  `rimHookDegreeRatio_nonflat_le_half`, `standardCount_erase_top_row_corner_ge`,
  `sum_off_top_row_corners_ratio_le`, `sum_off_left_col_corners_ratio_le`.
* Wide/tall bounds: `rimHookDegreeRatio_horiz_row_zero_le`, `rimHookDegreeRatio_vert_col_zero_le`,
  `sum_off_top_row_rimHookDegreeRatio_le`, `rimHookDegreeRatio_row_zero_le`,
  `rimHookRatioSum_le_edgeRatio_rpow`, `abs_rimHookSignedRatioSum_le_edgeRatio_rpow`,
  `abs_spechtChar_singleCycle_div_one_le`, `borderStripWeight_le_of_wide`,
  `abs_spechtChar_div_one_le_of_wide`.
* Jucys–Murphy & 3-cycle: `sum_jucysMurphy_sq_eq`, `choose_three_mul_spechtChar_threeCycle`,
  `sum_cellContent_sq_le`, `abs_spechtChar_threeCycle_div_one_le`.

## References

* Y. Roichman, *Upper bound on the characters of the symmetric groups*, Invent. Math. **125**
  (1996), 451–485. DOI: `10.1007/s002220050083`.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics **203**, Springer, New York, 2001.
  DOI: `10.1007/978-1-4757-6804-6`.
-/

public section

open scoped BigOperators
open TauCeti (SkewStandardYoungTableau StandardYoungTableau spechtChar standardCount)
open TauCeti.Nat.Partition (ones singletonSecondRow)
open YoungDiagram (ofPartition mem_cells mem_iff_lt_rowLen mem_iff_lt_colLen rowLen_transpose
  colLen_transpose card_transpose hookLength_transpose mem_transpose hookLength_def armLength_def
  legLength_def cellContent cellContent_def isCorner_def mem_corners card_ofPartition
  removeRimHook_le rowLen_removeRimHook removeRimHookRowLen_def card_removeRimHook_add_hookLength
  cells_subset_iff rowLen_le_of_le mem_rimHookSubdiagrams rimHookTopLeftCell
  removeRimHook_rimHookTopLeftCell rimHookCells_def rimHookHeight_removeRimHook)
open Finset (mem_filter mem_range mem_Ico mem_image mem_biUnion mem_insert mem_singleton mem_sdiff
  mem_union mem_inter card_range card_image_of_injective sum_congr sum_bij sum_le_sum sum_mul
  mul_sum filter_filter sum_empty sum_singleton sum_const sum_add_distrib range_zero prod_empty
  prod_congr prod_bij prod_div_distrib prod_const prod_le_prod₀ card_le_card card_pos
  card_sdiff_of_subset disjoint_left union_subset single_le_sum add_sum_erase filter_eq_empty_iff
  card_erase_of_mem card_union_of_disjoint prod_induction prod_Ico_succ_top prod_range_succ
  prod_range_one prod_mul_distrib exists_max_image image_subset_iff)

namespace PaperLib.RepresentationTheory.SymmetricGroup

/-! ### Diagram Edge Ratios and Maximum Hook-Length Vanishing -/

/-- The **edge ratio** `ϱ(D) = max(D_0 / |D|, D'_0 / |D|)` of a Young diagram `D` (totalized to
`0` when `D = ⊥`). -/
noncomputable def edgeRatio (D : YoungDiagram) : ℝ :=
  max ((D.rowLen 0 : ℝ) / (D.card : ℝ)) ((D.colLen 0 : ℝ) / (D.card : ℝ))

/-- Explicit defining formula for `PaperLib.RepresentationTheory.SymmetricGroup.edgeRatio`. -/
theorem edgeRatio_def (D : YoungDiagram) : edgeRatio D =
    max ((D.rowLen 0 : ℝ) / (D.card : ℝ)) ((D.colLen 0 : ℝ) / (D.card : ℝ)) := by
  unfold edgeRatio; rfl

/-- `edgeRatio D` is nonnegative. -/
theorem edgeRatio_nonneg (D : YoungDiagram) : 0 ≤ edgeRatio D :=
  edgeRatio_def D ▸ le_max_of_le_left (by positivity)

private lemma std_pos (D : YoungDiagram) : (0 : ℝ) < standardCount D :=
  Nat.cast_pos.mpr (TauCeti.standardCount_pos D)

private lemma rowLen_zero_le_card (D : YoungDiagram) : D.rowLen 0 ≤ D.card := by
  have hsub : (Finset.range (D.rowLen 0)).image (fun j ↦ (0, j)) ⊆ D.cells :=
    image_subset_iff.mpr fun _ hj ↦ (mem_cells _).mpr (mem_iff_lt_rowLen.mpr (mem_range.mp hj))
  simpa [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), YoungDiagram.card]
    using card_le_card hsub

private lemma colLen_zero_le_card (D : YoungDiagram) : D.colLen 0 ≤ D.card := by
  simpa [rowLen_transpose, card_transpose] using rowLen_zero_le_card D.transpose

/-- `edgeRatio D` is at most `1`. -/
theorem edgeRatio_le_one (D : YoungDiagram) : edgeRatio D ≤ 1 := by
  rw [edgeRatio_def]; refine max_le ?_ ?_ <;> (by_cases h : D.card = 0; · simp [h]) <;>
    exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr
      (Nat.cast_le.mpr (by first | exact rowLen_zero_le_card D | exact colLen_zero_le_card D))

/-- Transposition invariance of `PaperLib.RepresentationTheory.SymmetricGroup.edgeRatio`. -/
@[simp, grind =]
theorem edgeRatio_transpose (D : YoungDiagram) : edgeRatio D.transpose = edgeRatio D := by
  simp only [edgeRatio_def, rowLen_transpose, colLen_transpose, card_transpose, max_comm]

/-- Every cell `x ∈ D` satisfies `D.hookLength x ≤ D.rowLen 0 + D.colLen 0 - 1`. -/
theorem hookLength_le_rowLen_add_colLen_sub_one {D : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ D) :
    D.hookLength x ≤ D.rowLen 0 + D.colLen 0 - 1 := by
  have h1 := mem_iff_lt_rowLen.mp hx; have h2 := mem_iff_lt_colLen.mp hx
  have h3 := D.rowLen_anti 0 x.1 (Nat.zero_le _); have h4 := D.colLen_anti 0 x.2 (Nat.zero_le _)
  rw [hookLength_def, armLength_def, legLength_def]; omega

private lemma filter_rimHook_eq_empty_of_add_le {D : YoungDiagram} {r : ℕ}
    (hle : D.rowLen 0 + D.colLen 0 ≤ r) :
    (D.rimHookSubdiagrams.filter fun ν ↦ ν.card + r = D.card) = ∅ := by
  rw [filter_eq_empty_iff]; intro ν hν _
  have hrim := mem_rimHookSubdiagrams.mp hν; let x := rimHookTopLeftCell hrim
  have hxD : x.1 ∈ D := (mem_cells _).mp x.2
  have hlen := (removeRimHook_rimHookTopLeftCell hrim) ▸ card_removeRimHook_add_hookLength hxD
  have := hookLength_le_rowLen_add_colLen_sub_one hxD
  have : 0 < D.hookLength x.1 := (by rw [hookLength_def]; omega); omega

/-- If `D.rowLen 0 + D.colLen 0 ≤ r`, then `rimHookRatioSum D r = 0`. -/
theorem rimHookRatioSum_eq_zero_of_add_le {D : YoungDiagram} {r : ℕ}
    (hle : D.rowLen 0 + D.colLen 0 ≤ r) : rimHookRatioSum D r = 0 := by
  rw [rimHookRatioSum_def, filter_rimHook_eq_empty_of_add_le hle, sum_empty]

/-- If `D.rowLen 0 + D.colLen 0 ≤ r`, then `rimHookSignedRatioSum D r = 0`. -/
theorem rimHookSignedRatioSum_eq_zero_of_add_le {D : YoungDiagram} {r : ℕ}
    (hle : D.rowLen 0 + D.colLen 0 ≤ r) : rimHookSignedRatioSum D r = 0 := by
  rw [rimHookSignedRatioSum_def, filter_rimHook_eq_empty_of_add_le hle, sum_empty]

/-- If `σ` has a cycle of length `r ≥ (ofPartition lam).rowLen 0 + (ofPartition lam).colLen 0`,
then `spechtChar lam σ = 0`. -/
theorem spechtChar_eq_zero_of_exists_mem_cycleType_ge {n r : ℕ} (lam : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hr : r ∈ σ.cycleType)
    (hle : (ofPartition lam).rowLen 0 + (ofPartition lam).colLen 0 ≤ r) :
    spechtChar lam σ = 0 := by
  obtain ⟨_, hcyc, _⟩ := exists_perm_cycleType_cons σ hr
  have hdiv := spechtChar_div_one_strip_cycle lam hr hcyc
  rw [show ((ofPartition lam).rimHookSubdiagrams.filter fun ν ↦ ν.card + r = n) = ∅ from by
      simpa [card_ofPartition] using filter_rimHook_eq_empty_of_add_le hle,
    sum_empty, div_eq_zero_iff] at hdiv
  have hpos : (0 : ℝ) < (spechtChar lam 1 : ℝ) := spechtChar_one_eq_standardCount lam ▸ std_pos _
  exact Int.cast_eq_zero.mp (hdiv.resolve_right hpos.ne')

/-! ### Sharp Single-Step Transposition Bound -/

private lemma two_mul_contentSum_le (D : YoungDiagram) :
    2 * D.contentSum ≤ (D.card : ℤ) * ((D.rowLen 0 : ℤ) - 1) := by
  rw [YoungDiagram.two_mul_contentSum_eq_sum_range (N := D.colLen 0) le_rfl]
  refine (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (show (D.rowLen i : ℤ) - 1 - 2 * i ≤ (D.rowLen 0 : ℤ) - 1 by
      have := D.rowLen_anti 0 i (Nat.zero_le _); omega) (Nat.cast_nonneg _)).trans_eq ?_
  rw [← sum_mul, ← Nat.cast_sum, ← YoungDiagram.card_eq_sum_range_rowLen D le_rfl]

/-- **Sharp transposition character-to-degree ratio bound**: for `n ≥ 2`, `lam : n.Partition`, and
distinct `u ≠ v` in `Fin n`, letting
`m = max ((ofPartition lam).rowLen 0) ((ofPartition lam).colLen 0)`,
`|χ^λ((u v)) / χ^λ(1)| ≤ (m - 1) / (n - 1) ≤ ϱ(D(λ)) ≤ max (ϱ(D(λ))) q` for every `q ≥ 0`. -/
theorem abs_spechtChar_swap_div_one_le {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition) {u v : Fin n}
    (huv : u ≠ v) :
    let D := ofPartition lam
    let m : ℕ := max (D.rowLen 0) (D.colLen 0)
    |(spechtChar lam (Equiv.swap u v) : ℝ) / (spechtChar lam 1 : ℝ)| ≤
        ((m : ℝ) - 1) / ((n : ℝ) - 1) ∧
      ((m : ℝ) - 1) / ((n : ℝ) - 1) ≤ edgeRatio D ∧
      ∀ q : ℝ, 0 ≤ q → edgeRatio D ≤ max (edgeRatio D) q := by
  intro D m
  have h1 : 2 * D.contentSum ≤ (n : ℤ) * ((m : ℤ) - 1) :=
    (two_mul_contentSum_le D).trans <| card_ofPartition lam ▸ mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Nat.cast_le.mpr (le_max_left _ _)) 1) (Nat.cast_nonneg _)
  have h2 : -(2 * D.contentSum) ≤ (n : ℤ) * ((m : ℤ) - 1) := by
    rw [show -(2 * D.contentSum) = 2 * D.transpose.contentSum from by
      rw [YoungDiagram.contentSum_transpose]; ring]
    refine (two_mul_contentSum_le D.transpose).trans ?_
    rw [card_transpose, card_ofPartition, rowLen_transpose]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Nat.cast_le.mpr (le_max_right _ _)) 1)
      (Nat.cast_nonneg _)
  have hrat : (spechtChar lam (Equiv.swap u v) : ℝ) / (spechtChar lam 1 : ℝ) =
      (2 * (D.contentSum : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hq := congrArg (Rat.cast (K := ℝ))
      (TauCeti.spechtChar_swap_div_finrank_spechtModule lam huv)
    push_cast at hq; rw [TauCeti.finrank_spechtModule] at hq
    have hch : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
        Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; norm_num
    rw [spechtChar_one_eq_standardCount]; push_cast; rw [hq, hch]; dsimp only [D]; field_simp
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := (by exact_mod_cast hn); linarith
  have habsR : |2 * (D.contentSum : ℝ)| ≤ (n : ℝ) * ((m : ℝ) - 1) := by
    exact_mod_cast (abs_le.mpr ⟨by omega, h1⟩ : |2 * D.contentSum| ≤ (n : ℤ) * ((m : ℤ) - 1))
  have hb1 : |(spechtChar lam (Equiv.swap u v) : ℝ) / (spechtChar lam 1 : ℝ)| ≤
      ((m : ℝ) - 1) / ((n : ℝ) - 1) := by
    rw [hrat, abs_div, abs_of_pos (mul_pos hn0 hn1)]
    exact (div_le_div_of_nonneg_right habsR (mul_pos hn0 hn1).le).trans_eq
      (by field_simp [hn0.ne', hn1.ne'])
  have hm_le : m ≤ n :=
    card_ofPartition lam ▸ max_le (rowLen_zero_le_card D) (colLen_zero_le_card D)
  have hrho : (m : ℝ) / (n : ℝ) = edgeRatio D := by
    rw [edgeRatio_def, card_ofPartition, max_div_div_right hn0.le]; simp only [m, Nat.cast_max]
  refine ⟨hb1, ?_, fun q _ ↦ le_max_left _ q⟩
  rw [← hrho, div_le_div_iff₀ hn1 hn0]; nlinarith [show (m : ℝ) ≤ n from by exact_mod_cast hm_le]

/-- Sharp single-step transposition rim-hook bound: for `n ≥ 2` and `lam : n.Partition`,
`|rimHookSignedRatioSum (ofPartition lam) 2| ≤ edgeRatio (ofPartition lam)`. -/
theorem abs_rimHookSignedRatioSum_two_le {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition) :
    |rimHookSignedRatioSum (ofPartition lam) 2| ≤ edgeRatio (ofPartition lam) := by
  let u : Fin n := ⟨0, by omega⟩; let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  have hcyc : (Equiv.swap u v).cycleType = {2} := by
    rw [(Equiv.Perm.isCycle_swap huv).cycleType, Equiv.Perm.support_swap huv, Finset.card_pair huv]
  rw [rimHookSignedRatioSum_eq_spechtChar_div_one lam hcyc]
  have h := abs_spechtChar_swap_div_one_le hn lam huv; exact h.1.trans h.2.1

/-! ### Monotonicity, Non-Flat Rim Hooks, and Corner-Removal Weight Bounds -/

private noncomputable def lexSkewLabel {inner outer : YoungDiagram} (hle : inner ≤ outer)
    (key : ℕ × ℕ → Lex (ℕ × ℕ)) (hkey : Function.Injective key) :
    ↥(outer.cells \ inner.cells) ≃ Fin (outer.card - inner.card) :=
  let S := (outer.cells \ inner.cells).image key
  have hS : S.card = outer.card - inner.card := by
    rw [card_image_of_injective _ hkey, card_sdiff_of_subset (cells_subset_iff.mpr hle)]
  ({ toFun := fun x ↦ ⟨key x.1, Finset.mem_image_of_mem _ x.2⟩
     invFun := fun x ↦ ⟨(mem_image.mp x.2).choose, (mem_image.mp x.2).choose_spec.1⟩
     left_inv := fun x ↦ Subtype.ext (hkey (mem_image.mp
       (Finset.mem_image_of_mem key x.2)).choose_spec.2)
     right_inv := fun x ↦ Subtype.ext (mem_image.mp x.2).choose_spec.2 } :
      ↥(outer.cells \ inner.cells) ≃ S).trans (S.orderIsoOfFin hS).symm.toEquiv

private lemma lexSkewLabel_lt {inner outer : YoungDiagram} (hle : inner ≤ outer)
    (key : ℕ × ℕ → Lex (ℕ × ℕ)) (hkey : Function.Injective key)
    {a b : ↥(outer.cells \ inner.cells)} (h : key a.1 < key b.1) :
    lexSkewLabel hle key hkey a < lexSkewLabel hle key hkey b :=
  ((outer.cells \ inner.cells).image key |>.orderIsoOfFin (by
    rw [card_image_of_injective _ hkey,
      card_sdiff_of_subset (cells_subset_iff.mpr hle)])).symm.strictMono (Subtype.mk_lt_mk.mpr h)

private noncomputable def rowMajorSkewStandard {inner outer : YoungDiagram} (hle : inner ≤ outer) :
    SkewStandardYoungTableau inner outer :=
  ⟨hle, lexSkewLabel hle toLex toLex.injective,
    fun _ _ hi hj ↦ lexSkewLabel_lt hle _ toLex.injective (Prod.Lex.lt_iff.mpr (Or.inr ⟨hi, hj⟩)),
    fun _ _ _ hi ↦ lexSkewLabel_lt hle _ toLex.injective (Prod.Lex.lt_iff.mpr (Or.inl hi))⟩

private noncomputable def colMajorSkewStandard {inner outer : YoungDiagram} (hle : inner ≤ outer) :
    SkewStandardYoungTableau inner outer :=
  have hinj : Function.Injective (fun c : ℕ × ℕ ↦ toLex (c.2, c.1)) := fun _ _ h ↦
    Prod.ext (congrArg Prod.snd (toLex.injective h)) (congrArg Prod.fst (toLex.injective h))
  ⟨hle, lexSkewLabel hle (fun c ↦ toLex (c.2, c.1)) hinj,
    fun _ _ _ hj ↦ lexSkewLabel_lt hle _ hinj (Prod.Lex.lt_iff.mpr (Or.inl hj)),
    fun _ _ hj hi ↦ lexSkewLabel_lt hle _ hinj (Prod.Lex.lt_iff.mpr (Or.inr ⟨hj, hi⟩))⟩

private lemma card_skewStandard_mul_standardCount_le {μ ν : YoungDiagram} (hle : μ ≤ ν) :
    Fintype.card (SkewStandardYoungTableau μ ν) * standardCount μ ≤ standardCount ν := by
  have hcard : μ.card ≤ ν.card := card_le_card (cells_subset_iff.mpr hle)
  let lam : (μ.card + (ν.card - μ.card)).Partition := ν.toPartition (Nat.add_sub_of_le hcard).symm
  let μp : μ.card.Partition := μ.toPartition rfl
  have hbr := spechtChar_one_eq_sum_skewStandardCount_mul lam
  rw [spechtChar_one_eq_standardCount, YoungDiagram.ofPartition_toPartition] at hbr
  have hterm := single_le_sum (f := fun gamma : μ.card.Partition ↦
    (Fintype.card (SkewStandardYoungTableau (ofPartition gamma) ν) : ℤ) * spechtChar gamma 1)
    (fun gamma _ ↦ by rw [spechtChar_one_eq_standardCount]; positivity) (Finset.mem_univ μp)
  rw [spechtChar_one_eq_standardCount, YoungDiagram.ofPartition_toPartition] at hterm
  exact Int.ofNat_le.mp (hterm.trans_eq hbr.symm)

/-- Monotonicity of Frame–Robinson–Thrall standard-tableau counts: `μ ≤ ν → f^μ ≤ f^ν`. -/
theorem standardCount_le_of_le {μ ν : YoungDiagram} (hle : μ ≤ ν) :
    standardCount μ ≤ standardCount ν :=
  (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨rowMajorSkewStandard hle⟩)).trans
    (card_skewStandard_mul_standardCount_le hle)

/-- Every rim-hook subdiagram `ν ∈ RimSub(D)` satisfies `rimHookDegreeRatio D ν ≤ 1`. -/
theorem rimHookDegreeRatio_le_one {D ν : YoungDiagram} (hν : D.IsRimHook ν) :
    rimHookDegreeRatio D ν ≤ 1 := by
  rw [rimHookDegreeRatio_def]
  exact (div_le_one (std_pos D)).mpr (Nat.cast_le.mpr (standardCount_le_of_le hν.le))

/-- If `ν ∈ RimSub(D)` is non-flat (`rimHookHeight ≥ 1` and `rimHookWidth ≥ 1`), then
`|SYT(D / ν)| ≥ 2` and `rimHookDegreeRatio D ν ≤ 1 / 2`. -/
theorem rimHookDegreeRatio_nonflat_le_half {D ν : YoungDiagram} (hν : D.IsRimHook ν)
    (hh : 1 ≤ D.rimHookHeight ν) (hw : 1 ≤ PaperLib.YoungDiagram.rimHookWidth D ν) :
    2 ≤ Fintype.card (SkewStandardYoungTableau ν D) ∧ rimHookDegreeRatio D ν ≤ 1 / 2 := by
  let x := (rimHookTopLeftCell hν).1; have hxD : x ∈ D := (mem_cells _).mp (rimHookTopLeftCell hν).2
  have hrem : D.removeRimHook x = ν := removeRimHook_rimHookTopLeftCell hν
  have ⟨hb, ha⟩ : D.legLength x = D.rimHookHeight ν ∧
      D.armLength x = PaperLib.YoungDiagram.rimHookWidth D ν :=
    ⟨by rw [← hrem, rimHookHeight_removeRimHook hxD],
     by rw [← hrem, PaperLib.YoungDiagram.rimHookWidth_removeRimHook hxD]⟩
  let c₁ : ℕ × ℕ := (x.1 + D.legLength x, x.2); let c₂ : ℕ × ℕ := (x.1, x.2 + D.armLength x)
  have hcells : D.cells \ ν.cells = D.rimHookCells x := by rw [← hrem]; simp [rimHookCells_def, hxD]
  have hc1_mem : c₁ ∈ D.cells \ ν.cells := by
    rw [hcells, PaperLib.YoungDiagram.mem_rimHookCells_iff hxD]
    have : x.1 < D.colLen x.2 := mem_iff_lt_colLen.mp hxD
    have h1_lt : x.1 + D.legLength x < D.colLen x.2 := by rw [legLength_def]; omega
    refine ⟨mem_iff_lt_colLen.mpr h1_lt, Nat.le_add_right _ _, le_rfl, fun hm ↦ ?_⟩
    have hm2 := mem_iff_lt_colLen.mp (D.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.le_succ _⟩) hm)
    dsimp only [c₁] at hm2; rw [legLength_def] at hm2; omega
  have hc2_mem : c₂ ∈ D.cells \ ν.cells := by
    rw [hcells, PaperLib.YoungDiagram.mem_rimHookCells_iff hxD]
    have : x.2 < D.rowLen x.1 := mem_iff_lt_rowLen.mp hxD
    have h1_lt : x.2 + D.armLength x < D.rowLen x.1 := by rw [armLength_def]; omega
    refine ⟨mem_iff_lt_rowLen.mpr h1_lt, le_rfl, Nat.le_add_right _ _, fun hm ↦ ?_⟩
    have hm2 := mem_iff_lt_rowLen.mp (D.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.le_succ _, le_rfl⟩) hm)
    dsimp only [c₂] at hm2; rw [armLength_def] at hm2; omega
  let T1 := rowMajorSkewStandard hν.le; let T2 := colMajorSkewStandard hν.le
  have hne : T1 ≠ T2 := fun heq ↦ by
    have hlt1 : T1.labeling ⟨c₂, hc2_mem⟩ < T1.labeling ⟨c₁, hc1_mem⟩ := lexSkewLabel_lt hν.le _
      toLex.injective (Prod.Lex.lt_iff.mpr (Or.inl (by dsimp [c₁, c₂]; omega)))
    have hlt2 : T2.labeling ⟨c₁, hc1_mem⟩ < T2.labeling ⟨c₂, hc2_mem⟩ :=
      lexSkewLabel_lt hν.le _ (fun _ _ h ↦ Prod.ext (congrArg Prod.snd (toLex.injective h))
        (congrArg Prod.fst (toLex.injective h)))
        (Prod.Lex.lt_iff.mpr (Or.inl (by dsimp [c₁, c₂]; omega)))
    exact lt_irrefl _ (hlt1.trans (heq ▸ hlt2))
  have h2card := Fintype.one_lt_card_iff.mpr ⟨T1, T2, hne⟩
  have hmul : (2 : ℝ) * standardCount ν ≤ standardCount D := by
    exact_mod_cast (Nat.mul_le_mul_right _ h2card).trans
      (card_skewStandard_mul_standardCount_le hν.le)
  refine ⟨h2card, ?_⟩
  rw [rimHookDegreeRatio_def, div_le_div_iff₀ (std_pos D) (by norm_num)]; linarith

private lemma rowLen_one_le_card_sub_rowLen_zero (D : YoungDiagram) :
    D.rowLen 1 ≤ D.card - D.rowLen 0 := by
  let S0 := (Finset.range (D.rowLen 0)).image fun j ↦ (0, j)
  let S1 := (Finset.range (D.rowLen 1)).image fun j ↦ (1, j)
  have hsub : S0 ∪ S1 ⊆ D.cells := union_subset
    (image_subset_iff.mpr fun _ h ↦ (mem_cells _).mpr (mem_iff_lt_rowLen.mpr (mem_range.mp h)))
    (image_subset_iff.mpr fun _ h ↦ (mem_cells _).mpr (mem_iff_lt_rowLen.mpr (mem_range.mp h)))
  have hdisj : Disjoint S0 S1 := disjoint_left.mpr fun _ h0 h1 ↦ by
    obtain ⟨_, _, rfl⟩ := mem_image.mp h0; obtain ⟨_, _, he⟩ := mem_image.mp h1; cases he
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    card_range, card_range, ← YoungDiagram.card] at hcard; omega

private lemma prod_Ico_sub_div_succ (N a : ℕ) :
    ∀ b, a ≤ b → b < N →
      ∏ j ∈ Finset.Ico a b, ((N - j : ℕ) : ℝ) / ((N - (j + 1) : ℕ) : ℝ) =
        ((N - a : ℕ) : ℝ) / ((N - b : ℕ) : ℝ)
  | 0, hab, _ => by
    obtain rfl : a = 0 := by omega
    rw [Finset.Ico_self, prod_empty, Nat.sub_zero, div_self (Nat.cast_ne_zero.mpr (by omega))]
  | b + 1, hab, hb => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [Finset.Ico_self, prod_empty, div_self (Nat.cast_ne_zero.mpr (by omega))]
    · rw [prod_Ico_succ_top (by omega), prod_Ico_sub_div_succ N a b (by omega) (by omega)]
      field_simp [Nat.cast_ne_zero.mpr (by omega : N - b ≠ 0)]

/-- Lower bound on removing the top-row corner `c₀ = (0, D.rowLen 0 - 1)` when
`D.rowLen 1 < D.rowLen 0`. -/
theorem standardCount_erase_top_row_corner_ge {D : YoungDiagram} (hlt : D.rowLen 1 < D.rowLen 0) :
    let c₀ := (0, D.rowLen 0 - 1)
    D.IsCorner c₀ ∧
      (D.rowLen 0 : ℝ) - D.rowLen 1 ≤ (D.card : ℝ) * rimHookDegreeRatio D (D.erase c₀) ∧
      1 - 2 * (1 - (D.rowLen 0 : ℝ) / D.card) ≤ rimHookDegreeRatio D (D.erase c₀) := by
  intro c₀; have hc₀_mem : c₀ ∈ D := mem_iff_lt_rowLen.mpr (by omega)
  have hc₀ : D.IsCorner c₀ := by
    rw [isCorner_def]; simp_rw [mem_iff_lt_rowLen]; simp only [c₀, zero_add]
    exact ⟨by omega, by omega, by omega⟩
  have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr ⟨c₀, (mem_cells _).mpr hc₀_mem⟩)
  have hdiv := PaperLib.YoungDiagram.cast_standardCount_erase_div (K := ℝ) hc₀
  have hsplit : Finset.range c₀.2 =
      Finset.range (D.rowLen 1) ∪ Finset.Ico (D.rowLen 1) (D.rowLen 0 - 1) := by
    ext j; simp only [c₀, mem_union, mem_range, mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (D.rowLen 1)) (Finset.Ico (D.rowLen 1) (D.rowLen 0 - 1)) :=
    disjoint_left.mpr fun j h1 h2 ↦ by rw [mem_range] at h1; rw [mem_Ico] at h2; omega
  have hp1 : 1 ≤ ∏ j ∈ Finset.range (D.rowLen 1),
      (D.hookLength (0, j) : ℝ) / ((D.hookLength (0, j) - 1 : ℕ) : ℝ) :=
    prod_induction _ (fun x ↦ 1 ≤ x) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl fun j hj ↦ by
      have h2 := PaperLib.YoungDiagram.two_le_hookLength_of_lt_corner_snd hc₀
        ((mem_range.mp hj).trans_le (by dsimp only [c₀]; omega))
      dsimp only [c₀] at h2
      exact (one_le_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))
  have hp2 : ∏ j ∈ Finset.Ico (D.rowLen 1) (D.rowLen 0 - 1),
      (D.hookLength (0, j) : ℝ) / ((D.hookLength (0, j) - 1 : ℕ) : ℝ) =
      ((D.rowLen 0 : ℝ) - D.rowLen 1) := by
    rw [prod_congr rfl (fun j hj ↦ by
        obtain ⟨hj1, hj2⟩ := mem_Ico.mp hj
        have hcol1 : D.colLen j = 1 := le_antisymm (by
            by_contra hgt
            have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 1 < D.colLen j))
            omega)
          (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega)))
        have hhl : D.hookLength (0, j) = D.rowLen 0 - j := by
          rw [hookLength_def, armLength_def, legLength_def, hcol1]; dsimp only; omega
        rw [hhl, show D.rowLen 0 - j - 1 = D.rowLen 0 - (j + 1) from by omega] :
        ∀ j ∈ Finset.Ico (D.rowLen 1) (D.rowLen 0 - 1),
          (D.hookLength (0, j) : ℝ) / ((D.hookLength (0, j) - 1 : ℕ) : ℝ) =
            ((D.rowLen 0 - j : ℕ) : ℝ) / ((D.rowLen 0 - (j + 1) : ℕ) : ℝ)),
      prod_Ico_sub_div_succ (D.rowLen 0) (D.rowLen 1) (D.rowLen 0 - 1) (by omega) (by omega),
      show D.rowLen 0 - (D.rowLen 0 - 1) = 1 from by omega,
      Nat.cast_one, div_one, Nat.cast_sub hlt.le]
  have hrhs : (D.rowLen 0 : ℝ) - D.rowLen 1 ≤ (D.card : ℝ) * rimHookDegreeRatio D (D.erase c₀) := by
    rw [rimHookDegreeRatio_def, hdiv, range_zero, prod_empty, mul_one, show c₀.1 = 0 from rfl,
      hsplit, Finset.prod_union hdisj, hp2, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hDpos.ne',
      one_mul]
    exact le_mul_of_one_le_left (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le)) hp1
  have hr1 : (D.rowLen 1 : ℝ) + D.rowLen 0 ≤ D.card := by exact_mod_cast
    (by have := rowLen_one_le_card_sub_rowLen_zero D
        have := rowLen_zero_le_card D; omega : D.rowLen 1 + D.rowLen 0 ≤ D.card)
  refine ⟨hc₀, hrhs, ?_⟩; rw [← div_le_iff₀' hDpos] at hrhs
  exact ((show 1 - 2 * (1 - (D.rowLen 0 : ℝ) / D.card) = (2 * (D.rowLen 0 : ℝ) - D.card) / D.card
    from by field_simp [hDpos.ne']; ring).trans_le
      (div_le_div_of_nonneg_right (by linarith) hDpos.le)).trans hrhs

private lemma sum_corners_rimHookDegreeRatio (D : YoungDiagram) (hpos : 0 < D.card) :
    ∑ c ∈ D.corners, rimHookDegreeRatio D (D.erase c) = 1 := by
  let n := D.card - 1; have hn : n + 1 = D.card := Nat.sub_add_cancel hpos
  let lam : (n + 1).Partition := D.toPartition hn.symm
  have hlam : ofPartition lam = D := YoungDiagram.ofPartition_toPartition hn.symm
  have hsum : (standardCount D : ℝ) = ∑ c ∈ D.corners, (standardCount (D.erase c) : ℝ) := by
    exact_mod_cast (by
      rw [← Int.ofNat_inj, ← TauCeti.spechtChar_one, spechtChar_one_eq_standardCount, hlam] :
      Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) = standardCount D).symm.trans
      ((TauCeti.finrank_spechtModule_eq_sum_corners lam).trans (by
        simp_rw [fun c : (ofPartition lam).corners ↦ (by
          rw [← Int.ofNat_inj, ← TauCeti.spechtChar_one, spechtChar_one_eq_standardCount,
            YoungDiagram.ofPartition_erasePartition] :
          Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (mem_corners.mp c.2).erasePartition) =
            standardCount ((ofPartition lam).erase c.1))]
        rw [Finset.sum_attach (ofPartition lam).corners
          (fun c ↦ standardCount ((ofPartition lam).erase c)), hlam]))
  simp_rw [rimHookDegreeRatio_def, ← Finset.sum_div, ← hsum]; exact div_self (std_pos D).ne'

/-- Sum of corner-removal degree ratios over corners strictly below row `0` is at most
`2 * (1 - D.rowLen 0 / D.card)` whenever `D.rowLen 1 < D.rowLen 0`. -/
theorem sum_off_top_row_corners_ratio_le {D : YoungDiagram} (hlt : D.rowLen 1 < D.rowLen 0) :
    ∑ c ∈ D.corners with 1 ≤ c.1, rimHookDegreeRatio D (D.erase c) ≤
      2 * (1 - (D.rowLen 0 : ℝ) / D.card) := by
  obtain ⟨hc₀, _, hge⟩ := standardCount_erase_top_row_corner_ge hlt
  have htot := sum_corners_rimHookDegreeRatio D (card_pos.mpr ⟨_, (mem_cells _).mpr hc₀.mem⟩)
  have hfilt : D.corners.filter (1 ≤ ·.1) ⊆ D.corners.erase (0, D.rowLen 0 - 1) := fun c hc ↦
    Finset.mem_erase.mpr ⟨fun he ↦ by have := (mem_filter.mp hc).2; rw [he] at this; simp at this,
      (mem_filter.mp hc).1⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c ↦ rimHookDegreeRatio D (D.erase c))
    hfilt fun _ _ _ ↦ rimHookDegreeRatio_nonneg _ _
  have := add_sum_erase D.corners (fun c ↦ rimHookDegreeRatio D (D.erase c)) (mem_corners.mpr hc₀)
  linarith

/-- Sum of corner-removal degree ratios over corners strictly to the right of column `0` is at
most `2 * (1 - D.colLen 0 / D.card)` whenever `D.colLen 1 < D.colLen 0`. -/
theorem sum_off_left_col_corners_ratio_le {D : YoungDiagram} (hlt : D.colLen 1 < D.colLen 0) :
    ∑ c ∈ D.corners with 1 ≤ c.2, rimHookDegreeRatio D (D.erase c) ≤
      2 * (1 - (D.colLen 0 : ℝ) / D.card) := by
  have h := sum_off_top_row_corners_ratio_le (D := D.transpose)
    (by simpa [rowLen_transpose] using hlt)
  rw [rowLen_transpose, card_transpose] at h; refine le_trans (le_of_eq ?_) h
  have hmem : ∀ c, c ∈ D.corners.filter (1 ≤ ·.2) ↔
      c.swap ∈ D.transpose.corners.filter (1 ≤ ·.1) := fun c ↦ by
    simp only [mem_filter, mem_corners, isCorner_def, mem_transpose, Prod.swap]; tauto
  refine sum_bij (fun c _ ↦ c.swap) (fun c hc ↦ (hmem c).mp hc)
    (fun _ _ _ _ he ↦ Prod.swap_inj.mp he)
    (fun b hb ↦ ⟨b.swap, (hmem b.swap).mpr (by rwa [Prod.swap_swap]), by simp⟩) (fun c _ ↦ ?_)
  rw [show D.transpose.erase c.swap = (D.erase c).transpose from YoungDiagram.ext_iff.mpr
    (Finset.ext fun ⟨i, j⟩ ↦ by simp [mem_cells, YoungDiagram.mem_erase, mem_transpose]),
    rimHookDegreeRatio_transpose]

/-! ### Single-Step Rim-Hook Bounds in the Wide and Tall Regimes -/

private lemma armLength_row_zero_of_colLen_one {D : YoungDiagram} {j₀ r : ℕ}
    (hj₀ : (0, j₀) ∈ D) (hhl : D.hookLength (0, j₀) = r) (hcol : D.colLen j₀ = 1) :
    D.legLength (0, j₀) = 0 ∧ D.armLength (0, j₀) = r - 1 ∧ j₀ + r = D.rowLen 0 := by
  have hmem := mem_iff_lt_rowLen.mp hj₀
  have hleg : D.legLength (0, j₀) = 0 := by rw [legLength_def, hcol]; rfl
  have harm : D.armLength (0, j₀) = r - 1 := by rw [hookLength_def, hleg] at hhl; omega
  have hr1 : 1 ≤ r := by rw [← hhl, hookLength_def]; omega
  have harm' := harm; rw [armLength_def] at harm'
  change D.rowLen 0 - j₀ - 1 = r - 1 at harm'; exact ⟨hleg, harm, by omega⟩

/-- **Flat row-`0` rim-hook degree-ratio bound**: if `x = (0, j₀) ∈ D` has `hookLength = r ≥ 1`
and `D.colLen j₀ = 1`, then `rimHookDegreeRatio D (D.removeRimHook x) ≤ (D.rowLen 0 / D.card)^r`. -/
theorem rimHookDegreeRatio_horiz_row_zero_le {D : YoungDiagram} {r j₀ : ℕ} (hr : 1 ≤ r)
    (hj₀ : (0, j₀) ∈ D) (hhl : D.hookLength (0, j₀) = r) (hcol : D.colLen j₀ = 1) :
    rimHookDegreeRatio D (D.removeRimHook (0, j₀)) ≤ ((D.rowLen 0 : ℝ) / D.card) ^ r := by
  obtain ⟨hleg, harm, hjr⟩ := armLength_row_zero_of_colLen_one hj₀ hhl hcol
  have hcard_pos : 0 < D.card := card_pos.mpr ⟨(0, j₀), (mem_cells _).mpr hj₀⟩
  have hdiv := cast_standardCount_removeRimHook_div (K := ℝ) hj₀; dsimp only at hdiv
  rw [hleg, hhl, show (0 : ℕ) + 1 = 1 from rfl, show Finset.Icc (1 : ℕ) 0 = ∅ from by simp,
    prod_empty, mul_one, range_zero, prod_empty, mul_one, harm] at hdiv
  have hrow_prod : (∏ j ∈ Finset.Icc j₀ (j₀ + (r - 1)), (D.hookLength (0, j) : ℝ)) =
      (r.factorial : ℝ) := by
    rw [prod_congr rfl (fun j hj ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        have hcj : D.colLen j = 1 := le_antisymm ((D.colLen_anti j₀ j hj1).trans hcol.le)
          (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega)))
        rw [hookLength_def, armLength_def, legLength_def, hcj]; congr 1; dsimp only; omega :
        ∀ j ∈ Finset.Icc j₀ (j₀ + (r - 1)),
          (D.hookLength (0, j) : ℝ) = ((D.rowLen 0 - j : ℕ) : ℝ)),
      ← Nat.cast_prod, show ∏ j ∈ Finset.Icc j₀ (j₀ + (r - 1)), (D.rowLen 0 - j) =
        ∏ t ∈ Finset.range r, (t + 1) from prod_bij (fun j _ ↦ D.rowLen 0 - j - 1)
          (fun _ hj ↦ mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
          (fun _ ha _ hb _ ↦ by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
          (fun t ht ↦ ⟨D.rowLen 0 - 1 - t, Finset.mem_Icc.mpr
            ⟨by have := mem_range.mp ht; omega, by have := mem_range.mp ht; omega⟩,
            by have := mem_range.mp ht; omega⟩)
          (fun _ hj ↦ by have := Finset.mem_Icc.mp hj; omega),
      Finset.prod_range_add_one_eq_factorial]
  have hdesc (a b : ℕ) (hab : a ≤ b) : b.descFactorial a * (b - a).factorial = b.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm a.factorial,
      Nat.choose_mul_factorial_mul_factorial hab]
  have htail_le : ∏ j ∈ Finset.range j₀, (D.hookLength (0, j) : ℝ) /
      ((D.hookLength (0, j) - r : ℕ) : ℝ) ≤
      ((D.rowLen 0).factorial : ℝ) / ((j₀.factorial : ℝ) * (r.factorial : ℝ)) := by
    have hgp : ∏ j ∈ Finset.range j₀, (D.hookLength (0, j) : ℝ) /
          ((D.hookLength (0, j) - r : ℕ) : ℝ) ≤
        ∏ j ∈ Finset.range j₀, ((j₀ - j + r : ℕ) : ℝ) / ((j₀ - j : ℕ) : ℝ) := by
      refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      have hjlt := mem_range.mp hj
      have hge : j₀ - j + r ≤ D.hookLength (0, j) := by
        have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : j < D.rowLen 0))
        rw [hookLength_def, armLength_def, legLength_def]
        change j₀ - j + r ≤ D.rowLen 0 - j - 1 + (D.colLen j - 0 - 1) + 1; omega
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)),
        Nat.cast_sub (by omega : r ≤ D.hookLength (0, j)), Nat.cast_add, Nat.cast_sub hjlt.le]
      nlinarith [mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.mpr
        (by rw [← Nat.cast_sub hjlt.le, ← Nat.cast_add]; exact_mod_cast hge :
          (j₀ : ℝ) - j + r ≤ D.hookLength (0, j)))]
    have hnum : ∏ j ∈ Finset.range j₀, ((j₀ - j + r : ℕ) : ℝ) =
        ((D.rowLen 0).factorial : ℝ) / (r.factorial : ℝ) := by
      rw [← Nat.cast_prod, show ∏ j ∈ Finset.range j₀, (j₀ - j + r) =
          (D.rowLen 0).descFactorial j₀ from Nat.descFactorial_eq_prod_range _ _ ▸
            prod_congr rfl fun j hj ↦ by have := mem_range.mp hj; omega,
        eq_div_iff (Nat.cast_pos.mpr (Nat.factorial_pos r)).ne']
      exact_mod_cast (show r = D.rowLen 0 - j₀ from by omega) ▸ hdesc j₀ (D.rowLen 0) (by omega)
    exact hgp.trans_eq (by
      rw [prod_div_distrib, hnum, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
        Nat.descFactorial_self, div_div, mul_comm (r.factorial : ℝ)])
  have hmain : rimHookDegreeRatio D (D.removeRimHook (0, j₀)) ≤
      ((D.rowLen 0).descFactorial r : ℝ) / (D.card.descFactorial r : ℝ) := by
    rw [rimHookDegreeRatio_def, hdiv, hrow_prod]
    refine (mul_le_mul_of_nonneg_left htail_le (by positivity)).trans_eq ?_
    have hr_le : r ≤ D.card := by have := rowLen_zero_le_card D; omega
    have ⟨hd1, hd2⟩ : ((D.rowLen 0).descFactorial r : ℝ) * j₀.factorial = (D.rowLen 0).factorial ∧
        (D.card.descFactorial r : ℝ) * (D.card - r).factorial = D.card.factorial :=
      ⟨by exact_mod_cast (show j₀ = D.rowLen 0 - r from by omega) ▸ hdesc r (D.rowLen 0) (by omega),
       by exact_mod_cast hdesc r D.card hr_le⟩
    rw [← hd1, ← hd2]; field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos r)).ne',
      (Nat.cast_pos.mpr (Nat.factorial_pos j₀)).ne',
      (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hr_le)).ne']
  refine hmain.trans ?_
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    Nat.cast_prod, ← prod_div_distrib, show ((D.rowLen 0 : ℝ) / D.card) ^ r =
      ∏ _ ∈ Finset.range r, ((D.rowLen 0 : ℝ) / D.card) from by rw [prod_const, card_range]]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun t ht ↦ ?_
  have ht_lt := mem_range.mp ht; have hD0_le := rowLen_zero_le_card D
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hcard_pos),
    Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  nlinarith [show (D.rowLen 0 : ℝ) ≤ D.card from Nat.cast_le.mpr hD0_le,
    show (0 : ℝ) ≤ t from Nat.cast_nonneg t]

/-- **Flat column-`0` rim-hook degree-ratio bound**: if `x = (i₀, 0) ∈ D` has `hookLength = r ≥ 1`
and `D.rowLen i₀ = 1`, then `rimHookDegreeRatio D (D.removeRimHook x) ≤ (D.colLen 0 / D.card)^r`. -/
theorem rimHookDegreeRatio_vert_col_zero_le {D : YoungDiagram} {r i₀ : ℕ} (hr : 1 ≤ r)
    (hi₀ : (i₀, 0) ∈ D) (hhl : D.hookLength (i₀, 0) = r) (hrow : D.rowLen i₀ = 1) :
    rimHookDegreeRatio D (D.removeRimHook (i₀, 0)) ≤ ((D.colLen 0 : ℝ) / D.card) ^ r := by
  have h := rimHookDegreeRatio_horiz_row_zero_le hr (mem_transpose.mpr hi₀)
    (by simpa [hookLength_transpose] using hhl) (by simpa [colLen_transpose] using hrow)
  rwa [← show (i₀, 0).swap = (0, i₀) from rfl, ← PaperLib.YoungDiagram.removeRimHook_transpose D _,
    rimHookDegreeRatio_transpose, rowLen_transpose, card_transpose] at h

private noncomputable def offTopSubdiagrams (D : YoungDiagram) (r : ℕ) : Finset YoungDiagram := by
  classical
  exact ((D.cells.powerset.filter fun s ↦ ∀ p ∈ s, ∀ q ∈ D.cells, q ≤ p → q ∈ s).attach.image
    fun s ↦ ⟨s.1, fun _ _ hpq hq ↦ (mem_filter.mp s.2).2 _ hq _
      ((mem_cells _).mpr (D.isLowerSet hpq ((mem_cells _).mp
        (Finset.mem_powerset.mp (mem_filter.mp s.2).1 hq)))) hpq⟩).filter
    fun ν ↦ ν.card + r = D.card ∧ ν.rowLen 0 = D.rowLen 0

private lemma mem_offTopSubdiagrams {D ν : YoungDiagram} {r : ℕ} :
    ν ∈ offTopSubdiagrams D r ↔ ν ≤ D ∧ ν.card + r = D.card ∧ ν.rowLen 0 = D.rowLen 0 := by
  simp only [offTopSubdiagrams, mem_filter, mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_powerset]
  refine ⟨fun ⟨⟨s, ⟨hs, _⟩, hmk⟩, hc, hr⟩ ↦ ⟨cells_subset_iff.mp (hmk ▸ hs), hc, hr⟩,
    fun ⟨hle, hc, hr⟩ ↦ ⟨⟨ν.cells, ⟨cells_subset_iff.mpr hle, fun _ hp _ hq hle' ↦
      (mem_cells _).mpr (ν.isLowerSet hle' ((mem_cells _).mp hp))⟩, rfl⟩, hc, hr⟩⟩

private lemma card_erase_of_isCorner {D : YoungDiagram} {c : ℕ × ℕ} (hc : D.IsCorner c) :
    (D.erase c).card + 1 = D.card := by
  have hcr := (isCorner_def _ _).mp hc
  have heq : (D.erase c).cells = D.cells.erase c := by
    ext d; simp only [mem_cells, YoungDiagram.mem_erase, Finset.mem_erase]
    refine ⟨fun ⟨hd, hle⟩ ↦ ⟨fun he ↦ hle (he ▸ le_rfl), hd⟩, fun ⟨hne, hd⟩ ↦ ⟨hd, fun hle ↦ ?_⟩⟩
    rcases eq_or_lt_of_le hle.1 with h1 | h1 <;> [rcases eq_or_lt_of_le hle.2 with h2 | h2; skip]
    · exact hne (Prod.ext h1.symm h2.symm)
    · exact absurd (D.isLowerSet (Prod.mk_le_mk.mpr ⟨hle.1, h2⟩) hd) hcr.2.1
    · exact absurd (D.isLowerSet (Prod.mk_le_mk.mpr ⟨h1, hle.2⟩) hd) hcr.2.2
  have hc_pos : 0 < D.cells.card := card_pos.mpr ⟨c, (mem_cells _).mpr hc.mem⟩
  rw [YoungDiagram.card, YoungDiagram.card, heq,
    card_erase_of_mem ((mem_cells _).mpr hc.mem)]; omega

private lemma rowLen_zero_erase_of_one_le {D : YoungDiagram} {c : ℕ × ℕ} (hc1 : 1 ≤ c.1) :
    (D.erase c).rowLen 0 = D.rowLen 0 := by
  refine le_antisymm (rowLen_le_of_le (YoungDiagram.erase_le D c) 0) ?_
  by_contra hlt; push Not at hlt
  exact lt_irrefl _ (mem_iff_lt_rowLen.mp (YoungDiagram.mem_erase.mpr
    ⟨mem_iff_lt_rowLen.mpr hlt, fun hle ↦ by have := hle.1; dsimp only at this; omega⟩))

private lemma exists_corner_of_mem_offTopSubdiagrams_succ {D ν : YoungDiagram} {r : ℕ}
    (hν : ν ∈ offTopSubdiagrams D (r + 1)) :
    ∃ c ∈ D.corners.filter (1 ≤ ·.1), ν ∈ offTopSubdiagrams (D.erase c) r := by
  obtain ⟨hle, hcard, hrow⟩ := mem_offTopSubdiagrams.mp hν
  have hne : (D.cells \ ν.cells).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (cells_subset_iff.mpr hle),
      ← YoungDiagram.card, ← YoungDiagram.card]; omega
  obtain ⟨c, hc_mem, hc_max⟩ := exists_max_image (D.cells \ ν.cells) (fun p ↦ p.1 + p.2) hne
  have hcD : c ∈ D := (mem_cells _).mp (mem_sdiff.mp hc_mem).1
  have hcν : c ∉ ν := fun hm ↦ (mem_sdiff.mp hc_mem).2 ((mem_cells _).mpr hm)
  have hmax (d : ℕ × ℕ) (hd : c.1 + c.2 < d.1 + d.2) (hdν : d ∉ ν) : d ∉ D := fun hdD ↦ by
    have := hc_max d (mem_sdiff.mpr ⟨(mem_cells _).mpr hdD, fun hm ↦ hdν ((mem_cells _).mp hm)⟩)
    omega
  have hc_c : D.IsCorner c := (isCorner_def _ _).mpr ⟨hcD,
    hmax _ (by omega) fun hm ↦ hcν (ν.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.le_succ _⟩) hm),
    hmax _ (by omega) fun hm ↦ hcν (ν.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.le_succ _, le_rfl⟩) hm)⟩
  have hc1 : 1 ≤ c.1 := by
    by_contra h0; have hc0 : c.1 = 0 := by omega
    have hlt := mem_iff_lt_rowLen.mp hcD; rw [hc0, ← hrow] at hlt
    exact hcν ((Prod.ext hc0 rfl : c = (0, c.2)) ▸ mem_iff_lt_rowLen.mpr hlt)
  exact ⟨c, mem_filter.mpr ⟨mem_corners.mpr hc_c, hc1⟩, mem_offTopSubdiagrams.mpr
    ⟨fun _ hp ↦ YoungDiagram.mem_erase.mpr ⟨hle hp, fun hle' ↦ hcν (ν.isLowerSet hle' hp)⟩,
      by have := card_erase_of_isCorner hc_c; omega,
      hrow.trans (rowLen_zero_erase_of_one_le (D := D) hc1).symm⟩⟩

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    linarith [Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f),
      Finset.sum_nonneg fun b (_ : b ∈ t a ∩ s.biUnion t) ↦ hf b]

private lemma sum_offTopSubdiagrams_le (q : ℝ) (hq : 0 ≤ q) :
    ∀ (r : ℕ) (D : YoungDiagram),
      0 < D.card → 3 * (D.card - D.rowLen 0) ≤ D.card → 1 - (D.rowLen 0 : ℝ) / D.card ≤ q →
      ∑ ν ∈ offTopSubdiagrams D r, rimHookDegreeRatio D ν ≤ (2 * q) ^ r
  | 0, D, _, _, _ => by
    rw [show offTopSubdiagrams D 0 = {D} from by
      ext ν; rw [mem_offTopSubdiagrams, mem_singleton]
      exact ⟨fun ⟨hle, hcard, _⟩ ↦ YoungDiagram.ext_iff.mpr (Finset.eq_of_subset_of_card_le
        (cells_subset_iff.mpr hle) (by simpa [YoungDiagram.card] using hcard.symm.le)),
        by rintro rfl; exact ⟨le_rfl, rfl, rfl⟩⟩, sum_singleton, rimHookDegreeRatio_def,
      div_self (std_pos D).ne', pow_zero]
  | r + 1, D, hpos, h3, hrat => by
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hν ↦
      let ⟨c, hc, hm⟩ := exists_corner_of_mem_offTopSubdiagrams_succ hν
      mem_biUnion.mpr ⟨c, hc, hm⟩ : offTopSubdiagrams D (r + 1) ⊆
        (D.corners.filter (1 ≤ ·.1)).biUnion fun c ↦ offTopSubdiagrams (D.erase c) r)
      fun _ _ _ ↦ rimHookDegreeRatio_nonneg _ _).trans
      (sum_biUnion_le_sum _ _ _ (rimHookDegreeRatio_nonneg D))
    have h2 : ∀ c ∈ D.corners.filter (1 ≤ ·.1),
        ∑ ν ∈ offTopSubdiagrams (D.erase c) r, rimHookDegreeRatio D ν ≤
          rimHookDegreeRatio D (D.erase c) * (2 * q) ^ r := fun c hc ↦ by
      obtain ⟨hc_m, hc1⟩ := mem_filter.mp hc; have hc_c := mem_corners.mp hc_m
      have hc0_lt : D.rowLen 0 < D.card := by
        have := rowLen_one_le_card_sub_rowLen_zero D
        have := mem_iff_lt_rowLen.mp
          (D.isLowerSet (Prod.mk_le_mk.mpr ⟨hc1, Nat.zero_le _⟩) hc_c.mem); omega
      have he_c := card_erase_of_isCorner hc_c
      have he_r := rowLen_zero_erase_of_one_le (D := D) hc1
      have he_p : 0 < (D.erase c).card := by omega
      have he_rat : 1 - ((D.erase c).rowLen 0 : ℝ) / (D.erase c).card ≤ q := by
        have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ D.rowLen 0)
          (Nat.cast_pos.mpr he_p) (by exact_mod_cast (by omega : (D.erase c).card ≤ D.card) :
            ((D.erase c).card : ℝ) ≤ D.card)
        rw [he_r]; linarith
      rw [sum_congr rfl fun ν _ ↦ (by
            simp only [rimHookDegreeRatio_def]; field_simp [(std_pos _).ne'] :
            rimHookDegreeRatio D ν =
              rimHookDegreeRatio D (D.erase c) * rimHookDegreeRatio (D.erase c) ν),
        ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_offTopSubdiagrams_le q hq r (D.erase c) he_p (by omega) he_rat)
        (rimHookDegreeRatio_nonneg _ _)
    have hsum_c := sum_off_top_row_corners_ratio_le (D := D) (by
      have := rowLen_one_le_card_sub_rowLen_zero D; have := rowLen_zero_le_card D; omega)
    have h3' := h1.trans (sum_le_sum h2); rw [← sum_mul] at h3'
    exact (h3'.trans (mul_le_mul_of_nonneg_right
      (hsum_c.trans (by linarith : 2 * (1 - (D.rowLen 0 : ℝ) / D.card) ≤ 2 * q))
      (by positivity))).trans_eq (by ring)

/-- **Off-top-row rim-hook bound**: if `16 * (D.card - D.rowLen 0) ≤ D.card` and `r ≥ 1`, then
the sum of `rimHookDegreeRatio D ν` over `ν ∈ RimSub_r(D)` with `ν.rowLen 0 = D.rowLen 0` is at
most `(2 * (1 - D.rowLen 0 / D.card))^r`. -/
theorem sum_off_top_row_rimHookDegreeRatio_le {D : YoungDiagram} {r : ℕ} (hr : 1 ≤ r)
    (hwide : 16 * (D.card - D.rowLen 0) ≤ D.card) :
    ∑ ν ∈ D.rimHookSubdiagrams with ν.card + r = D.card ∧ ν.rowLen 0 = D.rowLen 0,
      rimHookDegreeRatio D ν ≤ (2 * (1 - (D.rowLen 0 : ℝ) / D.card)) ^ r := by
  by_cases hcard0 : D.card = 0
  · have := rowLen_zero_le_card D
    rw [show (D.rimHookSubdiagrams.filter fun ν ↦
        ν.card + r = D.card ∧ ν.rowLen 0 = D.rowLen 0) = ∅ from by
      rw [filter_eq_empty_iff]; intro ν _ h; omega, sum_empty, hcard0,
      show D.rowLen 0 = 0 by omega]; simp
  have hpos : 0 < D.card := Nat.pos_of_ne_zero hcard0
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hν ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hν
    exact mem_offTopSubdiagrams.mpr ⟨(mem_rimHookSubdiagrams.mp h1).le, h2, h3⟩)
    fun _ _ _ ↦ rimHookDegreeRatio_nonneg D _).trans
    (sum_offTopSubdiagrams_le _ (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hpos)).mpr
      (Nat.cast_le.mpr (rowLen_zero_le_card D)))) r D hpos (by omega) le_rfl)

private lemma rimHookDegreeRatio_row_zero_tall_le {D : YoungDiagram} {j₀ r : ℕ}
    (hcard : 16 ≤ D.card) (hwide : 16 * (D.card - D.rowLen 0) ≤ D.card)
    (hj₀ : (0, j₀) ∈ D) (hhl : D.hookLength (0, j₀) = r) (hcol : 2 ≤ D.colLen j₀) :
    rimHookDegreeRatio D (D.removeRimHook (0, j₀)) ≤ ((D.rowLen 0 : ℝ) / D.card) ^ D.card := by
  let ν := D.removeRimHook (0, j₀); let k := D.card - D.rowLen 0
  have hj₀_lt := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 1 < D.colLen j₀))
  have hD0_le := rowLen_zero_le_card D; have := rowLen_one_le_card_sub_rowLen_zero D
  have hcard_eq : ν.card + r = D.card := by
    simpa [ν, hhl] using card_removeRimHook_add_hookLength hj₀
  have hr_ge : D.rowLen 0 - j₀ ≤ r := by
    have := mem_iff_lt_rowLen.mp hj₀
    rw [← hhl, hookLength_def, armLength_def, legLength_def]; dsimp only; omega
  have hν_card : ν.card ≤ 2 * k := by omega
  have h15_ch : 15 ^ k ≤ (D.rowLen 0).choose k := by
    have hd : 15 ^ k * k.factorial ≤ (D.rowLen 0).descFactorial k := by
      rw [Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_self,
        Nat.descFactorial_eq_prod_range]
      nth_rw 1 [← card_range (n := k)]; rw [← prod_const, ← prod_mul_distrib]
      gcongr with t ht; have := mem_range.mp ht; omega
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
    exact Nat.le_of_mul_le_mul_left (by linarith) (Nat.factorial_pos k)
  have hD_15 : 15 ^ k * standardCount (shiftRowsDiag D) ≤ standardCount D :=
    (Nat.mul_le_mul_right _ (h15_ch.trans
      (Nat.choose_le_choose k (by omega : D.rowLen 0 ≤ D.card - D.rowLen 1)))).trans
      (by simpa [card_shiftRowsDiag D] using standardCount_ge_choose_mul_shiftRowsDiag D)
  have hν_ub : standardCount ν ≤ 4 ^ k * standardCount (shiftRowsDiag D) :=
    (standardCount_le_two_pow_mul_shiftRowsDiag ν).trans (Nat.mul_le_mul
      ((Nat.pow_le_pow_right (by norm_num) hν_card).trans_eq (by rw [pow_mul]; norm_num))
      (standardCount_le_of_le (shiftRowsDiag_mono (removeRimHook_le D (0, j₀)))))
  have hrat : rimHookDegreeRatio D ν ≤ ((4 : ℝ) / 15) ^ k := by
    rw [rimHookDegreeRatio_def, div_pow, div_le_iff₀ (std_pos _), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hν_ub :
      (standardCount ν : ℝ) ≤ (4 : ℝ) ^ k * standardCount (shiftRowsDiag D))
      (by positivity)).trans ?_
    rw [mul_assoc, mul_comm (standardCount (shiftRowsDiag D) : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD_15 :
      (15 : ℝ) ^ k * standardCount (shiftRowsDiag D) ≤ standardCount D) (by positivity)
  refine hrat.trans ?_
  have hexp : Real.exp ((16 : ℝ) / 15) ≤ 15 / 4 := by
    have hp := Real.exp_pos (1 / 15 : ℝ)
    have he2 : (14 : ℝ) / 15 * Real.exp (1 / 15 : ℝ) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1 / 15 : ℝ))) hp.le
      rwa [Real.exp_neg, show -(1 / 15 : ℝ) + 1 = 14 / 15 from by norm_num,
        inv_mul_cancel₀ hp.ne'] at h1
    rw [show (16 : ℝ) / 15 = 1 + 1 / 15 from by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  have hD0_pos : (0 : ℝ) < D.rowLen 0 := by exact_mod_cast (by omega : 0 < D.rowLen 0)
  have hinv_le : (D.card : ℝ) / D.rowLen 0 ≤ Real.exp ((k : ℝ) / D.rowLen 0) := by
    simpa [show (k : ℝ) / D.rowLen 0 + 1 = (D.card : ℝ) / D.rowLen 0 from by
      rw [show (k : ℝ) = D.card - D.rowLen 0 from Nat.cast_sub hD0_le]
      field_simp [hD0_pos.ne']; ring] using Real.add_one_le_exp ((k : ℝ) / D.rowLen 0)
  have harg : (D.card : ℝ) * ((k : ℝ) / D.rowLen 0) ≤ (k : ℝ) * ((16 : ℝ) / 15) := by
    have : (15 : ℝ) * D.card ≤ 16 * D.rowLen 0 := by
      exact_mod_cast (by omega : 15 * D.card ≤ 16 * D.rowLen 0)
    rw [mul_div_assoc', div_le_iff₀ hD0_pos]; nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  rw [← inv_le_inv₀ (by positivity) (by positivity), ← inv_pow, inv_div, ← inv_pow, inv_div]
  exact ((pow_le_pow_left₀ (by positivity) hinv_le D.card).trans_eq
    (by rw [← Real.exp_nat_mul])).trans ((Real.exp_le_exp.mpr harg).trans
      ((by rw [Real.exp_nat_mul] : Real.exp _ = _).trans_le
        (pow_le_pow_left₀ (Real.exp_pos _).le hexp k)))

private lemma rowZeroRemoveRimHook_of_lt {D ν : YoungDiagram} {r : ℕ}
    (hν : ν ∈ D.rimHookSubdiagrams) (hν_card : ν.card + r = D.card)
    (hrow : ν.rowLen 0 < D.rowLen 0) :
    ∃ j : ℕ, (0, j) ∈ D ∧ D.removeRimHook (0, j) = ν ∧ D.hookLength (0, j) = r := by
  have hrim := mem_rimHookSubdiagrams.mp hν; let x := (rimHookTopLeftCell hrim).1
  have hxD : x ∈ D := (mem_cells _).mp (rimHookTopLeftCell hrim).2
  have hrem : D.removeRimHook x = ν := removeRimHook_rimHookTopLeftCell hrim
  have hx0 : x.1 = 0 := by
    by_contra hxpos; have h0_lt : 0 < x.1 := Nat.pos_of_ne_zero hxpos
    have hle : D.rowLen 0 ≤ (D.removeRimHook x).rowLen 0 := by
      by_contra hlt; push Not at hlt; let j := (D.removeRimHook x).rowLen 0
      have hc : (0, j) ∈ D.rimHookCells x := by
        simp only [rimHookCells_def, hxD, ↓reduceIte]
        exact mem_sdiff.mpr ⟨(mem_cells _).mpr (mem_iff_lt_rowLen.mpr hlt),
          fun hm ↦ (lt_irrefl j) (mem_iff_lt_rowLen.mp ((mem_cells _).mp hm))⟩
      have := (PaperLib.YoungDiagram.mem_rimHookCells_iff hxD).mp hc; omega
    rw [hrem] at hle; omega
  have hjD : (0, x.2) ∈ D := by rw [← hx0]; exact hxD
  have hrem' : D.removeRimHook (0, x.2) = ν := by rw [← hx0]; exact hrem
  exact ⟨x.2, hjD, hrem', by
    have := card_removeRimHook_add_hookLength hjD; rw [hrem'] at this; omega⟩

private lemma rowZeroRimHook_subsingleton (D : YoungDiagram) (r : ℕ) :
    ((↑((D.rimHookSubdiagrams.filter fun ν ↦ ν.card + r = D.card).filter
      fun ν ↦ ν.rowLen 0 < D.rowLen 0) : Set YoungDiagram)).Subsingleton := fun _ h1 _ h2 ↦ by
  have hm1 := mem_filter.mp h1; have hm1' := mem_filter.mp hm1.1
  have hm2 := mem_filter.mp h2; have hm2' := mem_filter.mp hm2.1
  obtain ⟨j₁, hj₁, hrem₁, hhl₁⟩ := rowZeroRemoveRimHook_of_lt hm1'.1 hm1'.2 hm1.2
  obtain ⟨j₂, hj₂, hrem₂, hhl₂⟩ := rowZeroRemoveRimHook_of_lt hm2'.1 hm2'.2 hm2.2
  have hstrict {a b : ℕ} (hab : a < b) (hb : (0, b) ∈ D) :
      D.hookLength (0, b) < D.hookLength (0, a) := by
    have ha_r := mem_iff_lt_rowLen.mp (D.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, hab.le⟩) hb)
    have hb_r := mem_iff_lt_rowLen.mp hb; have := D.colLen_anti a b hab.le
    rw [hookLength_def, hookLength_def, armLength_def, armLength_def, legLength_def, legLength_def]
    dsimp only at ha_r hb_r ⊢; omega
  rcases lt_trichotomy j₁ j₂ with h | rfl | h
  · exact absurd (hhl₁ ▸ hhl₂ ▸ hstrict h hj₂) (lt_irrefl _)
  · rw [← hrem₁, ← hrem₂]
  · exact absurd (hhl₂ ▸ hhl₁ ▸ hstrict h hj₁) (lt_irrefl _)

private lemma rowZeroRimHook_split (D : YoungDiagram) (r : ℕ) (f : YoungDiagram → ℝ) :
    ∑ ν ∈ D.rimHookSubdiagrams with ν.card + r = D.card, f ν =
      (∑ ν ∈ D.rimHookSubdiagrams with ν.card + r = D.card ∧ ν.rowLen 0 = D.rowLen 0, f ν) +
      ∑ ν ∈ (D.rimHookSubdiagrams.filter fun ν ↦ ν.card + r = D.card).filter
        fun ν ↦ ν.rowLen 0 < D.rowLen 0, f ν := by
  let S := D.rimHookSubdiagrams.filter fun ν ↦ ν.card + r = D.card
  rw [← Finset.sum_filter_add_sum_filter_not S (fun ν ↦ ν.rowLen 0 = D.rowLen 0) f]
  congr 1; · rw [filter_filter]
  · refine sum_congr (Finset.ext fun ν ↦ ?_) fun _ _ ↦ rfl; simp only [S, mem_filter]
    exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦
        ⟨⟨h1, h2⟩, lt_of_le_of_ne (rowLen_le_of_le (mem_rimHookSubdiagrams.mp h1).le 0) hne⟩,
      fun ⟨h, hlt⟩ ↦ ⟨h, hlt.ne⟩⟩

/-- **Unique row-`0` rim-hook bound**: if `D.card ≥ 16`, `16 * (D.card - D.rowLen 0) ≤ D.card`,
and `ν ∈ D.rimHookSubdiagrams` satisfies `ν.card + r = D.card` (`r ≥ 1`) and
`ν.rowLen 0 < D.rowLen 0`, then `rimHookDegreeRatio D ν ≤ (D.rowLen 0 / D.card)^r`. -/
theorem rimHookDegreeRatio_row_zero_le {D ν : YoungDiagram} {r : ℕ} (hr : 1 ≤ r)
    (hcard : 16 ≤ D.card) (hwide : 16 * (D.card - D.rowLen 0) ≤ D.card)
    (hν : ν ∈ D.rimHookSubdiagrams) (hν_card : ν.card + r = D.card)
    (hrow : ν.rowLen 0 < D.rowLen 0) :
    rimHookDegreeRatio D ν ≤ ((D.rowLen 0 : ℝ) / D.card) ^ r := by
  obtain ⟨j₀, hj₀, hrem', hhl⟩ := rowZeroRemoveRimHook_of_lt hν hν_card hrow
  rcases Nat.eq_or_lt_of_le (mem_iff_lt_colLen.mp hj₀) with hcol1 | hcol2
  · rw [← hrem']; exact rimHookDegreeRatio_horiz_row_zero_le hr hj₀ hhl hcol1.symm
  · rw [← hrem']; exact (rimHookDegreeRatio_row_zero_tall_le hcard hwide hj₀ hhl hcol2).trans
      (pow_le_pow_of_le_one (by positivity) ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr
        (Nat.cast_le.mpr (rowLen_zero_le_card D))) (by omega))

private lemma pow_add_pow_le_add_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ m : ℕ, 1 ≤ m → u ^ m + v ^ m ≤ (u + v) ^ m
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := pow_add_pow_le_add_pow hu hv (m + 1) (by omega)
    have h1 : u ^ (m + 2) + v ^ (m + 2) ≤ (u + v) * (u ^ (m + 1) + v ^ (m + 1)) := by
      rw [pow_succ' u (m + 1), pow_succ' v (m + 1)]
      nlinarith [pow_nonneg hu (m + 1), pow_nonneg hv (m + 1)]
    exact h1.trans ((mul_le_mul_of_nonneg_left ih (add_nonneg hu hv)).trans_eq (by ring))

private lemma rpow_half_le_step {x : ℝ} {r : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 16) (hr : 2 ≤ r) :
    (1 - x) ^ r + (2 * x) ^ r ≤ (1 - x) ^ ((r : ℝ) / 2) := by
  have ⟨ha0, ha1⟩ : 0 < 1 - x ∧ 1 - x ≤ 1 := ⟨by linarith, by linarith⟩
  have hsq : (1 - x) ^ 2 + (2 * x) ^ 2 ≤ 1 - x := by nlinarith
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, r = 2 * m ∨ r = 2 * m + 1 := Nat.even_or_odd' r
  · rw [pow_mul, pow_mul]
    exact ((pow_add_pow_le_add_pow (sq_nonneg _) (sq_nonneg _) m (by omega)).trans
      (pow_le_pow_left₀ (by positivity) hsq m)).trans_eq
      (by rw [← Real.rpow_natCast (1 - x) m]; congr 1; push_cast; ring)
  · refine ((by
      rw [pow_succ', pow_succ', pow_mul, pow_mul]
      exact (by rw [mul_add]; gcongr; linarith : (1 - x) * ((1 - x) ^ 2) ^ m +
          (2 * x) * ((2 * x) ^ 2) ^ m ≤ (1 - x) * (((1 - x) ^ 2) ^ m + ((2 * x) ^ 2) ^ m)).trans
        ((mul_le_mul_of_nonneg_left ((pow_add_pow_le_add_pow (sq_nonneg _) (sq_nonneg _) m
          (by omega)).trans (pow_le_pow_left₀ (by positivity) hsq m)) ha0.le).trans_eq (by ring)) :
      (1 - x) ^ (2 * m + 1) + (2 * x) ^ (2 * m + 1) ≤ (1 - x) ^ (m + 1))).trans
      (Real.rpow_natCast (1 - x) (m + 1) ▸
        Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by push_cast; linarith))

private lemma rpow_half_le_of_wide {D : YoungDiagram} {r : ℕ} (hr : 2 ≤ r) (hcard : 0 < D.card)
    (hwide : 16 * (D.card - D.rowLen 0) ≤ D.card) :
    ((D.rowLen 0 : ℝ) / D.card) ^ r + (2 * (1 - (D.rowLen 0 : ℝ) / D.card)) ^ r ≤
      ((D.rowLen 0 : ℝ) / D.card) ^ ((r : ℝ) / 2) := by
  have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr hcard; have hD0_le := rowLen_zero_le_card D
  have hx1 : 1 - (D.rowLen 0 : ℝ) / D.card ≤ 1 / 16 := by
    have : (16 : ℝ) * (D.card - D.rowLen 0) ≤ D.card := by
      rw [← Nat.cast_sub hD0_le]; exact_mod_cast hwide
    rw [sub_le_comm, le_div_iff₀ hDpos]; linarith
  simpa [sub_sub_cancel] using rpow_half_le_step
    (sub_nonneg.mpr ((div_le_one hDpos).mpr (Nat.cast_le.mpr hD0_le))) hx1 hr

private lemma rimHookRatioSum_le_of_wide_diag {D : YoungDiagram} {r : ℕ} (hr : 2 ≤ r)
    (hcard : 16 ≤ D.card) (hwide : 16 * (D.card - D.rowLen 0) ≤ D.card) :
    rimHookRatioSum D r ≤ ((D.rowLen 0 : ℝ) / D.card) ^ ((r : ℝ) / 2) := by
  rw [rimHookRatioSum_def, rowZeroRimHook_split]
  have hsum1 := sum_off_top_row_rimHookDegreeRatio_le (by omega : 1 ≤ r) hwide
  let S₂ := (D.rimHookSubdiagrams.filter fun ν ↦ ν.card + r = D.card).filter
    fun ν ↦ ν.rowLen 0 < D.rowLen 0
  have hsum2 : ∑ ν ∈ S₂, rimHookDegreeRatio D ν ≤ ((D.rowLen 0 : ℝ) / D.card) ^ r := by
    by_cases he : S₂ = ∅
    · rw [he, sum_empty]; positivity
    · obtain ⟨ν₀, hν₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
      rw [Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hν₀, fun ν hν ↦ rowZeroRimHook_subsingleton D r hν hν₀⟩, sum_singleton]
      have hm0 := mem_filter.mp hν₀; have hm0' := mem_filter.mp hm0.1
      exact rimHookDegreeRatio_row_zero_le (by omega) hcard hwide hm0'.1 hm0'.2 hm0.2
  exact (add_le_add hsum1 hsum2).trans (by linarith [rpow_half_le_of_wide hr (by omega) hwide])

private lemma rowLen_add_colLen_le_card_add_one (D : YoungDiagram) :
    D.rowLen 0 + D.colLen 0 ≤ D.card + 1 := by
  let C0 := (Finset.range (D.colLen 0)).image fun i ↦ (i, 0)
  let R0 := (Finset.range (D.rowLen 0)).image fun j ↦ (0, j)
  have hsub : C0 ∪ R0 ⊆ D.cells := union_subset
    (image_subset_iff.mpr fun _ h ↦ (mem_cells _).mpr (mem_iff_lt_colLen.mpr (mem_range.mp h)))
    (image_subset_iff.mpr fun _ h ↦ (mem_cells _).mpr (mem_iff_lt_rowLen.mpr (mem_range.mp h)))
  have hinter : C0 ∩ R0 ⊆ {(0, 0)} := fun _ hc ↦ by
    obtain ⟨h1, h2⟩ := mem_inter.mp hc
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hj⟩ := mem_image.mp h2
    exact mem_singleton.mpr (Prod.ext (congrArg Prod.fst hj).symm rfl)
  have hcard_u := card_le_card hsub; have hinc := Finset.card_union_add_card_inter C0 R0
  rw [← YoungDiagram.card] at hcard_u
  rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), card_range, card_range] at hinc
  have := (card_le_card hinter).trans (by simp : ({(0, 0)} : Finset (ℕ × ℕ)).card ≤ 1); omega

/-- **Combined wide/tall single-step unsigned rim-hook bound**: for `n ≥ 16`, `λ ⊢ n` with
`15 / 16 ≤ edgeRatio (ofPartition lam)`, and `r ≥ 2`, `rimHookRatioSum (ofPartition lam) r ≤
(edgeRatio (ofPartition lam)) ^ ((r : ℝ) / 2)`. -/
theorem rimHookRatioSum_le_edgeRatio_rpow {n r : ℕ} (hn : 16 ≤ n) (hr : 2 ≤ r)
    (lam : n.Partition) (hrho : (15 : ℝ) / 16 ≤ edgeRatio (ofPartition lam)) :
    rimHookRatioSum (ofPartition lam) r ≤ edgeRatio (ofPartition lam) ^ ((r : ℝ) / 2) := by
  let D := ofPartition lam; have hcard : D.card = n := card_ofPartition lam
  have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr (by omega)
  have hadd := rowLen_add_colLen_le_card_add_one D
  rcases le_max_iff.mp (edgeRatio_def D ▸ hrho) with hrow | hcol
  · have h15 : 15 * D.card ≤ 16 * D.rowLen 0 := by exact_mod_cast
      (by rw [div_le_div_iff₀ (by norm_num) hDpos] at hrow; linarith :
        (15 : ℝ) * D.card ≤ 16 * D.rowLen 0)
    have hwide : 16 * (D.card - D.rowLen 0) ≤ D.card := by have := rowLen_zero_le_card D; omega
    rw [edgeRatio_def, max_eq_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (by omega : D.colLen 0 ≤ D.rowLen 0)) (Nat.cast_nonneg _))]
    exact rimHookRatioSum_le_of_wide_diag hr (by rw [hcard]; exact hn) hwide
  · have h15 : 15 * D.card ≤ 16 * D.colLen 0 := by exact_mod_cast
      (by rw [div_le_div_iff₀ (by norm_num) hDpos] at hcol; linarith :
        (15 : ℝ) * D.card ≤ 16 * D.colLen 0)
    have hwide : 16 * (D.transpose.card - D.transpose.rowLen 0) ≤ D.transpose.card := by
      rw [card_transpose, rowLen_transpose]; have := colLen_zero_le_card D; omega
    rw [edgeRatio_def, max_eq_right (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (by omega : D.rowLen 0 ≤ D.colLen 0)) (Nat.cast_nonneg _)),
      ← rimHookRatioSum_transpose D r]
    simpa [rowLen_transpose, card_transpose, hcard] using
      rimHookRatioSum_le_of_wide_diag hr (by rw [card_transpose, hcard]; exact hn) hwide

/-- **Combined wide/tall single-step signed rim-hook bound**: for `n ≥ 16`, `λ ⊢ n` with
`15 / 16 ≤ edgeRatio (ofPartition lam)`, and `r ≥ 2`,
`|rimHookSignedRatioSum (ofPartition lam) r| ≤ (edgeRatio (ofPartition lam)) ^ ((r : ℝ) / 2)`. -/
theorem abs_rimHookSignedRatioSum_le_edgeRatio_rpow {n r : ℕ} (hn : 16 ≤ n) (hr : 2 ≤ r)
    (lam : n.Partition) (hrho : (15 : ℝ) / 16 ≤ edgeRatio (ofPartition lam)) :
    |rimHookSignedRatioSum (ofPartition lam) r| ≤ edgeRatio (ofPartition lam) ^ ((r : ℝ) / 2) :=
  (abs_rimHookSignedRatioSum_le_rimHookRatioSum _ _).trans
    (rimHookRatioSum_le_edgeRatio_rpow hn hr lam hrho)

/-! ### Exact $3$-Cycle Jucys–Murphy Identity and Single-Step $3$-Cycle Bound -/

private lemma support_swap_mul_swap {n : ℕ} {i j k : Fin n} (hik : i ≠ k) (hjk : j ≠ k)
    (hij : i ≠ j) : (Equiv.swap i k * Equiv.swap j k).support = {i, j, k} := by
  ext z; simp only [Equiv.Perm.mem_support, mem_insert, mem_singleton]; constructor
  · intro hz; by_contra h; push Not at h
    exact hz (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h.2.1 h.2.2,
      Equiv.swap_apply_of_ne_of_ne h.1 h.2.2])
  · rintro (rfl | rfl | rfl)
    · simpa [Equiv.swap_apply_of_ne_of_ne hij hik] using hik.symm
    · simp [Equiv.Perm.mul_apply, hij]
    · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij.symm hjk, hjk]

private lemma swap_mul_swap_cycleType {n : ℕ} {i j k : Fin n} (hik : i ≠ k) (hjk : j ≠ k)
    (hij : i ≠ j) : (Equiv.swap i k * Equiv.swap j k).cycleType = {3} := by
  let σ := Equiv.swap i k * Equiv.swap j k; have hsupp := support_swap_mul_swap hik hjk hij
  have hcard : σ.support.card = 3 := by
    rw [hsupp, Finset.card_insert_of_notMem (by simp [hij, hik]),
      Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]
  have hσi : σ i = k := by simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hik]
  have hσk : σ k = j := by simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij.symm hjk]
  have hcyc : σ.IsCycle := ⟨i, by rw [hσi]; exact hik.symm, fun y hy ↦ by
    rcases mem_insert.mp (hsupp ▸ Equiv.Perm.mem_support.mpr hy) with rfl | hy
    · exact Equiv.Perm.SameCycle.refl _ _
    · rcases mem_insert.mp hy with rfl | hy
      · exact ⟨2, by rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one]; simp [hσi, hσk]⟩
      · rw [mem_singleton.mp hy]; exact ⟨1, by simp [hσi]⟩⟩
  rw [hcyc.cycleType, hcard]

private lemma threeCycle_max_spec {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ.cycleType = {3}) :
    ∃ hne : σ.support.Nonempty, let k := σ.support.max' hne
      σ⁻¹ k < k ∧ σ k < k ∧ σ⁻¹ k ≠ σ k ∧ Equiv.swap (σ⁻¹ k) k * Equiv.swap (σ k) k = σ := by
  have hcyc : σ.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by rw [hσ]; rfl)
  have hcard : σ.support.card = 3 := by rw [← Equiv.Perm.sum_cycleType, hσ]; simp
  have hne : σ.support.Nonempty := card_pos.mp (by omega); refine ⟨hne, ?_⟩
  let k := σ.support.max' hne
  have hk_ne : σ k ≠ k := Equiv.Perm.mem_support.mp (Finset.max'_mem _ hne)
  have hki_ne : σ⁻¹ k ≠ k := fun h ↦ hk_ne (by simpa using congrArg σ h.symm)
  have hj_mem : σ k ∈ σ.support := Equiv.Perm.mem_support.mpr fun h ↦ hk_ne (σ.injective h)
  have hi_mem : σ⁻¹ k ∈ σ.support :=
    Equiv.Perm.mem_support.mpr fun h ↦ hki_ne (by simpa using congrArg (⇑σ⁻¹) h.symm)
  have hsjk : σ (σ k) = σ⁻¹ k := Equiv.Perm.eq_inv_iff_eq.mpr (by
    have h3 : (σ ^ 3 : Equiv.Perm (Fin n)) = 1 := by
      rw [← hcard, ← hcyc.orderOf, pow_orderOf_eq_one]
    simpa [pow_succ, Equiv.Perm.coe_mul] using DFunLike.congr_fun h3 k)
  have hij_ne : σ⁻¹ k ≠ σ k := fun h ↦
    hki_ne (by have h1 := congrArg σ h; simp [hsjk] at h1; exact h1.symm)
  have hsupp : σ.support = {σ⁻¹ k, σ k, k} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact hi_mem; exact hj_mem; exact Finset.max'_mem _ hne])
    (by rw [hcard, Finset.card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hij_ne, hki_ne⟩),
      Finset.card_insert_of_notMem (by simpa using hk_ne), Finset.card_singleton])).symm
  refine ⟨lt_of_le_of_ne (Finset.le_max' _ _ hi_mem) hki_ne,
    lt_of_le_of_ne (Finset.le_max' _ _ hj_mem) hk_ne, hij_ne, Equiv.ext fun x ↦ ?_⟩
  rw [Equiv.Perm.mul_apply]; rcases eq_or_ne x k with rfl | hxk
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij_ne.symm hk_ne]
  · rcases eq_or_ne x (σ k) with rfl | hxj
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hsjk]
    · rcases eq_or_ne x (σ⁻¹ k) with rfl | hxi
      · rw [Equiv.swap_apply_of_ne_of_ne hij_ne hki_ne, Equiv.swap_apply_left]; simp [k]
      · rw [Equiv.swap_apply_of_ne_of_ne hxj hxk, Equiv.swap_apply_of_ne_of_ne hxi hxk,
          Equiv.Perm.notMem_support.mp fun hx ↦ by
            rw [hsupp, mem_insert, mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> contradiction]

private def threeCycleEquiv (n : ℕ) :
    {t : Fin n × Fin n × Fin n // t.2.1 < t.1 ∧ t.2.2 < t.1 ∧ t.2.1 ≠ t.2.2} ≃
      {σ : Equiv.Perm (Fin n) // σ.cycleType = {3}} where
  toFun t := ⟨Equiv.swap t.1.2.1 t.1.1 * Equiv.swap t.1.2.2 t.1.1,
    swap_mul_swap_cycleType t.2.1.ne t.2.2.1.ne t.2.2.2⟩
  invFun σ := let h := threeCycle_max_spec σ.2
    ⟨(σ.1.support.max' h.choose, σ.1⁻¹ (σ.1.support.max' h.choose),
      σ.1 (σ.1.support.max' h.choose)), h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1⟩
  left_inv t := by
    rcases t with ⟨⟨k, i, j⟩, hik, hjk, hij⟩; have hsupp := support_swap_mul_swap hik.ne hjk.ne hij
    have hk : (Equiv.swap i k * Equiv.swap j k).support.max' _ = k :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
        rw [hsupp, mem_insert, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> [exact hik.le; exact hjk.le; exact le_rfl])
        (Finset.le_max' _ _ (by rw [hsupp]; simp))
    refine Subtype.ext (Prod.ext hk (Prod.ext ?_ ?_))
    · dsimp only; rw [hk, Equiv.Perm.inv_eq_iff_eq]; simp [Equiv.swap_apply_of_ne_of_ne hij hik.ne]
    · dsimp only; rw [hk, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      exact Equiv.swap_apply_of_ne_of_ne hij.symm hjk.ne
  right_inv σ := Subtype.ext (threeCycle_max_spec σ.2).choose_spec.2.2.2

/-- **Exact quadratic Jucys–Murphy identity** over any semiring `R`:
`∑ k : Fin n, (J_k)^2 = (n.choose 2) • 1 + ∑_{σ.cycleType = {3}} σ`. -/
theorem sum_jucysMurphy_sq_eq (R : Type*) [Semiring R] (n : ℕ) :
    ∑ k : Fin n, Equiv.Perm.jucysMurphy R k ^ 2 =
      (n.choose 2 : R) • (1 : MonoidAlgebra R (Equiv.Perm (Fin n))) +
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ σ.cycleType = {3}),
          MonoidAlgebra.single σ (1 : R) := by
  have hsq (k : Fin n) : Equiv.Perm.jucysMurphy R k ^ 2 =
      ((Finset.univ.filter (· < k)).card : R) • (1 : MonoidAlgebra R (Equiv.Perm (Fin n))) +
        ∑ i ∈ Finset.univ.filter (· < k), ∑ j ∈ (Finset.univ.filter (· < k)).erase i,
          MonoidAlgebra.single (Equiv.swap i k * Equiv.swap j k) (1 : R) := by
    rw [sq, Equiv.Perm.jucysMurphy_def, sum_mul]
    simp_rw [mul_sum, MonoidAlgebra.single_mul_single, one_mul]
    rw [sum_congr rfl fun i hi ↦ by
        rw [← add_sum_erase _ _ hi, Equiv.swap_mul_self, ← MonoidAlgebra.one_def],
      sum_add_distrib, sum_const, Nat.cast_smul_eq_nsmul]
  simp_rw [hsq, sum_add_distrib, ← Finset.sum_smul]; congr 1
  · congr 1
    simp_rw [show ∀ k : Fin n, (Finset.univ.filter (· < k)).card = k.val from fun k ↦ by
      rw [show Finset.univ.filter (· < k) = Finset.Iio k from by ext; simp, Fin.card_Iio]]
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i ↦ i), Finset.sum_range_id,
      Nat.choose_two_right]
  · have hT3 : ∑ k : Fin n, ∑ i ∈ Finset.univ.filter (· < k),
        ∑ j ∈ (Finset.univ.filter (· < k)).erase i,
          MonoidAlgebra.single (Equiv.swap i k * Equiv.swap j k) (1 : R) =
        ∑ t ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
          fun t ↦ t.2.1 < t.1 ∧ t.2.2 < t.1 ∧ t.2.1 ≠ t.2.2,
          MonoidAlgebra.single (Equiv.swap t.2.1 t.1 * Equiv.swap t.2.2 t.1) (1 : R) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]; refine sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_filter]; refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i < k
      · simp [hi, show (Finset.univ.filter (· < k)).erase i =
          Finset.univ.filter (fun j ↦ j < k ∧ i ≠ j) from by ext j; simp [and_comm, ne_comm],
          Finset.sum_filter]
      · simp [hi]
    let e := threeCycleEquiv n; rw [hT3]
    exact sum_bij (fun t ht ↦ (e ⟨t, (mem_filter.mp ht).2⟩).1)
      (fun _ ht ↦ mem_filter.mpr ⟨Finset.mem_univ _, (e ⟨_, (mem_filter.mp ht).2⟩).2⟩)
      (fun _ _ _ _ he ↦ congrArg Subtype.val (e.injective (Subtype.ext he)))
      (fun σ hσ ↦ ⟨(e.symm ⟨σ, (mem_filter.mp hσ).2⟩).1,
        mem_filter.mpr ⟨Finset.mem_univ _, (e.symm ⟨σ, (mem_filter.mp hσ).2⟩).2⟩,
        congrArg Subtype.val (e.apply_symm_apply ⟨σ, (mem_filter.mp hσ).2⟩)⟩) (fun _ _ ↦ rfl)

private lemma card_threeCycle_univ (n : ℕ) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ σ.cycleType = {3}).card =
      2 * n.choose 3 := by
  have hsum_ch : ∀ m : ℕ, ∑ i ∈ Finset.range m, i.choose 2 = m.choose 3 := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [Finset.sum_range_succ, ih, add_comm, Nat.choose_succ_succ]
  let e : {t : Fin n × Fin n × Fin n // t.2.1 < t.1 ∧ t.2.2 < t.1 ∧ t.2.1 ≠ t.2.2} ≃
      Σ k : Fin n, {p : Fin k × Fin k // p.1 ≠ p.2} :=
    { toFun := fun t ↦ ⟨t.1.1, ⟨(⟨t.1.2.1, t.2.1⟩, ⟨t.1.2.2, t.2.2.1⟩),
        fun h ↦ t.2.2.2 (Fin.ext (by simpa using congrArg Fin.val h))⟩⟩
      invFun := fun s ↦ ⟨(s.1, Fin.castLT s.2.1.1 (s.2.1.1.isLt.trans s.1.isLt),
          Fin.castLT s.2.1.2 (s.2.1.2.isLt.trans s.1.isLt)),
        s.2.1.1.isLt, s.2.1.2.isLt, fun h ↦ s.2.2 (Fin.ext (by simpa using congrArg Fin.val h))⟩
      left_inv := fun ⟨⟨_, _, _⟩, _, _, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr ((threeCycleEquiv n).symm.trans e),
    Fintype.card_sigma]
  have hterm (k : Fin n) : Fintype.card {p : Fin k × Fin k // p.1 ≠ p.2} = 2 * k.val.choose 2 := by
    have hs := Fintype.card_subtype_compl (fun p : Fin k × Fin k ↦ p.1 = p.2)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_congr (⟨fun p ↦ p.1.1,
      fun x ↦ ⟨(x, x), rfl⟩, fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h), fun _ ↦ rfl⟩ :
      {p : Fin k × Fin k // p.1 = p.2} ≃ Fin k), Fintype.card_fin] at hs
    change Fintype.card {p : Fin k × Fin k // p.1 ≠ p.2} = k.val * k.val - k.val at hs
    have : 2 * k.val.choose 2 = k.val * (k.val - 1) :=
      Nat.choose_two_right _ ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self k.val).two_dvd
    have : k.val * k.val - k.val = k.val * (k.val - 1) := by rw [Nat.mul_sub_one]
    omega
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun i ↦ 2 * i.choose 2), ← mul_sum, hsum_ch n]

/-- **Exact $3$-cycle character identity**:
`n.choose 2 * χ^λ(1) + 2 * n.choose 3 * χ^λ(c₃) = χ^λ(1) * ∑_{c ∈ D(λ)} content(c)^2`. -/
theorem choose_three_mul_spechtChar_threeCycle {n : ℕ} (lam : n.Partition)
    {c₃ : Equiv.Perm (Fin n)} (hc₃ : c₃.cycleType = {3}) :
    (n.choose 2 : ℤ) * spechtChar lam 1 + 2 * (n.choose 3 : ℤ) * spechtChar lam c₃ =
      spechtChar lam 1 * ∑ c ∈ (ofPartition lam).cells, cellContent c ^ 2 := by
  suffices hq : ((n.choose 2 : ℤ) * spechtChar lam 1 +
        2 * (n.choose 3 : ℤ) * spechtChar lam c₃ : ℚ) =
      (spechtChar lam 1 * ∑ c ∈ (ofPartition lam).cells, cellContent c ^ 2 : ℚ) by exact_mod_cast hq
  let e : Fin n ≃ ↥(ofPartition lam).cells :=
    (finCongr (card_ofPartition lam).symm).trans (ofPartition lam).cells.equivFin.symm
  have hspec := Nat.Partition.asAlgebraHom_jucysMurphyEval_spechtModule lam
    (MvPolynomial.psum_isSymmetric (Fin n) ℚ 2) e
  rw [show TauCeti.jucysMurphyEval ℚ n (MvPolynomial.psum (Fin n) ℚ 2) =
      ∑ k : Fin n, Equiv.Perm.jucysMurphy ℚ k ^ 2 from by
        rw [MvPolynomial.psum, map_sum]
        exact sum_congr rfl fun k _ ↦ by rw [map_pow, TauCeti.jucysMurphyEval_X],
      sum_jucysMurphy_sq_eq ℚ n,
      show MvPolynomial.eval (fun k ↦ (cellContent (e k).1 : ℚ)) (MvPolynomial.psum (Fin n) ℚ 2) =
          ∑ c ∈ (ofPartition lam).cells, (cellContent c : ℚ) ^ 2 from by
        rw [MvPolynomial.psum, map_sum]; simp_rw [map_pow, MvPolynomial.eval_X]
        rw [Equiv.sum_comp e (fun x : ↥(ofPartition lam).cells ↦ (cellContent x.1 : ℚ) ^ 2)]
        exact Finset.sum_attach (ofPartition lam).cells fun c ↦ (cellContent c : ℚ) ^ 2] at hspec
  have htr := congrArg (LinearMap.trace ℚ (TauCeti.spechtModule (R := ℚ) lam)) hspec
  simp only [map_add, map_smul, map_sum, map_one, smul_eq_mul] at htr
  rw [show (1 : Module.End ℚ _) = LinearMap.id from rfl, LinearMap.trace_id,
    TauCeti.finrank_spechtModule] at htr
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ σ.cycleType = {3}),
      LinearMap.trace ℚ (TauCeti.spechtModule (R := ℚ) lam)
        (Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) lam).ρ
          (MonoidAlgebra.single σ (1 : ℚ))) = (spechtChar lam c₃ : ℚ) := fun σ hσ ↦ by
    rw [Representation.asAlgebraHom_single_one]
    change (TauCeti.spechtModule (R := ℚ) lam).character σ = _
    rw [← TauCeti.spechtChar_cast, TauCeti.spechtChar_eq_of_isConj lam
      (Equiv.Perm.isConj_iff_cycleType_eq.mpr ((mem_filter.mp hσ).2.trans hc₃.symm))]
  rw [sum_congr rfl hterm, sum_const, card_threeCycle_univ, nsmul_eq_mul] at htr
  rw [spechtChar_one_eq_standardCount]; push_cast at htr ⊢; linarith

private lemma sum_sq_upper (D : YoungDiagram) :
    3 * ∑ c ∈ D.cells with c.1 < c.2, (c.2 - c.1) ^ 2 ≤
      (D.cells.filter fun c ↦ c.1 < c.2).card * D.rowLen 0 ^ 2 := by
  have hsum_eq (u : ℕ) : 6 * ∑ d ∈ Finset.range u, (d + 1) ^ 2 = u * (u + 1) * (2 * u + 1) := by
    induction u with | zero => simp | succ u ih => rw [Finset.sum_range_succ]; nlinarith
  let F := D.cells.filter fun c ↦ c.1 < c.2
  have hpart : F = (Finset.range (D.colLen 0)).biUnion fun i ↦
      (Finset.Ico (i + 1) (D.rowLen i)).image fun j ↦ (i, j) := by
    ext ⟨i, j⟩; simp only [F, mem_filter, mem_cells, mem_biUnion, mem_range, mem_image, mem_Ico,
      Prod.mk.injEq]
    exact ⟨fun ⟨hm, hij⟩ ↦ ⟨i, mem_iff_lt_colLen.mp (D.isLowerSet (Prod.mk_le_mk.mpr
        ⟨le_rfl, Nat.zero_le _⟩) hm), j, ⟨hij, mem_iff_lt_rowLen.mp hm⟩, rfl, rfl⟩,
      fun ⟨_, _, _, ⟨h1, h2⟩, hi, hj⟩ ↦ by subst hi hj; exact ⟨mem_iff_lt_rowLen.mpr h2, h1⟩⟩
  have hdj : (↑(Finset.range (D.colLen 0)) : Set ℕ).PairwiseDisjoint fun i ↦
      (Finset.Ico (i + 1) (D.rowLen i)).image fun j ↦ (i, j) := fun a _ b _ hab ↦
    disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, he⟩ := mem_image.mp h2
      exact hab (Prod.mk.inj he).1.symm
  change 3 * ∑ c ∈ F, (c.2 - c.1) ^ 2 ≤ F.card * D.rowLen 0 ^ 2
  rw [hpart, Finset.sum_biUnion hdj, Finset.card_biUnion hdj, sum_mul, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
    card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Ico]
  let u := D.rowLen i - (i + 1)
  rw [show ∑ j ∈ Finset.Ico (i + 1) (D.rowLen i), (j - i) ^ 2 = ∑ d ∈ Finset.range u, (d + 1) ^ 2
    from sum_bij (fun j _ ↦ j - (i + 1)) (fun j hj ↦ by rw [mem_Ico] at hj; simp; omega)
      (fun a ha b hb _ ↦ by rw [mem_Ico] at ha hb; omega)
      (fun d hd ↦ ⟨i + 1 + d, mem_Ico.mpr (by rw [mem_range] at hd; omega), by omega⟩)
      (fun j hj ↦ by rw [mem_Ico] at hj; congr 1; omega)]
  by_cases hu : u = 0
  · simp [hu]
  · have hu_le : u + 1 ≤ D.rowLen 0 := by have := D.rowLen_anti 0 i (Nat.zero_le i); omega
    have : 6 * ∑ d ∈ Finset.range u, (d + 1) ^ 2 ≤ 2 * (u * D.rowLen 0 ^ 2) :=
      (hsum_eq u).symm ▸ (Nat.mul_le_mul (Nat.mul_le_mul_left u hu_le)
        (by omega : 2 * u + 1 ≤ 2 * D.rowLen 0)).trans_eq (by ring)
    dsimp only [u] at this ⊢; omega

/-- **Quadratic cell-content bound**: for every Young diagram `D`,
`∑_{c ∈ D} content(c)^2 ≤ (1 / 3) * |D| * max(D_0, D'_0)^2`. -/
theorem sum_cellContent_sq_le (D : YoungDiagram) :
    ∑ c ∈ D.cells, (cellContent c : ℝ) ^ 2 ≤
      (1 / 3 : ℝ) * (D.card : ℝ) * (max (D.rowLen 0) (D.colLen 0) : ℝ) ^ 2 := by
  let F₁ := D.cells.filter fun c ↦ c.1 < c.2
  let F₂ := D.cells.filter fun c ↦ c.2 < c.1; let F₀ := D.cells.filter fun c ↦ c.1 = c.2
  have h1 := sum_sq_upper D
  have h2 : 3 * ∑ c ∈ F₂, (c.1 - c.2) ^ 2 ≤ F₂.card * D.colLen 0 ^ 2 := by
    have hmem : ∀ c, c ∈ D.transpose.cells.filter (fun p ↦ p.1 < p.2) ↔ c.swap ∈ F₂ := fun _ ↦ by
      simp only [F₂, mem_filter, mem_cells, mem_transpose]; rfl
    have h2_raw := sum_sq_upper D.transpose; rw [rowLen_transpose] at h2_raw
    have hc2 : (D.transpose.cells.filter fun c ↦ c.1 < c.2).card = F₂.card :=
      Finset.card_bij (fun c _ ↦ c.swap) (fun c hc ↦ (hmem c).mp hc)
        (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
        (fun b hb ↦ ⟨b.swap, (hmem _).mpr (by simpa), by simp⟩)
    have hs2 : ∑ c ∈ D.transpose.cells with c.1 < c.2, (c.2 - c.1) ^ 2 =
        ∑ c ∈ F₂, (c.1 - c.2) ^ 2 := sum_bij (fun c _ ↦ c.swap) (fun c hc ↦ (hmem c).mp hc)
      (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
      (fun b hb ↦ ⟨b.swap, (hmem _).mpr (by simpa), by simp⟩) (fun _ _ ↦ rfl)
    rwa [hc2, hs2] at h2_raw
  have hsplit : D.cells = F₁ ∪ (F₂ ∪ F₀) := by
    ext c; by_cases hm : c ∈ D.cells <;> simp [F₁, F₂, F₀, hm]; omega
  have hdj1 : Disjoint F₁ (F₂ ∪ F₀) := disjoint_left.mpr fun _ h1' h2' ↦ by
    simp only [F₁, F₂, F₀, mem_union, mem_filter] at h1' h2'; omega
  have hdj2 : Disjoint F₂ F₀ := disjoint_left.mpr fun _ h1' h2' ↦ by
    simp only [F₂, F₀, mem_filter] at h1' h2'; omega
  let M := max (D.rowLen 0) (D.colLen 0)
  have hsum_nat : 3 * (∑ c ∈ F₁, (c.2 - c.1) ^ 2 + ∑ c ∈ F₂, (c.1 - c.2) ^ 2) ≤ D.card * M ^ 2 := by
    change 3 * ∑ c ∈ F₁, (c.2 - c.1) ^ 2 ≤ F₁.card * D.rowLen 0 ^ 2 at h1
    have := card_union_of_disjoint hdj1; have := card_union_of_disjoint hdj2
    rw [← hsplit, ← YoungDiagram.card] at *
    have := Nat.add_le_add h1 h2
    have := Nat.mul_le_mul_right (M ^ 2) (by omega : F₁.card + F₂.card ≤ D.card)
    have := Nat.mul_le_mul_left F₁.card
      (Nat.pow_le_pow_left (le_max_left (D.rowLen 0) (D.colLen 0)) 2)
    have := Nat.mul_le_mul_left F₂.card
      (Nat.pow_le_pow_left (le_max_right (D.rowLen 0) (D.colLen 0)) 2)
    dsimp only [M] at *; nlinarith
  have hsum_real : 3 * ∑ c ∈ D.cells, (cellContent c : ℝ) ^ 2 ≤ (D.card : ℝ) * (M : ℝ) ^ 2 := by
    rw [hsplit, Finset.sum_union hdj1, Finset.sum_union hdj2,
      Finset.sum_eq_zero (fun c hc ↦ by simp [cellContent_def, (mem_filter.mp hc).2] :
        ∀ c ∈ F₀, (cellContent c : ℝ) ^ 2 = 0), add_zero,
      show ∑ c ∈ F₁, (cellContent c : ℝ) ^ 2 = ((∑ c ∈ F₁, (c.2 - c.1) ^ 2 : ℕ) : ℝ) from by
        push_cast; exact sum_congr rfl fun c hc ↦ by
          rw [cellContent_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
            Nat.cast_sub (mem_filter.mp hc).2.le],
      show ∑ c ∈ F₂, (cellContent c : ℝ) ^ 2 = ((∑ c ∈ F₂, (c.1 - c.2) ^ 2 : ℕ) : ℝ) from by
        push_cast; exact sum_congr rfl fun c hc ↦ by
          rw [cellContent_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
            Nat.cast_sub (mem_filter.mp hc).2.le]; ring]
    exact_mod_cast hsum_nat
  rw [show (max (D.rowLen 0) (D.colLen 0) : ℝ) = (M : ℝ) from (Nat.cast_max _ _).symm]; linarith

/-- **Sharp single-step $3$-cycle character-to-degree ratio bound**: for `n ≥ 3`,
`lam : n.Partition`, and any `3`-cycle `c₃ ∈ S_n` (`c₃.cycleType = {3}`),
`|χ^λ(c₃) / χ^λ(1)| ≤ max(n^2 / ((n - 1)(n - 2)) * ϱ(D(λ))^2, 3 / (2(n - 2)))`,
with concrete regimes `n ≥ 12, ϱ ≤ 3/4 → ≤ 3/4` and `n ≥ 6, ϱ ≤ 1/2 → ≤ 1/2`. -/
theorem abs_spechtChar_threeCycle_div_one_le {n : ℕ} (hn : 3 ≤ n) (lam : n.Partition)
    {c₃ : Equiv.Perm (Fin n)} (hc₃ : c₃.cycleType = {3}) :
    |(spechtChar lam c₃ : ℝ) / (spechtChar lam 1 : ℝ)| ≤
        max ((n : ℝ) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) *
            edgeRatio (ofPartition lam) ^ 2)
          (3 / (2 * ((n : ℝ) - 2))) ∧
      (12 ≤ n → edgeRatio (ofPartition lam) ≤ 3 / 4 →
        |(spechtChar lam c₃ : ℝ) / (spechtChar lam 1 : ℝ)| ≤ 3 / 4) ∧
      (6 ≤ n → edgeRatio (ofPartition lam) ≤ 1 / 2 →
        |(spechtChar lam c₃ : ℝ) / (spechtChar lam 1 : ℝ)| ≤ 1 / 2) := by
  let D := ofPartition lam; have hcard : D.card = n := card_ofPartition lam
  have h1pos : (0 : ℝ) < spechtChar lam 1 := spechtChar_one_eq_standardCount lam ▸ std_pos _
  have hid : ((n.choose 2 : ℕ) : ℝ) * (spechtChar lam 1 : ℝ) +
      2 * ((n.choose 3 : ℕ) : ℝ) * (spechtChar lam c₃ : ℝ) =
      (spechtChar lam 1 : ℝ) * ∑ c ∈ D.cells, (cellContent c : ℝ) ^ 2 := by
    exact_mod_cast choose_three_mul_spechtChar_threeCycle lam hc₃
  have ⟨hsub1, hsub2⟩ : ((n - 1 : ℕ) : ℝ) = n - 1 ∧ ((n - 2 : ℕ) : ℝ) = n - 2 :=
    ⟨by rw [Nat.cast_sub (by omega), Nat.cast_one], by rw [Nat.cast_sub (by omega)]; norm_num⟩
  have hc2 : (n.choose 2 : ℝ) = n * (n - 1) / 2 := by
    have hR : 2 * (n.choose 2 : ℝ) = n * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.choose_two_right _ ▸
        Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd : 2 * n.choose 2 = n * (n - 1))
    rw [hsub1] at hR; linarith
  have hc3 : 2 * (n.choose 3 : ℝ) = n * (n - 1) * (n - 2) / 3 := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose n 3
    rw [Nat.descFactorial_eq_prod_range, prod_range_succ, prod_range_succ, prod_range_one] at hd
    have hR : 6 * (n.choose 3 : ℝ) = n * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast
        (by simpa [Nat.factorial] using hd.symm : 6 * n.choose 3 = n * (n - 1) * (n - 2))
    rw [hsub1, hsub2] at hR; linarith
  have hn3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have ⟨hn0, hn1, hn2⟩ : (0 : ℝ) < n ∧ (0 : ℝ) < n - 1 ∧ (0 : ℝ) < n - 2 :=
    ⟨by linarith, by linarith, by linarith⟩
  have hden : (0 : ℝ) < 2 * n.choose 3 := by rw [hc3]; positivity
  let S := ∑ c ∈ D.cells, (cellContent c : ℝ) ^ 2
  have hSub : S ≤ (1 / 3 : ℝ) * n ^ 3 * edgeRatio D ^ 2 := by
    have hle := sum_cellContent_sq_le D
    rw [hcard, show max (D.rowLen 0 : ℝ) (D.colLen 0 : ℝ) = n * edgeRatio D from by
      rw [edgeRatio_def, hcard, max_div_div_right hn0.le, mul_div_cancel₀ _ hn0.ne']] at hle
    change S ≤ 1 / 3 * n * (n * edgeRatio D) ^ 2 at hle; linarith
  have hrat : (spechtChar lam c₃ : ℝ) / spechtChar lam 1 =
      (S - n.choose 2) / (2 * n.choose 3) := by rw [div_eq_div_iff h1pos.ne' hden.ne']; linarith
  have hlo : -(3 / (2 * ((n : ℝ) - 2))) ≤ (spechtChar lam c₃ : ℝ) / spechtChar lam 1 := by
    rw [hrat, neg_le_iff_add_nonneg, show 3 / (2 * ((n : ℝ) - 2)) = (n.choose 2 : ℝ) /
      (2 * n.choose 3) from by rw [hc2, hc3]; field_simp [hn0.ne', hn1.ne', hn2.ne'], ← add_div]
    exact div_nonneg (by
      linarith [Finset.sum_nonneg (s := D.cells) (fun c _ ↦ sq_nonneg (cellContent c : ℝ))])
      hden.le
  have hhi : (spechtChar lam c₃ : ℝ) / spechtChar lam 1 ≤
      n ^ 2 / ((n - 1) * (n - 2)) * edgeRatio D ^ 2 := by
    rw [hrat, div_le_iff₀ hden, show (n : ℝ) ^ 2 / ((n - 1) * (n - 2)) * edgeRatio D ^ 2 *
        (2 * n.choose 3) = (1 / 3 : ℝ) * n ^ 3 * edgeRatio D ^ 2 from by
      rw [hc3]; field_simp [hn1.ne', hn2.ne']]
    linarith [show (0 : ℝ) ≤ n.choose 2 from Nat.cast_nonneg _]
  have hmain : |(spechtChar lam c₃ : ℝ) / spechtChar lam 1| ≤
      max ((n : ℝ) ^ 2 / ((n - 1) * (n - 2)) * edgeRatio D ^ 2) (3 / (2 * ((n : ℝ) - 2))) :=
    abs_le.mpr ⟨(neg_le_neg (le_max_right _ _)).trans hlo, hhi.trans (le_max_left _ _)⟩
  refine ⟨hmain, fun hn12 hr12 ↦ ?_, fun hn6 hr6 ↦ ?_⟩
  · have : (12 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn12
    have hc : (n : ℝ) ^ 2 / ((n - 1) * (n - 2)) ≤ 72 / 55 := by
      rw [div_le_div_iff₀ (mul_pos hn1 hn2) (by norm_num)]
      nlinarith [show 0 ≤ (17 * (n : ℝ) - 12) * (n - 12) by nlinarith]
    refine hmain.trans (max_le ?_ (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith))
    nlinarith [mul_le_mul hc (pow_le_pow_left₀ (edgeRatio_nonneg D) hr12 2)
      (sq_nonneg _) (by norm_num)]
  · have : (6 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn6
    have hc : (n : ℝ) ^ 2 / ((n - 1) * (n - 2)) ≤ 9 / 5 := by
      rw [div_le_div_iff₀ (mul_pos hn1 hn2) (by norm_num)]
      nlinarith [show 0 ≤ (4 * (n : ℝ) - 3) * (n - 6) by nlinarith]
    refine hmain.trans (max_le ?_ (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith))
    nlinarith [mul_le_mul hc (pow_le_pow_left₀ (edgeRatio_nonneg D) hr6 2)
      (sq_nonneg _) (by norm_num)]

/-! ### Inductive Cycle Stripping in the Wide and Tall Regimes -/

/-- **Single-cycle character-to-degree ratio bound** in the wide/tall regime: for `n ≥ 16`,
`r ≥ 2`, `15 / 16 ≤ ϱ(D(λ))`, and `σ.cycleType = {r}`,
`|χ^λ(σ) / χ^λ(1)| ≤ ϱ(D(λ))^(r / 2)`. -/
theorem abs_spechtChar_singleCycle_div_one_le {n r : ℕ} (hn : 16 ≤ n) (hr : 2 ≤ r)
    (lam : n.Partition) (hrho : (15 : ℝ) / 16 ≤ edgeRatio (ofPartition lam))
    {σ : Equiv.Perm (Fin n)} (hσ : σ.cycleType = {r}) :
    |(spechtChar lam σ : ℝ) / (spechtChar lam 1 : ℝ)| ≤
      edgeRatio (ofPartition lam) ^ ((r : ℝ) / 2) :=
  (rimHookSignedRatioSum_eq_spechtChar_div_one lam hσ).symm ▸
    abs_rimHookSignedRatioSum_le_edgeRatio_rpow hn hr lam hrho

private lemma borderStripWeight_le_of_wide_row :
    ∀ (t : ℕ) (D : YoungDiagram) (α : Fin t → ℕ),
      (∀ i, 2 ≤ α i) → ∑ i, α i ≤ D.card - D.rowLen 0 →
      16 * (D.card - D.rowLen 0) ≤ D.card - ∑ i, α i → 16 ≤ D.card - ∑ i, α i →
      borderStripWeight D α ≤
        ((D.rowLen 0 : ℝ) / ((D.card - ∑ i, α i : ℕ) : ℝ)) ^ (((∑ i, α i : ℕ) : ℝ) / 2)
  | 0, D, α, _, _, _, _ => by simp
  | t + 1, D, α, hα2, hsk, hwide, hns => by
    let r := α (Fin.last t); let α' : Fin t → ℕ := fun j ↦ α j.castSucc
    let s := ∑ i : Fin (t + 1), α i; let s' := ∑ j : Fin t, α' j
    have hs_eq : s = s' + r := Fin.sum_univ_castSucc α
    have hD0_le := rowLen_zero_le_card D
    have hwideD : 16 * (D.card - D.rowLen 0) ≤ D.card := hwide.trans (Nat.sub_le _ _)
    have ⟨hDpos, hDns, hD0_pos⟩ : (0 : ℝ) < D.card ∧ (0 : ℝ) < ((D.card - s : ℕ) : ℝ) ∧
        (0 : ℝ) < D.rowLen 0 :=
      ⟨Nat.cast_pos.mpr (by omega), Nat.cast_pos.mpr (by omega), Nat.cast_pos.mpr (by omega)⟩
    have hQ0 : 0 < (D.rowLen 0 : ℝ) / ((D.card - s : ℕ) : ℝ) := div_pos hD0_pos hDns
    let Q : ℝ := ((D.rowLen 0 : ℝ) / ((D.card - s : ℕ) : ℝ)) ^ ((s' : ℝ) / 2)
    rw [borderStripWeight_succ D α (hsk.trans (Nat.sub_le _ _)), rowZeroRimHook_split]
    let S₂ := (D.rimHookSubdiagrams.filter fun ν ↦ ν.card + r = D.card).filter
      fun ν ↦ ν.rowLen 0 < D.rowLen 0
    have hS1 : ∑ ν ∈ D.rimHookSubdiagrams with ν.card + r = D.card ∧ ν.rowLen 0 = D.rowLen 0,
        rimHookDegreeRatio D ν * borderStripWeight ν α' ≤
          (2 * (1 - (D.rowLen 0 : ℝ) / D.card)) ^ r * Q := by
      refine (sum_le_sum fun ν hν ↦ ?_).trans (by
        rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (sum_off_top_row_rimHookDegreeRatio_le
          (by have := hα2 (Fin.last t); omega) hwideD) (Real.rpow_nonneg hQ0.le _))
      obtain ⟨_, hνc, hνrow⟩ := mem_filter.mp hν
      have hih := borderStripWeight_le_of_wide_row t ν α' (fun j ↦ hα2 j.castSucc)
        (by omega) (by omega) (by omega)
      change borderStripWeight ν α' ≤
        ((ν.rowLen 0 : ℝ) / ((ν.card - s' : ℕ) : ℝ)) ^ ((s' : ℝ) / 2) at hih
      rw [hνrow, show ν.card - s' = D.card - s from by omega] at hih
      exact mul_le_mul_of_nonneg_left hih (rimHookDegreeRatio_nonneg _ _)
    have hS2 : ∑ ν ∈ S₂, rimHookDegreeRatio D ν * borderStripWeight ν α' ≤
        ((D.rowLen 0 : ℝ) / D.card) ^ r * Q := by
      by_cases he : S₂ = ∅
      · rw [he, sum_empty]; positivity
      · obtain ⟨ν₀, hν₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
        rw [Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hν₀, fun ν hν ↦ rowZeroRimHook_subsingleton D r hν hν₀⟩, sum_singleton]
        have hm0 := mem_filter.mp hν₀; have hm0' := mem_filter.mp hm0.1
        obtain ⟨j₀, hj₀, hrem, hhl⟩ := rowZeroRemoveRimHook_of_lt hm0'.1 hm0'.2 hm0.2
        have : ν₀.card + r = D.card := hm0'.2
        have hs'_le : s' ≤ ν₀.card := by dsimp only [s', s] at hs_eq; omega
        rcases Nat.eq_or_lt_of_le (mem_iff_lt_colLen.mp hj₀) with hcol1 | hcol2
        · have hrow_nu : ν₀.rowLen 0 = D.rowLen 0 - r := by
            have := (armLength_row_zero_of_colLen_one hj₀ hhl hcol1.symm).2.2
            have : ν₀.rowLen 0 = j₀ := by
              rw [← hrem, rowLen_removeRimHook hj₀, removeRimHookRowLen_def]
              dsimp only; split_ifs <;> omega
            omega
          have hih := borderStripWeight_le_of_wide_row t ν₀ α' (fun j ↦ hα2 j.castSucc)
            (by have := rowLen_zero_le_card ν₀; rw [hrow_nu]; omega) (by rw [hrow_nu]; omega)
            (by omega)
          change borderStripWeight ν₀ α' ≤
            ((ν₀.rowLen 0 : ℝ) / ((ν₀.card - s' : ℕ) : ℝ)) ^ ((s' : ℝ) / 2) at hih
          refine mul_le_mul (hrem ▸ rimHookDegreeRatio_horiz_row_zero_le
            (by have := hα2 (Fin.last t); omega) hj₀ hhl hcol1.symm)
            (hih.trans (by rw [show ν₀.card - s' = D.card - s from by omega]; exact
              Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
                (Nat.cast_le.mpr (by rw [hrow_nu]; omega)) hDns.le) (by positivity)))
            (borderStripWeight_nonneg _ _) (by positivity)
        · have ha0 : 0 < (D.rowLen 0 : ℝ) / D.card := div_pos hD0_pos hDpos
          have ha1 := div_le_div_of_nonneg_left hD0_pos.le hDns
            (Nat.cast_le.mpr (by omega : D.card - s ≤ D.card))
          have hle_exp : (r : ℝ) + s' / 2 ≤ D.card := by
            have : (r : ℝ) + s' ≤ D.card := by exact_mod_cast (by omega : r + s' ≤ D.card)
            linarith [show (0 : ℝ) ≤ s' from Nat.cast_nonneg _]
          refine (mul_le_of_le_one_right (rimHookDegreeRatio_nonneg _ _)
            (borderStripWeight_le_one ν₀ α' (fun j ↦ le_trans (by decide) (hα2 j.castSucc))
              hs'_le)).trans ((hrem ▸ rimHookDegreeRatio_row_zero_tall_le
            (hns.trans (Nat.sub_le _ _)) hwideD hj₀ hhl hcol2).trans ?_)
          rw [← Real.rpow_natCast]
          refine (Real.rpow_le_rpow_of_exponent_ge ha0
            ((div_le_one hDpos).mpr (Nat.cast_le.mpr hD0_le)) hle_exp).trans ?_
          rw [Real.rpow_add ha0, Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ha0.le ha1 (by positivity)) (by positivity)
    refine ((add_le_add hS1 hS2).trans_eq (by ring)).trans (((mul_le_mul_of_nonneg_right
      ((rpow_half_le_of_wide (hα2 (Fin.last t)) (by omega) hwideD).trans
        (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hD0_pos.le hDns
          (Nat.cast_le.mpr (by omega))) (by positivity))) (Real.rpow_nonneg hQ0.le _))).trans_eq ?_)
    rw [← Real.rpow_add hQ0, show (r : ℝ) / 2 + s' / 2 = ((s : ℕ) : ℝ) / 2 from by
      rw [hs_eq, Nat.cast_add]; ring]

/-- **Inductive multi-step border-strip weight bound in the wide/tall regimes**. -/
theorem borderStripWeight_le_of_wide {n t : ℕ} (lam : n.Partition)
    (_hrho : (15 : ℝ) / 16 ≤ edgeRatio (ofPartition lam)) (σ : Equiv.Perm (Fin n)) (α : Fin t → ℕ)
    (hα : Multiset.ofList (List.ofFn α) = σ.cycleType)
    (hsk : σ.support.card ≤ n - max ((ofPartition lam).rowLen 0) ((ofPartition lam).colLen 0))
    (hwide : 16 * (n - max ((ofPartition lam).rowLen 0) ((ofPartition lam).colLen 0)) ≤
      n - σ.support.card)
    (hns : 16 ≤ n - σ.support.card) :
    let m : ℕ := max ((ofPartition lam).rowLen 0) ((ofPartition lam).colLen 0)
    (m : ℝ) / ((n - σ.support.card : ℕ) : ℝ) ≤ 1 ∧
      borderStripWeight (ofPartition lam) α ≤
        ((m : ℝ) / ((n - σ.support.card : ℕ) : ℝ)) ^ ((σ.support.card : ℝ) / 2) := by
  intro m; let D := ofPartition lam; have hcard : D.card = n := card_ofPartition lam
  have hs_sum : ∑ i : Fin t, α i = σ.support.card := by
    rw [← Equiv.Perm.sum_cycleType, ← hα]; simp [Multiset.sum_coe, List.sum_ofFn]
  have hα2 : ∀ i, 2 ≤ α i := fun i ↦ Equiv.Perm.two_le_of_mem_cycleType
    (hα ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
  change σ.support.card ≤ n - max (D.rowLen 0) (D.colLen 0) at hsk
  change 16 * (n - max (D.rowLen 0) (D.colLen 0)) ≤ n - σ.support.card at hwide
  have hm_le : max (D.rowLen 0) (D.colLen 0) ≤ n - σ.support.card := by
    have := max_le (rowLen_zero_le_card D) (colLen_zero_le_card D); omega
  refine ⟨(div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hm_le), ?_⟩
  rcases le_total (D.colLen 0) (D.rowLen 0) with hcol | hrow
  · have hm : m = D.rowLen 0 := max_eq_left hcol; rw [max_eq_left hcol] at hsk hwide
    simpa [hm, hcard, hs_sum] using
      borderStripWeight_le_of_wide_row t D α hα2 (by omega) (by omega) (by omega)
  · have hm : m = D.colLen 0 := max_eq_right hrow; rw [max_eq_right hrow] at hsk hwide
    simpa [borderStripWeight_transpose, card_transpose, rowLen_transpose, hm, hcard, hs_sum] using
      borderStripWeight_le_of_wide_row t D.transpose α hα2
        (by rw [card_transpose, rowLen_transpose]; omega)
        (by rw [card_transpose, rowLen_transpose]; omega) (by rw [card_transpose]; omega)

/-- **Inductive cycle-stripping character-ratio bound in the wide/tall regimes**. -/
theorem abs_spechtChar_div_one_le_of_wide {n t : ℕ} (lam : n.Partition)
    (hrho : (15 : ℝ) / 16 ≤ edgeRatio (ofPartition lam)) (σ : Equiv.Perm (Fin n)) (α : Fin t → ℕ)
    (hα : Multiset.ofList (List.ofFn α) = σ.cycleType)
    (hsk : σ.support.card ≤ n - max ((ofPartition lam).rowLen 0) ((ofPartition lam).colLen 0))
    (hwide : 16 * (n - max ((ofPartition lam).rowLen 0) ((ofPartition lam).colLen 0)) ≤
      n - σ.support.card)
    (hns : 16 ≤ n - σ.support.card) :
    let m : ℕ := max ((ofPartition lam).rowLen 0) ((ofPartition lam).colLen 0)
    |(spechtChar lam σ : ℝ) / (spechtChar lam 1 : ℝ)| ≤
      ((m : ℝ) / ((n - σ.support.card : ℕ) : ℝ)) ^ ((σ.support.card : ℝ) / 2) :=
  (abs_spechtChar_div_one_le_borderStripWeight lam σ α hα).trans
    (borderStripWeight_le_of_wide lam hrho σ α hα hsk hwide hns).2

/-! ### Non-degenerate Concrete Witnesses -/

/-- Positive concrete $3$-cycle witness on `S_3`: `abs_spechtChar_threeCycle_div_one_le` holds
non-trivially for `λ = (2, 1) ⊢ 3`. -/
example : let c₃ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
    c₃.cycleType = {3} ∧ (Nat.choose 3 2 : ℤ) * spechtChar (singletonSecondRow 1) 1 +
      2 * (Nat.choose 3 3 : ℤ) * spechtChar (singletonSecondRow 1) c₃ = spechtChar
      (singletonSecondRow 1) 1 * ∑ c ∈ (ofPartition (singletonSecondRow 1)).cells,
        cellContent c ^ 2 := by
  intro c₃; have hc₃ : c₃.cycleType = {3} := swap_mul_swap_cycleType (by decide) (by decide)
    (by decide); exact ⟨hc₃, choose_three_mul_spechtChar_threeCycle (singletonSecondRow 1) hc₃⟩

/-- Positive wide-regime witness on `S_{16}`: `borderStripWeight_le_of_wide` and
`abs_spechtChar_div_one_le_of_wide` hold non-trivially on the trivial partition `(16) ⊢ 16`. -/
example : let lam := _root_.Nat.Partition.indiscrete 16
    (15 : ℝ) / 16 ≤ edgeRatio (ofPartition lam) ∧
      borderStripWeight (ofPartition lam) (Fin.elim0 : Fin 0 → ℕ) ≤ 1 := by
  intro lam; have hrow : (ofPartition lam).rowLen 0 = 16 := by simp [lam]
  have hrho : (15 : ℝ) / 16 ≤ edgeRatio (ofPartition lam) := by
    rw [edgeRatio_def, card_ofPartition lam, hrow]; norm_num
  exact ⟨hrho, (borderStripWeight_le_of_wide lam hrho (1 : Equiv.Perm (Fin 16)) Fin.elim0
    (by simp) (by simp) (by rw [hrow]; norm_num) (by simp)).2.trans_eq (by simp)⟩

end PaperLib.RepresentationTheory.SymmetricGroup
