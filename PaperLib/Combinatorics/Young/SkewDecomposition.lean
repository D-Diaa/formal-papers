module

public import PaperLib.Combinatorics.SymmetricFunction.BoxComplement
public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import PaperLib.Combinatorics.Young.LatticeChain
public import TauCeti.Combinatorics.Young.StandardTableau.Corner
public import TauCeti.Combinatorics.Young.StandardTableau.Skew

import Mathlib.Order.Prod.Lex.Basic

/-!
# Skew Standard Young Tableaux, Box Complementation, and Corner Decompositions

This module develops foundational enumerative bijections and counting formulas for standard skew
Young tableaux `TauCeti.SkewStandardYoungTableau`:

1. **Skew standard tableau counts (`YoungDiagram.skewStandardCount`)**: cardinality
   `Fintype.card (TauCeti.SkewStandardYoungTableau inner outer)` with values at `⊥` and `self`,
   vanishing outside `inner ≤ outer`, transposition invariance, canonical reading-order
   inhabitation `YoungDiagram.rowSuperstandardSkew` (`0 < skewStandardCount ↔ inner ≤ outer`),
   and maximal-label corner recursion `YoungDiagram.skewStandardCount_eq_sum_corners`.
2. **180-degree box complementation (`YoungDiagram.skewBoxComplementEquiv`)**: for
   `inner ≤ outer ≤ YoungDiagram.rectangle m n`, an explicit involutive equivalence
   `SkewStandardYoungTableau inner outer ≃ SkewStandardYoungTableau (outer.boxComplement m n)
   (inner.boxComplement m n)` reversing labels `(outer.card - inner.card - 1) - x`, specializing
   at `outer = rectangle m n` to `SkewStandardYoungTableau inner (rectangle m n) ≃
   StandardYoungTableau (inner.boxComplement m n)` (`YoungDiagram.skewRectangleComplementEquiv`).
3. **Subdiagram corner decompositions for occupancy and order comparisons**: gluing
   `YoungDiagram.glueTableau` and cell-splitting `YoungDiagram.splitAtCellEquiv` yield
   `YoungDiagram.occupantEquiv`, `YoungDiagram.occupantCount`,
   `YoungDiagram.orderComparisonEquiv`, and `YoungDiagram.orderComparisonCount`, expressing cell
   occupancy counts and pairwise label orderings as corner-filtered subdiagram sums.

## Main declarations

* `YoungDiagram.skewStandardCount`, `YoungDiagram.rowSuperstandardSkew`,
  `YoungDiagram.skewStandardCount_pos_iff`, `YoungDiagram.skewCornerFiberEquiv`,
  `YoungDiagram.skewStandardCount_eq_sum_corners`.
* `YoungDiagram.skewBoxComplementEquiv`, `YoungDiagram.skewRectangleComplementEquiv`,
  `YoungDiagram.skewStandardCount_boxComplement`, `YoungDiagram.skewStandardCount_rectangle`.
* `YoungDiagram.glueTableau`, `YoungDiagram.splitAtCellEquiv`, `YoungDiagram.occupantEquiv`,
  `YoungDiagram.occupantCount`, `YoungDiagram.occupantCount_eq_sum`,
  `YoungDiagram.sum_occupantCount_eq_standardCount`, `YoungDiagram.orderComparisonEquiv`,
  `YoungDiagram.orderComparisonEquivOfNe`, `YoungDiagram.orderComparisonCount`,
  `YoungDiagram.orderComparisonCount_eq_sum`, `YoungDiagram.orderComparisonCount_eq_sum_of_ne`.
-/

public section

namespace YoungDiagram

open scoped BigOperators
open TauCeti (StandardYoungTableau SkewStandardYoungTableau standardCount)

/-! ### Skew standard Young tableau counts and basic identities -/

/-- The number of standard Young tableaux of skew shape `outer / inner`. -/
noncomputable def skewStandardCount (inner outer : YoungDiagram) : ℕ :=
  Fintype.card (SkewStandardYoungTableau inner outer)

/-- Explicit cardinality definition of `YoungDiagram.skewStandardCount`. -/
theorem skewStandardCount_def (inner outer : YoungDiagram) :
    inner.skewStandardCount outer = Fintype.card (SkewStandardYoungTableau inner outer) := (rfl)

/-- A trivial skew shape `μ / μ` has a unique standard Young tableau. -/
@[simp, grind =]
theorem skewStandardCount_self (μ : YoungDiagram) : μ.skewStandardCount μ = 1 := by
  rw [skewStandardCount_def, Fintype.card_unique]

/-- Straight shapes `outer / ⊥` recover `TauCeti.standardCount outer`. -/
@[simp, grind =]
theorem skewStandardCount_bot (outer : YoungDiagram) :
    (⊥ : YoungDiagram).skewStandardCount outer = standardCount outer := by
  rw [skewStandardCount_def, TauCeti.standardCount_def]
  exact Fintype.card_congr (SkewStandardYoungTableau.botEquiv outer)

/-- Non-contained diagrams admit no standard skew Young tableaux. -/
theorem skewStandardCount_of_not_le {inner outer : YoungDiagram} (h : ¬ inner ≤ outer) :
    inner.skewStandardCount outer = 0 := by
  have : IsEmpty (SkewStandardYoungTableau inner outer) := ⟨fun T ↦ h T.le⟩
  rw [skewStandardCount_def, Fintype.card_eq_zero]

/-- Transposing both shapes preserves `YoungDiagram.skewStandardCount`. -/
@[simp, grind =]
theorem skewStandardCount_transpose (inner outer : YoungDiagram) :
    inner.transpose.skewStandardCount outer.transpose = inner.skewStandardCount outer := by
  rw [skewStandardCount_def, skewStandardCount_def]
  exact (Fintype.card_congr (SkewStandardYoungTableau.transposeEquiv inner outer)).symm

/-- Canonical reading-order standard skew Young tableau on `outer / inner` when
`inner ≤ outer`, obtained by ordering skew cells lexicographically row by row. -/
noncomputable def rowSuperstandardSkew {inner outer : YoungDiagram} (hle : inner ≤ outer) :
    SkewStandardYoungTableau inner outer :=
  let S : Finset (ℕ ×ₗ ℕ) := (outer.cells \ inner.cells).image toLex
  have hS : S.card = outer.card - inner.card := by
    rw [Finset.card_image_of_injective _ toLex.injective,
      Finset.card_sdiff_of_subset (cells_subset_iff.mpr hle)]
  let e : ↥(outer.cells \ inner.cells) ≃ ↥S :=
    { toFun := fun c ↦ ⟨toLex c.1, Finset.mem_image_of_mem _ c.2⟩
      invFun := fun x ↦ ⟨ofLex x.1, by
        obtain ⟨c, hc, hcx⟩ := Finset.mem_image.mp x.2
        simpa [← hcx] using hc⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let lab := e.trans (S.orderIsoOfFin hS).symm.toEquiv
  have hmono : ∀ {a b : ↥(outer.cells \ inner.cells)}, toLex a.1 < toLex b.1 → lab a < lab b :=
    fun hab ↦ (S.orderIsoOfFin hS).symm.strictMono (Subtype.mk_lt_mk.mpr hab)
  { le := hle
    labeling := lab
    row_strict' := fun _ _ hi hj ↦ hmono (Prod.Lex.lt_iff.mpr (Or.inr ⟨hi, hj⟩))
    col_strict' := fun _ _ hj hi ↦ hmono (Prod.Lex.lt_iff.mpr (Or.inl hi)) }

/-- Every skew shape `outer / inner` with `inner ≤ outer` admits at least one standard skew
Young tableau. -/
theorem nonempty_skewStandardYoungTableau_of_le {inner outer : YoungDiagram}
    (hle : inner ≤ outer) : Nonempty (SkewStandardYoungTableau inner outer) :=
  ⟨rowSuperstandardSkew hle⟩

/-- A skew shape `outer / inner` has at least one standard Young tableau if and only if
`inner ≤ outer`. -/
theorem skewStandardCount_pos_iff {inner outer : YoungDiagram} :
    0 < inner.skewStandardCount outer ↔ inner ≤ outer := by
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hnot
    rw [skewStandardCount_of_not_le hnot] at h
    exact Nat.not_lt_zero 0 h
  · have : Nonempty (SkewStandardYoungTableau inner outer) :=
      nonempty_skewStandardYoungTableau_of_le hle
    rw [skewStandardCount_def]
    exact Fintype.card_pos

/-- Whenever `inner ≤ outer`, `inner.skewStandardCount outer ≠ 0`. -/
theorem skewStandardCount_ne_zero_of_le {inner outer : YoungDiagram} (hle : inner ≤ outer) :
    inner.skewStandardCount outer ≠ 0 :=
  (skewStandardCount_pos_iff.mpr hle).ne'

section SkewCornerDecomposition

private theorem isCorner_maxSkewCell {inner outer : YoungDiagram}
    (hlt : inner.card < outer.card) (T : SkewStandardYoungTableau inner outer) :
    let c := (T.labeling.symm ⟨outer.card - inner.card - 1,
      Nat.sub_lt (Nat.sub_pos_of_lt hlt) Nat.one_pos⟩).1
    outer.IsCorner c ∧ c ∉ inner := by
  set m := outer.card - inner.card - 1
  have hm : m < outer.card - inner.card := Nat.sub_lt (Nat.sub_pos_of_lt hlt) Nat.one_pos
  set c_sub := T.labeling.symm ⟨m, hm⟩
  have hc_mem : c_sub.1 ∈ outer ∧ c_sub.1 ∉ inner := by
    have := Finset.mem_sdiff.mp c_sub.2
    exact ⟨(mem_cells _).mp this.1, fun h ↦ this.2 ((mem_cells _).mpr h)⟩
  have hTc : (T c_sub).val = m := by
    change (T.labeling (T.labeling.symm ⟨m, hm⟩)).val = m
    rw [T.labeling.apply_symm_apply]
  refine ⟨(isCorner_def outer c_sub.1).mpr ⟨hc_mem.1, fun hr ↦ ?_, fun hb ↦ ?_⟩, hc_mem.2⟩
  · have hni : (c_sub.1.1, c_sub.1.2 + 1) ∉ inner := fun hi ↦
      hc_mem.2 (inner.up_left_mem le_rfl (Nat.le_succ _) hi)
    have hmem : (c_sub.1.1, c_sub.1.2 + 1) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hr, fun hi ↦ hni ((mem_cells _).mp hi)⟩
    have hstr := T.row_strict c_sub ⟨_, hmem⟩ rfl (Nat.lt_succ_self _)
    have hlt' := (T ⟨_, hmem⟩).isLt
    change (T c_sub).val < (T ⟨_, hmem⟩).val at hstr; omega
  · have hni : (c_sub.1.1 + 1, c_sub.1.2) ∉ inner := fun hi ↦
      hc_mem.2 (inner.up_left_mem (Nat.le_succ _) le_rfl hi)
    have hmem : (c_sub.1.1 + 1, c_sub.1.2) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hb, fun hi ↦ hni ((mem_cells _).mp hi)⟩
    have hstr := T.col_strict c_sub ⟨_, hmem⟩ rfl (Nat.lt_succ_self _)
    have hlt' := (T ⟨_, hmem⟩).isLt
    change (T c_sub).val < (T ⟨_, hmem⟩).val at hstr; omega

private theorem le_erase_of_le_of_notMem {inner outer : YoungDiagram} {c : ℕ × ℕ}
    (hle : inner ≤ outer) (hc : outer.IsCorner c) (hni : c ∉ inner) : inner ≤ outer.erase c :=
  fun _ hd ↦ hc.mem_erase_iff.mpr ⟨hle hd, fun hdc ↦ hni (hdc ▸ hd)⟩

private theorem card_erase_sub_eq {inner outer : YoungDiagram} {c : ℕ × ℕ}
    (hle : inner ≤ outer) (hc : outer.IsCorner c) (hni : c ∉ inner) :
    (outer.erase c).card - inner.card + 1 = outer.card - inner.card := by
  have h1 : inner.card ≤ (outer.erase c).card :=
    Finset.card_le_card (cells_subset_iff.mpr (le_erase_of_le_of_notMem hle hc hni))
  have h2 := hc.card_erase; omega

/-- Bijection removing the cell with largest label from a standard skew tableau when that label
sits at a corner `c` of `outer` outside `inner`. -/
noncomputable def skewCornerFiberEquiv {inner outer : YoungDiagram} {c : ℕ × ℕ}
    (hc : outer.IsCorner c) (hni : c ∉ inner)
    (hmem : c ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hc.mem, fun h ↦ hni ((mem_cells _).mp h)⟩) :
    { T : SkewStandardYoungTableau inner outer //
        (T ⟨c, hmem⟩).val + 1 = outer.card - inner.card } ≃
      SkewStandardYoungTableau inner (outer.erase c) where
  toFun T :=
    have hle' := le_erase_of_le_of_notMem T.1.le hc hni
    have hcard := card_erase_sub_eq T.1.le hc hni
    let toO (d : ↥((outer.erase c).cells \ inner.cells)) : ↥(outer.cells \ inner.cells) :=
      ⟨d.1, Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr
        (mem_of_mem_erase ((mem_cells _).mp (Finset.mem_sdiff.mp d.2).1)),
        (Finset.mem_sdiff.mp d.2).2⟩⟩
    let f : ↥((outer.erase c).cells \ inner.cells) → Fin ((outer.erase c).card - inner.card) :=
      fun d ↦ ⟨(T.1 (toO d)).val, by
        have hne : d.1 ≠ c := (hc.mem_erase_iff.mp ((mem_cells _).mp (Finset.mem_sdiff.mp d.2).1)).2
        have hneT : T.1 (toO d) ≠ T.1 ⟨c, hmem⟩ := fun h ↦
          hne (congrArg Subtype.val (T.1.labeling.injective h))
        have hlt := (T.1 (toO d)).isLt
        have hT := T.2
        have hv : (T.1 (toO d)).val ≠ (T.1 ⟨c, hmem⟩).val := fun h ↦ hneT (Fin.ext h)
        omega⟩
    have hbij : Function.Bijective f := by
      refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun d e h ↦ ?_, by
        rw [Fintype.card_coe, Fintype.card_fin,
          Finset.card_sdiff_of_subset (cells_subset_iff.mpr hle')]⟩
      have hval := congrArg Fin.val h
      dsimp only [f] at hval
      have heq : toO d = toO e := T.1.labeling.injective (Fin.ext hval)
      exact Subtype.ext (show d.1 = e.1 from
        congrArg (fun x : ↥(outer.cells \ inner.cells) ↦ x.1) heq)
    { le := hle'
      labeling := Equiv.ofBijective f hbij
      row_strict' := fun a b hi hj ↦ T.1.row_strict (toO a) (toO b) hi hj
      col_strict' := fun a b hj hi ↦ T.1.col_strict (toO a) (toO b) hj hi }
  invFun S :=
    have hle : inner ≤ outer := S.le.trans (erase_le outer c)
    have hcard := card_erase_sub_eq hle hc hni
    let toE (d : ↥(outer.cells \ inner.cells)) (hd : d.1 ≠ c) :
        ↥((outer.erase c).cells \ inner.cells) :=
      ⟨d.1, Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr (hc.mem_erase_iff.mpr
        ⟨(mem_cells _).mp (Finset.mem_sdiff.mp d.2).1, hd⟩), (Finset.mem_sdiff.mp d.2).2⟩⟩
    let g : ↥(outer.cells \ inner.cells) → Fin (outer.card - inner.card) := fun d ↦
      if h : d.1 = c then ⟨outer.card - inner.card - 1, by omega⟩
      else ⟨(S (toE d h)).val, by have hlt := (S (toE d h)).isLt; omega⟩
    have hbij : Function.Bijective g := by
      refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun d e h ↦ ?_, by
        rw [Fintype.card_coe, Fintype.card_fin,
          Finset.card_sdiff_of_subset (cells_subset_iff.mpr hle)]⟩
      have hval := congrArg Fin.val h
      by_cases hd : d.1 = c <;> by_cases he : e.1 = c
      · exact Subtype.ext (hd.trans he.symm)
      · simp only [g, dite_eq_left hd, dite_eq_right he] at hval
        have hlt := (S (toE e he)).isLt; omega
      · simp only [g, dite_eq_right hd, dite_eq_left he] at hval
        have hlt := (S (toE d hd)).isLt; omega
      · simp only [g, dite_eq_right hd, dite_eq_right he] at hval
        have heq : toE d hd = toE e he := S.labeling.injective (Fin.ext hval)
        exact Subtype.ext (show d.1 = e.1 from
          congrArg (fun x : ↥((outer.erase c).cells \ inner.cells) ↦ x.1) heq)
    ⟨{ le := hle
       labeling := Equiv.ofBijective g hbij
       row_strict' := fun a b hi hj ↦ by
         change g a < g b
         by_cases hb : b.1 = c
         · have ha : a.1 ≠ c := fun h ↦ by have := congrArg Prod.snd (h.trans hb.symm); omega
           simp only [g, dite_eq_right ha, dite_eq_left hb, Fin.lt_def]
           have hlt := (S (toE a ha)).isLt; omega
         · have ha : a.1 ≠ c := fun h ↦ hc.right_notMem (h ▸ outer.up_left_mem
             (le_of_eq hi) hj ((mem_cells _).mp (Finset.mem_sdiff.mp b.2).1))
           simp only [g, dite_eq_right ha, dite_eq_right hb, Fin.lt_def]
           exact S.row_strict (toE a ha) (toE b hb) hi hj
       col_strict' := fun a b hj hi ↦ by
         change g a < g b
         by_cases hb : b.1 = c
         · have ha : a.1 ≠ c := fun h ↦ by have := congrArg Prod.fst (h.trans hb.symm); omega
           simp only [g, dite_eq_right ha, dite_eq_left hb, Fin.lt_def]
           have hlt := (S (toE a ha)).isLt; omega
         · have ha : a.1 ≠ c := fun h ↦ hc.below_notMem (h ▸ outer.up_left_mem
             hi (le_of_eq hj) ((mem_cells _).mp (Finset.mem_sdiff.mp b.2).1))
           simp only [g, dite_eq_right ha, dite_eq_right hb, Fin.lt_def]
           exact S.col_strict (toE a ha) (toE b hb) hj hi }, by
      change (g ⟨c, hmem⟩).val + 1 = outer.card - inner.card
      simp only [g, dite_eq_left rfl]; omega⟩
  left_inv T := Subtype.ext <| SkewStandardYoungTableau.ext fun d ↦ Fin.ext <| by
    dsimp only [Equiv.coe_fn_mk]
    change Fin.val (if h : d.1 = c then (_ : Fin (outer.card - inner.card)) else _) = (T.1 d).val
    by_cases h : d.1 = c
    · rw [dite_eq_left h]
      have hd : d = ⟨c, hmem⟩ := Subtype.ext h
      rw [hd]; have := T.2; dsimp only; omega
    · rw [dite_eq_right h]; rfl
  right_inv S := SkewStandardYoungTableau.ext fun d ↦ Fin.ext <| by
    dsimp only [Equiv.coe_fn_mk]
    have hne : d.1 ≠ c := (hc.mem_erase_iff.mp ((mem_cells _).mp (Finset.mem_sdiff.mp d.2).1)).2
    change Fin.val (if h : d.1 = c then (_ : Fin (outer.card - inner.card)) else _) = (S d).val
    rw [dite_eq_right hne]

/-- **Corner recursion for skew standard Young tableaux**: whenever `inner ≤ outer` and
`inner.card < outer.card`, `inner.skewStandardCount outer` decomposes over the corners of `outer`
that lie outside `inner`. -/
theorem skewStandardCount_eq_sum_corners {inner outer : YoungDiagram}
    (hlt : inner.card < outer.card) :
    inner.skewStandardCount outer =
      ∑ c ∈ outer.corners.filter (· ∉ inner), inner.skewStandardCount (outer.erase c) := by
  classical
  have hm : outer.card - inner.card - 1 < outer.card - inner.card :=
    Nat.sub_lt (Nat.sub_pos_of_lt hlt) Nat.one_pos
  let maxC (T : SkewStandardYoungTableau inner outer) :
      { c : ℕ × ℕ // c ∈ outer.corners.filter (· ∉ inner) } :=
    ⟨(T.labeling.symm ⟨outer.card - inner.card - 1, hm⟩).1, by
      have hspec := isCorner_maxSkewCell hlt T
      exact Finset.mem_filter.mpr ⟨mem_corners.mpr hspec.1, hspec.2⟩⟩
  rw [skewStandardCount_def, ← Fintype.card_congr (Equiv.sigmaFiberEquiv maxC), Fintype.card_sigma,
    ← Finset.sum_coe_sort (outer.corners.filter (· ∉ inner))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  obtain ⟨hc, hni⟩ := Finset.mem_filter.mp c.2
  replace hc := mem_corners.mp hc
  have hmem : c.1 ∈ outer.cells \ inner.cells :=
    Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hc.mem, fun h ↦ hni ((mem_cells _).mp h)⟩
  have e : { T : SkewStandardYoungTableau inner outer // maxC T = c } ≃
      SkewStandardYoungTableau inner (outer.erase c.1) :=
    (Equiv.subtypeEquivRight fun T ↦ by
      rw [Subtype.ext_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hsub : T.labeling.symm ⟨outer.card - inner.card - 1, hm⟩ = ⟨c.1, hmem⟩ :=
          Subtype.ext h
        have happ : T ⟨c.1, hmem⟩ = ⟨outer.card - inner.card - 1, hm⟩ := by
          change T.labeling ⟨c.1, hmem⟩ = _
          rw [← hsub, T.labeling.apply_symm_apply]
        have hv := congrArg Fin.val happ
        change (T ⟨c.1, hmem⟩).val = outer.card - inner.card - 1 at hv; omega
      · have hval : (⟨outer.card - inner.card - 1, hm⟩ : Fin (outer.card - inner.card)) =
            T.labeling ⟨c.1, hmem⟩ := by
          refine Fin.ext ?_
          change outer.card - inner.card - 1 = (T ⟨c.1, hmem⟩).val
          omega
        exact congrArg (fun x : ↥(outer.cells \ inner.cells) ↦ x.1)
          ((Equiv.symm_apply_eq T.labeling).mpr hval)).trans
      (skewCornerFiberEquiv hc hni hmem)
  exact Fintype.card_congr e

end SkewCornerDecomposition

/-! ### 180-degree box complementation for standard skew tableaux -/

section BoxComplement

private theorem card_sdiff_boxComplement {m n : ℕ} {inner outer : YoungDiagram}
    (hle : inner ≤ outer) (houter : outer ≤ rectangle m n) :
    (inner.boxComplement m n).card - (outer.boxComplement m n).card = outer.card - inner.card := by
  have h1 := card_boxComplement (hle.trans houter)
  have h2 := card_boxComplement houter; omega

private theorem rot_mem_skew_iff {m n : ℕ} {inner outer : YoungDiagram} (c : ℕ × ℕ) :
    c ∈ (inner.boxComplement m n).cells \ (outer.boxComplement m n).cells ↔
      c.1 < m ∧ c.2 < n ∧ (m - 1 - c.1, n - 1 - c.2) ∈ outer.cells \ inner.cells := by
  rw [Finset.mem_sdiff, mem_cells, mem_cells, Finset.mem_sdiff, mem_cells, mem_cells]
  conv_lhs => rw [← Prod.eta c]; simp only [mem_boxComplement]
  tauto

private def rotSkewCells {m n : ℕ} {inner outer : YoungDiagram}
    (houter : outer ≤ rectangle m n) :
    ↥((inner.boxComplement m n).cells \ (outer.boxComplement m n).cells) ≃
      ↥(outer.cells \ inner.cells) where
  toFun c := ⟨(m - 1 - c.1.1, n - 1 - c.1.2), (rot_mem_skew_iff c.1).mp c.2 |>.2.2⟩
  invFun d := ⟨(m - 1 - d.1.1, n - 1 - d.1.2), by
    have hd := mem_rectangle_iff.mp (houter ((mem_cells _).mp (Finset.mem_sdiff.mp d.2).1))
    refine (rot_mem_skew_iff _).mpr ⟨by omega, by omega, ?_⟩
    have h1 : m - 1 - (m - 1 - d.1.1) = d.1.1 := by omega
    have h2 : n - 1 - (n - 1 - d.1.2) = d.1.2 := by omega
    simpa only [h1, h2] using d.2⟩
  left_inv c := Subtype.ext <| by
    have hc := (rot_mem_skew_iff c.1).mp c.2
    dsimp only; exact Prod.ext (by omega) (by omega)
  right_inv d := Subtype.ext <| by
    have hd := mem_rectangle_iff.mp (houter ((mem_cells _).mp (Finset.mem_sdiff.mp d.2).1))
    dsimp only; exact Prod.ext (by omega) (by omega)

private def skewBoxComplementFun {m n : ℕ} {inner outer : YoungDiagram}
    (hle : inner ≤ outer) (houter : outer ≤ rectangle m n)
    (T : SkewStandardYoungTableau inner outer) :
    SkewStandardYoungTableau (outer.boxComplement m n) (inner.boxComplement m n) where
  le := boxComplement_antitone m n hle
  labeling := (rotSkewCells houter).trans (T.labeling.trans (Fin.revPerm.trans
    (finCongr (card_sdiff_boxComplement hle houter).symm)))
  row_strict' a b hi hj := by
    have ha := (rot_mem_skew_iff a.1).mp a.2
    have hb := (rot_mem_skew_iff b.1).mp b.2
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.lt_def, Fin.revPerm_apply,
      Fin.val_rev, SkewStandardYoungTableau.labeling_apply]
    have hlt := T.row_strict (rotSkewCells houter b) (rotSkewCells houter a)
      (by dsimp [rotSkewCells]; omega) (by dsimp [rotSkewCells]; omega)
    have h1 := (T (rotSkewCells houter a)).isLt
    have h2 := (T (rotSkewCells houter b)).isLt
    change (T (rotSkewCells houter b)).val < (T (rotSkewCells houter a)).val at hlt; omega
  col_strict' a b hj hi := by
    have ha := (rot_mem_skew_iff a.1).mp a.2
    have hb := (rot_mem_skew_iff b.1).mp b.2
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.lt_def, Fin.revPerm_apply,
      Fin.val_rev, SkewStandardYoungTableau.labeling_apply]
    have hlt := T.col_strict (rotSkewCells houter b) (rotSkewCells houter a)
      (by dsimp [rotSkewCells]; omega) (by dsimp [rotSkewCells]; omega)
    have h1 := (T (rotSkewCells houter a)).isLt
    have h2 := (T (rotSkewCells houter b)).isLt
    change (T (rotSkewCells houter b)).val < (T (rotSkewCells houter a)).val at hlt; omega

private theorem skewBoxComplementFun_apply_val {m n : ℕ} {inner outer : YoungDiagram}
    (hle : inner ≤ outer) (houter : outer ≤ rectangle m n)
    (T : SkewStandardYoungTableau inner outer)
    (c : ↥((inner.boxComplement m n).cells \ (outer.boxComplement m n).cells)) :
    (skewBoxComplementFun hle houter T c).val =
      (outer.card - inner.card - 1) - (T (rotSkewCells houter c)).val := by
  change ((rotSkewCells houter).trans (T.labeling.trans (Fin.revPerm.trans
    (finCongr (card_sdiff_boxComplement hle houter).symm))) c).val = _
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.revPerm_apply, Fin.val_rev,
    SkewStandardYoungTableau.labeling_apply]
  omega

private def castSkewShapes {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (h₁ : inner₁ = inner₂) (h₂ : outer₁ = outer₂)
    (T : SkewStandardYoungTableau inner₁ outer₁) :
    SkewStandardYoungTableau inner₂ outer₂ := h₁ ▸ h₂ ▸ T

private theorem castSkewShapes_apply_val {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (h₁ : inner₁ = inner₂) (h₂ : outer₁ = outer₂)
    (T : SkewStandardYoungTableau inner₁ outer₁) (c : ↥(outer₂.cells \ inner₂.cells)) :
    (castSkewShapes h₁ h₂ T c).val = (T ⟨c.1, by subst h₁ h₂; exact c.2⟩).val := by
  subst h₁ h₂; rfl

/-- **180-degree box complementation equivalence** for standard skew Young tableaux inside
`rectangle m n`: rotates cells by `(i, j) ↦ (m - 1 - i, n - 1 - j)` and reverses labels
`x ↦ (outer.card - inner.card - 1) - x`. -/
def skewBoxComplementEquiv {m n : ℕ} {inner outer : YoungDiagram}
    (hle : inner ≤ outer) (houter : outer ≤ rectangle m n) :
    SkewStandardYoungTableau inner outer ≃
      SkewStandardYoungTableau (outer.boxComplement m n) (inner.boxComplement m n) where
  toFun := skewBoxComplementFun hle houter
  invFun T := castSkewShapes (boxComplement_boxComplement (hle.trans houter))
    (boxComplement_boxComplement houter)
    (skewBoxComplementFun (boxComplement_antitone m n hle)
      (boxComplement_le_rectangle m n inner) T)
  left_inv T := SkewStandardYoungTableau.ext fun c ↦ Fin.ext <| by
    have hc := mem_rectangle_iff.mp (houter ((mem_cells _).mp (Finset.mem_sdiff.mp c.2).1))
    dsimp only
    rw [castSkewShapes_apply_val, skewBoxComplementFun_apply_val, skewBoxComplementFun_apply_val]
    have hcell : rotSkewCells houter (rotSkewCells (boxComplement_le_rectangle m n inner)
        ⟨c.1, by rw [boxComplement_boxComplement (hle.trans houter),
          boxComplement_boxComplement houter]; exact c.2⟩) = c :=
      Subtype.ext <| Prod.ext (by dsimp [rotSkewCells]; omega) (by dsimp [rotSkewCells]; omega)
    rw [hcell]
    have hlt := (T c).isLt
    have hcard := card_sdiff_boxComplement hle houter
    omega
  right_inv T := SkewStandardYoungTableau.ext fun c ↦ Fin.ext <| by
    have hc := (rot_mem_skew_iff c.1).mp c.2
    dsimp only
    rw [skewBoxComplementFun_apply_val, castSkewShapes_apply_val, skewBoxComplementFun_apply_val]
    have hcell : rotSkewCells (boxComplement_le_rectangle m n inner)
        ⟨(rotSkewCells houter c).1, by
          rw [boxComplement_boxComplement (hle.trans houter), boxComplement_boxComplement houter]
          exact (rotSkewCells houter c).2⟩ = c :=
      Subtype.ext <| Prod.ext (by dsimp [rotSkewCells]; omega) (by dsimp [rotSkewCells]; omega)
    rw [hcell]
    have hlt := (T c).isLt
    have hcard := card_sdiff_boxComplement hle houter
    omega

/-- Evaluation of `YoungDiagram.skewBoxComplementEquiv` on numeric labels. -/
@[simp]
theorem skewBoxComplementEquiv_apply_val {m n : ℕ} {inner outer : YoungDiagram}
    (hle : inner ≤ outer) (houter : outer ≤ rectangle m n)
    (T : SkewStandardYoungTableau inner outer)
    (c : ↥((inner.boxComplement m n).cells \ (outer.boxComplement m n).cells))
    (hc : (m - 1 - c.1.1, n - 1 - c.1.2) ∈ outer.cells \ inner.cells := by
      have h := Finset.mem_sdiff.mp c.2
      rw [mem_cells, mem_cells, ← Prod.eta c.1, mem_boxComplement] at h
      refine Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr ?_, fun hi ↦ h.1.2.2 ((mem_cells _).mp hi)⟩
      by_contra hnot
      exact h.2 (mem_boxComplement.mpr ⟨h.1.1, h.1.2.1, hnot⟩)) :
    (skewBoxComplementEquiv hle houter T c).val =
      (outer.card - inner.card - 1) - (T ⟨(m - 1 - c.1.1, n - 1 - c.1.2), hc⟩).val :=
  skewBoxComplementFun_apply_val hle houter T c

/-- Box complementation preserves `YoungDiagram.skewStandardCount`. -/
theorem skewStandardCount_boxComplement {m n : ℕ} {inner outer : YoungDiagram}
    (hle : inner ≤ outer) (houter : outer ≤ rectangle m n) :
    (outer.boxComplement m n).skewStandardCount (inner.boxComplement m n) =
      inner.skewStandardCount outer := by
  rw [skewStandardCount_def, skewStandardCount_def]
  exact (Fintype.card_congr (skewBoxComplementEquiv hle houter)).symm

/-- For `inner ≤ rectangle m n`, standard skew Young tableaux of shape
`(rectangle m n) / inner` are in explicit label-reversing bijection with standard Young tableaux
of shape `inner.boxComplement m n`. -/
def skewRectangleComplementEquiv {m n : ℕ} {inner : YoungDiagram}
    (h : inner ≤ rectangle m n) :
    SkewStandardYoungTableau inner (rectangle m n) ≃
      StandardYoungTableau (inner.boxComplement m n) :=
  let eCast : SkewStandardYoungTableau ((rectangle m n).boxComplement m n)
      (inner.boxComplement m n) ≃
      SkewStandardYoungTableau ⊥ (inner.boxComplement m n) :=
    { toFun := castSkewShapes (boxComplement_rectangle m n) rfl
      invFun := castSkewShapes (boxComplement_rectangle m n).symm rfl
      left_inv := fun T ↦ SkewStandardYoungTableau.ext fun c ↦ Fin.ext <| by
        rw [castSkewShapes_apply_val, castSkewShapes_apply_val]
      right_inv := fun T ↦ SkewStandardYoungTableau.ext fun c ↦ Fin.ext <| by
        rw [castSkewShapes_apply_val, castSkewShapes_apply_val] }
  (skewBoxComplementEquiv h le_rfl).trans
    (eCast.trans (SkewStandardYoungTableau.botEquiv (inner.boxComplement m n)))

/-- Evaluation of `YoungDiagram.skewRectangleComplementEquiv` on numeric labels. -/
theorem skewRectangleComplementEquiv_apply_val {m n : ℕ} {inner : YoungDiagram}
    (h : inner ≤ rectangle m n) (T : SkewStandardYoungTableau inner (rectangle m n))
    (c : ↥(inner.boxComplement m n).cells)
    (hc : (m - 1 - c.1.1, n - 1 - c.1.2) ∈ (rectangle m n).cells \ inner.cells := by
      have hmem := mem_boxComplement.mp ((mem_cells _).mp c.2)
      exact Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr (mem_rectangle_iff.mpr
        ⟨by omega, by omega⟩), fun hi ↦ hmem.2.2 ((mem_cells _).mp hi)⟩) :
    (skewRectangleComplementEquiv h T c).val =
      ((rectangle m n).card - inner.card - 1) -
        (T ⟨(m - 1 - c.1.1, n - 1 - c.1.2), hc⟩).val := by
  dsimp only [skewRectangleComplementEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [SkewStandardYoungTableau.botEquiv_apply_val, castSkewShapes_apply_val]
  exact skewBoxComplementEquiv_apply_val h le_rfl T _ hc

/-- Enumerative corollary: `skewStandardCount inner (rectangle m n)` equals
`TauCeti.standardCount (inner.boxComplement m n)`. -/
theorem skewStandardCount_rectangle {m n : ℕ} {inner : YoungDiagram}
    (h : inner ≤ rectangle m n) :
    inner.skewStandardCount (rectangle m n) = standardCount (inner.boxComplement m n) := by
  rw [skewStandardCount_def, TauCeti.standardCount_def]
  exact Fintype.card_congr (skewRectangleComplementEquiv h)

end BoxComplement

/-! ### Gluing and subdiagram corner decomposition for occupancy and sorting -/

section CornerDecomposition

private theorem sy_row_strict {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {a b : ↥μ.cells} (hi : a.1.1 = b.1.1) (hj : a.1.2 < b.1.2) : T a < T b := by
  convert T.row_strict hj b.2

private theorem sy_col_strict {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {a b : ↥μ.cells} (hj : a.1.2 = b.1.2) (hi : a.1.1 < b.1.1) : T a < T b := by
  convert T.col_strict hi b.2

/-- Glues a `StandardYoungTableau ν` (labels `< ν.card`) and a `SkewStandardYoungTableau ν μ`
(shifted by `+ ν.card`) into a `StandardYoungTableau μ` when `ν ≤ μ`. -/
noncomputable def glueTableau {ν μ : YoungDiagram} (hle : ν ≤ μ)
    (T₁ : StandardYoungTableau ν) (T₂ : SkewStandardYoungTableau ν μ) :
    StandardYoungTableau μ :=
  let toDiff (d : ↥μ.cells) (h : d.1 ∉ ν) : ↥(μ.cells \ ν.cells) :=
    ⟨d.1, Finset.mem_sdiff.mpr ⟨d.2, fun h' ↦ h ((mem_cells _).mp h')⟩⟩
  let g : ↥μ.cells → Fin μ.card := fun d ↦
    if h : d.1 ∈ ν then
      ⟨(T₁ ⟨d.1, h⟩).val, (T₁ ⟨d.1, h⟩).isLt.trans_le (Finset.card_le_card hle)⟩
    else
      ⟨ν.card + (T₂ (toDiff d h)).val, by
        have hlt := (T₂ (toDiff d h)).isLt
        have hle' : ν.card ≤ μ.card := Finset.card_le_card hle; omega⟩
  have hbij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun d e h ↦ ?_, by simp⟩
    have hval := congrArg Fin.val h
    by_cases hd : d.1 ∈ ν <;> by_cases he : e.1 ∈ ν
    · simp only [g, dite_eq_left hd, dite_eq_left he] at hval
      have hv : T₁ ⟨d.1, hd⟩ = T₁ ⟨e.1, he⟩ := Fin.ext hval
      exact Subtype.ext (show d.1 = e.1 from
        congrArg (fun x : ↥ν.cells ↦ x.1) (T₁.injective hv))
    · simp only [g, dite_eq_left hd, dite_eq_right he] at hval
      have := (T₁ ⟨d.1, hd⟩).isLt; omega
    · simp only [g, dite_eq_right hd, dite_eq_left he] at hval
      have := (T₁ ⟨e.1, he⟩).isLt; omega
    · have hval' : ν.card + (T₂ (toDiff d hd)).val = ν.card + (T₂ (toDiff e he)).val := by
        simpa only [g, dite_eq_right hd, dite_eq_right he] using hval
      have heq : toDiff d hd = toDiff e he :=
        T₂.labeling.injective (Fin.ext (Nat.add_left_cancel hval'))
      exact Subtype.ext (show d.1 = e.1 from
        congrArg (fun x : ↥(μ.cells \ ν.cells) ↦ x.1) heq)
  { toTableau := Equiv.ofBijective g hbij
    row_strict' := fun {i j₁ j₂} hj hcell ↦ by
      have hc₁ : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le hcell
      change g ⟨(i, j₁), hc₁⟩ < g ⟨(i, j₂), hcell⟩
      by_cases h₂ : (i, j₂) ∈ ν
      · have h₁ : (i, j₁) ∈ ν := ν.up_left_mem le_rfl hj.le h₂
        simp only [g, dite_eq_left h₁, dite_eq_left h₂, Fin.lt_def]
        exact T₁.row_strict hj h₂
      · by_cases h₁ : (i, j₁) ∈ ν
        · simp only [g, dite_eq_left h₁, dite_eq_right h₂, Fin.lt_def]
          have := (T₁ ⟨(i, j₁), h₁⟩).isLt; omega
        · simp only [g, dite_eq_right h₁, dite_eq_right h₂, Fin.lt_def]
          have hlt := T₂.row_strict (toDiff ⟨(i, j₁), hc₁⟩ h₁)
            (toDiff ⟨(i, j₂), hcell⟩ h₂) rfl hj
          change _ < _ at hlt; omega
    col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
      have hc₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl hcell
      change g ⟨(i₁, j), hc₁⟩ < g ⟨(i₂, j), hcell⟩
      by_cases h₂ : (i₂, j) ∈ ν
      · have h₁ : (i₁, j) ∈ ν := ν.up_left_mem hi.le le_rfl h₂
        simp only [g, dite_eq_left h₁, dite_eq_left h₂, Fin.lt_def]
        exact T₁.col_strict hi h₂
      · by_cases h₁ : (i₁, j) ∈ ν
        · simp only [g, dite_eq_left h₁, dite_eq_right h₂, Fin.lt_def]
          have := (T₁ ⟨(i₁, j), h₁⟩).isLt; omega
        · simp only [g, dite_eq_right h₁, dite_eq_right h₂, Fin.lt_def]
          have hlt := T₂.col_strict (toDiff ⟨(i₁, j), hc₁⟩ h₁)
            (toDiff ⟨(i₂, j), hcell⟩ h₂) rfl hi
          change _ < _ at hlt; omega }

@[simp]
theorem glueTableau_apply_of_mem {ν μ : YoungDiagram} (hle : ν ≤ μ)
    (T₁ : StandardYoungTableau ν) (T₂ : SkewStandardYoungTableau ν μ)
    {d : ↥μ.cells} (hd : d.1 ∈ ν) :
    (glueTableau hle T₁ T₂ d).val = (T₁ ⟨d.1, hd⟩).val := by
  change Fin.val (if h : d.1 ∈ ν then (_ : Fin μ.card) else _) = _
  rw [dite_eq_left hd]

@[simp]
theorem glueTableau_apply_of_notMem {ν μ : YoungDiagram} (hle : ν ≤ μ)
    (T₁ : StandardYoungTableau ν) (T₂ : SkewStandardYoungTableau ν μ)
    {d : ↥μ.cells} (hd : d.1 ∉ ν) :
    (glueTableau hle T₁ T₂ d).val =
      ν.card + (T₂ ⟨d.1, Finset.mem_sdiff.mpr ⟨d.2, fun h ↦ hd ((mem_cells _).mp h)⟩⟩).val := by
  change Fin.val (if h : d.1 ∈ ν then (_ : Fin μ.card) else _) = _
  rw [dite_eq_right hd]

@[simp]
theorem subdiagramAt_glueTableau_card {ν μ : YoungDiagram} (hle : ν ≤ μ)
    (T₁ : StandardYoungTableau ν) (T₂ : SkewStandardYoungTableau ν μ)
    (hk : ν.card < μ.card + 1 := Nat.lt_succ_of_le (Finset.card_le_card hle)) :
    (glueTableau hle T₁ T₂).subdiagramAt ⟨ν.card, hk⟩ = ν := by
  ext d
  simp only [mem_cells, TauCeti.StandardYoungTableau.mem_subdiagramAt]
  refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hd ↦ ⟨hle hd, ?_⟩⟩
  · by_contra hnot
    rw [glueTableau_apply_of_notMem hle T₁ T₂ hnot] at hlt; omega
  · rw [glueTableau_apply_of_mem hle T₁ T₂ hd]
    exact (T₁ ⟨d, hd⟩).isLt

private noncomputable def restrictSubdiagram {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (k : Fin (μ.card + 1)) : StandardYoungTableau (T.subdiagramAt k) :=
  let toMu (d : ↥(T.subdiagramAt k).cells) : ↥μ.cells :=
    ⟨d.1, (T.subdiagramAt_le k) ((mem_cells _).mp d.2)⟩
  let f : ↥(T.subdiagramAt k).cells → Fin (T.subdiagramAt k).card := fun d ↦
    ⟨(T (toMu d)).val, by
      rw [T.card_subdiagramAt]
      exact ((T.mem_subdiagramAt k d.1).mp ((mem_cells _).mp d.2)).2⟩
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun d e h ↦ ?_, by simp⟩
    have hval := congrArg Fin.val h
    dsimp only [f] at hval
    have heq : toMu d = toMu e := T.injective (Fin.ext hval)
    exact Subtype.ext (show d.1 = e.1 from congrArg (fun x : ↥μ.cells ↦ x.1) heq)
  { toTableau := Equiv.ofBijective f hbij
    row_strict' := fun hi hc ↦ T.row_strict hi (T.subdiagramAt_le k hc)
    col_strict' := fun hj hc ↦ T.col_strict hj (T.subdiagramAt_le k hc) }

private theorem restrictSubdiagram_apply_val {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (k : Fin (μ.card + 1)) (d : ↥(T.subdiagramAt k).cells) :
    (restrictSubdiagram T k d).val = (T ⟨d.1, (T.subdiagramAt_le k) ((mem_cells _).mp d.2)⟩).val :=
  rfl

private noncomputable def skewSubdiagram {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (k : Fin (μ.card + 1)) : SkewStandardYoungTableau (T.subdiagramAt k) μ :=
  let toMu (d : ↥(μ.cells \ (T.subdiagramAt k).cells)) : ↥μ.cells :=
    ⟨d.1, (Finset.mem_sdiff.mp d.2).1⟩
  have hge : ∀ d : ↥(μ.cells \ (T.subdiagramAt k).cells), k.val ≤ (T (toMu d)).val := fun d ↦ by
    by_contra hlt
    exact (Finset.mem_sdiff.mp d.2).2 ((mem_cells _).mpr ((T.mem_subdiagramAt k d.1).mpr
      ⟨(mem_cells _).mp (Finset.mem_sdiff.mp d.2).1, Nat.lt_of_not_le hlt⟩))
  let g : ↥(μ.cells \ (T.subdiagramAt k).cells) → Fin (μ.card - (T.subdiagramAt k).card) :=
    fun d ↦ ⟨(T (toMu d)).val - k.val, by
      rw [T.card_subdiagramAt]
      have hlt := (T (toMu d)).isLt
      have hkd := hge d; omega⟩
  have hbij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun d e h ↦ ?_, by
      rw [Fintype.card_coe, Fintype.card_fin,
        Finset.card_sdiff_of_subset (cells_subset_iff.mpr (T.subdiagramAt_le k))]⟩
    have hv := congrArg Fin.val h
    dsimp only [g] at hv
    have hd := hge d; have he := hge e
    have heq : toMu d = toMu e := T.injective (Fin.ext (by omega))
    exact Subtype.ext (show d.1 = e.1 from congrArg (fun x : ↥μ.cells ↦ x.1) heq)
  { le := T.subdiagramAt_le k
    labeling := Equiv.ofBijective g hbij
    row_strict' := fun a b hi hj ↦ by
      have ha := hge a
      have hlt := sy_row_strict T (a := toMu a) (b := toMu b) hi hj
      change (T (toMu a)).val - k.val < (T (toMu b)).val - k.val
      change (T (toMu a)).val < (T (toMu b)).val at hlt; omega
    col_strict' := fun a b hj hi ↦ by
      have ha := hge a
      have hlt := sy_col_strict T (a := toMu a) (b := toMu b) hj hi
      change (T (toMu a)).val - k.val < (T (toMu b)).val - k.val
      change (T (toMu a)).val < (T (toMu b)).val at hlt; omega }

private theorem isCorner_subdiagramAt_succ {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ)
    (T : StandardYoungTableau μ) :
    (T.subdiagramAt ⟨(T ⟨c, hc⟩).val + 1, Nat.succ_lt_succ (T ⟨c, hc⟩).isLt⟩).IsCorner c := by
  set k : Fin (μ.card + 1) := ⟨(T ⟨c, hc⟩).val + 1, Nat.succ_lt_succ (T ⟨c, hc⟩).isLt⟩
  refine (isCorner_def _ c).mpr ⟨(T.mem_subdiagramAt k c).mpr ⟨hc, Nat.lt_succ_self _⟩,
    fun hr ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨hμ, hlt⟩ := (T.mem_subdiagramAt k _).mp hr
    have := T.row_strict (Nat.lt_succ_self c.2) hμ
    change (T ⟨c, hc⟩).val < (T ⟨(c.1, c.2 + 1), hμ⟩).val at this
    change (T ⟨(c.1, c.2 + 1), hμ⟩).val < (T ⟨c, hc⟩).val + 1 at hlt; omega
  · obtain ⟨hμ, hlt⟩ := (T.mem_subdiagramAt k _).mp hb
    have := T.col_strict (Nat.lt_succ_self c.1) hμ
    change (T ⟨c, hc⟩).val < (T ⟨(c.1 + 1, c.2), hμ⟩).val at this
    change (T ⟨(c.1 + 1, c.2), hμ⟩).val < (T ⟨c, hc⟩).val + 1 at hlt; omega

private theorem sigma_prod_ext {α : Type*} (F G : α → Type*) {x y : α} (h : x = y)
    {f₁ : F x} {f₂ : F y} {g₁ : G x} {g₂ : G y} (hf : f₁ ≍ f₂) (hg : g₁ ≍ g₂) :
    (⟨x, (f₁, g₁)⟩ : Σ a, F a × G a) = ⟨y, (f₂, g₂)⟩ := by
  subst h; cases hf; cases hg; rfl

private theorem sy_heq {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂)
    (T₁ : StandardYoungTableau μ₁) (T₂ : StandardYoungTableau μ₂)
    (hval : ∀ c : ℕ × ℕ, ∀ (hc₁ : c ∈ μ₁.cells) (hc₂ : c ∈ μ₂.cells),
      (T₁ ⟨c, hc₁⟩).val = (T₂ ⟨c, hc₂⟩).val) : T₁ ≍ T₂ := by
  subst h; exact heq_of_eq (StandardYoungTableau.ext fun d ↦ Fin.ext (hval d.1 d.2 d.2))

private theorem skew_heq {ν₁ ν₂ μ : YoungDiagram} (h : ν₁ = ν₂)
    (T₁ : SkewStandardYoungTableau ν₁ μ) (T₂ : SkewStandardYoungTableau ν₂ μ)
    (hval : ∀ c : ℕ × ℕ, ∀ (hc₁ : c ∈ μ.cells \ ν₁.cells) (hc₂ : c ∈ μ.cells \ ν₂.cells),
      (T₁ ⟨c, hc₁⟩).val = (T₂ ⟨c, hc₂⟩).val) :
    T₁ ≍ T₂ := by
  subst h; exact heq_of_eq (SkewStandardYoungTableau.ext fun d ↦ Fin.ext (hval d.1 d.2 d.2))

/-- **Master cell-split equivalence**: fixing a cell `c ∈ μ`, every standard Young tableau `T` of
shape `μ` splits bijectively into the subdiagram `ν ≤ μ` of cells labeled `≤ T c` (for which `c` is
a corner), the restricted standard tableau of shape `ν.erase c`, and the skew tableau of shape
`μ / ν`. -/
noncomputable def splitAtCellEquiv {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    StandardYoungTableau μ ≃
      Σ ν : { ν : YoungDiagram // ν ≤ μ ∧ ν.IsCorner c },
        StandardYoungTableau (ν.1.erase c) × SkewStandardYoungTableau ν.1 μ where
  toFun T :=
    let k : Fin (μ.card + 1) := ⟨(T ⟨c, hc⟩).val + 1, Nat.succ_lt_succ (T ⟨c, hc⟩).isLt⟩
    let hcorn := isCorner_subdiagramAt_succ hc T
    let hmax : (restrictSubdiagram T k ⟨c, hcorn.mem⟩).val + 1 = (T.subdiagramAt k).card := by
      rw [restrictSubdiagram_apply_val, T.card_subdiagramAt]
    ⟨⟨T.subdiagramAt k, T.subdiagramAt_le k, hcorn⟩,
      ⟨StandardYoungTableau.restrict hcorn (restrictSubdiagram T k) hmax, skewSubdiagram T k⟩⟩
  invFun x := glueTableau x.1.2.1 (StandardYoungTableau.extend x.1.2.2 x.2.1) x.2.2
  left_inv T := StandardYoungTableau.ext fun d ↦ Fin.ext <| by
    set k : Fin (μ.card + 1) := ⟨(T ⟨c, hc⟩).val + 1, Nat.succ_lt_succ (T ⟨c, hc⟩).isLt⟩
    have hcorn := isCorner_subdiagramAt_succ hc T
    have hmax : (restrictSubdiagram T k ⟨c, hcorn.mem⟩).val + 1 = (T.subdiagramAt k).card := by
      rw [restrictSubdiagram_apply_val, T.card_subdiagramAt]
    dsimp only
    rw [StandardYoungTableau.extend_restrict hcorn (restrictSubdiagram T k) hmax]
    by_cases hd : d.1 ∈ T.subdiagramAt k
    · rw [glueTableau_apply_of_mem _ _ _ hd]; rfl
    · have hcard := T.card_subdiagramAt k
      have hval : (skewSubdiagram T k ⟨d.1, Finset.mem_sdiff.mpr
          ⟨d.2, fun h ↦ hd ((mem_cells _).mp h)⟩⟩).val = (T d).val - k.val := rfl
      rw [glueTableau_apply_of_notMem _ _ _ hd, hval, hcard]
      have hge : k.val ≤ (T d).val := by
        by_contra hlt
        exact hd ((T.mem_subdiagramAt k d.1).mpr ⟨d.2, Nat.lt_of_not_le hlt⟩)
      omega
  right_inv x := by
    rcases x with ⟨⟨ν, hνμ, hcorn⟩, ⟨T₁, T₂⟩⟩
    set T := glueTableau hνμ (StandardYoungTableau.extend hcorn T₁) T₂
    have hTc : (T ⟨c, hc⟩).val + 1 = ν.card := by
      rw [glueTableau_apply_of_mem hνμ _ _ hcorn.mem]
      exact StandardYoungTableau.extend_apply_self hcorn T₁
    set k : Fin (μ.card + 1) := ⟨(T ⟨c, hc⟩).val + 1, Nat.succ_lt_succ (T ⟨c, hc⟩).isLt⟩
    have hk_eq : k.val = ν.card := hTc
    have hk_fin : k = ⟨ν.card, Nat.lt_succ_of_le (Finset.card_le_card hνμ)⟩ := Fin.ext hk_eq
    have hsub : T.subdiagramAt k = ν := by rw [hk_fin]; exact subdiagramAt_glueTableau_card hνμ _ _
    have hsub_idx : (⟨T.subdiagramAt k, T.subdiagramAt_le k, isCorner_subdiagramAt_succ hc T⟩ :
        { ν : YoungDiagram // ν ≤ μ ∧ ν.IsCorner c }) = ⟨ν, hνμ, hcorn⟩ := Subtype.ext hsub
    refine sigma_prod_ext (fun ν ↦ StandardYoungTableau (ν.1.erase c))
      (fun ν ↦ SkewStandardYoungTableau ν.1 μ) hsub_idx
      (sy_heq (congrArg (·.erase c) hsub) _ _ fun c' hc₁ hc₂ ↦ ?_)
      (skew_heq hsub _ _ fun c' hc₁ hc₂ ↦ ?_)
    · rw [StandardYoungTableau.restrict_apply_val, restrictSubdiagram_apply_val]
      have hcν : c' ∈ ν := mem_of_mem_erase ((mem_cells _).mp hc₂)
      have hne : c' ≠ c := (hcorn.mem_erase_iff.mp ((mem_cells _).mp hc₂)).2
      rw [glueTableau_apply_of_mem hνμ _ _ hcν]
      exact StandardYoungTableau.extend_apply_val_of_ne hcorn T₁ ⟨c', hcν⟩ hne
    · change (skewSubdiagram T k ⟨c', hc₁⟩).val = (T₂ ⟨c', hc₂⟩).val
      have hc_not : c' ∉ ν := fun h ↦ (Finset.mem_sdiff.mp hc₂).2 ((mem_cells _).mpr h)
      change (T ⟨c', _⟩).val - k.val = (T₂ ⟨c', hc₂⟩).val
      rw [glueTableau_apply_of_notMem hνμ _ _ hc_not, hk_eq]; dsimp only; omega

@[simp]
theorem splitAtCellEquiv_apply_fst_card {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ)
    (T : StandardYoungTableau μ) : (splitAtCellEquiv hc T).1.1.card = (T ⟨c, hc⟩).val + 1 :=
  T.card_subdiagramAt _

@[simp]
theorem splitAtCellEquiv_symm_apply_self {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ)
    (ν : { ν : YoungDiagram // ν ≤ μ ∧ ν.IsCorner c })
    (p : StandardYoungTableau (ν.1.erase c) × SkewStandardYoungTableau ν.1 μ) :
    ((splitAtCellEquiv hc).symm ⟨ν, p⟩ ⟨c, hc⟩).val + 1 = ν.1.card := by
  have h := splitAtCellEquiv_apply_fst_card hc ((splitAtCellEquiv hc).symm ⟨ν, p⟩)
  rw [(splitAtCellEquiv hc).apply_symm_apply] at h; exact h.symm

/-- For any cells `c₁, c₂ ∈ μ`, cell `c₂` lies in `(splitAtCellEquiv h₁ T).1.1.erase c₁` if and
only if `T` assigns a strictly smaller label to `c₂` than to `c₁`. -/
theorem mem_erase_iff_lt_of_splitAtCellEquiv {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) (T : StandardYoungTableau μ) :
    c₂ ∈ (splitAtCellEquiv h₁ T).1.1.erase c₁ ↔ T ⟨c₂, h₂⟩ < T ⟨c₁, h₁⟩ := by
  have hcorn := (splitAtCellEquiv h₁ T).1.2.2
  rw [hcorn.mem_erase_iff]
  change (c₂ ∈ T.subdiagramAt _ ∧ c₂ ≠ c₁) ↔ _
  rw [T.mem_subdiagramAt]
  refine ⟨fun ⟨⟨_, hlt⟩, hne⟩ ↦ ?_, fun hlt ↦ ⟨⟨h₂, Nat.lt_succ_of_lt hlt⟩, fun heq ↦ ?_⟩⟩
  · have hle : (T ⟨c₂, h₂⟩).val ≤ (T ⟨c₁, h₁⟩).val := Nat.lt_succ_iff.mp hlt
    have hneT : T ⟨c₂, h₂⟩ ≠ T ⟨c₁, h₁⟩ := fun h ↦ hne (congrArg Subtype.val (T.injective h))
    exact Fin.lt_def.mpr (lt_of_le_of_ne hle (fun h ↦ hneT (Fin.ext h)))
  · subst heq; exact lt_irrefl _ hlt

/-- **Cell-occupancy bijection**: standard Young tableaux of shape `μ` placing label `r` at cell
`c ∈ μ` biject onto pairs `(T₁, T₂)` indexed by subdiagrams `ν ≤ μ` of size `r + 1` having `c` as
a corner. -/
noncomputable def occupantEquiv {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) (r : ℕ) :
    { T : StandardYoungTableau μ // (T ⟨c, hc⟩).val = r } ≃
      Σ ν : { ν : YoungDiagram // ν ≤ μ ∧ ν.card = r + 1 ∧ ν.IsCorner c },
        StandardYoungTableau (ν.1.erase c) × SkewStandardYoungTableau ν.1 μ :=
  let e1 : { T : StandardYoungTableau μ // (T ⟨c, hc⟩).val = r } ≃
      { x : Σ ν : { ν : YoungDiagram // ν ≤ μ ∧ ν.IsCorner c },
        StandardYoungTableau (ν.1.erase c) × SkewStandardYoungTableau ν.1 μ //
        x.1.1.card = r + 1 } :=
    Equiv.subtypeEquiv (splitAtCellEquiv hc) fun T ↦ by
      rw [splitAtCellEquiv_apply_fst_card]; omega
  e1.trans
    { toFun := fun ⟨⟨⟨ν, hle, hcorn⟩, p⟩, hcard⟩ ↦ ⟨⟨ν, hle, hcard, hcorn⟩, p⟩
      invFun := fun ⟨⟨ν, hle, hcard, hcorn⟩, p⟩ ↦ ⟨⟨⟨ν, hle, hcorn⟩, p⟩, hcard⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The number of standard Young tableaux of shape `μ` assigning label `r` to cell `c` (`0` when
`c ∉ μ`). -/
noncomputable def occupantCount (μ : YoungDiagram) (c : ℕ × ℕ) (r : ℕ) : ℕ :=
  if hc : c ∈ μ then Fintype.card { T : StandardYoungTableau μ // (T ⟨c, hc⟩).val = r } else 0

/-- Evaluates `YoungDiagram.occupantCount` at a cell `c ∈ μ`. -/
theorem occupantCount_of_mem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) (r : ℕ) :
    μ.occupantCount c r = Fintype.card { T : StandardYoungTableau μ // (T ⟨c, hc⟩).val = r } :=
  dite_eq_left hc

/-- Outside `μ`, `YoungDiagram.occupantCount` vanishes. -/
theorem occupantCount_of_notMem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) (r : ℕ) :
    μ.occupantCount c r = 0 :=
  dite_eq_right hc

private theorem sum_subdiagram_filter_eq {μ : YoungDiagram} (P : YoungDiagram → Prop)
    [DecidablePred P] (c : ℕ × ℕ)
    [Fintype { ν : YoungDiagram // ν ≤ μ ∧ P ν }] :
    ∑ ν : { ν : YoungDiagram // ν ≤ μ ∧ P ν },
        Fintype.card (StandardYoungTableau (ν.1.erase c) × SkewStandardYoungTableau ν.1 μ) =
      ∑ ν ∈ μ.subdiagrams.filter P, standardCount (ν.erase c) * ν.skewStandardCount μ := by
  rw [← Finset.sum_coe_sort (μ.subdiagrams.filter P)]
  refine Fintype.sum_equiv
    { toFun := fun ν ↦ ⟨ν.1, Finset.mem_filter.mpr ⟨mem_subdiagrams.mpr ν.2.1, ν.2.2⟩⟩
      invFun := fun ν ↦ ⟨ν.1, mem_subdiagrams.mp (Finset.mem_filter.mp ν.2).1,
        (Finset.mem_filter.mp ν.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun ν ↦ ?_
  rw [Fintype.card_prod, TauCeti.standardCount_def, skewStandardCount_def]; rfl

/-- **Subdiagram corner-decomposition sum formula for `YoungDiagram.occupantCount`**. -/
theorem occupantCount_eq_sum (μ : YoungDiagram) (c : ℕ × ℕ) (r : ℕ) :
    μ.occupantCount c r =
      ∑ ν ∈ μ.subdiagrams.filter (fun ν ↦ ν.card = r + 1 ∧ ν.IsCorner c),
        standardCount (ν.erase c) * ν.skewStandardCount μ := by
  classical
  by_cases hc : c ∈ μ
  · let _inst : Fintype { ν : YoungDiagram // ν ≤ μ ∧ ν.card = r + 1 ∧ ν.IsCorner c } :=
      @Fintype.ofFinite _ (Finite.of_injective
        (fun ν : { ν : YoungDiagram // ν ≤ μ ∧ ν.card = r + 1 ∧ ν.IsCorner c } ↦
          (⟨ν.1, ν.2.1⟩ : { ν // ν ≤ μ }))
        (fun _ _ h ↦ Subtype.ext (congrArg (fun z : { ν // ν ≤ μ } ↦ z.1) h)))
    rw [occupantCount_of_mem hc, Fintype.card_congr (occupantEquiv hc r), Fintype.card_sigma]
    exact sum_subdiagram_filter_eq (fun ν ↦ ν.card = r + 1 ∧ ν.IsCorner c) c
  · rw [occupantCount_of_notMem hc]
    refine (Finset.sum_eq_zero fun ν hν ↦ ?_).symm
    obtain ⟨hsub, -, hcorn⟩ := Finset.mem_filter.mp hν
    exact False.elim (hc (mem_subdiagrams.mp hsub hcorn.mem))

/-- Summing `μ.occupantCount c r` over all labels `r < μ.card` recovers `standardCount μ`. -/
theorem sum_occupantCount_eq_standardCount {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    ∑ r ∈ Finset.range μ.card, μ.occupantCount c r = standardCount μ := by
  classical
  have key : ∀ r : Fin μ.card, μ.occupantCount c r.val =
      Fintype.card { T : StandardYoungTableau μ // T ⟨c, hc⟩ = r } := fun r ↦ by
    rw [occupantCount_of_mem hc]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun T ↦ Fin.ext_iff.symm)
  rw [← Fin.sum_univ_eq_sum_range (fun r ↦ μ.occupantCount c r) μ.card]
  simp_rw [key, ← Fintype.card_sigma, TauCeti.standardCount_def]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun T : StandardYoungTableau μ ↦ T ⟨c, hc⟩)

/-- **Order-comparison bijection**: standard Young tableaux of shape `μ` with `T c₂ < T c₁`
biject onto pairs `(T₁, T₂)` indexed by subdiagrams `ν ≤ μ` having `c₁` as a corner and
containing `c₂ ∈ ν.erase c₁`. -/
noncomputable def orderComparisonEquiv {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) :
    { T : StandardYoungTableau μ // T ⟨c₂, h₂⟩ < T ⟨c₁, h₁⟩ } ≃
      Σ ν : { ν : YoungDiagram // ν ≤ μ ∧ ν.IsCorner c₁ ∧ c₂ ∈ ν.erase c₁ },
        StandardYoungTableau (ν.1.erase c₁) × SkewStandardYoungTableau ν.1 μ :=
  let e1 : { T : StandardYoungTableau μ // T ⟨c₂, h₂⟩ < T ⟨c₁, h₁⟩ } ≃
      { x : Σ ν : { ν : YoungDiagram // ν ≤ μ ∧ ν.IsCorner c₁ },
        StandardYoungTableau (ν.1.erase c₁) × SkewStandardYoungTableau ν.1 μ //
        c₂ ∈ x.1.1.erase c₁ } :=
    Equiv.subtypeEquiv (splitAtCellEquiv h₁) fun T ↦
      (mem_erase_iff_lt_of_splitAtCellEquiv h₁ h₂ T).symm
  e1.trans
    { toFun := fun ⟨⟨⟨ν, hle, hcorn⟩, p⟩, hc2⟩ ↦ ⟨⟨ν, hle, hcorn, hc2⟩, p⟩
      invFun := fun ⟨⟨ν, hle, hcorn, hc2⟩, p⟩ ↦ ⟨⟨⟨ν, hle, hcorn⟩, p⟩, hc2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Variant of `YoungDiagram.orderComparisonEquiv` for distinct cells `c₂ ≠ c₁`, where
`c₂ ∈ ν.erase c₁` simplifies to `c₂ ∈ ν`. -/
noncomputable def orderComparisonEquivOfNe {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ μ) (h₂ : c₂ ∈ μ) (hne : c₂ ≠ c₁) :
    { T : StandardYoungTableau μ // T ⟨c₂, h₂⟩ < T ⟨c₁, h₁⟩ } ≃
      Σ ν : { ν : YoungDiagram // ν ≤ μ ∧ ν.IsCorner c₁ ∧ c₂ ∈ ν },
        StandardYoungTableau (ν.1.erase c₁) × SkewStandardYoungTableau ν.1 μ :=
  (orderComparisonEquiv h₁ h₂).trans
    { toFun := fun ⟨⟨ν, hle, hcorn, hc2⟩, p⟩ ↦
        ⟨⟨ν, hle, hcorn, (hcorn.mem_erase_iff.mp hc2).1⟩, p⟩
      invFun := fun ⟨⟨ν, hle, hcorn, hc2⟩, p⟩ ↦
        ⟨⟨ν, hle, hcorn, hcorn.mem_erase_iff.mpr ⟨hc2, hne⟩⟩, p⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The number of standard Young tableaux of shape `μ` with `T c₂ < T c₁` (`0` if either cell lies
outside `μ`). -/
noncomputable def orderComparisonCount (μ : YoungDiagram) (c₂ c₁ : ℕ × ℕ) : ℕ :=
  if h₂ : c₂ ∈ μ then
    if h₁ : c₁ ∈ μ then Fintype.card { T : StandardYoungTableau μ // T ⟨c₂, h₂⟩ < T ⟨c₁, h₁⟩ }
    else 0
  else 0

/-- **Subdiagram corner-decomposition sum formula for `YoungDiagram.orderComparisonCount`**. -/
theorem orderComparisonCount_eq_sum (μ : YoungDiagram) (c₂ c₁ : ℕ × ℕ) :
    μ.orderComparisonCount c₂ c₁ =
      ∑ ν ∈ μ.subdiagrams.filter (fun ν ↦ ν.IsCorner c₁ ∧ c₂ ∈ ν.erase c₁),
        standardCount (ν.erase c₁) * ν.skewStandardCount μ := by
  classical
  by_cases h₂ : c₂ ∈ μ
  · by_cases h₁ : c₁ ∈ μ
    · let _inst : Fintype { ν : YoungDiagram // ν ≤ μ ∧ ν.IsCorner c₁ ∧ c₂ ∈ ν.erase c₁ } :=
        @Fintype.ofFinite _ (Finite.of_injective
          (fun ν : { ν : YoungDiagram // ν ≤ μ ∧ ν.IsCorner c₁ ∧ c₂ ∈ ν.erase c₁ } ↦
            (⟨ν.1, ν.2.1⟩ : { ν // ν ≤ μ }))
          (fun _ _ h ↦ Subtype.ext (congrArg (fun z : { ν // ν ≤ μ } ↦ z.1) h)))
      rw [orderComparisonCount, dite_eq_left h₂, dite_eq_left h₁,
        Fintype.card_congr (orderComparisonEquiv h₁ h₂), Fintype.card_sigma]
      exact sum_subdiagram_filter_eq (fun ν ↦ ν.IsCorner c₁ ∧ c₂ ∈ ν.erase c₁) c₁
    · rw [orderComparisonCount, dite_eq_left h₂, dite_eq_right h₁]
      refine (Finset.sum_eq_zero fun ν hν ↦ ?_).symm
      exact False.elim (h₁ (mem_subdiagrams.mp (Finset.mem_filter.mp hν).1
        (Finset.mem_filter.mp hν).2.1.mem))
  · rw [orderComparisonCount, dite_eq_right h₂]
    refine (Finset.sum_eq_zero fun ν hν ↦ ?_).symm
    exact False.elim (h₂ (mem_subdiagrams.mp (Finset.mem_filter.mp hν).1
      (mem_of_mem_erase (Finset.mem_filter.mp hν).2.2)))

/-- Variant of `YoungDiagram.orderComparisonCount_eq_sum` for distinct cells `c₂ ≠ c₁`. -/
theorem orderComparisonCount_eq_sum_of_ne (μ : YoungDiagram) {c₂ c₁ : ℕ × ℕ} (hne : c₂ ≠ c₁) :
    μ.orderComparisonCount c₂ c₁ =
      ∑ ν ∈ μ.subdiagrams.filter (fun ν ↦ ν.IsCorner c₁ ∧ c₂ ∈ ν),
        standardCount (ν.erase c₁) * ν.skewStandardCount μ := by
  rw [orderComparisonCount_eq_sum]
  congr 1; ext ν
  simp only [Finset.mem_filter, and_congr_right_iff]
  exact fun _ hc ↦ hc.mem_erase_iff.trans (and_iff_left hne)

end CornerDecomposition

/-! ### Concrete witnesses -/

section Witnesses

/-- Rectangle box-complementation witness: `(2 × 2) / (1)` has count `f^(2, 1) = 2`. -/
theorem skewStandardCount_one_rect_two_two :
    (ofRowLens [1] (by decide)).skewStandardCount (rectangle 2 2) =
      standardCount (ofRowLens [2, 1] (by decide)) := by
  have hle : ofRowLens [1] (by decide) ≤ rectangle 2 2 := by
    intro ⟨i, j⟩ hc; rw [mem_ofRowLens] at hc; rw [mem_rectangle_iff]
    rcases i with _ | i <;> rcases j with _ | j <;> simp_all
  rw [skewStandardCount_rectangle hle]
  congr 1
  ext ⟨i, j⟩
  simp only [mem_cells, mem_boxComplement, mem_ofRowLens]
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp

/-- Concrete occupancy witness on `μ = (2, 1)`: every standard tableau assigns `0` to `(0, 0)`, so
`μ.occupantCount (0, 0) 0 = standardCount μ`. -/
theorem occupantCount_twoOne_witness :
    (ofRowLens [2, 1] (by decide)).occupantCount (0, 0) 0 =
      standardCount (ofRowLens [2, 1] (by decide)) := by
  set μ := ofRowLens [2, 1] (by decide)
  have h00 : (0, 0) ∈ μ := by rw [mem_ofRowLens]; decide
  rw [occupantCount_of_mem h00, TauCeti.standardCount_def]
  refine Fintype.card_congr
    { toFun := Subtype.val
      invFun := fun T ↦ ⟨T, by
        by_contra hne
        have hpos : 0 < (T ⟨(0, 0), h00⟩).val := Nat.pos_of_ne_zero hne
        set hcard : 0 < μ.card := by rw [← mem_cells] at h00; exact Finset.card_pos.mpr ⟨_, h00⟩
        set c := T.toTableau.symm ⟨0, hcard⟩
        have hc0 : (T c).val = 0 := congrArg Fin.val (T.toTableau.apply_symm_apply _)
        have hle : (T ⟨(0, 0), h00⟩).val ≤ (T c).val := by
          rcases Nat.eq_zero_or_pos c.1.1 with hi | hi <;>
            rcases Nat.eq_zero_or_pos c.1.2 with hj | hj
          · have : c = ⟨(0, 0), h00⟩ := Subtype.ext (Prod.ext hi hj); rw [this]
          · have h1 : T ⟨(0, 0), h00⟩ < T ⟨(0, c.1.2), hi ▸ c.2⟩ := T.row_strict hj (hi ▸ c.2)
            have : (⟨(0, c.1.2), hi ▸ c.2⟩ : ↥μ.cells) = c := Subtype.ext (Prod.ext hi.symm rfl)
            rw [this] at h1; exact h1.le
          · have h1 : T ⟨(0, 0), h00⟩ < T ⟨(c.1.1, 0), hj ▸ c.2⟩ := T.col_strict hi (hj ▸ c.2)
            have : (⟨(c.1.1, 0), hj ▸ c.2⟩ : ↥μ.cells) = c := Subtype.ext (Prod.ext rfl hj.symm)
            rw [this] at h1; exact h1.le
          · have hmid : (0, c.1.2) ∈ μ := μ.up_left_mem (Nat.zero_le _) le_rfl c.2
            have h1 : T ⟨(0, 0), h00⟩ < T ⟨(0, c.1.2), hmid⟩ := T.row_strict hj hmid
            have h2 : T ⟨(0, c.1.2), hmid⟩ < T c :=
              sy_col_strict T (a := ⟨(0, c.1.2), hmid⟩) (b := c) rfl hi
            exact (h1.trans h2).le
        omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Concrete order-comparison witness on `μ = (2, 1)`: `(0, 0)` always precedes `(1, 0)`, so
`μ.orderComparisonCount (0, 0) (1, 0) = standardCount μ`. -/
theorem orderComparisonCount_twoOne_witness :
    (ofRowLens [2, 1] (by decide)).orderComparisonCount (0, 0) (1, 0) =
      standardCount (ofRowLens [2, 1] (by decide)) := by
  set μ := ofRowLens [2, 1] (by decide)
  have h00 : (0, 0) ∈ μ := by rw [mem_ofRowLens]; decide
  have h10 : (1, 0) ∈ μ := by rw [mem_ofRowLens]; decide
  rw [orderComparisonCount, dite_eq_left h00, dite_eq_left h10, TauCeti.standardCount_def]
  exact Fintype.card_congr
    { toFun := Subtype.val
      invFun := fun T ↦ ⟨T, T.col_strict (Nat.zero_lt_one) h10⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end Witnesses

end YoungDiagram
