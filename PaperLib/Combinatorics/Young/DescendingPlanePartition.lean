module

public import PaperLib.Combinatorics.Young.ShiftedPlanePartition

/-!
# Descending Plane Partitions, Class-`2` Bijections, and Set-Valued Shifted Plane Partitions

Descending plane partitions (`DescendingPlanePartition`, `BoundedDPP`), their canonical bijection
with class-`2` column-strict shifted plane partitions (`equivClassTwoCSSPP`,
`equivBoundedClassTwoCSSPP`), row-wise partition conjugation between class-`(-2)` and class-`2`
CSSPPs (`rowConjugate`, `equivClassMinusTwoClassTwo`, `equivRowConjugate`, `equivClassTwoOfGeOne`),
and set-valued row-strict shifted plane partitions (`SetValuedRSSPP`, `BoundedSetValuedRSSPP`)
following Fischer–Konvalinka.

## Main declarations

- `DescendingPlanePartition`, `BoundedDPP`, `BoundedDPP.card_boundedDPP_three`: descending plane
  partitions, bounded `Fintype` enumeration, and concrete evaluation `Fintype.card (BoundedDPP 3) =
  7`.
- `DescendingPlanePartition.equivClassTwoCSSPP`, `BoundedDPP.equivBoundedClassTwoCSSPP`: canonical
  bijection between DPPs (resp. DPPs with parts `≤ n`) and class-`2` CSSPPs (resp. class-`2` CSSPPs
  with parts `≤ n + 1`).
- `ColumnStrictShiftedPP.rowConjugate`, `ColumnStrictShiftedPP.equivClassMinusTwoClassTwo`,
  `BoundedClassCSSPP.equivRowConjugate`, `BoundedClassCSSPP.equivClassTwoOfGeOne`: row-wise
  partition conjugation involution swapping class `k` and class `-k`.
- `SetValuedRSSPP`, `BoundedSetValuedRSSPP`: set-valued row-strict shifted plane partitions, cell
  maxima `SetValuedRSSPP.cellMax`, principal projection `SetValuedRSSPP.toRSSPP`, and bounded
  `Fintype` table equivalence `BoundedSetValuedRSSPP.equivSetTable`.
-/

public section

/-! ### Descending plane partitions and bounded enumeration -/

/-- A **descending plane partition** (`DescendingPlanePartition`, or DPP) is a column-strict
shifted plane partition in which the first entry of each non-empty row strictly exceeds its row
length and does not exceed the length of the preceding row. -/
@[ext]
structure DescendingPlanePartition extends ColumnStrictShiftedPP where
  /-- First entry of each non-empty row strictly exceeds its row length, and for `i + 1 < numRows`,
  does not exceed the length of row `i`. -/
  isDescendingPP : toColumnStrictShiftedPP.IsDescendingPP

namespace DescendingPlanePartition

/-- Two DPPs are equal iff their underlying `ColumnStrictShiftedPP`s are equal. -/
theorem ext_toCSSPP {D₁ D₂ : DescendingPlanePartition}
    (h : D₁.toColumnStrictShiftedPP = D₂.toColumnStrictShiftedPP) : D₁ = D₂ := by
  cases D₁; cases D₂; congr

/-- Empty descending plane partition. -/
def empty : DescendingPlanePartition :=
  ⟨ColumnStrictShiftedPP.empty, ColumnStrictShiftedPP.isDescendingPP_empty⟩

/-- `DescendingPlanePartition` is inhabited by `empty`. -/
instance instInhabited : Inhabited DescendingPlanePartition := ⟨empty⟩

/-- `DescendingPlanePartition` is nontrivial (`empty` vs single cell `[2]`). -/
instance instNontrivial : Nontrivial DescendingPlanePartition :=
  ⟨⟨empty, ⟨ColumnStrictShiftedPP.singleEntry 1,
      ColumnStrictShiftedPP.isDescendingPP_singleEntry_succ 0⟩,
    fun h ↦ by
      have hc := congrArg (fun D ↦ D.toColumnStrictShiftedPP.firstPart 0) h
      simp only [empty, ColumnStrictShiftedPP.empty_firstPart,
        ColumnStrictShiftedPP.singleEntry_firstPart_zero] at hc
      omega⟩⟩

end DescendingPlanePartition

/-- Descending plane partitions with all entries bounded by `n` (`DPP_n`). -/
abbrev BoundedDPP (n : ℕ) : Type :=
  {D : DescendingPlanePartition // D.toColumnStrictShiftedPP.IsBounded n}

namespace BoundedDPP

/-- Embedding of `BoundedDPP n` into `BoundedCSSPP (n - 1) n`. -/
def equivBoundedCSSPPSub (n : ℕ) :
    BoundedDPP n ≃ {Q : BoundedCSSPP (n - 1) n // Q.1.IsDescendingPP} where
  toFun D := ⟨⟨D.1.1, D.1.1.rowLen_zero_le_pred_of_isDescendingPP_of_isBounded D.1.2 D.2, D.2⟩,
    D.1.2⟩
  invFun Q := ⟨⟨Q.1.1, Q.2⟩, Q.1.2.2⟩
  left_inv D := by rcases D with ⟨⟨_, _⟩, _⟩; rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Decidable equality on `BoundedDPP n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (BoundedDPP n) :=
  Equiv.decidableEq (equivBoundedCSSPPSub n)

/-- Finite-type instance on `BoundedDPP n`. -/
instance instFintype (n : ℕ) : Fintype (BoundedDPP n) :=
  Fintype.ofEquiv _ (equivBoundedCSSPPSub n).symm

/-- Auxiliary `2 × 2` table constructor for upper-triangular triples `(a, b, c)`. -/
def mkTripleGrid (t : Fin 4 × Fin 4 × Fin 4) : Fin 2 → Fin 2 → Fin 4
  | ⟨0, _⟩, ⟨0, _⟩ => t.1
  | ⟨0, _⟩, ⟨1, _⟩ => t.2.1
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => t.2.2

/-- Equivalence between `BoundedCSSPP 2 3` and valid upper-triangular triples
`(a, b, c) : Fin 4 × Fin 4 × Fin 4` representing entries `(0, 0)`, `(0, 1)`, and `(1, 1)`. -/
def equivTripleTwoThree :
    BoundedCSSPP 2 3 ≃
      {t : Fin 4 × Fin 4 × Fin 4 //
        (0 < t.2.1.val → t.2.1.val ≤ t.1.val ∧ 0 < t.1.val) ∧
        (0 < t.2.2.val → t.2.2.val < t.2.1.val)} :=
  (BoundedCSSPP.equivTable 2 3).trans
    { toFun := fun g ↦
        have hg := BoundedCSSPP.isCSSPPTable_iff.mp g.2
        ⟨(g.1 0 0, g.1 0 1, g.1 1 1),
          ⟨fun hb ↦ hg.2.1 0 0 1 le_rfl Nat.one_pos hb,
           fun hc ↦ hg.2.2 0 1 1 Nat.one_pos (Nat.zero_le 1) hc⟩⟩
      invFun := fun t ↦
        ⟨mkTripleGrid t.1,
         BoundedCSSPP.isCSSPPTable_iff.mpr
           ⟨fun i j hji ↦ by
              fin_cases i <;> fin_cases j <;> dsimp [mkTripleGrid] at hji ⊢ <;> omega,
            fun i j₁ j₂ hij₁ hj₁₂ hpos ↦ by
              have h1 := t.2.1
              fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
                dsimp [mkTripleGrid] at hij₁ hj₁₂ hpos ⊢ <;> omega,
            fun i₁ i₂ j hi₁₂ hij hpos ↦ by
              have h2 := t.2.2
              fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;>
                dsimp [mkTripleGrid] at hi₁₂ hij hpos ⊢ <;> omega⟩⟩
      left_inv := fun g ↦ Subtype.ext <| funext fun i ↦ funext fun j ↦ by
        have hg := BoundedCSSPP.isCSSPPTable_iff.mp g.2
        fin_cases i <;> fin_cases j
        · rfl
        · rfl
        · exact Fin.ext (hg.1 1 0 Nat.one_pos).symm
        · rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

@[simp] theorem equivTripleTwoThree_apply (Q : BoundedCSSPP 2 3) :
    (equivTripleTwoThree Q).1 =
      (⟨Q.1.entry 0 0, Nat.lt_succ_of_le (ColumnStrictShiftedPP.isBounded_iff.mp Q.2.2 0 0)⟩,
       ⟨Q.1.entry 0 1, Nat.lt_succ_of_le (ColumnStrictShiftedPP.isBounded_iff.mp Q.2.2 0 1)⟩,
       ⟨Q.1.entry 1 1, Nat.lt_succ_of_le (ColumnStrictShiftedPP.isBounded_iff.mp Q.2.2 1 1)⟩) :=
  Prod.ext (Fin.ext (BoundedCSSPP.equivTable_apply_val Q 0 0)) <|
    Prod.ext (Fin.ext (BoundedCSSPP.equivTable_apply_val Q 0 1))
      (Fin.ext (BoundedCSSPP.equivTable_apply_val Q 1 1))

/-- Concrete enumeration of `BoundedDPP 3` (`∅`, `[2]`, `[3]`, `[3, 1]`, `[3, 2]`, `[3, 3]`,
`[3, 3 / 2]`): there are `7` descending plane partitions with entries at most `3`. -/
theorem card_boundedDPP_three : Fintype.card (BoundedDPP 3) = 7 := by
  let ValidDPP3 (t : Fin 4 × Fin 4 × Fin 4) : Prop :=
    ((0 < t.2.1.val → t.2.1.val ≤ t.1.val ∧ 0 < t.1.val) ∧
      (0 < t.2.2.val → t.2.2.val < t.2.1.val)) ∧
    (0 < t.1.val → (if 0 < t.2.1.val then 2 else 1) < t.1.val) ∧
    (0 < t.2.2.val → 1 < t.2.2.val ∧ t.2.2.val ≤ 2)
  have hiff : ∀ Q : BoundedCSSPP 2 3,
      Q.1.IsDescendingPP ↔
        (0 < (equivTripleTwoThree Q).1.1.val →
          (if 0 < (equivTripleTwoThree Q).1.2.1.val then 2 else 1) <
            (equivTripleTwoThree Q).1.1.val) ∧
        (0 < (equivTripleTwoThree Q).1.2.2.val →
          1 < (equivTripleTwoThree Q).1.2.2.val ∧ (equivTripleTwoThree Q).1.2.2.val ≤ 2) :=
    fun Q ↦ by
      have hle2 : Q.1.shape.shape.rowLen 0 ≤ 2 := by
        have := Q.2.1
        rwa [ColumnStrictShiftedPP.rowLen_def, ShiftedYoungDiagram.rowLen_def] at this
      have hr0 : 0 < Q.1.entry 0 0 → Q.1.rowLen 0 = if 0 < Q.1.entry 0 1 then 2 else 1 :=
        fun ha ↦ by
          have h00 : (0, 0) ∈ Q.1.shape := ColumnStrictShiftedPP.entry_pos_iff.mp ha
          have hge1 : 1 ≤ Q.1.shape.shape.rowLen 0 := by
            have := (ShiftedYoungDiagram.mem_iff.mp h00).2; omega
          rw [ColumnStrictShiftedPP.rowLen_def, ShiftedYoungDiagram.rowLen_def]
          by_cases hb : 0 < Q.1.entry 0 1
          · rw [ite_eq_left hb]
            have h01 : (0, 1) ∈ Q.1.shape := ColumnStrictShiftedPP.entry_pos_iff.mp hb
            have := (ShiftedYoungDiagram.mem_iff.mp h01).2; omega
          · rw [ite_eq_right hb]; by_contra hne
            exact hb (Q.1.entry_pos (ShiftedYoungDiagram.mem_iff.mpr ⟨Nat.zero_le 1, by omega⟩))
      have hr1 : 0 < Q.1.entry 1 1 → Q.1.rowLen 1 = 1 := fun hc ↦ by
        have h11 : (1, 1) ∈ Q.1.shape := ColumnStrictShiftedPP.entry_pos_iff.mp hc
        have hge1 : 1 ≤ Q.1.shape.shape.rowLen 1 := by
          have := (ShiftedYoungDiagram.mem_iff.mp h11).2; omega
        have hlt : Q.1.shape.rowLen 1 < Q.1.shape.rowLen 0 :=
          Q.1.shape.rowLen_strictAnti Nat.one_pos
            (ShiftedYoungDiagram.diag_mem_iff_rowLen_pos.mp
              (Q.1.shape.up_left_mem (Nat.zero_le 1) le_rfl (Nat.zero_le 1) h11))
        rw [ShiftedYoungDiagram.rowLen_def, ShiftedYoungDiagram.rowLen_def] at hlt
        rw [ColumnStrictShiftedPP.rowLen_def, ShiftedYoungDiagram.rowLen_def]; omega
      have hnr : Q.1.numRows =
          if 0 < Q.1.entry 1 1 then 2 else if 0 < Q.1.entry 0 0 then 1 else 0 := by
        have hnr_le : Q.1.numRows ≤ 2 := by
          rw [ColumnStrictShiftedPP.numRows_def, ShiftedYoungDiagram.numRows_def]
          exact Q.1.shape.isStrictPartition.colLen_zero_le_rowLen_zero.trans hle2
        have h0_iff : 0 < Q.1.numRows ↔ 0 < Q.1.entry 0 0 := by
          rw [← ColumnStrictShiftedPP.firstPart_pos_iff, ColumnStrictShiftedPP.firstPart_def]
        have h1_iff : 1 < Q.1.numRows ↔ 0 < Q.1.entry 1 1 := by
          rw [← ColumnStrictShiftedPP.firstPart_pos_iff, ColumnStrictShiftedPP.firstPart_def]
        split_ifs with hc ha
        · have := h1_iff.mpr hc; omega
        · have := h0_iff.mpr ha; have := mt h1_iff.mp hc; omega
        · have := mt h0_iff.mp ha; omega
      rw [equivTripleTwoThree_apply, ColumnStrictShiftedPP.isDescendingPP_iff]
      dsimp only
      refine ⟨fun ⟨hd1, hd2⟩ ↦ ⟨fun ha ↦ ?_, fun hc ↦ ?_⟩,
        fun ⟨hg1, hg2⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
      · have h0lt : 0 < Q.1.numRows := ColumnStrictShiftedPP.firstPart_pos_iff.mp
          (by rwa [ColumnStrictShiftedPP.firstPart_def])
        have h := hd1 0 h0lt; rw [hr0 ha, ColumnStrictShiftedPP.firstPart_def] at h; exact h
      · have h1lt : 1 < Q.1.numRows := ColumnStrictShiftedPP.firstPart_pos_iff.mp
          (by rwa [ColumnStrictShiftedPP.firstPart_def])
        have h_row1 := hd1 1 h1lt; rw [hr1 hc, ColumnStrictShiftedPP.firstPart_def] at h_row1
        have h_prev := hd2 0 h1lt; rw [ColumnStrictShiftedPP.firstPart_def] at h_prev
        exact ⟨h_row1, h_prev.trans Q.2.1⟩
      · rw [hnr] at hi; split_ifs at hi with hc ha
        · rcases i with _ | _ | i
          · have hb : 0 < Q.1.entry 0 1 :=
              hc.trans (Q.1.col_strict Nat.one_pos (ColumnStrictShiftedPP.entry_pos_iff.mp hc))
            have ha' : 0 < Q.1.entry 0 0 := hb.trans_le
              (Q.1.row_weak le_rfl (Nat.le_succ 0) (ColumnStrictShiftedPP.entry_pos_iff.mp hb))
            rw [hr0 ha', ColumnStrictShiftedPP.firstPart_def]; exact hg1 ha'
          · rw [hr1 hc, ColumnStrictShiftedPP.firstPart_def]; exact (hg2 hc).1
          · omega
        · obtain rfl : i = 0 := by omega
          rw [hr0 ha, ColumnStrictShiftedPP.firstPart_def]; exact hg1 ha
        · omega
      · rw [hnr] at hi; split_ifs at hi with hc ha
        · obtain rfl : i = 0 := by omega
          have hb : 0 < Q.1.entry 0 1 :=
            hc.trans (Q.1.col_strict Nat.one_pos (ColumnStrictShiftedPP.entry_pos_iff.mp hc))
          have ha' : 0 < Q.1.entry 0 0 := hb.trans_le
            (Q.1.row_weak le_rfl (Nat.le_succ 0) (ColumnStrictShiftedPP.entry_pos_iff.mp hb))
          rw [hr0 ha', ite_eq_left hb, ColumnStrictShiftedPP.firstPart_def]; exact (hg2 hc).2
        · omega
        · omega
  have hequiv : BoundedDPP 3 ≃ {t : Fin 4 × Fin 4 × Fin 4 // ValidDPP3 t} :=
    (equivBoundedCSSPPSub 3).trans
      { toFun := fun Q ↦ ⟨(equivTripleTwoThree Q.1).1, (equivTripleTwoThree Q.1).2,
          (hiff Q.1).mp Q.2⟩
        invFun := fun t ↦
          let Q := equivTripleTwoThree.symm ⟨t.1, t.2.1⟩
          ⟨Q, (hiff Q).mpr (by
            have hQt : equivTripleTwoThree Q = ⟨t.1, t.2.1⟩ :=
              equivTripleTwoThree.apply_symm_apply ⟨t.1, t.2.1⟩
            rw [hQt]; exact t.2.2)⟩
        left_inv := fun Q ↦ Subtype.ext (equivTripleTwoThree.symm_apply_apply Q.1)
        right_inv := fun t ↦ Subtype.ext <| by
          have h := congrArg Subtype.val (equivTripleTwoThree.apply_symm_apply ⟨t.1, t.2.1⟩)
          exact h }
  rw [Fintype.card_congr hequiv]
  decide

end BoundedDPP

/-! ### Bijection between descending plane partitions and class-`2` CSSPPs -/

namespace DescendingPlanePartition

/-- Transform a descending plane partition `D` into a class-`2` CSSPP by adding `1` to every entry
of `D` and appending `D.firstPart i - D.rowLen i - 1` copies of `1` at the end of each non-empty
row `i < D.numRows`. -/
def toClassTwoCSSPP (D : DescendingPlanePartition) : ColumnStrictShiftedPP :=
  have hD := ColumnStrictShiftedPP.isDescendingPP_iff.mp D.isDescendingPP
  let f : Fin D.1.numRows → ℕ := fun i ↦ D.1.firstPart i.val - 1
  have hf_strict : ∀ i₁ i₂ : Fin D.1.numRows, i₁ < i₂ → 0 < f i₁ → f i₂ < f i₁ :=
    fun i₁ i₂ hi₁₂ _ ↦ by
      have hlt := D.1.firstPart_strictAnti (show i₁.val < i₂.val from hi₁₂) i₂.isLt
      have hrl₂ : 0 < D.1.rowLen i₂.val := by
        rw [ColumnStrictShiftedPP.rowLen_def]
        exact ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mpr
          (ColumnStrictShiftedPP.numRows_def D.1 ▸ i₂.isLt)
      have hd₂ := hD.1 _ i₂.isLt
      have hpos₂ : 1 < D.1.firstPart i₂.val := by omega
      dsimp [f]; omega
  have hf_anti : Antitone f := fun i₁ i₂ hi₁₂ ↦ by
    rcases eq_or_lt_of_le hi₁₂ with rfl | hlt; · exact le_rfl
    have hrl₁ : 0 < D.1.rowLen i₁.val := by
      rw [ColumnStrictShiftedPP.rowLen_def]
      exact ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mpr
        (ColumnStrictShiftedPP.numRows_def D.1 ▸ i₁.isLt)
    have hd₁ := hD.1 _ i₁.isLt
    have hpos₁ : 1 < D.1.firstPart i₁.val := by omega
    exact (hf_strict i₁ i₂ hlt (by dsimp [f]; omega)).le
  let S := ShiftedYoungDiagram.ofRowLensFin f hf_anti hf_strict
  have hmS : ∀ i j : ℕ, (i, j) ∈ S ↔ i < D.1.numRows ∧ i ≤ j ∧ j + 1 < i + D.1.firstPart i :=
    fun i j ↦ by
      rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen]
      by_cases hi : i < D.1.numRows
      · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin f hf_anti hf_strict ⟨i, hi⟩]
        have hrl : 0 < D.1.rowLen i := by
          rw [ColumnStrictShiftedPP.rowLen_def]
          exact ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mpr
            (ColumnStrictShiftedPP.numRows_def D.1 ▸ hi)
        have hd := hD.1 i hi
        have hpos : 1 < D.1.firstPart i := by omega
        dsimp [f]; omega
      · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf_anti hf_strict
          (not_lt.mp hi)]
        omega
  { shape := S
    entry := fun i j ↦ if (i, j) ∈ S then D.1.entry i j + 1 else 0
    entry_pos' := fun _ _ hm ↦ by rw [ite_eq_left hm]; exact Nat.succ_pos _
    row_weak' := fun i j₁ j₂ hij₁ hj₁₂ hm₂ ↦ by
      have hm₁ := S.up_left_mem le_rfl hij₁ hj₁₂.le hm₂
      rw [ite_eq_left hm₂, ite_eq_left hm₁]
      by_cases hp₂ : (i, j₂) ∈ D.1.shape
      · exact Nat.succ_le_succ (D.1.row_weak hij₁ hj₁₂.le hp₂)
      · rw [D.1.zeros hp₂]; exact Nat.succ_le_succ (Nat.zero_le _)
    col_strict' := fun i₁ i₂ j hi₁₂ hm₂ ↦ by
      have hm₁ := S.up_left_mem hi₁₂.le (hi₁₂.le.trans (ShiftedYoungDiagram.mem_iff.mp hm₂).1)
        le_rfl hm₂
      rw [ite_eq_left hm₂, ite_eq_left hm₁]
      by_cases hp₂ : (i₂, j) ∈ D.1.shape
      · exact Nat.succ_lt_succ (D.1.col_strict hi₁₂ hp₂)
      · rw [D.1.zeros hp₂]
        suffices (i₁, j) ∈ D.1.shape from Nat.succ_lt_succ (D.1.entry_pos this)
        rcases (hmS i₂ j).mp hm₂ with ⟨hi₂_m, hi₂j, hj_lt⟩
        have hstep : ∀ r, i₁ + 1 ≤ r → r ≤ i₂ → r + D.1.firstPart r ≤ i₁ + D.1.rowLen i₁ + 1 := by
          intro r hr; induction r, hr using Nat.le_induction with
          | base =>
            intro hr_le
            have hprev := hD.2 i₁ (hr_le.trans_lt hi₂_m)
            omega
          | succ k _ ih =>
            intro hk_le
            have hprev := hD.2 k (hk_le.trans_lt hi₂_m)
            have hk_lt : D.1.rowLen k < D.1.firstPart k := hD.1 k
              (Nat.lt_of_succ_lt (hk_le.trans_lt hi₂_m))
            have hih := ih (Nat.le_of_succ_le hk_le)
            omega
        have hbd := hstep i₂ (Nat.succ_le_of_lt hi₁₂) le_rfl
        exact ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mpr
          ⟨hi₁₂.le.trans hi₂j, by rw [← ColumnStrictShiftedPP.rowLen_def]; omega⟩
    zeros' := fun _ _ hm ↦ ite_eq_right hm }

@[simp] theorem toClassTwoCSSPP_entry (D : DescendingPlanePartition) (i j : ℕ) :
    D.toClassTwoCSSPP.entry i j =
      if (i, j) ∈ D.toClassTwoCSSPP.shape then D.1.entry i j + 1 else 0 := (rfl)

theorem toClassTwoCSSPP_rowLen_of_lt (D : DescendingPlanePartition) {i : ℕ}
    (hi : i < D.1.numRows) :
    D.toClassTwoCSSPP.rowLen i = D.1.firstPart i - 1 := by
  rw [ColumnStrictShiftedPP.rowLen_def]
  exact ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨i, hi⟩

theorem toClassTwoCSSPP_rowLen_of_le (D : DescendingPlanePartition) {i : ℕ}
    (hi : D.1.numRows ≤ i) :
    D.toClassTwoCSSPP.rowLen i = 0 := by
  rw [ColumnStrictShiftedPP.rowLen_def]
  exact ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ _ hi

theorem toClassTwoCSSPP_isClassCSSPP (D : DescendingPlanePartition) :
    D.toClassTwoCSSPP.IsClassCSSPP 2 := by
  have hD := ColumnStrictShiftedPP.isDescendingPP_iff.mp D.isDescendingPP
  have hnr : D.toClassTwoCSSPP.numRows = D.1.numRows := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      have hgt' : D.1.numRows < D.toClassTwoCSSPP.shape.numRows := by
        rwa [← ColumnStrictShiftedPP.numRows_def]
      have hdiag := ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mpr hgt'
      rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen, ← ColumnStrictShiftedPP.rowLen_def,
        D.toClassTwoCSSPP_rowLen_of_le le_rfl] at hdiag
      omega
    · rcases Nat.eq_zero_or_pos D.1.numRows with h0 | hpos; · omega
      have hlt : D.1.numRows - 1 < D.1.numRows := Nat.sub_lt hpos Nat.one_pos
      have hrl_pos : 0 < D.1.rowLen (D.1.numRows - 1) := by
        rw [ColumnStrictShiftedPP.rowLen_def]
        exact ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mpr
          (ColumnStrictShiftedPP.numRows_def D.1 ▸ hlt)
      have hd_last := hD.1 _ hlt
      have hfp : 1 < D.1.firstPart (D.1.numRows - 1) := by omega
      have hdiag : (D.1.numRows - 1, D.1.numRows - 1) ∈ D.toClassTwoCSSPP.shape := by
        rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen, ← ColumnStrictShiftedPP.rowLen_def,
          D.toClassTwoCSSPP_rowLen_of_lt hlt]
        exact ⟨le_rfl, by omega⟩
      have hdiag_lt := ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mp hdiag
      rw [← ColumnStrictShiftedPP.numRows_def] at hdiag_lt; omega
  rw [ColumnStrictShiftedPP.isClassCSSPP_iff]
  intro i hi
  rw [hnr] at hi
  have hrl_pos : 0 < D.1.rowLen i := by
    rw [ColumnStrictShiftedPP.rowLen_def]
    exact ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mpr
      (ColumnStrictShiftedPP.numRows_def D.1 ▸ hi)
  have hd_i := hD.1 i hi
  have hfp_gt : 1 < D.1.firstPart i := by omega
  have hrl : D.toClassTwoCSSPP.rowLen i = D.1.firstPart i - 1 := D.toClassTwoCSSPP_rowLen_of_lt hi
  have hdiag_Q : (i, i) ∈ D.toClassTwoCSSPP.shape := by
    rw [ShiftedYoungDiagram.diag_mem_iff_rowLen_pos, ← ColumnStrictShiftedPP.rowLen_def, hrl]; omega
  have hfp_Q : D.toClassTwoCSSPP.firstPart i = D.1.firstPart i + 1 := by
    rw [ColumnStrictShiftedPP.firstPart_def, toClassTwoCSSPP_entry, ite_eq_left hdiag_Q,
      ColumnStrictShiftedPP.firstPart_def]
  rw [hrl, hfp_Q]; omega

/-- Inverse map from a class-`2` CSSPP `Q` to a `DescendingPlanePartition`, obtained by deleting all
`1`s and subtracting `1` from every entry `≥ 2`. -/
def ofClassTwoCSSPP (Q : ColumnStrictShiftedPP) (hQ : Q.IsClassCSSPP 2) :
    DescendingPlanePartition :=
  have hQ' := ColumnStrictShiftedPP.isClassCSSPP_iff.mp hQ
  let rowSet (i : Fin Q.numRows) : Finset ℕ :=
    (Finset.range (Q.rowLen i.val)).filter fun k ↦ 2 ≤ Q.entry i.val (i.val + k)
  have h0_mem : ∀ i : Fin Q.numRows, 0 ∈ rowSet i := fun i ↦ by
    have hrl_pos : 0 < Q.rowLen i.val := by
      rw [ColumnStrictShiftedPP.rowLen_def]
      exact ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mpr
        (ColumnStrictShiftedPP.numRows_def Q ▸ i.isLt)
    have hc := hQ' i.val i.isLt
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrl_pos, by
      rw [Nat.add_zero, ← ColumnStrictShiftedPP.firstPart_def]; omega⟩
  have hpref : ∀ (i : Fin Q.numRows) {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ∈ rowSet i → k₁ ∈ rowSet i :=
    fun i {k₁ k₂} hk₁₂ hk₂ ↦ by
      rcases Finset.mem_filter.mp hk₂ with ⟨hk₂_lt, hge₂⟩
      have hk₂_mem : (i.val, i.val + k₂) ∈ Q.shape :=
        ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mpr ⟨Nat.le_add_right _ _, by
          rw [← ColumnStrictShiftedPP.rowLen_def]
          exact Nat.add_lt_add_left (Finset.mem_range.mp hk₂_lt) _⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hk₁₂.trans_lt (Finset.mem_range.mp hk₂_lt)),
          hge₂.trans (Q.row_weak (Nat.le_add_right _ _) (Nat.add_le_add_left hk₁₂ _) hk₂_mem)⟩
  have hmem_row : ∀ (i : Fin Q.numRows) (k : ℕ),
      2 ≤ Q.entry i.val (i.val + k) ↔ k < (rowSet i).card := fun i k ↦ by
    refine ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩
    · have hk_mem : (i.val, i.val + k) ∈ Q.shape :=
        ColumnStrictShiftedPP.entry_pos_iff.mp (by omega)
      have hk_lt : k < Q.rowLen i.val := by
        rw [ColumnStrictShiftedPP.rowLen_def]
        exact Nat.lt_of_add_lt_add_left (ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mp hk_mem).2
      have hsub : Finset.range (k + 1) ⊆ rowSet i := fun r hr ↦
        hpref i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hge⟩)
      have hc := Finset.card_le_card hsub; rw [Finset.card_range] at hc; omega
    · by_contra hlt2
      have hsub : rowSet i ⊆ Finset.range k := fun r hr ↦ Finset.mem_range.mpr <| by
        by_contra hge
        exact hlt2 (Finset.mem_filter.mp (hpref i (not_lt.mp hge) hr)).2
      have hc := Finset.card_le_card hsub; rw [Finset.card_range] at hc; omega
  have hcard_le : ∀ i : Fin Q.numRows, (rowSet i).card ≤ Q.rowLen i.val := fun i ↦ by
    have := Finset.card_le_card (Finset.filter_subset (fun k ↦ 2 ≤ Q.entry i.val (i.val + k))
      (Finset.range (Q.rowLen i.val)))
    rwa [Finset.card_range] at this
  have hprev_bound : ∀ i : Fin Q.numRows, (hi1 : i.val + 1 < Q.numRows) →
      Q.rowLen (i.val + 1) + 1 ≤ (rowSet i).card := fun i hi1 ↦ by
    have hrl1_pos : 0 < Q.rowLen (i.val + 1) := by
      rw [ColumnStrictShiftedPP.rowLen_def]
      exact ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mpr
        (ColumnStrictShiftedPP.numRows_def Q ▸ hi1)
    have hbot : (i.val + 1, i.val + Q.rowLen (i.val + 1)) ∈ Q.shape :=
      ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mpr ⟨by omega, by
        rw [← ColumnStrictShiftedPP.rowLen_def]; omega⟩
    have hcol : Q.entry (i.val + 1) (i.val + Q.rowLen (i.val + 1)) <
        Q.entry i.val (i.val + Q.rowLen (i.val + 1)) :=
      Q.col_strict (Nat.lt_succ_self i.val) hbot
    have hbot_pos : 0 < Q.entry (i.val + 1) (i.val + Q.rowLen (i.val + 1)) := Q.entry_pos hbot
    exact Nat.succ_le_of_lt ((hmem_row i (Q.rowLen (i.val + 1))).mp (by omega))
  have hstrict_step : ∀ i : Fin Q.numRows, (hi1 : i.val + 1 < Q.numRows) →
      (rowSet ⟨i.val + 1, hi1⟩).card < (rowSet i).card := fun i hi1 ↦ by
    have h1 := hcard_le ⟨i.val + 1, hi1⟩
    have h2 := hprev_bound i hi1; dsimp at h1; omega
  have hstrict : ∀ i₁ i₂ : Fin Q.numRows, i₁ < i₂ → 0 < (rowSet i₁).card →
      (rowSet i₂).card < (rowSet i₁).card := fun i₁ i₂ hi₁₂ _ ↦ by
    suffices ∀ r (hr : r < Q.numRows), i₁.val + 1 ≤ r →
        (rowSet ⟨r, hr⟩).card < (rowSet i₁).card from
      this i₂.val i₂.isLt (Nat.succ_le_of_lt hi₁₂)
    intro r hr hle; revert hr
    induction r, hle using Nat.le_induction with
    | base => intro hr; exact hstrict_step i₁ hr
    | succ k _ ih =>
      intro hk1
      exact (hstrict_step ⟨k, Nat.lt_of_succ_lt hk1⟩ hk1).trans (ih (Nat.lt_of_succ_lt hk1))
  have hanti : Antitone (fun i : Fin Q.numRows ↦ (rowSet i).card) := fun i₁ i₂ hi₁₂ ↦
    (eq_or_lt_of_le hi₁₂).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      (hstrict i₁ i₂ hlt (Finset.card_pos.mpr ⟨0, h0_mem i₁⟩)).le
  let S := ShiftedYoungDiagram.ofRowLensFin (fun i : Fin Q.numRows ↦ (rowSet i).card) hanti hstrict
  have hmS : ∀ i j : ℕ, (i, j) ∈ S ↔ 2 ≤ Q.entry i j := fun i j ↦ by
    rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen]
    by_cases hi : i < Q.numRows
    · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨i, hi⟩]
      by_cases hij : i ≤ j
      · have hj_eq : j = i + (j - i) := (Nat.add_sub_of_le hij).symm
        refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hge ↦ ⟨hij, ?_⟩⟩
        · have hge := (hmem_row ⟨i, hi⟩ (j - i)).mpr (by omega)
          dsimp only at hge; rwa [← hj_eq] at hge
        · have hlt := (hmem_row ⟨i, hi⟩ (j - i)).mp (by dsimp only; rwa [← hj_eq])
          omega
      · refine ⟨fun ⟨hle, _⟩ ↦ absurd hle hij, fun hge ↦ ?_⟩
        have hmQ := ColumnStrictShiftedPP.entry_pos_iff.mp (by omega : 0 < Q.entry i j)
        exact absurd (ShiftedYoungDiagram.mem_iff.mp hmQ).1 hij
    · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ _ (not_lt.mp hi)]
      refine ⟨fun ⟨_, hlt⟩ ↦ by omega, fun hge ↦ ?_⟩
      have hmQ := ColumnStrictShiftedPP.entry_pos_iff.mp (by omega : 0 < Q.entry i j)
      have hi_lt : i < Q.numRows := by
        rw [ColumnStrictShiftedPP.numRows_def]
        exact ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mp
          (Q.shape.up_left_mem le_rfl le_rfl (ShiftedYoungDiagram.mem_iff.mp hmQ).1 hmQ)
      exact absurd hi_lt hi
  let P : ColumnStrictShiftedPP :=
    { shape := S
      entry := fun i j ↦ Q.entry i j - 1
      entry_pos' := fun i j hm ↦ by have := (hmS i j).mp hm; omega
      row_weak' := fun i j₁ j₂ hij₁ hj₁₂ hm₂ ↦ by
        have hmQ₂ : (i, j₂) ∈ Q.shape :=
          ColumnStrictShiftedPP.entry_pos_iff.mp (by have := (hmS i j₂).mp hm₂; omega)
        have hle := Q.row_weak hij₁ hj₁₂.le hmQ₂; omega
      col_strict' := fun i₁ i₂ j hi₁₂ hm₂ ↦ by
        have hge₂ := (hmS i₂ j).mp hm₂
        have hmQ₂ : (i₂, j) ∈ Q.shape := ColumnStrictShiftedPP.entry_pos_iff.mp (by omega)
        have hlt := Q.col_strict hi₁₂ hmQ₂; omega
      zeros' := fun i j hm ↦ by have := mt (hmS i j).mpr hm; omega }
  have hnrP : P.numRows = Q.numRows := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      have hgt' : Q.numRows < P.shape.numRows := by
        rwa [← ColumnStrictShiftedPP.numRows_def]
      have hdiag := ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mpr hgt'
      have hge := (hmS Q.numRows Q.numRows).mp hdiag
      have hmQ := ColumnStrictShiftedPP.entry_pos_iff.mp
        (by omega : 0 < Q.entry Q.numRows Q.numRows)
      have := ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mp hmQ
      rw [← ColumnStrictShiftedPP.numRows_def] at this; omega
    · rcases Nat.eq_zero_or_pos Q.numRows with h0 | hpos; · omega
      have hlt : Q.numRows - 1 < Q.numRows := Nat.sub_lt hpos Nat.one_pos
      have hc := hQ' (Q.numRows - 1) hlt
      have hrl_pos : 0 < Q.rowLen (Q.numRows - 1) := by
        rw [ColumnStrictShiftedPP.rowLen_def]
        exact ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mpr
          (ColumnStrictShiftedPP.numRows_def Q ▸ hlt)
      have hdiag : (Q.numRows - 1, Q.numRows - 1) ∈ S := (hmS (Q.numRows - 1) (Q.numRows - 1)).mpr
        (by rw [← ColumnStrictShiftedPP.firstPart_def]; omega)
      have hdiag_lt := ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mp hdiag
      change Q.numRows - 1 < P.shape.numRows at hdiag_lt
      rw [← ColumnStrictShiftedPP.numRows_def] at hdiag_lt; omega
  { toColumnStrictShiftedPP := P
    isDescendingPP := by
      rw [ColumnStrictShiftedPP.isDescendingPP_iff, hnrP]
      refine ⟨fun i hi ↦ ?_, fun i hi1 ↦ ?_⟩
      · have hrlP : P.rowLen i = (rowSet ⟨i, hi⟩).card := by
          rw [ColumnStrictShiftedPP.rowLen_def]
          exact ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨i, hi⟩
        have hfpP : P.firstPart i = Q.firstPart i - 1 := by
          rw [ColumnStrictShiftedPP.firstPart_def, ColumnStrictShiftedPP.firstPart_def]
        have hc := hQ' i hi
        have hle := hcard_le ⟨i, hi⟩; dsimp at hle
        rw [hrlP, hfpP]; omega
      · have hrlP : P.rowLen i = (rowSet ⟨i, Nat.lt_of_succ_lt hi1⟩).card := by
          rw [ColumnStrictShiftedPP.rowLen_def]
          exact ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨i, Nat.lt_of_succ_lt hi1⟩
        have hfp1 : P.firstPart (i + 1) = Q.firstPart (i + 1) - 1 := by
          rw [ColumnStrictShiftedPP.firstPart_def, ColumnStrictShiftedPP.firstPart_def]
        have hc1 := hQ' (i + 1) hi1
        have hpb := hprev_bound ⟨i, Nat.lt_of_succ_lt hi1⟩ hi1; dsimp at hpb
        rw [hrlP, hfp1]; omega }

@[simp] theorem ofClassTwoCSSPP_entry (Q : ColumnStrictShiftedPP) (hQ : Q.IsClassCSSPP 2)
    (i j : ℕ) : (ofClassTwoCSSPP Q hQ).1.entry i j = Q.entry i j - 1 := (rfl)

/-- Canonical bijection between all descending plane partitions and all class-`2` column-strict
shifted plane partitions (Fischer–Konvalinka, Section 1). -/
def equivClassTwoCSSPP :
    DescendingPlanePartition ≃ {Q : ColumnStrictShiftedPP // Q.IsClassCSSPP 2} where
  toFun D := ⟨D.toClassTwoCSSPP, D.toClassTwoCSSPP_isClassCSSPP⟩
  invFun Q := ofClassTwoCSSPP Q.1 Q.2
  left_inv D := ext_toCSSPP <| ColumnStrictShiftedPP.ext_entry fun i j ↦ by
    dsimp only
    rw [ofClassTwoCSSPP_entry, toClassTwoCSSPP_entry]
    split_ifs with hm
    · omega
    · symm; refine D.1.zeros fun hmD ↦ hm ?_
      have hD := ColumnStrictShiftedPP.isDescendingPP_iff.mp D.isDescendingPP
      rcases ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mp hmD with ⟨hij, hj_lt⟩
      have hi : i < D.1.numRows := by
        rw [ColumnStrictShiftedPP.numRows_def]
        exact ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mp (by omega)
      have hfp := hD.1 i hi
      rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen, ← ColumnStrictShiftedPP.rowLen_def,
        D.toClassTwoCSSPP_rowLen_of_lt hi]
      rw [ColumnStrictShiftedPP.rowLen_def] at hfp; omega
  right_inv := fun ⟨Q, hQ⟩ ↦ Subtype.ext <| ColumnStrictShiftedPP.ext_entry fun i j ↦ by
    dsimp only
    rw [toClassTwoCSSPP_entry, ofClassTwoCSSPP_entry]
    have hQ' := ColumnStrictShiftedPP.isClassCSSPP_iff.mp hQ
    let D := ofClassTwoCSSPP Q hQ
    have hnrD : D.1.numRows = Q.numRows := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have hgt' : Q.numRows < D.1.shape.numRows := by
          rwa [← ColumnStrictShiftedPP.numRows_def]
        have hdiag := ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mpr hgt'
        have hp : 0 < D.1.entry Q.numRows Q.numRows := D.1.entry_pos hdiag
        change 0 < Q.entry Q.numRows Q.numRows - 1 at hp
        have hmQ : (Q.numRows, Q.numRows) ∈ Q.shape :=
          ColumnStrictShiftedPP.entry_pos_iff.mp (by omega)
        have := ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mp hmQ
        rw [← ColumnStrictShiftedPP.numRows_def] at this; omega
      · rcases Nat.eq_zero_or_pos Q.numRows with h0 | hpos; · omega
        have hlt : Q.numRows - 1 < Q.numRows := Nat.sub_lt hpos Nat.one_pos
        have hc := hQ' (Q.numRows - 1) hlt
        have hrl_pos : 0 < Q.rowLen (Q.numRows - 1) := by
          rw [ColumnStrictShiftedPP.rowLen_def]
          exact ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mpr
            (ColumnStrictShiftedPP.numRows_def Q ▸ hlt)
        have hp : 0 < D.1.entry (Q.numRows - 1) (Q.numRows - 1) := by
          change 0 < Q.entry (Q.numRows - 1) (Q.numRows - 1) - 1
          rw [← ColumnStrictShiftedPP.firstPart_def]; omega
        have hmD := ColumnStrictShiftedPP.entry_pos_iff.mp hp
        have hdiag_lt := ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mp hmD
        rw [← ColumnStrictShiftedPP.numRows_def] at hdiag_lt; omega
    have hm_eq : (i, j) ∈ D.toClassTwoCSSPP.shape ↔ (i, j) ∈ Q.shape := by
      rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen, ShiftedYoungDiagram.mem_iff_lt_add_rowLen,
        ← ColumnStrictShiftedPP.rowLen_def]
      by_cases hi : i < D.1.numRows
      · rw [D.toClassTwoCSSPP_rowLen_of_lt hi]
        have hiQ : i < Q.numRows := hnrD ▸ hi
        have hc := hQ' i hiQ
        have hrl_pos : 0 < Q.rowLen i := by
          rw [ColumnStrictShiftedPP.rowLen_def]
          exact ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mpr
            (ColumnStrictShiftedPP.numRows_def Q ▸ hiQ)
        have hfpD : D.1.firstPart i = Q.firstPart i - 1 := by
          rw [ColumnStrictShiftedPP.firstPart_def, ColumnStrictShiftedPP.firstPart_def]
          rfl
        rw [hfpD, ColumnStrictShiftedPP.rowLen_def] at *; omega
      · rw [D.toClassTwoCSSPP_rowLen_of_le (not_lt.mp hi)]
        have hiQ : Q.shape.numRows ≤ i := by
          rw [← ColumnStrictShiftedPP.numRows_def]; omega
        rw [Q.shape.rowLen_eq_zero_of_numRows_le hiQ]
    by_cases hm : (i, j) ∈ Q.shape
    · rw [ite_eq_left (hm_eq.mpr hm)]; have := Q.entry_pos hm; omega
    · rw [ite_eq_right (mt hm_eq.mp hm), Q.zeros hm]

end DescendingPlanePartition

namespace BoundedDPP

/-- Canonical bijection between `BoundedDPP n` (DPPs with parts `≤ n`) and
`BoundedClassCSSPP (n + 1) 2` (class-`2` CSSPPs with parts `≤ n + 1`). -/
def equivBoundedClassTwoCSSPP (n : ℕ) : BoundedDPP n ≃ BoundedClassCSSPP (n + 1) 2 where
  toFun D := ⟨D.1.toClassTwoCSSPP,
    ⟨ColumnStrictShiftedPP.isBounded_iff.mpr fun i j ↦ by
       rw [DescendingPlanePartition.toClassTwoCSSPP_entry]
       split_ifs
       · exact Nat.succ_le_succ (ColumnStrictShiftedPP.isBounded_iff.mp D.2 i j)
       · exact Nat.zero_le _,
     D.1.toClassTwoCSSPP_isClassCSSPP⟩⟩
  invFun Q := ⟨DescendingPlanePartition.ofClassTwoCSSPP Q.1 Q.2.2,
    ColumnStrictShiftedPP.isBounded_iff.mpr fun i j ↦ by
      rw [DescendingPlanePartition.ofClassTwoCSSPP_entry]
      have := ColumnStrictShiftedPP.isBounded_iff.mp Q.2.1 i j; omega⟩
  left_inv D := Subtype.ext <| by
    simpa [DescendingPlanePartition.equivClassTwoCSSPP] using
      DescendingPlanePartition.equivClassTwoCSSPP.left_inv D.1
  right_inv Q := Subtype.ext <| by
    simpa [DescendingPlanePartition.equivClassTwoCSSPP] using
      congrArg Subtype.val (DescendingPlanePartition.equivClassTwoCSSPP.right_inv ⟨Q.1, Q.2.2⟩)

end BoundedDPP

/-! ### Row-conjugation bijection between class-`(-2)` and class-`2` CSSPPs -/

namespace ColumnStrictShiftedPP

/-- Row-wise partition conjugation of a CSSPP `P`: in each non-empty row `i < P.numRows`, replace
the weakly decreasing positive sequence `(P.entry i i, …, P.entry i (i + P.rowLen i - 1))` by its
conjugate partition of length `P.firstPart i` and first part `P.rowLen i`. -/
def rowConjugate (P : ColumnStrictShiftedPP) : ColumnStrictShiftedPP :=
  let f : Fin P.numRows → ℕ := fun i ↦ P.firstPart i.val
  have hf_strict : ∀ i₁ i₂ : Fin P.numRows, i₁ < i₂ → 0 < f i₁ → f i₂ < f i₁ :=
    fun i₁ i₂ hi₁₂ _ ↦ P.firstPart_strictAnti hi₁₂ i₂.isLt
  have hf_anti : Antitone f := fun i₁ i₂ hi₁₂ ↦
    (eq_or_lt_of_le hi₁₂).elim (fun h ↦ h ▸ le_rfl)
      fun hlt ↦ (P.firstPart_strictAnti hlt i₂.isLt).le
  let S := ShiftedYoungDiagram.ofRowLensFin f hf_anti hf_strict
  let conjVal (i k : ℕ) : ℕ :=
    ((Finset.range (P.rowLen i)).filter fun r ↦ k < P.entry i (i + r)).card
  have hconj_iff : ∀ (i r k : ℕ), r < P.rowLen i → (k < P.entry i (i + r) ↔ r < conjVal i k) :=
    fun i r k hr_lt ↦ by
      refine ⟨fun hk_lt ↦ ?_, fun hr_cv ↦ ?_⟩
      · have hsub : Finset.range (r + 1) ⊆
            (Finset.range (P.rowLen i)).filter fun t ↦ k < P.entry i (i + t) := fun t ht ↦ by
          have htr := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have hm_r : (i, i + r) ∈ P.shape := ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mpr
            ⟨Nat.le_add_right _ _, by
              rw [← rowLen_def]; exact Nat.add_lt_add_left hr_lt _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (htr.trans_lt hr_lt),
            hk_lt.trans_le (P.row_weak (Nat.le_add_right _ _) (Nat.add_le_add_left htr _) hm_r)⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_range] at hc
        dsimp [conjVal]; omega
      · by_contra hle
        have hsub : ((Finset.range (P.rowLen i)).filter fun t ↦ k < P.entry i (i + t)) ⊆
            Finset.range r := fun t ht ↦ Finset.mem_range.mpr <| by
          rcases Finset.mem_filter.mp ht with ⟨ht_lt, hkt⟩
          by_contra hrt
          have hm_t : (i, i + t) ∈ P.shape := ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mpr
            ⟨Nat.le_add_right _ _, by
              rw [← rowLen_def]; exact Nat.add_lt_add_left (Finset.mem_range.mp ht_lt) _⟩
          have := P.row_weak (Nat.le_add_right _ _) (Nat.add_le_add_left (not_lt.mp hrt) _) hm_t
          omega
        have hc := Finset.card_le_card hsub; rw [Finset.card_range] at hc
        dsimp [conjVal] at hr_cv; omega
  have hmS : ∀ i j : ℕ, (i, j) ∈ S ↔ i ≤ j ∧ 0 < conjVal i (j - i) := fun i j ↦ by
    rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen]
    by_cases hi : i < P.numRows
    · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨i, hi⟩]; dsimp [f]
      have hrl_pos : 0 < P.rowLen i := by
        rw [rowLen_def]
        exact ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows.mpr (numRows_def P ▸ hi)
      have h0 := hconj_iff i 0 (j - i) hrl_pos
      rw [Nat.add_zero, ← firstPart_def] at h0
      exact ⟨fun ⟨hij, hj⟩ ↦ ⟨hij, h0.mp (by omega)⟩, fun ⟨hij, hcv⟩ ↦ ⟨hij, by
        have := h0.mpr hcv; omega⟩⟩
    · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ _ (not_lt.mp hi)]
      have hrl0 : P.rowLen i = 0 := by
        rw [rowLen_def]
        exact P.shape.rowLen_eq_zero_of_numRows_le (by rw [← numRows_def]; omega)
      refine ⟨fun ⟨_, h⟩ ↦ by omega, fun ⟨_, hpos⟩ ↦ ?_⟩
      dsimp [conjVal] at hpos
      rw [hrl0, Finset.range_zero, Finset.filter_empty, Finset.card_empty] at hpos
      omega
  { shape := S
    entry := fun i j ↦ if i ≤ j then conjVal i (j - i) else 0
    entry_pos' := fun i j hm ↦ by
      rcases (hmS i j).mp hm with ⟨hij, hpos⟩; rw [ite_eq_left hij]; exact hpos
    row_weak' := fun i j₁ j₂ hij₁ hj₁₂ _ ↦ by
      rw [ite_eq_left (hij₁.trans hj₁₂.le), ite_eq_left hij₁]
      exact Finset.card_le_card fun r hr ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hr).1, (Nat.sub_le_sub_right hj₁₂.le i).trans_lt
          (Finset.mem_filter.mp hr).2⟩
    col_strict' := fun i₁ i₂ j hi₁₂ hm₂ ↦ by
      rcases (hmS i₂ j).mp hm₂ with ⟨hi₂j, _⟩
      have hi₁j : i₁ ≤ j := hi₁₂.le.trans hi₂j
      rw [ite_eq_left hi₂j, ite_eq_left hi₁j]
      have hstep : ∀ i, (i + 1, j) ∈ S → conjVal (i + 1) (j - (i + 1)) < conjVal i (j - i) :=
        fun i hm_succ ↦ by
          rcases (hmS (i + 1) j).mp hm_succ with ⟨hij1, hcv_pos⟩
          let c := conjVal (i + 1) (j - (i + 1))
          have hc_le : c ≤ P.rowLen (i + 1) := by
            have := Finset.card_le_card (Finset.filter_subset
              (fun r ↦ j - (i + 1) < P.entry (i + 1) (i + 1 + r))
              (Finset.range (P.rowLen (i + 1))))
            rwa [Finset.card_range] at this
          have hc_pred_lt : c - 1 < P.rowLen (i + 1) := by omega
          have hbot_gt : j - (i + 1) < P.entry (i + 1) (i + 1 + (c - 1)) :=
            (hconj_iff (i + 1) (c - 1) (j - (i + 1)) hc_pred_lt).mpr
              (Nat.sub_lt hcv_pos Nat.one_pos)
          have hbot_mem : (i + 1, i + 1 + (c - 1)) ∈ P.shape :=
            ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mpr ⟨Nat.le_add_right _ _, by
              rw [← rowLen_def]; exact Nat.add_lt_add_left hc_pred_lt _⟩
          have hcol : P.entry (i + 1) (i + 1 + (c - 1)) < P.entry i (i + 1 + (c - 1)) :=
            P.col_strict (Nat.lt_succ_self i) hbot_mem
          have h1 : i + 1 + (c - 1) = i + c := by omega
          have htop_mem : (i, i + c) ∈ P.shape := by
            rw [← h1]
            exact P.shape.up_left_mem (Nat.le_succ i) (by omega) le_rfl hbot_mem
          have hc_lt_rl0 : c < P.rowLen i := by
            rw [rowLen_def]
            exact Nat.lt_of_add_lt_add_left
              (ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mp htop_mem).2
          have htop_gt : j - i < P.entry i (i + c) := by
            rw [h1] at hbot_gt hcol; omega
          exact (hconj_iff i c (j - i) hc_lt_rl0).mp htop_gt
      suffices ∀ m, i₁ + 1 ≤ m → (m, j) ∈ S → conjVal m (j - m) < conjVal i₁ (j - i₁) from
        this i₂ (Nat.succ_le_of_lt hi₁₂) hm₂
      intro m hm; induction m, hm using Nat.le_induction with
      | base => exact hstep i₁
      | succ r _ ih =>
        intro hm_r1
        have hrj : r ≤ j := by have := (ShiftedYoungDiagram.mem_iff.mp hm_r1).1; omega
        exact (hstep r hm_r1).trans (ih (S.up_left_mem (Nat.le_succ r) hrj le_rfl hm_r1))
    zeros' := fun i j hm ↦ by
      by_cases hij : i ≤ j
      · rw [ite_eq_left hij]; by_contra hnz
        exact hm ((hmS i j).mpr ⟨hij, Nat.pos_of_ne_zero hnz⟩)
      · exact ite_eq_right hij }

@[simp] theorem rowConjugate_entry (P : ColumnStrictShiftedPP) (i j : ℕ) :
    P.rowConjugate.entry i j =
      if i ≤ j then ((Finset.range (P.rowLen i)).filter fun r ↦ j - i < P.entry i (i + r)).card
      else 0 := (rfl)

@[simp] theorem rowConjugate_rowLen (P : ColumnStrictShiftedPP) (i : ℕ) :
    P.rowConjugate.rowLen i = P.firstPart i := by
  rw [rowLen_def]
  by_cases hi : i < P.numRows
  · exact ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨i, hi⟩
  · have h1 : P.rowConjugate.shape.rowLen i = 0 :=
      ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ _ (not_lt.mp hi)
    have h2 : P.firstPart i = 0 := by
      by_contra hnz; exact hi (firstPart_pos_iff.mp (Nat.pos_of_ne_zero hnz))
    rw [h1, h2]

@[simp] theorem rowConjugate_numRows (P : ColumnStrictShiftedPP) :
    P.rowConjugate.numRows = P.numRows := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have hgt' : P.numRows < P.rowConjugate.shape.numRows := by
      rwa [← numRows_def]
    have hdiag := ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mpr hgt'
    rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen, ← rowLen_def, rowConjugate_rowLen] at hdiag
    have hfp0 : P.firstPart P.numRows = 0 := by
      by_contra hnz; exact lt_irrefl _ (firstPart_pos_iff.mp (Nat.pos_of_ne_zero hnz))
    omega
  · rcases Nat.eq_zero_or_pos P.numRows with h0 | hpos; · omega
    have hlt : P.numRows - 1 < P.numRows := Nat.sub_lt hpos Nat.one_pos
    have hfp : 0 < P.firstPart (P.numRows - 1) := firstPart_pos_iff.mpr hlt
    have hdiag : (P.numRows - 1, P.numRows - 1) ∈ P.rowConjugate.shape := by
      rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen, ← rowLen_def, rowConjugate_rowLen]
      exact ⟨le_rfl, by omega⟩
    have hdiag_lt := ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mp hdiag
    rw [← numRows_def] at hdiag_lt; omega

@[simp] theorem rowConjugate_firstPart (P : ColumnStrictShiftedPP) (i : ℕ) :
    P.rowConjugate.firstPart i = P.rowLen i := by
  rw [firstPart_def, rowConjugate_entry, ite_eq_left le_rfl, Nat.sub_self]
  have hfilt : ((Finset.range (P.rowLen i)).filter fun r ↦ 0 < P.entry i (i + r)) =
      Finset.range (P.rowLen i) := Finset.filter_eq_self.mpr fun r hr ↦
    P.entry_pos (ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mpr ⟨Nat.le_add_right _ _, by
      rw [← rowLen_def]; exact Nat.add_lt_add_left (Finset.mem_range.mp hr) _⟩)
  rw [hfilt, Finset.card_range]

/-- Row-wise conjugation is an involution on `ColumnStrictShiftedPP`. -/
@[simp] theorem rowConjugate_rowConjugate (P : ColumnStrictShiftedPP) :
    P.rowConjugate.rowConjugate = P := by
  refine ext_entry fun i j ↦ ?_
  by_cases hij : i ≤ j
  · rw [rowConjugate_entry, ite_eq_left hij, rowConjugate_rowLen]
    have hfilt : ((Finset.range (P.firstPart i)).filter fun k ↦
        j - i < P.rowConjugate.entry i (i + k)) = Finset.range (P.entry i j) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      rw [rowConjugate_entry, ite_eq_left (Nat.le_add_right i k), Nat.add_sub_cancel_left]
      refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hk_lt ↦ ⟨hk_lt.trans_le (P.entry_le_firstPart i j), ?_⟩⟩
      · by_contra hle
        have hsub : ((Finset.range (P.rowLen i)).filter fun r ↦ k < P.entry i (i + r)) ⊆
            Finset.range (j - i) := fun r hr ↦ Finset.mem_range.mpr <| by
          rcases Finset.mem_filter.mp hr with ⟨hr_lt, hkr⟩
          by_contra hge
          have hm_r : (i, i + r) ∈ P.shape := ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mpr
            ⟨Nat.le_add_right _ _, by
              rw [← rowLen_def]; exact Nat.add_lt_add_left (Finset.mem_range.mp hr_lt) _⟩
          have hle_ej : P.entry i (i + r) ≤ P.entry i j :=
            P.row_weak hij (by omega : j ≤ i + r) hm_r
          omega
        have hc := Finset.card_le_card hsub; rw [Finset.card_range] at hc; omega
      · have hm_j : (i, j) ∈ P.shape := entry_pos_iff.mp (Nat.zero_lt_of_lt hk_lt)
        have hj_rl : j - i < P.rowLen i := by
          rw [rowLen_def]
          have := (ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mp hm_j).2; omega
        have hsub : Finset.range (j - i + 1) ⊆
            (Finset.range (P.rowLen i)).filter fun r ↦ k < P.entry i (i + r) := fun r hr ↦ by
          have hr_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hr_le.trans_lt hj_rl),
            hk_lt.trans_le (P.row_weak (Nat.le_add_right i r) (by omega : i + r ≤ j) hm_j)⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_range] at hc; omega
    rw [hfilt, Finset.card_range]
  · have hm1 : (i, j) ∉ P.rowConjugate.rowConjugate.shape := fun hm ↦
      hij (ShiftedYoungDiagram.mem_iff.mp hm).1
    have hm2 : (i, j) ∉ P.shape := fun hm ↦ hij (ShiftedYoungDiagram.mem_iff.mp hm).1
    rw [P.rowConjugate.rowConjugate.zeros hm1, P.zeros hm2]

/-- Row conjugation swaps class `k` and class `-k`. -/
theorem isClassCSSPP_rowConjugate {k : ℤ} {P : ColumnStrictShiftedPP} (hP : P.IsClassCSSPP k) :
    P.rowConjugate.IsClassCSSPP (-k) := by
  rw [isClassCSSPP_iff] at hP ⊢
  intro i hi
  rw [rowConjugate_numRows] at hi
  have hc := hP i hi
  rw [rowConjugate_firstPart, rowConjugate_rowLen]; omega

/-- Canonical involution bijection between class-`(-2)` CSSPPs and class-`2` CSSPPs. -/
def equivClassMinusTwoClassTwo :
    {P : ColumnStrictShiftedPP // P.IsClassCSSPP (-2)} ≃
      {Q : ColumnStrictShiftedPP // Q.IsClassCSSPP 2} where
  toFun P := ⟨P.1.rowConjugate, by simpa using isClassCSSPP_rowConjugate P.2⟩
  invFun Q := ⟨Q.1.rowConjugate, isClassCSSPP_rowConjugate Q.2⟩
  left_inv P := Subtype.ext P.1.rowConjugate_rowConjugate
  right_inv Q := Subtype.ext Q.1.rowConjugate_rowConjugate

end ColumnStrictShiftedPP

namespace BoundedClassCSSPP

/-- Row-conjugation bijection between class-`(-2)` CSSPPs with parts `≤ m` and class-`2` CSSPPs
with parts `≤ m + 2`. -/
def equivRowConjugate (m : ℕ) : BoundedClassCSSPP m (-2) ≃ BoundedClassCSSPP (m + 2) 2 where
  toFun P := ⟨P.1.rowConjugate,
    ⟨ColumnStrictShiftedPP.isBounded_iff_firstPart_zero_le.mpr <| by
       rw [ColumnStrictShiftedPP.rowConjugate_firstPart]
       have h := P.1.rowLen_zero_le_of_isClassCSSPP_of_isBounded P.2.2 P.2.1
       omega,
     by simpa using ColumnStrictShiftedPP.isClassCSSPP_rowConjugate P.2.2⟩⟩
  invFun Q := ⟨Q.1.rowConjugate,
    ⟨ColumnStrictShiftedPP.isBounded_iff_firstPart_zero_le.mpr <| by
       rw [ColumnStrictShiftedPP.rowConjugate_firstPart]
       have h := Q.1.rowLen_zero_le_of_isClassCSSPP_of_isBounded Q.2.2 Q.2.1
       omega,
     ColumnStrictShiftedPP.isClassCSSPP_rowConjugate Q.2.2⟩⟩
  left_inv P := Subtype.ext P.1.rowConjugate_rowConjugate
  right_inv Q := Subtype.ext Q.1.rowConjugate_rowConjugate

/-- For every `n ≥ 1`, row conjugation gives a bijection between class-`(-2)` CSSPPs with parts
`≤ n - 1` and class-`2` CSSPPs with parts `≤ n + 1` (Fischer–Konvalinka, Section 2). -/
def equivClassTwoOfGeOne {n : ℕ} (hn : 1 ≤ n) :
    BoundedClassCSSPP (n - 1) (-2) ≃ BoundedClassCSSPP (n + 1) 2 :=
  (equivRowConjugate (n - 1)).trans (Equiv.cast (by rw [show n - 1 + 2 = n + 1 by omega]))

end BoundedClassCSSPP

/-! ### Set-valued row-strict shifted plane partitions -/

/-- A **set-valued row-strict shifted plane partition** (`SetValuedRSSPP`) is a filling of a
`ShiftedYoungDiagram` by finite subsets of `ℕ` that are non-empty and consist of positive integers
on `shape` (and `∅` outside `shape`), strictly decreasing elementwise along rows and weakly
decreasing in cell maxima down columns (Fischer–Konvalinka, Section 4.4). -/
@[ext]
structure SetValuedRSSPP where
  /-- Underlying shifted Young diagram `shape : ShiftedYoungDiagram`. -/
  shape : ShiftedYoungDiagram
  /-- Finite-set entry at grid cell `(i, j)`, equal to `∅` outside `shape`. -/
  entry : ℕ → ℕ → Finset ℕ
  /-- Every cell inside `shape` carries a non-empty finite set. -/
  entry_nonempty' : ∀ ⦃i j : ℕ⦄, (i, j) ∈ shape → (entry i j).Nonempty
  /-- Every element of `entry i j` for `(i, j) ∈ shape` is positive. -/
  entry_pos' : ∀ ⦃i j x : ℕ⦄, (i, j) ∈ shape → x ∈ entry i j → 0 < x
  /-- Along each row, every element in a left cell strictly exceeds every element in a right
  cell. -/
  row_strict' : ∀ ⦃i j₁ j₂ x y : ℕ⦄,
    i ≤ j₁ → j₁ < j₂ → (i, j₂) ∈ shape → x ∈ entry i j₁ → y ∈ entry i j₂ → y < x
  /-- Down each column, the maximum of a bottom cell is at most the maximum of a top cell
  (expressed witness-wise as `∀ y ∈ entry i₂ j, ∃ x ∈ entry i₁ j, y ≤ x`). -/
  col_weak' : ∀ ⦃i₁ i₂ j y : ℕ⦄,
    i₁ < i₂ → (i₂, j) ∈ shape → y ∈ entry i₂ j → ∃ x ∈ entry i₁ j, y ≤ x
  /-- Outside `shape`, `entry i j = ∅`. -/
  empty_outside' : ∀ ⦃i j : ℕ⦄, (i, j) ∉ shape → entry i j = ∅

namespace SetValuedRSSPP

/-- Empty set-valued RSSPP on `⊥ : ShiftedYoungDiagram`. -/
def empty : SetValuedRSSPP :=
  ⟨⊥, fun _ _ ↦ ∅, fun _ _ h ↦ absurd h (ShiftedYoungDiagram.notMem_bot _),
    fun _ _ _ h _ ↦ absurd h (ShiftedYoungDiagram.notMem_bot _),
    fun _ _ _ _ _ _ _ h _ _ ↦ absurd h (ShiftedYoungDiagram.notMem_bot _),
    fun _ _ _ _ _ h _ ↦ absurd h (ShiftedYoungDiagram.notMem_bot _), fun _ _ _ ↦ rfl⟩

/-- `SetValuedRSSPP` is inhabited by `empty`. -/
instance instInhabited : Inhabited SetValuedRSSPP := ⟨empty⟩

@[simp] theorem empty_shape : empty.shape = ⊥ := (rfl)

@[simp] theorem empty_entry (i j : ℕ) : empty.entry i j = ∅ := (rfl)

theorem entry_nonempty (L : SetValuedRSSPP) {i j : ℕ} (h : (i, j) ∈ L.shape) :
    (L.entry i j).Nonempty := L.entry_nonempty' h

theorem empty_outside (L : SetValuedRSSPP) {i j : ℕ} (h : (i, j) ∉ L.shape) :
    L.entry i j = ∅ := L.empty_outside' h

@[simp, grind =] theorem entry_nonempty_iff {L : SetValuedRSSPP} {i j : ℕ} :
    (L.entry i j).Nonempty ↔ (i, j) ∈ L.shape :=
  ⟨fun hne ↦ by
      by_contra hnot; rw [L.empty_outside hnot] at hne; exact Finset.not_nonempty_empty hne,
    L.entry_nonempty⟩

/-- Two `SetValuedRSSPP`s are equal iff they agree on `entry` everywhere. -/
theorem ext_entry {L₁ L₂ : SetValuedRSSPP} (h : ∀ i j, L₁.entry i j = L₂.entry i j) : L₁ = L₂ :=
  SetValuedRSSPP.ext
    (SetLike.ext fun ⟨i, j⟩ ↦ by rw [← entry_nonempty_iff, ← entry_nonempty_iff, h i j])
    (funext fun i ↦ funext (h i))

/-- Maximum element of cell `(i, j)` of `L` for `(i, j) ∈ L.shape`. -/
def cellMax (L : SetValuedRSSPP) {i j : ℕ} (h : (i, j) ∈ L.shape) : ℕ :=
  (L.entry i j).max' (L.entry_nonempty h)

/-- Column weak-decrease of `SetValuedRSSPP` in terms of `Finset.max'`. -/
theorem cellMax_col_anti (L : SetValuedRSSPP) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (h₂ : (i₂, j) ∈ L.shape) :
    L.cellMax h₂ ≤ L.cellMax
      (L.shape.up_left_mem hi.le (hi.le.trans (ShiftedYoungDiagram.mem_iff.mp h₂).1) le_rfl h₂) :=
  Finset.max'_le _ _ _ fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := L.col_weak' hi h₂ hy
    exact hyx.trans (Finset.le_max' _ x hx)

/-- Strict decrease of `cellMax` along rows of a `SetValuedRSSPP`. -/
theorem cellMax_row_strict (L : SetValuedRSSPP) {i j₁ j₂ : ℕ} (hi : i ≤ j₁) (hj : j₁ < j₂)
    (h₂ : (i, j₂) ∈ L.shape) :
    L.cellMax h₂ < L.cellMax (L.shape.up_left_mem le_rfl hi hj.le h₂) :=
  L.row_strict' hi hj h₂
    (Finset.max'_mem _ (L.entry_nonempty (L.shape.up_left_mem le_rfl hi hj.le h₂)))
    (Finset.max'_mem _ (L.entry_nonempty h₂))

/-- Canonical embedding of ordinary `RowStrictShiftedPP` into singleton-valued `SetValuedRSSPP`. -/
def ofRSSPP (L : RowStrictShiftedPP) : SetValuedRSSPP where
  shape := L.shape
  entry i j := if (i, j) ∈ L.shape then {L.entry i j} else ∅
  entry_nonempty' _ _ h := by rw [ite_eq_left h]; exact Finset.singleton_nonempty _
  entry_pos' _ _ x h hx := by
    rw [ite_eq_left h, Finset.mem_singleton] at hx; exact hx ▸ L.entry_pos h
  row_strict' i j₁ j₂ x y hij₁ hj₁₂ hm₂ hx hy := by
    have hm₁ := L.shape.up_left_mem le_rfl hij₁ hj₁₂.le hm₂
    rw [ite_eq_left hm₁, Finset.mem_singleton] at hx
    rw [ite_eq_left hm₂, Finset.mem_singleton] at hy
    exact hx ▸ hy ▸ L.row_strict hij₁ hj₁₂ hm₂
  col_weak' i₁ i₂ j y hi₁₂ hm₂ hy := by
    have hm₁ := L.shape.up_left_mem hi₁₂.le
      (hi₁₂.le.trans (ShiftedYoungDiagram.mem_iff.mp hm₂).1) le_rfl hm₂
    rw [ite_eq_left hm₂, Finset.mem_singleton] at hy
    exact ⟨L.entry i₁ j, by rw [ite_eq_left hm₁]; exact Finset.mem_singleton_self _,
      hy ▸ L.col_weak hi₁₂.le hm₂⟩
  empty_outside' _ _ h := ite_eq_right h

@[simp] theorem ofRSSPP_shape (L : RowStrictShiftedPP) : (ofRSSPP L).shape = L.shape := (rfl)

/-- `SetValuedRSSPP` is nontrivial (`empty ≠ ofRSSPP singleOne`). -/
instance instNontrivial : Nontrivial SetValuedRSSPP :=
  ⟨⟨empty, ofRSSPP RowStrictShiftedPP.singleOne, fun h ↦ by
    have hc := congrArg (fun L ↦ L.shape.card) h
    simp only [empty_shape, ofRSSPP_shape, RowStrictShiftedPP.singleOne_shape,
      ShiftedYoungDiagram.card_bot, ShiftedYoungDiagram.card_singleCell] at hc
    omega⟩⟩

/-- Every element in every cell of `L` is at most `n` (equivalently `L.entry i j ⊆ Icc 1 n`). -/
def IsBounded (n : ℕ) (L : SetValuedRSSPP) : Prop :=
  ∀ i j x : ℕ, x ∈ L.entry i j → x ≤ n

@[simp, grind =] theorem isBounded_iff {n : ℕ} {L : SetValuedRSSPP} :
    L.IsBounded n ↔ ∀ i j x : ℕ, x ∈ L.entry i j → x ≤ n := Iff.rfl

/-- Taking cell maxima projects any `SetValuedRSSPP` onto its principal `RowStrictShiftedPP`. -/
def toRSSPP (L : SetValuedRSSPP) : RowStrictShiftedPP where
  shape := L.shape
  entry i j := if h : (i, j) ∈ L.shape then L.cellMax h else 0
  entry_pos' i j h := by
    rw [dite_eq_left h]; exact L.entry_pos' h (Finset.max'_mem _ (L.entry_nonempty h))
  row_strict' i j₁ j₂ hij₁ hj₁₂ hm₂ := by
    rw [dite_eq_left hm₂, dite_eq_left (L.shape.up_left_mem le_rfl hij₁ hj₁₂.le hm₂)]
    exact L.cellMax_row_strict hij₁ hj₁₂ hm₂
  col_weak' i₁ i₂ j hi₁₂ hm₂ := by
    rw [dite_eq_left hm₂, dite_eq_left
      (L.shape.up_left_mem hi₁₂.le (hi₁₂.le.trans (ShiftedYoungDiagram.mem_iff.mp hm₂).1) le_rfl
        hm₂)]
    exact L.cellMax_col_anti hi₁₂ hm₂
  zeros' _ _ h := dite_eq_right h

@[simp] theorem toRSSPP_entry (L : SetValuedRSSPP) (i j : ℕ) :
    L.toRSSPP.entry i j = if h : (i, j) ∈ L.shape then L.cellMax h else 0 := (rfl)

theorem toRSSPP_isBounded {n : ℕ} {L : SetValuedRSSPP} (hL : L.IsBounded n) :
    L.toRSSPP.IsBounded n :=
  RowStrictShiftedPP.isBounded_iff.mpr fun i j ↦ by
    rw [toRSSPP_entry]; split_ifs with h
    · exact hL i j _ (Finset.max'_mem _ (L.entry_nonempty h))
    · exact Nat.zero_le n

theorem cell_lt_of_isBounded {n : ℕ} {L : SetValuedRSSPP} (hL : L.IsBounded n) {i j : ℕ}
    (h : (i, j) ∈ L.shape) : i < n ∧ j < n :=
  L.toRSSPP.cell_lt_of_isBounded (toRSSPP_isBounded hL) h

end SetValuedRSSPP

/-- Set-valued row-strict shifted plane partitions with all entries in `{1, …, n}`. -/
abbrev BoundedSetValuedRSSPP (n : ℕ) : Type := {L : SetValuedRSSPP // L.IsBounded n}

namespace BoundedSetValuedRSSPP

/-- Grid predicate characterizing `Fin n → Fin n → Finset (Fin n)` set tables arising from
`BoundedSetValuedRSSPP n`. -/
def IsSetRSSPPTable (n : ℕ) (G : Fin n → Fin n → Finset (Fin n)) : Prop :=
  (∀ i j : Fin n, j.val < i.val → G i j = ∅) ∧
  (∀ i j₁ j₂ : Fin n, i.val ≤ j₁.val → j₁.val < j₂.val → (G i j₂).Nonempty →
    (G i j₁).Nonempty ∧ ∀ x ∈ G i j₁, ∀ y ∈ G i j₂, y.val < x.val) ∧
  (∀ i₁ i₂ j : Fin n, i₁.val < i₂.val → i₁.val ≤ j.val → (G i₂ j).Nonempty →
    ∀ y ∈ G i₂ j, ∃ x ∈ G i₁ j, y.val ≤ x.val)

theorem isSetRSSPPTable_iff {n : ℕ} {G : Fin n → Fin n → Finset (Fin n)} :
    IsSetRSSPPTable n G ↔
      (∀ i j : Fin n, j.val < i.val → G i j = ∅) ∧
      (∀ i j₁ j₂ : Fin n, i.val ≤ j₁.val → j₁.val < j₂.val → (G i j₂).Nonempty →
        (G i j₁).Nonempty ∧ ∀ x ∈ G i j₁, ∀ y ∈ G i j₂, y.val < x.val) ∧
      (∀ i₁ i₂ j : Fin n, i₁.val < i₂.val → i₁.val ≤ j.val → (G i₂ j).Nonempty →
        ∀ y ∈ G i₂ j, ∃ x ∈ G i₁ j, y.val ≤ x.val) := Iff.rfl

/-- Constructive decidability of `BoundedSetValuedRSSPP.IsSetRSSPPTable`. -/
instance instDecidableIsSetRSSPPTable (n : ℕ) (G : Fin n → Fin n → Finset (Fin n)) :
    Decidable (IsSetRSSPPTable n G) :=
  decidable_of_iff
    ((∀ i j : Fin n, j.val < i.val → (G i j).card = 0) ∧
      (∀ i j₁ j₂ : Fin n, i.val ≤ j₁.val → j₁.val < j₂.val → 0 < (G i j₂).card →
        0 < (G i j₁).card ∧
          ((G i j₁).filter fun x ↦
            0 < ((G i j₂).filter fun y ↦ ¬ (y.val < x.val)).card).card = 0) ∧
      (∀ i₁ i₂ j : Fin n, i₁.val < i₂.val → i₁.val ≤ j.val → 0 < (G i₂ j).card →
        ((G i₂ j).filter fun y ↦
          ((G i₁ j).filter fun x ↦ y.val ≤ x.val).card = 0).card = 0)) <| by
    simp only [isSetRSSPPTable_iff, Finset.card_eq_zero, Finset.card_pos,
      Finset.filter_eq_empty_iff, Finset.filter_nonempty_iff]
    grind

/-- Equivalence between `BoundedSetValuedRSSPP n` and valid `Fin n → Fin n → Finset (Fin n)`
tables. -/
def equivSetTable (n : ℕ) :
    BoundedSetValuedRSSPP n ≃ {G : Fin n → Fin n → Finset (Fin n) // IsSetRSSPPTable n G} where
  toFun L :=
    ⟨fun i j ↦ Finset.univ.filter fun k : Fin n ↦ k.val + 1 ∈ L.1.entry i.val j.val,
     ⟨fun i j hji ↦ Finset.filter_eq_empty_iff.mpr fun _ _ hk ↦ by
        have hm := SetValuedRSSPP.entry_nonempty_iff.mp ⟨_, hk⟩
        have := (ShiftedYoungDiagram.mem_iff.mp hm).1; omega,
      fun i j₁ j₂ hij₁ hj₁₂ ⟨_, hk₂⟩ ↦ by
        have hm₂ := SetValuedRSSPP.entry_nonempty_iff.mp ⟨_, (Finset.mem_filter.mp hk₂).2⟩
        have hm₁ := L.1.shape.up_left_mem le_rfl hij₁ hj₁₂.le hm₂
        obtain ⟨v₁, hv₁⟩ := L.1.entry_nonempty hm₁
        have hp₁ := L.1.entry_pos' hm₁ hv₁; have hb₁ := L.2 i.val j₁.val v₁ hv₁
        refine ⟨⟨⟨v₁ - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [Nat.sub_add_cancel hp₁] using hv₁⟩⟩, fun x hx y hy ↦ ?_⟩
        exact Nat.lt_of_add_lt_add_right
          (L.1.row_strict' hij₁ hj₁₂ hm₂ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2),
      fun i₁ i₂ j hi₁₂ _ ⟨_, hk₂⟩ y hy ↦ by
        have hm₂ := SetValuedRSSPP.entry_nonempty_iff.mp ⟨_, (Finset.mem_filter.mp hk₂).2⟩
        have hm₁ := L.1.shape.up_left_mem hi₁₂.le
          (hi₁₂.le.trans (ShiftedYoungDiagram.mem_iff.mp hm₂).1) le_rfl hm₂
        obtain ⟨v₁, hv₁, hle⟩ := L.1.col_weak' hi₁₂ hm₂ (Finset.mem_filter.mp hy).2
        have hp₁ := L.1.entry_pos' hm₁ hv₁; have hb₁ := L.2 i₁.val j.val v₁ hv₁
        exact ⟨⟨v₁ - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [Nat.sub_add_cancel hp₁] using hv₁⟩, by dsimp; omega⟩⟩⟩
  invFun G :=
    let maxTab : Fin n → Fin n → Fin (n + 1) := fun i j ↦
      if h : (G.1 i j).Nonempty then ⟨((G.1 i j).max' h).val + 1,
        Nat.succ_lt_succ ((G.1 i j).max' h).isLt⟩ else 0
    have hG := isSetRSSPPTable_iff.mp G.2
    have hmax : BoundedRSSPP.IsRSSPPTable n maxTab :=
      BoundedRSSPP.isRSSPPTable_iff.mpr
        ⟨fun i j hji ↦ by
           dsimp [maxTab]
           rw [dite_eq_right (by rw [hG.1 i j hji]; exact Finset.not_nonempty_empty)]
           rfl,
         fun i j₁ j₂ hij₁ hj₁₂ hpos ↦ by
           dsimp [maxTab] at hpos ⊢
           have h₂ : (G.1 i j₂).Nonempty := by
             by_contra hn; rw [dite_eq_right hn] at hpos; exact lt_irrefl 0 hpos
           rcases hG.2.1 i j₁ j₂ hij₁ hj₁₂ h₂ with ⟨h₁, hlt⟩
           rw [dite_eq_left h₂, dite_eq_left h₁]
           exact Nat.succ_lt_succ (hlt _ (Finset.max'_mem _ h₁) _ (Finset.max'_mem _ h₂)),
         fun i₁ i₂ j hi₁₂ hij hpos ↦ by
           dsimp [maxTab] at hpos ⊢
           have h₂ : (G.1 i₂ j).Nonempty := by
             by_contra hn; rw [dite_eq_right hn] at hpos; exact lt_irrefl 0 hpos
           obtain ⟨x, hx, hle⟩ := hG.2.2 i₁ i₂ j hi₁₂ hij h₂ _ (Finset.max'_mem _ h₂)
           have h₁ : (G.1 i₁ j).Nonempty := ⟨x, hx⟩
           rw [dite_eq_left h₂, dite_eq_left h₁]
           exact Nat.succ_le_succ (hle.trans (Finset.le_max' _ x hx))⟩
    let R := (BoundedRSSPP.equivTable n).symm ⟨maxTab, hmax⟩
    have hmR : ∀ i j : ℕ, (i, j) ∈ R.1.shape ↔
        ∃ hi : i < n, ∃ hj : j < n, (G.1 ⟨i, hi⟩ ⟨j, hj⟩).Nonempty := fun i j ↦ by
      rw [← RowStrictShiftedPP.entry_pos_iff]
      dsimp only [R]; rw [BoundedRSSPP.equivTable_symm_entry]
      split_ifs with hi hj
      · dsimp [maxTab]; split_ifs with hne
        · exact ⟨fun _ ↦ ⟨hi, hj, hne⟩, fun _ ↦ Nat.succ_pos _⟩
        · exact ⟨fun hp ↦ absurd hp (lt_irrefl 0), fun ⟨_, _, h⟩ ↦ absurd h hne⟩
      · exact ⟨fun hp ↦ absurd hp (lt_irrefl 0), fun ⟨_, hj', _⟩ ↦ absurd hj' hj⟩
      · exact ⟨fun hp ↦ absurd hp (lt_irrefl 0), fun ⟨hi', _, _⟩ ↦ absurd hi' hi⟩
    ⟨{ shape := R.1.shape
       entry := fun i j ↦ if hi : i < n then if hj : j < n then
         (G.1 ⟨i, hi⟩ ⟨j, hj⟩).image (fun k : Fin n ↦ k.val + 1) else ∅ else ∅
       entry_nonempty' := fun i j hm ↦ by
         rcases (hmR i j).mp hm with ⟨hi, hj, hne⟩
         rw [dite_eq_left hi, dite_eq_left hj]; exact hne.image _
       entry_pos' := fun i j v hm hv ↦ by
         rcases (hmR i j).mp hm with ⟨hi, hj, _⟩
         rw [dite_eq_left hi, dite_eq_left hj, Finset.mem_image] at hv
         rcases hv with ⟨k, -, rfl⟩; exact Nat.succ_pos k.val
       row_strict' := fun i j₁ j₂ u v hij₁ hj₁₂ hm₂ hu hv ↦ by
         rcases (hmR i j₂).mp hm₂ with ⟨hi, hj₂, hne₂⟩; have hj₁ := hj₁₂.trans hj₂
         rw [dite_eq_left hi, dite_eq_left hj₁, Finset.mem_image] at hu
         rw [dite_eq_left hi, dite_eq_left hj₂, Finset.mem_image] at hv
         rcases hu with ⟨k₁, hk₁, rfl⟩; rcases hv with ⟨k₂, hk₂, rfl⟩
         exact Nat.succ_lt_succ ((hG.2.1 ⟨i, hi⟩ ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hij₁ hj₁₂ hne₂).2 _ hk₁ _ hk₂)
       col_weak' := fun i₁ i₂ j v hi₁₂ hm₂ hv ↦ by
         rcases (hmR i₂ j).mp hm₂ with ⟨hi₂, hj, hne₂⟩
         have hi₁ := hi₁₂.trans hi₂
         have hi₁j := hi₁₂.le.trans (ShiftedYoungDiagram.mem_iff.mp hm₂).1
         rw [dite_eq_left hi₂, dite_eq_left hj, Finset.mem_image] at hv
         rcases hv with ⟨k₂, hk₂, rfl⟩
         obtain ⟨k₁, hk₁, hle⟩ := hG.2.2 ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ⟨j, hj⟩ hi₁₂ hi₁j hne₂ _ hk₂
         exact ⟨k₁.val + 1, by
           rw [dite_eq_left hi₁, dite_eq_left hj]
           exact Finset.mem_image.mpr ⟨k₁, hk₁, rfl⟩, Nat.succ_le_succ hle⟩
       empty_outside' := fun i j hm ↦ by
         by_cases hi : i < n
         · rw [dite_eq_left hi]; by_cases hj : j < n
           · rw [dite_eq_left hj, Finset.image_eq_empty]; by_contra hne
             exact hm ((hmR i j).mpr ⟨hi, hj, Finset.nonempty_iff_ne_empty.mpr hne⟩)
           · exact dite_eq_right hj
         · exact dite_eq_right hi },
     SetValuedRSSPP.isBounded_iff.mpr fun i j v hv ↦ by
       dsimp only at hv; split_ifs at hv with hi hj
       · rcases Finset.mem_image.mp hv with ⟨k, -, rfl⟩; exact k.isLt
       · exact absurd hv (Finset.notMem_empty v)
       · exact absurd hv (Finset.notMem_empty v)⟩
  left_inv L := Subtype.ext <| SetValuedRSSPP.ext_entry fun i j ↦ by
    dsimp only; split_ifs with hi hj
    · ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨k, hk, hkx⟩ ↦ hkx ▸ hk, fun hx ↦ ?_⟩
      have hm := SetValuedRSSPP.entry_nonempty_iff.mp ⟨x, hx⟩
      have hp := L.1.entry_pos' hm hx; have hb := SetValuedRSSPP.isBounded_iff.mp L.2 i j x hx
      exact ⟨⟨x - 1, by omega⟩, by simpa [Nat.sub_add_cancel hp] using hx, by dsimp; omega⟩
    · symm; exact L.1.empty_outside fun hm ↦ hj (L.1.cell_lt_of_isBounded L.2 hm).2
    · symm; exact L.1.empty_outside fun hm ↦ hi (L.1.cell_lt_of_isBounded L.2 hm).1
  right_inv G := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    ext k; dsimp only
    rw [Finset.mem_filter, dite_eq_left i.isLt, dite_eq_left j.isLt, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    exact ⟨fun ⟨m, hm, hmk⟩ ↦ Fin.ext (Nat.succ.inj hmk) ▸ hm, fun hk ↦ ⟨k, hk, rfl⟩⟩

/-- Decidable equality on `BoundedSetValuedRSSPP n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (BoundedSetValuedRSSPP n) :=
  Equiv.decidableEq (equivSetTable n)

/-- Finite-type instance on `BoundedSetValuedRSSPP n`. -/
instance instFintype (n : ℕ) : Fintype (BoundedSetValuedRSSPP n) :=
  Fintype.ofEquiv _ (equivSetTable n).symm

end BoundedSetValuedRSSPP

end
