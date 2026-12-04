module

public import PaperLib.Combinatorics.Young.ShiftedPlanePartition
public import PaperLib.Order.MobiusInversion.DifferentialPoset.Basic

import Mathlib.Data.List.Sort

/-!
# Boundary Alternation, the Octant Poset, and Shifted Young's Lattice

This module develops the boundary geometry of ordinary and shifted Young diagrams, the **octant
poset** `PaperLib.Order.Octant`, the order isomorphism
`ShiftedYoungDiagram ≃o PaperLib.FinLowerSet PaperLib.Order.Octant`, the shifted differential
weight balance, its uniqueness theorem, and the non-differentiality of `ShiftedYoungDiagram`:

1. **Unshifted boundary alternation (`PaperLib.YoungDiagram`)**: computable NE-to-SW ordered lists
   `PaperLib.YoungDiagram.cornersList` and `PaperLib.YoungDiagram.addablesList` sorted strictly by
   increasing row and decreasing column, `Equiv`s with `μ.corners` and `μ.addables`, endpoints
   `(0, μ.rowLen 0)` and `(μ.colLen 0, 0)`, length excess
   `(addablesList μ).length = (cornersList μ).length + 1`, and exact column/row interleaving
   `aᵢ.2 = dᵢ.2 + 1`, `aᵢ₊₁.1 = dᵢ.1 + 1`.
2. **Octant poset (`PaperLib.Order.Octant`)**: dedicated structure `PaperLib.Order.Octant`
   (`row ≤ col`) with computable `DecidableEq`, `PartialOrder`, `OrderBot`,
   `LocallyFiniteOrderBot`, `toProd : Octant ↪o ℕ × ℕ`, `unique_isMin`, computable
   `insertionPoints`, and `shiftedWeight`.
3. **Shifted Young's lattice and boundary alternation (`PaperLib.ShiftedYoungDiagram`)**:
   computable order isomorphism `orderIsoFinLowerSet : ShiftedYoungDiagram ≃o FinLowerSet Octant`,
   computable `IsCorner`, `corners`, `IsAddable`, `addables`, `addCell`, `erase` with row-length
   and column-length characterizations, `IsLastPartOne`, and ordered lists `cornersList`,
   `addablesList` establishing the exact two-case boundary alternation (Stanley 1990, Fomin 1994,
   Sagan 1987, Worley 1984).
4. **Shifted weight equation, uniqueness, and non-differentiality**:
   `PaperLib.ShiftedYoungDiagram.sum_shiftedWeight_addables_eq`,
   `PaperLib.Order.Octant.sum_shiftedWeight_insertionPoints_eq`, uniqueness over `ℤ` and `ℕ`
   (`PaperLib.Order.Octant.shiftedWeight_unique_int`,
   `PaperLib.Order.Octant.shiftedWeight_unique`), and
   `PaperLib.ShiftedYoungDiagram.not_isDifferentialPoset`.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.YoungDiagram.cornersList`, `PaperLib.YoungDiagram.addablesList`,
  `PaperLib.YoungDiagram.cornersListEquiv`, `PaperLib.YoungDiagram.addablesListEquiv`,
  `PaperLib.YoungDiagram.length_addablesList`, `PaperLib.YoungDiagram.head!_addablesList`,
  `PaperLib.YoungDiagram.getLast!_addablesList`,
  `PaperLib.YoungDiagram.addablesList_snd_eq_cornersList_snd_add_one`,
  `PaperLib.YoungDiagram.addablesList_succ_fst_eq_cornersList_fst_add_one`
- `PaperLib.Order.Octant`, `PaperLib.Order.Octant.toProd`, `PaperLib.Order.Octant.unique_isMin`,
  `PaperLib.Order.Octant.insertionPoints`, `PaperLib.Order.Octant.shiftedWeight`,
  `PaperLib.Order.Octant.shiftedWeightOne`
- `PaperLib.ShiftedYoungDiagram.orderIsoFinLowerSet`, `PaperLib.ShiftedYoungDiagram.IsCorner`,
  `PaperLib.ShiftedYoungDiagram.corners`, `PaperLib.ShiftedYoungDiagram.IsAddable`,
  `PaperLib.ShiftedYoungDiagram.addables`, `PaperLib.ShiftedYoungDiagram.addCell`,
  `PaperLib.ShiftedYoungDiagram.erase`, `PaperLib.ShiftedYoungDiagram.IsLastPartOne`,
  `PaperLib.ShiftedYoungDiagram.cornersList`, `PaperLib.ShiftedYoungDiagram.addablesList`,
  `PaperLib.ShiftedYoungDiagram.cornersListEquiv`, `PaperLib.ShiftedYoungDiagram.addablesListEquiv`
- `PaperLib.ShiftedYoungDiagram.shiftedCellWeight`,
  `PaperLib.ShiftedYoungDiagram.sum_shiftedWeight_addables_eq`,
  `PaperLib.Order.Octant.sum_shiftedWeight_insertionPoints_eq`,
  `PaperLib.Order.Octant.shiftedWeight_unique_int`, `PaperLib.Order.Octant.shiftedWeight_unique`,
  `PaperLib.ShiftedYoungDiagram.not_isDifferentialPoset`
-/

public section

namespace PaperLib

/-! ### Private Helpers for Antitone Boundary Drop-Indices -/

private def dropRows (N : ℕ) (f : ℕ → ℕ) : List ℕ :=
  (List.range N).filter fun r ↦ decide (f (r + 1) < f r)

private lemma mem_dropRows {N : ℕ} {f : ℕ → ℕ} {r : ℕ} :
    r ∈ dropRows N f ↔ r < N ∧ f (r + 1) < f r := by simp [dropRows]

private lemma pairwise_lt_dropRows (N : ℕ) (f : ℕ → ℕ) : (dropRows N f).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private lemma dropRows_getElem_lt {N : ℕ} {f : ℕ → ℕ} {i j : ℕ}
    (hi : i < (dropRows N f).length) (hj : j < (dropRows N f).length) (hij : i < j) :
    (dropRows N f)[i] < (dropRows N f)[j] :=
  List.pairwise_iff_getElem.mp (pairwise_lt_dropRows N f) i j hi hj hij

private lemma eq_of_forall_not_mem_dropRows {N : ℕ} {f : ℕ → ℕ}
    (hanti : ∀ k < N, f (k + 1) ≤ f k) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N)
    (h : ∀ k, a ≤ k → k < b → k ∉ dropRows N f) : f b = f a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hmN := Nat.lt_of_succ_le hb
    have hge : f m ≤ f (m + 1) := not_lt.mp fun hlt ↦
      h m hm (Nat.lt_add_one m) (mem_dropRows.mpr ⟨hmN, hlt⟩)
    rw [le_antisymm (hanti m hmN) hge,
      ih (Nat.le_of_lt hmN) fun k h1 h2 ↦ h k h1 (Nat.lt_succ_of_lt h2)]

private lemma list_getLast!_eq_getLast {α : Type*} [Inhabited α] (l : List α) (h : l ≠ []) :
    l.getLast! = l.getLast h := by
  cases l with | nil => exact absurd rfl h | cons _ _ => rfl

private lemma getLast!_cons_map_dropRows {N v : ℕ} {f : ℕ → ℕ}
    (h0 : N = 0 → f 0 = v) (hN : f N = v) (hlast : 0 < N → N - 1 ∈ dropRows N f) :
    ((0, f 0) :: (dropRows N f).map fun r ↦ (r + 1, f (r + 1))).getLast! = (N, v) := by
  cases h : dropRows N f with
  | nil =>
    have hN0 : N = 0 := by
      by_contra hne; have hm := hlast (Nat.pos_of_ne_zero hne); rw [h] at hm
      exact List.not_mem_nil hm
    simp [hN0, h0 hN0]
  | cons r rs =>
    have hne : dropRows N f ≠ [] := by rw [h]; exact List.cons_ne_nil _ _
    have hpos : 0 < N := by have := (mem_dropRows.mp (List.getLast_mem hne)).1; omega
    have hgl : (r :: rs).getLast (List.cons_ne_nil r rs) = N - 1 := by
      have hlt := (mem_dropRows.mp (List.getLast_mem hne)).1
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (hlast hpos)
      have heq : (dropRows N f).getLast hne = N - 1 := by
        rw [List.getLast_eq_getElem] at hlt ⊢
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with rfl | hjl
        · exact hjeq
        · have := dropRows_getElem_lt hj
            (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) hjl; omega
      simpa [h] using heq
    have hmne : ((r :: rs).map fun r ↦ (r + 1, f (r + 1))) ≠ [] := List.cons_ne_nil _ _
    rw [list_getLast!_eq_getLast _ (List.cons_ne_nil _ _), List.getLast_cons hmne,
      List.getLast_map hmne, hgl, Nat.sub_add_cancel hpos, hN]

private def listEquivFinset (l : List (ℕ × ℕ)) (s : Finset (ℕ × ℕ))
    (hn : l.Nodup) (hm : ∀ c, c ∈ l ↔ c ∈ s) : Fin l.length ≃ s where
  toFun i := ⟨l[i.1], (hm _).mp (List.getElem_mem i.2)⟩
  invFun c := ⟨l.idxOf c.1, List.idxOf_lt_length_iff.mpr ((hm _).mpr c.2)⟩
  left_inv i := Fin.ext (hn.idxOf_getElem i.1 i.2)
  right_inv c := Subtype.ext (List.getElem_idxOf _)

/-! ### 1. Unshifted Boundary Alternation -/

namespace YoungDiagram

open _root_.YoungDiagram (mem_corners mem_addables mem_iff_lt_colLen mem_iff_lt_rowLen
  rowLen_eq_zero_of_colLen_le)

/-- Ordered NE-to-SW list of corners of `μ`. -/
def cornersList (μ : YoungDiagram) : List (ℕ × ℕ) :=
  ((List.range (μ.colLen 0)).map fun r ↦ (r, μ.rowLen r - 1)).filter fun c ↦ decide (μ.IsCorner c)
theorem cornersList_def (μ : YoungDiagram) :
    cornersList μ = ((List.range (μ.colLen 0)).map fun r ↦ (r, μ.rowLen r - 1)).filter
      fun c ↦ decide (μ.IsCorner c) := by rfl

/-- Ordered NE-to-SW list of addable cells of `μ`. -/
def addablesList (μ : YoungDiagram) : List (ℕ × ℕ) :=
  ((List.range (μ.colLen 0 + 1)).map fun r ↦ (r, μ.rowLen r)).filter fun c ↦ decide (μ.IsAddable c)
theorem addablesList_def (μ : YoungDiagram) :
    addablesList μ = ((List.range (μ.colLen 0 + 1)).map fun r ↦ (r, μ.rowLen r)).filter
      fun c ↦ decide (μ.IsAddable c) := by rfl

private lemma cornersList_eq_map (μ : YoungDiagram) :
    cornersList μ = (dropRows (μ.colLen 0) μ.rowLen).map fun r ↦ (r, μ.rowLen r - 1) := by
  rw [cornersList_def, dropRows, List.filter_map]; congr 1
  apply List.filter_congr; intro r _; simp [Function.comp, isCorner_iff_rowLen_drop]

private lemma addablesList_eq_cons_map (μ : YoungDiagram) :
    addablesList μ =
      (0, μ.rowLen 0) ::
        (dropRows (μ.colLen 0) μ.rowLen).map fun r ↦ (r + 1, μ.rowLen (r + 1)) := by
  rw [addablesList_def, List.range_succ_eq_map, List.map_cons, List.filter_cons,
    decide_eq_true (isAddable_zero_iff.mpr rfl)]
  simp only [↓reduceIte, List.map_map, List.filter_map, dropRows]
  congr 2; apply List.filter_congr; intro r _; simp [Function.comp, isAddable_succ_iff]

@[simp, grind =] theorem mem_cornersList {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ cornersList μ ↔ c ∈ μ.corners := by
  rw [cornersList_eq_map, mem_corners, List.mem_map]
  refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ isCorner_iff_rowLen_drop.mpr ⟨(mem_dropRows.mp hr).2, rfl⟩,
    fun hc ↦ ?_⟩
  rcases c with ⟨i, j⟩; have hcor := isCorner_iff_rowLen_drop.mp hc
  exact ⟨i, mem_dropRows.mpr ⟨hc.fst_lt_colLen_zero, hcor.1⟩, congrArg (i, ·) hcor.2.symm⟩

@[simp, grind =] theorem mem_addablesList {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ addablesList μ ↔ c ∈ μ.addables := by
  rw [addablesList_eq_cons_map, mem_addables, List.mem_cons, List.mem_map]
  refine ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ isAddable_zero_iff.mpr rfl)
    fun ⟨r, hr, h'⟩ ↦ h' ▸ isAddable_succ_iff.mpr ⟨(mem_dropRows.mp hr).2, rfl⟩, fun hc ↦ ?_⟩
  rcases c with ⟨_ | r, j⟩
  · exact Or.inl (congrArg (0, ·) (isAddable_zero_iff.mp hc))
  · have hs := isAddable_succ_iff.mp hc
    have hr : r < μ.colLen 0 := by rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]; omega
    exact Or.inr ⟨r, mem_dropRows.mpr ⟨hr, hs.1⟩, congrArg (r + 1, ·) hs.2.symm⟩

/-- `cornersList μ` is sorted by strictly increasing row index. -/
theorem pairwise_fst_lt_cornersList (μ : YoungDiagram) :
    (cornersList μ).Pairwise (·.1 < ·.1) := by
  rw [cornersList_eq_map, List.pairwise_map]; exact pairwise_lt_dropRows _ _

/-- `cornersList μ` is sorted by strictly decreasing column index. -/
theorem pairwise_snd_gt_cornersList (μ : YoungDiagram) :
    (cornersList μ).Pairwise (·.2 > ·.2) := by
  rw [cornersList_eq_map, List.pairwise_map]
  refine (pairwise_lt_dropRows _ _).imp_of_mem fun {r₁ r₂} hr₁ hr₂ hlt ↦ ?_
  have := (mem_dropRows.mp hr₁).2; have := (mem_dropRows.mp hr₂).2
  have := μ.rowLen_anti (r₁ + 1) r₂ hlt; change μ.rowLen r₂ - 1 < μ.rowLen r₁ - 1; omega

/-- `addablesList μ` is sorted by strictly increasing row index. -/
theorem pairwise_fst_lt_addablesList (μ : YoungDiagram) :
    (addablesList μ).Pairwise (·.1 < ·.1) := by
  rw [addablesList_eq_cons_map, List.pairwise_cons, List.pairwise_map]
  exact ⟨fun c hc ↦ let ⟨r, _, hr⟩ := List.mem_map.mp hc; hr ▸ Nat.succ_pos r,
    (pairwise_lt_dropRows _ _).imp Nat.succ_lt_succ⟩

/-- `addablesList μ` is sorted by strictly decreasing column index. -/
theorem pairwise_snd_gt_addablesList (μ : YoungDiagram) :
    (addablesList μ).Pairwise (·.2 > ·.2) := by
  rw [addablesList_eq_cons_map, List.pairwise_cons, List.pairwise_map]
  refine ⟨fun c hc ↦ ?_, (pairwise_lt_dropRows _ _).imp_of_mem fun {r₁ r₂} _ hr₂ hlt ↦ ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    have := (mem_dropRows.mp hr).2; have := μ.rowLen_anti 0 r (Nat.zero_le r)
    change μ.rowLen (r + 1) < μ.rowLen 0; omega
  · have := (mem_dropRows.mp hr₂).2; have := μ.rowLen_anti (r₁ + 1) r₂ hlt
    change μ.rowLen (r₂ + 1) < μ.rowLen (r₁ + 1); omega

theorem nodup_cornersList (μ : YoungDiagram) : (cornersList μ).Nodup :=
  (pairwise_fst_lt_cornersList μ).imp fun h heq ↦ (ne_of_lt h) (congrArg Prod.fst heq)
theorem nodup_addablesList (μ : YoungDiagram) : (addablesList μ).Nodup :=
  (pairwise_fst_lt_addablesList μ).imp fun h heq ↦ (ne_of_lt h) (congrArg Prod.fst heq)
@[simp] theorem toFinset_cornersList (μ : YoungDiagram) :
    (cornersList μ).toFinset = μ.corners := by
  ext c; rw [List.mem_toFinset, mem_cornersList]
@[simp] theorem toFinset_addablesList (μ : YoungDiagram) :
    (addablesList μ).toFinset = μ.addables := by ext c; rw [List.mem_toFinset, mem_addablesList]
@[simp] theorem length_cornersList (μ : YoungDiagram) :
    (cornersList μ).length = μ.corners.card := by
  rw [← toFinset_cornersList, List.toFinset_card_of_nodup (nodup_cornersList μ)]
@[simp] theorem length_addablesList_eq_card (μ : YoungDiagram) :
    (addablesList μ).length = μ.addables.card := by
  rw [← toFinset_addablesList, List.toFinset_card_of_nodup (nodup_addablesList μ)]
/-- Unshifted boundary excess: `addablesList μ` has one more entry than `cornersList μ`. -/
theorem length_addablesList (μ : YoungDiagram) :
    (addablesList μ).length = (cornersList μ).length + 1 := by
  rw [addablesList_eq_cons_map, cornersList_eq_map, List.length_cons, List.length_map,
    List.length_map]
theorem addablesList_ne_nil (μ : YoungDiagram) : addablesList μ ≠ [] := by
  rw [addablesList_eq_cons_map]; exact List.cons_ne_nil _ _
@[simp] theorem head!_addablesList (μ : YoungDiagram) :
    (addablesList μ).head! = (0, μ.rowLen 0) := by
  rw [addablesList_eq_cons_map]; rfl

theorem getLast!_addablesList (μ : YoungDiagram) :
    (addablesList μ).getLast! = (μ.colLen 0, 0) := by
  rw [addablesList_eq_cons_map]
  refine getLast!_cons_map_dropRows (fun h0 ↦ ?_) (rowLen_eq_zero_of_colLen_le le_rfl) fun hpos ↦ ?_
  · by_contra hne
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)); omega
  · refine mem_dropRows.mpr ⟨Nat.sub_lt hpos Nat.one_pos, ?_⟩
    rw [Nat.sub_add_cancel hpos, rowLen_eq_zero_of_colLen_le le_rfl,
      ← mem_iff_lt_rowLen, mem_iff_lt_colLen]
    exact Nat.sub_lt hpos Nat.one_pos

/-- **Unshifted boundary alternation (column step)**: `aᵢ.2 = dᵢ.2 + 1`. -/
theorem addablesList_snd_eq_cornersList_snd_add_one (μ : YoungDiagram) {i : ℕ}
    (hi : i < (cornersList μ).length) :
    ((addablesList μ)[i]'(by rw [length_addablesList]; omega)).2 = (cornersList μ)[i].2 + 1 := by
  have hi' : i < (dropRows (μ.colLen 0) μ.rowLen).length := by
    simpa [cornersList_eq_map] using hi
  have hpos : 0 < μ.rowLen (dropRows (μ.colLen 0) μ.rowLen)[i] := by
    have := (mem_dropRows.mp (List.getElem_mem hi')).2; omega
  have hanti : ∀ k < μ.colLen 0, μ.rowLen (k + 1) ≤ μ.rowLen k :=
    fun k _ ↦ μ.rowLen_anti k (k + 1) (Nat.le_succ k)
  have hcor : (cornersList μ)[i].2 = μ.rowLen (dropRows (μ.colLen 0) μ.rowLen)[i] - 1 := by
    simp [cornersList_eq_map]
  rw [hcor, Nat.sub_add_cancel hpos]
  cases i with
  | zero =>
    have hadd : ((addablesList μ)[0]'(by rw [length_addablesList]; omega)).2 = μ.rowLen 0 := by
      simp [addablesList_eq_cons_map]
    rw [hadd]
    have hlt0 := (mem_dropRows.mp (List.getElem_mem hi')).1
    refine (eq_of_forall_not_mem_dropRows hanti (Nat.zero_le _) (Nat.le_of_lt hlt0)
      fun k _ hk hm ↦ ?_).symm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact lt_irrefl _ hk
    · have := dropRows_getElem_lt hi' hj hjpos; omega
  | succ k =>
    have hadd : ((addablesList μ)[k + 1]'(by rw [length_addablesList]; omega)).2 =
        μ.rowLen ((dropRows (μ.colLen 0) μ.rowLen)[k] + 1) := by simp [addablesList_eq_cons_map]
    rw [hadd]
    have hk0 := Nat.lt_of_succ_lt hi'
    have hlt := dropRows_getElem_lt hk0 hi' (Nat.lt_add_one k)
    have hlt1 := (mem_dropRows.mp (List.getElem_mem hi')).1
    refine (eq_of_forall_not_mem_dropRows hanti hlt (Nat.le_of_lt hlt1) fun m hm1 hm2 hm ↦ ?_).symm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have := dropRows_getElem_lt hj hk0 hjk; omega
    · omega
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkj) with rfl | hgt
      · exact lt_irrefl _ hm2
      · have := dropRows_getElem_lt hi' hj hgt; omega

/-- **Unshifted boundary alternation (row step)**: `aᵢ₊₁.1 = dᵢ.1 + 1`. -/
theorem addablesList_succ_fst_eq_cornersList_fst_add_one (μ : YoungDiagram) {i : ℕ}
    (hi : i < (cornersList μ).length) :
    ((addablesList μ)[i + 1]'(by rw [length_addablesList]; omega)).1 =
      (cornersList μ)[i].1 + 1 := by
  simp [cornersList_eq_map, addablesList_eq_cons_map]

/-- Computable indexing bijection `Fin (cornersList μ).length ≃ μ.corners`. -/
def cornersListEquiv (μ : YoungDiagram) : Fin (cornersList μ).length ≃ μ.corners :=
  listEquivFinset (cornersList μ) μ.corners (nodup_cornersList μ) fun _ ↦ mem_cornersList
@[simp] theorem coe_cornersListEquiv_apply (μ : YoungDiagram) (i : Fin (cornersList μ).length) :
    (cornersListEquiv μ i : ℕ × ℕ) = (cornersList μ)[i.1] := by rfl

/-- Computable indexing bijection `Fin (addablesList μ).length ≃ μ.addables`. -/
def addablesListEquiv (μ : YoungDiagram) : Fin (addablesList μ).length ≃ μ.addables :=
  listEquivFinset (addablesList μ) μ.addables (nodup_addablesList μ) fun _ ↦ mem_addablesList
@[simp] theorem coe_addablesListEquiv_apply (μ : YoungDiagram) (i : Fin (addablesList μ).length) :
    (addablesListEquiv μ i : ℕ × ℕ) = (addablesList μ)[i.1] := by rfl

end YoungDiagram

/-! ### 2. The Octant Poset `Order.Octant` -/

namespace Order

/-- The **octant poset** `{(i, j) ∈ ℕ × ℕ | i ≤ j}` under the componentwise partial order. -/
@[ext]
structure Octant : Type where
  /-- Row index `i`. -/
  row : ℕ
  /-- Column index `j`. -/
  col : ℕ
  /-- Shifted-region invariant `row ≤ col`. -/
  row_le_col : row ≤ col
  deriving DecidableEq

namespace Octant

instance instPartialOrder : PartialOrder Octant where
  le p q := p.row ≤ q.row ∧ p.col ≤ q.col
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := Octant.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)

@[simp, grind =] theorem le_iff {p q : Octant} : p ≤ q ↔ p.row ≤ q.row ∧ p.col ≤ q.col := Iff.rfl
instance instDecidableLE (p q : Octant) : Decidable (p ≤ q) := instDecidableAnd
theorem lt_iff {p q : Octant} :
    p < q ↔ p.row ≤ q.row ∧ p.col ≤ q.col ∧ (p.row < q.row ∨ p.col < q.col) := by
  rw [lt_iff_le_and_ne, le_iff, ne_eq, Octant.ext_iff]; omega

instance instOrderBot : OrderBot Octant where
  bot := ⟨0, 0, le_rfl⟩
  bot_le _ := ⟨Nat.zero_le _, Nat.zero_le _⟩
instance instInhabited : Inhabited Octant := ⟨⊥⟩
@[simp, grind =] theorem row_bot : (⊥ : Octant).row = 0 := by rfl
@[simp, grind =] theorem col_bot : (⊥ : Octant).col = 0 := by rfl

/-- Canonical order embedding `Order.Octant ↪o ℕ × ℕ` sending `p ↦ (p.row, p.col)`. -/
def toProd : Octant ↪o ℕ × ℕ where
  toFun p := (p.row, p.col)
  inj' _ _ h := Octant.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  map_rel_iff' := Iff.rfl
@[simp, grind =] theorem toProd_apply (p : Octant) : toProd p = (p.row, p.col) := by rfl
/-- `⊥ = ⟨0, 0, le_rfl⟩` is the unique minimal element of `Order.Octant`. -/
theorem unique_isMin {p : Octant} : IsMin p ↔ p = ⊥ := isMin_iff_eq_bot

/-- Explicit computable finite principal downset `{q : Octant | q ≤ p}`. -/
def IicFinset (p : Octant) : Finset Octant :=
  ((Finset.range (p.row + 1) ×ˢ Finset.range (p.col + 1)).filter
    fun c : ℕ × ℕ ↦ c.1 ≤ c.2).attach.map
    ⟨fun c ↦ ⟨c.1.1, c.1.2, (Finset.mem_filter (p := fun x : ℕ × ℕ ↦ x.1 ≤ x.2)).mp c.2 |>.2⟩,
      fun _ _ h ↦ Subtype.ext (Prod.ext (congrArg Octant.row h) (congrArg Octant.col h))⟩

@[simp, grind =] theorem mem_IicFinset {p q : Octant} : q ∈ IicFinset p ↔ q ≤ p := by
  simp only [IicFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range, le_iff]
  refine ⟨fun ⟨⟨r, c⟩, ⟨⟨hr, hc⟩, _⟩, hq⟩ ↦ ?_,
    fun ⟨hr, hc⟩ ↦ ⟨(q.row, q.col), ⟨⟨Nat.lt_succ_of_le hr, Nat.lt_succ_of_le hc⟩,
      q.row_le_col⟩, rfl⟩⟩
  have hr' : r = q.row := congrArg Octant.row hq
  have hc' : c = q.col := congrArg Octant.col hq; omega

instance instLocallyFiniteOrderBot : LocallyFiniteOrderBot Octant :=
  LocallyFiniteOrderBot.ofIic Octant IicFinset fun _ _ ↦ mem_IicFinset

/-- Characterization of `FinLowerSet.IsInsertionPoint` on `Order.Octant`. -/
theorem isInsertionPoint_iff {I : FinLowerSet Octant} {p : Octant} :
    I.IsInsertionPoint p ↔
      p ∉ I ∧
        (∀ h : p.row < p.col, (⟨p.row, p.col - 1, Nat.le_sub_one_of_lt h⟩ : Octant) ∈ I) ∧
        (∀ _ : 0 < p.row,
          (⟨p.row - 1, p.col, (Nat.sub_le p.row 1).trans p.row_le_col⟩ : Octant) ∈ I) := by
  rw [FinLowerSet.isInsertionPoint_def]
  refine ⟨fun ⟨hp, hlt⟩ ↦ ⟨hp, fun h ↦ hlt (lt_iff.mpr ⟨le_rfl, Nat.sub_le _ _, Or.inr
      (by dsimp only; omega)⟩), fun h ↦ hlt (lt_iff.mpr ⟨Nat.sub_le _ _, le_rfl, Or.inl
      (by dsimp only; omega)⟩)⟩, fun ⟨hp, hleft, hup⟩ ↦ ⟨hp, fun q hqp ↦ ?_⟩⟩
  rcases lt_iff.mp hqp with ⟨hqr, hqc, hrow | hcol⟩
  · have hle : q ≤ ⟨p.row - 1, p.col, (Nat.sub_le p.row 1).trans p.row_le_col⟩ :=
      le_iff.mpr ⟨by dsimp only; omega, hqc⟩
    exact I.lower hle (hup (by omega))
  · by_cases hrc : p.row < p.col
    · have hle : q ≤ ⟨p.row, p.col - 1, Nat.le_sub_one_of_lt hrc⟩ :=
        le_iff.mpr ⟨hqr, by dsimp only; omega⟩
      exact I.lower hle (hleft hrc)
    · have := q.row_le_col
      have hle : q ≤ ⟨p.row - 1, p.col, (Nat.sub_le p.row 1).trans p.row_le_col⟩ :=
        le_iff.mpr ⟨by dsimp only; omega, hqc⟩
      exact I.lower hle (hup (by omega))

/-- Computable `Finset` of all insertion points of `I : FinLowerSet Octant`. -/
def insertionPoints (I : FinLowerSet Octant) : Finset Octant :=
  let m := I.carrier.sup Octant.row + 1
  let n := I.carrier.sup Octant.col + 1
  (IicFinset ⟨m, max m n, le_max_left _ _⟩).filter fun p ↦
    p ∉ I.carrier ∧
      (∀ h : p.row < p.col, (⟨p.row, p.col - 1, Nat.le_sub_one_of_lt h⟩ : Octant) ∈ I.carrier) ∧
      (∀ _ : 0 < p.row,
        (⟨p.row - 1, p.col, (Nat.sub_le p.row 1).trans p.row_le_col⟩ : Octant) ∈ I.carrier)

theorem insertionPoints_def (I : FinLowerSet Octant) :
    insertionPoints I =
      let m := I.carrier.sup Octant.row + 1
      let n := I.carrier.sup Octant.col + 1
      (IicFinset ⟨m, max m n, le_max_left _ _⟩).filter fun p ↦
        p ∉ I.carrier ∧
          (∀ h : p.row < p.col,
            (⟨p.row, p.col - 1, Nat.le_sub_one_of_lt h⟩ : Octant) ∈ I.carrier) ∧
          (∀ _ : 0 < p.row,
            (⟨p.row - 1, p.col, (Nat.sub_le p.row 1).trans p.row_le_col⟩ : Octant) ∈
              I.carrier) := by rfl

@[simp, grind =] theorem mem_insertionPoints {I : FinLowerSet Octant} {p : Octant} :
    p ∈ insertionPoints I ↔ I.IsInsertionPoint p := by
  rw [insertionPoints_def, Finset.mem_filter, mem_IicFinset, le_iff, isInsertionPoint_iff]
  simp only [FinLowerSet.mem_carrier]
  refine ⟨And.right, fun ⟨hp, hleft, hup⟩ ↦ ⟨⟨?_, ?_⟩, hp, hleft, hup⟩⟩
  · rcases Nat.eq_zero_or_pos p.row with h0 | hpos
    · omega
    · have := Finset.le_sup (f := Octant.row) (hup hpos); dsimp only at this; omega
  · rcases eq_or_lt_of_le p.row_le_col with hdiag | hstrict
    · rcases Nat.eq_zero_or_pos p.row with h0 | hpos
      · omega
      · have := Finset.le_sup (f := Octant.col) (hup hpos); dsimp only at this
        exact le_trans (by omega) (le_max_right _ _)
    · have := Finset.le_sup (f := Octant.col) (hleft hstrict); dsimp only at this
      exact le_trans (by omega) (le_max_right _ _)

/-- Shifted differential weight: `r` on the main diagonal, `2 * r` strictly above. -/
def shiftedWeight (r : ℕ) (p : Octant) : ℕ := if p.row = p.col then r else 2 * r
theorem shiftedWeight_def (r : ℕ) (p : Octant) :
    shiftedWeight r p = if p.row = p.col then r else 2 * r := by rfl
@[simp, grind =] theorem shiftedWeight_diag (r i : ℕ) : shiftedWeight r ⟨i, i, le_rfl⟩ = r := by
  simp [shiftedWeight_def]
@[simp, grind =] theorem shiftedWeight_of_lt (r : ℕ) {p : Octant} (h : p.row < p.col) :
    shiftedWeight r p = 2 * r := by simp [shiftedWeight_def, ne_of_lt h]
/-- Unit shifted weight `shiftedWeight 1`. -/
def shiftedWeightOne : Octant → ℕ := shiftedWeight 1
theorem shiftedWeightOne_def : shiftedWeightOne = shiftedWeight 1 := by rfl
@[simp, grind =] theorem shiftedWeightOne_apply (p : Octant) :
    shiftedWeightOne p = shiftedWeight 1 p := by rfl

end Octant
end Order

/-! ### 3. Shifted Young's Lattice, Corners, Addables, and Boundary Alternation -/

namespace ShiftedYoungDiagram

open _root_.ShiftedYoungDiagram (mem_iff mem_cells card_def mem_iff_lt_add_rowLen
  mem_iff_lt_colLen rowLen_pos_iff_lt_numRows rowLen_eq_zero_of_numRows_le)

private def unshiftEmb : Order.Octant ↪ ℕ × ℕ :=
  ⟨fun p ↦ (p.row, p.col - p.row), fun p q h ↦ by
    have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
    have := p.row_le_col; have := q.row_le_col; exact Order.Octant.ext h1 (by omega)⟩

private def toFinLowerSet (S : ShiftedYoungDiagram) : FinLowerSet Order.Octant where
  carrier := S.cells.attach.map
    ⟨fun c ↦ ⟨c.1.1, c.1.2, (mem_iff.mp (mem_cells.mp c.2)).1⟩,
      fun _ _ h ↦ Subtype.ext (Prod.ext (congrArg Order.Octant.row h)
        (congrArg Order.Octant.col h))⟩
  lower' := by
    intro q p hpq hq
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hq ⊢
    rcases hq with ⟨⟨r, c⟩, hrc, hqeq⟩
    have hr := congrArg Order.Octant.row hqeq; have hc := congrArg Order.Octant.col hqeq
    have hqmem : (q.row, q.col) ∈ S := by rw [← hr, ← hc]; exact mem_cells.mp hrc
    exact ⟨(p.row, p.col), mem_cells.mpr (S.up_left_mem hpq.1 p.row_le_col hpq.2 hqmem), rfl⟩

private def ofFinLowerSetShape (I : FinLowerSet Order.Octant) : YoungDiagram where
  cells := I.carrier.map unshiftEmb
  isLowerSet := by
    rintro ⟨i₂, k₂⟩ ⟨i₁, k₁⟩ hle hmem
    simp only [Finset.mem_coe, Finset.mem_map, unshiftEmb] at hmem ⊢
    rcases hmem with ⟨q, hqI, hqeq⟩
    have hr := (Prod.mk.inj hqeq).1; have hc := (Prod.mk.inj hqeq).2
    have := q.row_le_col; have := hle.1; have := hle.2
    refine ⟨⟨i₁, i₁ + k₁, Nat.le_add_right i₁ k₁⟩, I.lower ?_ hqI,
      Prod.ext rfl (Nat.add_sub_cancel_left i₁ k₁)⟩
    rw [Order.Octant.le_iff]; dsimp only; omega

private def ofFinLowerSet (I : FinLowerSet Order.Octant) : ShiftedYoungDiagram where
  shape := ofFinLowerSetShape I
  isStrictPartition := by
    rw [_root_.YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]; intro i hi
    by_cases h0 : (ofFinLowerSetShape I).rowLen (i + 1) = 0
    · omega
    · have hmem : (i + 1, (ofFinLowerSetShape I).rowLen (i + 1) - 1) ∈
          (ofFinLowerSetShape I).cells := by
        rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_iff_lt_rowLen]
        exact Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
      obtain ⟨q, hqI, hqeq⟩ := Finset.mem_map.mp hmem
      have hqr : q.row = i + 1 := (Prod.mk.inj hqeq).1
      have hqc : q.col - q.row = (ofFinLowerSetShape I).rowLen (i + 1) - 1 := (Prod.mk.inj hqeq).2
      have := q.row_le_col
      have hle : (⟨i, q.col, by omega⟩ : Order.Octant) ≤ q :=
        Order.Octant.le_iff.mpr ⟨by dsimp only; omega, le_rfl⟩
      have hpI : (⟨i, q.col, by omega⟩ : Order.Octant) ∈ I :=
        I.lower hle (FinLowerSet.mem_carrier.mp hqI)
      have hpmem : (i, q.col - i) ∈ ofFinLowerSetShape I := by
        rw [← _root_.YoungDiagram.mem_cells]
        exact Finset.mem_map.mpr ⟨⟨i, q.col, by omega⟩, hpI, rfl⟩
      have := _root_.YoungDiagram.mem_iff_lt_rowLen.mp hpmem; omega

private lemma mem_toFinLowerSet {S : ShiftedYoungDiagram} {p : Order.Octant} :
    p ∈ toFinLowerSet S ↔ (p.row, p.col) ∈ S := by
  change p ∈ (toFinLowerSet S).carrier ↔ (p.row, p.col) ∈ S
  simp only [toFinLowerSet, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨fun ⟨⟨r, c⟩, hrc, hpeq⟩ ↦ ?_, fun hp ↦ ⟨(p.row, p.col), mem_cells.mpr hp, rfl⟩⟩
  have hr := congrArg Order.Octant.row hpeq; have hc := congrArg Order.Octant.col hpeq
  rw [← hr, ← hc]; exact mem_cells.mp hrc

private lemma mem_ofFinLowerSet {I : FinLowerSet Order.Octant} {i j : ℕ} :
    (i, j) ∈ ofFinLowerSet I ↔ ∃ h : i ≤ j, (⟨i, j, h⟩ : Order.Octant) ∈ I := by
  rw [mem_iff]; dsimp only [ofFinLowerSet]
  refine ⟨fun ⟨hij, hj⟩ ↦ ?_, fun ⟨hij, hmem⟩ ↦ ?_⟩
  · have hmem : (i, j - i) ∈ (ofFinLowerSetShape I).cells := by
      rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_iff_lt_rowLen]; omega
    obtain ⟨q, hqI, hqeq⟩ := Finset.mem_map.mp hmem
    have hqr : q.row = i := (Prod.mk.inj hqeq).1
    have hqc : q.col - q.row = j - i := (Prod.mk.inj hqeq).2; have := q.row_le_col
    exact ⟨hij, (Order.Octant.ext hqr (by dsimp only; omega) : q = ⟨i, j, hij⟩) ▸ hqI⟩
  · have hsh : (i, j - i) ∈ ofFinLowerSetShape I := by
      rw [← _root_.YoungDiagram.mem_cells]; exact Finset.mem_map.mpr ⟨⟨i, j, hij⟩, hmem, rfl⟩
    have := _root_.YoungDiagram.mem_iff_lt_rowLen.mp hsh; exact ⟨hij, by omega⟩

/-- **Shifted Young's lattice as `FinLowerSet Order.Octant`**: computable order isomorphism. -/
def orderIsoFinLowerSet : ShiftedYoungDiagram ≃o FinLowerSet Order.Octant where
  toFun := toFinLowerSet
  invFun := ofFinLowerSet
  left_inv S := SetLike.ext fun ⟨_, _⟩ ↦ by
    rw [mem_ofFinLowerSet]
    exact ⟨fun ⟨_, h⟩ ↦ mem_toFinLowerSet.mp h,
      fun h ↦ ⟨(mem_iff.mp h).1, mem_toFinLowerSet.mpr h⟩⟩
  right_inv I := FinLowerSet.ext fun p ↦ by
    rw [mem_toFinLowerSet, mem_ofFinLowerSet]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨p.row_le_col, h⟩⟩
  map_rel_iff' {S₁ S₂} :=
    ⟨fun h ⟨i, j⟩ hij ↦ mem_toFinLowerSet.mp (h (mem_toFinLowerSet.mpr hij :
        (⟨i, j, (mem_iff.mp hij).1⟩ : Order.Octant) ∈ toFinLowerSet S₁)),
      fun h _ hp ↦ mem_toFinLowerSet.mpr (h (mem_toFinLowerSet.mp hp))⟩

@[simp, grind =] theorem mem_orderIsoFinLowerSet {S : ShiftedYoungDiagram} {p : Order.Octant} :
    p ∈ orderIsoFinLowerSet S ↔ (p.row, p.col) ∈ S := mem_toFinLowerSet
theorem mem_orderIsoFinLowerSet_symm {I : FinLowerSet Order.Octant} {i j : ℕ} :
    (i, j) ∈ orderIsoFinLowerSet.symm I ↔ ∃ h : i ≤ j, (⟨i, j, h⟩ : Order.Octant) ∈ I :=
  mem_ofFinLowerSet
@[simp, grind =] theorem card_orderIsoFinLowerSet (S : ShiftedYoungDiagram) :
    (orderIsoFinLowerSet S).card = S.card := by
  rw [FinLowerSet.card_def, card_def]; change (toFinLowerSet S).carrier.card = S.cells.card
  exact (Finset.card_map _).trans Finset.card_attach

/-- A cell `c` is a **corner** of `S` if `c ∈ S` and `(c.1, c.2 + 1), (c.1 + 1, c.2) ∉ S`. -/
def IsCorner (S : ShiftedYoungDiagram) (c : ℕ × ℕ) : Prop :=
  c ∈ S ∧ (c.1, c.2 + 1) ∉ S ∧ (c.1 + 1, c.2) ∉ S
theorem isCorner_def (S : ShiftedYoungDiagram) (c : ℕ × ℕ) :
    IsCorner S c ↔ c ∈ S ∧ (c.1, c.2 + 1) ∉ S ∧ (c.1 + 1, c.2) ∉ S := Iff.rfl
instance instDecidableIsCorner (S : ShiftedYoungDiagram) (c : ℕ × ℕ) : Decidable (IsCorner S c) :=
  inferInstanceAs (Decidable (c ∈ S ∧ (c.1, c.2 + 1) ∉ S ∧ (c.1 + 1, c.2) ∉ S))
/-- Computable finite set of corners of `S`. -/
def corners (S : ShiftedYoungDiagram) : Finset (ℕ × ℕ) := S.cells.filter fun c ↦ IsCorner S c
theorem corners_def (S : ShiftedYoungDiagram) :
    corners S = S.cells.filter fun c ↦ IsCorner S c := by rfl
@[simp, grind =] theorem mem_corners {S : ShiftedYoungDiagram} {c : ℕ × ℕ} :
    c ∈ corners S ↔ IsCorner S c := by
  rw [corners_def, Finset.mem_filter, mem_cells, and_iff_right_iff_imp]; exact fun h ↦ h.1

theorem isCorner_iff_rowLen {S : ShiftedYoungDiagram} {r j : ℕ} :
    IsCorner S (r, j) ↔
      ((0 < S.rowLen r ∧ S.rowLen (r + 1) + 2 ≤ S.rowLen r) ∨ S.rowLen r = 1) ∧
        j = r + S.rowLen r - 1 := by
  rw [isCorner_def]; dsimp only
  rw [mem_iff_lt_add_rowLen, mem_iff_lt_add_rowLen, mem_iff_lt_add_rowLen]; omega

theorem isCorner_iff_colLen {S : ShiftedYoungDiagram} {i j : ℕ} :
    IsCorner S (i, j) ↔ S.colLen j = i + 1 ∧ S.colLen (j + 1) ≤ i := by
  rw [isCorner_def]; dsimp only
  rw [mem_iff_lt_colLen, mem_iff_lt_colLen, mem_iff_lt_colLen]; omega

theorem mem_deletionPoints_orderIsoFinLowerSet {S : ShiftedYoungDiagram} {p : Order.Octant} :
    p ∈ (orderIsoFinLowerSet S).deletionPoints ↔ IsCorner S (p.row, p.col) := by
  rw [FinLowerSet.mem_deletionPoints, isCorner_def]; dsimp only
  refine ⟨fun hmax ↦ ⟨mem_orderIsoFinLowerSet.mp hmax.prop, fun hr ↦ ?_, fun hb ↦ ?_⟩,
    fun ⟨hmem, hr, hb⟩ ↦ ⟨mem_orderIsoFinLowerSet.mpr hmem, fun q hq hpq ↦ ?_⟩⟩
  · have hle := hmax.le_of_ge (mem_orderIsoFinLowerSet.mpr hr :
      (⟨p.row, p.col + 1, p.row_le_col.trans (Nat.le_succ _)⟩ : Order.Octant) ∈
        orderIsoFinLowerSet S) (Order.Octant.le_iff.mpr ⟨le_rfl, Nat.le_succ _⟩)
    have := hle.2; dsimp only at this; omega
  · have hle := hmax.le_of_ge (mem_orderIsoFinLowerSet.mpr hb :
      (⟨p.row + 1, p.col, (mem_iff.mp hb).1⟩ : Order.Octant) ∈ orderIsoFinLowerSet S)
      (Order.Octant.le_iff.mpr ⟨Nat.le_succ _, le_rfl⟩)
    have := hle.1; dsimp only at this; omega
  · have hqmem : (q.row, q.col) ∈ S := mem_orderIsoFinLowerSet.mp hq
    have hcol : q.col ≤ p.col := by
      by_contra hlt
      exact hr (S.up_left_mem hpq.1 (p.row_le_col.trans (Nat.le_succ _)) (by omega) hqmem)
    have hrow : q.row ≤ p.row := by
      by_contra hlt
      exact hb (S.up_left_mem (by omega) (by have := q.row_le_col; omega) hpq.2 hqmem)
    exact Order.Octant.le_iff.mpr ⟨hrow, hcol⟩

@[simp] theorem map_deletionPoints_orderIsoFinLowerSet (S : ShiftedYoungDiagram) :
    (orderIsoFinLowerSet S).deletionPoints.map Order.Octant.toProd.toEmbedding = corners S := by
  ext ⟨i, j⟩
  simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Order.Octant.toProd_apply, mem_corners]
  refine ⟨fun ⟨p, hp, hpeq⟩ ↦ ?_, fun hc ↦ ⟨⟨i, j, (mem_iff.mp hc.1).1⟩,
    mem_deletionPoints_orderIsoFinLowerSet.mpr hc, rfl⟩⟩
  rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩; exact mem_deletionPoints_orderIsoFinLowerSet.mp hp

/-- A cell `c` is **addable** to `S` if `c.1 ≤ c.2`, `c ∉ S`, and its western/northern octant
predecessors lie in `S`. -/
def IsAddable (S : ShiftedYoungDiagram) (c : ℕ × ℕ) : Prop :=
  c.1 ≤ c.2 ∧ c ∉ S ∧ (c.1 < c.2 → (c.1, c.2 - 1) ∈ S) ∧ (0 < c.1 → (c.1 - 1, c.2) ∈ S)
theorem isAddable_def (S : ShiftedYoungDiagram) (c : ℕ × ℕ) :
    IsAddable S c ↔
      c.1 ≤ c.2 ∧ c ∉ S ∧ (c.1 < c.2 → (c.1, c.2 - 1) ∈ S) ∧ (0 < c.1 → (c.1 - 1, c.2) ∈ S) :=
  Iff.rfl
instance instDecidableIsAddable (S : ShiftedYoungDiagram) (c : ℕ × ℕ) :
    Decidable (IsAddable S c) :=
  inferInstanceAs (Decidable (c.1 ≤ c.2 ∧ c ∉ S ∧ (c.1 < c.2 → (c.1, c.2 - 1) ∈ S) ∧
    (0 < c.1 → (c.1 - 1, c.2) ∈ S)))

theorem isAddable_iff_rowLen {S : ShiftedYoungDiagram} {r j : ℕ} :
    IsAddable S (r, j) ↔
      j = r + S.rowLen r ∧ (r = 0 ∨ ∃ r', r = r' + 1 ∧ S.rowLen r + 2 ≤ S.rowLen r') := by
  rw [isAddable_def]; dsimp only
  rw [mem_iff_lt_add_rowLen, mem_iff_lt_add_rowLen, mem_iff_lt_add_rowLen]
  constructor
  · rintro ⟨hrj, hnot, hleft, hup⟩
    have hj : j = r + S.rowLen r := by
      rcases eq_or_lt_of_le hrj with rfl | hlt
      · omega
      · have := hleft hlt; omega
    refine ⟨hj, ?_⟩
    rcases r with _ | r'
    · exact Or.inl rfl
    · have := hup (Nat.succ_pos r'); simp only [Nat.add_sub_cancel] at this
      exact Or.inr ⟨r', rfl, by omega⟩
  · rintro ⟨rfl, rfl | ⟨r', rfl, hgap⟩⟩
    · exact ⟨Nat.le_add_right _ _, by omega, fun h ↦ ⟨by omega, by omega⟩, fun h ↦ by omega⟩
    · refine ⟨Nat.le_add_right _ _, by omega, fun h ↦ ⟨by omega, by omega⟩, fun _ ↦ ?_⟩
      simp only [Nat.add_sub_cancel]; exact ⟨by omega, by omega⟩

theorem isAddable_iff_colLen {S : ShiftedYoungDiagram} {i j : ℕ} :
    IsAddable S (i, j) ↔ i ≤ j ∧ i = S.colLen j ∧ (i < j → i < S.colLen (j - 1)) := by
  rw [isAddable_def]; dsimp only
  rw [mem_iff_lt_colLen, mem_iff_lt_colLen, mem_iff_lt_colLen]; omega

theorem IsAddable.fst_le_numRows {S : ShiftedYoungDiagram} {c : ℕ × ℕ} (hc : IsAddable S c) :
    c.1 ≤ S.numRows := by
  rcases isAddable_iff_rowLen.mp hc with ⟨_, h0 | ⟨r', hr', hgap⟩⟩
  · omega
  · have := rowLen_pos_iff_lt_numRows.mp (by omega : 0 < S.rowLen r'); omega

/-- Computable finite set of addable cells of `S`. -/
def addables (S : ShiftedYoungDiagram) : Finset (ℕ × ℕ) :=
  ((Finset.range (S.numRows + 1)).image fun r ↦ (r, r + S.rowLen r)).filter fun c ↦ IsAddable S c
theorem addables_def (S : ShiftedYoungDiagram) :
    addables S = ((Finset.range (S.numRows + 1)).image fun r ↦ (r, r + S.rowLen r)).filter
      fun c ↦ IsAddable S c := by rfl
@[simp, grind =] theorem mem_addables {S : ShiftedYoungDiagram} {c : ℕ × ℕ} :
    c ∈ addables S ↔ IsAddable S c := by
  rw [addables_def, Finset.mem_filter, Finset.mem_image]
  refine ⟨And.right, fun hc ↦ ⟨⟨c.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hc.fst_le_numRows),
    ?_⟩, hc⟩⟩
  rcases c with ⟨r, j⟩; exact congrArg (r, ·) (isAddable_iff_rowLen.mp hc).1.symm

theorem isInsertionPoint_orderIsoFinLowerSet {S : ShiftedYoungDiagram} {p : Order.Octant} :
    (orderIsoFinLowerSet S).IsInsertionPoint p ↔ IsAddable S (p.row, p.col) := by
  rw [Order.Octant.isInsertionPoint_iff, isAddable_def]; dsimp only
  simp only [mem_orderIsoFinLowerSet, p.row_le_col, true_and]

@[simp] theorem map_insertionPoints_orderIsoFinLowerSet (S : ShiftedYoungDiagram) :
    (Order.Octant.insertionPoints (orderIsoFinLowerSet S)).map Order.Octant.toProd.toEmbedding =
      addables S := by
  ext ⟨i, j⟩
  simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Order.Octant.toProd_apply,
    Order.Octant.mem_insertionPoints, isInsertionPoint_orderIsoFinLowerSet, mem_addables]
  refine ⟨fun ⟨p, hp, hpeq⟩ ↦ ?_, fun ha ↦ ⟨⟨i, j, ha.1⟩, ha, rfl⟩⟩
  rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩; exact hp

private def addCellFinLowerSet (S : ShiftedYoungDiagram) (p : Order.Octant) :
    FinLowerSet Order.Octant where
  carrier := (orderIsoFinLowerSet S).carrier ∪ Order.Octant.IicFinset p
  lower' := by
    intro q r hrq hq
    simp only [Finset.mem_coe, Finset.mem_union, FinLowerSet.mem_carrier,
      Order.Octant.mem_IicFinset] at hq ⊢
    exact hq.imp (fun h' ↦ (orderIsoFinLowerSet S).lower hrq h') (hrq.trans ·)

/-- Computably adjoin the octant downset of `c` to `S` (unchanged if `c.2 < c.1`). -/
def addCell (S : ShiftedYoungDiagram) (c : ℕ × ℕ) : ShiftedYoungDiagram :=
  if h : c.1 ≤ c.2 then orderIsoFinLowerSet.symm (addCellFinLowerSet S ⟨c.1, c.2, h⟩) else S

theorem mem_addCell {S : ShiftedYoungDiagram} {c d : ℕ × ℕ} (hc : c.1 ≤ c.2) :
    d ∈ addCell S c ↔ d ∈ S ∨ (d.1 ≤ d.2 ∧ d.1 ≤ c.1 ∧ d.2 ≤ c.2) := by
  rcases d with ⟨i, j⟩
  rw [addCell]; simp only [hc, ↓reduceDIte, mem_orderIsoFinLowerSet_symm]
  have hm : ∀ h : i ≤ j, (⟨i, j, h⟩ : Order.Octant) ∈ addCellFinLowerSet S ⟨c.1, c.2, hc⟩ ↔
      (i, j) ∈ S ∨ (i ≤ c.1 ∧ j ≤ c.2) := fun h ↦ by
    change (⟨i, j, h⟩ : Order.Octant) ∈
      ((orderIsoFinLowerSet S).carrier ∪ Order.Octant.IicFinset ⟨c.1, c.2, hc⟩) ↔ _
    simp only [Finset.mem_union, FinLowerSet.mem_carrier, mem_orderIsoFinLowerSet,
      Order.Octant.mem_IicFinset, Order.Octant.le_iff]
  exact ⟨fun ⟨hd, h⟩ ↦ ((hm hd).mp h).imp id fun hle ↦ ⟨hd, hle⟩,
    fun h ↦ h.elim (fun hS ↦ ⟨(mem_iff.mp hS).1, (hm _).mpr (Or.inl hS)⟩)
      fun ⟨hd, hle⟩ ↦ ⟨hd, (hm hd).mpr (Or.inr hle)⟩⟩

theorem IsAddable.mem_addCell_iff {S : ShiftedYoungDiagram} {c : ℕ × ℕ} (hc : IsAddable S c)
    {d : ℕ × ℕ} : d ∈ addCell S c ↔ d ∈ S ∨ d = c := by
  rw [mem_addCell hc.1]
  refine ⟨fun h ↦ h.elim Or.inl fun ⟨hd, h1, h2⟩ ↦ ?_,
    fun h ↦ h.elim Or.inl fun h' ↦ by subst h'; exact Or.inr ⟨hc.1, le_rfl, le_rfl⟩⟩
  by_cases heq : d = c
  · exact Or.inr heq
  · have hlt : (⟨d.1, d.2, hd⟩ : Order.Octant) < ⟨c.1, c.2, hc.1⟩ :=
      lt_of_le_of_ne (Order.Octant.le_iff.mpr ⟨h1, h2⟩) fun h ↦ heq <|
        Prod.ext (congrArg Order.Octant.row h) (congrArg Order.Octant.col h)
    exact Or.inl (mem_orderIsoFinLowerSet.mp
      ((isInsertionPoint_orderIsoFinLowerSet.mpr hc).mem_of_lt hlt))

private def eraseFinLowerSet (S : ShiftedYoungDiagram) (c : ℕ × ℕ) :
    FinLowerSet Order.Octant where
  carrier := (orderIsoFinLowerSet S).carrier.filter fun p ↦ ¬ (c.1 ≤ p.row ∧ c.2 ≤ p.col)
  lower' := by
    intro q r hrq hq
    simp only [Finset.mem_coe, Finset.mem_filter, FinLowerSet.mem_carrier] at hq ⊢
    exact ⟨(orderIsoFinLowerSet S).lower hrq hq.1,
      fun h ↦ hq.2 ⟨h.1.trans hrq.1, h.2.trans hrq.2⟩⟩

/-- Computably remove the octant upset of `c` from `S`. -/
def erase (S : ShiftedYoungDiagram) (c : ℕ × ℕ) : ShiftedYoungDiagram :=
  orderIsoFinLowerSet.symm (eraseFinLowerSet S c)

theorem mem_erase {S : ShiftedYoungDiagram} {c d : ℕ × ℕ} :
    d ∈ erase S c ↔ d ∈ S ∧ ¬ (c.1 ≤ d.1 ∧ c.2 ≤ d.2) := by
  rcases d with ⟨i, j⟩; rw [erase, mem_orderIsoFinLowerSet_symm]
  have hm : ∀ h : i ≤ j, (⟨i, j, h⟩ : Order.Octant) ∈ eraseFinLowerSet S c ↔
      (i, j) ∈ S ∧ ¬ (c.1 ≤ i ∧ c.2 ≤ j) := fun h ↦ by
    change (⟨i, j, h⟩ : Order.Octant) ∈
      ((orderIsoFinLowerSet S).carrier.filter fun p ↦ ¬ (c.1 ≤ p.row ∧ c.2 ≤ p.col)) ↔ _
    simp only [Finset.mem_filter, FinLowerSet.mem_carrier, mem_orderIsoFinLowerSet]
  exact ⟨fun ⟨hd, h⟩ ↦ (hm hd).mp h, fun h ↦ ⟨(mem_iff.mp h.1).1, (hm _).mpr h⟩⟩

theorem IsCorner.mem_erase_iff {S : ShiftedYoungDiagram} {c : ℕ × ℕ} (hc : IsCorner S c)
    {d : ℕ × ℕ} : d ∈ erase S c ↔ d ∈ S ∧ d ≠ c := by
  rw [mem_erase]
  refine and_congr_right fun hd ↦ ⟨fun h hdc ↦ h (hdc ▸ ⟨le_rfl, le_rfl⟩), fun hne hle ↦ ?_⟩
  have hmax : Maximal (· ∈ orderIsoFinLowerSet S) ⟨c.1, c.2, (mem_iff.mp hc.1).1⟩ :=
    FinLowerSet.mem_deletionPoints.mp (mem_deletionPoints_orderIsoFinLowerSet.mpr hc)
  have hge := hmax.le_of_ge (mem_orderIsoFinLowerSet.mpr hd :
    (⟨d.1, d.2, (mem_iff.mp hd).1⟩ : Order.Octant) ∈ orderIsoFinLowerSet S)
    (Order.Octant.le_iff.mpr hle)
  exact hne (Prod.ext (le_antisymm hge.1 hle.1) (le_antisymm hge.2 hle.2))

/-- Predicate asserting that the last positive part of `S` equals `1`. -/
def IsLastPartOne (S : ShiftedYoungDiagram) : Prop :=
  0 < S.numRows ∧ S.rowLen (S.numRows - 1) = 1
theorem isLastPartOne_def (S : ShiftedYoungDiagram) :
    IsLastPartOne S ↔ 0 < S.numRows ∧ S.rowLen (S.numRows - 1) = 1 := Iff.rfl
instance instDecidableIsLastPartOne (S : ShiftedYoungDiagram) : Decidable (IsLastPartOne S) :=
  inferInstanceAs (Decidable (0 < S.numRows ∧ S.rowLen (S.numRows - 1) = 1))

private def rowEnd (S : ShiftedYoungDiagram) (r : ℕ) : ℕ := r + S.rowLen r
private lemma rowEnd_anti (S : ShiftedYoungDiagram) :
    ∀ k < S.numRows, rowEnd S (k + 1) ≤ rowEnd S k := fun k hk ↦ by
  have := S.rowLen_strictAnti (Nat.lt_add_one k) (rowLen_pos_iff_lt_numRows.mpr hk)
  simp only [rowEnd]; omega
private lemma rowEnd_anti_le (S : ShiftedYoungDiagram) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ S.numRows) : rowEnd S b ≤ rowEnd S a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    exact (rowEnd_anti S m (Nat.lt_of_succ_le hb)).trans (ih (Nat.le_of_lt (Nat.lt_of_succ_le hb)))
private lemma mem_dropRows_rowEnd {S : ShiftedYoungDiagram} {r : ℕ} :
    r ∈ dropRows S.numRows (rowEnd S) ↔ r < S.numRows ∧ S.rowLen (r + 1) + 2 ≤ S.rowLen r := by
  rw [mem_dropRows]; simp only [rowEnd]; omega

/-- Ordered NE-to-SW list of corners of `S`. -/
def cornersList (S : ShiftedYoungDiagram) : List (ℕ × ℕ) :=
  ((List.range S.numRows).map fun r ↦ (r, r + S.rowLen r - 1)).filter
    fun c ↦ decide (IsCorner S c)
theorem cornersList_def (S : ShiftedYoungDiagram) :
    cornersList S = ((List.range S.numRows).map fun r ↦ (r, r + S.rowLen r - 1)).filter
      fun c ↦ decide (IsCorner S c) := by rfl

/-- Ordered NE-to-SW list of addable cells of `S`. -/
def addablesList (S : ShiftedYoungDiagram) : List (ℕ × ℕ) :=
  ((List.range (S.numRows + 1)).map fun r ↦ (r, r + S.rowLen r)).filter
    fun c ↦ decide (IsAddable S c)
theorem addablesList_def (S : ShiftedYoungDiagram) :
    addablesList S = ((List.range (S.numRows + 1)).map fun r ↦ (r, r + S.rowLen r)).filter
      fun c ↦ decide (IsAddable S c) := by rfl

private lemma rowLen_ne_one_of_lt_sub_one (S : ShiftedYoungDiagram) {r : ℕ}
    (hr : r < S.numRows - 1) : S.rowLen r ≠ 1 := by
  have := rowLen_pos_iff_lt_numRows.mpr (by omega : r + 1 < S.numRows)
  have := S.rowLen_strictAnti (Nat.lt_add_one r)
    (rowLen_pos_iff_lt_numRows.mpr (by omega : r < S.numRows)); omega

private def shiftedCornerRows (S : ShiftedYoungDiagram) : List ℕ :=
  if IsLastPartOne S then dropRows S.numRows (rowEnd S) ++ [S.numRows - 1]
  else dropRows S.numRows (rowEnd S)

private lemma cornersList_eq_map_shiftedCornerRows (S : ShiftedYoungDiagram) :
    cornersList S = (shiftedCornerRows S).map fun r ↦ (r, rowEnd S r - 1) := by
  by_cases h : IsLastPartOne S
  · simp only [shiftedCornerRows, h, ↓reduceIte]
    have hrange : List.range S.numRows = List.range (S.numRows - 1) ++ [S.numRows - 1] := by
      conv_lhs => rw [← Nat.sub_add_cancel h.1, List.range_succ]
    rw [cornersList_def, dropRows, hrange, List.map_append, List.filter_append,
      List.filter_append, List.map_append]
    have hlast_end : rowEnd S (S.numRows - 1) = S.numRows := by
      simp only [rowEnd, h.2]; have := h.1; omega
    have htail_off : ([S.numRows - 1].filter fun r ↦ decide (rowEnd S (r + 1) < rowEnd S r)) =
        [] := by
      have h0 : rowEnd S (S.numRows - 1 + 1) = S.numRows := by
        rw [Nat.sub_add_cancel h.1]; simp [rowEnd, rowLen_eq_zero_of_numRows_le le_rfl]
      simp [h0, hlast_end]
    have hcor : IsCorner S (S.numRows - 1, S.numRows - 1) := by
      rw [isCorner_iff_rowLen, h.2]; exact ⟨Or.inr rfl, by omega⟩
    have htail_cor : (([S.numRows - 1].map fun r ↦ (r, r + S.rowLen r - 1)).filter
        fun c ↦ decide (IsCorner S c)) = [(S.numRows - 1, rowEnd S (S.numRows - 1) - 1)] := by
      simp [h.2, hlast_end, hcor]
    rw [htail_off, List.append_nil, htail_cor, List.map_singleton]; congr 1; rw [List.filter_map]
    congr 1; apply List.filter_congr; intro r hr
    have hrlt := List.mem_range.mp hr
    have := rowLen_pos_iff_lt_numRows.mpr (by omega : r < S.numRows)
    have := rowLen_ne_one_of_lt_sub_one S hrlt
    simp only [Function.comp, rowEnd, isCorner_iff_rowLen, and_true]
    exact decide_eq_decide.mpr (by omega)
  · simp only [shiftedCornerRows, h, ↓reduceIte]
    rw [cornersList_def, dropRows, List.filter_map]; congr 1
    apply List.filter_congr; intro r hr
    have hrlt := List.mem_range.mp hr; have := rowLen_pos_iff_lt_numRows.mpr hrlt
    have hne1 : S.rowLen r ≠ 1 := fun h1 ↦ by
      by_cases hlast : r = S.numRows - 1
      · exact h ⟨by omega, hlast ▸ h1⟩
      · exact rowLen_ne_one_of_lt_sub_one S (by omega) h1
    simp only [Function.comp, rowEnd, isCorner_iff_rowLen, and_true]
    exact decide_eq_decide.mpr (by omega)

private lemma addablesList_eq_cons_map (S : ShiftedYoungDiagram) :
    addablesList S =
      (0, S.rowLen 0) :: (dropRows S.numRows (rowEnd S)).map fun r ↦ (r + 1, rowEnd S (r + 1)) := by
  rw [addablesList_def, List.range_succ_eq_map, List.map_cons, List.filter_cons,
    decide_eq_true (isAddable_iff_rowLen.mpr ⟨rfl, Or.inl rfl⟩)]
  simp only [Nat.zero_add, ↓reduceIte, List.map_map, List.filter_map, dropRows]
  congr 2; apply List.filter_congr; intro r _
  simp only [Function.comp, Nat.succ_eq_add_one]
  rw [decide_eq_decide, isAddable_iff_rowLen]
  simp only [rowEnd, true_and, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
  exact ⟨fun ⟨r', hr', hgap⟩ ↦ by have hrr : r' = r := by omega
                                  subst hrr; omega, fun hlt ↦ ⟨r, rfl, by omega⟩⟩

private lemma pairwise_lt_shiftedCornerRows (S : ShiftedYoungDiagram) :
    (shiftedCornerRows S).Pairwise (· < ·) := by
  by_cases h : IsLastPartOne S
  · simp only [shiftedCornerRows, h, ↓reduceIte, List.pairwise_append]
    refine ⟨pairwise_lt_dropRows _ _, List.pairwise_singleton _ _, fun r hr b hb ↦ ?_⟩
    obtain rfl := List.mem_singleton.mp hb; rcases mem_dropRows_rowEnd.mp hr with ⟨hlt, hgap⟩
    have hne : r ≠ S.numRows - 1 := fun heq ↦ by rw [heq, h.2] at hgap; omega
    omega
  · simp only [shiftedCornerRows, h, ↓reduceIte]; exact pairwise_lt_dropRows _ _

private lemma mem_shiftedCornerRows_lt_numRows {S : ShiftedYoungDiagram} {r : ℕ}
    (hr : r ∈ shiftedCornerRows S) : r < S.numRows := by
  by_cases h : IsLastPartOne S
  · simp only [shiftedCornerRows, h, ↓reduceIte, List.mem_append, List.mem_singleton] at hr
    exact hr.elim (fun h' ↦ (mem_dropRows.mp h').1) fun h' ↦ h' ▸ Nat.sub_lt h.1 Nat.one_pos
  · simp only [shiftedCornerRows, h, ↓reduceIte] at hr; exact (mem_dropRows.mp hr).1

private lemma shiftedCornerRows_getElem_eq_dropRows {S : ShiftedYoungDiagram} {i : ℕ}
    (hi : i < (dropRows S.numRows (rowEnd S)).length) :
    (shiftedCornerRows S)[i]'(by
      by_cases h : IsLastPartOne S <;> simp [shiftedCornerRows, h] <;> omega) =
      (dropRows S.numRows (rowEnd S))[i] := by
  by_cases h : IsLastPartOne S
  · simp [shiftedCornerRows, h, List.getElem_append_left, hi]
  · simp [shiftedCornerRows, h]

@[simp, grind =] theorem mem_cornersList {S : ShiftedYoungDiagram} {c : ℕ × ℕ} :
    c ∈ cornersList S ↔ c ∈ corners S := by
  rw [cornersList_def, mem_corners, List.mem_filter, List.mem_map, decide_eq_true_eq]
  refine ⟨And.right, fun hc ↦ ?_⟩
  rcases c with ⟨r, j⟩; have hcor := isCorner_iff_rowLen.mp hc
  have hr : r < S.numRows :=
    rowLen_pos_iff_lt_numRows.mp (by rcases hcor.1 with ⟨h, _⟩ | h <;> omega)
  exact ⟨⟨r, List.mem_range.mpr hr, congrArg (r, ·) hcor.2.symm⟩, hc⟩

@[simp, grind =] theorem mem_addablesList {S : ShiftedYoungDiagram} {c : ℕ × ℕ} :
    c ∈ addablesList S ↔ c ∈ addables S := by
  rw [addablesList_def, mem_addables, List.mem_filter, List.mem_map, decide_eq_true_eq]
  refine ⟨And.right, fun hc ↦ ⟨⟨c.1, List.mem_range.mpr (Nat.lt_succ_of_le hc.fst_le_numRows),
    ?_⟩, hc⟩⟩
  rcases c with ⟨r, j⟩; exact congrArg (r, ·) (isAddable_iff_rowLen.mp hc).1.symm

theorem pairwise_fst_lt_cornersList (S : ShiftedYoungDiagram) :
    (cornersList S).Pairwise (·.1 < ·.1) := by
  rw [cornersList_eq_map_shiftedCornerRows, List.pairwise_map]
  exact pairwise_lt_shiftedCornerRows S

theorem pairwise_snd_gt_cornersList (S : ShiftedYoungDiagram) :
    (cornersList S).Pairwise (·.2 > ·.2) := by
  rw [cornersList_eq_map_shiftedCornerRows, List.pairwise_map]
  refine (pairwise_lt_shiftedCornerRows S).imp_of_mem fun {r₁ r₂} hr₁ hr₂ hlt ↦ ?_
  have hr₁_lt := mem_shiftedCornerRows_lt_numRows hr₁
  have hr₂_lt := mem_shiftedCornerRows_lt_numRows hr₂
  have hr₁_drop : r₁ ∈ dropRows S.numRows (rowEnd S) := by
    by_cases h : IsLastPartOne S
    · simp only [shiftedCornerRows, h, ↓reduceIte, List.mem_append, List.mem_singleton] at hr₁
      exact hr₁.resolve_right (by omega)
    · simpa [shiftedCornerRows, h] using hr₁
  have := (mem_dropRows.mp hr₁_drop).2; have := rowLen_pos_iff_lt_numRows.mpr hr₂_lt
  have := rowEnd_anti_le S (by omega : r₁ + 1 ≤ r₂) (Nat.le_of_lt hr₂_lt)
  change rowEnd S r₂ - 1 < rowEnd S r₁ - 1; simp only [rowEnd] at *; omega

theorem pairwise_fst_lt_addablesList (S : ShiftedYoungDiagram) :
    (addablesList S).Pairwise (·.1 < ·.1) := by
  rw [addablesList_eq_cons_map, List.pairwise_cons, List.pairwise_map]
  exact ⟨fun c hc ↦ let ⟨r, _, hr⟩ := List.mem_map.mp hc; hr ▸ Nat.succ_pos r,
    (pairwise_lt_dropRows _ _).imp Nat.succ_lt_succ⟩

theorem pairwise_snd_gt_addablesList (S : ShiftedYoungDiagram) :
    (addablesList S).Pairwise (·.2 > ·.2) := by
  rw [addablesList_eq_cons_map, List.pairwise_cons, List.pairwise_map]
  refine ⟨fun c hc ↦ ?_, (pairwise_lt_dropRows _ _).imp_of_mem fun {r₁ r₂} _ hr₂ hlt ↦ ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    have := (mem_dropRows.mp hr).2
    have := rowEnd_anti_le S (Nat.zero_le r) (Nat.le_of_lt (mem_dropRows.mp hr).1)
    change rowEnd S (r + 1) < S.rowLen 0; simp only [rowEnd] at *; omega
  · have := (mem_dropRows.mp hr₂).2
    have := rowEnd_anti_le S (by omega : r₁ + 1 ≤ r₂) (Nat.le_of_lt (mem_dropRows.mp hr₂).1)
    change rowEnd S (r₂ + 1) < rowEnd S (r₁ + 1); omega

theorem nodup_cornersList (S : ShiftedYoungDiagram) : (cornersList S).Nodup :=
  (pairwise_fst_lt_cornersList S).imp fun h heq ↦ (ne_of_lt h) (congrArg Prod.fst heq)
theorem nodup_addablesList (S : ShiftedYoungDiagram) : (addablesList S).Nodup :=
  (pairwise_fst_lt_addablesList S).imp fun h heq ↦ (ne_of_lt h) (congrArg Prod.fst heq)
@[simp] theorem toFinset_cornersList (S : ShiftedYoungDiagram) :
    (cornersList S).toFinset = corners S := by ext c; rw [List.mem_toFinset, mem_cornersList]
@[simp] theorem toFinset_addablesList (S : ShiftedYoungDiagram) :
    (addablesList S).toFinset = addables S := by ext c; rw [List.mem_toFinset, mem_addablesList]
@[simp] theorem length_cornersList (S : ShiftedYoungDiagram) :
    (cornersList S).length = (corners S).card := by
  rw [← toFinset_cornersList, List.toFinset_card_of_nodup (nodup_cornersList S)]
@[simp] theorem length_addablesList_eq_card (S : ShiftedYoungDiagram) :
    (addablesList S).length = (addables S).card := by
  rw [← toFinset_addablesList, List.toFinset_card_of_nodup (nodup_addablesList S)]
theorem addablesList_ne_nil (S : ShiftedYoungDiagram) : addablesList S ≠ [] := by
  rw [addablesList_eq_cons_map]; exact List.cons_ne_nil _ _

/-- Computable indexing bijection `Fin (cornersList S).length ≃ corners S`. -/
def cornersListEquiv (S : ShiftedYoungDiagram) : Fin (cornersList S).length ≃ corners S :=
  listEquivFinset (cornersList S) (corners S) (nodup_cornersList S) fun _ ↦ mem_cornersList
@[simp] theorem coe_cornersListEquiv_apply (S : ShiftedYoungDiagram)
    (i : Fin (cornersList S).length) :
    (cornersListEquiv S i : ℕ × ℕ) = (cornersList S)[i.1] := by rfl

/-- Computable indexing bijection `Fin (addablesList S).length ≃ addables S`. -/
def addablesListEquiv (S : ShiftedYoungDiagram) : Fin (addablesList S).length ≃ addables S :=
  listEquivFinset (addablesList S) (addables S) (nodup_addablesList S) fun _ ↦ mem_addablesList
@[simp] theorem coe_addablesListEquiv_apply (S : ShiftedYoungDiagram)
    (i : Fin (addablesList S).length) :
    (addablesListEquiv S i : ℕ × ℕ) = (addablesList S)[i.1] := by rfl

theorem length_addablesList_of_not_isLastPartOne {S : ShiftedYoungDiagram}
    (h : ¬ IsLastPartOne S) : (addablesList S).length = (cornersList S).length + 1 := by
  rw [addablesList_eq_cons_map, cornersList_eq_map_shiftedCornerRows]; simp [shiftedCornerRows, h]
theorem length_addablesList_of_isLastPartOne {S : ShiftedYoungDiagram} (h : IsLastPartOne S) :
    (addablesList S).length = (cornersList S).length := by
  rw [addablesList_eq_cons_map, cornersList_eq_map_shiftedCornerRows]; simp [shiftedCornerRows, h]
theorem length_cornersList_le_length_addablesList (S : ShiftedYoungDiagram) :
    (cornersList S).length ≤ (addablesList S).length := by
  by_cases h : IsLastPartOne S
  · rw [length_addablesList_of_isLastPartOne h]
  · rw [length_addablesList_of_not_isLastPartOne h]; exact Nat.le_succ _

/-- **Shifted boundary alternation (column step)**: `aᵢ.2 = dᵢ.2 + 1`. -/
theorem addablesList_snd_eq_cornersList_snd_add_one (S : ShiftedYoungDiagram) {i : ℕ}
    (hi : i < (cornersList S).length) :
    ((addablesList S)[i]'(lt_of_lt_of_le hi (length_cornersList_le_length_addablesList S))).2 =
      (cornersList S)[i].2 + 1 := by
  have hi_add := lt_of_lt_of_le hi (length_cornersList_le_length_addablesList S)
  have hi' : i < (shiftedCornerRows S).length := by
    simpa [cornersList_eq_map_shiftedCornerRows] using hi
  have hpos : 0 < rowEnd S (shiftedCornerRows S)[i] := by
    have := rowLen_pos_iff_lt_numRows.mpr (mem_shiftedCornerRows_lt_numRows (List.getElem_mem hi'))
    simp only [rowEnd]; omega
  have hcor : (cornersList S)[i].2 = rowEnd S (shiftedCornerRows S)[i] - 1 := by
    simp [cornersList_eq_map_shiftedCornerRows]
  rw [hcor, Nat.sub_add_cancel hpos]
  cases i with
  | zero =>
    have hadd : ((addablesList S)[0]'hi_add).2 = rowEnd S 0 := by
      simp [addablesList_eq_cons_map, rowEnd]
    rw [hadd]
    have hlt0 := mem_shiftedCornerRows_lt_numRows (List.getElem_mem hi')
    refine (eq_of_forall_not_mem_dropRows (rowEnd_anti S) (Nat.zero_le _) (Nat.le_of_lt hlt0)
      fun k _ hk hm ↦ ?_).symm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    have hj' : j < (shiftedCornerRows S).length := by
      by_cases h : IsLastPartOne S <;> simp [shiftedCornerRows, h] <;> omega
    have heq := shiftedCornerRows_getElem_eq_dropRows hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [← heq] at hk; exact lt_irrefl _ hk
    · have := List.pairwise_iff_getElem.mp (pairwise_lt_shiftedCornerRows S) 0 j hi' hj' hjpos
      omega
  | succ k =>
    have hk_drop : k < (dropRows S.numRows (rowEnd S)).length := by
      by_cases h : IsLastPartOne S <;> simp [shiftedCornerRows, h] at hi' ⊢ <;> omega
    have hadd : ((addablesList S)[k + 1]'hi_add).2 =
        rowEnd S ((dropRows S.numRows (rowEnd S))[k] + 1) := by simp [addablesList_eq_cons_map]
    rw [hadd]
    have hlt := List.pairwise_iff_getElem.mp (pairwise_lt_shiftedCornerRows S) k (k + 1)
      (Nat.lt_of_succ_lt hi') hi' (Nat.lt_add_one k)
    rw [shiftedCornerRows_getElem_eq_dropRows hk_drop] at hlt
    have hlt1 := mem_shiftedCornerRows_lt_numRows (List.getElem_mem hi')
    refine (eq_of_forall_not_mem_dropRows (rowEnd_anti S) hlt (Nat.le_of_lt hlt1)
      fun m hm1 hm2 hm ↦ ?_).symm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    have hj' : j < (shiftedCornerRows S).length := by
      by_cases h : IsLastPartOne S <;> simp [shiftedCornerRows, h] <;> omega
    have heq := shiftedCornerRows_getElem_eq_dropRows hj
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have := dropRows_getElem_lt hj hk_drop hjk; omega
    · omega
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkj) with rfl | hgt
      · rw [← heq] at hm2; exact lt_irrefl _ hm2
      · have := List.pairwise_iff_getElem.mp (pairwise_lt_shiftedCornerRows S) (k + 1) j hi' hj' hgt
        omega

/-- **Shifted boundary alternation (weak row ordering)**: `aᵢ.1 ≤ dᵢ.1`. -/
theorem addablesList_fst_le_cornersList_fst (S : ShiftedYoungDiagram) {i : ℕ}
    (hi : i < (cornersList S).length) :
    ((addablesList S)[i]'(lt_of_lt_of_le hi (length_cornersList_le_length_addablesList S))).1 ≤
      (cornersList S)[i].1 := by
  have hi_add := lt_of_lt_of_le hi (length_cornersList_le_length_addablesList S)
  have hi' : i < (shiftedCornerRows S).length := by
    simpa [cornersList_eq_map_shiftedCornerRows] using hi
  have hcor : (cornersList S)[i].1 = (shiftedCornerRows S)[i] := by
    simp [cornersList_eq_map_shiftedCornerRows]
  rw [hcor]
  cases i with
  | zero => simp [addablesList_eq_cons_map]
  | succ k =>
    have hk_drop : k < (dropRows S.numRows (rowEnd S)).length := by
      by_cases h : IsLastPartOne S <;> simp [shiftedCornerRows, h] at hi' ⊢ <;> omega
    have hadd : ((addablesList S)[k + 1]'hi_add).1 = (dropRows S.numRows (rowEnd S))[k] + 1 := by
      simp [addablesList_eq_cons_map]
    rw [hadd, ← shiftedCornerRows_getElem_eq_dropRows hk_drop]
    exact List.pairwise_iff_getElem.mp (pairwise_lt_shiftedCornerRows S) k (k + 1)
      (Nat.lt_of_succ_lt hi') hi' (Nat.lt_add_one k)

/-- **Shifted boundary alternation (strict row step)**: `aᵢ₊₁.1 = dᵢ.1 + 1`. -/
theorem addablesList_succ_fst_eq_cornersList_fst_add_one (S : ShiftedYoungDiagram) {i : ℕ}
    (hi : i + 1 < (addablesList S).length) :
    (addablesList S)[i + 1].1 =
      ((cornersList S)[i]'(by
        by_cases h : IsLastPartOne S
        · rw [← length_addablesList_of_isLastPartOne h]; omega
        · rw [length_addablesList_of_not_isLastPartOne h] at hi; omega)).1 + 1 := by
  have hi' : i < (dropRows S.numRows (rowEnd S)).length := by
    rw [addablesList_eq_cons_map, List.length_cons, List.length_map] at hi; omega
  have hadd : (addablesList S)[i + 1].1 = (dropRows S.numRows (rowEnd S))[i] + 1 := by
    simp [addablesList_eq_cons_map]
  have hcor : ((cornersList S)[i]'(by
      by_cases h : IsLastPartOne S
      · rw [← length_addablesList_of_isLastPartOne h]; omega
      · rw [length_addablesList_of_not_isLastPartOne h] at hi; omega)).1 =
      (dropRows S.numRows (rowEnd S))[i] := by
    simp [cornersList_eq_map_shiftedCornerRows, shiftedCornerRows_getElem_eq_dropRows hi']
  rw [hadd, hcor]

/-- When `¬ IsLastPartOne S`, the last addable cell is `(S.numRows, S.numRows)`. -/
theorem getLast!_addablesList_of_not_isLastPartOne {S : ShiftedYoungDiagram}
    (h : ¬ IsLastPartOne S) : (addablesList S).getLast! = (S.numRows, S.numRows) := by
  rw [addablesList_eq_cons_map]
  have h0 : rowEnd S 0 = S.rowLen 0 := by simp [rowEnd]
  rw [← h0]
  refine getLast!_cons_map_dropRows (fun hnum ↦ by
      simp [rowEnd, rowLen_eq_zero_of_numRows_le (by omega : S.numRows ≤ 0), hnum])
    (by simp [rowEnd, rowLen_eq_zero_of_numRows_le le_rfl]) fun hpos ↦ ?_
  refine mem_dropRows_rowEnd.mpr ⟨Nat.sub_lt hpos Nat.one_pos, ?_⟩
  have := rowLen_pos_iff_lt_numRows.mpr (Nat.sub_lt hpos Nat.one_pos)
  have hne1 : S.rowLen (S.numRows - 1) ≠ 1 := fun h1 ↦ h ⟨hpos, h1⟩
  rw [Nat.sub_add_cancel hpos, rowLen_eq_zero_of_numRows_le le_rfl]; omega

theorem corners_fst_lt_snd_of_not_isLastPartOne {S : ShiftedYoungDiagram}
    (h : ¬ IsLastPartOne S) {c : ℕ × ℕ} (hc : c ∈ corners S) : c.1 < c.2 := by
  rw [← mem_cornersList, cornersList_eq_map_shiftedCornerRows] at hc
  simp only [shiftedCornerRows, h, ↓reduceIte, List.mem_map] at hc
  rcases hc with ⟨r, hr, rfl⟩; have := (mem_dropRows_rowEnd.mp hr).2; simp only [rowEnd]; omega

theorem addablesList_fst_lt_snd_of_not_isLastPartOne {S : ShiftedYoungDiagram}
    (h : ¬ IsLastPartOne S) {i : ℕ} (hi : i < (cornersList S).length) :
    ((addablesList S)[i]'(by rw [length_addablesList_of_not_isLastPartOne h]; omega)).1 <
      ((addablesList S)[i]'(by rw [length_addablesList_of_not_isLastPartOne h]; omega)).2 := by
  have := addablesList_fst_le_cornersList_fst S hi
  have := addablesList_snd_eq_cornersList_snd_add_one S hi
  have := corners_fst_lt_snd_of_not_isLastPartOne h (mem_cornersList.mp (List.getElem_mem hi))
  omega

theorem getLast!_cornersList_of_isLastPartOne {S : ShiftedYoungDiagram} (h : IsLastPartOne S) :
    (cornersList S).getLast! = (S.numRows - 1, S.numRows - 1) := by
  rw [cornersList_eq_map_shiftedCornerRows]
  simp only [shiftedCornerRows, h, ↓reduceIte, List.map_append, List.map_singleton]
  rw [list_getLast!_eq_getLast _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
    List.getLast_append_singleton]; simp [rowEnd, h.2]

theorem cornersList_fst_lt_snd_of_isLastPartOne {S : ShiftedYoungDiagram}
    (h : IsLastPartOne S) {i : ℕ} (hi : i + 1 < (cornersList S).length) :
    ((cornersList S)[i]'(Nat.lt_of_succ_lt hi)).1 <
      ((cornersList S)[i]'(Nat.lt_of_succ_lt hi)).2 := by
  have hi' : i < (dropRows S.numRows (rowEnd S)).length := by
    rw [cornersList_eq_map_shiftedCornerRows] at hi
    simp only [shiftedCornerRows, h, ↓reduceIte, List.length_map, List.length_append,
      List.length_singleton] at hi; omega
  have := (mem_dropRows_rowEnd.mp (List.getElem_mem hi')).2
  simp only [cornersList_eq_map_shiftedCornerRows, List.getElem_map,
    shiftedCornerRows_getElem_eq_dropRows hi', rowEnd]; omega

theorem addables_fst_lt_snd_of_isLastPartOne {S : ShiftedYoungDiagram}
    (h : IsLastPartOne S) {c : ℕ × ℕ} (hc : c ∈ addables S) : c.1 < c.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (mem_addablesList.mpr hc)
  have hi' : i < (cornersList S).length := by rwa [← length_addablesList_of_isLastPartOne h]
  have := addablesList_fst_le_cornersList_fst S hi'
  have := addablesList_snd_eq_cornersList_snd_add_one S hi'
  have : (cornersList S)[i].1 ≤ (cornersList S)[i].2 :=
    (mem_iff.mp (mem_corners.mp (mem_cornersList.mp (List.getElem_mem hi'))).1).1
  omega

/-! ### 4. Shifted Weight Function, Uniqueness Theorem, and Non-Differentiality -/

/-- Shifted differential weight on grid coordinates: `r` on the diagonal, `2 * r` off-diagonal. -/
def shiftedCellWeight (r : ℕ) (c : ℕ × ℕ) : ℕ := if c.1 = c.2 then r else 2 * r
theorem shiftedCellWeight_def (r : ℕ) (c : ℕ × ℕ) :
    shiftedCellWeight r c = if c.1 = c.2 then r else 2 * r := by rfl
@[grind =] theorem shiftedCellWeight_toProd (r : ℕ) (p : Order.Octant) :
    shiftedCellWeight r (Order.Octant.toProd p) = Order.Octant.shiftedWeight r p := by rfl

private lemma list_map_shiftedCellWeight_of_forall_lt {l : List (ℕ × ℕ)} (r : ℕ)
    (h : ∀ c ∈ l, c.1 < c.2) : (l.map (shiftedCellWeight r)).sum = l.length * (2 * r) := by
  have hrep : l.map (shiftedCellWeight r) = List.replicate l.length (2 * r) := by
    refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; simp [shiftedCellWeight_def, ne_of_lt (h c hc)]
  rw [hrep, List.sum_replicate, smul_eq_mul]

/-- **Shifted differential weight equation** (Stanley 1990, Fomin 1994). -/
theorem sum_shiftedWeight_addables_eq (S : ShiftedYoungDiagram) (r : ℕ) :
    ∑ c ∈ corners S, shiftedCellWeight r c + r = ∑ q ∈ addables S, shiftedCellWeight r q := by
  rw [← toFinset_cornersList, List.sum_toFinset _ (nodup_cornersList S),
    ← toFinset_addablesList, List.sum_toFinset _ (nodup_addablesList S)]
  by_cases h : IsLastPartOne S
  · have hadd := list_map_shiftedCellWeight_of_forall_lt r fun q hq ↦
      addables_fst_lt_snd_of_isLastPartOne h (mem_addablesList.mp hq)
    have hcor : ((cornersList S).map (shiftedCellWeight r)).sum =
        (dropRows S.numRows (rowEnd S)).length * (2 * r) + r := by
      rw [cornersList_eq_map_shiftedCornerRows]
      simp only [shiftedCornerRows, h, ↓reduceIte, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, shiftedCellWeight_def, rowEnd, h.2,
        Nat.add_sub_cancel, ↓reduceIte]
      congr 1
      simpa [rowEnd] using list_map_shiftedCellWeight_of_forall_lt
        (l := (dropRows S.numRows (rowEnd S)).map fun k ↦ (k, rowEnd S k - 1)) r fun c hc ↦ by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
          have := (mem_dropRows_rowEnd.mp hk).2; simp only [rowEnd]; omega
    have hlen : (addablesList S).length = (dropRows S.numRows (rowEnd S)).length + 1 := by
      rw [addablesList_eq_cons_map, List.length_cons, List.length_map]
    rw [hcor, hadd, hlen]; ring
  · have hcor := list_map_shiftedCellWeight_of_forall_lt r fun c hc ↦
      corners_fst_lt_snd_of_not_isLastPartOne h (mem_cornersList.mp hc)
    have hlast : (addablesList S).getLast (addablesList_ne_nil S) = (S.numRows, S.numRows) := by
      rw [← list_getLast!_eq_getLast]; exact getLast!_addablesList_of_not_isLastPartOne h
    have hlen_dl : (addablesList S).dropLast.length = (cornersList S).length := by
      rw [List.length_dropLast, length_addablesList_of_not_isLastPartOne h]; omega
    have hadd : ((addablesList S).map (shiftedCellWeight r)).sum =
        (cornersList S).length * (2 * r) + r := by
      conv_lhs => rw [← List.dropLast_append_getLast (addablesList_ne_nil S)]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hlast,
        shiftedCellWeight_def]
      simp only [↓reduceIte]; congr 1; rw [← hlen_dl]
      exact list_map_shiftedCellWeight_of_forall_lt r fun q hq ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq; rw [List.getElem_dropLast]
        exact addablesList_fst_lt_snd_of_not_isLastPartOne h (by omega)
    rw [hcor, hadd]

end ShiftedYoungDiagram

namespace Order.Octant

/-- **Shifted differential weight equation on `FinLowerSet Order.Octant`**. -/
theorem sum_shiftedWeight_insertionPoints_eq (I : FinLowerSet Octant) (r : ℕ) :
    ∑ p ∈ I.deletionPoints, shiftedWeight r p + r =
      ∑ q ∈ insertionPoints I, shiftedWeight r q := by
  set S := ShiftedYoungDiagram.orderIsoFinLowerSet.symm I
  have hI : ShiftedYoungDiagram.orderIsoFinLowerSet S = I := OrderIso.apply_symm_apply _ I
  have hdel : ∑ p ∈ I.deletionPoints, shiftedWeight r p =
      ∑ c ∈ ShiftedYoungDiagram.corners S, ShiftedYoungDiagram.shiftedCellWeight r c := by
    rw [← ShiftedYoungDiagram.map_deletionPoints_orderIsoFinLowerSet S, hI, Finset.sum_map]; rfl
  have hins : ∑ q ∈ insertionPoints I, shiftedWeight r q =
      ∑ c ∈ ShiftedYoungDiagram.addables S, ShiftedYoungDiagram.shiftedCellWeight r c := by
    rw [← ShiftedYoungDiagram.map_insertionPoints_orderIsoFinLowerSet S, hI, Finset.sum_map]; rfl
  rw [hdel, hins]; exact ShiftedYoungDiagram.sum_shiftedWeight_addables_eq S r

private lemma insertionPoints_bot : insertionPoints (⊥ : FinLowerSet Octant) = {⊥} := by
  ext p; rw [mem_insertionPoints, Finset.mem_singleton, FinLowerSet.isInsertionPoint_bot_iff,
    Minimal, ← isMin_iff_eq_bot, IsMin]; simp only [true_and, true_imp_iff]

private lemma insertionPoints_Iic_diag (i : ℕ) :
    insertionPoints (FinLowerSet.Iic (⟨i, i, le_rfl⟩ : Octant)) =
      {⟨0, i + 1, Nat.zero_le _⟩} := by
  ext ⟨r, c, hrc⟩; rw [mem_insertionPoints, Finset.mem_singleton, isInsertionPoint_iff]
  simp only [FinLowerSet.mem_Iic, le_iff, Octant.ext_iff]
  refine ⟨fun ⟨hnot, hleft, hup⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ by
    subst h1; subst h2; exact ⟨by omega, fun _ ↦ ⟨Nat.zero_le _, by omega⟩, fun h ↦ by omega⟩⟩
  have hr : r = 0 := by by_contra hne; have := hup (Nat.pos_of_ne_zero hne); omega
  have := hleft (by omega : r < c); exact ⟨hr, by omega⟩

private lemma insertionPoints_Iic_of_lt {i j : ℕ} (hij : i < j) :
    insertionPoints (FinLowerSet.Iic (⟨i, j, Nat.le_of_lt hij⟩ : Octant)) =
      {⟨0, j + 1, Nat.zero_le _⟩, ⟨i + 1, i + 1, le_rfl⟩} := by
  ext ⟨r, c, hrc⟩
  rw [mem_insertionPoints, Finset.mem_insert, Finset.mem_singleton, isInsertionPoint_iff]
  simp only [FinLowerSet.mem_Iic, le_iff, Octant.ext_iff]
  refine ⟨fun ⟨hnot, hleft, hup⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ by
      subst h1; subst h2; exact ⟨by omega, fun _ ↦ ⟨Nat.zero_le _, by omega⟩, fun h ↦ by omega⟩)
    fun ⟨h1, h2⟩ ↦ by
      subst h1; subst h2; exact ⟨by omega, fun h ↦ by omega, fun _ ↦ ⟨by omega, by omega⟩⟩⟩
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · left; have := hleft (by omega : 0 < c); exact ⟨rfl, by omega⟩
  · right; have := hup hpos; have hr : r = i + 1 := by omega
    have hc : c = i + 1 := by by_contra hne; have := hleft (by omega : r < c); omega
    exact ⟨hr, hc⟩

private lemma deletionPoints_Iio_of_pos_lt {i j : ℕ} (hi : 0 < i) (hij : i < j) :
    (FinLowerSet.Iio (⟨i, j, Nat.le_of_lt hij⟩ : Octant)).deletionPoints =
      {⟨i - 1, j, (Nat.sub_le i 1).trans (Nat.le_of_lt hij)⟩,
        ⟨i, j - 1, Nat.le_sub_one_of_lt hij⟩} := by
  ext ⟨r, c, hrc⟩; rw [FinLowerSet.mem_deletionPoints, Finset.mem_insert, Finset.mem_singleton]
  simp only [Octant.ext_iff]
  constructor
  · intro hmax
    have hp := lt_iff.mp (FinLowerSet.mem_Iio.mp hmax.prop); dsimp only at hp
    rcases hp.2.2 with hrow | hcol
    · left
      let u : Octant := ⟨i - 1, j, (Nat.sub_le i 1).trans (Nat.le_of_lt hij)⟩
      have hu : u ∈ FinLowerSet.Iio (⟨i, j, Nat.le_of_lt hij⟩ : Octant) :=
        FinLowerSet.mem_Iio.mpr (lt_iff.mpr ⟨by dsimp [u]; omega, le_rfl,
          Or.inl (by dsimp [u]; omega)⟩)
      have hge := le_iff.mp (hmax.le_of_ge hu (le_iff.mpr ⟨by dsimp [u]; omega, hp.2.1⟩))
      dsimp [u] at hge; omega
    · right
      let v : Octant := ⟨i, j - 1, Nat.le_sub_one_of_lt hij⟩
      have hv : v ∈ FinLowerSet.Iio (⟨i, j, Nat.le_of_lt hij⟩ : Octant) :=
        FinLowerSet.mem_Iio.mpr (lt_iff.mpr ⟨le_rfl, by dsimp [v]; omega,
          Or.inr (by dsimp [v]; omega)⟩)
      have hge := le_iff.mp (hmax.le_of_ge hv (le_iff.mpr ⟨hp.1, by dsimp [v]; omega⟩))
      dsimp [v] at hge; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨FinLowerSet.mem_Iio.mpr (lt_iff.mpr ⟨by dsimp only; omega, le_rfl,
        Or.inl (by dsimp only; omega)⟩), fun q hq hpq ↦ ?_⟩
      have hql := lt_iff.mp (FinLowerSet.mem_Iio.mp hq); have hpql := le_iff.mp hpq
      dsimp only at hql hpql; rw [le_iff]; dsimp only; rcases hql.2.2 with h1 | h2 <;> omega
    · refine ⟨FinLowerSet.mem_Iio.mpr (lt_iff.mpr ⟨le_rfl, by dsimp only; omega,
        Or.inr (by dsimp only; omega)⟩), fun q hq hpq ↦ ?_⟩
      have hql := lt_iff.mp (FinLowerSet.mem_Iio.mp hq); have hpql := le_iff.mp hpq
      dsimp only at hql hpql; rw [le_iff]; dsimp only; rcases hql.2.2 with h1 | h2 <;> omega

private lemma insertionPoints_Iio_succ {i : ℕ} (hi : 0 < i) :
    insertionPoints (FinLowerSet.Iio (⟨i, i + 1, Nat.le_succ i⟩ : Octant)) =
      {⟨0, i + 2, Nat.zero_le _⟩, ⟨i, i + 1, Nat.le_succ i⟩} := by
  ext ⟨r, c, hrc⟩
  rw [mem_insertionPoints, Finset.mem_insert, Finset.mem_singleton, isInsertionPoint_iff]
  simp only [FinLowerSet.mem_Iio, lt_iff, Octant.ext_iff]
  constructor
  · rintro ⟨hnot, hleft, hup⟩
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · left; have := hleft (by omega : 0 < c); omega
    · right; have := hup hpos; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by omega, fun _ ↦ ⟨Nat.zero_le _, by omega, Or.inl hi⟩, fun h ↦ by omega⟩
    · exact ⟨by omega, fun _ ↦ ⟨le_rfl, by omega, Or.inr (by omega)⟩,
        fun _ ↦ ⟨by omega, le_rfl, Or.inl (by omega)⟩⟩

private lemma insertionPoints_Iio_of_succ_lt {i j : ℕ} (hi : 0 < i) (hij : i + 1 < j) :
    insertionPoints (FinLowerSet.Iio (⟨i, j, by omega⟩ : Octant)) =
      {⟨0, j + 1, Nat.zero_le _⟩, ⟨i + 1, i + 1, le_rfl⟩, ⟨i, j, by omega⟩} := by
  ext ⟨r, c, hrc⟩
  rw [mem_insertionPoints, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
    isInsertionPoint_iff]
  simp only [FinLowerSet.mem_Iio, lt_iff, Octant.ext_iff]
  constructor
  · rintro ⟨hnot, hleft, hup⟩
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · left; have := hleft (by omega : 0 < c); omega
    · have := hup hpos
      by_cases hrow : r = i + 1
      · right; left
        have hc : c = i + 1 := by by_contra hne; have := hleft (by omega : r < c); omega
        exact ⟨hrow, hc⟩
      · right; right; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by omega, fun _ ↦ ⟨Nat.zero_le _, by omega, Or.inl hi⟩, fun h ↦ by omega⟩
    · exact ⟨by omega, fun h ↦ by omega, fun _ ↦ ⟨by omega, by omega, Or.inr (by omega)⟩⟩
    · exact ⟨by omega, fun _ ↦ ⟨le_rfl, by omega, Or.inr (by omega)⟩,
        fun _ ↦ ⟨by omega, le_rfl, Or.inl (by omega)⟩⟩

/-- **Uniqueness of the shifted weight function over `ℤ`** (Stanley 1990, Fomin 1994). -/
theorem shiftedWeight_unique_int {r : ℤ} {w : Octant → ℤ}
    (hw : ∀ I : FinLowerSet Octant,
      ∑ p ∈ I.deletionPoints, w p + r = ∑ q ∈ insertionPoints I, w q) :
    ∀ p : Octant, w p = if p.row = p.col then r else 2 * r := by
  have hbot : w ⟨0, 0, le_rfl⟩ = r := by
    have h := hw ⊥
    rw [FinLowerSet.deletionPoints_bot, Finset.sum_empty, zero_add,
      insertionPoints_bot, Finset.sum_singleton] at h; exact h.symm
  have hdiag : ∀ i : ℕ, w ⟨i, i, le_rfl⟩ + r = w ⟨0, i + 1, Nat.zero_le _⟩ := fun i ↦ by
    have h := hw (FinLowerSet.Iic ⟨i, i, le_rfl⟩)
    rwa [FinLowerSet.deletionPoints_Iic, Finset.sum_singleton,
      insertionPoints_Iic_diag, Finset.sum_singleton] at h
  have hoff : ∀ i j : ℕ, (hij : i < j) → w ⟨i, j, Nat.le_of_lt hij⟩ + r =
      w ⟨0, j + 1, Nat.zero_le _⟩ + w ⟨i + 1, i + 1, le_rfl⟩ := fun i j hij ↦ by
    have h := hw (FinLowerSet.Iic ⟨i, j, Nat.le_of_lt hij⟩)
    have hne : (⟨0, j + 1, Nat.zero_le _⟩ : Octant) ≠ ⟨i + 1, i + 1, le_rfl⟩ :=
      fun e ↦ by have := congrArg Octant.row e; dsimp only at this; omega
    rwa [FinLowerSet.deletionPoints_Iic, Finset.sum_singleton,
      insertionPoints_Iic_of_lt hij, Finset.sum_pair hne] at h
  have hIio_succ : ∀ i : ℕ, (hi : 0 < i) → w ⟨i - 1, i + 1, by omega⟩ + w ⟨i, i, le_rfl⟩ + r =
      w ⟨0, i + 2, Nat.zero_le _⟩ + w ⟨i, i + 1, Nat.le_succ i⟩ := fun i hi ↦ by
    have h := hw (FinLowerSet.Iio ⟨i, i + 1, Nat.le_succ i⟩)
    have hne1 : (⟨i - 1, i + 1, by omega⟩ : Octant) ≠ ⟨i, i, le_rfl⟩ :=
      fun e ↦ by have := congrArg Octant.row e; dsimp only at this; omega
    have hne2 : (⟨0, i + 2, Nat.zero_le _⟩ : Octant) ≠ ⟨i, i + 1, Nat.le_succ i⟩ :=
      fun e ↦ by have := congrArg Octant.row e; dsimp only at this; omega
    have hd := deletionPoints_Iio_of_pos_lt hi (Nat.lt_add_one i)
    simp only [Nat.add_sub_cancel] at hd
    rwa [hd, Finset.sum_pair hne1, insertionPoints_Iio_succ hi, Finset.sum_pair hne2] at h
  have hIio_lt : ∀ i j : ℕ, (hi : 0 < i) → (hij : i + 1 < j) →
      w ⟨i - 1, j, by omega⟩ + w ⟨i, j - 1, by omega⟩ + r =
        w ⟨0, j + 1, Nat.zero_le _⟩ + w ⟨i + 1, i + 1, le_rfl⟩ + w ⟨i, j, by omega⟩ :=
    fun i j hi hij ↦ by
      have h := hw (FinLowerSet.Iio ⟨i, j, by omega⟩)
      have hne1 : (⟨i - 1, j, by omega⟩ : Octant) ≠ ⟨i, j - 1, by omega⟩ :=
        fun e ↦ by have := congrArg Octant.row e; dsimp only at this; omega
      have hne2 : (⟨0, j + 1, Nat.zero_le _⟩ : Octant) ∉
          ({⟨i + 1, i + 1, le_rfl⟩, ⟨i, j, by omega⟩} : Finset Octant) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Octant.ext_iff]; omega
      have hne3 : (⟨i + 1, i + 1, le_rfl⟩ : Octant) ≠ ⟨i, j, by omega⟩ :=
        fun e ↦ by have := congrArg Octant.row e; dsimp only at this; omega
      rw [deletionPoints_Iio_of_pos_lt hi (by omega), Finset.sum_pair hne1,
        insertionPoints_Iio_of_succ_lt hi hij, Finset.sum_insert hne2, Finset.sum_pair hne3] at h
      linarith
  suffices hmain : ∀ m : ℕ, ∀ p : Octant, p.col ≤ m →
      w p = if p.row = p.col then r else 2 * r from fun p ↦ hmain p.col p le_rfl
  intro m; induction m with
  | zero =>
    intro ⟨row, col, hrc⟩ hp; dsimp only at hp
    obtain rfl : row = 0 := by omega
    obtain rfl : col = 0 := by omega
    simpa using hbot
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have h01 : w ⟨0, 1, Nat.zero_le 1⟩ = 2 * r := by have := hdiag 0; linarith
      have h11 : w ⟨1, 1, le_rfl⟩ = r := by have := hoff 0 1 Nat.one_pos; have := hdiag 1; linarith
      intro ⟨row, col, hrc⟩ hp; dsimp only at hp
      rcases lt_or_eq_of_le hp with hlt | rfl
      · exact ih ⟨row, col, hrc⟩ (Nat.lt_succ_iff.mp hlt)
      · rcases Nat.eq_zero_or_pos row with rfl | hpos
        · simpa using h01
        · obtain rfl : row = 1 := by omega
          simpa using h11
    · have h0m : w ⟨0, m + 1, Nat.zero_le _⟩ = 2 * r := by
        have := hdiag m; have hmm := ih ⟨m, m, le_rfl⟩ le_rfl
        simp only [↓reduceIte] at hmm; linarith
      have hoff_row : ∀ a : ℕ, (ha : a < m) → w ⟨a, m + 1, by omega⟩ = 2 * r := by
        intro a; induction a with
        | zero => intro _; exact h0m
        | succ k ihk =>
          intro hk
          have e1 := hIio_lt (k + 1) (m + 1) (Nat.succ_pos k) (by omega)
          have e2 := hoff (k + 1) (m + 1) (by omega); have hprev := ihk (by omega)
          have hleft : w ⟨k + 1, m, by omega⟩ = 2 * r := by
            simpa [ne_of_lt (by omega : k + 1 < m)] using ih ⟨k + 1, m, by omega⟩ le_rfl
          simp only [Nat.add_sub_cancel] at e1; linarith
      have htop : w ⟨m, m + 1, Nat.le_succ m⟩ = 2 * r ∧ w ⟨m + 1, m + 1, le_rfl⟩ = r := by
        have e1 := hIio_succ m hmpos; have e2 := hoff m (m + 1) (Nat.lt_add_one m)
        have e3 := hdiag (m + 1); have hprev := hoff_row (m - 1) (by omega)
        have hmm : w ⟨m, m, le_rfl⟩ = r := by simpa using ih ⟨m, m, le_rfl⟩ le_rfl
        constructor <;> linarith
      intro ⟨row, col, hrc⟩ hp; dsimp only at hp
      rcases lt_or_eq_of_le hp with hlt | rfl
      · exact ih ⟨row, col, hrc⟩ (Nat.lt_succ_iff.mp hlt)
      · rcases lt_or_eq_of_le hrc with hlt | rfl
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hrow_lt | rfl
          · simpa [ne_of_lt hlt] using hoff_row row hrow_lt
          · simpa [ne_of_lt (Nat.lt_add_one row)] using htop.1
        · simpa using htop.2

/-- **Uniqueness of the shifted weight function over `ℕ`** (Stanley 1990, Fomin 1994). -/
theorem shiftedWeight_unique {r : ℕ} {w : Octant → ℕ}
    (hw : ∀ I : FinLowerSet Octant,
      ∑ p ∈ I.deletionPoints, w p + r = ∑ q ∈ insertionPoints I, w q) :
    ∀ p : Octant, w p = shiftedWeight r p := by
  have hint := shiftedWeight_unique_int (r := (r : ℤ)) (w := fun p ↦ (w p : ℤ)) fun I ↦ by
    have h := congrArg (Nat.cast (R := ℤ)) (hw I); push_cast at h; exact h
  intro p; have hp := hint p; rw [shiftedWeight_def]
  split_ifs at hp ⊢
  · exact Int.ofNat.inj hp
  · exact Int.ofNat.inj (by simpa [Nat.cast_mul] using hp)

end Order.Octant

namespace ShiftedYoungDiagram

/-- **Impossibility of an unweighted shifted differential poset**: `ShiftedYoungDiagram` is not an
`r`-differential poset for any `r : ℕ`. -/
theorem not_isDifferentialPoset (r : ℕ) : ¬ Order.IsDifferentialPoset r ShiftedYoungDiagram := by
  intro h
  have hiff := FinLowerSet.isDifferentialPoset_iff.mp
    ((OrderIso.isDifferentialPoset_iff orderIsoFinLowerSet).mp h)
  have hw : ∀ I : FinLowerSet Order.Octant,
      ∑ _p ∈ I.deletionPoints, (1 : ℕ) + r = ∑ _q ∈ Order.Octant.insertionPoints I, (1 : ℕ) := by
    intro I
    have hset : {x : Order.Octant | I.IsInsertionPoint x} =
        (Order.Octant.insertionPoints I : Set Order.Octant) := by
      ext x; exact Order.Octant.mem_insertionPoints.symm
    have hc := (hiff I).2; rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hc
    simpa using hc.symm
  have huniq := Order.Octant.shiftedWeight_unique hw
  have h0 := huniq ⟨0, 0, le_rfl⟩; have h1 := huniq ⟨0, 1, Nat.zero_le 1⟩
  simp only [Order.Octant.shiftedWeight_def, ↓reduceIte, show (0 : ℕ) ≠ 1 by omega] at h0 h1
  omega

end ShiftedYoungDiagram

end PaperLib
