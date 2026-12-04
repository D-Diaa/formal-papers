module

public import PaperLib.Combinatorics.LatinSquare.RoutedRowBalance

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Local Column Cycles and Protected Routed Two-Row Exchanges

This module provides the reusable column-cycle and router-chaining primitives for pointwise cell
reassignment on a prolonged abelian carrier `(ZMod m × (Fin D → ZMod 2)) ⊕ Fin t`:

1. **Single-column `3`-cycles, `4`-cycles, and Kronecker row-multiset indicators
   (`LatinSquare.rowInd`, `LatinSquare.colCycle3`, `LatinSquare.colCycle4`)**: Kronecker indicators
   `rowInd r₀ r s` track row-multiset shifts across all rows uniformly without case-splitting on
   row coincidences, while `colCycle3` and `colCycle4` execute `3`-row and `4`-row cyclic shifts
   inside a single column and reconstruct row bijectivity once row multisets cancel.
2. **Locked-cell sparsity and protected router steps (`LatinSquare.IsLockedSparse`,
   `LatinSquare.IsRouterEndpointReady`, `LatinSquare.exists_protected_routed_twoRowSwap`)**: given a
   prefix swap list `sw_prev` and a set `P_fut` of at most `10` future router endpoint cells in
   `G × G`, `exists_protected_routed_twoRowSwap` appends an `A`-avoiding routed two-row exchange
   disjoint from `locked`, `colSwapCells sw_prev`, and `P_fut`.

## Main declarations

- `LatinSquare.rowInd`, `LatinSquare.rowInd_self`,
  `LatinSquare.ValidColSwapList.rowMultiset_rowInd`: Kronecker row-multiset indicators and uniform
  row-multiset balance equations for valid column-swap lists.
- `LatinSquare.colCycle3`, `LatinSquare.colCycle4`, `LatinSquare.colCycle3_length`,
  `LatinSquare.colCycle4_length`, `LatinSquare.colCycle3_col`, `LatinSquare.colCycle4_col`,
  `LatinSquare.colSwapCells_col_eq`, `LatinSquare.colCycle3_cells`, `LatinSquare.colCycle4_cells`,
  `LatinSquare.applyColSwaps_colCycle3_eval`, `LatinSquare.applyColSwaps_colCycle4_eval`,
  `LatinSquare.rowMultiset_colCycle3_rowInd`, `LatinSquare.rowMultiset_colCycle4_rowInd`,
  `LatinSquare.applyColSwaps_congr_col`, `LatinSquare.row_bijective_of_rowMultiset_eq`: local
  `3`-cycle and `4`-cycle column trades and row-bijectivity recovery.
- `LatinSquare.IsLockedSparse`, `LatinSquare.IsRouterEndpointReady`,
  `LatinSquare.card_not_isRouterEndpointReady_fixedRow_le`,
  `LatinSquare.card_not_isRouterEndpointReady_fixedSym_le`,
  `LatinSquare.exists_protected_routed_twoRowSwap`: locked-cell slice sparsity, router-endpoint
  readiness bounds, and protected router chaining.
-/

public section

namespace LatinSquare

/-! ### Single-column `3`-cycles, `4`-cycles, and Kronecker row-multiset indicators -/

section LocalColumnCycles

/-- Kronecker row-multiset indicator: singleton `{s}` at row `r = r₀` and `0` on all other rows. -/
def rowInd {α : Type*} [DecidableEq α] (r₀ r s : α) : Multiset α :=
  if r = r₀ then {s} else 0

/-- Diagonal evaluation `rowInd r r s = {s}`. -/
@[simp]
theorem rowInd_self {α : Type*} [DecidableEq α] (r s : α) : rowInd r r s = {s} := by
  simp [rowInd]

private lemma rowMultiset_colSwap_rowInd {α : Type*} [Fintype α] [DecidableEq α]
    (M : α → α → α) (c : α) {r₁ r₂ : α} (hne : r₁ ≠ r₂) (r : α) :
    rowMultiset (colSwap M c r₁ r₂) r + rowInd r₁ r (M r₁ c) + rowInd r₂ r (M r₂ c) =
      rowMultiset M r + rowInd r₁ r (M r₂ c) + rowInd r₂ r (M r₁ c) := by
  by_cases hr₁ : r = r₁
  · subst hr₁
    simp only [rowInd, hne, ↓reduceIte, add_zero]
    exact rowMultiset_colSwap_left M c r r₂
  · by_cases hr₂ : r = r₂
    · subst hr₂
      simp only [rowInd, hr₁, ↓reduceIte, add_zero]
      exact rowMultiset_colSwap_right M c r₁ r
    · simp only [rowInd, hr₁, hr₂, ↓reduceIte, add_zero]
      exact rowMultiset_colSwap_of_ne M c hr₁ hr₂

/-- Uniform Kronecker row-multiset identity across all rows `r` for a `ValidColSwapList`. -/
theorem ValidColSwapList.rowMultiset_rowInd {α : Type*} [Fintype α] [DecidableEq α]
    {M : α → α → α} {A : α → α → Finset α} {allowed : Finset (α × α)}
    {r_a r_b a b : α} {sw : List (α × α × α)}
    (h : ValidColSwapList M A allowed r_a r_b a b sw)
    (hr_or : a = b ∨ r_a ≠ r_b) (r : α) :
    rowMultiset (applyColSwaps M sw) r + rowInd r_a r a + rowInd r_b r b =
      rowMultiset M r + rowInd r_a r b + rowInd r_b r a := by
  rcases hr_or with rfl | hne
  · by_cases hra : r = r_a
    · subst hra
      have hrm : rowMultiset (applyColSwaps M sw) r = rowMultiset M r :=
        add_right_cancel h.2.2.2.1
      rw [hrm]
    · by_cases hrb : r = r_b
      · subst hrb
        have hrm : rowMultiset (applyColSwaps M sw) r = rowMultiset M r :=
          add_right_cancel h.2.2.2.2
        rw [hrm]
      · rw [h.2.2.1 r hra hrb]
  · by_cases hra : r = r_a
    · subst hra
      simp only [rowInd, hne, ↓reduceIte, add_zero]
      exact h.2.2.2.1
    · by_cases hrb : r = r_b
      · subst hrb
        simp only [rowInd, hra, ↓reduceIte, add_zero]
        exact h.2.2.2.2
      · simp only [rowInd, hra, hrb, ↓reduceIte, add_zero]
        exact h.2.2.1 r hra hrb

/-- Two-swap list implementing a `3`-cycle `(r₁, r₂, r₃)` of values `(M r₂ c, M r₃ c, M r₁ c)` in
column `c`. -/
def colCycle3 {α : Type*} (c r₁ r₂ r₃ : α) : List (α × α × α) :=
  [(c, r₁, r₂), (c, r₂, r₃)]

/-- Three-swap list implementing a `4`-cycle `(r₁, r₂, r₃, r₄)` of values
`(M r₂ c, M r₃ c, M r₄ c, M r₁ c)` in column `c`. -/
def colCycle4 {α : Type*} (c r₁ r₂ r₃ r₄ : α) : List (α × α × α) :=
  [(c, r₁, r₂), (c, r₂, r₃), (c, r₃, r₄)]

/-- Swap count `(colCycle3 c r₁ r₂ r₃).length = 2`. -/
@[simp]
theorem colCycle3_length {α : Type*} (c r₁ r₂ r₃ : α) :
    (colCycle3 c r₁ r₂ r₃).length = 2 := by rfl

/-- Swap count `(colCycle4 c r₁ r₂ r₃ r₄).length = 3`. -/
@[simp]
theorem colCycle4_length {α : Type*} (c r₁ r₂ r₃ r₄ : α) :
    (colCycle4 c r₁ r₂ r₃ r₄).length = 3 := by rfl

/-- Every swap in `colCycle3 c r₁ r₂ r₃` acts on column `c`. -/
theorem colCycle3_col {α : Type*} (c r₁ r₂ r₃ : α) :
    ∀ x ∈ colCycle3 c r₁ r₂ r₃, x.1 = c := by
  simp [colCycle3]

/-- Every swap in `colCycle4 c r₁ r₂ r₃ r₄` acts on column `c`. -/
theorem colCycle4_col {α : Type*} (c r₁ r₂ r₃ r₄ : α) :
    ∀ x ∈ colCycle4 c r₁ r₂ r₃ r₄, x.1 = c := by
  simp [colCycle4]

/-- Every cell touched by a swap list supported on column `c` has second coordinate `c`. -/
theorem colSwapCells_col_eq {α : Type*} [DecidableEq α] {c : α} :
    ∀ {sw : List (α × α × α)}, (∀ t ∈ sw, t.1 = c) → ∀ rc ∈ colSwapCells sw, rc.2 = c
  | [], _, _, hrc => (Finset.notMem_empty _ hrc).elim
  | (c', r₁, r₂) :: rest, hsw, rc, hrc => by
    have hc' : c' = c := hsw _ (List.mem_cons_self ..)
    subst hc'
    simp only [colSwapCells_cons, Finset.mem_insert] at hrc
    rcases hrc with rfl | rfl | hrest
    · rfl
    · rfl
    · exact colSwapCells_col_eq (fun t ht ↦ hsw t (List.mem_cons_of_mem _ ht)) rc hrest

/-- Exact cell footprint of `colCycle3 c r₁ r₂ r₃`. -/
theorem colCycle3_cells {α : Type*} [DecidableEq α] (c r₁ r₂ r₃ : α) :
    colSwapCells (colCycle3 c r₁ r₂ r₃) = {(r₁, c), (r₂, c), (r₃, c)} := by
  ext rc
  simp only [colCycle3, colSwapCells_cons, colSwapCells_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false, Finset.mem_singleton]
  tauto

/-- Exact cell footprint of `colCycle4 c r₁ r₂ r₃ r₄`. -/
theorem colCycle4_cells {α : Type*} [DecidableEq α] (c r₁ r₂ r₃ r₄ : α) :
    colSwapCells (colCycle4 c r₁ r₂ r₃ r₄) = {(r₁, c), (r₂, c), (r₃, c), (r₄, c)} := by
  ext rc
  simp only [colCycle4, colSwapCells_cons, colSwapCells_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false, Finset.mem_singleton]
  tauto

/-- Pointwise evaluation of `colCycle3 c r₁ r₂ r₃` on pairwise distinct rows `r₁, r₂, r₃`. -/
theorem applyColSwaps_colCycle3_eval {α : Type*} [DecidableEq α]
    (M : α → α → α) (c : α) {r₁ r₂ r₃ : α}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    applyColSwaps M (colCycle3 c r₁ r₂ r₃) r₁ c = M r₂ c ∧
    applyColSwaps M (colCycle3 c r₁ r₂ r₃) r₂ c = M r₃ c ∧
    applyColSwaps M (colCycle3 c r₁ r₂ r₃) r₃ c = M r₁ c := by
  simp only [colCycle3, applyColSwaps_cons, applyColSwaps_nil]
  refine ⟨?_, ?_, ?_⟩
  · rw [colSwap_apply_of_ne_row _ c c h12 h13, colSwap_apply_left]
  · rw [colSwap_apply_left, colSwap_apply_of_ne_row _ c c h13.symm h23.symm]
  · rw [colSwap_apply_right, colSwap_apply_right]

/-- Pointwise evaluation of `colCycle4 c r₁ r₂ r₃ r₄` on pairwise distinct rows `r₁, r₂, r₃, r₄`. -/
theorem applyColSwaps_colCycle4_eval {α : Type*} [DecidableEq α]
    (M : α → α → α) (c : α) {r₁ r₂ r₃ r₄ : α}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h14 : r₁ ≠ r₄)
    (h23 : r₂ ≠ r₃) (h24 : r₂ ≠ r₄) (h34 : r₃ ≠ r₄) :
    applyColSwaps M (colCycle4 c r₁ r₂ r₃ r₄) r₁ c = M r₂ c ∧
    applyColSwaps M (colCycle4 c r₁ r₂ r₃ r₄) r₂ c = M r₃ c ∧
    applyColSwaps M (colCycle4 c r₁ r₂ r₃ r₄) r₃ c = M r₄ c ∧
    applyColSwaps M (colCycle4 c r₁ r₂ r₃ r₄) r₄ c = M r₁ c := by
  have heq : applyColSwaps M (colCycle4 c r₁ r₂ r₃ r₄) =
      colSwap (applyColSwaps M (colCycle3 c r₁ r₂ r₃)) c r₃ r₄ := rfl
  obtain ⟨e1, e2, e3⟩ := applyColSwaps_colCycle3_eval M c h12 h13 h23
  rw [heq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [colSwap_apply_of_ne_row _ c c h13 h14, e1]
  · rw [colSwap_apply_of_ne_row _ c c h23 h24, e2]
  · rw [colSwap_apply_left, applyColSwaps_eq_of_notMem M (colCycle3 c r₁ r₂ r₃)]
    rw [colCycle3_cells]
    simp [h14.symm, h24.symm, h34.symm]
  · rw [colSwap_apply_right, e3]

/-- Uniform Kronecker row-multiset identity for `colCycle3 c r₁ r₂ r₃`. -/
theorem rowMultiset_colCycle3_rowInd {α : Type*} [Fintype α] [DecidableEq α]
    (M : α → α → α) (c : α) {r₁ r₂ r₃ : α}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) (r : α) :
    rowMultiset (applyColSwaps M (colCycle3 c r₁ r₂ r₃)) r +
        rowInd r₁ r (M r₁ c) + rowInd r₂ r (M r₂ c) + rowInd r₃ r (M r₃ c) =
      rowMultiset M r +
        rowInd r₁ r (M r₂ c) + rowInd r₂ r (M r₃ c) + rowInd r₃ r (M r₁ c) := by
  let M₁ := colSwap M c r₁ r₂
  have s1 := rowMultiset_colSwap_rowInd M c h12 r
  have s2 := rowMultiset_colSwap_rowInd M₁ c h23 r
  have hm2 : M₁ r₂ c = M r₁ c := colSwap_apply_right M c r₁ r₂
  have hm3 : M₁ r₃ c = M r₃ c := colSwap_apply_of_ne_row M c c h13.symm h23.symm
  rw [hm2, hm3] at s2
  change rowMultiset (colSwap M₁ c r₂ r₃) r + _ + _ + _ = _
  apply add_right_cancel (b := rowInd r₂ r (M r₁ c))
  calc rowMultiset (colSwap M₁ c r₂ r₃) r + rowInd r₁ r (M r₁ c) +
          rowInd r₂ r (M r₂ c) + rowInd r₃ r (M r₃ c) + rowInd r₂ r (M r₁ c)
      = (rowMultiset (colSwap M₁ c r₂ r₃) r + rowInd r₂ r (M r₁ c) + rowInd r₃ r (M r₃ c)) +
          rowInd r₁ r (M r₁ c) + rowInd r₂ r (M r₂ c) := by abel
    _ = (rowMultiset M₁ r + rowInd r₂ r (M r₃ c) + rowInd r₃ r (M r₁ c)) +
          rowInd r₁ r (M r₁ c) + rowInd r₂ r (M r₂ c) := by rw [s2]
    _ = (rowMultiset M₁ r + rowInd r₁ r (M r₁ c) + rowInd r₂ r (M r₂ c)) +
          rowInd r₂ r (M r₃ c) + rowInd r₃ r (M r₁ c) := by abel
    _ = (rowMultiset M r + rowInd r₁ r (M r₂ c) + rowInd r₂ r (M r₁ c)) +
          rowInd r₂ r (M r₃ c) + rowInd r₃ r (M r₁ c) := by rw [s1]
    _ = rowMultiset M r + rowInd r₁ r (M r₂ c) + rowInd r₂ r (M r₃ c) +
          rowInd r₃ r (M r₁ c) + rowInd r₂ r (M r₁ c) := by abel

/-- Uniform Kronecker row-multiset identity for `colCycle4 c r₁ r₂ r₃ r₄`. -/
theorem rowMultiset_colCycle4_rowInd {α : Type*} [Fintype α] [DecidableEq α]
    (M : α → α → α) (c : α) {r₁ r₂ r₃ r₄ : α}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h14 : r₁ ≠ r₄)
    (h23 : r₂ ≠ r₃) (h24 : r₂ ≠ r₄) (h34 : r₃ ≠ r₄) (r : α) :
    rowMultiset (applyColSwaps M (colCycle4 c r₁ r₂ r₃ r₄)) r +
        rowInd r₁ r (M r₁ c) + rowInd r₂ r (M r₂ c) +
        rowInd r₃ r (M r₃ c) + rowInd r₄ r (M r₄ c) =
      rowMultiset M r +
        rowInd r₁ r (M r₂ c) + rowInd r₂ r (M r₃ c) +
        rowInd r₃ r (M r₄ c) + rowInd r₄ r (M r₁ c) := by
  let M₃ := applyColSwaps M (colCycle3 c r₁ r₂ r₃)
  have s1 := rowMultiset_colCycle3_rowInd M c h12 h13 h23 r
  have s2 := rowMultiset_colSwap_rowInd M₃ c h34 r
  have hm3 : M₃ r₃ c = M r₁ c := (applyColSwaps_colCycle3_eval M c h12 h13 h23).2.2
  have hm4 : M₃ r₄ c = M r₄ c := by
    apply applyColSwaps_eq_of_notMem M (colCycle3 c r₁ r₂ r₃)
    rw [colCycle3_cells]; simp [h14.symm, h24.symm, h34.symm]
  rw [hm3, hm4] at s2
  change rowMultiset (colSwap M₃ c r₃ r₄) r + _ + _ + _ + _ = _
  apply add_right_cancel (b := rowInd r₃ r (M r₁ c))
  calc rowMultiset (colSwap M₃ c r₃ r₄) r + rowInd r₁ r (M r₁ c) + rowInd r₂ r (M r₂ c) +
          rowInd r₃ r (M r₃ c) + rowInd r₄ r (M r₄ c) + rowInd r₃ r (M r₁ c)
      = (rowMultiset (colSwap M₃ c r₃ r₄) r + rowInd r₃ r (M r₁ c) + rowInd r₄ r (M r₄ c)) +
          rowInd r₁ r (M r₁ c) + rowInd r₂ r (M r₂ c) + rowInd r₃ r (M r₃ c) := by abel
    _ = (rowMultiset M₃ r + rowInd r₃ r (M r₄ c) + rowInd r₄ r (M r₁ c)) +
          rowInd r₁ r (M r₁ c) + rowInd r₂ r (M r₂ c) + rowInd r₃ r (M r₃ c) := by rw [s2]
    _ = (rowMultiset M₃ r + rowInd r₁ r (M r₁ c) + rowInd r₂ r (M r₂ c) + rowInd r₃ r (M r₃ c)) +
          rowInd r₃ r (M r₄ c) + rowInd r₄ r (M r₁ c) := by abel
    _ = (rowMultiset M r + rowInd r₁ r (M r₂ c) + rowInd r₂ r (M r₃ c) + rowInd r₃ r (M r₁ c)) +
          rowInd r₃ r (M r₄ c) + rowInd r₄ r (M r₁ c) := by rw [s1]
    _ = rowMultiset M r + rowInd r₁ r (M r₂ c) + rowInd r₂ r (M r₃ c) +
          rowInd r₃ r (M r₄ c) + rowInd r₄ r (M r₁ c) + rowInd r₃ r (M r₁ c) := by abel

/-- Swaps restricted to column `c` depend on `M` only through column `c`. -/
theorem applyColSwaps_congr_col {α : Type*} [DecidableEq α] {c : α}
    {M₁ M₂ : α → α → α} (hM : ∀ r, M₁ r c = M₂ r c) :
    ∀ (sw : List (α × α × α)), (∀ t ∈ sw, t.1 = c) →
      ∀ r, applyColSwaps M₁ sw r c = applyColSwaps M₂ sw r c
  | [], _, r => hM r
  | (c', r₁, r₂) :: rest, hsw, r => by
    have hc' : c' = c := hsw _ (List.mem_cons_self ..)
    subst hc'
    refine applyColSwaps_congr_col (fun r' ↦ ?_) rest
      (fun t ht ↦ hsw t (List.mem_cons_of_mem _ ht)) r
    simp only [colSwap_def, ↓reduceIte]
    exact hM _

/-- If every row of `M` has the same multiset as the corresponding row of a Latin square `L₀`, then
every row of `M` is bijective. -/
theorem row_bijective_of_rowMultiset_eq {α : Type*} [Fintype α]
    (L₀ : LatinSquare α) {M : α → α → α}
    (hrow : ∀ r, rowMultiset M r = rowMultiset L₀ r) (r : α) :
    Function.Bijective (M r) := by
  refine Finite.surjective_iff_bijective.mp fun s ↦ ?_
  obtain ⟨c₀, rfl⟩ := (L₀.row_bijective r).surjective s
  have hmem : L₀ r c₀ ∈ rowMultiset M r := by
    rw [hrow r, rowMultiset_def]
    exact Multiset.mem_map.mpr ⟨c₀, Finset.mem_univ c₀, rfl⟩
  rcases Multiset.mem_map.mp hmem with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

end LocalColumnCycles

/-! ### Locked-cell sparsity, router-endpoint readiness, and protected router chaining -/

section ProtectedRouter

private lemma card_filter_inj_mem_finset {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (S : Finset β) :
    (Finset.univ.filter (fun a : α ↦ f a ∈ S)).card ≤ S.card :=
  Finset.card_le_card_of_injOn f (fun _ h ↦ (Finset.mem_filter.mp h).2) (fun _ _ _ _ h ↦ hf h)

private lemma card_filter_inj_pred {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a : α ↦ P (f a))).card ≤ (Finset.univ.filter P).card :=
  Finset.card_le_card_of_injOn f
    (fun _ ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ hf h)

/-- A set `locked` of cells in `α × α` is `k`-sparse with respect to `M` when every row, column,
and `M`-symbol appears in at most `k` cells of `locked`. -/
@[expose]
def IsLockedSparse {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (M : α → α → α) (locked : Finset (α × α)) : Prop :=
  (∀ r : α, (Finset.univ.filter (fun c ↦ (r, c) ∈ locked)).card ≤ k) ∧
  (∀ c : α, (Finset.univ.filter (fun r ↦ (r, c) ∈ locked)).card ≤ k) ∧
  ∀ s : α, (Finset.univ.filter (fun rc : α × α ↦ rc ∈ locked ∧ M rc.1 rc.2 = s)).card ≤ k

/-- Readiness predicate for an abelian router endpoint `(r, u - r)` representing symbol `u` in row
`r`: the column `u - r` avoids `badCols` and `forbColsQ`, `(r, u - r) ∉ exclG`, and `(r, u - r)`
avoids the prolongation shift set `S_snd`. -/
@[expose]
def IsRouterEndpointReady {m D t : ℕ}
    (φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2))
    (S_snd : Finset (Fin D → ZMod 2))
    (exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))))
    (badCols : Finset (ZMod m × (Fin D → ZMod 2)))
    (forbColsQ : Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
    (r u : ZMod m × (Fin D → ZMod 2)) : Prop :=
  u - r ∉ badCols ∧ (r, u - r) ∉ exclG ∧ (u - r).2 - φ₂ r.2 ∉ S_snd ∧
  Sum.inl (u - r) ∉ forbColsQ

/-- For any non-bad row `r ∉ badRows`, at most `2 * B + m * S_snd.card + forbColsQ.card` group
symbols `u` fail `IsRouterEndpointReady` at `(r, u)`. -/
theorem card_not_isRouterEndpointReady_fixedRow_le {m D t B : ℕ} [NeZero m]
    (φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2))
    (S_snd : Finset (Fin D → ZMod 2))
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    (forbColsQ : Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
    {r : ZMod m × (Fin D → ZMod 2)} (hr : r ∉ badRows)
    [DecidablePred (fun u : ZMod m × (Fin D → ZMod 2) ↦
      ¬ IsRouterEndpointReady φ₂ S_snd exclG badCols forbColsQ r u)] :
    (Finset.univ.filter (fun u : ZMod m × (Fin D → ZMod 2) ↦
      ¬ IsRouterEndpointReady φ₂ S_snd exclG badCols forbColsQ r u)).card ≤
      2 * B + m * S_snd.card + forbColsQ.card := by
  classical
  rw [Finset.filter_congr_decidable]
  have c1 : (Finset.univ.filter (fun u ↦ u - r ∈ badCols)).card ≤ B :=
    (card_filter_inj_mem_finset (fun _ _ h ↦ sub_left_injective h) badCols).trans hexcl.2.1
  have c2 : (Finset.univ.filter (fun u ↦ (r, u - r) ∈ exclG)).card ≤ B :=
    (card_filter_inj_pred (fun _ _ h ↦ sub_left_injective h)
      (fun c ↦ (r, c) ∈ exclG)).trans (hexcl.2.2.2.1 r hr)
  have c3 : (Finset.univ.filter (fun u : ZMod m × (Fin D → ZMod 2) ↦
      (u - r).2 - φ₂ r.2 ∈ S_snd)).card ≤ S_snd.card * m := by
    have hb := pullback_mem_finset_card_le (Equiv.refl (ZMod m × (Fin D → ZMod 2)))
      (g := fun _ x ↦ (x - r.2) - φ₂ r.2)
      (fun _ _ _ h ↦ by dsimp only at h; exact sub_left_injective (sub_left_injective h))
      (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
    exact card_filter_mono hb (fun _ hu ↦ hu) (by simp [ZMod.card])
  have c4 : (Finset.univ.filter (fun u ↦ Sum.inl (u - r) ∈ forbColsQ)).card ≤ forbColsQ.card :=
    card_filter_inj_mem_finset (fun _ _ h ↦ sub_left_injective (Sum.inl.inj h)) forbColsQ
  have htot := card_filter_or_bound c1 (card_filter_or_bound c2 (card_filter_or_bound c3 c4))
  refine card_filter_mono htot (fun u hnot ↦ ?_) (by rw [mul_comm S_snd.card m]; omega)
  by_contra hnone; push Not at hnone
  exact hnot ⟨hnone.1, hnone.2.1, hnone.2.2.1, hnone.2.2.2⟩

/-- For any non-bad symbol `u ∉ badSyms`, at most `2 * B + m * S_snd.card + forbColsQ.card` group
rows `r` fail `IsRouterEndpointReady` at `(r, u)`. -/
theorem card_not_isRouterEndpointReady_fixedSym_le {m D t B : ℕ} [NeZero m]
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2))
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    (forbColsQ : Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
    {u : ZMod m × (Fin D → ZMod 2)} (hu : u ∉ badSyms)
    [DecidablePred (fun r : ZMod m × (Fin D → ZMod 2) ↦
      ¬ IsRouterEndpointReady φ₂ S_snd exclG badCols forbColsQ r u)] :
    (Finset.univ.filter (fun r : ZMod m × (Fin D → ZMod 2) ↦
      ¬ IsRouterEndpointReady φ₂ S_snd exclG badCols forbColsQ r u)).card ≤
      2 * B + m * S_snd.card + forbColsQ.card := by
  classical
  rw [Finset.filter_congr_decidable]
  have c1 : (Finset.univ.filter (fun r ↦ u - r ∈ badCols)).card ≤ B :=
    (card_filter_inj_mem_finset (fun _ _ h ↦ sub_right_injective h) badCols).trans hexcl.2.1
  have c2 : (Finset.univ.filter (fun r ↦ (r, u - r) ∈ exclG)).card ≤ B :=
    hexcl.2.2.2.2.2 u hu
  have c3 : (Finset.univ.filter (fun r : ZMod m × (Fin D → ZMod 2) ↦
      (u - r).2 - φ₂ r.2 ∈ S_snd)).card ≤ S_snd.card * m := by
    have hb := pullback_mem_finset_card_le (Equiv.refl (ZMod m × (Fin D → ZMod 2)))
      (g := fun _ x ↦ (u.2 - x) - φ₂ x)
      (fun _ x₁ x₂ heq ↦ injective_diag_sub_ortho hφ₂ 0 u.2 (by
        dsimp only at heq ⊢
        rw [elemTwo_sub_eq_add u.2 x₁, elemTwo_sub_eq_add u.2 x₂] at heq
        rwa [add_zero, add_zero, add_comm x₁ u.2, add_comm x₂ u.2]))
      (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
    exact card_filter_mono hb (fun _ hu ↦ hu) (by simp [ZMod.card])
  have c4 : (Finset.univ.filter (fun r ↦ Sum.inl (u - r) ∈ forbColsQ)).card ≤ forbColsQ.card :=
    card_filter_inj_mem_finset (fun _ _ h ↦ sub_right_injective (Sum.inl.inj h)) forbColsQ
  have htot := card_filter_or_bound c1 (card_filter_or_bound c2 (card_filter_or_bound c3 c4))
  refine card_filter_mono htot (fun r hnot ↦ ?_) (by rw [mul_comm S_snd.card m]; omega)
  by_contra hnone; push Not at hnone
  exact hnot ⟨hnone.1, hnone.2.1, hnone.2.2.1, hnone.2.2.2⟩

/-- **Protected Routed Two-Row Step**: given an existing swap list `sw_prev` of length at most
`32000` and a set `P_fut` of at most `10` future `G × G` endpoint cells untouched by `sw_prev`, one
can append at most `routedTwoRowSwapBound m` swaps exchanging `a` in row `r_a` with `b` in row `r_b`
while avoiding `locked`, `colSwapCells sw_prev`, `P_fut`, and `A`. -/
theorem exists_protected_routed_twoRowSwap {m D t k B : ℕ} [NeZero m]
    (hD : 30 ≤ D) (hodd : Odd m)
    (hm_cases : m = 1 ∨ (Nat.Prime m ∧ 521 ≤ m ∧ m ≤ 1021))
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2)) (hS_snd : 24 * S_snd.card ≤ 2 ^ D)
    {M : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    {locked : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    (hclean : ∀ r c, (r, c) ∉ exclG → c.2 - φ₂ r.2 ∉ S_snd →
      IsCleanAddCell M (Finset.univ \ locked) r c)
    (hslack : 2000000 * (B + k + 80000) ≤ 2 ^ D)
    {sw_prev : List (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) × ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {L_prev : ℕ} (hlen_prev : sw_prev.length ≤ L_prev) (hL_prev : L_prev ≤ 32000)
    (hsub_prev : colSwapCells sw_prev ⊆ Finset.univ \ locked)
    (hav_prev : ∀ rc ∈ colSwapCells sw_prev, applyColSwaps M sw_prev rc.1 rc.2 ∉ A rc.1 rc.2)
    (P_fut : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))))
    (hP_card : P_fut.card ≤ 10)
    (hnot_fut : ∀ rc ∈ P_fut, (Sum.inl rc.1, Sum.inl rc.2) ∉ colSwapCells sw_prev)
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)} (hr_ne : r_a ≠ r_b)
    (hra_good : r_a ∉ badRows) (hrb_good : r_b ∉ badRows)
    (ha_good : a ∉ badSyms) (hb_good : b ∉ badSyms)
    (hca_good : a - r_a ∉ badCols) (hcb_good : b - r_b ∉ badCols)
    (hca_ex : (r_a, a - r_a) ∉ exclG) (hcb_ex : (r_b, b - r_b) ∉ exclG)
    (hca_snd : (a - r_a).2 - φ₂ r_a.2 ∉ S_snd) (hcb_snd : (b - r_b).2 - φ₂ r_b.2 ∉ S_snd)
    (hca_not_prev : (Sum.inl r_a, Sum.inl (a - r_a)) ∉ colSwapCells sw_prev)
    (hcb_not_prev : (Sum.inl r_b, Sum.inl (b - r_b)) ∉ colSwapCells sw_prev)
    (hca_not_fut : (r_a, a - r_a) ∉ P_fut) (hcb_not_fut : (r_b, b - r_b) ∉ P_fut) :
    ∃ sw_next,
      sw_next.length ≤ L_prev + routedTwoRowSwapBound m ∧
      colSwapCells sw_prev ⊆ colSwapCells sw_next ∧
      colSwapCells sw_next ⊆ Finset.univ \ locked ∧
      (∀ rc ∈ colSwapCells sw_next, applyColSwaps M sw_next rc.1 rc.2 ∉ A rc.1 rc.2) ∧
      (∀ rc ∈ P_fut, (Sum.inl rc.1, Sum.inl rc.2) ∉ colSwapCells sw_next) ∧
      (∀ rc ∈ colSwapCells sw_prev,
        applyColSwaps M sw_next rc.1 rc.2 = applyColSwaps M sw_prev rc.1 rc.2) ∧
      ∀ r, rowMultiset (applyColSwaps M sw_next) r +
          rowInd (Sum.inl r_a) r (Sum.inl a) + rowInd (Sum.inl r_b) r (Sum.inl b) =
        rowMultiset (applyColSwaps M sw_prev) r +
          rowInd (Sum.inl r_a) r (Sum.inl b) + rowInd (Sum.inl r_b) r (Sum.inl a) := by
  classical
  let P_futS : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)) :=
    P_fut.image (fun rc ↦ (Sum.inl rc.1, Sum.inl rc.2))
  let allow_step := ((Finset.univ \ locked) \ colSwapCells sw_prev) \ P_futS
  have hprevG_le : (colSwapCellsG sw_prev).card ≤ 64000 :=
    (card_colSwapCellsG_le sw_prev).trans (by omega)
  have hexcl_step : IsGoodExclSlice (B + (colSwapCellsG sw_prev).card + P_fut.card)
      ((exclG ∪ colSwapCellsG sw_prev) ∪ P_fut) badRows badCols badSyms :=
    (hexcl.union_right (colSwapCellsG sw_prev)).union_right P_fut
  have hclean_step : ∀ r c, (r, c) ∉ (exclG ∪ colSwapCellsG sw_prev) ∪ P_fut →
      c.2 - φ₂ r.2 ∉ S_snd → IsCleanAddCell (applyColSwaps M sw_prev) allow_step r c := by
    intro r c hnot hsnd
    have hnot1 : (r, c) ∉ exclG ∪ colSwapCellsG sw_prev := fun h ↦ hnot (Finset.mem_union_left _ h)
    have hnot2 : (r, c) ∉ P_fut := fun h ↦ hnot (Finset.mem_union_right _ h)
    have hc := clean_after_applyColSwaps (proj := Prod.snd) hclean sw_prev r c hnot1 hsnd
    refine ⟨Finset.mem_sdiff.mpr ⟨hc.1, fun hm_p ↦ hnot2 ?_⟩, hc.2⟩
    rcases Finset.mem_image.mp hm_p with ⟨rc', hrc', heq⟩
    have : (r, c) = rc' :=
      Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1).symm (Sum.inl.inj (Prod.mk.inj heq).2).symm
    rwa [this]
  have hca_cl : IsCleanAddCell (applyColSwaps M sw_prev) allow_step r_a (a - r_a) := by
    apply hclean_step r_a (a - r_a) _ hca_snd
    intro hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · rcases Finset.mem_union.mp h1 with h1a | h1b
      · exact hca_ex h1a
      · exact hca_not_prev ((mem_colSwapCellsG_iff sw_prev _).mp h1b)
    · exact hca_not_fut h2
  have hcb_cl : IsCleanAddCell (applyColSwaps M sw_prev) allow_step r_b (b - r_b) := by
    apply hclean_step r_b (b - r_b) _ hcb_snd
    intro hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · rcases Finset.mem_union.mp h1 with h1a | h1b
      · exact hcb_ex h1a
      · exact hcb_not_prev ((mem_colSwapCellsG_iff sw_prev _).mp h1b)
    · exact hcb_not_fut h2
  have hslack_step :
      2000000 * ((B + (colSwapCellsG sw_prev).card + P_fut.card) + k + 15000) ≤ 2 ^ D :=
    (Nat.mul_le_mul_left 2000000 (by omega)).trans hslack
  obtain ⟨sw_call, hlen_call, hval_call⟩ := exists_routed_twoRowSwap hD hodd hm_cases hφ₂ S_snd
    hS_snd hA hexcl_step hclean_step hslack_step r_a r_b a b
    (fun _ ↦ ⟨hr_ne, hra_good, hrb_good, hca_good, hcb_good, ha_good, hb_good, hca_cl, hcb_cl⟩)
  have hdisj_prev : ∀ rc ∈ colSwapCells sw_prev, rc ∉ colSwapCells sw_call := fun rc hrc hm_c ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hval_call.1 hm_c)).1).2 hrc
  refine ⟨sw_prev ++ sw_call, by rw [List.length_append]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [colSwapCells_append]; exact Finset.subset_union_left
  · rw [colSwapCells_append]
    exact Finset.union_subset hsub_prev
      (hval_call.1.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
  · intro rc hrc
    rw [applyColSwaps_append]
    by_cases hm_c : rc ∈ colSwapCells sw_call
    · exact hval_call.2.1 rc hm_c
    · have hm_p : rc ∈ colSwapCells sw_prev := by
        rcases Finset.mem_union.mp (colSwapCells_append sw_prev sw_call ▸ hrc) with h | h
        · exact h
        · exact (hm_c h).elim
      rw [applyColSwaps_eq_of_notMem _ sw_call hm_c]
      exact hav_prev rc hm_p
  · intro rc hrc hm_u
    rw [colSwapCells_append] at hm_u
    rcases Finset.mem_union.mp hm_u with h1 | h2
    · exact hnot_fut rc hrc h1
    · exact (Finset.mem_sdiff.mp (hval_call.1 h2)).2 (Finset.mem_image.mpr ⟨rc, hrc, rfl⟩)
  · intro rc hrc
    rw [applyColSwaps_append]
    exact applyColSwaps_eq_of_notMem _ sw_call (hdisj_prev rc hrc)
  · intro r
    rw [applyColSwaps_append]
    exact hval_call.rowMultiset_rowInd (Or.inr (fun h ↦ hr_ne (Sum.inl.inj h))) r

end ProtectedRouter

end LatinSquare
