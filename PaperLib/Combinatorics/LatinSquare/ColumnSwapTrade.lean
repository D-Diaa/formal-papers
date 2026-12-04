module

public import PaperLib.Combinatorics.LatinSquare.ProlongedTemplate
public import Mathlib.Data.Multiset.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Column-Swap Row-Multiset Calculus and Group Row-Balancing Gadgets

This module develops the column-transposition calculus on finite arrays `M : α → α → α` and
constructs four deterministic local row-balancing gadgets inside the clean `G × G` subgrid of a
prolonged `(ZMod m × (Fin D → ZMod 2)) ⊕ Fin t` array:

1. **Column-swap calculus and row-multiset balance (`LatinSquare.colSwap`,
   `LatinSquare.rowMultiset`, `LatinSquare.applyColSwaps`, `LatinSquare.colSwapCells`,
   `LatinSquare.latinSquareOfRowMultisetEq`, `LatinSquare.ValidColSwapList`)**: exchanging two
   entries in a single column preserves column bijectivity identically and shifts row multisets by
   `rowMultiset (colSwap M c r₁ r₂) r₁ + {M r₁ c} = rowMultiset M r₁ + {M r₂ c}`; returning every
   row multiset to that of a reference `LatinSquare α` reconstructs a bundled `LatinSquare α`, and
   `ValidColSwapList` composes transitively across intermediate symbols (`trans_sym`) and
   intermediate rows (`trans_row`).
2. **Deterministic group row-balancing gadgets (`LatinSquare.IsCleanAddCell`,
   `LatinSquare.exists_singleStep_colSwap`, `LatinSquare.exists_xorFiveCell_colSwap`,
   `LatinSquare.exists_chainThreeByM_colSwap`, `LatinSquare.exists_cosetStepChain_colSwap`)**:
   inside clean `G × G` where `G = ZMod m × (Fin D → ZMod 2)`, explicit `1`-swap, `5`-cell XOR,
   `3 × m` alternating-chain, and cross-coset stepping gadgets realize `ValidColSwapList` under
   explicit cell-cleanliness and `A`-avoidance hypotheses.

## Main declarations

- `LatinSquare.colSwap`, `LatinSquare.rowMultiset`, `LatinSquare.applyColSwaps`,
  `LatinSquare.colSwapCells`, `LatinSquare.latinSquareOfRowMultisetEq`: column swaps, row multisets,
  and bundled Latin square reconstruction.
- `LatinSquare.ValidColSwapList`, `LatinSquare.ValidColSwapList.nil`,
  `LatinSquare.ValidColSwapList.symm`, `LatinSquare.ValidColSwapList.mono`,
  `LatinSquare.ValidColSwapList.single`, `LatinSquare.ValidColSwapList.trans_sym`,
  `LatinSquare.ValidColSwapList.trans_sym_left`, `LatinSquare.ValidColSwapList.trans_row`,
  `LatinSquare.ValidColSwapList.trans_row_left`: two-row symbol-exchange specification and
  composition.
- `LatinSquare.IsCleanAddCell`, `LatinSquare.chainCol`, `LatinSquare.cosetStepCount`,
  `LatinSquare.cosetStepRow`, `LatinSquare.exists_singleStep_colSwap`,
  `LatinSquare.exists_xorFiveCell_colSwap`, `LatinSquare.exists_chainTail_colSwap`,
  `LatinSquare.exists_chainThreeByM_colSwap`,
  `LatinSquare.exists_cosetStepChain_colSwap`: deterministic group row-balancing gadgets.
-/

public section

namespace LatinSquare

/-! ### Column-swap calculus and row-multiset balance invariants -/

section ColSwapCalculus

/-- Swap entries `(r₁, c)` and `(r₂, c)` in column `c` of an array `M : α → α → α`. -/
@[expose]
def colSwap {α : Type*} [DecidableEq α] (M : α → α → α) (c r₁ r₂ : α) : α → α → α :=
  fun r c' ↦ if c' = c then M (Equiv.swap r₁ r₂ r) c else M r c'

/-- Definitional unfolding of `LatinSquare.colSwap`. -/
lemma colSwap_def {α : Type*} [DecidableEq α] (M : α → α → α) (c r₁ r₂ : α) :
    colSwap M c r₁ r₂ = fun r c' ↦ if c' = c then M (Equiv.swap r₁ r₂ r) c else M r c' := rfl

/-- Swapping a row with itself in column `c` is the identity on `M`. -/
@[simp]
theorem colSwap_self {α : Type*} [DecidableEq α] (M : α → α → α) (c r : α) :
    colSwap M c r r = M := by
  ext r' c'
  by_cases hc : c' = c <;> simp [colSwap, hc]

/-- Symmetry of `colSwap` in the two swapped rows `r₁` and `r₂`. -/
theorem colSwap_comm {α : Type*} [DecidableEq α] (M : α → α → α) (c r₁ r₂ : α) :
    colSwap M c r₁ r₂ = colSwap M c r₂ r₁ := by
  ext r' c'
  simp [colSwap, Equiv.swap_comm]

/-- Evaluation of `colSwap M c r₁ r₂` at `(r₁, c)`. -/
@[simp]
theorem colSwap_apply_left {α : Type*} [DecidableEq α] (M : α → α → α) (c r₁ r₂ : α) :
    colSwap M c r₁ r₂ r₁ c = M r₂ c := by
  simp [colSwap]

/-- Evaluation of `colSwap M c r₁ r₂` at `(r₂, c)`. -/
@[simp]
theorem colSwap_apply_right {α : Type*} [DecidableEq α] (M : α → α → α) (c r₁ r₂ : α) :
    colSwap M c r₁ r₂ r₂ c = M r₁ c := by
  simp [colSwap]

/-- Evaluation of `colSwap M c r₁ r₂` outside column `c`. -/
theorem colSwap_apply_of_ne_col {α : Type*} [DecidableEq α] (M : α → α → α) {c c' : α}
    (r₁ r₂ r : α) (hne : c' ≠ c) :
    colSwap M c r₁ r₂ r c' = M r c' := by
  simp [colSwap, hne]

/-- Evaluation of `colSwap M c r₁ r₂` outside rows `r₁` and `r₂`. -/
theorem colSwap_apply_of_ne_row {α : Type*} [DecidableEq α] (M : α → α → α) (c : α)
    {r₁ r₂ r : α} (c' : α) (hr₁ : r ≠ r₁) (hr₂ : r ≠ r₂) :
    colSwap M c r₁ r₂ r c' = M r c' := by
  by_cases hc : c' = c <;> simp [colSwap, hc, Equiv.swap_apply_of_ne_of_ne hr₁ hr₂]

/-- Swapping two entries in column `c` preserves bijectivity of every column. -/
theorem colSwap_col_bijective {α : Type*} [DecidableEq α] {M : α → α → α}
    (hcol : ∀ c', Function.Bijective (fun r ↦ M r c')) (c r₁ r₂ c' : α) :
    Function.Bijective (fun r ↦ colSwap M c r₁ r₂ r c') := by
  by_cases hc : c' = c
  · subst hc
    have hfun : (fun r ↦ colSwap M c' r₁ r₂ r c') = (fun r ↦ M r c') ∘ Equiv.swap r₁ r₂ := by
      ext r; simp [colSwap]
    rw [hfun]
    exact (hcol c').comp (Equiv.swap r₁ r₂).bijective
  · have hfun : (fun r ↦ colSwap M c r₁ r₂ r c') = fun r ↦ M r c' := by
      ext r; simp [colSwap, hc]
    rw [hfun]
    exact hcol c'

/-- Multiset of symbols occurring across all columns in row `r` of `M`. -/
@[expose]
def rowMultiset {α : Type*} [Fintype α] (M : α → α → α) (r : α) : Multiset α :=
  Finset.univ.val.map (M r)

/-- Definitional unfolding of `LatinSquare.rowMultiset`. -/
lemma rowMultiset_def {α : Type*} [Fintype α] (M : α → α → α) (r : α) :
    rowMultiset M r = Finset.univ.val.map (M r) := rfl

/-- Additive multiset balance on the first swapped row `r₁` of `colSwap M c r₁ r₂`. -/
theorem rowMultiset_colSwap_left {α : Type*} [Fintype α] [DecidableEq α]
    (M : α → α → α) (c r₁ r₂ : α) :
    rowMultiset (colSwap M c r₁ r₂) r₁ + {M r₁ c} = rowMultiset M r₁ + {M r₂ c} := by
  have hins : insert c (Finset.univ.erase c) = (Finset.univ : Finset α) :=
    Finset.insert_erase (Finset.mem_univ c)
  have hval : (Finset.univ : Finset α).val = c ::ₘ (Finset.univ.erase c).val := by
    have h := Finset.insert_val_of_notMem (Finset.notMem_erase c Finset.univ)
    rwa [hins] at h
  rw [rowMultiset_def, rowMultiset_def, hval, Multiset.map_cons, Multiset.map_cons,
    colSwap_apply_left]
  have hrest : Multiset.map (colSwap M c r₁ r₂ r₁) (Finset.univ.erase c).val =
      Multiset.map (M r₁) (Finset.univ.erase c).val :=
    Multiset.map_congr rfl fun c' hc' ↦
      colSwap_apply_of_ne_col M r₁ r₂ r₁ (Finset.ne_of_mem_erase hc')
  rw [hrest, ← Multiset.singleton_add, ← Multiset.singleton_add]
  abel

/-- Additive multiset balance on the second swapped row `r₂` of `colSwap M c r₁ r₂`. -/
theorem rowMultiset_colSwap_right {α : Type*} [Fintype α] [DecidableEq α]
    (M : α → α → α) (c r₁ r₂ : α) :
    rowMultiset (colSwap M c r₁ r₂) r₂ + {M r₂ c} = rowMultiset M r₂ + {M r₁ c} := by
  rw [colSwap_comm]
  exact rowMultiset_colSwap_left M c r₂ r₁

/-- Rows distinct from `r₁` and `r₂` have unchanged `rowMultiset` under `colSwap M c r₁ r₂`. -/
theorem rowMultiset_colSwap_of_ne {α : Type*} [Fintype α] [DecidableEq α]
    (M : α → α → α) (c : α) {r₁ r₂ r : α} (hr₁ : r ≠ r₁) (hr₂ : r ≠ r₂) :
    rowMultiset (colSwap M c r₁ r₂) r = rowMultiset M r := by
  rw [rowMultiset_def, rowMultiset_def]
  exact Multiset.map_congr rfl fun c' _ ↦ colSwap_apply_of_ne_row M c c' hr₁ hr₂

/-- Sequentially apply a list of column swaps `(c, r₁, r₂)` left-to-right to `M`. -/
@[expose]
def applyColSwaps {α : Type*} [DecidableEq α] (M : α → α → α) :
    List (α × α × α) → α → α → α
  | [] => M
  | (c, r₁, r₂) :: rest => applyColSwaps (colSwap M c r₁ r₂) rest

/-- Applying the empty swap list leaves `M` unchanged. -/
@[simp]
theorem applyColSwaps_nil {α : Type*} [DecidableEq α] (M : α → α → α) :
    applyColSwaps M [] = M := rfl

/-- Applying a `cons` swap list performs the head `colSwap` and recurses on the tail. -/
@[simp]
theorem applyColSwaps_cons {α : Type*} [DecidableEq α] (M : α → α → α)
    (c r₁ r₂ : α) (rest : List (α × α × α)) :
    applyColSwaps M ((c, r₁, r₂) :: rest) = applyColSwaps (colSwap M c r₁ r₂) rest := rfl

/-- Finite set of cells `(r₁, c)` and `(r₂, c)` touched by a list of column swaps. -/
@[expose]
def colSwapCells {α : Type*} [DecidableEq α] : List (α × α × α) → Finset (α × α)
  | [] => ∅
  | (c, r₁, r₂) :: rest => insert (r₁, c) (insert (r₂, c) (colSwapCells rest))

/-- The empty swap list touches no cells. -/
@[simp]
theorem colSwapCells_nil {α : Type*} [DecidableEq α] :
    colSwapCells ([] : List (α × α × α)) = ∅ := rfl

/-- A `cons` swap list adjoins `(r₁, c)` and `(r₂, c)` to `colSwapCells rest`. -/
@[simp]
theorem colSwapCells_cons {α : Type*} [DecidableEq α]
    (c r₁ r₂ : α) (rest : List (α × α × α)) :
    colSwapCells ((c, r₁, r₂) :: rest) = insert (r₁, c) (insert (r₂, c) (colSwapCells rest)) :=
  rfl

/-- `applyColSwaps` converts list concatenation into sequential application. -/
@[simp]
theorem applyColSwaps_append {α : Type*} [DecidableEq α] (M : α → α → α)
    (sw₁ sw₂ : List (α × α × α)) :
    applyColSwaps M (sw₁ ++ sw₂) = applyColSwaps (applyColSwaps M sw₁) sw₂ := by
  induction sw₁ generalizing M with
  | nil => rfl
  | cons hd tl ih => exact ih (colSwap M hd.1 hd.2.1 hd.2.2)

/-- `colSwapCells` converts list concatenation into `Finset` union. -/
@[simp]
theorem colSwapCells_append {α : Type*} [DecidableEq α] (sw₁ sw₂ : List (α × α × α)) :
    colSwapCells (sw₁ ++ sw₂) = colSwapCells sw₁ ∪ colSwapCells sw₂ := by
  induction sw₁ with
  | nil => simp [colSwapCells]
  | cons hd tl ih =>
    rcases hd with ⟨c, r₁, r₂⟩
    simp only [List.cons_append, colSwapCells, ih, Finset.insert_union]

/-- A swap list of length `L` touches at most `2 * L` cells. -/
theorem card_colSwapCells_le {α : Type*} [DecidableEq α] :
    ∀ sw : List (α × α × α), (colSwapCells sw).card ≤ 2 * sw.length
  | [] => by simp [colSwapCells]
  | (c, r₁, r₂) :: rest => by
    simp only [colSwapCells, List.length_cons]
    have h1 := Finset.card_insert_le (r₁, c) (insert (r₂, c) (colSwapCells rest))
    have h2 := Finset.card_insert_le (r₂, c) (colSwapCells rest)
    have ih := card_colSwapCells_le rest
    omega

/-- Applying any list of column swaps preserves bijectivity of every column. -/
theorem applyColSwaps_col_bijective {α : Type*} [DecidableEq α] {M : α → α → α}
    (hcol : ∀ c, Function.Bijective (fun r ↦ M r c)) (sw : List (α × α × α)) :
    ∀ c, Function.Bijective (fun r ↦ applyColSwaps M sw r c) := by
  induction sw generalizing M with
  | nil => exact hcol
  | cons hd tl ih =>
    exact ih (colSwap_col_bijective hcol hd.1 hd.2.1 hd.2.2)

/-- Outside `colSwapCells sw`, `applyColSwaps M sw` agrees pointwise with `M`. -/
theorem applyColSwaps_eq_of_notMem {α : Type*} [DecidableEq α] (M : α → α → α)
    (sw : List (α × α × α)) {r c : α} (hnot : (r, c) ∉ colSwapCells sw) :
    applyColSwaps M sw r c = M r c := by
  induction sw generalizing M with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c₀, r₁, r₂⟩
    simp only [colSwapCells, Finset.mem_insert, not_or] at hnot
    rw [applyColSwaps, ih _ hnot.2.2]
    by_cases hc : c = c₀
    · subst hc
      have hr₁ : r ≠ r₁ := fun h ↦ hnot.1 (Prod.ext h rfl)
      have hr₂ : r ≠ r₂ := fun h ↦ hnot.2.1 (Prod.ext h rfl)
      exact colSwap_apply_of_ne_row M c c hr₁ hr₂
    · exact colSwap_apply_of_ne_col M r₁ r₂ r hc

/-- **Row-Multiset Latin Square Reconstruction**: if `M : α → α → α` on a finite carrier `α` has
every column bijective and has the same `rowMultiset` as a reference `L₀ : LatinSquare α` in every
row, then `M` is a bundled `LatinSquare α`. -/
def latinSquareOfRowMultisetEq {α : Type*} [Fintype α] (L₀ : LatinSquare α) (M : α → α → α)
    (hcol : ∀ c, Function.Bijective (fun r ↦ M r c))
    (hrow : ∀ r, rowMultiset M r = rowMultiset L₀ r) : LatinSquare α where
  toFun := M
  row_bijective r := by
    refine Finite.surjective_iff_bijective.mp fun s ↦ ?_
    obtain ⟨c₀, rfl⟩ := (L₀.row_bijective r).surjective s
    have hmem : L₀ r c₀ ∈ rowMultiset M r := by
      rw [hrow r, rowMultiset_def]
      exact Multiset.mem_map.mpr ⟨c₀, Finset.mem_univ c₀, rfl⟩
    rcases Multiset.mem_map.mp hmem with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  col_bijective := hcol

/-- Specification of a column-swap list `sw` executing a clean two-row symbol exchange
`(r_a : -a + b, r_b : -b + a)` within `allowed` while avoiding `A` on all touched cells. -/
@[expose]
def ValidColSwapList {α : Type*} [Fintype α] [DecidableEq α]
    (M : α → α → α) (A : α → α → Finset α) (allowed : Finset (α × α))
    (r_a r_b a b : α) (sw : List (α × α × α)) : Prop :=
  colSwapCells sw ⊆ allowed ∧
  (∀ rc ∈ colSwapCells sw, applyColSwaps M sw rc.1 rc.2 ∉ A rc.1 rc.2) ∧
  (∀ r : α, r ≠ r_a → r ≠ r_b → rowMultiset (applyColSwaps M sw) r = rowMultiset M r) ∧
  rowMultiset (applyColSwaps M sw) r_a + {a} = rowMultiset M r_a + {b} ∧
  rowMultiset (applyColSwaps M sw) r_b + {b} = rowMultiset M r_b + {a}

/-- Definitional unfolding of `LatinSquare.ValidColSwapList`. -/
lemma validColSwapList_def {α : Type*} [Fintype α] [DecidableEq α]
    (M : α → α → α) (A : α → α → Finset α) (allowed : Finset (α × α))
    (r_a r_b a b : α) (sw : List (α × α × α)) :
    ValidColSwapList M A allowed r_a r_b a b sw =
      (colSwapCells sw ⊆ allowed ∧
        (∀ rc ∈ colSwapCells sw, applyColSwaps M sw rc.1 rc.2 ∉ A rc.1 rc.2) ∧
        (∀ r : α, r ≠ r_a → r ≠ r_b → rowMultiset (applyColSwaps M sw) r = rowMultiset M r) ∧
        rowMultiset (applyColSwaps M sw) r_a + {a} = rowMultiset M r_a + {b} ∧
        rowMultiset (applyColSwaps M sw) r_b + {b} = rowMultiset M r_b + {a}) := rfl

/-- When `a = b`, the empty swap list `[]` satisfies `ValidColSwapList`. -/
theorem ValidColSwapList.nil {α : Type*} [Fintype α] [DecidableEq α]
    (M : α → α → α) (A : α → α → Finset α) (allowed : Finset (α × α)) (r_a r_b a : α) :
    ValidColSwapList M A allowed r_a r_b a a [] :=
  ⟨Finset.empty_subset _, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ _ ↦ rfl, rfl, rfl⟩

/-- Symmetry of `ValidColSwapList` under simultaneously swapping `(r_a, r_b)` and `(a, b)`. -/
theorem ValidColSwapList.symm {α : Type*} [Fintype α] [DecidableEq α]
    {M : α → α → α} {A : α → α → Finset α} {allowed : Finset (α × α)}
    {r_a r_b a b : α} {sw : List (α × α × α)}
    (h : ValidColSwapList M A allowed r_a r_b a b sw) :
    ValidColSwapList M A allowed r_b r_a b a sw :=
  ⟨h.1, h.2.1, fun r hrb hra ↦ h.2.2.1 r hra hrb, h.2.2.2.2, h.2.2.2.1⟩

/-- Monotonicity of `ValidColSwapList` when enlarging `allowed`. -/
theorem ValidColSwapList.mono {α : Type*} [Fintype α] [DecidableEq α]
    {M : α → α → α} {A : α → α → Finset α} {allowed₁ allowed₂ : Finset (α × α)}
    {r_a r_b a b : α} {sw : List (α × α × α)}
    (h : ValidColSwapList M A allowed₁ r_a r_b a b sw) (hsub : allowed₁ ⊆ allowed₂) :
    ValidColSwapList M A allowed₂ r_a r_b a b sw :=
  ⟨h.1.trans hsub, h.2⟩

/-- A single swap `(c, r_a, r_b)` with `M r_a c = a`, `M r_b c = b`, and compatible target symbols
satisfies `ValidColSwapList`. -/
theorem ValidColSwapList.single {α : Type*} [Fintype α] [DecidableEq α]
    {M : α → α → α} {A : α → α → Finset α} {allowed : Finset (α × α)}
    {c r_a r_b a b : α}
    (ha_mem : (r_a, c) ∈ allowed) (hb_mem : (r_b, c) ∈ allowed)
    (ha_eq : M r_a c = a) (hb_eq : M r_b c = b)
    (ha_av : b ∉ A r_a c) (hb_av : a ∉ A r_b c) :
    ValidColSwapList M A allowed r_a r_b a b [(c, r_a, r_b)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rc hrc
    simp only [colSwapCells, Finset.mem_insert, Finset.notMem_empty, or_false] at hrc
    rcases hrc with rfl | rfl
    · exact ha_mem
    · exact hb_mem
  · intro rc hrc
    simp only [colSwapCells, Finset.mem_insert, Finset.notMem_empty, or_false] at hrc
    rcases hrc with rfl | rfl
    · simpa [applyColSwaps, hb_eq] using ha_av
    · simpa [applyColSwaps, ha_eq] using hb_av
  · intro r hra hrb
    exact rowMultiset_colSwap_of_ne M c hra hrb
  · simpa only [applyColSwaps, ha_eq, hb_eq] using rowMultiset_colSwap_left M c r_a r_b
  · simpa only [applyColSwaps, ha_eq, hb_eq] using rowMultiset_colSwap_right M c r_a r_b

/-- **Symbol Transitivity**: composing `(r_a, r_b, a, s)` on `allowed` with `(r_a, r_b, s, b)` on
`allowed \ colSwapCells sw₁` produces `ValidColSwapList M A allowed r_a r_b a b (sw₁ ++ sw₂)`. -/
theorem ValidColSwapList.trans_sym {α : Type*} [Fintype α] [DecidableEq α]
    {M : α → α → α} {A : α → α → Finset α} {allowed : Finset (α × α)}
    {r_a r_b a s b : α} {sw₁ sw₂ : List (α × α × α)}
    (h₁ : ValidColSwapList M A allowed r_a r_b a s sw₁)
    (h₂ : ValidColSwapList (applyColSwaps M sw₁) A (allowed \ colSwapCells sw₁) r_a r_b s b sw₂) :
    ValidColSwapList M A allowed r_a r_b a b (sw₁ ++ sw₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [colSwapCells_append]
    exact Finset.union_subset h₁.1 (h₂.1.trans Finset.sdiff_subset)
  · intro rc hrc
    rw [applyColSwaps_append]
    by_cases hrc₂ : rc ∈ colSwapCells sw₂
    · exact h₂.2.1 rc hrc₂
    · have hrc₁ : rc ∈ colSwapCells sw₁ := by
        rcases Finset.mem_union.mp (colSwapCells_append sw₁ sw₂ ▸ hrc) with h | h
        · exact h
        · exact (hrc₂ h).elim
      rw [applyColSwaps_eq_of_notMem _ sw₂ hrc₂]
      exact h₁.2.1 rc hrc₁
  · intro r hra hrb
    rw [applyColSwaps_append, h₂.2.2.1 r hra hrb, h₁.2.2.1 r hra hrb]
  · rw [applyColSwaps_append]
    apply add_right_cancel (b := ({s} : Multiset α))
    calc rowMultiset (applyColSwaps (applyColSwaps M sw₁) sw₂) r_a + {a} + {s}
        = (rowMultiset (applyColSwaps (applyColSwaps M sw₁) sw₂) r_a + {s}) + {a} := by abel
      _ = (rowMultiset (applyColSwaps M sw₁) r_a + {b}) + {a} := by rw [h₂.2.2.2.1]
      _ = (rowMultiset (applyColSwaps M sw₁) r_a + {a}) + {b} := by abel
      _ = (rowMultiset M r_a + {s}) + {b} := by rw [h₁.2.2.2.1]
      _ = rowMultiset M r_a + {b} + {s} := by abel
  · rw [applyColSwaps_append]
    exact h₂.2.2.2.2.trans h₁.2.2.2.2

/-- Reverse-order symbol transitivity: executing `(r_a, r_b, s, b)` first and `(r_a, r_b, a, s)`
second on `allowed \ colSwapCells sw₁` also produces `ValidColSwapList M A allowed r_a r_b a b`. -/
theorem ValidColSwapList.trans_sym_left {α : Type*} [Fintype α] [DecidableEq α]
    {M : α → α → α} {A : α → α → Finset α} {allowed : Finset (α × α)}
    {r_a r_b a s b : α} {sw₁ sw₂ : List (α × α × α)}
    (h₁ : ValidColSwapList M A allowed r_a r_b s b sw₁)
    (h₂ : ValidColSwapList (applyColSwaps M sw₁) A (allowed \ colSwapCells sw₁) r_a r_b a s sw₂) :
    ValidColSwapList M A allowed r_a r_b a b (sw₁ ++ sw₂) :=
  (h₁.symm.trans_sym h₂.symm).symm

/-- **Row Transitivity**: for pairwise distinct rows `r_a, r_m, r_b`, composing `(r_a, r_m, a, b)`
on `allowed` with `(r_m, r_b, a, b)` on `allowed \ colSwapCells sw₁` produces
`ValidColSwapList M A allowed r_a r_b a b (sw₁ ++ sw₂)`. -/
theorem ValidColSwapList.trans_row {α : Type*} [Fintype α] [DecidableEq α]
    {M : α → α → α} {A : α → α → Finset α} {allowed : Finset (α × α)}
    {r_a r_m r_b a b : α} {sw₁ sw₂ : List (α × α × α)}
    (ham : r_a ≠ r_m) (hmb : r_m ≠ r_b) (hab : r_a ≠ r_b)
    (h₁ : ValidColSwapList M A allowed r_a r_m a b sw₁)
    (h₂ : ValidColSwapList (applyColSwaps M sw₁) A (allowed \ colSwapCells sw₁) r_m r_b a b sw₂) :
    ValidColSwapList M A allowed r_a r_b a b (sw₁ ++ sw₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [colSwapCells_append]
    exact Finset.union_subset h₁.1 (h₂.1.trans Finset.sdiff_subset)
  · intro rc hrc
    rw [applyColSwaps_append]
    by_cases hrc₂ : rc ∈ colSwapCells sw₂
    · exact h₂.2.1 rc hrc₂
    · have hrc₁ : rc ∈ colSwapCells sw₁ := by
        rcases Finset.mem_union.mp (colSwapCells_append sw₁ sw₂ ▸ hrc) with h | h
        · exact h
        · exact (hrc₂ h).elim
      rw [applyColSwaps_eq_of_notMem _ sw₂ hrc₂]
      exact h₁.2.1 rc hrc₁
  · intro r hra hrb
    rw [applyColSwaps_append]
    by_cases hrm : r = r_m
    · subst hrm
      exact add_right_cancel (b := ({a} : Multiset α)) (h₂.2.2.2.1.trans h₁.2.2.2.2)
    · rw [h₂.2.2.1 r hrm hrb, h₁.2.2.1 r hra hrm]
  · rw [applyColSwaps_append, h₂.2.2.1 r_a ham hab]
    exact h₁.2.2.2.1
  · rw [applyColSwaps_append, h₂.2.2.2.2, h₁.2.2.1 r_b hab.symm hmb.symm]

/-- Reverse-order row transitivity: executing `(r_m, r_b, a, b)` first and `(r_a, r_m, a, b)`
second on `allowed \ colSwapCells sw₁` also produces `ValidColSwapList M A allowed r_a r_b a b`. -/
theorem ValidColSwapList.trans_row_left {α : Type*} [Fintype α] [DecidableEq α]
    {M : α → α → α} {A : α → α → Finset α} {allowed : Finset (α × α)}
    {r_a r_m r_b a b : α} {sw₁ sw₂ : List (α × α × α)}
    (ham : r_a ≠ r_m) (hmb : r_m ≠ r_b) (hab : r_a ≠ r_b)
    (h₁ : ValidColSwapList M A allowed r_m r_b a b sw₁)
    (h₂ : ValidColSwapList (applyColSwaps M sw₁) A (allowed \ colSwapCells sw₁) r_a r_m a b sw₂) :
    ValidColSwapList M A allowed r_a r_b a b (sw₁ ++ sw₂) :=
  (h₁.symm.trans_row hmb.symm ham.symm hab.symm h₂.symm).symm

end ColSwapCalculus

/-! ### Clean group cells and four deterministic row-balancing gadgets -/

section GroupRowGadgets

/-- A cell `(r, c) : G × G` inside `(G ⊕ Fin t) × (G ⊕ Fin t)` is clean and additive in `M` with
respect to `allowed` when `(Sum.inl r, Sum.inl c) ∈ allowed` and
`M (Sum.inl r) (Sum.inl c) = Sum.inl (r + c)`. -/
@[expose]
def IsCleanAddCell {G : Type*} [Add G] {t : ℕ}
    (M : (G ⊕ Fin t) → (G ⊕ Fin t) → (G ⊕ Fin t))
    (allowed : Finset ((G ⊕ Fin t) × (G ⊕ Fin t))) (r c : G) : Prop :=
  (Sum.inl r, Sum.inl c) ∈ allowed ∧ M (Sum.inl r) (Sum.inl c) = Sum.inl (r + c)

/-- Definitional unfolding of `LatinSquare.IsCleanAddCell`. -/
lemma isCleanAddCell_def {G : Type*} [Add G] {t : ℕ}
    (M : (G ⊕ Fin t) → (G ⊕ Fin t) → (G ⊕ Fin t))
    (allowed : Finset ((G ⊕ Fin t) × (G ⊕ Fin t))) (r c : G) :
    IsCleanAddCell M allowed r c =
      ((Sum.inl r, Sum.inl c) ∈ allowed ∧ M (Sum.inl r) (Sum.inl c) = Sum.inl (r + c)) := rfl

/-- Monotonicity of `IsCleanAddCell` in `allowed`. -/
theorem IsCleanAddCell.mono {G : Type*} [Add G] {t : ℕ}
    {M : (G ⊕ Fin t) → (G ⊕ Fin t) → (G ⊕ Fin t)}
    {allowed₁ allowed₂ : Finset ((G ⊕ Fin t) × (G ⊕ Fin t))} {r c : G}
    (h : IsCleanAddCell M allowed₁ r c) (hsub : allowed₁ ⊆ allowed₂) :
    IsCleanAddCell M allowed₂ r c :=
  ⟨hsub h.1, h.2⟩

/-- `IsCleanAddCell` persists across `applyColSwaps M sw` on `allowed \ colSwapCells sw` at every
untouched cell. -/
theorem IsCleanAddCell.of_applyColSwaps {G : Type*} [Add G] {t : ℕ}
    [DecidableEq (G ⊕ Fin t)]
    {M : (G ⊕ Fin t) → (G ⊕ Fin t) → (G ⊕ Fin t)}
    {allowed : Finset ((G ⊕ Fin t) × (G ⊕ Fin t))}
    (sw : List ((G ⊕ Fin t) × (G ⊕ Fin t) × (G ⊕ Fin t)))
    {r c : G} (h : IsCleanAddCell M allowed r c)
    (hnot : (Sum.inl r, Sum.inl c) ∉ colSwapCells sw) :
    IsCleanAddCell (applyColSwaps M sw) (allowed \ colSwapCells sw) r c :=
  ⟨Finset.mem_sdiff.mpr ⟨h.1, hnot⟩, (applyColSwaps_eq_of_notMem M sw hnot).trans h.2⟩

/-- **Gadget 1 (`1`-Swap Single-Step Gadget)**: when `r_a ≠ r_b` and `b - r_b = a - r_a` in an
abelian group `G`, a single column transposition in column `a - r_a` exchanges `a` and `b` between
rows `r_a` and `r_b`. -/
theorem exists_singleStep_colSwap {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {t : ℕ} {M : (G ⊕ Fin t) → (G ⊕ Fin t) → (G ⊕ Fin t)}
    {A : (G ⊕ Fin t) → (G ⊕ Fin t) → Finset (G ⊕ Fin t)}
    {allowed : Finset ((G ⊕ Fin t) × (G ⊕ Fin t))}
    {r_a r_b a b : G} (_hr : r_a ≠ r_b) (hcol : b - r_b = a - r_a)
    (hc_a : IsCleanAddCell M allowed r_a (a - r_a))
    (hc_b : IsCleanAddCell M allowed r_b (a - r_a))
    (hav_a : Sum.inl b ∉ A (Sum.inl r_a) (Sum.inl (a - r_a)))
    (hav_b : Sum.inl a ∉ A (Sum.inl r_b) (Sum.inl (a - r_a))) :
    ∃ sw : List ((G ⊕ Fin t) × (G ⊕ Fin t) × (G ⊕ Fin t)),
      sw.length ≤ 1 ∧
      ValidColSwapList M A allowed (Sum.inl r_a) (Sum.inl r_b) (Sum.inl a) (Sum.inl b) sw := by
  refine ⟨[(Sum.inl (a - r_a), Sum.inl r_a, Sum.inl r_b)], Nat.le_refl 1, ?_⟩
  refine ValidColSwapList.single hc_a.1 hc_b.1 ?_ ?_ hav_a hav_b
  · rw [hc_a.2, add_sub_cancel]
  · rw [hc_b.2, ← hcol, add_sub_cancel]

private lemma elemTwo_add_self {D : ℕ} (v : Fin D → ZMod 2) : v + v = 0 := by
  have hz : ∀ x : ZMod 2, x + x = 0 := by decide
  ext i
  exact hz (v i)

private lemma elemTwo_sub_eq_add {D : ℕ} (u v : Fin D → ZMod 2) : u - v = u + v := by
  rw [sub_eq_add_neg]
  have hneg : -v = v := neg_eq_iff_add_eq_zero.mpr (elemTwo_add_self v)
  rw [hneg]

/-- **Gadget 2 (`5`-Cell XOR Gadget)**: on `G = ZMod m × (Fin D → ZMod 2)`, when `r_a.1 = r_b.1`,
`a.1 = b.1`, `r_a ≠ r_b`, `a ≠ b`, and `b - r_b ≠ a - r_a`, three column swaps across
`c₁ = a - r_a`, `c₂ = b - r_b`, and `r_c = r_a + (b - a)` touch `5` clean cells and realize
`ValidColSwapList`. -/
theorem exists_xorFiveCell_colSwap {m D t : ℕ} [NeZero m]
    {M : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {allowed : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)}
    (hr_fst : r_a.1 = r_b.1) (hs_fst : a.1 = b.1)
    (hr_ne : r_a ≠ r_b) (hs_ne : a ≠ b) (hc_ne : b - r_b ≠ a - r_a)
    (hc1 : IsCleanAddCell M allowed r_a (a - r_a))
    (hc2 : IsCleanAddCell M allowed r_b (a - r_a))
    (hc3 : IsCleanAddCell M allowed (r_a + (b - a)) (a - r_a))
    (hc4 : IsCleanAddCell M allowed r_b (b - r_b))
    (hc5 : IsCleanAddCell M allowed (r_a + (b - a)) (b - r_b))
    (hav1 : Sum.inl b ∉ A (Sum.inl r_a) (Sum.inl (a - r_a)))
    (hav2 : Sum.inl a ∉ A (Sum.inl r_b) (Sum.inl (a - r_a)))
    (hav3 : Sum.inl (r_b + (a - r_a)) ∉ A (Sum.inl (r_a + (b - a))) (Sum.inl (a - r_a)))
    (hav4 : Sum.inl (r_b + (a - r_a)) ∉ A (Sum.inl r_b) (Sum.inl (b - r_b)))
    (hav5 : Sum.inl b ∉ A (Sum.inl (r_a + (b - a))) (Sum.inl (b - r_b))) :
    ∃ sw, sw.length ≤ 3 ∧
      ValidColSwapList M A allowed (Sum.inl r_a) (Sum.inl r_b) (Sum.inl a) (Sum.inl b) sw := by
  let c₁ := a - r_a
  let c₂ := b - r_b
  let r_c := r_a + (b - a)
  let z := r_b + c₁
  have hrc_ne_ra : r_c ≠ r_a := fun h ↦
    hs_ne (sub_eq_zero.mp (add_left_cancel (h.trans (add_zero r_a).symm))).symm
  have hrc_ne_rb : r_c ≠ r_b := by
    intro h
    apply hc_ne
    refine Prod.ext ?_ ?_
    · change b.1 - r_b.1 = a.1 - r_a.1
      rw [hs_fst, hr_fst]
    · have h2 : r_a.2 + (b.2 - a.2) = r_b.2 := congrArg Prod.snd h
      change b.2 - r_b.2 = a.2 - r_a.2
      rw [elemTwo_sub_eq_add] at h2
      rw [elemTwo_sub_eq_add, elemTwo_sub_eq_add, ← h2]
      calc b.2 + (r_a.2 + (b.2 + a.2))
          = (b.2 + b.2) + (a.2 + r_a.2) := by abel
        _ = a.2 + r_a.2 := by rw [elemTwo_add_self, zero_add]
  have hrc_add_c2 : r_c + c₂ = z := by
    refine Prod.ext ?_ ?_
    · change r_a.1 + (b.1 - a.1) + (b.1 - r_b.1) = r_b.1 + (a.1 - r_a.1)
      rw [hs_fst, hr_fst]
      ring
    · change r_a.2 + (b.2 - a.2) + (b.2 - r_b.2) = r_b.2 + (a.2 - r_a.2)
      rw [elemTwo_sub_eq_add, elemTwo_sub_eq_add, elemTwo_sub_eq_add]
      calc r_a.2 + (b.2 + a.2) + (b.2 + r_b.2)
          = (b.2 + b.2) + (r_b.2 + (a.2 + r_a.2)) := by abel
        _ = r_b.2 + (a.2 + r_a.2) := by rw [elemTwo_add_self, zero_add]
  let C₁ : (ZMod m × (Fin D → ZMod 2)) ⊕ Fin t := Sum.inl c₁
  let C₂ : (ZMod m × (Fin D → ZMod 2)) ⊕ Fin t := Sum.inl c₂
  let R_a : (ZMod m × (Fin D → ZMod 2)) ⊕ Fin t := Sum.inl r_a
  let R_b : (ZMod m × (Fin D → ZMod 2)) ⊕ Fin t := Sum.inl r_b
  let R_c : (ZMod m × (Fin D → ZMod 2)) ⊕ Fin t := Sum.inl r_c
  have hRab : R_a ≠ R_b := fun h ↦ hr_ne (Sum.inl.inj h)
  have hRac : R_a ≠ R_c := fun h ↦ hrc_ne_ra (Sum.inl.inj h).symm
  have hRbc : R_b ≠ R_c := fun h ↦ hrc_ne_rb (Sum.inl.inj h).symm
  have hC12 : C₁ ≠ C₂ := fun h ↦ hc_ne (Sum.inl.inj h).symm
  have hv_ac1 : M R_a C₁ = Sum.inl a := hc1.2.trans (congrArg Sum.inl (add_sub_cancel r_a a))
  have hv_bc1 : M R_b C₁ = Sum.inl z := hc2.2
  have hv_cc1 : M R_c C₁ = Sum.inl b :=
    hc3.2.trans (congrArg Sum.inl (by abel))
  have hv_bc2 : M R_b C₂ = Sum.inl b := hc4.2.trans (congrArg Sum.inl (add_sub_cancel r_b b))
  have hv_cc2 : M R_c C₂ = Sum.inl z := hc5.2.trans (congrArg Sum.inl hrc_add_c2)
  let M₁ := colSwap M C₁ R_a R_b
  let M₂ := colSwap M₁ C₁ R_a R_c
  let M₃ := colSwap M₂ C₂ R_b R_c
  have hM1_a1 : M₁ R_a C₁ = Sum.inl z := by simp [M₁, hv_bc1]
  have hM1_b1 : M₁ R_b C₁ = Sum.inl a := by simp [M₁, hv_ac1]
  have hM1_c1 : M₁ R_c C₁ = Sum.inl b :=
    (colSwap_apply_of_ne_row M C₁ C₁ hRac.symm hRbc.symm).trans hv_cc1
  have hM2_a1 : M₂ R_a C₁ = Sum.inl b := by simp [M₂, hM1_c1]
  have hM2_b1 : M₂ R_b C₁ = Sum.inl a :=
    (colSwap_apply_of_ne_row M₁ C₁ C₁ hRab.symm hRbc).trans hM1_b1
  have hM2_c1 : M₂ R_c C₁ = Sum.inl z := by simp [M₂, hM1_a1]
  have hM2_b2 : M₂ R_b C₂ = Sum.inl b :=
    (colSwap_apply_of_ne_col M₁ R_a R_c R_b hC12.symm).trans
      ((colSwap_apply_of_ne_col M R_a R_b R_b hC12.symm).trans hv_bc2)
  have hM2_c2 : M₂ R_c C₂ = Sum.inl z :=
    (colSwap_apply_of_ne_col M₁ R_a R_c R_c hC12.symm).trans
      ((colSwap_apply_of_ne_col M R_a R_b R_c hC12.symm).trans hv_cc2)
  refine ⟨[(C₁, R_a, R_b), (C₁, R_a, R_c), (C₂, R_b, R_c)], Nat.le_refl 3, ?_, ?_, ?_, ?_, ?_⟩
  · intro rc hrc
    simp only [colSwapCells, Finset.mem_insert, Finset.notMem_empty, or_false] at hrc
    rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hc1.1
    · exact hc2.1
    · exact hc1.1
    · exact hc3.1
    · exact hc4.1
    · exact hc5.1
  · intro rc hrc
    change M₃ rc.1 rc.2 ∉ A rc.1 rc.2
    simp only [colSwapCells, Finset.mem_insert, Finset.notMem_empty, or_false] at hrc
    rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [M₃]; rw [colSwap_apply_of_ne_col M₂ R_b R_c R_a hC12, hM2_a1]; exact hav1
    · dsimp only [M₃]; rw [colSwap_apply_of_ne_col M₂ R_b R_c R_b hC12, hM2_b1]; exact hav2
    · dsimp only [M₃]; rw [colSwap_apply_of_ne_col M₂ R_b R_c R_a hC12, hM2_a1]; exact hav1
    · dsimp only [M₃]; rw [colSwap_apply_of_ne_col M₂ R_b R_c R_c hC12, hM2_c1]; exact hav3
    · dsimp only [M₃]; rw [colSwap_apply_left M₂ C₂ R_b R_c, hM2_c2]; exact hav4
    · dsimp only [M₃]; rw [colSwap_apply_right M₂ C₂ R_b R_c, hM2_b2]; exact hav5
  · intro r hra hrb
    change rowMultiset M₃ r = rowMultiset M r
    by_cases hrc : r = R_c
    · subst hrc
      have e1 : rowMultiset M₁ R_c = rowMultiset M R_c :=
        rowMultiset_colSwap_of_ne M C₁ hRac.symm hRbc.symm
      have e2 : rowMultiset M₂ R_c + {Sum.inl b} = rowMultiset M₁ R_c + {Sum.inl z} := by
        simpa only [hM1_c1, hM1_a1] using rowMultiset_colSwap_right M₁ C₁ R_a R_c
      have e3 : rowMultiset M₃ R_c + {Sum.inl z} = rowMultiset M₂ R_c + {Sum.inl b} := by
        simpa only [hM2_c2, hM2_b2] using rowMultiset_colSwap_right M₂ C₂ R_b R_c
      exact add_right_cancel (b := ({Sum.inl z} : Multiset _)) (e3.trans (e2.trans (by rw [e1])))
    · rw [rowMultiset_colSwap_of_ne M₂ C₂ hrb hrc,
          rowMultiset_colSwap_of_ne M₁ C₁ hra hrc,
          rowMultiset_colSwap_of_ne M C₁ hra hrb]
  · change rowMultiset M₃ R_a + {Sum.inl a} = rowMultiset M R_a + {Sum.inl b}
    have e1 : rowMultiset M₁ R_a + {Sum.inl a} = rowMultiset M R_a + {Sum.inl z} := by
      simpa only [hv_ac1, hv_bc1] using rowMultiset_colSwap_left M C₁ R_a R_b
    have e2 : rowMultiset M₂ R_a + {Sum.inl z} = rowMultiset M₁ R_a + {Sum.inl b} := by
      simpa only [hM1_a1, hM1_c1] using rowMultiset_colSwap_left M₁ C₁ R_a R_c
    have e3 : rowMultiset M₃ R_a = rowMultiset M₂ R_a :=
      rowMultiset_colSwap_of_ne M₂ C₂ hRab hRac
    rw [e3]
    apply add_right_cancel (b := ({Sum.inl z} : Multiset _))
    calc rowMultiset M₂ R_a + {Sum.inl a} + {Sum.inl z}
        = (rowMultiset M₂ R_a + {Sum.inl z}) + {Sum.inl a} := by abel
      _ = (rowMultiset M₁ R_a + {Sum.inl b}) + {Sum.inl a} := by rw [e2]
      _ = (rowMultiset M₁ R_a + {Sum.inl a}) + {Sum.inl b} := by abel
      _ = (rowMultiset M R_a + {Sum.inl z}) + {Sum.inl b} := by rw [e1]
      _ = rowMultiset M R_a + {Sum.inl b} + {Sum.inl z} := by abel
  · change rowMultiset M₃ R_b + {Sum.inl b} = rowMultiset M R_b + {Sum.inl a}
    have e1 : rowMultiset M₁ R_b + {Sum.inl z} = rowMultiset M R_b + {Sum.inl a} := by
      simpa only [hv_bc1, hv_ac1] using rowMultiset_colSwap_right M C₁ R_a R_b
    have e2 : rowMultiset M₂ R_b = rowMultiset M₁ R_b :=
      rowMultiset_colSwap_of_ne M₁ C₁ hRab.symm hRbc
    have e3 : rowMultiset M₃ R_b + {Sum.inl b} = rowMultiset M₂ R_b + {Sum.inl z} := by
      simpa only [hM2_b2, hM2_c2] using rowMultiset_colSwap_left M₂ C₂ R_b R_c
    exact e3.trans ((congrArg (· + {Sum.inl z}) e2).trans e1)

/-- Column sequence `c_j` (`j : Fin m`) of the `3 × m` alternating-coset chain gadget on
`ZMod m × (Fin D → ZMod 2)`. -/
@[expose]
def chainCol {m D : ℕ} (r_a r_b a b : ZMod m × (Fin D → ZMod 2)) (j : Fin m) :
    ZMod m × (Fin D → ZMod 2) :=
  ((a - r_a).1 + (j.val : ZMod m) * (b.1 - a.1),
   if j.val % 2 = 1 then (a - r_a).2 + (r_b.2 - r_a.2) else (a - r_a).2)

/-- Definitional unfolding of `LatinSquare.chainCol`. -/
lemma chainCol_def {m D : ℕ} (r_a r_b a b : ZMod m × (Fin D → ZMod 2)) (j : Fin m) :
    chainCol r_a r_b a b j =
      ((a - r_a).1 + (j.val : ZMod m) * (b.1 - a.1),
       if j.val % 2 = 1 then (a - r_a).2 + (r_b.2 - r_a.2) else (a - r_a).2) := rfl

/-- Initial column `chainCol r_a r_b a b ⟨0, hm⟩ = a - r_a`. -/
@[simp]
lemma chainCol_zero {m D : ℕ} {hm : 0 < m} (r_a r_b a b : ZMod m × (Fin D → ZMod 2)) :
    chainCol r_a r_b a b ⟨0, hm⟩ = a - r_a :=
  Prod.ext (by simp [chainCol]) (by simp [chainCol])

/-- When `m` is prime and `a.1 ≠ b.1`, the `m` columns `chainCol r_a r_b a b j` have pairwise
distinct `ZMod m`-coordinates (and hence are injective). -/
theorem injective_chainCol {m D : ℕ} (hm : Nat.Prime m)
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)} (hs_fst : a.1 ≠ b.1) :
    Function.Injective (chainCol r_a r_b a b) := by
  have : Fact (Nat.Prime m) := ⟨hm⟩
  intro j₁ j₂ heq
  have hfst : (a - r_a).1 + (j₁.val : ZMod m) * (b.1 - a.1) =
      (a - r_a).1 + (j₂.val : ZMod m) * (b.1 - a.1) := congrArg Prod.fst heq
  have hδ : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hs_fst.symm
  have hnat : (j₁.val : ZMod m) = (j₂.val : ZMod m) := mul_right_cancel₀ hδ (add_left_cancel hfst)
  ext
  have hv := congrArg ZMod.val hnat
  simpa only [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] using hv

private def chainSym {m D : ℕ} (r_a r_b a b : ZMod m × (Fin D → ZMod 2)) (k : ℕ) :
    ZMod m × (Fin D → ZMod 2) :=
  (a.1 + (k : ZMod m) * (b.1 - a.1),
   if k % 2 = 0 then a.2 + (r_b.2 - r_a.2) else a.2)

private lemma rb_add_chainCol {m D : ℕ} {r_a r_b a b : ZMod m × (Fin D → ZMod 2)}
    (hr_fst : r_a.1 = r_b.1) (j : Fin m) :
    r_b + chainCol r_a r_b a b j = chainSym r_a r_b a b j.val := by
  refine Prod.ext ?_ ?_
  · change r_b.1 + ((a.1 - r_a.1) + (j.val : ZMod m) * (b.1 - a.1)) =
      a.1 + (j.val : ZMod m) * (b.1 - a.1)
    rw [← hr_fst, ← add_assoc, add_sub_cancel]
  · dsimp only [chainCol, chainSym, Prod.snd_add, Prod.snd_sub]
    split_ifs with hj hj0 hj0'
    · omega
    · rw [elemTwo_sub_eq_add, elemTwo_sub_eq_add]
      calc r_b.2 + (a.2 + r_a.2 + (r_b.2 + r_a.2))
          = a.2 + (r_b.2 + r_b.2) + (r_a.2 + r_a.2) := by abel
        _ = a.2 := by rw [elemTwo_add_self, elemTwo_add_self, add_zero, add_zero]
    · abel
    · omega

private lemma r2_add_chainCol {m D : ℕ} (r_a r_b a b : ZMod m × (Fin D → ZMod 2)) (j : Fin m) :
    (r_a.1 + (b.1 - a.1), r_a.2) + chainCol r_a r_b a b j =
      chainSym r_a r_b a b (j.val + 1) := by
  refine Prod.ext ?_ ?_
  · change (r_a.1 + (b.1 - a.1)) + ((a.1 - r_a.1) + (j.val : ZMod m) * (b.1 - a.1)) =
      a.1 + ((j.val + 1 : ℕ) : ZMod m) * (b.1 - a.1)
    push_cast
    ring
  · dsimp only [chainCol, chainSym, Prod.snd_add, Prod.snd_sub]
    split_ifs with hj hj1 hj1'
    · abel
    · omega
    · omega
    · exact add_sub_cancel r_a.2 a.2

/-- **Alternating-Coset Chain Tail (`m - 1` Swaps)**: for an odd prime `m` on
`G = ZMod m × (Fin D → ZMod 2)`, when `r_a.1 = r_b.1`, `a.1 ≠ b.1`, and `a.2 = b.2`, the `m - 1`
column swaps on `chainCol r_a r_b a b j` (`1 ≤ j.val`) between `r_b` and
`R₂ = (r_a.1 + (b.1 - a.1), r_a.2)` realize `ValidColSwapList` from `R₂` to `r_b` on `(a, b)`. -/
theorem exists_chainTail_colSwap {m D t : ℕ} [NeZero m] (hm : Nat.Prime m) (hodd : Odd m)
    {M : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {allowed : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)}
    (hr_fst : r_a.1 = r_b.1) (hs_fst : a.1 ≠ b.1) (hs_snd : a.2 = b.2)
    (hc_tail : ∀ j : Fin m, 1 ≤ j.val →
      IsCleanAddCell M allowed r_b (chainCol r_a r_b a b j) ∧
      IsCleanAddCell M allowed (r_a.1 + (b.1 - a.1), r_a.2) (chainCol r_a r_b a b j) ∧
      Sum.inl ((r_a.1 + (b.1 - a.1), r_a.2) + chainCol r_a r_b a b j) ∉
        A (Sum.inl r_b) (Sum.inl (chainCol r_a r_b a b j)) ∧
      Sum.inl (r_b + chainCol r_a r_b a b j) ∉
        A (Sum.inl (r_a.1 + (b.1 - a.1), r_a.2)) (Sum.inl (chainCol r_a r_b a b j))) :
    ∃ sw, sw.length ≤ m - 1 ∧
      ValidColSwapList M A allowed
        (Sum.inl (r_a.1 + (b.1 - a.1), r_a.2)) (Sum.inl r_b) (Sum.inl a) (Sum.inl b) sw := by
  let R₂ : ZMod m × (Fin D → ZMod 2) := (r_a.1 + (b.1 - a.1), r_a.2)
  have hinj_col := injective_chainCol hm (r_a := r_a) (r_b := r_b) (b := b) hs_fst
  let tailPair (j : Fin m) :
      Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
        ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)) :=
    {(Sum.inl r_b, Sum.inl (chainCol r_a r_b a b j)),
     (Sum.inl R₂, Sum.inl (chainCol r_a r_b a b j))}
  let remAllowed (k : ℕ) :=
    (Finset.univ.filter (fun j : Fin m ↦ k ≤ j.val)).biUnion tailPair
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ∃ swk, swk.length = k - 1 ∧
        ValidColSwapList M A (allowed \ remAllowed k)
          (Sum.inl r_b) (Sum.inl R₂)
          (Sum.inl (chainSym r_a r_b a b 1)) (Sum.inl (chainSym r_a r_b a b k)) swk := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨[], rfl, ValidColSwapList.nil _ _ _ _ _ _⟩
      · obtain ⟨swk, hlen, hvalk⟩ := ih (by omega) (by omega)
        let jk : Fin m := ⟨k, hkm⟩
        have hjk1 : 1 ≤ jk.val := by change 1 ≤ k; omega
        obtain ⟨hcb, hc2, havb, hav2⟩ := hc_tail jk hjk1
        have hrem_b : (Sum.inl r_b, Sum.inl (chainCol r_a r_b a b jk)) ∈ remAllowed k :=
          Finset.mem_biUnion.mpr ⟨jk, Finset.mem_filter.mpr ⟨Finset.mem_univ jk, le_rfl⟩,
            by simp [tailPair]⟩
        have hrem_2 : (Sum.inl R₂, Sum.inl (chainCol r_a r_b a b jk)) ∈ remAllowed k :=
          Finset.mem_biUnion.mpr ⟨jk, Finset.mem_filter.mpr ⟨Finset.mem_univ jk, le_rfl⟩,
            by simp [tailPair]⟩
        have hnot_swk_b : (Sum.inl r_b, Sum.inl (chainCol r_a r_b a b jk)) ∉ colSwapCells swk :=
          fun hmk ↦ (Finset.mem_sdiff.mp (hvalk.1 hmk)).2 hrem_b
        have hnot_swk_2 : (Sum.inl R₂, Sum.inl (chainCol r_a r_b a b jk)) ∉ colSwapCells swk :=
          fun hmk ↦ (Finset.mem_sdiff.mp (hvalk.1 hmk)).2 hrem_2
        have hnot_rem1_b : (Sum.inl r_b, Sum.inl (chainCol r_a r_b a b jk)) ∉
            remAllowed (k + 1) := by
          intro hmr
          rcases Finset.mem_biUnion.mp hmr with ⟨j, hj, hjmem⟩
          have hjk_le : k + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
          have hceq : chainCol r_a r_b a b jk = chainCol r_a r_b a b j := by
            simp only [tailPair, Finset.mem_insert, Finset.mem_singleton] at hjmem
            rcases hjmem with h | h <;> exact Sum.inl.inj (Prod.mk.inj h).2
          have := congrArg Fin.val (hinj_col hceq)
          change k = j.val at this
          omega
        have hnot_rem1_2 : (Sum.inl R₂, Sum.inl (chainCol r_a r_b a b jk)) ∉
            remAllowed (k + 1) := by
          intro hmr
          rcases Finset.mem_biUnion.mp hmr with ⟨j, hj, hjmem⟩
          have hjk_le : k + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
          have hceq : chainCol r_a r_b a b jk = chainCol r_a r_b a b j := by
            simp only [tailPair, Finset.mem_insert, Finset.mem_singleton] at hjmem
            rcases hjmem with h | h <;> exact Sum.inl.inj (Prod.mk.inj h).2
          have := congrArg Fin.val (hinj_col hceq)
          change k = j.val at this
          omega
        have hsub_rem : allowed \ remAllowed k ⊆ allowed \ remAllowed (k + 1) := by
          refine Finset.sdiff_subset_sdiff Finset.Subset.rfl fun rc hrc ↦ ?_
          rcases Finset.mem_biUnion.mp hrc with ⟨j, hj, hjmem⟩
          exact Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
              have := (Finset.mem_filter.mp hj).2; omega⟩, hjmem⟩
        have hcb_M := hcb.of_applyColSwaps swk hnot_swk_b
        have hc2_M := hc2.of_applyColSwaps swk hnot_swk_2
        have hstep : ValidColSwapList (applyColSwaps M swk) A
            ((allowed \ remAllowed (k + 1)) \ colSwapCells swk)
            (Sum.inl r_b) (Sum.inl R₂)
            (Sum.inl (chainSym r_a r_b a b k)) (Sum.inl (chainSym r_a r_b a b (k + 1)))
            [(Sum.inl (chainCol r_a r_b a b jk), Sum.inl r_b, Sum.inl R₂)] := by
          refine ValidColSwapList.single ?_ ?_ ?_ ?_ ?_ ?_
          · exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hcb.1, hnot_rem1_b⟩, hnot_swk_b⟩
          · exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hc2.1, hnot_rem1_2⟩, hnot_swk_2⟩
          · rw [hcb_M.2, rb_add_chainCol hr_fst jk]
          · rw [hc2_M.2, r2_add_chainCol r_a r_b a b jk]
          · rwa [← r2_add_chainCol r_a r_b a b jk]
          · rwa [← rb_add_chainCol hr_fst jk]
        refine ⟨swk ++ [(Sum.inl (chainCol r_a r_b a b jk), Sum.inl r_b, Sum.inl R₂)],
          by rw [List.length_append, hlen]; dsimp; omega,
          (hvalk.mono hsub_rem).trans_sym hstep⟩
  obtain ⟨swm, hlenm, hvalm⟩ := hind m hm.pos le_rfl
  have hsym1 : chainSym r_a r_b a b 1 = b := by
    refine Prod.ext ?_ ?_
    · change a.1 + ((1 : ℕ) : ZMod m) * (b.1 - a.1) = b.1
      push_cast; ring
    · change (if 1 % 2 = 0 then a.2 + (r_b.2 - r_a.2) else a.2) = b.2
      simpa using hs_snd
  have hsymm : chainSym r_a r_b a b m = a := by
    rcases hodd with ⟨q, hq⟩
    have hm_odd : m % 2 ≠ 0 := by omega
    refine Prod.ext ?_ ?_
    · change a.1 + (m : ZMod m) * (b.1 - a.1) = a.1
      rw [ZMod.natCast_self, zero_mul, add_zero]
    · dsimp only [chainSym]
      simp only [hm_odd, ↓reduceIte]
  rw [hsym1, hsymm] at hvalm
  exact ⟨swm, by omega, (hvalm.mono Finset.sdiff_subset).symm⟩

/-- **Gadget 3 (`3 × m` Alternating-Coset Chain)**: for an odd prime `m` on
`G = ZMod m × (Fin D → ZMod 2)`, when `r_a.1 = r_b.1`, `r_a ≠ r_b`, `a.1 ≠ b.1`, and `a.2 = b.2`,
`m` column swaps across `chainCol r_a r_b a b j` (`j : Fin m`) and auxiliary row
`R₂ = (r_a.1 + (b.1 - a.1), r_a.2)` realize `ValidColSwapList`. -/
theorem exists_chainThreeByM_colSwap {m D t : ℕ} [NeZero m] (hm : Nat.Prime m) (hodd : Odd m)
    {M : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {allowed : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)}
    (hr_fst : r_a.1 = r_b.1) (hr_ne : r_a ≠ r_b) (hs_fst : a.1 ≠ b.1) (hs_snd : a.2 = b.2)
    (hc0_a : IsCleanAddCell M allowed r_a (a - r_a))
    (hc0_2 : IsCleanAddCell M allowed (r_a.1 + (b.1 - a.1), r_a.2) (a - r_a))
    (hav0_a : Sum.inl b ∉ A (Sum.inl r_a) (Sum.inl (a - r_a)))
    (hav0_2 : Sum.inl a ∉ A (Sum.inl (r_a.1 + (b.1 - a.1), r_a.2)) (Sum.inl (a - r_a)))
    (hc_tail : ∀ j : Fin m, 1 ≤ j.val →
      IsCleanAddCell M allowed r_b (chainCol r_a r_b a b j) ∧
      IsCleanAddCell M allowed (r_a.1 + (b.1 - a.1), r_a.2) (chainCol r_a r_b a b j) ∧
      Sum.inl ((r_a.1 + (b.1 - a.1), r_a.2) + chainCol r_a r_b a b j) ∉
        A (Sum.inl r_b) (Sum.inl (chainCol r_a r_b a b j)) ∧
      Sum.inl (r_b + chainCol r_a r_b a b j) ∉
        A (Sum.inl (r_a.1 + (b.1 - a.1), r_a.2)) (Sum.inl (chainCol r_a r_b a b j))) :
    ∃ sw, sw.length ≤ m ∧
      ValidColSwapList M A allowed (Sum.inl r_a) (Sum.inl r_b) (Sum.inl a) (Sum.inl b) sw := by
  let R₂ : ZMod m × (Fin D → ZMod 2) := (r_a.1 + (b.1 - a.1), r_a.2)
  have hδ : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hs_fst.symm
  have hR₂_ra : R₂ ≠ r_a := fun h ↦
    hδ (add_left_cancel ((congrArg Prod.fst h).trans (add_zero r_a.1).symm))
  have hR₂_rb : R₂ ≠ r_b := fun h ↦
    hδ (add_left_cancel ((congrArg Prod.fst h).trans (hr_fst.symm.trans (add_zero r_a.1).symm)))
  have hinj_col := injective_chainCol hm (r_a := r_a) (r_b := r_b) (b := b) hs_fst
  have hcol0 : chainCol r_a r_b a b ⟨0, hm.pos⟩ = a - r_a :=
    Prod.ext (by simp [chainCol]) (by simp [chainCol])
  have hR₂_c0 : R₂ + (a - r_a) = b := by
    refine Prod.ext ?_ ?_
    · change (r_a.1 + (b.1 - a.1)) + (a.1 - r_a.1) = b.1
      ring
    · change r_a.2 + (a.2 - r_a.2) = b.2
      rw [add_sub_cancel, hs_snd]
  let tailPair (j : Fin m) :
      Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
        ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)) :=
    {(Sum.inl r_b, Sum.inl (chainCol r_a r_b a b j)),
     (Sum.inl R₂, Sum.inl (chainCol r_a r_b a b j))}
  let rem1 := (Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val)).biUnion tailPair
  let sw₀ : List (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) × ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)) :=
    [(Sum.inl (a - r_a), Sum.inl r_a, Sum.inl R₂)]
  have hsw₀ : ValidColSwapList M A (allowed \ rem1)
      (Sum.inl r_a) (Sum.inl R₂) (Sum.inl a) (Sum.inl b) sw₀ := by
    refine ValidColSwapList.single ?_ ?_ ?_ ?_ hav0_a hav0_2
    · refine Finset.mem_sdiff.mpr ⟨hc0_a.1, fun hmem ↦ ?_⟩
      rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hjmem⟩
      have hj1 : 1 ≤ j.val := (Finset.mem_filter.mp hj).2
      have hceq : a - r_a = chainCol r_a r_b a b j := by
        simp only [tailPair, Finset.mem_insert, Finset.mem_singleton] at hjmem
        rcases hjmem with h | h <;> exact Sum.inl.inj (Prod.mk.inj h).2
      have hj0 : 0 = j.val := congrArg Fin.val (hinj_col (hcol0.trans hceq))
      omega
    · refine Finset.mem_sdiff.mpr ⟨hc0_2.1, fun hmem ↦ ?_⟩
      rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hjmem⟩
      have hj1 : 1 ≤ j.val := (Finset.mem_filter.mp hj).2
      have hceq : a - r_a = chainCol r_a r_b a b j := by
        simp only [tailPair, Finset.mem_insert, Finset.mem_singleton] at hjmem
        rcases hjmem with h | h <;> exact Sum.inl.inj (Prod.mk.inj h).2
      have hj0 : 0 = j.val := congrArg Fin.val (hinj_col (hcol0.trans hceq))
      omega
    · rw [hc0_a.2, add_sub_cancel]
    · rw [hc0_2.2, hR₂_c0]
  obtain ⟨swm, hlenm, hvalm⟩ := exists_chainTail_colSwap hm hodd
    (M := applyColSwaps M sw₀) (A := A) (allowed := allowed \ colSwapCells sw₀)
    hr_fst hs_fst hs_snd (fun j hj1 ↦ by
      obtain ⟨hcb, hc2, havb, hav2⟩ := hc_tail j hj1
      have hnot_b : (Sum.inl r_b, Sum.inl (chainCol r_a r_b a b j)) ∉ colSwapCells sw₀ :=
        fun hm0 ↦ (Finset.mem_sdiff.mp (hsw₀.1 hm0)).2
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩,
            by simp [tailPair]⟩)
      have hnot_2 : (Sum.inl R₂, Sum.inl (chainCol r_a r_b a b j)) ∉ colSwapCells sw₀ :=
        fun hm0 ↦ (Finset.mem_sdiff.mp (hsw₀.1 hm0)).2
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩,
            by simp [tailPair]⟩)
      exact ⟨hcb.of_applyColSwaps sw₀ hnot_b, hc2.of_applyColSwaps sw₀ hnot_2, havb, hav2⟩)
  have hm_pos := hm.pos
  exact ⟨sw₀ ++ swm, by rw [List.length_append]; dsimp [sw₀]; omega,
    (hsw₀.mono Finset.sdiff_subset).trans_row
      (fun h ↦ hR₂_ra (Sum.inl.inj h).symm)
      (fun h ↦ hR₂_rb (Sum.inl.inj h))
      (fun h ↦ hr_ne (Sum.inl.inj h)) hvalm⟩

/-- Number of single-column coset-stepping swaps required in `ZMod m` (`m` prime) to step from row
coset `i_a` to row coset `i_b` (`i_a ≠ i_b`) using symbol-coset increment `k_b - k_a` (`k_a ≠ k_b`).
-/
@[expose]
def cosetStepCount {m : ℕ} (i_a i_b k_a k_b : ZMod m) : ℕ :=
  ((i_b - i_a) * (k_b - k_a)⁻¹).val

/-- Intermediate row at step `k` of `cosetStepChain`. -/
@[expose]
def cosetStepRow {G : Type*} [AddCommGroup G] (r_a a b : G) (k : ℕ) : G :=
  r_a + k • (b - a)

/-- Definitional unfolding of `LatinSquare.cosetStepRow`. -/
lemma cosetStepRow_def {G : Type*} [AddCommGroup G] (r_a a b : G) (k : ℕ) :
    cosetStepRow r_a a b k = r_a + k • (b - a) := rfl

/-- Initial row `cosetStepRow r_a a b 0 = r_a`. -/
@[simp]
lemma cosetStepRow_zero {G : Type*} [AddCommGroup G] (r_a a b : G) :
    cosetStepRow r_a a b 0 = r_a := by
  simp [cosetStepRow]

/-- Single-step row `cosetStepRow r_a a b 1 = r_a + (b - a)`. -/
@[simp]
lemma cosetStepRow_one {G : Type*} [AddCommGroup G] (r_a a b : G) :
    cosetStepRow r_a a b 1 = r_a + (b - a) := by
  simp [cosetStepRow]

/-- When `m` is prime, `i_a ≠ i_b`, and `k_a ≠ k_b`, `1 ≤ cosetStepCount i_a i_b k_a k_b`. -/
theorem cosetStepCount_pos {m : ℕ} (hm : Nat.Prime m) {i_a i_b k_a k_b : ZMod m}
    (hi : i_a ≠ i_b) (hk : k_a ≠ k_b) :
    0 < cosetStepCount i_a i_b k_a k_b := by
  have : Fact (Nat.Prime m) := ⟨hm⟩
  have hne : (i_b - i_a) * (k_b - k_a)⁻¹ ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hi.symm) (inv_ne_zero (sub_ne_zero.mpr hk.symm))
  exact Nat.pos_of_ne_zero fun h0 ↦ hne ((ZMod.val_eq_zero _).mp h0)

/-- When `m` is prime, `cosetStepCount i_a i_b k_a k_b < m`. -/
theorem cosetStepCount_lt {m : ℕ} (hm : Nat.Prime m) (i_a i_b k_a k_b : ZMod m) :
    cosetStepCount i_a i_b k_a k_b < m := by
  have : NeZero m := ⟨hm.ne_zero⟩
  exact ZMod.val_lt _

private lemma prod_fst_nsmul {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (k : ℕ) (p : A × B) : (k • p).1 = k • p.1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, Prod.fst_add, ih]

/-- After `cosetStepCount r_a.1 r_b.1 a.1 b.1` steps, `cosetStepRow` lands in the target row coset
`r_b.1`. -/
theorem cosetStepRow_fst_target {m D : ℕ} (hm : Nat.Prime m)
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)} (hs_fst : a.1 ≠ b.1) :
    (cosetStepRow r_a a b (cosetStepCount r_a.1 r_b.1 a.1 b.1)).1 = r_b.1 := by
  have : Fact (Nat.Prime m) := ⟨hm⟩
  have hδ : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hs_fst.symm
  simp only [cosetStepRow, Prod.fst_add, prod_fst_nsmul, Prod.fst_sub, nsmul_eq_mul,
    cosetStepCount, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hδ, add_sub_cancel]

/-- **Gadget 4 (Cross-Coset Stepping Chain)**: for a prime `m` on `G = ZMod m × (Fin D → ZMod 2)`,
when `r_a.1 ≠ r_b.1` and `a.1 ≠ b.1`, `s = cosetStepCount r_a.1 r_b.1 a.1 b.1 < m` single-column
swaps along `cosetStepRow r_a a b k` realize `ValidColSwapList` from `r_a` to
`cosetStepRow r_a a b s` (which lies in row coset `r_b.1`). -/
theorem exists_cosetStepChain_colSwap {m D t : ℕ} [NeZero m] (hm : Nat.Prime m)
    {M : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {allowed : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)}
    (hr_fst : r_a.1 ≠ r_b.1) (hs_fst : a.1 ≠ b.1)
    (hc_steps : ∀ k : ℕ, k < cosetStepCount r_a.1 r_b.1 a.1 b.1 →
      IsCleanAddCell M allowed (cosetStepRow r_a a b k) (a - cosetStepRow r_a a b k) ∧
      IsCleanAddCell M allowed (cosetStepRow r_a a b (k + 1)) (a - cosetStepRow r_a a b k) ∧
      Sum.inl b ∉ A (Sum.inl (cosetStepRow r_a a b k)) (Sum.inl (a - cosetStepRow r_a a b k)) ∧
      Sum.inl a ∉ A (Sum.inl (cosetStepRow r_a a b (k + 1)))
        (Sum.inl (a - cosetStepRow r_a a b k))) :
    ∃ sw, sw.length ≤ m ∧
      ValidColSwapList M A allowed (Sum.inl r_a)
        (Sum.inl (cosetStepRow r_a a b (cosetStepCount r_a.1 r_b.1 a.1 b.1)))
        (Sum.inl a) (Sum.inl b) sw := by
  have : Fact (Nat.Prime m) := ⟨hm⟩
  let s := cosetStepCount r_a.1 r_b.1 a.1 b.1
  have hs_pos : 0 < s := cosetStepCount_pos hm hr_fst hs_fst
  have hs_lt : s < m := cosetStepCount_lt hm r_a.1 r_b.1 a.1 b.1
  have hδ : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hs_fst.symm
  have hinj_row : ∀ {k₁ k₂ : ℕ}, k₁ < m → k₂ < m →
      cosetStepRow r_a a b k₁ = cosetStepRow r_a a b k₂ → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ heq
    have hfst : r_a.1 + (k₁ : ZMod m) * (b.1 - a.1) =
        r_a.1 + (k₂ : ZMod m) * (b.1 - a.1) := by
      simpa only [cosetStepRow, Prod.fst_add, prod_fst_nsmul, Prod.fst_sub, nsmul_eq_mul] using
        congrArg Prod.fst heq
    have hnat : (k₁ : ZMod m) = (k₂ : ZMod m) := mul_right_cancel₀ hδ (add_left_cancel hfst)
    have hv := congrArg ZMod.val hnat
    simpa only [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] using hv
  have hinj_col : ∀ {k₁ k₂ : ℕ}, k₁ < m → k₂ < m →
      a - cosetStepRow r_a a b k₁ = a - cosetStepRow r_a a b k₂ → k₁ = k₂ := fun hk₁ hk₂ heq ↦
    hinj_row hk₁ hk₂ (sub_right_injective heq)
  let stepPair (j : ℕ) : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)) :=
    {(Sum.inl (cosetStepRow r_a a b j), Sum.inl (a - cosetStepRow r_a a b j)),
     (Sum.inl (cosetStepRow r_a a b (j + 1)), Sum.inl (a - cosetStepRow r_a a b j))}
  let remStep (k : ℕ) := ((Finset.range s).filter (fun j ↦ k ≤ j)).biUnion stepPair
  have hcol_step : ∀ j : ℕ, b - cosetStepRow r_a a b (j + 1) = a - cosetStepRow r_a a b j := by
    intro j
    dsimp only [cosetStepRow]
    rw [succ_nsmul]
    abel
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ s →
      ∃ swk, swk.length = k ∧
        ValidColSwapList M A (allowed \ remStep k)
          (Sum.inl r_a) (Sum.inl (cosetStepRow r_a a b k)) (Sum.inl a) (Sum.inl b) swk := by
    intro k hk1 hks
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨hc0, hc1, hav0, hav1⟩ := hc_steps 0 hs_pos
        have hr01 : r_a ≠ cosetStepRow r_a a b 1 := fun h ↦ by
          have := @hinj_row 0 1 hm.pos (by omega) (by simpa [cosetStepRow] using h)
          omega
        have hnot0 : (Sum.inl r_a, Sum.inl (a - r_a)) ∉ remStep 1 := by
          intro hmr
          rcases Finset.mem_biUnion.mp hmr with ⟨j, hj, hjmem⟩
          have hj_lt : j < s := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          have hj_ge : 1 ≤ j := (Finset.mem_filter.mp hj).2
          have hceq : a - cosetStepRow r_a a b 0 = a - cosetStepRow r_a a b j := by
            simp only [stepPair, Finset.mem_insert, Finset.mem_singleton] at hjmem
            rcases hjmem with h | h <;> simpa [cosetStepRow] using Sum.inl.inj (Prod.mk.inj h).2
          have := hinj_col hm.pos (by omega) hceq
          omega
        have hnot1 : (Sum.inl (cosetStepRow r_a a b 1), Sum.inl (a - r_a)) ∉ remStep 1 := by
          intro hmr
          rcases Finset.mem_biUnion.mp hmr with ⟨j, hj, hjmem⟩
          have hj_lt : j < s := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          have hj_ge : 1 ≤ j := (Finset.mem_filter.mp hj).2
          have hceq : a - cosetStepRow r_a a b 0 = a - cosetStepRow r_a a b j := by
            simp only [stepPair, Finset.mem_insert, Finset.mem_singleton] at hjmem
            rcases hjmem with h | h <;> simpa [cosetStepRow] using Sum.inl.inj (Prod.mk.inj h).2
          have := hinj_col hm.pos (by omega) hceq
          omega
        obtain ⟨sw1, hlen1, hval1⟩ := exists_singleStep_colSwap hr01
          (by simpa [cosetStepRow] using hcol_step 0)
          ⟨Finset.mem_sdiff.mpr ⟨by simpa [cosetStepRow] using hc0.1, hnot0⟩,
           by simpa [cosetStepRow] using hc0.2⟩
          ⟨Finset.mem_sdiff.mpr ⟨by simpa [cosetStepRow] using hc1.1, hnot1⟩,
           by simpa [cosetStepRow] using hc1.2⟩
          (by simpa [cosetStepRow] using hav0) (by simpa [cosetStepRow] using hav1)
        have hne_nil : sw1 ≠ [] := by
          intro hnil
          subst hnil
          have heq := hval1.2.2.2.1
          dsimp only [applyColSwaps] at heq
          have : ({Sum.inl a} : Multiset _) = {Sum.inl b} := add_left_cancel heq
          exact hs_fst (congrArg Prod.fst (Sum.inl.inj (Multiset.singleton_inj.mp this)))
        have hlen_eq : sw1.length = 1 := by
          have : 0 < sw1.length := List.length_pos_of_ne_nil hne_nil
          omega
        exact ⟨sw1, hlen_eq, hval1⟩
      · obtain ⟨swk, hlenk, hvalk⟩ := ih (by omega) (by omega)
        have hk_lt_s : k < s := by omega
        obtain ⟨hck0, hck1, havk0, havk1⟩ := hc_steps k hk_lt_s
        have hrem0 : (Sum.inl (cosetStepRow r_a a b k), Sum.inl (a - cosetStepRow r_a a b k)) ∈
            remStep k :=
          Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt_s, le_rfl⟩, by simp [stepPair]⟩
        have hrem1 :
            (Sum.inl (cosetStepRow r_a a b (k + 1)), Sum.inl (a - cosetStepRow r_a a b k)) ∈
              remStep k :=
          Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt_s, le_rfl⟩, by simp [stepPair]⟩
        have hnot_swk0 :
            (Sum.inl (cosetStepRow r_a a b k), Sum.inl (a - cosetStepRow r_a a b k)) ∉
              colSwapCells swk :=
          fun hm_sw ↦ (Finset.mem_sdiff.mp (hvalk.1 hm_sw)).2 hrem0
        have hnot_swk1 :
            (Sum.inl (cosetStepRow r_a a b (k + 1)), Sum.inl (a - cosetStepRow r_a a b k)) ∉
              colSwapCells swk :=
          fun hm_sw ↦ (Finset.mem_sdiff.mp (hvalk.1 hm_sw)).2 hrem1
        have hnot_rem0 :
            (Sum.inl (cosetStepRow r_a a b k), Sum.inl (a - cosetStepRow r_a a b k)) ∉
              remStep (k + 1) := by
          intro hmr
          rcases Finset.mem_biUnion.mp hmr with ⟨j, hj, hjmem⟩
          have hj_lt : j < s := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          have hj_ge : k + 1 ≤ j := (Finset.mem_filter.mp hj).2
          have hceq : a - cosetStepRow r_a a b k = a - cosetStepRow r_a a b j := by
            simp only [stepPair, Finset.mem_insert, Finset.mem_singleton] at hjmem
            rcases hjmem with h | h <;> exact Sum.inl.inj (Prod.mk.inj h).2
          have := hinj_col (by omega) (by omega) hceq
          omega
        have hnot_rem1 :
            (Sum.inl (cosetStepRow r_a a b (k + 1)), Sum.inl (a - cosetStepRow r_a a b k)) ∉
              remStep (k + 1) := by
          intro hmr
          rcases Finset.mem_biUnion.mp hmr with ⟨j, hj, hjmem⟩
          have hj_lt : j < s := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          have hj_ge : k + 1 ≤ j := (Finset.mem_filter.mp hj).2
          have hceq : a - cosetStepRow r_a a b k = a - cosetStepRow r_a a b j := by
            simp only [stepPair, Finset.mem_insert, Finset.mem_singleton] at hjmem
            rcases hjmem with h | h <;> exact Sum.inl.inj (Prod.mk.inj h).2
          have := hinj_col (by omega) (by omega) hceq
          omega
        have hsub_rem : allowed \ remStep k ⊆ allowed \ remStep (k + 1) := by
          refine Finset.sdiff_subset_sdiff Finset.Subset.rfl fun rc hrc ↦ ?_
          rcases Finset.mem_biUnion.mp hrc with ⟨j, hj, hjmem⟩
          obtain ⟨hjr, hjge⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_filter.mpr ⟨hjr, by omega⟩, hjmem⟩
        have hr_ak : r_a ≠ cosetStepRow r_a a b k := fun h ↦ by
          have := @hinj_row 0 k hm.pos (by omega) (by simpa [cosetStepRow] using h)
          omega
        have hr_kk1 : cosetStepRow r_a a b k ≠ cosetStepRow r_a a b (k + 1) := fun h ↦ by
          have := @hinj_row k (k + 1) (by omega) (by omega) h
          omega
        have hr_ak1 : r_a ≠ cosetStepRow r_a a b (k + 1) := fun h ↦ by
          have := @hinj_row 0 (k + 1) hm.pos (by omega) (by simpa [cosetStepRow] using h)
          omega
        obtain ⟨sw_step, hlen_step, hval_step⟩ := exists_singleStep_colSwap hr_kk1 (hcol_step k)
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hck0.1, hnot_rem0⟩, hnot_swk0⟩,
           (applyColSwaps_eq_of_notMem M swk hnot_swk0).trans hck0.2⟩
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hck1.1, hnot_rem1⟩, hnot_swk1⟩,
           (applyColSwaps_eq_of_notMem M swk hnot_swk1).trans hck1.2⟩
          havk0 havk1
        have hne_nil : sw_step ≠ [] := by
          intro hnil
          subst hnil
          have heq := hval_step.2.2.2.1
          dsimp only [applyColSwaps] at heq
          have : ({Sum.inl a} : Multiset _) = {Sum.inl b} := add_left_cancel heq
          exact hs_fst (congrArg Prod.fst (Sum.inl.inj (Multiset.singleton_inj.mp this)))
        have hlen_step_eq : sw_step.length = 1 := by
          have : 0 < sw_step.length := List.length_pos_of_ne_nil hne_nil
          omega
        exact ⟨swk ++ sw_step, by rw [List.length_append, hlenk, hlen_step_eq],
          (hvalk.mono hsub_rem).trans_row
            (fun h ↦ hr_ak (Sum.inl.inj h))
            (fun h ↦ hr_kk1 (Sum.inl.inj h))
            (fun h ↦ hr_ak1 (Sum.inl.inj h))
            hval_step⟩
  obtain ⟨sws, hlens, hvals⟩ := hind s (by omega) le_rfl
  exact ⟨sws, by omega, hvals.mono Finset.sdiff_subset⟩

end GroupRowGadgets

end LatinSquare
