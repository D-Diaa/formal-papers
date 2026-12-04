module

public import PaperLib.Optimization.Combinatorial.BinPacking.Multiplicity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Sort

/-!
# First-Fit, First-Fit Decreasing, and Multi-Type FFD Approximation

Reusable discrete optimization infrastructure for sequential greedy bin-packing heuristics
on top of `PaperLib.Optimization.Combinatorial.BinPacking.Multiplicity`:

1. **First-Fit (`firstFitInsert`, `firstFit`) and First-Fit Decreasing (`firstFitDecreasing`)**:
   sequential left-to-right insertion into the first bin with sufficient residual capacity, exact
   feasibility (`IsListBinPacking`) whenever `∀ x ∈ items, x ≤ L`, and nonincreasing merge-sort
   preprocessing.
2. **Pairwise overflow invariant and multiplicative `2`-approximation**: in
   `bins = firstFit L items` (and `firstFitDecreasing L items`), every pair of distinct bins
   satisfies `L < bins[i].sum + bins[j].sum` for `i < j < bins.length`. When `2 ≤ bins.length`,
   summing over distinct bin pairs yields `bins.length * (L + 1) ≤ 2 * items.sum` and
   `L * bins.length < 2 * items.sum`, implying `(firstFit L items).length + 1 ≤
   2 * minListBins L items` for every nonempty feasible list and
   `(firstFit L items).length ≤ 2 * minListBins L items` in general (and identically for
   `firstFitDecreasing`).
3. **Concrete FFD strict improvement witness**: for `L = 6` and `items = [3, 4, 2, 3]`,
   `(firstFitDecreasing 6 [3, 4, 2, 3]).length = 2 < 3 = (firstFit 6 [3, 4, 2, 3]).length`,
   attaining `minListBins 6 [3, 4, 2, 3] = 2`.
4. **Typed First-Fit and multi-type FFD decoder (`typedFirstFit`, `multiFirstFitDecreasing`)**:
   weight-guided First-Fit on typed items commuting with `List.map`, lifted to multi-type demands
   `(ℓ, q)` over any `[Fintype M]`, with empty-output characterization, sorted expansion, exact
   `IsMultiBinPacking` feasibility, pairwise `> L` bin-load invariant, and `2 * minMultiBins`
   approximation bounds.

All declarations are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Optimization.firstFitInsert`, `PaperLib.Optimization.firstFit`,
  `PaperLib.Optimization.firstFitDecreasing`: scalar First-Fit insertion, First-Fit, and
  First-Fit Decreasing.
- `PaperLib.Optimization.typedFirstFitInsert`, `PaperLib.Optimization.typedFirstFit`,
  `PaperLib.Optimization.multiFirstFitDecreasing`: weight-guided typed First-Fit and multi-type
  FFD decoder.

## Main results

- **Scalar First-Fit and FFD**: `PaperLib.Optimization.firstFitInsert_nil`,
  `PaperLib.Optimization.firstFitInsert_cons`,
  `PaperLib.Optimization.IsListBinPacking.firstFitInsert`,
  `PaperLib.Optimization.firstFit_def`, `PaperLib.Optimization.firstFit_nil`,
  `PaperLib.Optimization.firstFit_eq_nil_iff`,
  `PaperLib.Optimization.isListBinPacking_firstFit`,
  `PaperLib.Optimization.firstFitDecreasing_def`,
  `PaperLib.Optimization.firstFitDecreasing_nil`,
  `PaperLib.Optimization.firstFitDecreasing_eq_nil_iff`,
  `PaperLib.Optimization.isListBinPacking_firstFitDecreasing`.
- **Pairwise `> L` invariant, volume bounds, and `2`-approximation**:
  `PaperLib.Optimization.pairwise_lt_sum_add_sum_firstFit`,
  `PaperLib.Optimization.lt_sum_add_sum_firstFit_of_lt`,
  `PaperLib.Optimization.pairwise_lt_sum_add_sum_firstFitDecreasing`,
  `PaperLib.Optimization.lt_sum_add_sum_firstFitDecreasing_of_lt`,
  `PaperLib.Optimization.length_firstFit_mul_add_one_le_two_mul_sum`,
  `PaperLib.Optimization.mul_length_firstFit_lt_two_mul_sum`,
  `PaperLib.Optimization.length_firstFitDecreasing_mul_add_one_le_two_mul_sum`,
  `PaperLib.Optimization.mul_length_firstFitDecreasing_lt_two_mul_sum`,
  `PaperLib.Optimization.length_firstFit_add_one_le_two_mul_minListBins`,
  `PaperLib.Optimization.length_firstFit_le_two_mul_minListBins`,
  `PaperLib.Optimization.length_firstFitDecreasing_add_one_le_two_mul_minListBins`,
  `PaperLib.Optimization.length_firstFitDecreasing_le_two_mul_minListBins`,
  `PaperLib.Optimization.firstFitDecreasing_six_three_four_two_three_lt_firstFit`.
- **Typed First-Fit and multi-type FFD decoder**:
  `PaperLib.Optimization.typedFirstFit_def`,
  `PaperLib.Optimization.map_map_typedFirstFitInsert`,
  `PaperLib.Optimization.map_map_typedFirstFit`,
  `PaperLib.Optimization.multiFirstFitDecreasing_def`,
  `PaperLib.Optimization.multiFirstFitDecreasing_eq_nil_iff`,
  `PaperLib.Optimization.pairwise_ge_expandedLengths`,
  `PaperLib.Optimization.isMultiBinPacking_multiFirstFitDecreasing`,
  `PaperLib.Optimization.pairwise_lt_multiBinLoad_add_multiFirstFitDecreasing`,
  `PaperLib.Optimization.lt_multiBinLoad_add_multiFirstFitDecreasing_of_lt`,
  `PaperLib.Optimization.length_multiFirstFitDecreasing_mul_add_one_le_two_mul_totalLoad`,
  `PaperLib.Optimization.mul_length_multiFirstFitDecreasing_lt_two_mul_totalLoad`,
  `PaperLib.Optimization.length_multiFirstFitDecreasing_le_two_mul_length`,
  `PaperLib.Optimization.length_multiFirstFitDecreasing_add_one_le_two_mul_length`,
  `PaperLib.Optimization.length_multiFirstFitDecreasing_le_two_mul_minMultiBins`,
  `PaperLib.Optimization.length_multiFirstFitDecreasing_add_one_le_two_mul_minMultiBins`.

## References

- D. S. Johnson, A. Demers, J. D. Ullman, M. R. Garey, and R. L. Graham,
  "Worst-case performance bounds for simple one-dimensional packing algorithms",
  *SIAM J. Comput.* (1974), `doi:10.1137/0203025`.
- M. R. Garey, R. L. Graham, and D. S. Johnson,
  "Resource constrained scheduling as generalized bin packing",
  *J. Combinatorial Theory Ser. A* (1976), `doi:10.1016/0097-3165(76)90001-7`.
- W. Fernandez de la Vega and G. S. Lueker,
  "Bin packing can be solved within $1 + \varepsilon$ in linear time",
  *Combinatorica* (1981), `doi:10.1007/bf02579456`.
-/

public section

namespace PaperLib.Optimization

/-! ### 1. First-Fit insertion, First-Fit, and First-Fit Decreasing -/

section FirstFitFeasibility

/-- `firstFitInsert L x bins` appends item `x` to the first bin `b ∈ bins` satisfying
`b.sum + x ≤ L`, or opens a new singleton bin `[x]` at the end of `bins` if none fits. -/
@[expose]
def firstFitInsert (L : ℕ) (x : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[x]]
  | b :: bs =>
    if b.sum + x ≤ L then (b ++ [x]) :: bs
    else b :: firstFitInsert L x bs

/-- Inserting `x` into the empty bin list `[]` opens a single bin `[[x]]`. -/
@[simp, grind =]
theorem firstFitInsert_nil (L x : ℕ) :
    firstFitInsert L x [] = [[x]] :=
  rfl

/-- Unfolding lemma for `firstFitInsert L x (b :: bs)` at a nonempty bin list head `b`. -/
@[simp, grind =]
theorem firstFitInsert_cons (L x : ℕ) (b : List ℕ) (bs : List (List ℕ)) :
    firstFitInsert L x (b :: bs) =
      if b.sum + x ≤ L then (b ++ [x]) :: bs
      else b :: firstFitInsert L x bs :=
  rfl

/-- When `b.sum + x ≤ L`, `firstFitInsert L x (b :: bs)` places `x` into the head bin `b`. -/
theorem firstFitInsert_cons_of_le {L x : ℕ} {b : List ℕ} {bs : List (List ℕ)}
    (h : b.sum + x ≤ L) :
    firstFitInsert L x (b :: bs) = (b ++ [x]) :: bs := by simp [h]

/-- When `L < b.sum + x`, `firstFitInsert L x (b :: bs)` skips `b` and recurses on `bs`. -/
theorem firstFitInsert_cons_of_lt {L x : ℕ} {b : List ℕ} {bs : List (List ℕ)}
    (h : L < b.sum + x) :
    firstFitInsert L x (b :: bs) = b :: firstFitInsert L x bs := by
  simp [Nat.not_le.mpr h]

/-- `firstFitInsert` always returns a nonempty bin list. -/
theorem firstFitInsert_ne_nil (L x : ℕ) (bins : List (List ℕ)) :
    firstFitInsert L x bins ≠ [] := by
  cases bins with
  | nil => simp
  | cons b bs => by_cases h : b.sum + x ≤ L <;> simp [h]

/-- `firstFitInsert` never decreases the number of bins. -/
theorem length_le_length_firstFitInsert (L x : ℕ) (bins : List (List ℕ)) :
    bins.length ≤ (firstFitInsert L x bins).length := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    by_cases h : b.sum + x ≤ L
    · simp [h]
    · simp only [firstFitInsert_cons, h, ↓reduceIte, List.length_cons]; omega

/-- `firstFitInsert` opens at most one new bin. -/
theorem length_firstFitInsert_le (L x : ℕ) (bins : List (List ℕ)) :
    (firstFitInsert L x bins).length ≤ bins.length + 1 := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    by_cases h : b.sum + x ≤ L
    · simp [h]
    · simp only [firstFitInsert_cons, h, ↓reduceIte, List.length_cons]; omega

private lemma ne_nil_of_mem_firstFitInsert {L x : ℕ} {bins : List (List ℕ)}
    (h : ∀ b ∈ bins, b ≠ []) :
    ∀ b ∈ firstFitInsert L x bins, b ≠ [] := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    intro b' hb'
    by_cases hfit : b.sum + x ≤ L <;>
      simp only [firstFitInsert_cons, hfit, ↓reduceIte, List.mem_cons] at hb'
    · rcases hb' with rfl | hb'
      · simp
      · exact h b' (List.mem_cons_of_mem b hb')
    · rcases hb' with rfl | hb'
      · exact h b' List.mem_cons_self
      · exact ih (fun b₂ hb₂ ↦ h b₂ (List.mem_cons_of_mem b hb₂)) b' hb'

private lemma sum_le_of_mem_firstFitInsert {L x : ℕ} {bins : List (List ℕ)}
    (hx : x ≤ L) (h : ∀ b ∈ bins, b.sum ≤ L) :
    ∀ b ∈ firstFitInsert L x bins, b.sum ≤ L := by
  induction bins with
  | nil =>
    rintro b hb
    simpa [List.eq_of_mem_singleton hb] using hx
  | cons b bs ih =>
    intro b' hb'
    by_cases hfit : b.sum + x ≤ L <;>
      simp only [firstFitInsert_cons, hfit, ↓reduceIte, List.mem_cons] at hb'
    · rcases hb' with rfl | hb'
      · simpa using hfit
      · exact h b' (List.mem_cons_of_mem b hb')
    · rcases hb' with rfl | hb'
      · exact h b' List.mem_cons_self
      · exact ih (fun b₂ hb₂ ↦ h b₂ (List.mem_cons_of_mem b hb₂)) b' hb'

/-- Flattening `firstFitInsert L x bins` yields a permutation of `bins.flatten ++ [x]`. -/
theorem perm_flatten_firstFitInsert (L x : ℕ) (bins : List (List ℕ)) :
    (firstFitInsert L x bins).flatten.Perm (bins.flatten ++ [x]) := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    by_cases hfit : b.sum + x ≤ L
    · simp only [firstFitInsert_cons, hfit, ↓reduceIte, List.flatten_cons, List.append_assoc]
      exact List.perm_append_comm.append_left b
    · simp only [firstFitInsert_cons, hfit, ↓reduceIte, List.flatten_cons, List.append_assoc]
      exact ih.append_left b

/-- Inserting an item `x ≤ L` via `firstFitInsert` extends any valid packing of `items` to a valid
packing of `items ++ [x]`. -/
theorem IsListBinPacking.firstFitInsert {L x : ℕ} {items : List ℕ} {bins : List (List ℕ)}
    (hx : x ≤ L) (h : IsListBinPacking L items bins) :
    IsListBinPacking L (items ++ [x]) (firstFitInsert L x bins) := by
  rw [isListBinPacking_iff]
  refine ⟨ne_nil_of_mem_firstFitInsert (fun _ hb ↦ h.ne_nil hb),
    sum_le_of_mem_firstFitInsert hx (fun _ hb ↦ h.sum_le hb), ?_⟩
  exact (perm_flatten_firstFitInsert L x bins).trans (h.perm_flatten.append_right [x])

/-- `firstFit L items` packs `items` sequentially from left to right starting from `[]` using
`firstFitInsert L`. -/
@[expose]
def firstFit (L : ℕ) (items : List ℕ) : List (List ℕ) :=
  items.foldl (fun bins x ↦ firstFitInsert L x bins) []

/-- Definitional unfolding of `firstFit L items` as a left fold of `firstFitInsert L`. -/
theorem firstFit_def (L : ℕ) (items : List ℕ) :
    firstFit L items = items.foldl (fun bins x ↦ firstFitInsert L x bins) [] := rfl

/-- `firstFit` maps the empty item list `[]` to the empty bin list `[]`. -/
@[simp, grind =]
theorem firstFit_nil (L : ℕ) : firstFit L [] = [] := rfl

/-- `firstFit` packs a singleton item list `[x]` into a single singleton bin `[[x]]`. -/
@[simp]
theorem firstFit_singleton (L x : ℕ) : firstFit L [x] = [[x]] := rfl

/-- Appending a single item `x` at the end of `items` performs one `firstFitInsert L x` step. -/
theorem firstFit_append_singleton (L : ℕ) (items : List ℕ) (x : ℕ) :
    firstFit L (items ++ [x]) = firstFitInsert L x (firstFit L items) := by simp [firstFit]

private lemma foldl_firstFitInsert_ne_nil {L : ℕ} {acc : List (List ℕ)} {items : List ℕ}
    (hacc : acc ≠ []) :
    items.foldl (fun bins x ↦ firstFitInsert L x bins) acc ≠ [] := by
  induction items generalizing acc with
  | nil => exact hacc
  | cons x _ ih => exact ih (firstFitInsert_ne_nil L x acc)

private lemma ne_nil_of_mem_foldl_firstFitInsert {L : ℕ} {acc : List (List ℕ)} {items : List ℕ}
    (hacc : ∀ b ∈ acc, b ≠ []) :
    ∀ b ∈ items.foldl (fun bins x ↦ firstFitInsert L x bins) acc, b ≠ [] := by
  induction items generalizing acc with
  | nil => exact hacc
  | cons _ _ ih => exact ih (ne_nil_of_mem_firstFitInsert hacc)

private lemma sum_le_of_mem_foldl_firstFitInsert {L : ℕ} {acc : List (List ℕ)} {items : List ℕ}
    (hacc : ∀ b ∈ acc, b.sum ≤ L) (hitems : ∀ x ∈ items, x ≤ L) :
    ∀ b ∈ items.foldl (fun bins x ↦ firstFitInsert L x bins) acc, b.sum ≤ L := by
  induction items generalizing acc with
  | nil => exact hacc
  | cons x _ ih =>
    exact ih (sum_le_of_mem_firstFitInsert (hitems x List.mem_cons_self) hacc)
      (fun y hy ↦ hitems y (List.mem_cons_of_mem x hy))

private lemma perm_flatten_foldl_firstFitInsert (L : ℕ) (acc : List (List ℕ)) (items : List ℕ) :
    (items.foldl (fun bins x ↦ firstFitInsert L x bins) acc).flatten.Perm
      (acc.flatten ++ items) := by
  induction items generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have h1 := ih (firstFitInsert L x acc)
    have h2 := (perm_flatten_firstFitInsert L x acc).append_right xs
    simpa [List.append_assoc] using h1.trans h2

/-- `firstFit L items = []` if and only if `items = []`. -/
@[simp]
theorem firstFit_eq_nil_iff {L : ℕ} {items : List ℕ} :
    firstFit L items = [] ↔ items = [] := by
  cases items with
  | nil => simp
  | cons x xs =>
    exact ⟨fun h ↦ absurd (by simpa [firstFit_def] using h)
      (foldl_firstFitInsert_ne_nil (firstFitInsert_ne_nil L x [])), fun h ↦ by simp at h⟩

/-- Every bin produced by `firstFit L items` is nonempty (unconditionally in `L` and `items`). -/
theorem ne_nil_of_mem_firstFit {L : ℕ} {items : List ℕ} {b : List ℕ}
    (hb : b ∈ firstFit L items) : b ≠ [] :=
  ne_nil_of_mem_foldl_firstFitInsert (by simp) b hb

/-- Flattening `firstFit L items` always yields a permutation of `items`. -/
theorem perm_flatten_firstFit (L : ℕ) (items : List ℕ) :
    (firstFit L items).flatten.Perm items := by
  rw [firstFit_def]
  simpa using perm_flatten_foldl_firstFitInsert L [] items

/-- The sum across all bins of `firstFit L items` equals `items.sum`. -/
theorem flatten_firstFit_sum (L : ℕ) (items : List ℕ) :
    (firstFit L items).flatten.sum = items.sum :=
  (perm_flatten_firstFit L items).sum_eq

/-- **Exact feasibility of First-Fit**: if every item satisfies `x ≤ L`, then `firstFit L items` is
a valid capacity-`L` bin packing of `items`. -/
theorem isListBinPacking_firstFit {L : ℕ} {items : List ℕ}
    (h : ∀ x ∈ items, x ≤ L) :
    IsListBinPacking L items (firstFit L items) := by
  rw [isListBinPacking_iff]
  exact ⟨fun _ hb ↦ ne_nil_of_mem_firstFit hb,
    sum_le_of_mem_foldl_firstFitInsert (by simp) h,
    perm_flatten_firstFit L items⟩

/-- `firstFitDecreasing L items` sorts `items` into nonincreasing order via `List.mergeSort (· ≥ ·)`
and applies `firstFit L`. -/
@[expose]
def firstFitDecreasing (L : ℕ) (items : List ℕ) : List (List ℕ) :=
  firstFit L (items.mergeSort (· ≥ ·))

/-- Definitional unfolding of `firstFitDecreasing L items` via nonincreasing merge sort. -/
theorem firstFitDecreasing_def (L : ℕ) (items : List ℕ) :
    firstFitDecreasing L items = firstFit L (items.mergeSort (· ≥ ·)) :=
  rfl

/-- `firstFitDecreasing` maps the empty item list `[]` to the empty bin list `[]`. -/
@[simp, grind =]
theorem firstFitDecreasing_nil (L : ℕ) :
    firstFitDecreasing L [] = [] := by
  simp [firstFitDecreasing]

/-- `firstFitDecreasing L items = []` if and only if `items = []`. -/
@[simp]
theorem firstFitDecreasing_eq_nil_iff {L : ℕ} {items : List ℕ} :
    firstFitDecreasing L items = [] ↔ items = [] := by
  rw [firstFitDecreasing_def, firstFit_eq_nil_iff]
  constructor
  · intro h
    have hp := List.mergeSort_perm items (· ≥ ·)
    rw [h] at hp
    exact hp.nil_eq.symm
  · rintro rfl
    simp

/-- Flattening `firstFitDecreasing L items` always yields a permutation of `items`. -/
theorem perm_flatten_firstFitDecreasing (L : ℕ) (items : List ℕ) :
    (firstFitDecreasing L items).flatten.Perm items :=
  (perm_flatten_firstFit L _).trans (List.mergeSort_perm items (· ≥ ·))

/-- The sum across all bins of `firstFitDecreasing L items` equals `items.sum`. -/
theorem flatten_firstFitDecreasing_sum (L : ℕ) (items : List ℕ) :
    (firstFitDecreasing L items).flatten.sum = items.sum :=
  (perm_flatten_firstFitDecreasing L items).sum_eq

/-- **Exact feasibility of First-Fit Decreasing**: if every item satisfies `x ≤ L`, then
`firstFitDecreasing L items` is a valid capacity-`L` bin packing of `items`. -/
theorem isListBinPacking_firstFitDecreasing {L : ℕ} {items : List ℕ}
    (h : ∀ x ∈ items, x ≤ L) :
    IsListBinPacking L items (firstFitDecreasing L items) := by
  have hsort : ∀ x ∈ items.mergeSort (· ≥ ·), x ≤ L := fun x hx ↦
    h x ((List.mergeSort_perm items (· ≥ ·)).mem_iff.mp hx)
  exact (isListBinPacking_firstFit hsort).perm_items (List.mergeSort_perm items (· ≥ ·))

end FirstFitFeasibility

/-! ### 2. Pairwise `> L` invariant, volume lower bounds, and `2 * OPT` approximation -/

section FirstFitApproximation

private lemma eq_singleton_or_exists_sum_le_of_mem_firstFitInsert {L x : ℕ}
    {bins : List (List ℕ)} {b' : List ℕ}
    (hb' : b' ∈ firstFitInsert L x bins) :
    b' = [x] ∨ ∃ b ∈ bins, b.sum ≤ b'.sum := by
  induction bins with
  | nil =>
    simp only [firstFitInsert_nil, List.mem_singleton] at hb'
    exact Or.inl hb'
  | cons b bs ih =>
    by_cases hfit : b.sum + x ≤ L
    · simp only [firstFitInsert_cons, hfit, ↓reduceIte, List.mem_cons] at hb'
      rcases hb' with rfl | hb'
      · exact Or.inr ⟨b, List.mem_cons_self, by simp⟩
      · exact Or.inr ⟨b', List.mem_cons_of_mem b hb', le_rfl⟩
    · simp only [firstFitInsert_cons, hfit, ↓reduceIte, List.mem_cons] at hb'
      rcases hb' with rfl | hb'
      · exact Or.inr ⟨b', List.mem_cons_self, le_rfl⟩
      · rcases ih hb' with rfl | ⟨b₂, hb₂, hle⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b₂, List.mem_cons_of_mem b hb₂, hle⟩

private lemma pairwise_lt_sum_add_sum_firstFitInsert {L x : ℕ} {bins : List (List ℕ)}
    (hp : bins.Pairwise (fun b₁ b₂ ↦ L < b₁.sum + b₂.sum)) :
    (firstFitInsert L x bins).Pairwise (fun b₁ b₂ ↦ L < b₁.sum + b₂.sum) := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    rcases List.pairwise_cons.mp hp with ⟨hb_bs, hp_bs⟩
    by_cases hfit : b.sum + x ≤ L
    · simp only [firstFitInsert_cons, hfit, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, hp_bs⟩
      intro b₂ hb₂
      have hlt := hb_bs b₂ hb₂
      simp only [List.sum_append, List.sum_singleton]
      omega
    · simp only [firstFitInsert_cons, hfit, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, ih hp_bs⟩
      intro b' hb'
      rcases eq_singleton_or_exists_sum_le_of_mem_firstFitInsert hb' with rfl | ⟨b₂, hb₂, hle⟩
      · simp only [List.sum_singleton]
        omega
      · have hlt := hb_bs b₂ hb₂
        omega

private lemma pairwise_lt_sum_add_sum_foldl {L : ℕ} {acc : List (List ℕ)} {items : List ℕ}
    (hacc : acc.Pairwise (fun b₁ b₂ ↦ L < b₁.sum + b₂.sum)) :
    (items.foldl (fun bins x ↦ firstFitInsert L x bins) acc).Pairwise
      (fun b₁ b₂ ↦ L < b₁.sum + b₂.sum) := by
  induction items generalizing acc with
  | nil => exact hacc
  | cons x _ ih =>
    exact ih (pairwise_lt_sum_add_sum_firstFitInsert hacc)

/-- **Pairwise overflow invariant of First-Fit**: every pair of distinct bins in `firstFit L items`
has combined sum strictly greater than `L`. -/
theorem pairwise_lt_sum_add_sum_firstFit (L : ℕ) (items : List ℕ) :
    (firstFit L items).Pairwise (fun b₁ b₂ ↦ L < b₁.sum + b₂.sum) :=
  pairwise_lt_sum_add_sum_foldl List.Pairwise.nil

/-- **Indexed pairwise overflow invariant of First-Fit**: for all indices `i < j` below
`(firstFit L items).length`, `L < (firstFit L items)[i].sum + (firstFit L items)[j].sum`. -/
theorem lt_sum_add_sum_firstFit_of_lt (L : ℕ) (items : List ℕ) {i j : ℕ}
    (hij : i < j) (hj : j < (firstFit L items).length) :
    L < ((firstFit L items)[i]'(lt_trans hij hj)).sum + (firstFit L items)[j].sum :=
  List.pairwise_iff_getElem.mp (pairwise_lt_sum_add_sum_firstFit L items) i j
    (lt_trans hij hj) hj hij

/-- **Pairwise overflow invariant of First-Fit Decreasing**: every pair of distinct bins in
`firstFitDecreasing L items` has combined sum strictly greater than `L`. -/
theorem pairwise_lt_sum_add_sum_firstFitDecreasing (L : ℕ) (items : List ℕ) :
    (firstFitDecreasing L items).Pairwise (fun b₁ b₂ ↦ L < b₁.sum + b₂.sum) :=
  pairwise_lt_sum_add_sum_firstFit L (items.mergeSort (· ≥ ·))

/-- **Indexed pairwise overflow invariant of First-Fit Decreasing**: for all indices `i < j` below
`(firstFitDecreasing L items).length`,
`L < (firstFitDecreasing L items)[i].sum + (firstFitDecreasing L items)[j].sum`. -/
theorem lt_sum_add_sum_firstFitDecreasing_of_lt (L : ℕ) (items : List ℕ) {i j : ℕ}
    (hij : i < j) (hj : j < (firstFitDecreasing L items).length) :
    L < ((firstFitDecreasing L items)[i]'(lt_trans hij hj)).sum +
      (firstFitDecreasing L items)[j].sum :=
  lt_sum_add_sum_firstFit_of_lt L (items.mergeSort (· ≥ ·)) hij hj

private lemma length_mul_le_sum_of_forall_le {c : ℕ} {l : List ℕ} (h : ∀ x ∈ l, c ≤ x) :
    l.length * c ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : c ≤ x := h x List.mem_cons_self
    have hxs : xs.length * c ≤ xs.sum := ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons, Nat.succ_mul, List.sum_cons]
    omega

private lemma length_mul_add_one_le_two_mul_sum_of_pairwise {L : ℕ} {l : List ℕ}
    (hl : 2 ≤ l.length) (hp : l.Pairwise (fun a b ↦ L < a + b)) :
    l.length * (L + 1) ≤ 2 * l.sum := by
  induction l with
  | nil => simp at hl
  | cons a t ih =>
    rcases List.pairwise_cons.mp hp with ⟨hat, hpt⟩
    by_cases ht2 : 2 ≤ t.length
    · by_cases ha_large : L + 1 ≤ 2 * a
      · have iht := ih ht2 hpt
        simp only [List.length_cons, Nat.succ_mul, List.sum_cons]
        omega
      · have h_ge : ∀ x ∈ t, L + 1 - a ≤ x := fun x hx ↦ by have := hat x hx; omega
        have htsum : t.length * (L + 1 - a) ≤ t.sum := length_mul_le_sum_of_forall_le h_ge
        set d := L + 1 - 2 * a
        have hd_mul : (t.length + 1) * d ≤ 2 * (t.length * d) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right d (by omega)
        have hrel : t.length * (L + 1 - a) = t.length * a + t.length * d := by
          rw [← Nat.mul_add]; congr 1; omega
        have hlen_lhs : (t.length + 1) * (L + 1) =
            2 * (t.length * a) + 2 * a + (t.length + 1) * d := by
          have hL1 : L + 1 = 2 * a + d := by omega
          have h2a : (t.length + 1) * (2 * a) = 2 * (t.length * a) + 2 * a := by
            rw [Nat.add_mul, one_mul, ← mul_assoc, mul_comm t.length 2, mul_assoc]
          rw [hL1, Nat.mul_add, h2a]
        simp only [List.length_cons, List.sum_cons]; omega
    · cases t with
      | nil => simp at hl
      | cons b rest =>
        cases rest with
        | nil =>
          have hab : L < a + b := hat b List.mem_cons_self
          simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]; omega
        | cons _ _ => simp only [List.length_cons] at ht2; omega

/-- When `firstFit L items` opens at least `2` bins, `(firstFit L items).length * (L + 1) ≤
2 * items.sum`. -/
theorem length_firstFit_mul_add_one_le_two_mul_sum {L : ℕ} {items : List ℕ}
    (h2 : 2 ≤ (firstFit L items).length) :
    (firstFit L items).length * (L + 1) ≤ 2 * items.sum := by
  rw [← flatten_firstFit_sum L items, List.sum_flatten]
  have hp_map : ((firstFit L items).map List.sum).Pairwise (fun a b ↦ L < a + b) :=
    List.pairwise_map.mpr (pairwise_lt_sum_add_sum_firstFit L items)
  simpa using length_mul_add_one_le_two_mul_sum_of_pairwise (by simpa using h2) hp_map

/-- When `firstFit L items` opens at least `2` bins, `L * (firstFit L items).length <
2 * items.sum`. -/
theorem mul_length_firstFit_lt_two_mul_sum {L : ℕ} {items : List ℕ}
    (h2 : 2 ≤ (firstFit L items).length) :
    L * (firstFit L items).length < 2 * items.sum := by
  have hle := length_firstFit_mul_add_one_le_two_mul_sum h2
  have hmul : L * (firstFit L items).length + (firstFit L items).length =
      (firstFit L items).length * (L + 1) := by
    rw [Nat.mul_succ, mul_comm]
  omega

/-- When `firstFitDecreasing L items` opens at least `2` bins,
`(firstFitDecreasing L items).length * (L + 1) ≤ 2 * items.sum`. -/
theorem length_firstFitDecreasing_mul_add_one_le_two_mul_sum {L : ℕ} {items : List ℕ}
    (h2 : 2 ≤ (firstFitDecreasing L items).length) :
    (firstFitDecreasing L items).length * (L + 1) ≤ 2 * items.sum := by
  have h := length_firstFit_mul_add_one_le_two_mul_sum (L := L)
    (items := items.mergeSort (· ≥ ·)) h2
  rwa [(List.mergeSort_perm items (· ≥ ·)).sum_eq] at h

/-- When `firstFitDecreasing L items` opens at least `2` bins,
`L * (firstFitDecreasing L items).length < 2 * items.sum`. -/
theorem mul_length_firstFitDecreasing_lt_two_mul_sum {L : ℕ} {items : List ℕ}
    (h2 : 2 ≤ (firstFitDecreasing L items).length) :
    L * (firstFitDecreasing L items).length < 2 * items.sum := by
  have h := mul_length_firstFit_lt_two_mul_sum (L := L)
    (items := items.mergeSort (· ≥ ·)) h2
  rwa [(List.mergeSort_perm items (· ≥ ·)).sum_eq] at h

/-- **Strict `2 * OPT` approximation of First-Fit on nonempty instances**: if `∀ x ∈ items, x ≤ L`
and `items ≠ []`, then `(firstFit L items).length + 1 ≤ 2 * minListBins L items`. -/
theorem length_firstFit_add_one_le_two_mul_minListBins {L : ℕ} {items : List ℕ}
    (h : ∀ x ∈ items, x ≤ L) (hne : items ≠ []) :
    (firstFit L items).length + 1 ≤ 2 * minListBins L items := by
  have hpos : 0 < minListBins L items := minListBins_pos_of_ne_nil h hne
  by_cases h2 : 2 ≤ (firstFit L items).length
  · have hlt : L * (firstFit L items).length < 2 * items.sum :=
      mul_length_firstFit_lt_two_mul_sum h2
    have hvol : items.sum ≤ minListBins L items * L := sum_le_minListBins_mul h
    have hmul_lt : L * (firstFit L items).length < L * (2 * minListBins L items) := by
      have h2vol : 2 * items.sum ≤ L * (2 * minListBins L items) := by
        calc
          2 * items.sum ≤ 2 * (minListBins L items * L) := Nat.mul_le_mul_left 2 hvol
          _ = L * (2 * minListBins L items) := by
            rw [← mul_assoc, mul_comm (2 * minListBins L items) L]
      exact lt_of_lt_of_le hlt h2vol
    have hk_lt : (firstFit L items).length < 2 * minListBins L items :=
      Nat.lt_of_mul_lt_mul_left hmul_lt
    omega
  · omega

/-- **`2 * OPT` approximation of First-Fit**: if `∀ x ∈ items, x ≤ L`, then
`(firstFit L items).length ≤ 2 * minListBins L items`. -/
theorem length_firstFit_le_two_mul_minListBins {L : ℕ} {items : List ℕ}
    (h : ∀ x ∈ items, x ≤ L) :
    (firstFit L items).length ≤ 2 * minListBins L items := by
  by_cases hne : items = []
  · subst hne
    simp
  · have := length_firstFit_add_one_le_two_mul_minListBins h hne
    omega

/-- **Strict `2 * OPT` approximation of First-Fit Decreasing on nonempty instances**: if
`∀ x ∈ items, x ≤ L` and `items ≠ []`, then
`(firstFitDecreasing L items).length + 1 ≤ 2 * minListBins L items`. -/
theorem length_firstFitDecreasing_add_one_le_two_mul_minListBins {L : ℕ} {items : List ℕ}
    (h : ∀ x ∈ items, x ≤ L) (hne : items ≠ []) :
    (firstFitDecreasing L items).length + 1 ≤ 2 * minListBins L items := by
  have hsort : ∀ x ∈ items.mergeSort (· ≥ ·), x ≤ L := fun x hx ↦
    h x ((List.mergeSort_perm items (· ≥ ·)).mem_iff.mp hx)
  have hsort_ne : items.mergeSort (· ≥ ·) ≠ [] := by
    intro hnil
    have hp := List.mergeSort_perm items (· ≥ ·)
    rw [hnil] at hp
    exact hne hp.nil_eq.symm
  have hff := length_firstFit_add_one_le_two_mul_minListBins hsort hsort_ne
  rwa [minListBins_perm (List.mergeSort_perm items (· ≥ ·))] at hff

/-- **`2 * OPT` approximation of First-Fit Decreasing**: if `∀ x ∈ items, x ≤ L`, then
`(firstFitDecreasing L items).length ≤ 2 * minListBins L items`. -/
theorem length_firstFitDecreasing_le_two_mul_minListBins {L : ℕ} {items : List ℕ}
    (h : ∀ x ∈ items, x ≤ L) :
    (firstFitDecreasing L items).length ≤ 2 * minListBins L items := by
  by_cases hne : items = []
  · subst hne
    simp
  · have := length_firstFitDecreasing_add_one_le_two_mul_minListBins h hne
    omega

/-- **Concrete benchmark witness (`L = 6`, `items = [3, 4, 2, 3]`)**: First-Fit opens `3` bins
(`[[3, 2], [4], [3]]`), whereas First-Fit Decreasing opens `2 = minListBins 6 [3, 4, 2, 3]` bins
(`[[4, 2], [3, 3]]`). -/
theorem firstFitDecreasing_six_three_four_two_three_lt_firstFit :
    (firstFitDecreasing 6 [3, 4, 2, 3]).length = 2 ∧
      (firstFit 6 [3, 4, 2, 3]).length = 3 ∧
      (firstFitDecreasing 6 [3, 4, 2, 3]).length < (firstFit 6 [3, 4, 2, 3]).length ∧
      minListBins 6 [3, 4, 2, 3] = 2 := by
  have hsort_eq : ([3, 4, 2, 3] : List ℕ).mergeSort (· ≥ ·) = [4, 3, 3, 2] := by
    have hp : (([3, 4, 2, 3] : List ℕ).mergeSort (· ≥ ·)).Perm [4, 3, 3, 2] :=
      (List.mergeSort_perm [3, 4, 2, 3] (· ≥ ·)).trans (by decide)
    have hs1 : (([3, 4, 2, 3] : List ℕ).mergeSort (· ≥ ·)).Pairwise (· ≥ ·) :=
      List.pairwise_mergeSort' (· ≥ ·) [3, 4, 2, 3]
    have hs2 : ([4, 3, 3, 2] : List ℕ).Pairwise (· ≥ ·) := by decide
    exact hp.eq_of_pairwise' hs1 hs2
  have hffd_len : (firstFitDecreasing 6 [3, 4, 2, 3]).length = 2 := by
    rw [firstFitDecreasing_def, hsort_eq]
    decide
  have hff_len : (firstFit 6 [3, 4, 2, 3]).length = 3 := by decide
  refine ⟨hffd_len, hff_len, by omega, ?_⟩
  have hfeas : ∀ x ∈ ([3, 4, 2, 3] : List ℕ), x ≤ 6 := by decide
  have hpack : IsListBinPacking 6 [3, 4, 2, 3] (firstFitDecreasing 6 [3, 4, 2, 3]) :=
    isListBinPacking_firstFitDecreasing hfeas
  have hle : minListBins 6 [3, 4, 2, 3] ≤ 2 := by
    have h1 := minListBins_le_length hpack
    omega
  have hge : 2 ≤ minListBins 6 [3, 4, 2, 3] := by
    have hceil := ceilDiv_le_minListBins hfeas (by decide : 0 < 6)
    have hc : (([3, 4, 2, 3] : List ℕ).sum + 6 - 1) / 6 = 2 := by decide
    omega
  omega

end FirstFitApproximation

/-! ### 3. Typed First-Fit and multi-type FFD decoder (`multiFirstFitDecreasing`) -/

section TypedFirstFit

/-- Weight-guided First-Fit single-item insertion for typed items `x : α` with size map
`w : α → ℕ`. -/
@[expose]
def typedFirstFitInsert {α : Type*} (L : ℕ) (w : α → ℕ) (x : α) : List (List α) → List (List α)
  | [] => [[x]]
  | b :: bs =>
    if (b.map w).sum + w x ≤ L then (b ++ [x]) :: bs
    else b :: typedFirstFitInsert L w x bs

/-- Inserting typed item `x` into the empty bin list `[]` opens a single bin `[[x]]`. -/
@[simp, grind =]
theorem typedFirstFitInsert_nil {α : Type*} (L : ℕ) (w : α → ℕ) (x : α) :
    typedFirstFitInsert L w x [] = [[x]] := rfl

/-- Unfolding lemma for `typedFirstFitInsert L w x (b :: bs)` at a nonempty bin list head `b`. -/
@[simp, grind =]
theorem typedFirstFitInsert_cons {α : Type*} (L : ℕ) (w : α → ℕ) (x : α)
    (b : List α) (bs : List (List α)) :
    typedFirstFitInsert L w x (b :: bs) =
      if (b.map w).sum + w x ≤ L then (b ++ [x]) :: bs
      else b :: typedFirstFitInsert L w x bs := rfl

/-- Weight-guided sequential First-Fit packing on typed items `items : List α`. -/
@[expose]
def typedFirstFit {α : Type*} (L : ℕ) (w : α → ℕ) (items : List α) : List (List α) :=
  items.foldl (fun bins x ↦ typedFirstFitInsert L w x bins) []

/-- Definitional unfolding of `typedFirstFit L w items` as a left fold of
`typedFirstFitInsert L w`. -/
theorem typedFirstFit_def {α : Type*} (L : ℕ) (w : α → ℕ) (items : List α) :
    typedFirstFit L w items = items.foldl (fun bins x ↦ typedFirstFitInsert L w x bins) [] := rfl

/-- `typedFirstFit` maps the empty typed item list `[]` to the empty bin list `[]`. -/
@[simp, grind =]
theorem typedFirstFit_nil {α : Type*} (L : ℕ) (w : α → ℕ) :
    typedFirstFit L w [] = [] := rfl

/-- Mapping `List.map w` across bins commutes identically with `typedFirstFitInsert` and scalar
`firstFitInsert`. -/
theorem map_map_typedFirstFitInsert {α : Type*} (L : ℕ) (w : α → ℕ) (x : α)
    (bins : List (List α)) :
    (typedFirstFitInsert L w x bins).map (List.map w) =
      firstFitInsert L (w x) (bins.map (List.map w)) := by
  induction bins with
  | nil => rfl
  | cons b bs ih =>
    simp only [typedFirstFitInsert, List.map_cons, firstFitInsert_cons]
    by_cases h : (b.map w).sum + w x ≤ L <;> simp [h, ih]

private lemma map_map_foldl_typedFirstFitInsert {α : Type*} (L : ℕ) (w : α → ℕ)
    (acc : List (List α)) (items : List α) :
    (items.foldl (fun bins x ↦ typedFirstFitInsert L w x bins) acc).map (List.map w) =
      (items.map w).foldl (fun bins y ↦ firstFitInsert L y bins) (acc.map (List.map w)) := by
  induction items generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, map_map_typedFirstFitInsert]

/-- Mapping `List.map w` across bins of `typedFirstFit L w items` coincides identically with scalar
`firstFit L (items.map w)`. -/
theorem map_map_typedFirstFit {α : Type*} (L : ℕ) (w : α → ℕ) (items : List α) :
    (typedFirstFit L w items).map (List.map w) = firstFit L (items.map w) :=
  map_map_foldl_typedFirstFitInsert L w [] items

private lemma ne_nil_of_mem_typedFirstFit {α : Type*} {L : ℕ} {w : α → ℕ} {items : List α} :
    ∀ b ∈ typedFirstFit L w items, b ≠ [] := by
  intro b hb
  have hmap : b.map w ∈ firstFit L (items.map w) := by
    rw [← map_map_typedFirstFit]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  have hne := ne_nil_of_mem_firstFit hmap
  rintro rfl
  exact hne rfl

private lemma perm_flatten_typedFirstFitInsert {α : Type*} (L : ℕ) (w : α → ℕ) (x : α)
    (bins : List (List α)) :
    (typedFirstFitInsert L w x bins).flatten.Perm (bins.flatten ++ [x]) := by
  induction bins with
  | nil => simp [typedFirstFitInsert]
  | cons b bs ih =>
    by_cases hfit : (b.map w).sum + w x ≤ L
    · simp only [typedFirstFitInsert, hfit, ↓reduceIte, List.flatten_cons, List.append_assoc]
      exact List.perm_append_comm.append_left b
    · simp only [typedFirstFitInsert, hfit, ↓reduceIte, List.flatten_cons, List.append_assoc]
      exact ih.append_left b

private lemma perm_flatten_typedFirstFit {α : Type*} (L : ℕ) (w : α → ℕ) (items : List α) :
    (typedFirstFit L w items).flatten.Perm items := by
  have haux : ∀ (acc : List (List α)),
      (items.foldl (fun bins x ↦ typedFirstFitInsert L w x bins) acc).flatten.Perm
        (acc.flatten ++ items) := by
    induction items with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simpa [List.append_assoc] using (ih (typedFirstFitInsert L w x acc)).trans
        ((perm_flatten_typedFirstFitInsert L w x acc).append_right xs)
  simpa [typedFirstFit] using haux []

private lemma count_flatMap_replicate {α : Type*} [DecidableEq α] (q : α → ℕ) (m₀ : α) :
    ∀ (l : List α), l.Nodup →
      (l.flatMap fun m ↦ List.replicate (q m) m).count m₀ = if m₀ ∈ l then q m₀ else 0 := by
  intro l hnd
  induction l with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not_mem, hnd_as⟩
    rw [List.flatMap_cons, List.count_append, ih hnd_as, List.count_replicate]
    by_cases hm₀ : m₀ = a
    · subst hm₀; simp [ha_not_mem]
    · have hne : a ≠ m₀ := fun h ↦ hm₀ h.symm
      simp [hm₀, hne]

private lemma sum_map_count_eq_flatten_count {α : Type*} [DecidableEq α] (m₀ : α) :
    ∀ (bins : List (List α)), (bins.map (fun tb ↦ tb.count m₀)).sum = bins.flatten.count m₀ := by
  intro bins
  induction bins with
  | nil => simp
  | cons tb tbs ih => rw [List.map_cons, List.sum_cons, List.flatten_cons, List.count_append, ih]

end TypedFirstFit

section MultiFirstFitDecreasing

variable {M : Type*} [Fintype M]

/-- Multi-type First-Fit Decreasing decoder: sorts item types `m : M` in nonincreasing order of
`ℓ m`, expands each type `m` with demand multiplicity `q m`, packs via `typedFirstFit L ℓ`, and
converts each typed bin into its multiplicity pattern `M → ℕ`. -/
@[expose]
noncomputable def multiFirstFitDecreasing (L : ℕ) (ℓ : M → ℕ) (q : M → ℕ) : List (M → ℕ) := by
  classical
  let sortedTypes := (Finset.univ (α := M)).toList.mergeSort (fun m₁ m₂ ↦ ℓ m₁ ≥ ℓ m₂)
  let expandedItems := sortedTypes.flatMap fun m ↦ List.replicate (q m) m
  exact (typedFirstFit L ℓ expandedItems).map fun tb m ↦ tb.count m

/-- Definitional unfolding of `multiFirstFitDecreasing L ℓ q`. -/
theorem multiFirstFitDecreasing_def (L : ℕ) (ℓ : M → ℕ) (q : M → ℕ) :
    multiFirstFitDecreasing L ℓ q = by
      classical
      let sortedTypes := (Finset.univ (α := M)).toList.mergeSort (fun m₁ m₂ ↦ ℓ m₁ ≥ ℓ m₂)
      let expandedItems := sortedTypes.flatMap fun m ↦ List.replicate (q m) m
      exact (typedFirstFit L ℓ expandedItems).map fun tb m ↦ tb.count m :=
  rfl

private noncomputable def ffdExpandedItems (ℓ q : M → ℕ) : List M :=
  ((Finset.univ (α := M)).toList.mergeSort (fun m₁ m₂ ↦ ℓ m₁ ≥ ℓ m₂)).flatMap
    fun m ↦ List.replicate (q m) m

private lemma ffdExpandedItems_eq_nil_iff {ℓ q : M → ℕ} :
    ffdExpandedItems ℓ q = [] ↔ ∀ m, q m = 0 := by
  unfold ffdExpandedItems
  rw [List.flatMap_eq_nil_iff]
  constructor
  · intro hall m
    have hmem_univ : m ∈ (Finset.univ (α := M)).toList :=
      Finset.mem_toList.mpr (Finset.mem_univ m)
    have hmem_sort : m ∈ (Finset.univ (α := M)).toList.mergeSort (fun m₁ m₂ ↦ ℓ m₁ ≥ ℓ m₂) :=
      (List.mergeSort_perm _ _).mem_iff.mpr hmem_univ
    simpa using hall m hmem_sort
  · intro hq m _
    simp [hq m]

private lemma multiBinLoad_count_eq_map_sum [DecidableEq M] (ℓ : M → ℕ) (tb : List M) :
    multiBinLoad ℓ (fun m ↦ tb.count m) = (tb.map ℓ).sum := by
  induction tb with
  | nil => simp [multiBinLoad_apply]
  | cons a as ih =>
    rw [multiBinLoad_apply]
    have hstep : ∀ m : M, ℓ m * (a :: as).count m =
        (if m = a then ℓ a else 0) + ℓ m * as.count m := fun m ↦ by
      rw [List.count_cons]
      by_cases hma : m = a
      · subst hma; simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_add, mul_one]; omega
      · simp [hma, beq_false_of_ne (Ne.symm hma)]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib]
    have hsingle : (∑ x : M, if x = a then ℓ a else 0) = ℓ a :=
      (Finset.sum_eq_single a (fun _ _ hm' ↦ by simp [hm'])
        (fun ha ↦ absurd (Finset.mem_univ a) ha)).trans (by simp)
    rw [hsingle, ← multiBinLoad_apply, ih, List.map_cons, List.sum_cons]

private lemma map_multiBinLoad_multiFirstFitDecreasing (L : ℕ) (ℓ q : M → ℕ) :
    (multiFirstFitDecreasing L ℓ q).map (multiBinLoad ℓ) =
      (firstFit L ((ffdExpandedItems ℓ q).map ℓ)).map List.sum := by
  classical
  have hdef : multiFirstFitDecreasing L ℓ q =
      (typedFirstFit L ℓ (ffdExpandedItems ℓ q)).map (fun tb m ↦ tb.count m) := rfl
  rw [hdef, List.map_map]
  have hcongr : (multiBinLoad ℓ ∘ fun (tb : List M) (m : M) ↦ tb.count m) =
      (List.sum ∘ List.map ℓ) := funext (multiBinLoad_count_eq_map_sum ℓ)
  rw [hcongr, ← List.map_map, map_map_typedFirstFit]

private lemma length_multiFirstFitDecreasing_eq (L : ℕ) (ℓ q : M → ℕ) :
    (multiFirstFitDecreasing L ℓ q).length =
      (firstFit L ((ffdExpandedItems ℓ q).map ℓ)).length := by
  have h := congrArg List.length (map_multiBinLoad_multiFirstFitDecreasing L ℓ q)
  simpa using h

/-- `multiFirstFitDecreasing L ℓ q = []` if and only if every item type has zero demand
(`∀ m, q m = 0`). -/
theorem multiFirstFitDecreasing_eq_nil_iff {L : ℕ} {ℓ q : M → ℕ} :
    multiFirstFitDecreasing L ℓ q = [] ↔ ∀ m, q m = 0 := by
  rw [← List.length_eq_zero_iff, length_multiFirstFitDecreasing_eq, List.length_eq_zero_iff,
    firstFit_eq_nil_iff, List.map_eq_nil_iff, ffdExpandedItems_eq_nil_iff]

/-- **Exact feasibility of Multi-Type First-Fit Decreasing**: if every demanded item type
(`0 < q m`) satisfies `ℓ m ≤ L`, then `multiFirstFitDecreasing L ℓ q` is a valid
`IsMultiBinPacking L ℓ q`. -/
theorem isMultiBinPacking_multiFirstFitDecreasing {L : ℕ} {ℓ q : M → ℕ}
    (h : ∀ m, 0 < q m → ℓ m ≤ L) :
    IsMultiBinPacking L ℓ q (multiFirstFitDecreasing L ℓ q) := by
  classical
  have hitems_le : ∀ x ∈ (ffdExpandedItems ℓ q).map ℓ, x ≤ L := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
    unfold ffdExpandedItems at hm
    rcases List.mem_flatMap.mp hm with ⟨m', _, hm_rep⟩
    have hq_ne : q m' ≠ 0 := by
      intro h0
      rw [h0] at hm_rep
      simp at hm_rep
    rw [List.eq_of_mem_replicate hm_rep]
    exact h m' (Nat.pos_of_ne_zero hq_ne)
  have hff_pack : IsListBinPacking L ((ffdExpandedItems ℓ q).map ℓ)
      (firstFit L ((ffdExpandedItems ℓ q).map ℓ)) :=
    isListBinPacking_firstFit hitems_le
  have hdef : multiFirstFitDecreasing L ℓ q =
      (typedFirstFit L ℓ (ffdExpandedItems ℓ q)).map (fun tb m ↦ tb.count m) := by
    simp [multiFirstFitDecreasing, ffdExpandedItems]
  rw [isMultiBinPacking_iff, hdef]
  refine ⟨?_, ?_⟩
  · intro b hb
    rcases List.mem_map.mp hb with ⟨tb, htb, rfl⟩
    have htb_ne : tb ≠ [] := ne_nil_of_mem_typedFirstFit tb htb
    rcases List.exists_mem_of_ne_nil tb htb_ne with ⟨m₀, hm₀⟩
    refine ⟨⟨m₀, List.count_pos_iff.mpr hm₀⟩, ?_⟩
    rw [multiBinLoad_count_eq_map_sum]
    have hmem_ff : tb.map ℓ ∈ firstFit L ((ffdExpandedItems ℓ q).map ℓ) := by
      rw [← map_map_typedFirstFit]
      exact List.mem_map.mpr ⟨tb, htb, rfl⟩
    exact hff_pack.sum_le hmem_ff
  · intro m₀
    rw [List.map_map]
    have hcomp : ((fun b : M → ℕ ↦ b m₀) ∘ fun (tb : List M) (m : M) ↦ tb.count m) =
        fun tb : List M ↦ tb.count m₀ := rfl
    rw [hcomp, sum_map_count_eq_flatten_count]
    rw [(perm_flatten_typedFirstFit L ℓ (ffdExpandedItems ℓ q)).count_eq]
    unfold ffdExpandedItems
    set sortedTypes := (Finset.univ (α := M)).toList.mergeSort (fun m₁ m₂ ↦ ℓ m₁ ≥ ℓ m₂)
    have hnd : sortedTypes.Nodup :=
      (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList Finset.univ)
    have hmem : m₀ ∈ sortedTypes :=
      (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ m₀))
    rw [count_flatMap_replicate q m₀ sortedTypes hnd, ite_eq_left hmem]

private lemma sum_map_ffdExpandedItems (ℓ q : M → ℕ) :
    ((ffdExpandedItems ℓ q).map ℓ).sum = ∑ m, ℓ m * q m := by
  unfold ffdExpandedItems
  have haux : ∀ (l : List M),
      ((l.flatMap fun m ↦ List.replicate (q m) m).map ℓ).sum =
        (l.map fun m ↦ ℓ m * q m).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_replicate,
        List.map_cons, List.sum_cons]
      have hrep : (List.replicate (q a) (ℓ a)).sum = ℓ a * q a := by
        induction q a with
        | zero => simp
        | succ k ihk =>
          rw [List.replicate_succ, List.sum_cons, ihk, Nat.mul_succ]
          omega
      rw [hrep]
  rw [haux]
  have hp : ((Finset.univ (α := M)).toList.mergeSort (fun m₁ m₂ ↦ ℓ m₁ ≥ ℓ m₂)).Perm
      (Finset.univ (α := M)).toList :=
    List.mergeSort_perm _ _
  rw [(hp.map (fun m ↦ ℓ m * q m)).sum_eq, Finset.sum_map_toList]

private lemma sorted_map_ffdExpandedItems (ℓ q : M → ℕ) :
    ((ffdExpandedItems ℓ q).map ℓ).Pairwise (· ≥ ·) := by
  have haux : ∀ (l : List M), l.Pairwise (fun m₁ m₂ ↦ ℓ m₁ ≥ ℓ m₂) →
      ((l.flatMap fun m ↦ List.replicate (q m) m).map ℓ).Pairwise (· ≥ ·) := by
    intro l hp
    induction l with
    | nil => simp
    | cons a as ih =>
      rcases List.pairwise_cons.mp hp with ⟨ha_as, hp_as⟩
      rw [List.flatMap_cons, List.map_append, List.map_replicate, List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hp_as, ?_⟩
      intro x hx y hy
      rw [List.eq_of_mem_replicate hx]
      rcases List.mem_map.mp hy with ⟨m, hm, rfl⟩
      rcases List.mem_flatMap.mp hm with ⟨m', hm'_as, hm_rep⟩
      rw [List.eq_of_mem_replicate hm_rep]
      exact ha_as m' hm'_as
  exact haux _ (List.pairwise_mergeSort' (fun m₁ m₂ ↦ ℓ m₁ ≥ ℓ m₂) _)

/-- The nonincreasingly sorted, demand-expanded length sequence underlying
`multiFirstFitDecreasing L ℓ q` satisfies `Pairwise (· ≥ ·)`. -/
theorem pairwise_ge_expandedLengths (ℓ q : M → ℕ) :
    ((((Finset.univ (α := M)).toList.mergeSort (fun m₁ m₂ ↦ ℓ m₁ ≥ ℓ m₂)).flatMap
      fun m ↦ List.replicate (q m) m).map ℓ).Pairwise (· ≥ ·) :=
  sorted_map_ffdExpandedItems ℓ q

/-- **Pairwise overflow invariant of Multi-Type FFD**: every pair of distinct bins in
`multiFirstFitDecreasing L ℓ q` has combined load strictly exceeding `L`. -/
theorem pairwise_lt_multiBinLoad_add_multiFirstFitDecreasing (L : ℕ) (ℓ q : M → ℕ) :
    (multiFirstFitDecreasing L ℓ q).Pairwise
      (fun b₁ b₂ ↦ L < multiBinLoad ℓ b₁ + multiBinLoad ℓ b₂) := by
  rw [← List.pairwise_map (R := fun a b ↦ L < a + b),
    map_multiBinLoad_multiFirstFitDecreasing, List.pairwise_map]
  exact pairwise_lt_sum_add_sum_firstFit L ((ffdExpandedItems ℓ q).map ℓ)

/-- **Indexed pairwise overflow invariant of Multi-Type FFD**: for all indices `i < j` below
`(multiFirstFitDecreasing L ℓ q).length`, `L < multiBinLoad ℓ bins[i] + multiBinLoad ℓ bins[j]`. -/
theorem lt_multiBinLoad_add_multiFirstFitDecreasing_of_lt (L : ℕ) (ℓ q : M → ℕ) {i j : ℕ}
    (hij : i < j) (hj : j < (multiFirstFitDecreasing L ℓ q).length) :
    L < multiBinLoad ℓ ((multiFirstFitDecreasing L ℓ q)[i]'(lt_trans hij hj)) +
      multiBinLoad ℓ ((multiFirstFitDecreasing L ℓ q)[j]) :=
  List.pairwise_iff_getElem.mp (pairwise_lt_multiBinLoad_add_multiFirstFitDecreasing L ℓ q)
    i j (lt_trans hij hj) hj hij

/-- When `multiFirstFitDecreasing L ℓ q` opens at least `2` bins,
`(multiFirstFitDecreasing L ℓ q).length * (L + 1) ≤ 2 * ∑ m, ℓ m * q m`. -/
theorem length_multiFirstFitDecreasing_mul_add_one_le_two_mul_totalLoad {L : ℕ} {ℓ q : M → ℕ}
    (h2 : 2 ≤ (multiFirstFitDecreasing L ℓ q).length) :
    (multiFirstFitDecreasing L ℓ q).length * (L + 1) ≤ 2 * ∑ m, ℓ m * q m := by
  rw [length_multiFirstFitDecreasing_eq] at h2 ⊢
  exact sum_map_ffdExpandedItems ℓ q ▸ length_firstFit_mul_add_one_le_two_mul_sum h2

/-- When `multiFirstFitDecreasing L ℓ q` opens at least `2` bins,
`L * (multiFirstFitDecreasing L ℓ q).length < 2 * ∑ m, ℓ m * q m`. -/
theorem mul_length_multiFirstFitDecreasing_lt_two_mul_totalLoad {L : ℕ} {ℓ q : M → ℕ}
    (h2 : 2 ≤ (multiFirstFitDecreasing L ℓ q).length) :
    L * (multiFirstFitDecreasing L ℓ q).length < 2 * ∑ m, ℓ m * q m := by
  rw [length_multiFirstFitDecreasing_eq] at h2 ⊢
  exact sum_map_ffdExpandedItems ℓ q ▸ mul_length_firstFit_lt_two_mul_sum h2

/-- **Strict `2`-approximation of Multi-Type FFD against any valid multi-bin packing**: if
`∃ m, 0 < q m`, then `(multiFirstFitDecreasing L ℓ q).length + 1 ≤ 2 * bins.length` for every
valid `IsMultiBinPacking L ℓ q bins`. -/
theorem length_multiFirstFitDecreasing_add_one_le_two_mul_length {L : ℕ} {ℓ q : M → ℕ}
    {bins : List (M → ℕ)} (hbins : IsMultiBinPacking L ℓ q bins) (hne : ∃ m, 0 < q m) :
    (multiFirstFitDecreasing L ℓ q).length + 1 ≤ 2 * bins.length := by
  have hbins_ne : bins ≠ [] := fun hnil ↦ by
    rcases hne with ⟨m, hm⟩
    have h0 := (hbins.eq_nil_iff.mp hnil) m
    omega
  have hbins_pos : 1 ≤ bins.length := List.length_pos_iff.mpr hbins_ne
  by_cases h2 : 2 ≤ (multiFirstFitDecreasing L ℓ q).length
  · have hlt := mul_length_multiFirstFitDecreasing_lt_two_mul_totalLoad h2
    have hvol := hbins.totalLoad_le_length_mul
    have hmul_lt : L * (multiFirstFitDecreasing L ℓ q).length < L * (2 * bins.length) :=
      lt_of_lt_of_le hlt <| (Nat.mul_le_mul_left 2 hvol).trans_eq <| by
        rw [← mul_assoc, mul_comm (2 * bins.length) L]
    have hk_lt := Nat.lt_of_mul_lt_mul_left hmul_lt
    omega
  · omega

/-- **`2`-approximation of Multi-Type FFD against any valid multi-bin packing**:
`(multiFirstFitDecreasing L ℓ q).length ≤ 2 * bins.length` for every valid
`IsMultiBinPacking L ℓ q bins`. -/
theorem length_multiFirstFitDecreasing_le_two_mul_length {L : ℕ} {ℓ q : M → ℕ}
    {bins : List (M → ℕ)} (hbins : IsMultiBinPacking L ℓ q bins) :
    (multiFirstFitDecreasing L ℓ q).length ≤ 2 * bins.length := by
  by_cases hzero : ∀ m, q m = 0
  · simp [multiFirstFitDecreasing_eq_nil_iff.mpr hzero]
  · push Not at hzero
    rcases hzero with ⟨m, hm⟩
    have := length_multiFirstFitDecreasing_add_one_le_two_mul_length hbins
      ⟨m, Nat.pos_of_ne_zero hm⟩
    omega

/-- **Strict `2 * OPT` approximation of Multi-Type FFD**: on any nonempty feasible demand instance,
`(multiFirstFitDecreasing L ℓ q).length + 1 ≤ 2 * minMultiBins L ℓ q`. -/
theorem length_multiFirstFitDecreasing_add_one_le_two_mul_minMultiBins {L : ℕ} {ℓ q : M → ℕ}
    (h : ∀ m, 0 < q m → ℓ m ≤ L) (hne : ∃ m, 0 < q m) :
    (multiFirstFitDecreasing L ℓ q).length + 1 ≤ 2 * minMultiBins L ℓ q := by
  rcases minMultiBins_spec h with ⟨bins, hbins, hlen⟩
  exact hlen ▸ length_multiFirstFitDecreasing_add_one_le_two_mul_length hbins hne

/-- **`2 * OPT` approximation of Multi-Type FFD**: on any feasible demand instance,
`(multiFirstFitDecreasing L ℓ q).length ≤ 2 * minMultiBins L ℓ q`. -/
theorem length_multiFirstFitDecreasing_le_two_mul_minMultiBins {L : ℕ} {ℓ q : M → ℕ}
    (h : ∀ m, 0 < q m → ℓ m ≤ L) :
    (multiFirstFitDecreasing L ℓ q).length ≤ 2 * minMultiBins L ℓ q := by
  rcases minMultiBins_spec h with ⟨bins, hbins, hlen⟩
  exact hlen ▸ length_multiFirstFitDecreasing_le_two_mul_length hbins

end MultiFirstFitDecreasing

end PaperLib.Optimization
