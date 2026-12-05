module

public import PaperLib.Combinatorics.Enumerative.NonNestingRook.Basic
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Bounded Young Diagrams, Gaussian $q$-Binomials, and Lattice-Path Word Bijections

Enumerative and bijective combinatorics of Young diagrams inside an $\ell \times k$ bounding box:

1. **Bounded Young diagrams (`YoungDiagram.boxDiagrams`)**: `YoungDiagram.isLowerSetFinset`
   characterizes lower sets `S : Finset (ℕ × ℕ)` by predecessor closure, constructing
   `YoungDiagram.boxDiagrams ℓ k` ($\mathcal{I}_{\ell, k}$) and
   `YoungDiagram.boxDiagramsTransposeEquiv`.
2. **Column prepending, corner peeling, and Gaussian $q$-binomials**: `YoungDiagram.prependCol`
   inverts `PaperLib.YoungDiagram.colDelete` on bounded diagrams, giving
   `YoungDiagram.boxDiagramsPeelEquiv`, `YoungDiagram.sum_pow_card_boxDiagrams`, and its
   `q = 1` specialization `YoungDiagram.card_boxDiagrams`.
3. **Southeast boundary words and noncommutative binomials**: `YoungDiagram.diagramToBoolList` and
   `YoungDiagram.boolListToDiagram` induce `YoungDiagram.boxDiagramWordEquiv` and
   `YoungDiagram.boxDiagramSigmaEquivVec`, yielding `YoungDiagram.sum_card_boxDiagrams_antidiag`
   and `YoungDiagram.add_pow_eq_sum_boxDiagrams_evalBoolList` over any `Semiring A`.

## Main declarations

- `YoungDiagram.isLowerSetFinset`, `YoungDiagram.isLowerSet_iff_isLowerSetFinset`,
  `YoungDiagram.boxDiagrams`, `YoungDiagram.mem_boxDiagrams_iff_colLen`,
  `YoungDiagram.boxDiagramsTransposeEquiv`, `YoungDiagram.prependCol`,
  `YoungDiagram.boxDiagramsPeelEquiv`, `YoungDiagram.sum_boxDiagrams_succ_succ`.
- `YoungDiagram.sum_pow_card_boxDiagrams`, `YoungDiagram.card_boxDiagrams`,
  `YoungDiagram.diagramToBoolList`, `YoungDiagram.boolListToDiagram`,
  `YoungDiagram.boxDiagramWordEquiv`, `YoungDiagram.boxDiagramSigmaEquivVec`,
  `YoungDiagram.sum_card_boxDiagrams_antidiag`, `YoungDiagram.evalBoolList`,
  `YoungDiagram.add_pow_eq_sum_boxDiagrams_evalBoolList`.
-/

public section

namespace YoungDiagram

open PaperLib.YoungDiagram

/-! ### Section 1: Finite lower-set predicate and bounded Young diagrams -/

/-- Local predecessor-closure predicate on `S : Finset (ℕ × ℕ)`. -/
def isLowerSetFinset (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ c ∈ S, (0 < c.1 → (c.1 - 1, c.2) ∈ S) ∧ (0 < c.2 → (c.1, c.2 - 1) ∈ S)

theorem isLowerSetFinset_def (S : Finset (ℕ × ℕ)) : isLowerSetFinset S ↔
    ∀ c ∈ S, (0 < c.1 → (c.1 - 1, c.2) ∈ S) ∧ (0 < c.2 → (c.1, c.2 - 1) ∈ S) := by rfl

/-- Constructive decidability of `YoungDiagram.isLowerSetFinset`. -/
instance instDecidableIsLowerSetFinset (S : Finset (ℕ × ℕ)) : Decidable (isLowerSetFinset S) :=
  decidable_of_iff (∀ c ∈ S, (0 < c.1 → (c.1 - 1, c.2) ∈ S) ∧ (0 < c.2 → (c.1, c.2 - 1) ∈ S))
    (isLowerSetFinset_def S).symm

private theorem mem_of_add_fst {S : Finset (ℕ × ℕ)} (h : isLowerSetFinset S) {i j : ℕ} :
    ∀ d, (i + d, j) ∈ S → (i, j) ∈ S
  | 0, hc => hc
  | d + 1, hc => mem_of_add_fst h d ((h (i + d + 1, j) hc).1 (Nat.succ_pos _))

private theorem mem_of_add_snd {S : Finset (ℕ × ℕ)} (h : isLowerSetFinset S) {i j : ℕ} :
    ∀ d, (i, j + d) ∈ S → (i, j) ∈ S
  | 0, hc => hc
  | d + 1, hc => mem_of_add_snd h d ((h (i, j + d + 1) hc).2 (Nat.succ_pos _))

/-- `S : Finset (ℕ × ℕ)` is a lower set iff it satisfies `YoungDiagram.isLowerSetFinset`. -/
theorem isLowerSet_iff_isLowerSetFinset {S : Finset (ℕ × ℕ)} :
    IsLowerSet (S : Set (ℕ × ℕ)) ↔ isLowerSetFinset S := by
  refine ⟨fun h c hc ↦ ⟨fun _ ↦ h (Prod.mk_le_mk.mpr ⟨Nat.sub_le _ _, le_rfl⟩) hc,
    fun _ ↦ h (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.sub_le _ _⟩) hc⟩, ?_⟩
  rintro h ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hc; rw [Finset.mem_coe] at hc ⊢
  have hc' : (i₁ + (i₂ - i₁), j₁ + (j₂ - j₁)) ∈ S := by
    rwa [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj]
  exact mem_of_add_snd h (j₂ - j₁) (mem_of_add_fst h (i₂ - i₁) hc')

/-- The finite set $\mathcal{I}_{\ell, k}$ of Young diagrams inside an $\ell \times k$ box. -/
def boxDiagrams (ℓ k : ℕ) : Finset YoungDiagram :=
  (((Finset.range ℓ ×ˢ Finset.range k).powerset.filter isLowerSetFinset).attach).map
    ⟨fun S ↦ ⟨S.1, isLowerSet_iff_isLowerSetFinset.mpr (Finset.mem_filter.mp S.2).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg YoungDiagram.cells h)⟩

theorem boxDiagrams_def (ℓ k : ℕ) : boxDiagrams ℓ k =
    (((Finset.range ℓ ×ˢ Finset.range k).powerset.filter isLowerSetFinset).attach).map
      ⟨fun S ↦ ⟨S.1, isLowerSet_iff_isLowerSetFinset.mpr (Finset.mem_filter.mp S.2).2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg YoungDiagram.cells h)⟩ := by rfl

@[simp, grind =] theorem mem_boxDiagrams {ℓ k : ℕ} {μ : YoungDiagram} :
    μ ∈ boxDiagrams ℓ k ↔ ∀ c ∈ μ, c.1 < ℓ ∧ c.2 < k := by
  rw [boxDiagrams_def, Finset.mem_map]; refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨⟨S, hS⟩, _, rfl⟩ c hc
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    simpa [Finset.mem_product, Finset.mem_range] using hsub ((mem_cells c).mpr hc)
  · have hsub : μ.cells ⊆ Finset.range ℓ ×ˢ Finset.range k := fun c hc ↦ by
      simpa [Finset.mem_product, Finset.mem_range] using h c ((mem_cells c).mp hc)
    refine ⟨⟨μ.cells, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,
      isLowerSet_iff_isLowerSetFinset.mp μ.isLowerSet⟩⟩, Finset.mem_attach _ _, by ext c; rfl⟩

/-- Membership in `boxDiagrams ℓ k` is equivalent to `μ.colLen 0 ≤ ℓ ∧ μ.rowLen 0 ≤ k`. -/
theorem mem_boxDiagrams_iff_colLen {ℓ k : ℕ} {μ : YoungDiagram} :
    μ ∈ boxDiagrams ℓ k ↔ μ.colLen 0 ≤ ℓ ∧ μ.rowLen 0 ≤ k := by
  rw [mem_boxDiagrams]
  refine ⟨fun h ↦ ⟨not_lt.mp fun hcol ↦ (lt_irrefl ℓ) (h (ℓ, 0) (mem_iff_lt_colLen.mpr hcol)).1,
    not_lt.mp fun hrow ↦ (lt_irrefl k) (h (0, k) (mem_iff_lt_rowLen.mpr hrow)).2⟩, ?_⟩
  rintro ⟨hcol, hrow⟩ ⟨i, j⟩ hmem
  exact ⟨(mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) hmem)).trans_le hcol,
    (mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) le_rfl hmem)).trans_le hrow⟩

/-- Every column of `μ ∈ boxDiagrams ℓ k` has length at most `ℓ`. -/
theorem colLen_le_of_mem_boxDiagrams {ℓ k : ℕ} {μ : YoungDiagram} (h : μ ∈ boxDiagrams ℓ k)
    (j : ℕ) : μ.colLen j ≤ ℓ :=
  (μ.colLen_anti 0 j (Nat.zero_le j)).trans (mem_boxDiagrams_iff_colLen.mp h).1

/-- Every column of `μ ∈ boxDiagrams ℓ k` at index `j ≥ k` has length `0`. -/
theorem colLen_eq_zero_of_mem_boxDiagrams {ℓ k j : ℕ} {μ : YoungDiagram}
    (h : μ ∈ boxDiagrams ℓ k) (hj : k ≤ j) : μ.colLen j = 0 := by
  by_contra hne; exact not_lt_of_ge hj
    (mem_boxDiagrams.mp h (0, j) (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))).2

/-- Every row of `μ ∈ boxDiagrams ℓ k` has length at most `k`. -/
theorem rowLen_le_of_mem_boxDiagrams {ℓ k : ℕ} {μ : YoungDiagram} (h : μ ∈ boxDiagrams ℓ k)
    (i : ℕ) : μ.rowLen i ≤ k :=
  (μ.rowLen_anti 0 i (Nat.zero_le i)).trans (mem_boxDiagrams_iff_colLen.mp h).2

/-- Every row of `μ ∈ boxDiagrams ℓ k` at index `i ≥ ℓ` has length `0`. -/
theorem rowLen_eq_zero_of_mem_boxDiagrams {ℓ k i : ℕ} {μ : YoungDiagram}
    (h : μ ∈ boxDiagrams ℓ k) (hi : ℓ ≤ i) : μ.rowLen i = 0 := by
  by_contra hne; exact not_lt_of_ge hi
    (mem_boxDiagrams.mp h (i, 0) (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))).1

/-- A `0 × k` bounding box contains only `⊥`. -/
@[simp] theorem boxDiagrams_zero_left (k : ℕ) : boxDiagrams 0 k = {⊥} := by
  ext μ; simp only [mem_boxDiagrams, not_lt_zero, false_and, imp_false, Finset.mem_singleton]
  exact ⟨fun h ↦ by ext c; simp [h c], fun h c ↦ by subst h; simp⟩

/-- An `ℓ × 0` bounding box contains only `⊥`. -/
@[simp] theorem boxDiagrams_zero_right (ℓ : ℕ) : boxDiagrams ℓ 0 = {⊥} := by
  ext μ; simp only [mem_boxDiagrams, not_lt_zero, and_false, imp_false, Finset.mem_singleton]
  exact ⟨fun h ↦ by ext c; simp [h c], fun h c ↦ by subst h; simp⟩

/-- Enlarging either box dimension enlarges `boxDiagrams` monotonically. -/
theorem boxDiagrams_mono {ℓ₁ ℓ₂ k₁ k₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (hk : k₁ ≤ k₂) :
    boxDiagrams ℓ₁ k₁ ⊆ boxDiagrams ℓ₂ k₂ := fun _ hμ ↦
  mem_boxDiagrams.mpr fun c hc ↦
    ⟨(mem_boxDiagrams.mp hμ c hc).1.trans_le hℓ, (mem_boxDiagrams.mp hμ c hc).2.trans_le hk⟩

/-- Diagram transposition restricts to an equivalence `boxDiagrams ℓ k ≃ boxDiagrams k ℓ`. -/
def boxDiagramsTransposeEquiv (ℓ k : ℕ) :
    {μ // μ ∈ boxDiagrams ℓ k} ≃ {μ // μ ∈ boxDiagrams k ℓ} where
  toFun μ := ⟨μ.1.transpose, mem_boxDiagrams.mpr fun ⟨i, j⟩ hc ↦
    ⟨(mem_boxDiagrams.mp μ.2 (j, i) (mem_transpose.mp hc)).2,
      (mem_boxDiagrams.mp μ.2 (j, i) (mem_transpose.mp hc)).1⟩⟩
  invFun μ := ⟨μ.1.transpose, mem_boxDiagrams.mpr fun ⟨i, j⟩ hc ↦
    ⟨(mem_boxDiagrams.mp μ.2 (j, i) (mem_transpose.mp hc)).2,
      (mem_boxDiagrams.mp μ.2 (j, i) (mem_transpose.mp hc)).1⟩⟩
  left_inv μ := Subtype.ext μ.1.transpose_transpose
  right_inv μ := Subtype.ext μ.1.transpose_transpose

@[simp] theorem boxDiagramsTransposeEquiv_apply (ℓ k : ℕ) (μ : {μ // μ ∈ boxDiagrams ℓ k}) :
    (boxDiagramsTransposeEquiv ℓ k μ : YoungDiagram) = μ.1.transpose := by rfl

@[simp] theorem boxDiagramsTransposeEquiv_symm_apply (ℓ k : ℕ) (μ : {μ // μ ∈ boxDiagrams k ℓ}) :
    ((boxDiagramsTransposeEquiv ℓ k).symm μ : YoungDiagram) = μ.1.transpose := by rfl

/-! ### Section 2: Column prepending, corner peeling, and Gaussian $q$-binomials -/

private def prependColCells (h : ℕ) (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  ((Finset.range h).image fun i ↦ (i, 0)) ∪
    ((prefixTruncate μ h).cells.image fun c ↦ (c.1, c.2 + 1))

private theorem mem_prependColCells {h : ℕ} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ prependColCells h μ ↔ c.1 < h ∧ (0 < c.2 → (c.1, c.2 - 1) ∈ μ) := by
  rcases c with ⟨i, _ | j⟩ <;> simp [prependColCells]

/-- Prepend a column `0` of height `h` to `μ`, shifting the first `h` rows of `μ` right by `1`. -/
def prependCol (h : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := prependColCells h μ
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hc; rw [Finset.mem_coe, mem_prependColCells] at hc ⊢
    exact ⟨lt_of_le_of_lt hi hc.1,
      fun hj₁ ↦ μ.up_left_mem hi (Nat.sub_le_sub_right hj 1) (hc.2 (lt_of_lt_of_le hj₁ hj))⟩

theorem cells_prependCol (h : ℕ) (μ : YoungDiagram) :
    (prependCol h μ).cells = ((Finset.range h).image fun i ↦ (i, 0)) ∪
      ((prefixTruncate μ h).cells.image fun c ↦ (c.1, c.2 + 1)) := by rfl

@[simp, grind =] theorem mem_prependCol {h : ℕ} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ prependCol h μ ↔ c.1 < h ∧ (0 < c.2 → (c.1, c.2 - 1) ∈ μ) :=
  (mem_cells c).symm.trans mem_prependColCells

@[simp, grind =] theorem colLen_zero_prependCol (h : ℕ) (μ : YoungDiagram) :
    (prependCol h μ).colLen 0 = h := by
  refine le_antisymm (not_lt.mp fun hlt ↦ (lt_irrefl h)
    (mem_prependCol.mp (mem_iff_lt_colLen.mpr hlt)).1) (not_lt.mp fun hlt ↦ ?_)
  exact (lt_irrefl _) (mem_iff_lt_colLen.mp
    (mem_prependCol.mpr ⟨hlt, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩))

@[simp, grind =] theorem colDelete_prependCol (h : ℕ) (μ : YoungDiagram) :
    colDelete (prependCol h μ) = prefixTruncate μ h := by
  ext ⟨i, j⟩; simp [mem_colDelete, mem_prependCol, mem_prefixTruncate]

/-- Deleting column `0` from `prependCol h μ` recovers `μ` whenever `μ.colLen 0 ≤ h`. -/
theorem colDelete_prependCol_of_colLen_le {h : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ h) :
    colDelete (prependCol h μ) = μ := by
  rw [colDelete_prependCol, prefixTruncate_eq_self_of_colLen_le hμ]

/-- Re-prepending column `0` of height `μ.colLen 0` to `colDelete μ` recovers `μ`. -/
@[simp] theorem prependCol_colLen_zero_colDelete (μ : YoungDiagram) :
    prependCol (μ.colLen 0) (colDelete μ) = μ := by
  ext ⟨i, _ | j⟩
  · simp [mem_iff_lt_colLen]
  · simp only [mem_cells, mem_prependCol, Nat.succ_pos, Nat.add_sub_cancel, mem_colDelete,
      forall_true_left, and_iff_right_iff_imp]
    exact fun hmem ↦ mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) hmem)

/-- Cardinality of `prependCol h μ` when `μ.colLen 0 ≤ h`. -/
theorem card_prependCol_of_colLen_le {h : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ h) :
    (prependCol h μ).card = h + μ.card := by
  change (prependColCells h μ).card = h + μ.cells.card
  have hdisj : Disjoint ((Finset.range h).image fun i ↦ (i, 0))
      ((prefixTruncate μ h).cells.image fun c ↦ (c.1, c.2 + 1)) := by
    rw [Finset.disjoint_left]; simp
  rw [prependColCells, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).1), Finset.card_range,
    Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ heq ↦
      Prod.ext (Prod.mk.inj heq).1 (Nat.succ.inj (Prod.mk.inj heq).2)),
    prefixTruncate_eq_self_of_colLen_le hμ]

/-- Every Young diagram's size equals `μ.colLen 0 + (colDelete μ).card`. -/
theorem card_eq_colLen_zero_add_card_colDelete (μ : YoungDiagram) :
    μ.card = μ.colLen 0 + (colDelete μ).card := by
  have hle : (colDelete μ).colLen 0 ≤ μ.colLen 0 := by
    rw [colLen_colDelete]; exact μ.colLen_anti 0 1 (Nat.zero_le 1)
  simpa [prependCol_colLen_zero_colDelete] using card_prependCol_of_colLen_le hle

/-- Prepending a column of height `ℓ` maps `boxDiagrams ℓ k` into `boxDiagrams ℓ (k + 1)`. -/
theorem prependCol_mem_boxDiagrams {ℓ k : ℕ} {μ : YoungDiagram} (hμ : μ ∈ boxDiagrams ℓ k) :
    prependCol ℓ μ ∈ boxDiagrams ℓ (k + 1) := by
  rw [mem_boxDiagrams]; rintro ⟨i, _ | j⟩ hc
  · exact ⟨(mem_prependCol.mp hc).1, Nat.succ_pos k⟩
  · have hmem := (mem_prependCol.mp hc).2 (Nat.succ_pos j)
    exact ⟨(mem_prependCol.mp hc).1, Nat.succ_lt_succ (mem_boxDiagrams.mp hμ (i, j) hmem).2⟩

private theorem colDelete_mem_boxDiagrams {ℓ k : ℕ} {μ : YoungDiagram}
    (hμ : μ ∈ boxDiagrams ℓ (k + 1)) : colDelete μ ∈ boxDiagrams (μ.colLen 0) k :=
  mem_boxDiagrams.mpr fun ⟨i, j⟩ hc ↦
    have hc' : (i, j + 1) ∈ μ := mem_colDelete.mp hc
    ⟨mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) hc'),
      Nat.lt_of_succ_lt_succ (mem_boxDiagrams.mp hμ (i, j + 1) hc').2⟩

private theorem colLen_zero_eq_of_mem_corner {ℓ k : ℕ} {μ : YoungDiagram}
    (hμ : μ ∈ boxDiagrams (ℓ + 1) (k + 1)) (hmem : (ℓ, 0) ∈ μ) : μ.colLen 0 = ℓ + 1 :=
  le_antisymm (mem_boxDiagrams_iff_colLen.mp hμ).1 (mem_iff_lt_colLen.mp hmem)

/-- Corner-peeling bijection `boxDiagrams (ℓ + 1) (k + 1) ≃ boxDiagrams ℓ (k + 1) ⊕
boxDiagrams (ℓ + 1) k` according to whether `(ℓ, 0) ∈ μ`. -/
def boxDiagramsPeelEquiv (ℓ k : ℕ) :
    {μ // μ ∈ boxDiagrams (ℓ + 1) (k + 1)} ≃
      {μ // μ ∈ boxDiagrams ℓ (k + 1)} ⊕ {ν // ν ∈ boxDiagrams (ℓ + 1) k} where
  toFun μ := if h : (ℓ, 0) ∈ μ.1 then
      Sum.inr ⟨colDelete μ.1, by
        simpa [colLen_zero_eq_of_mem_corner μ.2 h] using colDelete_mem_boxDiagrams μ.2⟩
    else Sum.inl ⟨μ.1, mem_boxDiagrams_iff_colLen.mpr
      ⟨not_lt.mp fun hlt ↦ h (mem_iff_lt_colLen.mpr hlt), (mem_boxDiagrams_iff_colLen.mp μ.2).2⟩⟩
  invFun
    | Sum.inl μ => ⟨μ.1, boxDiagrams_mono (Nat.le_succ ℓ) le_rfl μ.2⟩
    | Sum.inr ν => ⟨prependCol (ℓ + 1) ν.1, prependCol_mem_boxDiagrams ν.2⟩
  left_inv := fun ⟨μ, hμ⟩ ↦ by
    dsimp only; split_ifs with h
    · exact Subtype.ext ((congrArg (prependCol · (colDelete μ))
        (colLen_zero_eq_of_mem_corner hμ h).symm).trans (prependCol_colLen_zero_colDelete μ))
    · rfl
  right_inv
    | Sum.inl μ => by
        have hnot : (ℓ, 0) ∉ μ.1 := fun hc ↦ (lt_irrefl ℓ) (mem_boxDiagrams.mp μ.2 (ℓ, 0) hc).1
        simp [hnot]
    | Sum.inr ν => by
        have hmem : (ℓ, 0) ∈ prependCol (ℓ + 1) ν.1 :=
          mem_prependCol.mpr ⟨Nat.lt_succ_self ℓ, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
        simp only [hmem, ↓reduceDIte, Sum.inr.injEq]
        exact Subtype.ext
          (colDelete_prependCol_of_colLen_le (colLen_le_of_mem_boxDiagrams ν.2 0))

/-- Corner-peeling decomposition of finite sums over `boxDiagrams (ℓ + 1) (k + 1)`. -/
theorem sum_boxDiagrams_succ_succ {M : Type*} [AddCommMonoid M] (ℓ k : ℕ)
    (f : YoungDiagram → M) : ∑ μ ∈ boxDiagrams (ℓ + 1) (k + 1), f μ =
      (∑ μ ∈ boxDiagrams ℓ (k + 1), f μ) +
        ∑ ν ∈ boxDiagrams (ℓ + 1) k, f (prependCol (ℓ + 1) ν) := by
  rw [← Finset.sum_coe_sort (boxDiagrams (ℓ + 1) (k + 1)),
    Fintype.sum_equiv (boxDiagramsPeelEquiv ℓ k) _ (fun s ↦ Sum.elim (fun μ ↦ f μ.1)
      (fun ν ↦ f (prependCol (ℓ + 1) ν.1)) s) (fun ⟨μ, hμ⟩ ↦ by
        dsimp only [boxDiagramsPeelEquiv, Equiv.coe_fn_mk]; split_ifs with h
        · exact congrArg f ((prependCol_colLen_zero_colDelete μ).symm.trans
            (congrArg (prependCol · (colDelete μ)) (colLen_zero_eq_of_mem_corner hμ h)))
        · rfl), Fintype.sum_sum_type]
  dsimp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_coe_sort (boxDiagrams ℓ (k + 1)) f,
    Finset.sum_coe_sort (boxDiagrams (ℓ + 1) k) (fun ν ↦ f (prependCol (ℓ + 1) ν))]

/-- The area-generating function $\sum_{\mu \in \mathcal{I}_{\ell, k}} q^{|\mu|}$ equals
`QAnalogue.qBinom q (ℓ + k) k` in any semiring `R`. -/
theorem sum_pow_card_boxDiagrams {R : Type*} [Semiring R] (q : R) (ℓ k : ℕ) :
    ∑ μ ∈ boxDiagrams ℓ k, q ^ μ.card = QAnalogue.qBinom q (ℓ + k) k := by
  induction ℓ generalizing k with
  | zero => simp [YoungDiagram.card, QAnalogue.qBinom_self]
  | succ ℓ ihℓ =>
      induction k with
      | zero => simp [YoungDiagram.card, QAnalogue.qBinom_zero_right]
      | succ k ihk =>
          have hcard : ∀ ν ∈ boxDiagrams (ℓ + 1) k,
              q ^ (prependCol (ℓ + 1) ν).card = q ^ (ℓ + 1) * q ^ ν.card := fun ν hν ↦ by
            rw [card_prependCol_of_colLen_le (colLen_le_of_mem_boxDiagrams hν 0), pow_add]
          rw [sum_boxDiagrams_succ_succ, Finset.sum_congr rfl hcard, ← Finset.mul_sum,
            ihℓ (k + 1), ihk]
          have hrec := QAnalogue.qBinom_succ_succ' q (ℓ + k + 1) k
          rw [show (ℓ + k + 1) - k = ℓ + 1 by omega] at hrec
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec.symm

/-- The number of Young diagrams in `boxDiagrams ℓ k` is `(ℓ + k).choose k`. -/
@[simp] theorem card_boxDiagrams (ℓ k : ℕ) : (boxDiagrams ℓ k).card = (ℓ + k).choose k := by
  simpa [QAnalogue.qBinom_one_left] using sum_pow_card_boxDiagrams (1 : ℕ) ℓ k

/-! ### Section 3: Bijection with binary words and noncommutative binomial expansion -/

/-- Encode `μ` in an `r × c` box as a binary boundary word (`false` = vertical, `true` =
horizontal). -/
def diagramToBoolList (r c : ℕ) (μ : YoungDiagram) : List Bool :=
  match c with
  | 0 => List.replicate r false
  | c + 1 => List.replicate (r - μ.colLen 0) false ++
      (true :: diagramToBoolList (μ.colLen 0) c (colDelete μ))

theorem diagramToBoolList_def (r c : ℕ) (μ : YoungDiagram) :
    diagramToBoolList r c μ = match c with
      | 0 => List.replicate r false
      | c + 1 => List.replicate (r - μ.colLen 0) false ++
          (true :: diagramToBoolList (μ.colLen 0) c (colDelete μ)) := by cases c <;> rfl

@[simp, grind =] theorem diagramToBoolList_zero_right (r : ℕ) (μ : YoungDiagram) :
    diagramToBoolList r 0 μ = List.replicate r false := by rfl

@[simp, grind =] theorem diagramToBoolList_succ_right (r c : ℕ) (μ : YoungDiagram) :
    diagramToBoolList r (c + 1) μ = List.replicate (r - μ.colLen 0) false ++
      (true :: diagramToBoolList (μ.colLen 0) c (colDelete μ)) := by rfl

@[simp, grind =] theorem count_true_diagramToBoolList (r c : ℕ) (μ : YoungDiagram) :
    (diagramToBoolList r c μ).count true = c := by
  induction c generalizing r μ with
  | zero => simp [List.count_replicate]
  | succ _ ih => simp [List.count_replicate, ih]

private theorem length_diagramToBoolList_of_colLen_le {r c : ℕ} {μ : YoungDiagram}
    (h : μ.colLen 0 ≤ r) : (diagramToBoolList r c μ).length = r + c := by
  induction c generalizing r μ with
  | zero => simp
  | succ _ ih =>
      have hdel : (colDelete μ).colLen 0 ≤ μ.colLen 0 := by
        rw [colLen_colDelete]; exact μ.colLen_anti 0 1 (Nat.zero_le 1)
      simp only [diagramToBoolList_succ_right, List.length_append, List.length_replicate,
        List.length_cons, ih hdel]; omega

private theorem count_false_add_count_true (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with | nil => rfl | cons b _ ih => cases b <;> simp [← ih] <;> omega

/-- For `μ ∈ boxDiagrams r c`, `diagramToBoolList r c μ` has length `r + c`. -/
theorem length_diagramToBoolList {r c : ℕ} {μ : YoungDiagram} (h : μ ∈ boxDiagrams r c) :
    (diagramToBoolList r c μ).length = r + c :=
  length_diagramToBoolList_of_colLen_le (colLen_le_of_mem_boxDiagrams h 0)

/-- For `μ ∈ boxDiagrams r c`, `diagramToBoolList r c μ` contains `r` occurrences of `false`. -/
theorem count_false_diagramToBoolList {r c : ℕ} {μ : YoungDiagram} (h : μ ∈ boxDiagrams r c) :
    (diagramToBoolList r c μ).count false = r := by
  have hlen := count_false_add_count_true (diagramToBoolList r c μ)
  rw [count_true_diagramToBoolList, length_diagramToBoolList h] at hlen; omega

/-- Reconstruct a Young diagram from a binary boundary word (`false` = vertical, `true` =
horizontal). -/
def boolListToDiagram : List Bool → YoungDiagram
  | [] => ⊥
  | false :: rest => boolListToDiagram rest
  | true :: rest => prependCol (rest.count false) (boolListToDiagram rest)

theorem boolListToDiagram_def (w : List Bool) :
    boolListToDiagram w = match w with
      | [] => ⊥
      | false :: rest => boolListToDiagram rest
      | true :: rest => prependCol (rest.count false) (boolListToDiagram rest) := by
  cases w with | nil => rfl | cons b _ => cases b <;> rfl

@[simp, grind =] theorem boolListToDiagram_nil : boolListToDiagram [] = ⊥ := by rfl

@[simp, grind =] theorem boolListToDiagram_cons_false (rest : List Bool) :
    boolListToDiagram (false :: rest) = boolListToDiagram rest := by rfl

@[simp, grind =] theorem boolListToDiagram_cons_true (rest : List Bool) :
    boolListToDiagram (true :: rest) =
      prependCol (rest.count false) (boolListToDiagram rest) := by rfl

private theorem boolListToDiagram_replicate_false_append (n : ℕ) (w : List Bool) :
    boolListToDiagram (List.replicate n false ++ w) = boolListToDiagram w := by
  induction n with | zero => rfl | succ _ ih => simp [List.replicate_succ, ih]

private theorem diagramToBoolList_succ_left_of_colLen_le {r c : ℕ} {μ : YoungDiagram}
    (h : μ.colLen 0 ≤ r) : diagramToBoolList (r + 1) c μ = false :: diagramToBoolList r c μ := by
  cases c with
  | zero => simp [List.replicate_succ]
  | succ _ =>
      have hsub : r + 1 - μ.colLen 0 = (r - μ.colLen 0) + 1 := by omega
      simp [diagramToBoolList_succ_right, hsub, List.replicate_succ]

/-- For every `w : List Bool`, `boolListToDiagram w` lies in
`boxDiagrams (w.count false) (w.count true)`. -/
theorem boolListToDiagram_mem_boxDiagrams (w : List Bool) :
    boolListToDiagram w ∈ boxDiagrams (w.count false) (w.count true) := by
  induction w with
  | nil => simp
  | cons b _ ih =>
      cases b
      · simpa using boxDiagrams_mono (Nat.le_succ _) le_rfl ih
      · simpa using prependCol_mem_boxDiagrams ih

/-- Decoding `diagramToBoolList r c μ` via `boolListToDiagram` recovers `μ` for
`μ ∈ boxDiagrams r c`. -/
theorem boolListToDiagram_diagramToBoolList {r c : ℕ} {μ : YoungDiagram}
    (h : μ ∈ boxDiagrams r c) : boolListToDiagram (diagramToBoolList r c μ) = μ := by
  induction c generalizing r μ with
  | zero =>
      rw [boxDiagrams_zero_right, Finset.mem_singleton] at h; subst h
      simpa using boolListToDiagram_replicate_false_append r []
  | succ _ ih =>
      have hdel := colDelete_mem_boxDiagrams h
      rw [diagramToBoolList_succ_right, boolListToDiagram_replicate_false_append,
        boolListToDiagram_cons_true, count_false_diagramToBoolList hdel, ih hdel,
        prependCol_colLen_zero_colDelete]

/-- Encoding `boolListToDiagram w` in its `(w.count false) × (w.count true)` box recovers `w`. -/
theorem diagramToBoolList_boolListToDiagram (w : List Bool) :
    diagramToBoolList (w.count false) (w.count true) (boolListToDiagram w) = w := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
      have hle := colLen_le_of_mem_boxDiagrams (boolListToDiagram_mem_boxDiagrams rest) 0
      cases b
      · simpa [diagramToBoolList_succ_left_of_colLen_le hle] using congrArg (false :: ·) ih
      · simp [diagramToBoolList_succ_right, colDelete_prependCol_of_colLen_le hle, ih]

/-- Bijection between `boxDiagrams r c` and binary words of length `r + c` with `c` `true`s. -/
def boxDiagramWordEquiv (r c : ℕ) :
    {μ // μ ∈ boxDiagrams r c} ≃ {w : List Bool // w.length = r + c ∧ w.count true = c} where
  toFun μ := ⟨diagramToBoolList r c μ.1, length_diagramToBoolList μ.2,
    count_true_diagramToBoolList r c μ.1⟩
  invFun := fun ⟨u, _, htrue⟩ ↦ ⟨boolListToDiagram u, by
    have hcnt := count_false_add_count_true u
    have hfalse : u.count false = r := by omega
    rw [← hfalse, ← htrue]; exact boolListToDiagram_mem_boxDiagrams u⟩
  left_inv μ := Subtype.ext (boolListToDiagram_diagramToBoolList μ.2)
  right_inv := fun ⟨u, _, htrue⟩ ↦ Subtype.ext (by
    dsimp only; have hcnt := count_false_add_count_true u
    have hfalse : u.count false = r := by omega
    rw [← hfalse, ← htrue]; exact diagramToBoolList_boolListToDiagram u)

@[simp] theorem boxDiagramWordEquiv_apply (r c : ℕ) (μ : {μ // μ ∈ boxDiagrams r c}) :
    (boxDiagramWordEquiv r c μ : List Bool) = diagramToBoolList r c μ.1 := by rfl

@[simp] theorem boxDiagramWordEquiv_symm_apply (r c : ℕ)
    (w : {w : List Bool // w.length = r + c ∧ w.count true = c}) :
    ((boxDiagramWordEquiv r c).symm w : YoungDiagram) = boolListToDiagram w.1 := by rfl

private theorem length_diagramToBoolList_antidiag {m : ℕ} (ℓ : Fin (m + 1))
    (μ : {μ // μ ∈ boxDiagrams (m - ℓ.1) ℓ.1}) :
    (diagramToBoolList (m - ℓ.1) ℓ.1 μ.1).length = m := by
  rw [length_diagramToBoolList μ.2]; omega

private theorem ofFn_getElem_eq_self {m : ℕ} (w : List Bool) (hw : w.length = m) :
    (List.ofFn fun i : Fin m ↦ w[i.1]'(i.2.trans_eq hw.symm)) = w :=
  List.ext_getElem (by subst hw; simp) (fun _ _ _ ↦ by simp)

private theorem getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i]'hi₁ = l₂[i]'hi₂ := by subst h; rfl

/-- Bijection between `Σ ℓ : Fin (m + 1), {μ // μ ∈ boxDiagrams (m - ℓ.1) ℓ.1}` and
`Fin m → Bool`. -/
def boxDiagramSigmaEquivVec (m : ℕ) :
    (Σ ℓ : Fin (m + 1), {μ // μ ∈ boxDiagrams (m - ℓ.1) ℓ.1}) ≃ (Fin m → Bool) where
  toFun p i := (diagramToBoolList (m - p.1.1) p.1.1 p.2.1)[i.1]'(
    i.2.trans_eq (length_diagramToBoolList_antidiag p.1 p.2).symm)
  invFun v := ⟨⟨(List.ofFn v).count true,
    Nat.lt_succ_of_le (List.count_le_length.trans_eq List.length_ofFn)⟩,
    ⟨boolListToDiagram (List.ofFn v), by
      have hcnt := count_false_add_count_true (List.ofFn v); rw [List.length_ofFn] at hcnt
      have hfalse : (List.ofFn v).count false = m - (List.ofFn v).count true := by omega
      simpa [hfalse] using boolListToDiagram_mem_boxDiagrams (List.ofFn v)⟩⟩
  left_inv := fun ⟨ℓ, μ⟩ ↦ by
    have hofFn := ofFn_getElem_eq_self _ (length_diagramToBoolList_antidiag ℓ μ)
    refine Sigma.ext (Fin.ext (by simp [hofFn])) ((Subtype.heq_iff_coe_eq ?_).mpr ?_)
    · intro x; simp [hofFn]
    · simp [hofFn, boolListToDiagram_diagramToBoolList μ.2]
  right_inv v := by
    funext i; have hcnt := count_false_add_count_true (List.ofFn v); rw [List.length_ofFn] at hcnt
    have hfalse : m - (List.ofFn v).count true = (List.ofFn v).count false := by omega
    have hw : diagramToBoolList (m - (List.ofFn v).count true) ((List.ofFn v).count true)
        (boolListToDiagram (List.ofFn v)) = List.ofFn v := by
      rw [hfalse]; exact diagramToBoolList_boolListToDiagram (List.ofFn v)
    exact (getElem_eq_of_eq hw _ (i.2.trans_eq List.length_ofFn.symm)).trans (by simp)

/-- Summing `(boxDiagrams (m - ℓ) ℓ).card` along the antidiagonal `0 ≤ ℓ ≤ m` gives `2 ^ m`. -/
theorem sum_card_boxDiagrams_antidiag (m : ℕ) :
    ∑ ℓ ∈ Finset.range (m + 1), (boxDiagrams (m - ℓ) ℓ).card = 2 ^ m := by
  have hcongr : ∀ ℓ ∈ Finset.range (m + 1), (boxDiagrams (m - ℓ) ℓ).card = m.choose ℓ :=
    fun ℓ hℓ ↦ by
      rw [card_boxDiagrams, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hℓ))]
  rw [Finset.sum_congr rfl hcongr, Nat.sum_range_choose]

/-- Concrete check of `YoungDiagram.sum_card_boxDiagrams_antidiag` at `m = 4` ($16$ diagrams). -/
theorem sum_card_boxDiagrams_antidiag_four :
    ∑ ℓ ∈ Finset.range 5, (boxDiagrams (4 - ℓ) ℓ).card = 16 := by
  simpa using sum_card_boxDiagrams_antidiag 4

/-- Evaluate a binary word `List Bool` in a semiring `A` (`true ↦ x * ·`, `false ↦ y * ·`). -/
def evalBoolList {A : Type*} [Semiring A] (x y : A) : List Bool → A
  | [] => 1
  | true :: rest => x * evalBoolList x y rest
  | false :: rest => y * evalBoolList x y rest

theorem evalBoolList_def {A : Type*} [Semiring A] (x y : A) (w : List Bool) :
    evalBoolList x y w = match w with
      | [] => 1
      | true :: rest => x * evalBoolList x y rest
      | false :: rest => y * evalBoolList x y rest := by
  cases w with | nil => rfl | cons b _ => cases b <;> rfl

@[simp, grind =] theorem evalBoolList_nil {A : Type*} [Semiring A] (x y : A) :
    evalBoolList x y [] = 1 := by rfl

@[simp, grind =] theorem evalBoolList_cons_true {A : Type*} [Semiring A] (x y : A)
    (rest : List Bool) : evalBoolList x y (true :: rest) = x * evalBoolList x y rest := by rfl

@[simp, grind =] theorem evalBoolList_cons_false {A : Type*} [Semiring A] (x y : A)
    (rest : List Bool) : evalBoolList x y (false :: rest) = y * evalBoolList x y rest := by rfl

/-- Word evaluation is a monoid homomorphism from `(List Bool, ++, [])` to `(A, *, 1)`. -/
theorem evalBoolList_append {A : Type*} [Semiring A] (x y : A) (u v : List Bool) :
    evalBoolList x y (u ++ v) = evalBoolList x y u * evalBoolList x y v := by
  induction u with | nil => simp | cons b _ ih => cases b <;> simp [ih, mul_assoc]

private theorem add_pow_eq_sum_vec_evalBoolList {A : Type*} [Semiring A] (x y : A) :
    ∀ m : ℕ, (x + y) ^ m = ∑ v : Fin m → Bool, evalBoolList x y (List.ofFn v)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ', add_mul, add_pow_eq_sum_vec_evalBoolList x y m, Finset.mul_sum,
        Finset.mul_sum]
      symm
      rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) ↦ Bool)
        (fun p : Bool × (Fin m → Bool) ↦ evalBoolList x y (List.ofFn (Fin.cons p.1 p.2)))
        (fun v ↦ evalBoolList x y (List.ofFn v)) (fun _ ↦ rfl),
        Fintype.sum_prod_type, Fintype.sum_bool]
      simp

/-- Noncommutative binomial expansion of `(x + y) ^ m` over antidiagonal bounded Young diagrams
in any semiring `A`. -/
theorem add_pow_eq_sum_boxDiagrams_evalBoolList {A : Type*} [Semiring A] (x y : A) (m : ℕ) :
    (x + y) ^ m = ∑ ℓ ∈ Finset.range (m + 1),
      ∑ μ ∈ boxDiagrams (m - ℓ) ℓ, evalBoolList x y (diagramToBoolList (m - ℓ) ℓ μ) := by
  rw [add_pow_eq_sum_vec_evalBoolList x y m,
    ← Fintype.sum_equiv (boxDiagramSigmaEquivVec m)
      (fun p ↦ evalBoolList x y (diagramToBoolList (m - p.1.1) p.1.1 p.2.1))
      (fun v ↦ evalBoolList x y (List.ofFn v))
      (fun p ↦ congrArg (evalBoolList x y)
        (ofFn_getElem_eq_self _ (length_diagramToBoolList_antidiag p.1 p.2)).symm),
    Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range
      (fun ℓ ↦ ∑ μ ∈ boxDiagrams (m - ℓ) ℓ, evalBoolList x y (diagramToBoolList (m - ℓ) ℓ μ))
      (m + 1)]
  exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_coe_sort (boxDiagrams (m - ℓ.1) ℓ.1)
    (fun μ ↦ evalBoolList x y (diagramToBoolList (m - ℓ.1) ℓ.1 μ))

end YoungDiagram
