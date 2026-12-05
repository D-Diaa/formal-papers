module

public import PaperLib.Combinatorics.SymmetricFunction.SchurQ.SkewDiagram

/-!
# Ribbon Diagrams, Block Joins, Rim-Hook Equivalence, and Composition Operations

Block-join operations (`disjointUnionCells`, `concatCells`, `nearConcatCells`), antipodal rotation,
ribbon (border strip / rim hook) diagrams bridged canonically to `YoungDiagram.IsRimHook`, the
bijection `ribbonOfComp` / `compOfRibbon` with strong compositions (`List ℕ+`), and composition
operations (`nearConcatPow`, `compOfDiagrams`, `compTranspose`, `nearConcatCompPow`, `compOfComps`).

## Main declarations

- **Diagram operations**: `singleCell`, `rowCells`, `antipodalCells`, `joinCells`,
  `disjointUnionCells`, `concatCells`, `nearConcatCells`, `isSkewDiagram_joinCells`,
  `joinCells_assoc_of_nonempty`, `antipodalCells_joinCells`, `diagramRowLens_joinCells_zero`.
- **Ribbons & rim hooks**: `IsConnectedDiagram`, `isConnectedDiagram_iff_rowOverlap`,
  `IsRibbon`, `isRibbon_skewCells_iff_isRimHook`, `isRibbon_iff_isRimHook`,
  `ribbonOfComp`, `compOfRibbon`, `ribbonOfComp_compOfRibbon`.
- **Composition operations**: `nearConcatPow`, `compOfDiagrams`, `compTranspose`,
  `compTranspose_singleton`, `compTranspose_cons_cons`, `compTranspose_replicate_one`,
  `compTranspose_ne_nil`, `compTranspose_eq_nil_iff`, `compTranspose_add_cons`,
  `compTranspose_injective`, `compWeight_compTranspose`, `nearConcatCompPow`, `compOfComps`,
  `compOfDiagrams_assoc`, `compOfComps_assoc`.
-/

@[expose] public section

namespace SchurQ
open Finset

/-! ### Diagram Operations: Row Cells, Antipodal Rotation, and Block Joins -/
section Operations
/-- Single cell diagram `{(0, 0)}`. -/
def singleCell : Finset (ℕ × ℕ) := {(0, 0)}

theorem singleCell_def : singleCell = {(0, 0)} := rfl

/-- Single horizontal row of `n` cells `{(0, 0), ..., (0, n - 1)}`. -/
def rowCells (n : ℕ) : Finset (ℕ × ℕ) := (range n).image (0, ·)

theorem rowCells_def (n : ℕ) : rowCells n = (range n).image (0, ·) := rfl

@[simp] theorem rowCells_zero : rowCells 0 = ∅ := by simp [rowCells]

@[simp] theorem rowCells_one : rowCells 1 = singleCell := by simp [rowCells, singleCell]

@[simp] theorem mem_rowCells {n : ℕ} {p : ℕ × ℕ} : p ∈ rowCells n ↔ p.1 = 0 ∧ p.2 < n := by
  simp only [rowCells, mem_image, mem_range, Prod.ext_iff]
  exact ⟨fun ⟨_, hk, h1, h2⟩ ↦ ⟨h1.symm, h2 ▸ hk⟩, fun ⟨h1, h2⟩ ↦ ⟨p.2, h2, h1.symm, rfl⟩⟩

@[simp] theorem card_rowCells (n : ℕ) : (rowCells n).card = n := by
  rw [rowCells, card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, card_range]

@[simp] theorem rowCells_nonempty_iff {n : ℕ} : (rowCells n).Nonempty ↔ 0 < n := by
  rw [← card_pos, card_rowCells]

@[simp] theorem minRow_rowCells (n : ℕ) : minRow (rowCells n) = 0 :=
  n.eq_zero_or_pos.elim (fun h ↦ by simp [h]) fun hn ↦
    minRow_eq_of_bounds (fun _ _ ↦ Nat.zero_le _) ⟨(0, 0), mem_rowCells.mpr ⟨rfl, hn⟩, rfl⟩

@[simp] theorem maxRow_rowCells (n : ℕ) : maxRow (rowCells n) = 0 :=
  n.eq_zero_or_pos.elim (fun h ↦ by simp [h]) fun hn ↦ maxRow_eq_of_bounds
    (fun _ h ↦ (mem_rowCells.mp h).1.le) ⟨(0, 0), mem_rowCells.mpr ⟨rfl, hn⟩, rfl⟩

@[simp] theorem minCol_rowCells (n : ℕ) : minCol (rowCells n) = 0 :=
  n.eq_zero_or_pos.elim (fun h ↦ by simp [h]) fun hn ↦
    minCol_eq_of_bounds (fun _ _ ↦ Nat.zero_le _) ⟨(0, 0), mem_rowCells.mpr ⟨rfl, hn⟩, rfl⟩

@[simp] theorem maxCol_rowCells (n : ℕ) : maxCol (rowCells n) = n - 1 :=
  n.eq_zero_or_pos.elim (fun h ↦ by simp [h]) fun hn ↦ maxCol_eq_of_bounds
    (fun _ h ↦ Nat.le_sub_one_of_lt (mem_rowCells.mp h).2)
    ⟨(0, n - 1), mem_rowCells.mpr ⟨rfl, by omega⟩, rfl⟩

@[simp] theorem numRows_rowCells {n : ℕ} (hn : 0 < n) : numRows (rowCells n) = 1 := by
  rw [numRows_eq_of_nonempty (rowCells_nonempty_iff.mpr hn), maxRow_rowCells, minRow_rowCells]

@[simp] theorem numCols_rowCells (n : ℕ) : numCols (rowCells n) = n := by
  rcases n.eq_zero_or_pos with rfl | hn; · simp
  rw [numCols_eq_of_nonempty (rowCells_nonempty_iff.mpr hn), maxCol_rowCells, minCol_rowCells]
  omega

@[simp] theorem normalizeCells_rowCells (n : ℕ) : IsNormalized (rowCells n) :=
  isNormalized_iff.mpr ⟨minRow_rowCells n, minCol_rowCells n⟩

@[simp] theorem isSkewDiagram_rowCells (n : ℕ) : IsSkewDiagram (rowCells n) :=
  fun _ h1 _ h3 _ _ _ _ _ ↦ by rw [mem_rowCells] at h1 h3 ⊢; omega

private lemma flattenIntList_singleton_nat {n : ℕ} (hn : 0 < n) :
    NSym.flattenIntList [(n : ℤ)] = [Nat.toPNat n hn] := by
  rw [NSym.flattenIntList_cons_pos (by omega : (0 : ℤ) < n), NSym.flattenIntList_nil]; rfl

@[simp] theorem diagramRowLens_rowCells (a : ℕ+) : diagramRowLens (rowCells a.val) = [a] := by
  have hrc : rowCount (rowCells a.val) 0 = a.val := by
    rw [rowCount_def, filter_true_of_mem fun _ hp ↦ (mem_rowCells.mp hp).1, card_rowCells]
  rw [diagramRowLens_def, maxRow_rowCells]
  change NSym.flattenIntList [(rowCount (rowCells a.val) 0 : ℤ)] = [a]
  rw [hrc, flattenIntList_singleton_nat a.pos]; rfl

/-- Antipodal ($180^\circ$) rotation of a cell set `D` inside its bounding box. -/
def antipodalCells (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  D.image fun p ↦ (maxRow D - p.1, maxCol D - p.2)

theorem antipodalCells_def (D : Finset (ℕ × ℕ)) :
    antipodalCells D = D.image fun p ↦ (maxRow D - p.1, maxCol D - p.2) := rfl

@[simp] theorem antipodalCells_empty : antipodalCells ∅ = ∅ := by simp [antipodalCells]

@[simp] theorem antipodalCells_nonempty_iff {D : Finset (ℕ × ℕ)} :
    (antipodalCells D).Nonempty ↔ D.Nonempty := image_nonempty

theorem mem_antipodalCells {D : Finset (ℕ × ℕ)} {p : ℕ × ℕ} : p ∈ antipodalCells D ↔
    p.1 ≤ maxRow D ∧ p.2 ≤ maxCol D ∧ (maxRow D - p.1, maxCol D - p.2) ∈ D := by
  simp only [antipodalCells, mem_image, Prod.ext_iff]
  refine ⟨fun ⟨q, hq, _, _⟩ ↦ ?_, fun ⟨_, _, h⟩ ↦ ⟨_, h, by dsimp; omega, by dsimp; omega⟩⟩
  have := le_maxRow hq; have := le_maxCol hq
  exact ⟨by omega, by omega, by convert hq using 1; exact Prod.ext (by omega) (by omega)⟩
section AntipodalExplicit
variable (D : Finset (ℕ × ℕ))
@[simp] theorem card_antipodalCells : (antipodalCells D).card = D.card :=
  card_image_of_injOn fun _ h1 _ h2 he ↦ by
    have := le_maxRow h1; have := le_maxCol h1; have := le_maxRow h2; have := le_maxCol h2
    have := congrArg Prod.fst he; have := congrArg Prod.snd he; exact Prod.ext (by omega) (by omega)

theorem transposeCells_antipodalCells :
    transposeCells (antipodalCells D) = antipodalCells (transposeCells D) := by
  ext ⟨i, j⟩; simp only [mem_transposeCells, mem_antipodalCells, maxRow_transposeCells,
    maxCol_transposeCells, Prod.swap_prod_mk]; tauto

@[simp] theorem minRow_antipodalCells : minRow (antipodalCells D) = 0 := by
  rcases D.eq_empty_or_nonempty with rfl | hne; · simp
  obtain ⟨q, hq, hqr⟩ := exists_mem_maxRow hne
  exact minRow_eq_of_bounds (fun _ _ ↦ Nat.zero_le _) ⟨(0, maxCol D - q.2), mem_antipodalCells.mpr
    ⟨Nat.zero_le _, Nat.sub_le _ _,
      by have := le_maxCol hq; rwa [Nat.sub_zero, Nat.sub_sub_self this, ← hqr]⟩, rfl⟩

@[simp] theorem maxRow_antipodalCells : maxRow (antipodalCells D) = maxRow D - minRow D := by
  rcases D.eq_empty_or_nonempty with rfl | hne; · simp
  obtain ⟨q, hq, hqr⟩ := exists_mem_minRow hne
  refine maxRow_eq_of_bounds (fun _ hp ↦ ?_) ⟨(maxRow D - minRow D, maxCol D - q.2), ?_, rfl⟩
  · rcases mem_antipodalCells.mp hp with ⟨_, _, hq'⟩; have := minRow_le hq'; omega
  · have := minRow_le_maxRow D; have := le_maxCol hq
    exact mem_antipodalCells.mpr ⟨Nat.sub_le _ _, Nat.sub_le _ _,
      by rw [Nat.sub_sub_self this, Nat.sub_sub_self ‹_ ≤ _›, ← hqr]; exact hq⟩

@[simp] theorem minCol_antipodalCells : minCol (antipodalCells D) = 0 := by
  rw [← minRow_transposeCells, transposeCells_antipodalCells, minRow_antipodalCells]

@[simp] theorem maxCol_antipodalCells : maxCol (antipodalCells D) = maxCol D - minCol D := by
  rw [← maxRow_transposeCells, transposeCells_antipodalCells, maxRow_antipodalCells,
    maxRow_transposeCells, minRow_transposeCells]

@[simp] theorem numRows_antipodalCells : numRows (antipodalCells D) = numRows D := by
  rcases D.eq_empty_or_nonempty with rfl | h; · simp
  rw [numRows_eq_of_nonempty (antipodalCells_nonempty_iff.mpr h), numRows_eq_of_nonempty h,
    maxRow_antipodalCells, minRow_antipodalCells]; omega

@[simp] theorem numCols_antipodalCells : numCols (antipodalCells D) = numCols D := by
  rw [← numRows_transposeCells, transposeCells_antipodalCells, numRows_antipodalCells,
    numRows_transposeCells]

@[simp] theorem normalizeCells_antipodalCells : IsNormalized (antipodalCells D) :=
  isNormalized_iff.mpr ⟨minRow_antipodalCells D, minCol_antipodalCells D⟩

@[simp] theorem antipodalCells_normalizeCells :
    antipodalCells (normalizeCells D) = antipodalCells D := by
  rcases D.eq_empty_or_nonempty with rfl | h; · simp
  ext ⟨i, j⟩
  simp only [mem_antipodalCells, maxRow_normalizeCells, maxCol_normalizeCells, mem_normalizeCells]
  have := minRow_le_maxRow D; have := minCol_le_maxCol D
  refine ⟨fun ⟨_, _, hm⟩ ↦ ⟨by omega, by omega, ?_⟩, fun ⟨_, _, hm⟩ ↦ ?_⟩
  · convert hm using 1; exact Prod.ext (by omega) (by omega)
  · have := minRow_le hm; have := minCol_le hm
    exact ⟨by omega, by omega, by convert hm using 1; exact Prod.ext (by omega) (by omega)⟩

@[simp] theorem antipodalCells_antipodalCells :
    antipodalCells (antipodalCells D) = normalizeCells D := by
  rcases D.eq_empty_or_nonempty with rfl | h; · simp
  ext ⟨i, j⟩
  simp only [mem_antipodalCells, maxRow_antipodalCells, maxCol_antipodalCells, mem_normalizeCells]
  have := minRow_le_maxRow D; have := minCol_le_maxCol D
  refine ⟨fun ⟨_, _, _, _, hm⟩ ↦ by convert hm using 1; exact Prod.ext (by omega) (by omega),
    fun hm ↦ ?_⟩
  have := le_maxRow hm; have := le_maxCol hm
  exact ⟨by omega, by omega, by omega, by omega,
    by convert hm using 1; exact Prod.ext (by omega) (by omega)⟩

theorem isSkewDiagram_antipodalCells (hD : IsSkewDiagram D) : IsSkewDiagram (antipodalCells D) :=
  fun _ h1 _ h3 _ _ _ _ _ ↦ by
    rcases mem_antipodalCells.mp h1 with ⟨_, _, h1'⟩
    rcases mem_antipodalCells.mp h3 with ⟨_, _, h3'⟩
    exact mem_antipodalCells.mpr ⟨by omega, by omega,
      hD _ h3' _ h1' _ (by omega) (by omega) (by omega) (by omega)⟩
end AntipodalExplicit
@[simp] theorem antipodalCells_rowCells (n : ℕ) : antipodalCells (rowCells n) = rowCells n := by
  ext ⟨i, j⟩; simp only [mem_antipodalCells, maxRow_rowCells, maxCol_rowCells, mem_rowCells]; omega

/-- Unified normalized block-join placing `D₁` north-east of `D₂` with row overlap `dr` and column
overlap `dc` (`0, 0` = `⊕`; `0, 1` = `·`; `1, 0` = `⊙`). -/
def joinCells (dr dc : ℕ) (D₁ D₂ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  if D₁ = ∅ then normalizeCells D₂ else if D₂ = ∅ then normalizeCells D₁ else
    shiftCells 0 (numCols D₂ - dc) (normalizeCells D₁) ∪
      shiftCells (numRows D₁ - dr) 0 (normalizeCells D₂)

theorem joinCells_def (dr dc : ℕ) (D₁ D₂ : Finset (ℕ × ℕ)) :
    joinCells dr dc D₁ D₂ = if D₁ = ∅ then normalizeCells D₂ else if D₂ = ∅ then normalizeCells D₁
      else shiftCells 0 (numCols D₂ - dc) (normalizeCells D₁) ∪
        shiftCells (numRows D₁ - dr) 0 (normalizeCells D₂) := rfl

@[simp] theorem joinCells_empty_left (dr dc : ℕ) (D : Finset (ℕ × ℕ)) :
    joinCells dr dc ∅ D = normalizeCells D := by simp [joinCells]

@[simp] theorem joinCells_empty_right (dr dc : ℕ) (D : Finset (ℕ × ℕ)) :
    joinCells dr dc D ∅ = normalizeCells D := by
  rcases D.eq_empty_or_nonempty with rfl | h <;> [simp [joinCells]; simp [joinCells, h.ne_empty]]

theorem joinCells_of_nonempty {dr dc : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)}
    (h1 : D₁.Nonempty) (h2 : D₂.Nonempty) : joinCells dr dc D₁ D₂ =
    shiftCells 0 (numCols D₂ - dc) (normalizeCells D₁) ∪
      shiftCells (numRows D₁ - dr) 0 (normalizeCells D₂) := by
  simp [joinCells, h1.ne_empty, h2.ne_empty]

@[simp] theorem joinCells_normalize_left (dr dc : ℕ) (D₁ D₂ : Finset (ℕ × ℕ)) :
    joinCells dr dc (normalizeCells D₁) D₂ = joinCells dr dc D₁ D₂ := by
  rcases D₁.eq_empty_or_nonempty with rfl | h1; · simp
  rcases D₂.eq_empty_or_nonempty with rfl | h2 <;> [simp; simp [joinCells_of_nonempty, h1, h2]]

@[simp] theorem joinCells_normalize_right (dr dc : ℕ) (D₁ D₂ : Finset (ℕ × ℕ)) :
    joinCells dr dc D₁ (normalizeCells D₂) = joinCells dr dc D₁ D₂ := by
  rcases D₁.eq_empty_or_nonempty with rfl | h1; · simp
  rcases D₂.eq_empty_or_nonempty with rfl | h2 <;> [simp; simp [joinCells_of_nonempty, h1, h2]]

@[simp] theorem joinCells_nonempty_iff {dr dc : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} :
    (joinCells dr dc D₁ D₂).Nonempty ↔ D₁.Nonempty ∨ D₂.Nonempty := by
  rcases D₁.eq_empty_or_nonempty with rfl | h1; · simp
  rcases D₂.eq_empty_or_nonempty with rfl | h2 <;>
    [simp [h1]; simp [joinCells_of_nonempty, h1, h2]]

theorem transposeCells_joinCells (dr dc : ℕ) (D₁ D₂ : Finset (ℕ × ℕ)) :
    transposeCells (joinCells dr dc D₁ D₂) =
      joinCells dc dr (transposeCells D₂) (transposeCells D₁) := by
  rcases D₁.eq_empty_or_nonempty with rfl | h1; · simp [transposeCells_normalizeCells]
  rcases D₂.eq_empty_or_nonempty with rfl | h2; · simp [transposeCells_normalizeCells]
  rw [joinCells_of_nonempty h1 h2, joinCells_of_nonempty (transposeCells_nonempty_iff.mpr h2)
    (transposeCells_nonempty_iff.mpr h1), transposeCells_union, union_comm,
    transposeCells_shiftCells, transposeCells_shiftCells, transposeCells_normalizeCells,
    transposeCells_normalizeCells, numRows_transposeCells, numCols_transposeCells]

theorem disjoint_joinCells {dr dc : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} (h : dr = 0 ∨ dc = 0)
    (h1 : D₁.Nonempty) (h2 : D₂.Nonempty) :
    Disjoint (shiftCells 0 (numCols D₂ - dc) (normalizeCells D₁))
      (shiftCells (numRows D₁ - dr) 0 (normalizeCells D₂)) :=
  disjoint_left.mpr fun _ hp1 hp2 ↦ by
    rcases mem_shiftCells.mp hp1 with ⟨a, ha, ha1, ha2⟩
    rcases mem_shiftCells.mp hp2 with ⟨b, hb, hb1, hb2⟩
    have := le_maxRow ha; rw [maxRow_normalizeCells] at this
    have := le_maxCol hb; rw [maxCol_normalizeCells] at this
    rw [numRows_eq_of_nonempty h1] at hb1; rw [numCols_eq_of_nonempty h2] at ha2
    rcases h with rfl | rfl <;> omega

theorem card_joinCells {dr dc : ℕ} (h : dr = 0 ∨ dc = 0) (D₁ D₂ : Finset (ℕ × ℕ)) :
    (joinCells dr dc D₁ D₂).card = D₁.card + D₂.card := by
  rcases D₁.eq_empty_or_nonempty with rfl | h1; · simp
  rcases D₂.eq_empty_or_nonempty with rfl | h2; · simp
  rw [joinCells_of_nonempty h1 h2, card_union_of_disjoint (disjoint_joinCells h h1 h2),
    card_shiftCells, card_shiftCells, card_normalizeCells, card_normalizeCells]

theorem minRow_joinCells {dr dc : ℕ} (D₁ D₂ : Finset (ℕ × ℕ)) :
    minRow (joinCells dr dc D₁ D₂) = 0 := by
  rcases D₁.eq_empty_or_nonempty with rfl | h1; · simp
  rcases D₂.eq_empty_or_nonempty with rfl | h2; · simp
  obtain ⟨q, hq, hqr⟩ := exists_mem_minRow (normalizeCells_nonempty_iff.mpr h1)
  rw [minRow_normalizeCells] at hqr
  exact minRow_eq_of_bounds (fun _ _ ↦ Nat.zero_le _) ⟨(q.1, q.2 + (numCols D₂ - dc)), by
    rw [joinCells_of_nonempty h1 h2]; exact mem_union_left _ (mem_shiftCells.mpr ⟨q, hq, rfl, rfl⟩),
    hqr⟩

theorem minCol_joinCells {dr dc : ℕ} (D₁ D₂ : Finset (ℕ × ℕ)) :
    minCol (joinCells dr dc D₁ D₂) = 0 := by
  rw [← minRow_transposeCells, transposeCells_joinCells, minRow_joinCells]

@[simp] theorem normalizeCells_joinCells (dr dc : ℕ) (D₁ D₂ : Finset (ℕ × ℕ)) :
    IsNormalized (joinCells dr dc D₁ D₂) :=
  isNormalized_iff.mpr ⟨minRow_joinCells D₁ D₂, minCol_joinCells D₁ D₂⟩

theorem maxRow_joinCells {dr dc : ℕ} (hdr : dr ≤ 1) {D₁ D₂ : Finset (ℕ × ℕ)}
    (h1 : D₁.Nonempty) (h2 : D₂.Nonempty) :
    maxRow (joinCells dr dc D₁ D₂) = numRows D₁ + numRows D₂ - dr - 1 := by
  have := numRows_eq_of_nonempty h1; have := numRows_eq_of_nonempty h2
  obtain ⟨q, hq, hqr⟩ := exists_mem_maxRow (normalizeCells_nonempty_iff.mpr h2)
  rw [maxRow_normalizeCells] at hqr
  refine maxRow_eq_of_bounds (fun _ hp ↦ ?_) ⟨(q.1 + (numRows D₁ - dr), q.2), ?_, by dsimp; omega⟩
  · rw [joinCells_of_nonempty h1 h2, mem_union] at hp
    rcases hp with hp | hp <;> rcases mem_shiftCells.mp hp with ⟨a, ha, _, _⟩ <;>
      (have := le_maxRow ha; rw [maxRow_normalizeCells] at this; omega)
  · rw [joinCells_of_nonempty h1 h2]; exact mem_union_right _ (mem_shiftCells.mpr ⟨q, hq, rfl, rfl⟩)

theorem maxCol_joinCells {dr dc : ℕ} (hdc : dc ≤ 1) {D₁ D₂ : Finset (ℕ × ℕ)}
    (h1 : D₁.Nonempty) (h2 : D₂.Nonempty) :
    maxCol (joinCells dr dc D₁ D₂) = numCols D₁ + numCols D₂ - dc - 1 := by
  rw [← maxRow_transposeCells, transposeCells_joinCells,
    maxRow_joinCells hdc (transposeCells_nonempty_iff.mpr h2) (transposeCells_nonempty_iff.mpr h1),
    numRows_transposeCells, numRows_transposeCells]; omega

theorem numRows_joinCells {dr dc : ℕ} (hdr : dr ≤ 1) {D₁ D₂ : Finset (ℕ × ℕ)}
    (h1 : D₁.Nonempty) (h2 : D₂.Nonempty) :
    numRows (joinCells dr dc D₁ D₂) = numRows D₁ + numRows D₂ - dr := by
  have := numRows_pos h1; have := numRows_pos h2
  rw [numRows_eq_of_nonempty (joinCells_nonempty_iff.mpr (.inl h1)),
    maxRow_joinCells hdr h1 h2, minRow_joinCells]; omega

theorem numCols_joinCells {dr dc : ℕ} (hdc : dc ≤ 1) {D₁ D₂ : Finset (ℕ × ℕ)}
    (h1 : D₁.Nonempty) (h2 : D₂.Nonempty) :
    numCols (joinCells dr dc D₁ D₂) = numCols D₁ + numCols D₂ - dc := by
  rw [← numRows_transposeCells, transposeCells_joinCells,
    numRows_joinCells hdc (transposeCells_nonempty_iff.mpr h2) (transposeCells_nonempty_iff.mpr h1),
    numRows_transposeCells, numRows_transposeCells]; omega

private lemma isSkewDiagram_joinCells_zero_row {dc : ℕ} (hdc : dc ≤ 1) {D₁ D₂ : Finset (ℕ × ℕ)}
    (h1 : IsSkewDiagram D₁) (h2 : IsSkewDiagram D₂) : IsSkewDiagram (joinCells 0 dc D₁ D₂) := by
  rcases D₁.eq_empty_or_nonempty with rfl | hne1; · simpa using isSkewDiagram_normalizeCells h2
  rcases D₂.eq_empty_or_nonempty with rfl | hne2; · simpa using isSkewDiagram_normalizeCells h1
  have hA := isSkewDiagram_normalizeCells h1; have hB := isSkewDiagram_normalizeCells h2
  have hAr := numRows_eq_of_nonempty hne1; have hBc := numCols_eq_of_nonempty hne2
  rw [joinCells_of_nonempty hne1 hne2]; intro p₁ hp1 p₃ hp3 p₂ hr1 hr2 hc1 hc2
  rcases mem_union.mp hp1 with h1a | h1b <;> rcases mem_union.mp hp3 with h3a | h3b
  · exact mem_union_left _ (isSkewDiagram_shiftCells hA p₁ h1a p₃ h3a p₂ hr1 hr2 hc1 hc2)
  · rcases mem_shiftCells.mp h1a with ⟨a, ha, _, _⟩; rcases mem_shiftCells.mp h3b with ⟨b, hb, _, _⟩
    have := le_maxRow ha; rw [maxRow_normalizeCells] at this
    have := le_maxCol hb; rw [maxCol_normalizeCells] at this
    have hmc2 := maxCol_normalizeCells D₂
    by_cases hrow : p₂.1 < numRows D₁
    · exact mem_union_left _ (mem_shiftCells.mpr ⟨(p₂.1, 0), hA a ha _
        (maxRow_minCol_mem hA (normalizeCells_nonempty_iff.mpr hne1)) _ (by omega)
        (by rw [maxRow_normalizeCells]; omega) (by omega) (by rw [minCol_normalizeCells]),
        rfl, by dsimp; omega⟩)
    · exact mem_union_right _ (mem_shiftCells.mpr ⟨(p₂.1 - numRows D₁, maxCol (normalizeCells D₂)),
        hB _ (minRow_maxCol_mem hB (normalizeCells_nonempty_iff.mpr hne2)) b hb _
        (by rw [minRow_normalizeCells]; exact Nat.zero_le _) (by omega) le_rfl (by omega),
        by dsimp; omega, by dsimp; omega⟩)
  · rcases mem_shiftCells.mp h1b with ⟨_, _, _, _⟩; rcases mem_shiftCells.mp h3a with ⟨a, ha, _, _⟩
    have := le_maxRow ha; rw [maxRow_normalizeCells] at this; omega
  · exact mem_union_right _ (isSkewDiagram_shiftCells hB p₁ h1b p₃ h3b p₂ hr1 hr2 hc1 hc2)

/-- Block-join preserves `IsSkewDiagram` for `(dr, dc) ∈ {(0, 0), (0, 1), (1, 0)}`. -/
theorem isSkewDiagram_joinCells {dr dc : ℕ} (h : (dr = 0 ∧ dc ≤ 1) ∨ (dr = 1 ∧ dc = 0))
    {D₁ D₂ : Finset (ℕ × ℕ)} (h1 : IsSkewDiagram D₁) (h2 : IsSkewDiagram D₂) :
    IsSkewDiagram (joinCells dr dc D₁ D₂) := by
  rcases h with ⟨rfl, hdc⟩ | ⟨rfl, rfl⟩
  · exact isSkewDiagram_joinCells_zero_row hdc h1 h2
  · rw [← transposeCells_transposeCells (joinCells 1 0 D₁ D₂), transposeCells_joinCells]
    exact isSkewDiagram_transposeCells (isSkewDiagram_joinCells_zero_row le_rfl
      (isSkewDiagram_transposeCells h2) (isSkewDiagram_transposeCells h1))

/-- Mutual associativity of `joinCells` for nonempty diagrams when row and column overlaps are at
most `1`. -/
theorem joinCells_assoc_of_nonempty {r₁ c₁ r₂ c₂ : ℕ} (hr1 : r₁ ≤ 1) (hc1 : c₁ ≤ 1)
    (hr2 : r₂ ≤ 1) (hc2 : c₂ ≤ 1) {D₁ D₂ D₃ : Finset (ℕ × ℕ)}
    (h1 : D₁.Nonempty) (h2 : D₂.Nonempty) (h3 : D₃.Nonempty) :
    joinCells r₂ c₂ (joinCells r₁ c₁ D₁ D₂) D₃ = joinCells r₁ c₁ D₁ (joinCells r₂ c₂ D₂ D₃) := by
  have := numRows_pos h1; have := numRows_pos h2; have := numCols_pos h2; have := numCols_pos h3
  rw [joinCells_of_nonempty (joinCells_nonempty_iff.mpr (.inl h1)) h3,
    joinCells_of_nonempty h1 (joinCells_nonempty_iff.mpr (.inl h2)),
    normalizeCells_joinCells, normalizeCells_joinCells, numRows_joinCells hr1 h1 h2,
    numCols_joinCells hc2 h2 h3, joinCells_of_nonempty h1 h2, joinCells_of_nonempty h2 h3,
    shiftCells_union, shiftCells_union, shiftCells_shiftCells, shiftCells_shiftCells,
    shiftCells_shiftCells, shiftCells_shiftCells, union_assoc]
  simp only [zero_add, add_zero]; congr 1; · congr 1; omega
  · congr 1; congr 1; omega

private lemma antipodalCells_shift_iff {A : Finset (ℕ × ℕ)} {mr mc r c r' c' i j : ℕ}
    (hr : r' + (maxRow A - minRow A + r) = mr) (hc : c' + (maxCol A - minCol A + c) = mc) :
    (i ≤ mr ∧ j ≤ mc ∧ (mr - i, mc - j) ∈ shiftCells r c (normalizeCells A)) ↔
      (i, j) ∈ shiftCells r' c' (antipodalCells A) := by
  simp only [mem_shiftCells, mem_normalizeCells, mem_antipodalCells]
  refine ⟨fun ⟨_, _, q, hq, _, _⟩ ↦ ?_, fun ⟨q, ⟨_, _, hq⟩, _, _⟩ ↦ ?_⟩
  · have := le_maxRow hq; have := le_maxCol hq; have := minRow_le hq; have := minCol_le hq
    exact ⟨(maxRow A - (q.1 + minRow A), maxCol A - (q.2 + minCol A)), ⟨Nat.sub_le _ _,
      Nat.sub_le _ _, by rwa [Nat.sub_sub_self (le_maxRow hq), Nat.sub_sub_self (le_maxCol hq)]⟩,
      by dsimp; omega, by dsimp; omega⟩
  · have := minRow_le hq; have := minCol_le hq
    exact ⟨by omega, by omega, (maxRow A - q.1 - minRow A, maxCol A - q.2 - minCol A),
      by convert hq using 1; exact Prod.ext (by omega) (by omega), by dsimp; omega, by dsimp; omega⟩

/-- Antipodal rotation reverses arguments of `joinCells` when `dr, dc ≤ 1`. -/
theorem antipodalCells_joinCells {dr dc : ℕ} (hdr : dr ≤ 1) (hdc : dc ≤ 1)
    (D₁ D₂ : Finset (ℕ × ℕ)) : antipodalCells (joinCells dr dc D₁ D₂) =
      joinCells dr dc (antipodalCells D₂) (antipodalCells D₁) := by
  rcases D₁.eq_empty_or_nonempty with rfl | h1; · simp
  rcases D₂.eq_empty_or_nonempty with rfl | h2; · simp
  have := numRows_eq_of_nonempty h1; have := numRows_eq_of_nonempty h2
  have := numCols_eq_of_nonempty h1; have := numCols_eq_of_nonempty h2; ext ⟨i, j⟩
  rw [mem_antipodalCells, maxRow_joinCells hdr h1 h2, maxCol_joinCells hdc h1 h2,
    joinCells_of_nonempty h1 h2, joinCells_of_nonempty (antipodalCells_nonempty_iff.mpr h2)
      (antipodalCells_nonempty_iff.mpr h1), mem_union, mem_union, numRows_antipodalCells,
    numCols_antipodalCells, normalizeCells_antipodalCells, normalizeCells_antipodalCells,
    and_or_left, and_or_left, or_comm]
  exact or_congr (antipodalCells_shift_iff (by omega) (by omega))
    (antipodalCells_shift_iff (by omega) (by omega))

/-- Disjoint union `D₁ ⊕ D₂`: `D₁` strictly north-east of `D₂`. -/
abbrev disjointUnionCells (D₁ D₂ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := joinCells 0 0 D₁ D₂

/-- Concatenation `D₁ · D₂`: `D₁` moved one column west from `D₁ ⊕ D₂`. -/
abbrev concatCells (D₁ D₂ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := joinCells 0 1 D₁ D₂

/-- Near concatenation `D₁ ⊙ D₂`: `D₁` moved one row south from `D₁ ⊕ D₂`. -/
abbrev nearConcatCells (D₁ D₂ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := joinCells 1 0 D₁ D₂

private lemma joinCells_assoc_mid {r₁ c₁ r₂ c₂ : ℕ} (hr1 : r₁ ≤ 1) (hc1 : c₁ ≤ 1) (hr2 : r₂ ≤ 1)
    (hc2 : c₂ ≤ 1) {D₁ D₂ D₃ : Finset (ℕ × ℕ)} (h2 : D₂.Nonempty) :
    joinCells r₂ c₂ (joinCells r₁ c₁ D₁ D₂) D₃ = joinCells r₁ c₁ D₁ (joinCells r₂ c₂ D₂ D₃) := by
  rcases D₁.eq_empty_or_nonempty with rfl | h1; · simp
  rcases D₃.eq_empty_or_nonempty with rfl | h3; · simp
  exact joinCells_assoc_of_nonempty hr1 hc1 hr2 hc2 h1 h2 h3

private lemma joinCells_assoc_same {r c : ℕ} (hr : r ≤ 1) (hc : c ≤ 1) (D₁ D₂ D₃ : Finset (ℕ × ℕ)) :
    joinCells r c (joinCells r c D₁ D₂) D₃ = joinCells r c D₁ (joinCells r c D₂ D₃) :=
  D₂.eq_empty_or_nonempty.elim (fun h ↦ by simp [h]) (joinCells_assoc_mid hr hc hr hc)
section JoinCorollaries
variable (D₁ D₂ D₃ : Finset (ℕ × ℕ))
theorem isSkewDiagram_disjointUnionCells {D₁ D₂} (h1 : IsSkewDiagram D₁) (h2 : IsSkewDiagram D₂) :
    IsSkewDiagram (disjointUnionCells D₁ D₂) :=
  isSkewDiagram_joinCells (.inl ⟨rfl, Nat.zero_le _⟩) h1 h2

theorem isSkewDiagram_concatCells {D₁ D₂} (h1 : IsSkewDiagram D₁) (h2 : IsSkewDiagram D₂) :
    IsSkewDiagram (concatCells D₁ D₂) := isSkewDiagram_joinCells (.inl ⟨rfl, le_rfl⟩) h1 h2

theorem isSkewDiagram_nearConcatCells {D₁ D₂} (h1 : IsSkewDiagram D₁) (h2 : IsSkewDiagram D₂) :
    IsSkewDiagram (nearConcatCells D₁ D₂) := isSkewDiagram_joinCells (.inr ⟨rfl, rfl⟩) h1 h2

theorem card_disjointUnionCells : (disjointUnionCells D₁ D₂).card = D₁.card + D₂.card :=
  card_joinCells (.inl rfl) D₁ D₂

theorem card_concatCells : (concatCells D₁ D₂).card = D₁.card + D₂.card :=
  card_joinCells (.inl rfl) D₁ D₂

theorem card_nearConcatCells : (nearConcatCells D₁ D₂).card = D₁.card + D₂.card :=
  card_joinCells (.inr rfl) D₁ D₂

theorem transposeCells_disjointUnionCells : transposeCells (disjointUnionCells D₁ D₂) =
    disjointUnionCells (transposeCells D₂) (transposeCells D₁) := transposeCells_joinCells 0 0 D₁ D₂

theorem transposeCells_concatCells : transposeCells (concatCells D₁ D₂) =
    nearConcatCells (transposeCells D₂) (transposeCells D₁) := transposeCells_joinCells 0 1 D₁ D₂

theorem transposeCells_nearConcatCells : transposeCells (nearConcatCells D₁ D₂) =
    concatCells (transposeCells D₂) (transposeCells D₁) := transposeCells_joinCells 1 0 D₁ D₂

theorem antipodalCells_disjointUnionCells : antipodalCells (disjointUnionCells D₁ D₂) =
    disjointUnionCells (antipodalCells D₂) (antipodalCells D₁) :=
  antipodalCells_joinCells (Nat.zero_le _) (Nat.zero_le _) D₁ D₂

theorem antipodalCells_concatCells : antipodalCells (concatCells D₁ D₂) =
    concatCells (antipodalCells D₂) (antipodalCells D₁) :=
  antipodalCells_joinCells (Nat.zero_le _) le_rfl D₁ D₂

theorem antipodalCells_nearConcatCells : antipodalCells (nearConcatCells D₁ D₂) =
    nearConcatCells (antipodalCells D₂) (antipodalCells D₁) :=
  antipodalCells_joinCells le_rfl (Nat.zero_le _) D₁ D₂

/-- Disjoint union `⊕` of diagrams is associative. -/
theorem disjointUnionCells_assoc : disjointUnionCells (disjointUnionCells D₁ D₂) D₃ =
    disjointUnionCells D₁ (disjointUnionCells D₂ D₃) :=
  joinCells_assoc_same (Nat.zero_le _) (Nat.zero_le _) D₁ D₂ D₃

/-- Concatenation `·` of diagrams is associative. -/
theorem concatCells_assoc : concatCells (concatCells D₁ D₂) D₃ =
    concatCells D₁ (concatCells D₂ D₃) := joinCells_assoc_same (Nat.zero_le _) le_rfl D₁ D₂ D₃

/-- Near concatenation `⊙` of diagrams is associative. -/
theorem nearConcatCells_assoc : nearConcatCells (nearConcatCells D₁ D₂) D₃ =
    nearConcatCells D₁ (nearConcatCells D₂ D₃) :=
  joinCells_assoc_same le_rfl (Nat.zero_le _) D₁ D₂ D₃

/-- Mutual associativity `(D₁ · D₂) ⊙ D₃ = D₁ · (D₂ ⊙ D₃)` when `D₂` is nonempty. -/
theorem concatCells_nearConcatCells_assoc {D₁ D₂ D₃} (h2 : D₂.Nonempty) :
    nearConcatCells (concatCells D₁ D₂) D₃ = concatCells D₁ (nearConcatCells D₂ D₃) :=
  joinCells_assoc_mid (Nat.zero_le _) le_rfl le_rfl (Nat.zero_le _) h2

/-- Mutual associativity `(D₁ ⊙ D₂) · D₃ = D₁ ⊙ (D₂ · D₃)` when `D₂` is nonempty. -/
theorem nearConcatCells_concatCells_assoc {D₁ D₂ D₃} (h2 : D₂.Nonempty) :
    concatCells (nearConcatCells D₁ D₂) D₃ = nearConcatCells D₁ (concatCells D₂ D₃) :=
  joinCells_assoc_mid le_rfl (Nat.zero_le _) (Nat.zero_le _) le_rfl h2
end JoinCorollaries
/-- Row-length composition of a zero-row-overlap block join is list concatenation. -/
theorem diagramRowLens_joinCells_zero (dc : ℕ) (D₁ D₂ : Finset (ℕ × ℕ)) :
    diagramRowLens (joinCells 0 dc D₁ D₂) = diagramRowLens D₁ ++ diagramRowLens D₂ := by
  rcases D₁.eq_empty_or_nonempty with rfl | h1; · simp
  rcases D₂.eq_empty_or_nonempty with rfl | h2; · simp
  have hr1 := numRows_eq_of_nonempty h1; have hr2 := numRows_eq_of_nonempty h2
  set S₁ := shiftCells 0 (numCols D₂ - dc) (normalizeCells D₁)
  set S₂ := shiftCells (numRows D₁ - 0) 0 (normalizeCells D₂)
  have hd : Disjoint S₁ S₂ := disjoint_joinCells (dc := dc) (.inl rfl) h1 h2
  rw [diagramRowLens_def, maxRow_joinCells (Nat.zero_le _) h1 h2,
    show numRows D₁ + numRows D₂ - 0 - 1 + 1 = numRows D₁ + numRows D₂ by omega,
    List.range_add, List.map_append, NSym.flattenIntList_append, joinCells_of_nonempty h1 h2]
  have hL : ((List.range (numRows D₁)).map fun i ↦ (rowCount (S₁ ∪ S₂) i : ℤ)) =
      (List.range (maxRow (normalizeCells D₁) + 1)).map
        fun i ↦ (rowCount (normalizeCells D₁) i : ℤ) := by
    rw [maxRow_normalizeCells, show maxRow D₁ - minRow D₁ + 1 = numRows D₁ by omega]
    refine List.map_congr_left fun i hi ↦ ?_; rw [List.mem_range] at hi
    rw [rowCount_union_of_disjoint hd, rowCount_shiftCells, rowCount_shiftCells,
      ite_eq_right (by omega : ¬ numRows D₁ - 0 ≤ i)]; simp
  have hR : (((List.range (numRows D₂)).map (numRows D₁ + ·)).map
        fun i ↦ (rowCount (S₁ ∪ S₂) i : ℤ)) =
      (List.range (maxRow (normalizeCells D₂) + 1)).map
        fun i ↦ (rowCount (normalizeCells D₂) i : ℤ) := by
    rw [maxRow_normalizeCells, show maxRow D₂ - minRow D₂ + 1 = numRows D₂ by omega, List.map_map]
    refine List.map_congr_left fun i hi ↦ ?_; rw [List.mem_range] at hi
    have h0 : rowCount S₁ (numRows D₁ + i) = 0 := rowCount_eq_zero_of_maxRow_lt <| by
      rw [maxRow_shiftCells (normalizeCells_nonempty_iff.mpr h1), maxRow_normalizeCells]; omega
    simp only [Function.comp_apply, rowCount_union_of_disjoint hd, h0, zero_add]; dsimp only [S₂]
    rw [rowCount_shiftCells, ite_eq_left (by omega : numRows D₁ - 0 ≤ numRows D₁ + i)]; simp
  change NSym.flattenIntList _ ++ NSym.flattenIntList _ = _
  rw [hL, hR, ← diagramRowLens_def (normalizeCells D₁), ← diagramRowLens_def (normalizeCells D₂)]
  simp

@[simp] theorem diagramRowLens_disjointUnionCells (D₁ D₂ : Finset (ℕ × ℕ)) :
    diagramRowLens (disjointUnionCells D₁ D₂) = diagramRowLens D₁ ++ diagramRowLens D₂ :=
  diagramRowLens_joinCells_zero 0 D₁ D₂

@[simp] theorem diagramRowLens_concatCells (D₁ D₂ : Finset (ℕ × ℕ)) :
    diagramRowLens (concatCells D₁ D₂) = diagramRowLens D₁ ++ diagramRowLens D₂ :=
  diagramRowLens_joinCells_zero 1 D₁ D₂

@[simp] theorem nearConcatCells_rowCells (a b : ℕ) :
    nearConcatCells (rowCells a) (rowCells b) = rowCells (a + b) := by
  rcases a.eq_zero_or_pos with rfl | ha; · simp
  rcases b.eq_zero_or_pos with rfl | hb; · simp
  simp only [nearConcatCells]
  rw [joinCells_of_nonempty (rowCells_nonempty_iff.mpr ha) (rowCells_nonempty_iff.mpr hb),
    normalizeCells_rowCells, normalizeCells_rowCells, numRows_rowCells ha, numCols_rowCells]
  ext ⟨i, j⟩; simp only [mem_union, mem_shiftCells, mem_rowCells, Nat.sub_self, Nat.sub_zero]
  refine ⟨?_, fun ⟨_, _⟩ ↦ if hj : j < b then .inr ⟨(0, j), ⟨rfl, hj⟩, by omega, by omega⟩
    else .inl ⟨(0, j - b), ⟨rfl, by omega⟩, by omega, by omega⟩⟩
  rintro (⟨⟨_, _⟩, ⟨rfl, _⟩, _, _⟩ | ⟨⟨_, _⟩, ⟨rfl, _⟩, _, _⟩) <;> omega
end Operations

/-! ### Ribbons and Bridge to `YoungDiagram.IsRimHook` -/
section Ribbons
variable {D D₁ D₂ : Finset (ℕ × ℕ)}
/-- A diagram `D` is *connected* if it is nonempty and cannot be split into nonempty north-east
and south-west subsets `A, B` occupying strictly separated rows and columns. -/
def IsConnectedDiagram (D : Finset (ℕ × ℕ)) : Prop :=
  D.Nonempty ∧ ¬ ∃ A B : Finset (ℕ × ℕ), A.Nonempty ∧ B.Nonempty ∧ D = A ∪ B ∧
    ∀ a ∈ A, ∀ b ∈ B, a.1 < b.1 ∧ b.2 < a.2

theorem isConnectedDiagram_def (D : Finset (ℕ × ℕ)) :
    IsConnectedDiagram D ↔ D.Nonempty ∧ ¬ ∃ A B : Finset (ℕ × ℕ),
      A.Nonempty ∧ B.Nonempty ∧ D = A ∪ B ∧ ∀ a ∈ A, ∀ b ∈ B, a.1 < b.1 ∧ b.2 < a.2 := Iff.rfl

theorem not_isConnectedDiagram_disjointUnionCells (h1 : D₁.Nonempty) (h2 : D₂.Nonempty) :
    ¬ IsConnectedDiagram (disjointUnionCells D₁ D₂) := fun ⟨_, hno⟩ ↦
  hno ⟨shiftCells 0 (numCols D₂) (normalizeCells D₁), shiftCells (numRows D₁) 0 (normalizeCells D₂),
    by simpa, by simpa,
    by simpa [disjointUnionCells] using joinCells_of_nonempty (dr := 0) (dc := 0) h1 h2,
    fun _ ha _ hb ↦ by
      rcases mem_shiftCells.mp ha with ⟨x, hx, _, _⟩; rcases mem_shiftCells.mp hb with ⟨y, hy, _, _⟩
      have := le_maxRow hx; rw [maxRow_normalizeCells] at this
      have := le_maxCol hy; rw [maxCol_normalizeCells] at this
      have := numRows_eq_of_nonempty h1; have := numCols_eq_of_nonempty h2
      exact ⟨by omega, by omega⟩⟩

/-- A nonempty skew diagram is connected iff every adjacent row pair shares a column. -/
theorem isConnectedDiagram_iff_rowOverlap (hD : IsSkewDiagram D) (hne : D.Nonempty) :
    IsConnectedDiagram D ↔
      ∀ i : ℕ, minRow D ≤ i → i < maxRow D → ∃ j : ℕ, (i, j) ∈ D ∧ (i + 1, j) ∈ D := by
  refine ⟨fun ⟨_, hno⟩ i hlo hhi ↦ ?_, fun hov ↦ ⟨hne, fun ⟨A, B, hA, hB, hU, hsep⟩ ↦ ?_⟩⟩
  · by_contra h; push Not at h
    obtain ⟨p, hp, _⟩ := exists_mem_minRow hne; obtain ⟨q, hq, _⟩ := exists_mem_maxRow hne
    refine hno ⟨D.filter (·.1 ≤ i), D.filter (i < ·.1), ⟨p, mem_filter.mpr ⟨hp, by omega⟩⟩,
      ⟨q, mem_filter.mpr ⟨hq, by omega⟩⟩, by ext r; by_cases hr : r ∈ D <;> simp [hr]; omega,
      fun a ha b hb ↦ ?_⟩
    rcases mem_filter.mp ha with ⟨haD, ha1⟩; rcases mem_filter.mp hb with ⟨hbD, hb1⟩
    refine ⟨by omega, ?_⟩; by_contra hle; push Not at hle
    exact h a.2 (hD a haD b hbD (i, a.2) ha1 (by omega) le_rfl hle)
      (hD a haD b hbD (i + 1, a.2) (by omega) hb1 le_rfl hle)
  · obtain ⟨a, ha, har⟩ := exists_mem_maxRow hA; obtain ⟨b, hb, hbr⟩ := exists_mem_minRow hB
    have hlt := (hsep a ha b hb).1
    have haD : a ∈ D := hU ▸ mem_union_left _ ha; have hbD : b ∈ D := hU ▸ mem_union_right _ hb
    obtain ⟨j, hj1, hj2⟩ := hov (maxRow A) (har ▸ minRow_le haD) (by have := le_maxRow hbD; omega)
    have h1A : (maxRow A, j) ∈ A := (mem_union.mp (hU ▸ hj1)).elim id
      fun h1 ↦ by have := minRow_le h1; omega
    have h2B : (maxRow A + 1, j) ∈ B := (mem_union.mp (hU ▸ hj2)).elim
      (fun h2 ↦ by have := le_maxRow h2; omega) id
    exact lt_irrefl j (hsep _ h1A _ h2B).2

/-- A *ribbon* (border strip / rim hook) is a connected skew diagram with no `2 × 2` block. -/
def IsRibbon (D : Finset (ℕ × ℕ)) : Prop :=
  IsSkewDiagram D ∧ IsConnectedDiagram D ∧ ¬ ContainsTwoByTwo D

theorem isRibbon_def :
    IsRibbon D ↔ IsSkewDiagram D ∧ IsConnectedDiagram D ∧ ¬ ContainsTwoByTwo D := Iff.rfl

theorem isRibbon_normalizeCells (h : IsRibbon D) : IsRibbon (normalizeCells D) := by
  have hsk := isSkewDiagram_normalizeCells h.1
  refine ⟨hsk, (isConnectedDiagram_iff_rowOverlap hsk (normalizeCells_nonempty_iff.mpr
    h.2.1.1)).mpr fun i hlo hhi ↦ ?_, fun h2 ↦ h.2.2 ?_⟩
  · rw [minRow_normalizeCells] at hlo; rw [maxRow_normalizeCells] at hhi
    obtain ⟨j, hj1, hj2⟩ := (isConnectedDiagram_iff_rowOverlap h.1 h.2.1.1).mp h.2.1
      (i + minRow D) (by omega) (by have := minRow_le_maxRow D; omega)
    have hmc : minCol D ≤ j := minCol_le hj1
    exact ⟨j - minCol D, mem_normalizeCells.mpr (by simpa [Nat.sub_add_cancel hmc] using hj1),
      mem_normalizeCells.mpr (by simpa [Nat.sub_add_cancel hmc, Nat.add_right_comm] using hj2)⟩
  · obtain ⟨i, j, h1, h4⟩ := (containsTwoByTwo_iff_diag hsk).mp h2
    exact (containsTwoByTwo_iff_diag h.1).mpr ⟨i + minRow D, j + minCol D,
      mem_normalizeCells.mp h1, by simpa [Nat.add_right_comm] using mem_normalizeCells.mp h4⟩

/-- Bridge between `SchurQ.IsRibbon (skewCells inner outer)` and `YoungDiagram.IsRimHook`. -/
theorem isRibbon_skewCells_iff_isRimHook {inner outer : YoungDiagram} (hle : inner ≤ outer) :
    IsRibbon (skewCells inner outer) ↔ outer.IsRimHook inner := by
  set D := skewCells inner outer; have hsk := isSkewDiagram_skewCells inner outer
  have hrow (i : ℕ) : (∃ j, (i, j) ∈ D) ↔ inner.rowLen i < outer.rowLen i := by
    simp only [D, mem_skewCells, YoungDiagram.mem_iff_lt_rowLen]
    exact ⟨fun ⟨j, ho, hi⟩ ↦ by omega, fun h ↦ ⟨inner.rowLen i, h, Nat.lt_irrefl _⟩⟩
  refine ⟨fun ⟨_, hc, h2⟩ ↦ ?_, fun hr ↦ ?_⟩
  · have hne : inner ≠ outer := let ⟨_, h⟩ := hc.1
      fun he ↦ (mem_skewCells.mp h).2 (he ▸ (mem_skewCells.mp h).1)
    have hov := (isConnectedDiagram_iff_rowOverlap hsk hc.1).mp hc
    refine YoungDiagram.isRimHook_of_forall hle hne ⟨fun i₁ hi₁ i₂ hi₂ k ⟨hk1, hk2⟩ ↦ ?_⟩
      (fun i j ho hi ho' ↦ by by_contra hi'; exact h2 ((containsTwoByTwo_iff_diag hsk).mpr
        ⟨i, j, mem_skewCells.mpr ⟨ho, hi⟩, mem_skewCells.mpr ⟨ho', hi'⟩⟩))
      (fun i hi hi1 ↦ by
        obtain ⟨_, hj1⟩ := (hrow i).mpr hi; obtain ⟨_, hj2⟩ := (hrow (i + 1)).mpr hi1
        obtain ⟨j, hji, hji1⟩ := hov i (minRow_le hj1) (Nat.lt_of_succ_le (le_maxRow hj2))
        rw [mem_skewCells, YoungDiagram.mem_iff_lt_rowLen,
          YoungDiagram.mem_iff_lt_rowLen] at hji hji1
        exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    obtain ⟨_, hj1⟩ := (hrow i₁).mpr hi₁; obtain ⟨_, hj2⟩ := (hrow i₂).mpr hi₂
    rcases eq_or_lt_of_le (hk2.trans (le_maxRow hj2)) with rfl | hlt
    · obtain ⟨p, hp, hpr⟩ := exists_mem_maxRow hc.1; exact (hrow _).mp ⟨p.2, by rwa [← hpr]⟩
    · obtain ⟨j, hj, _⟩ := hov k ((minRow_le hj1).trans hk1) hlt; exact (hrow k).mp ⟨j, hj⟩
  · obtain ⟨r, hr0⟩ := hr.rimHookRows_nonempty; rw [YoungDiagram.mem_rimHookRows] at hr0
    have hne : D.Nonempty := ⟨(r, inner.rowLen r), by simp [D, YoungDiagram.mem_iff_lt_rowLen, hr0]⟩
    refine ⟨hsk, (isConnectedDiagram_iff_rowOverlap hsk hne).mpr fun i hlo hhi ↦ ?_, fun h2 ↦ ?_⟩
    · obtain ⟨p, hp, hpr⟩ := exists_mem_minRow hne; obtain ⟨q, hq, hqr⟩ := exists_mem_maxRow hne
      have hp' : inner.rowLen (minRow D) < outer.rowLen (minRow D) :=
        (hrow _).mp ⟨p.2, by rwa [← hpr]⟩
      have hq' : inner.rowLen (maxRow D) < outer.rowLen (maxRow D) :=
        (hrow _).mp ⟨q.2, by rwa [← hqr]⟩
      have hi : inner.rowLen i < outer.rowLen i := hr.ordConnected.out hp' hq' ⟨hlo, hhi.le⟩
      have hi1 : inner.rowLen (i + 1) < outer.rowLen (i + 1) :=
        hr.ordConnected.out hp' hq' ⟨hlo.trans (Nat.le_succ i), hhi⟩
      exact ⟨inner.rowLen i, mem_skewCells.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hi,
        by simp [YoungDiagram.mem_iff_lt_rowLen]⟩, mem_skewCells.mpr (hr.mem_succ_rowLen hi hi1)⟩
    · obtain ⟨_, _, h1, h4⟩ := (containsTwoByTwo_iff_diag hsk).mp h2
      rw [mem_skewCells] at h1 h4; exact h4.2 (hr.mem_succ_succ_of_notMem h1.1 h1.2 h4.1)

/-- Canonical rim-hook characterization of ribbons via `innerOfCells` and `outerOfCells`. -/
theorem isRibbon_iff_isRimHook :
    IsRibbon D ↔ IsSkewDiagram D ∧ (outerOfCells D).IsRimHook (innerOfCells D) :=
  ⟨fun h ↦ ⟨h.1, (isRibbon_skewCells_iff_isRimHook (innerOfCells_le_outerOfCells D)).mp
      (by rwa [skewCells_innerOfCells_outerOfCells h.1])⟩,
    fun ⟨hsk, hr⟩ ↦ by
      rw [← skewCells_innerOfCells_outerOfCells hsk]
      exact (isRibbon_skewCells_iff_isRimHook (innerOfCells_le_outerOfCells D)).mpr hr⟩

theorem isRibbon_rowCells {n : ℕ} (hn : 0 < n) : IsRibbon (rowCells n) :=
  ⟨isSkewDiagram_rowCells n, (isConnectedDiagram_iff_rowOverlap (isSkewDiagram_rowCells n)
    (rowCells_nonempty_iff.mpr hn)).mpr fun _ _ hhi ↦ by rw [maxRow_rowCells] at hhi; omega,
    fun h2 ↦ by
      obtain ⟨_, _, h1, h4⟩ := (containsTwoByTwo_iff_diag (isSkewDiagram_rowCells n)).mp h2
      rw [mem_rowCells] at h1 h4; omega⟩

/-- Canonical normalized ribbon diagram associated to a strong composition `α : List ℕ+`. -/
def ribbonOfComp : List ℕ+ → Finset (ℕ × ℕ)
  | [] => ∅ | a :: α => concatCells (rowCells a.val) (ribbonOfComp α)

/-- Strong composition of a ribbon (alias of `diagramRowLens`). -/
abbrev compOfRibbon (D : Finset (ℕ × ℕ)) : List ℕ+ := diagramRowLens D

@[simp] theorem ribbonOfComp_nil : ribbonOfComp [] = ∅ := rfl

theorem ribbonOfComp_cons (a : ℕ+) (α : List ℕ+) :
    ribbonOfComp (a :: α) = concatCells (rowCells a.val) (ribbonOfComp α) := rfl

@[simp] theorem ribbonOfComp_singleton (a : ℕ+) : ribbonOfComp [a] = rowCells a.val := by
  simp [ribbonOfComp]

@[simp] theorem normalizeCells_ribbonOfComp : ∀ α : List ℕ+, IsNormalized (ribbonOfComp α)
  | [] => normalizeCells_empty | _ :: _ => normalizeCells_joinCells 0 1 _ _

@[simp] theorem ribbonOfComp_nonempty_iff : ∀ {α : List ℕ+}, (ribbonOfComp α).Nonempty ↔ α ≠ []
  | [] => by simp | a :: _ => by simp [ribbonOfComp, a.pos]

@[simp] theorem card_ribbonOfComp : ∀ α : List ℕ+, (ribbonOfComp α).card = NSym.compWeight α
  | [] => rfl | a :: α => by rw [ribbonOfComp, card_concatCells, card_rowCells,
      card_ribbonOfComp α, NSym.compWeight_cons]

theorem ribbonOfComp_append : ∀ α β : List ℕ+,
    ribbonOfComp (α ++ β) = concatCells (ribbonOfComp α) (ribbonOfComp β)
  | [], _ => by simp | a :: α, β => by rw [List.cons_append, ribbonOfComp,
      ribbonOfComp_append α β, ribbonOfComp, concatCells_assoc]

private lemma nearConcat_cons_cons (a b : ℕ+) (t β : List ℕ+) :
    NSym.nearConcat (a :: b :: t) β = a :: NSym.nearConcat (b :: t) β := by
  rw [NSym.nearConcat_def, NSym.nearConcat_def]; rfl

theorem ribbonOfComp_nearConcat : ∀ α β : List ℕ+,
    ribbonOfComp (NSym.nearConcat α β) = nearConcatCells (ribbonOfComp α) (ribbonOfComp β)
  | [], _ => by simp | [_], [] => by simp
  | [a], b :: β => by rw [NSym.nearConcat_singleton_cons, ribbonOfComp_singleton, ribbonOfComp,
      ribbonOfComp, PNat.add_coe, ← nearConcatCells_rowCells,
      nearConcatCells_concatCells_assoc (rowCells_nonempty_iff.mpr b.pos)]
  | a :: b :: t, β => by
    rw [nearConcat_cons_cons, ribbonOfComp, ribbonOfComp_nearConcat (b :: t) β,
      ← concatCells_nearConcatCells_assoc (ribbonOfComp_nonempty_iff.mpr (List.cons_ne_nil b t))]
    rfl

@[simp] theorem compOfRibbon_ribbonOfComp : ∀ α : List ℕ+, compOfRibbon (ribbonOfComp α) = α
  | [] => by simp | a :: α => by simp [ribbonOfComp, compOfRibbon_ribbonOfComp α]

theorem ribbonOfComp_injective : Function.Injective ribbonOfComp := fun _ _ h ↦ by
  simpa using congrArg compOfRibbon h

theorem ribbonOfComp_reverse : ∀ α : List ℕ+,
    ribbonOfComp α.reverse = antipodalCells (ribbonOfComp α)
  | [] => by simp | a :: α => by rw [List.reverse_cons, ribbonOfComp_append, ribbonOfComp_reverse α,
      ribbonOfComp_singleton, ribbonOfComp, antipodalCells_concatCells, antipodalCells_rowCells]

private lemma compOfRibbon_ne_nil (hne : D.Nonempty) : compOfRibbon D ≠ [] := fun h0 ↦ by
  have := compWeight_diagramRowLens D
  rw [show diagramRowLens D = [] from h0, NSym.compWeight_nil] at this
  exact (card_pos.mpr hne).ne' this.symm

private lemma isRibbon_concat_rowCells {a : ℕ} (ha : 0 < a) (hBn : IsNormalized D)
    (hB : IsRibbon D) : IsRibbon (concatCells (rowCells a) D) := by
  have hsk := isSkewDiagram_concatCells (isSkewDiagram_rowCells a) hB.1
  have hneB := hB.2.1.1; obtain ⟨hBr, hBc⟩ := isNormalized_iff.mp hBn
  have hncB : numCols D = maxCol D + 1 := by rw [numCols_eq_of_nonempty hneB, hBc]; simp
  have hAB : concatCells (rowCells a) D = shiftCells 0 (maxCol D) (rowCells a) ∪ shiftCells 1 0 D :=
    by simp only [concatCells]; rw [joinCells_of_nonempty (rowCells_nonempty_iff.mpr ha) hneB,
      normalizeCells_rowCells, hBn, numRows_rowCells ha, hncB, Nat.sub_zero, Nat.add_sub_cancel]
  refine ⟨hsk, (isConnectedDiagram_iff_rowOverlap hsk
    (joinCells_nonempty_iff.mpr (Or.inr hneB))).mpr fun i _ hhi ↦ ?_, fun h2 ↦ ?_⟩
  · have hmax : maxRow (concatCells (rowCells a) D) = maxRow D + 1 := by
      have := maxRow_joinCells (dr := 0) (dc := 1) (Nat.zero_le _)
        (rowCells_nonempty_iff.mpr ha) hneB
      change maxRow (concatCells (rowCells a) D) = _ at this
      rw [numRows_rowCells ha, numRows_eq_of_nonempty hneB, hBr] at this; omega
    rcases Nat.eq_zero_or_pos i with rfl | hip
    · have hb : (0, maxCol D) ∈ D := by simpa [hBr] using minRow_maxCol_mem hB.1 hneB
      exact ⟨maxCol D, hAB ▸ mem_union_left _ (mem_shiftCells.mpr ⟨(0, 0), mem_rowCells.mpr
        ⟨rfl, ha⟩, rfl, by simp⟩), hAB ▸ mem_union_right _ (mem_shiftCells.mpr ⟨_, hb, rfl, rfl⟩)⟩
    · obtain ⟨j, hj1, hj2⟩ := (isConnectedDiagram_iff_rowOverlap hB.1 hneB).mp hB.2.1 (i - 1)
        (by omega) (by omega)
      exact ⟨j, hAB ▸ mem_union_right _ (mem_shiftCells.mpr ⟨_, hj1, by dsimp; omega, rfl⟩),
        hAB ▸ mem_union_right _ (mem_shiftCells.mpr ⟨_, hj2, by dsimp; omega, rfl⟩)⟩
  · obtain ⟨i, j, hm1, hm4⟩ := (containsTwoByTwo_iff_diag hsk).mp h2; rw [hAB, mem_union] at hm1 hm4
    rcases hm1 with hm1 | hm1 <;> rcases hm4 with hm4 | hm4 <;>
      (rcases mem_shiftCells.mp hm1 with ⟨x, hx, _, _⟩
       rcases mem_shiftCells.mp hm4 with ⟨y, hy, _, _⟩)
    · rw [mem_rowCells] at hx hy; omega
    · have := le_maxCol hy; omega
    · rw [mem_rowCells] at hy; omega
    · exact hB.2.2 ((containsTwoByTwo_iff_diag hB.1).mpr ⟨x.1, x.2, hx,
        by convert hy using 1; exact Prod.ext (by omega) (by omega)⟩)

theorem isRibbon_ribbonOfComp : ∀ {α : List ℕ+}, α ≠ [] → IsRibbon (ribbonOfComp α)
  | [], h => absurd rfl h | [a], _ => by simpa using isRibbon_rowCells a.pos
  | a :: b :: t, _ => isRibbon_concat_rowCells a.pos (normalizeCells_ribbonOfComp (b :: t))
      (isRibbon_ribbonOfComp (List.cons_ne_nil b t))

/-- Every ribbon is uniquely recovered (up to normalization) from its row lengths `compOfRibbon`. -/
theorem ribbonOfComp_compOfRibbon (h : IsRibbon D) :
    ribbonOfComp (compOfRibbon D) = normalizeCells D := by
  suffices ∀ n (N : Finset (ℕ × ℕ)), numRows N = n → IsNormalized N → IsRibbon N →
      ribbonOfComp (compOfRibbon N) = N by
    simpa [compOfRibbon] using this (numRows D) (normalizeCells D)
      (numRows_normalizeCells D) (normalizeCells_normalizeCells D) (isRibbon_normalizeCells h)
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro N hn hNn hN
    have hne := hN.2.1.1; obtain ⟨hminr, hminc⟩ := isNormalized_iff.mp hNn
    have hnr : n = maxRow N + 1 := by rw [← hn, numRows_eq_of_nonempty hne, hminr]; simp
    rcases Nat.eq_zero_or_pos (maxRow N) with hmax0 | hmaxp
    · have hrc : N = rowCells (maxCol N + 1) := by
        ext ⟨i, j⟩; simp only [mem_rowCells]
        exact ⟨fun hp ↦ ⟨by have := le_maxRow hp; omega, by have := le_maxCol hp; omega⟩,
          fun ⟨_, _⟩ ↦ hN.1 (0, 0) (by simpa [hmax0, hminc] using maxRow_minCol_mem hN.1 hne)
            (0, maxCol N) (by simpa [hminr] using minRow_maxCol_mem hN.1 hne) (i, j)
            (by omega) (by omega) (Nat.zero_le _) (by omega)⟩
      let a : ℕ+ := Nat.toPNat (maxCol N + 1) (Nat.succ_pos _)
      rw [hrc, compOfRibbon, show maxCol N + 1 = a.val from rfl, diagramRowLens_rowCells,
        ribbonOfComp_singleton]
    · set T := N.filter (·.1 = 0); set B := N.filter (0 < ·.1)
      have hNT : N = T ∪ B := by ext p; by_cases hp : p ∈ N <;> simp [T, B, hp]; omega
      have hov := (isConnectedDiagram_iff_rowOverlap hN.1 hne).mp hN.2.1
      obtain ⟨j₀, hj0, hj1⟩ := hov 0 (by omega) hmaxp
      have hBne : B.Nonempty := ⟨(1, j₀), mem_filter.mpr ⟨hj1, Nat.zero_lt_one⟩⟩
      have hTge : ∀ p ∈ T, j₀ ≤ p.2 := fun p hp ↦ by
        by_contra hlt; push Not at hlt; have hp0 := (mem_filter.mp hp).2
        exact hN.2.2 ((containsTwoByTwo_iff_diag hN.1).mpr ⟨0, p.2,
          by convert (mem_filter.mp hp).1 using 1; exact Prod.ext hp0.symm rfl,
          hN.1 p (mem_filter.mp hp).1 (1, j₀) hj1 (1, p.2 + 1)
            (by omega) le_rfl (by omega) (by omega)⟩)
      have hBle : ∀ p ∈ B, p.2 ≤ j₀ := fun p hp ↦ by
        by_contra hlt; push Not at hlt; have hp1 := (mem_filter.mp hp).2
        exact hN.2.2 ((containsTwoByTwo_iff_diag hN.1).mpr ⟨0, j₀, hj0,
          hN.1 (0, j₀) hj0 p (mem_filter.mp hp).1 (1, j₀ + 1)
            (by omega) hp1 (by omega) (by omega)⟩)
      have hBsk : IsSkewDiagram B := fun _ h1 _ h3 c₂ hr1 hr2 hc1 hc2 ↦
        mem_filter.mpr ⟨hN.1 _ (mem_filter.mp h1).1 _ (mem_filter.mp h3).1 c₂ hr1 hr2 hc1 hc2,
          by have := (mem_filter.mp h1).2; omega⟩
      have hBminr : minRow B = 1 := minRow_eq_of_bounds (fun _ hp ↦ (mem_filter.mp hp).2)
        ⟨(1, j₀), mem_filter.mpr ⟨hj1, Nat.zero_lt_one⟩, rfl⟩
      have hBmaxr : maxRow B = maxRow N := maxRow_eq_of_bounds
        (fun _ hp ↦ le_maxRow (mem_filter.mp hp).1) <|
        let ⟨p, hp, hpr⟩ := exists_mem_maxRow hne; ⟨p, mem_filter.mpr ⟨hp, by omega⟩, hpr⟩
      have hBminc : minCol B = 0 := minCol_eq_of_bounds (fun _ _ ↦ Nat.zero_le _)
        ⟨(maxRow N, 0), mem_filter.mpr ⟨by simpa [hminc] using maxRow_minCol_mem hN.1 hne, hmaxp⟩,
          rfl⟩
      have hBmaxc : maxCol B = j₀ := maxCol_eq_of_bounds hBle
        ⟨(1, j₀), mem_filter.mpr ⟨hj1, Nat.zero_lt_one⟩, rfl⟩
      have hBrib : IsRibbon B := ⟨hBsk, (isConnectedDiagram_iff_rowOverlap hBsk hBne).mpr
        fun i hlo hhi ↦ let ⟨j, h1, h2⟩ := hov i (by omega) (by omega)
          ⟨j, mem_filter.mpr ⟨h1, by omega⟩, mem_filter.mpr ⟨h2, by omega⟩⟩,
        fun ⟨i, j, a, b, c, d⟩ ↦ hN.2.2 ⟨i, j, (mem_filter.mp a).1, (mem_filter.mp b).1,
          (mem_filter.mp c).1, (mem_filter.mp d).1⟩⟩
      have hT_eq : T = shiftCells 0 j₀ (rowCells (maxCol N - j₀ + 1)) := by
        have := le_maxCol hj0; ext ⟨i, j⟩; simp only [mem_shiftCells, mem_rowCells]
        refine ⟨fun hp ↦ ?_, fun ⟨_, ⟨_, _⟩, _, _⟩ ↦ mem_filter.mpr ⟨?_, by omega⟩⟩
        · have := (mem_filter.mp hp).2; have := hTge _ hp; have := le_maxCol (mem_filter.mp hp).1
          exact ⟨(0, j - j₀), ⟨rfl, by omega⟩, by dsimp; omega, by dsimp; omega⟩
        · exact hN.1 (0, j₀) hj0 (0, maxCol N) (by simpa [hminr] using minRow_maxCol_mem hN.1 hne)
            (i, j) (by omega) (by omega) (by omega) (by omega)
      have hN_eq : N = concatCells (rowCells (maxCol N - j₀ + 1)) (normalizeCells B) := by
        simp only [concatCells]
        rw [joinCells_of_nonempty (rowCells_nonempty_iff.mpr (Nat.succ_pos _))
          (normalizeCells_nonempty_iff.mpr hBne), normalizeCells_rowCells,
          normalizeCells_normalizeCells, numRows_rowCells (Nat.succ_pos _), numCols_normalizeCells,
          numCols_eq_of_nonempty hBne, hBmaxc, hBminc, Nat.sub_zero, Nat.add_sub_cancel,
          Nat.sub_zero]
        exact hNT.trans (congrArg₂ (· ∪ ·) hT_eq
          (by simpa [hBminr, hBminc] using (shiftCells_normalizeCells B).symm))
      have hBltn : numRows (normalizeCells B) < n := by
        rw [numRows_normalizeCells, numRows_eq_of_nonempty hBne, hBmaxr, hBminr]; omega
      have hih := ih _ hBltn (normalizeCells B) rfl (normalizeCells_normalizeCells B)
        (isRibbon_normalizeCells hBrib)
      let a : ℕ+ := Nat.toPNat (maxCol N - j₀ + 1) (Nat.succ_pos _)
      rw [hN_eq, compOfRibbon, diagramRowLens_concatCells,
        show maxCol N - j₀ + 1 = a.val from rfl, diagramRowLens_rowCells, ribbonOfComp_append,
        ribbonOfComp_singleton, hih]

theorem isRibbon_concatCells (h1 : IsRibbon D₁) (h2 : IsRibbon D₂) :
    IsRibbon (concatCells D₁ D₂) := by
  simp only [concatCells]
  rw [← joinCells_normalize_left, ← joinCells_normalize_right, ← ribbonOfComp_compOfRibbon h1,
    ← ribbonOfComp_compOfRibbon h2]
  change IsRibbon (concatCells _ _); rw [← ribbonOfComp_append]
  exact isRibbon_ribbonOfComp (List.append_ne_nil_of_left_ne_nil (compOfRibbon_ne_nil h1.2.1.1) _)

theorem isRibbon_antipodalCells (h : IsRibbon D) : IsRibbon (antipodalCells D) := by
  rw [← antipodalCells_normalizeCells D, ← ribbonOfComp_compOfRibbon h, ← ribbonOfComp_reverse]
  exact isRibbon_ribbonOfComp (List.reverse_ne_nil_iff.mpr (compOfRibbon_ne_nil h.2.1.1))

theorem isRibbon_transposeCells (h : IsRibbon D) : IsRibbon (transposeCells D) :=
  ⟨isSkewDiagram_transposeCells h.1, ⟨transposeCells_nonempty_iff.mpr h.2.1.1,
    fun ⟨A, B, hA, hB, hU, hsep⟩ ↦ h.2.1.2 ⟨transposeCells B, transposeCells A,
      transposeCells_nonempty_iff.mpr hB, transposeCells_nonempty_iff.mpr hA,
      by rw [← transposeCells_union, union_comm, ← hU, transposeCells_transposeCells],
      fun _ ha _ hb ↦ let h' := hsep _ (mem_transposeCells.mp hb) _ (mem_transposeCells.mp ha)
        ⟨h'.2, h'.1⟩⟩⟩,
    fun h2 ↦ by
      obtain ⟨i, j, h1, h4⟩ := (containsTwoByTwo_iff_diag (isSkewDiagram_transposeCells h.1)).mp h2
      exact h.2.2 ((containsTwoByTwo_iff_diag h.1).mpr
        ⟨j, i, mem_transposeCells.mp h1, mem_transposeCells.mp h4⟩)⟩
end Ribbons

/-! ### Composition of Diagrams, Composition Transpose, and Associativity -/
section CompositionOps
variable (D : Finset (ℕ × ℕ)) (α β γ : List ℕ+)
/-- Iterated near-concatenation `D^{⊙ n}` (`∅` for `n = 0`). -/
def nearConcatPow : ℕ → Finset (ℕ × ℕ) → Finset (ℕ × ℕ)
  | 0, _ => ∅ | n + 1, D => nearConcatCells D (nearConcatPow n D)

@[simp] theorem nearConcatPow_zero : nearConcatPow 0 D = ∅ := rfl

theorem nearConcatPow_succ (n : ℕ) :
    nearConcatPow (n + 1) D = nearConcatCells D (nearConcatPow n D) := rfl

@[simp] theorem nearConcatPow_one : nearConcatPow 1 D = normalizeCells D := by simp [nearConcatPow]

@[simp] theorem nearConcatPow_empty : ∀ n : ℕ, nearConcatPow n ∅ = ∅
  | 0 => rfl | n + 1 => by simp [nearConcatPow, nearConcatPow_empty n]

@[simp] theorem nearConcatPow_singleCell : ∀ n : ℕ, nearConcatPow n singleCell = rowCells n
  | 0 => by simp | n + 1 => by rw [nearConcatPow, nearConcatPow_singleCell n, ← rowCells_one,
      nearConcatCells_rowCells, Nat.add_comm]

@[simp] theorem nearConcatPow_nonempty_iff {n : ℕ} {D : Finset (ℕ × ℕ)} :
    (nearConcatPow n D).Nonempty ↔ 0 < n ∧ D.Nonempty := by
  induction n with | zero => simp | succ n ih =>
    simp only [nearConcatPow, joinCells_nonempty_iff, ih]; rcases n with _ | n <;> simp

theorem nearConcatPow_add : ∀ m n (D : Finset (ℕ × ℕ)),
    nearConcatPow (m + n) D = nearConcatCells (nearConcatPow m D) (nearConcatPow n D)
  | 0, n, _ => by rcases n with _ | n <;> simp [nearConcatPow]
  | m + 1, n, D => by rw [Nat.succ_add, nearConcatPow, nearConcatPow_add m n D, nearConcatPow,
      nearConcatCells_assoc]

theorem antipodalCells_nearConcatPow : ∀ n (D : Finset (ℕ × ℕ)),
    antipodalCells (nearConcatPow n D) = nearConcatPow n (antipodalCells D)
  | 0, _ => by simp
  | n + 1, D => by
      simpa [nearConcatPow, antipodalCells_nearConcatCells, antipodalCells_nearConcatPow n D,
        nearConcatPow_one] using (nearConcatPow_add n 1 (antipodalCells D)).symm

/-- Composition `α ∘ D` of a strong composition `α` with a diagram `D`. -/
def compOfDiagrams : List ℕ+ → Finset (ℕ × ℕ) → Finset (ℕ × ℕ)
  | [], _ => ∅ | a :: α, D => concatCells (nearConcatPow a.val D) (compOfDiagrams α D)

@[simp] theorem compOfDiagrams_nil : compOfDiagrams [] D = ∅ := rfl

theorem compOfDiagrams_cons (a : ℕ+) (α : List ℕ+) :
    compOfDiagrams (a :: α) D = concatCells (nearConcatPow a.val D) (compOfDiagrams α D) := rfl

@[simp] theorem compOfDiagrams_empty : ∀ α : List ℕ+, compOfDiagrams α ∅ = ∅
  | [] => rfl | _ :: α => by simp [compOfDiagrams, compOfDiagrams_empty α]

@[simp] theorem normalizeCells_compOfDiagrams : ∀ (α : List ℕ+) (D : Finset (ℕ × ℕ)),
    IsNormalized (compOfDiagrams α D)
  | [], _ => normalizeCells_empty | _ :: _, _ => normalizeCells_joinCells 0 1 _ _

@[simp] theorem compOfDiagrams_nonempty_iff : ∀ {α : List ℕ+} {D : Finset (ℕ × ℕ)},
    (compOfDiagrams α D).Nonempty ↔ α ≠ [] ∧ D.Nonempty
  | [], _ => by simp | a :: _, _ => by simp [compOfDiagrams, a.pos, compOfDiagrams_nonempty_iff]

@[simp] theorem compOfDiagrams_singleCell :
    ∀ α : List ℕ+, compOfDiagrams α singleCell = ribbonOfComp α
  | [] => rfl | _ :: α => by rw [compOfDiagrams, nearConcatPow_singleCell,
      compOfDiagrams_singleCell α, ribbonOfComp]

theorem compOfDiagrams_append : ∀ (α β : List ℕ+) (D : Finset (ℕ × ℕ)),
    compOfDiagrams (α ++ β) D = concatCells (compOfDiagrams α D) (compOfDiagrams β D)
  | [], _, _ => by simp | _ :: α, β, D => by rw [List.cons_append, compOfDiagrams,
      compOfDiagrams_append α β D, compOfDiagrams, concatCells_assoc]

theorem compOfDiagrams_nearConcat : ∀ (α β : List ℕ+) (D : Finset (ℕ × ℕ)),
    compOfDiagrams (NSym.nearConcat α β) D =
      nearConcatCells (compOfDiagrams α D) (compOfDiagrams β D)
  | [], _, _ => by simp | [_], [], _ => by simp
  | [a], b :: β, D => by
    rcases D.eq_empty_or_nonempty with rfl | hD; · simp
    have h1 : compOfDiagrams [a] D = normalizeCells (nearConcatPow a.val D) := by
      simp [compOfDiagrams]
    rw [NSym.nearConcat_singleton_cons, compOfDiagrams, h1, compOfDiagrams, PNat.add_coe,
      nearConcatPow_add, nearConcatCells_concatCells_assoc
        (nearConcatPow_nonempty_iff.mpr ⟨b.pos, hD⟩)]; simp [nearConcatCells]
  | _ :: b :: t, β, D => by
    rcases D.eq_empty_or_nonempty with rfl | hD; · simp
    rw [nearConcat_cons_cons, compOfDiagrams, compOfDiagrams_nearConcat (b :: t) β D,
      ← concatCells_nearConcatCells_assoc
        (compOfDiagrams_nonempty_iff.mpr ⟨List.cons_ne_nil b t, hD⟩)]; rfl

theorem antipodalCells_compOfDiagrams : ∀ (α : List ℕ+) (D : Finset (ℕ × ℕ)),
    antipodalCells (compOfDiagrams α D) = compOfDiagrams α.reverse (antipodalCells D)
  | [], _ => by simp | _ :: α, D => by
    rw [List.reverse_cons, compOfDiagrams_append, compOfDiagrams, antipodalCells_concatCells,
      antipodalCells_compOfDiagrams α D, antipodalCells_nearConcatPow]; simp [compOfDiagrams]

private lemma transposeCells_nearConcatPow : ∀ n (D : Finset (ℕ × ℕ)),
    transposeCells (nearConcatPow n D) = compOfDiagrams (List.replicate n 1) (transposeCells D)
  | 0, _ => by simp | n + 1, D => by
    rw [nearConcatPow, transposeCells_nearConcatCells, transposeCells_nearConcatPow n D,
      List.replicate_succ', compOfDiagrams_append]; simp [compOfDiagrams]

/-- Conjugate of a strong composition (`ribbonOfComp (compTranspose α)` is transposed). -/
def compTranspose : List ℕ+ → List ℕ+
  | [] => [] | a :: α => NSym.nearConcat (compTranspose α) (List.replicate a.val 1)

@[simp] theorem compTranspose_nil : compTranspose [] = [] := rfl

theorem compTranspose_cons (a : ℕ+) :
    compTranspose (a :: α) = NSym.nearConcat (compTranspose α) (List.replicate a.val 1) := rfl

@[simp] theorem compTranspose_singleton (a : ℕ+) :
    compTranspose [a] = List.replicate a.val 1 := by
  rw [compTranspose_cons, compTranspose_nil, NSym.nearConcat_nil_left]

theorem compTranspose_cons_cons (a b : ℕ+) (t : List ℕ+) :
    compTranspose (a :: b :: t) =
      NSym.nearConcat (compTranspose (b :: t)) (List.replicate a.val 1) := rfl

theorem transposeCells_compOfDiagrams : ∀ (α : List ℕ+) (D : Finset (ℕ × ℕ)),
    transposeCells (compOfDiagrams α D) = compOfDiagrams (compTranspose α) (transposeCells D)
  | [], _ => by simp [compTranspose] | _ :: α, D => by
    rw [compOfDiagrams, transposeCells_concatCells, transposeCells_compOfDiagrams α D,
      transposeCells_nearConcatPow, compTranspose, compOfDiagrams_nearConcat]

theorem ribbonOfComp_compTranspose :
    ribbonOfComp (compTranspose α) = transposeCells (ribbonOfComp α) := by
  have h1 : transposeCells singleCell = singleCell := by ext ⟨i, j⟩; simp [singleCell]; tauto
  rw [← compOfDiagrams_singleCell, ← compOfDiagrams_singleCell, transposeCells_compOfDiagrams, h1]

@[simp] theorem compTranspose_compTranspose : compTranspose (compTranspose α) = α :=
  ribbonOfComp_injective (by rw [ribbonOfComp_compTranspose, ribbonOfComp_compTranspose,
    transposeCells_transposeCells])

@[simp] theorem compTranspose_replicate_one (a : ℕ+) :
    compTranspose (List.replicate a.val (1 : ℕ+)) = [a] := by
  rw [← compTranspose_singleton a, compTranspose_compTranspose]

theorem compTranspose_ne_nil {α : List ℕ+} (hα : α ≠ []) : compTranspose α ≠ [] := fun h ↦
  hα (by rw [← compTranspose_compTranspose α, h, compTranspose_nil])

@[simp] theorem compTranspose_eq_nil_iff {α : List ℕ+} : compTranspose α = [] ↔ α = [] :=
  ⟨fun h ↦ by_contra fun hne ↦ compTranspose_ne_nil hne h, fun h ↦ by rw [h, compTranspose_nil]⟩

theorem compTranspose_injective : Function.Injective compTranspose :=
  Function.Involutive.injective compTranspose_compTranspose

@[simp] theorem compWeight_compTranspose (α : List ℕ+) :
    NSym.compWeight (compTranspose α) = NSym.compWeight α := by
  rw [← card_ribbonOfComp, ribbonOfComp_compTranspose, card_transposeCells, card_ribbonOfComp]

theorem compTranspose_reverse : compTranspose α.reverse = (compTranspose α).reverse :=
  ribbonOfComp_injective (by rw [ribbonOfComp_compTranspose, ribbonOfComp_reverse,
    ribbonOfComp_reverse, ribbonOfComp_compTranspose, transposeCells_antipodalCells])

theorem compTranspose_append :
    compTranspose (α ++ β) = NSym.nearConcat (compTranspose β) (compTranspose α) :=
  ribbonOfComp_injective (by rw [ribbonOfComp_compTranspose, ribbonOfComp_append,
    transposeCells_concatCells, ribbonOfComp_nearConcat, ribbonOfComp_compTranspose,
    ribbonOfComp_compTranspose])

theorem compTranspose_nearConcat :
    compTranspose (NSym.nearConcat α β) = compTranspose β ++ compTranspose α :=
  ribbonOfComp_injective (by rw [ribbonOfComp_compTranspose, ribbonOfComp_nearConcat,
    transposeCells_nearConcatCells, ribbonOfComp_append, ribbonOfComp_compTranspose,
    ribbonOfComp_compTranspose])

theorem compTranspose_add_cons (a b : ℕ+) (t : List ℕ+) :
    compTranspose ((a + b) :: t) = compTranspose (b :: t) ++ List.replicate a.val 1 := by
  rw [← NSym.nearConcat_singleton_cons, compTranspose_nearConcat, compTranspose_singleton]

/-- Iterated near-concatenation `β^{⊙ n}` on strong compositions. -/
def nearConcatCompPow : ℕ → List ℕ+ → List ℕ+
  | 0, _ => [] | n + 1, β => NSym.nearConcat β (nearConcatCompPow n β)

@[simp] theorem nearConcatCompPow_zero : nearConcatCompPow 0 β = [] := rfl

theorem nearConcatCompPow_succ (n : ℕ) :
    nearConcatCompPow (n + 1) β = NSym.nearConcat β (nearConcatCompPow n β) := rfl

/-- Composition `α ∘ β` of two strong compositions (`ribbonOfComp (α ∘ β) = α ∘ ribbonOfComp β`). -/
def compOfComps : List ℕ+ → List ℕ+ → List ℕ+
  | [], _ => [] | a :: α, β => nearConcatCompPow a.val β ++ compOfComps α β

@[simp] theorem compOfComps_nil : compOfComps [] β = [] := rfl

theorem compOfComps_cons (a : ℕ+) :
    compOfComps (a :: α) β = nearConcatCompPow a.val β ++ compOfComps α β := rfl

private lemma compOfDiagrams_nearConcatCompPow : ∀ n (β : List ℕ+) (D : Finset (ℕ × ℕ)),
    compOfDiagrams (nearConcatCompPow n β) D = nearConcatPow n (compOfDiagrams β D)
  | 0, _, _ => rfl | n + 1, β, D => by rw [nearConcatCompPow, compOfDiagrams_nearConcat,
      compOfDiagrams_nearConcatCompPow n β D, nearConcatPow]

/-- Associativity `(α ∘ β) ∘ D = α ∘ (β ∘ D)` for composition with a diagram. -/
theorem compOfDiagrams_assoc : ∀ (α β : List ℕ+) (D : Finset (ℕ × ℕ)),
    compOfDiagrams (compOfComps α β) D = compOfDiagrams α (compOfDiagrams β D)
  | [], _, _ => rfl | _ :: α, β, D => by rw [compOfComps, compOfDiagrams_append,
      compOfDiagrams_nearConcatCompPow, compOfDiagrams_assoc α β D, compOfDiagrams]

theorem ribbonOfComp_compOfComps :
    ribbonOfComp (compOfComps α β) = compOfDiagrams α (ribbonOfComp β) := by
  rw [← compOfDiagrams_singleCell, compOfDiagrams_assoc, compOfDiagrams_singleCell]

/-- Associativity `(α ∘ β) ∘ γ = α ∘ (β ∘ γ)` of composition on strong compositions. -/
theorem compOfComps_assoc : compOfComps (compOfComps α β) γ = compOfComps α (compOfComps β γ) :=
  ribbonOfComp_injective (by simp only [ribbonOfComp_compOfComps, compOfDiagrams_assoc])
end CompositionOps

/-! ### Concrete Positive, Negative, and Sharpness Witnesses -/
section Witnesses
/-- Positive ribbon witness: the ribbon of `[2, 1, 2, 1]` has size `6` and satisfies `IsRibbon`. -/
theorem witness_ribbon_2121 :
    (ribbonOfComp [2, 1, 2, 1]).card = 6 ∧ IsRibbon (ribbonOfComp [2, 1, 2, 1]) :=
  ⟨by simp, isRibbon_ribbonOfComp (by simp)⟩

/-- Positive witness: transpose of `[3, 1]` is `[2, 1, 1]` and `compOfComps [2, 1] [2] = [4, 2]`. -/
theorem witness_compTranspose_31 :
    compTranspose [3, 1] = [2, 1, 1] ∧ compOfComps [2, 1] [2] = [4, 2] := ⟨rfl, rfl⟩

/-- Positive and negative witnesses for `ContainsTwoByTwo` (`2 × 2` square vs `rowCells 2`). -/
theorem witness_containsTwoByTwo_pos_neg :
    ContainsTwoByTwo {(0, 0), (0, 1), (1, 0), (1, 1)} ∧ ¬ ContainsTwoByTwo (rowCells 2) :=
  ⟨⟨0, 0, by simp, by simp, by simp, by simp⟩, (isRibbon_rowCells (by decide)).2.2⟩

/-- Negative witness for `IsRibbon`: the `2 × 2` square is connected and convex but not a ribbon. -/
theorem witness_twoByTwo_not_isRibbon : ¬ IsRibbon {(0, 0), (0, 1), (1, 0), (1, 1)} :=
  fun h ↦ h.2.2 witness_containsTwoByTwo_pos_neg.1

/-- Negative witness: `disjointUnionCells` of two nonempty ribbons is NOT connected. -/
theorem witness_disjointUnion_not_connected :
    ¬ IsConnectedDiagram (disjointUnionCells singleCell singleCell) :=
  not_isConnectedDiagram_disjointUnionCells (by simp [singleCell]) (by simp [singleCell])

/-- Sharpness witness for mutual associativity: `D₂.Nonempty` is required. -/
theorem witness_mutual_assoc_sharp : nearConcatCells (concatCells singleCell ∅) singleCell ≠
    concatCells singleCell (nearConcatCells ∅ singleCell) := by decide
end Witnesses
end SchurQ
