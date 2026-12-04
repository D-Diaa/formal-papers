module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.BlockConcatenation
public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.RokhlinAlpern.InducedMap
import PaperLib.Dynamics.Ergodic.RokhlinAlpern.SetwiseFrobenius
import PaperLib.MeasureTheory.Constructions.StandardBorelProbability

/-!
# Multi-Cell Bounded-Return Tower Stages, Frobenius Blocks, and Non-Ergodic Birkhoff Tools

This module develops the core non-ergodic tower infrastructure for proving Hansel's strictly
uniform model theorem (Hansel 1974, Theorem 1) unconditionally under standard Lean axioms:

1. **Multi-Cell Tower Stages** (`HTowerStage`, `HTowerCell`, `HTowerStage.ofCellList`,
   `hStageZero`): finite invariant decompositions into bounded-return Kakutani tower cells with
   uniform column subword frequencies and concatenation-stable positive frequency lower bounds
   (`concat_pos_targetFreq`).
2. **Boundary-Synced Concatenation & `gcd = d` Frobenius Tiling**
   (`subword_allowed_of_isConcatOf_boundarySynced`, `exists_frobenius_word_of_gcd_good_blocks`):
   shows that concatenating blocks sharing a common prefix `pref` and suffix `suff` of length `K`
   never creates forbidden words of length `≤ K`, and extends the Frobenius tiling lemma to blocks
   whose lengths have arbitrary positive greatest common divisor `d`.
3. **Non-Ergodic Birkhoff & Conditional Expectation Helpers**
   (`exists_strictly_invariant_birkhoff_limits_fin`): packages Birkhoff's non-ergodic pointwise
   ergodic theorem (`MeasurePreserving.ae_tendsto_birkhoffAverage_condExp`) into strictly
   two-sided invariant limit functions vanishing outside indicator supports.
4. **Pigeonhole Shift Estimate for Alpern Multitowers**
   (`exists_shifted_alpern_tower_lintegral_bound`): bounds the total measure of bad columns in a
   shifted `(M, M + 1)` Alpern multitower via elementary pigeonhole and tail truncation, requiring
   neither ergodicity nor independence.

## References

* G. Hansel, *Strict uniformity in ergodic theory*, Mathematische Zeitschrift 135 (1974),
  221–248. DOI: `10.1007/BF01215027`.
* S. Alpern, *Return times and conjugates of an antiperiodic transformation*, Ergodic Theory and
  Dynamical Systems 1 (1981), 135–143. DOI: `10.1017/S0143385700001206`.
* K. Petersen, *Ergodic Theory*, Cambridge Studies in Advanced Mathematics, vol. 2, Cambridge
  University Press, 1983. DOI: `10.1017/CBO9780511608728`.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerCore

open Filter Function MeasureTheory Set
open scoped Topology ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
  (itineraryWord subwordFreq)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.BlockConcatenation
  (totalLen concatWords itineraryBlocks totalLen_itineraryBlocks itineraryWord_concat_columns
   IsConcatOf abs_subwordFreq_concatWords_sub_le)

/-! ### 1. Multi-Cell Bounded-Return Tower Stages -/

section HTowerStageDef

variable {X : Type*} [MeasurableSpace X]

/-- A single two-sided `e`-invariant bounded-return Kakutani tower cell at coding level `n`,
carrying uniform subword-frequency control and concatenation-stable positive frequency lower bounds
for all word lengths `L ≤ n + 1`. -/
structure HTowerCell (e : X ≃ᵐ X) (μ : Measure X) (n : ℕ) where
  /-- Measurable two-sided `e`-invariant carrier of the cell. -/
  cell : Set X
  /-- Measurability of `cell`. -/
  measurableSet_cell : MeasurableSet cell
  /-- Forward invariance of `cell`. -/
  mapsTo_cell : MapsTo e cell cell
  /-- Backward invariance of `cell`. -/
  mapsTo_symm_cell : MapsTo e.symm cell cell
  /-- Positive measure of `cell`. -/
  measure_cell_pos : 0 < μ cell
  /-- Measurable tower base inside `cell`. -/
  base : Set X
  /-- Measurability of `base`. -/
  measurableSet_base : MeasurableSet base
  /-- Inclusion of `base` in `cell`. -/
  base_subset_cell : base ⊆ cell
  /-- Positivity of base measure. -/
  measure_base_pos : 0 < μ base
  /-- Lower bound on return times. -/
  hMin : ℕ
  /-- Upper bound on return times. -/
  hMax : ℕ
  /-- Positivity of `hMin`. -/
  hMin_pos : 0 < hMin
  /-- Compatibility `hMin ≤ hMax`. -/
  hMin_le_hMax : hMin ≤ hMax
  /-- First-return time function on `base`. -/
  ret : X → ℕ
  /-- Measurability of `ret`. -/
  measurable_ret : Measurable ret
  /-- Uniform bounds on `ret` over `base`. -/
  ret_bounds : ∀ x ∈ base, hMin ≤ ret x ∧ ret x ≤ hMax
  /-- First-return specification on `base`. -/
  ret_spec : ∀ x ∈ base,
    e^[ret x] x ∈ base ∧ ∀ k, 0 < k → k < ret x → e^[k] x ∉ base
  /-- Exhaustive covering of `cell` by forward tower columns over `base`. -/
  cell_covered : ∀ x ∈ cell, ∃ b ∈ base, ∃ k < ret b, e^[k] b = x
  /-- Measurable `(n + 1)`-coordinate binary coding map (used on `cell`). -/
  part : X → (Fin (n + 1) → Bool)
  /-- Measurability of `part`. -/
  measurable_part : Measurable part
  /-- Target subword frequencies on `cell`. -/
  targetFreq : ∀ L : ℕ, (Fin L → (Fin (n + 1) → Bool)) → ℝ
  /-- Target frequencies lie in `[0, 1]`. -/
  targetFreq_bounds : ∀ L w, 0 ≤ targetFreq L w ∧ targetFreq L w ≤ 1
  /-- Uniform column subword-frequency error bound. -/
  errBound : ℝ
  /-- Positivity of `errBound`. -/
  errBound_pos : 0 < errBound
  /-- Uniform positive-frequency lower bound for words appearing in column concatenations. -/
  minFreq : ℝ
  /-- Positivity of `minFreq`. -/
  minFreq_pos : 0 < minFreq
  /-- Uniform column subword-frequency control for all `L ≤ n + 1`. -/
  column_uniform : ∀ b ∈ base, ∀ L ≤ n + 1, ∀ w : Fin L → (Fin (n + 1) → Bool),
    |subwordFreq (itineraryWord e part (ret b) b) w - targetFreq L w| ≤ errBound
  /-- Any length-`L` (`L ≤ n + 1`) subword of any concatenation of columns from `base` has
  `targetFreq L w ≥ minFreq`. -/
  concat_pos_targetFreq : ∀ {N : ℕ} (v : Fin N → (Fin (n + 1) → Bool)),
    IsConcatOf {p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool) |
      ∃ b ∈ base, p = ⟨ret b, itineraryWord e part (ret b) b⟩} v →
    ∀ L ≤ n + 1, ∀ w : Fin L → (Fin (n + 1) → Bool),
      (∃ (i : ℕ) (_ : i + L ≤ N), ∀ j : Fin L, v ⟨i + j.1, by omega⟩ = w j) →
      minFreq ≤ targetFreq L w

/-- The column word family of a single cell `C`. -/
@[expose] def HTowerCell.columnSet {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (C : HTowerCell e μ n) : Set (Σ d : ℕ, Fin d → (Fin (n + 1) → Bool)) :=
  {p | ∃ b ∈ C.base, p = ⟨C.ret b, itineraryWord e C.part (C.ret b) b⟩}

@[simp] theorem HTowerCell.mem_columnSet {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (C : HTowerCell e μ n) (p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool)) :
    p ∈ C.columnSet ↔ ∃ b ∈ C.base, p = ⟨C.ret b, itineraryWord e C.part (C.ret b) b⟩ :=
  Iff.rfl

/-- A multi-cell bounded-return Kakutani tower stage at coding level `n` for a non-ergodic
invertible measure-preserving transformation `e : X ≃ᵐ X` on `(X, μ)`. -/
structure HTowerStage (e : X ≃ᵐ X) (μ : Measure X) (n : ℕ) where
  /-- Full-measure two-sided `e`-invariant domain of the tower stage. -/
  dom : Set X
  /-- Measurability of `dom`. -/
  measurableSet_dom : MeasurableSet dom
  /-- Forward invariance of `dom`. -/
  mapsTo_dom : MapsTo e dom dom
  /-- Backward invariance of `dom`. -/
  mapsTo_symm_dom : MapsTo e.symm dom dom
  /-- `dom` has full measure. -/
  measure_dom_compl : μ domᶜ = 0
  /-- Number of invariant cells. -/
  numCells : ℕ
  /-- At least one cell. -/
  numCells_pos : 0 < numCells
  /-- The invariant cells partitioning `dom`. -/
  cell : Fin numCells → Set X
  /-- Measurability of each cell. -/
  measurableSet_cell : ∀ c, MeasurableSet (cell c)
  /-- Pairwise disjointness of cells. -/
  pairwise_disjoint_cell : Pairwise fun c₁ c₂ => Disjoint (cell c₁) (cell c₂)
  /-- Forward invariance of each cell. -/
  mapsTo_cell : ∀ c, MapsTo e (cell c) (cell c)
  /-- Backward invariance of each cell. -/
  mapsTo_symm_cell : ∀ c, MapsTo e.symm (cell c) (cell c)
  /-- The cells cover `dom`. -/
  iUnion_cell : ⋃ c : Fin numCells, cell c = dom
  /-- Every cell has positive measure. -/
  measure_cell_pos : ∀ c, 0 < μ (cell c)
  /-- Measurable tower base inside each cell. -/
  base : Fin numCells → Set X
  /-- Measurability of each base. -/
  measurableSet_base : ∀ c, MeasurableSet (base c)
  /-- Inclusion `base c ⊆ cell c`. -/
  base_subset_cell : ∀ c, base c ⊆ cell c
  /-- Positivity of each base measure. -/
  measure_base_pos : ∀ c, 0 < μ (base c)
  /-- Global lower height bound. -/
  hMin : ℕ
  /-- Global upper height bound. -/
  hMax : ℕ
  /-- Positivity of `hMin`. -/
  hMin_pos : 0 < hMin
  /-- Compatibility `hMin ≤ hMax`. -/
  hMin_le_hMax : hMin ≤ hMax
  /-- First-return time function on each base. -/
  ret : Fin numCells → X → ℕ
  /-- Measurability of `ret c`. -/
  measurable_ret : ∀ c, Measurable (ret c)
  /-- Uniform bounds on `ret c` over `base c`. -/
  ret_bounds : ∀ c, ∀ x ∈ base c, hMin ≤ ret c x ∧ ret c x ≤ hMax
  /-- First-return specification on `base c`. -/
  ret_spec : ∀ c, ∀ x ∈ base c,
    e^[ret c x] x ∈ base c ∧ ∀ k, 0 < k → k < ret c x → e^[k] x ∉ base c
  /-- Exhaustive covering of `cell c` by columns over `base c`. -/
  cell_covered : ∀ c, ∀ x ∈ cell c, ∃ b ∈ base c, ∃ k < ret c b, e^[k] b = x
  /-- Global measurable `(n + 1)`-coordinate binary coding map. -/
  part : X → (Fin (n + 1) → Bool)
  /-- Measurability of `part`. -/
  measurable_part : Measurable part
  /-- Cell-dependent target subword frequencies. -/
  targetFreq : Fin numCells → ∀ L : ℕ, (Fin L → (Fin (n + 1) → Bool)) → ℝ
  /-- Target frequencies lie in `[0, 1]`. -/
  targetFreq_bounds : ∀ c L w, 0 ≤ targetFreq c L w ∧ targetFreq c L w ≤ 1
  /-- Global uniform column subword-frequency error bound. -/
  errBound : ℝ
  /-- Positivity of `errBound`. -/
  errBound_pos : 0 < errBound
  /-- Global positive-frequency lower bound for words appearing in column concatenations. -/
  minFreq : ℝ
  /-- Positivity of `minFreq`. -/
  minFreq_pos : 0 < minFreq
  /-- Uniform column subword-frequency control for all cells and all `L ≤ n + 1`. -/
  column_uniform : ∀ c, ∀ b ∈ base c, ∀ L ≤ n + 1, ∀ w : Fin L → (Fin (n + 1) → Bool),
    |subwordFreq (itineraryWord e part (ret c b) b) w - targetFreq c L w| ≤ errBound
  /-- Concatenation-stable positive frequency lower bound for all cells and `L ≤ n + 1`. -/
  concat_pos_targetFreq : ∀ c, ∀ {N : ℕ} (v : Fin N → (Fin (n + 1) → Bool)),
    IsConcatOf {p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool) |
      ∃ b ∈ base c, p = ⟨ret c b, itineraryWord e part (ret c b) b⟩} v →
    ∀ L ≤ n + 1, ∀ w : Fin L → (Fin (n + 1) → Bool),
      (∃ (i : ℕ) (_ : i + L ≤ N), ∀ j : Fin L, v ⟨i + j.1, by omega⟩ = w j) →
      minFreq ≤ targetFreq c L w

/-- The column word family of cell `c` in an `HTowerStage`. -/
@[expose] def HTowerStage.columnSet {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : HTowerStage e μ n) (c : Fin S.numCells) :
    Set (Σ d : ℕ, Fin d → (Fin (n + 1) → Bool)) :=
  {p | ∃ b ∈ S.base c, p = ⟨S.ret c b, itineraryWord e S.part (S.ret c b) b⟩}

@[simp] theorem HTowerStage.mem_columnSet {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : HTowerStage e μ n) (c : Fin S.numCells)
    (p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool)) :
    p ∈ S.columnSet c ↔ ∃ b ∈ S.base c, p = ⟨S.ret c b, itineraryWord e S.part (S.ret c b) b⟩ :=
  Iff.rfl

/-- Every column word in `S.columnSet c` has length in `[S.hMin, S.hMax]`. -/
theorem HTowerStage.columnSet_bounds {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : HTowerStage e μ n) (c : Fin S.numCells)
    {p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool)} (hp : p ∈ S.columnSet c) :
    S.hMin ≤ p.1 ∧ p.1 ≤ S.hMax := by
  rcases hp with ⟨b, hb, rfl⟩
  exact S.ret_bounds c b hb

/-- Every column word in `S.columnSet c` approximates `S.targetFreq c L w` within `S.errBound`. -/
theorem HTowerStage.columnSet_uniform {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : HTowerStage e μ n) (c : Fin S.numCells)
    {p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool)} (hp : p ∈ S.columnSet c)
    {L : ℕ} (hL : L ≤ n + 1) (w : Fin L → (Fin (n + 1) → Bool)) :
    |subwordFreq p.2 w - S.targetFreq c L w| ≤ S.errBound := by
  rcases hp with ⟨b, hb, rfl⟩
  exact S.column_uniform c b hb L hL w

private def HTowerStage.retStepList {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : HTowerStage e μ n) (c : Fin S.numCells) : ℕ → S.base c → List ℕ
  | 0, _ => []
  | m + 1, b =>
      S.ret c b.1 :: S.retStepList c m ⟨e^[S.ret c b.1] b.1, (S.ret_spec c b.1 b.2).1⟩

private lemma HTowerStage.le_sum_retStepList {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : HTowerStage e μ n) (c : Fin S.numCells) :
    ∀ (m : ℕ) (b : S.base c), m * S.hMin ≤ (S.retStepList c m b).sum
  | 0, _ => by simp [HTowerStage.retStepList]
  | m + 1, b => by
    simp only [HTowerStage.retStepList, List.sum_cons]
    have h1 := (S.ret_bounds c b.1 b.2).1
    have h2 := S.le_sum_retStepList c m ⟨e^[S.ret c b.1] b.1, (S.ret_spec c b.1 b.2).1⟩
    calc (m + 1) * S.hMin = S.hMin + m * S.hMin := by ring
      _ ≤ _ := Nat.add_le_add h1 h2

private lemma HTowerStage.mem_columnSet_itineraryBlocks {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : HTowerStage e μ n) (c : Fin S.numCells) :
    ∀ (m : ℕ) (b : S.base c) (p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool)),
      p ∈ itineraryBlocks e S.part b.1 (S.retStepList c m b) → p ∈ S.columnSet c
  | 0, _, _, hp => by simp [HTowerStage.retStepList, itineraryBlocks] at hp
  | m + 1, b, p, hp => by
    simp only [HTowerStage.retStepList, itineraryBlocks, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨b.1, b.2, rfl⟩
    · exact S.mem_columnSet_itineraryBlocks c m
        ⟨e^[S.ret c b.1] b.1, (S.ret_spec c b.1 b.2).1⟩ p hp'

/-- Every finite orbit itinerary word starting from a point `x ∈ S.cell c` occurs as a contiguous
subword of a finite concatenation of columns from `S.columnSet c`. -/
theorem HTowerStage.itineraryWord_subword_of_isConcatOf {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (S : HTowerStage e μ n) (c : Fin S.numCells) {x : X} (hx : x ∈ S.cell c) (W : ℕ) :
    ∃ (R off : ℕ) (u : Fin R → (Fin (n + 1) → Bool)),
      IsConcatOf (S.columnSet c) u ∧
      ∃ _ : off + W ≤ R,
        ∀ i : Fin W, itineraryWord e S.part W x i = u ⟨off + i.1, by omega⟩ := by
  obtain ⟨b₀, hb₀, off, _, rfl⟩ := S.cell_covered c x hx
  let ds := S.retStepList c (off + W) ⟨b₀, hb₀⟩
  let R := ds.sum
  have hR : off + W ≤ R := le_trans (Nat.le_mul_of_pos_right (off + W) S.hMin_pos)
    (S.le_sum_retStepList c (off + W) ⟨b₀, hb₀⟩)
  refine ⟨R, off, itineraryWord e S.part R b₀, ?_, hR, fun i => ?_⟩
  · refine ⟨itineraryBlocks e S.part b₀ ds,
      fun p hp => S.mem_columnSet_itineraryBlocks c (off + W) ⟨b₀, hb₀⟩ p hp,
      totalLen_itineraryBlocks e S.part b₀ ds,
      fun i => itineraryWord_concat_columns e S.part b₀ ds i⟩
  · change S.part (e^[i.1] (e^[off] b₀)) = S.part (e^[off + i.1] b₀)
    rw [← Function.iterate_add_apply, add_comm i.1 off]

private noncomputable def ofCellListPart {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (cells : List (HTowerCell e μ n)) (x : X) : Fin (n + 1) → Bool := by
  classical
  exact if hx : ∃ i : Fin cells.length, x ∈ cells[i].cell then
    cells[hx.choose].part x
  else fun _ => false

private lemma ofCellList_concat_pos {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (cells : List (HTowerCell e μ n))
    (hit_eq : ∀ (i : Fin cells.length) (d : ℕ) (b : X), b ∈ cells[i].cell →
      itineraryWord e (ofCellListPart cells) d b = itineraryWord e cells[i].part d b)
    (i : Fin cells.length) {N : ℕ} (v : Fin N → (Fin (n + 1) → Bool))
    (hv : IsConcatOf {p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool) |
      ∃ b ∈ cells[i].base,
        p = ⟨cells[i].ret b, itineraryWord e (ofCellListPart cells) (cells[i].ret b) b⟩} v)
    {L : ℕ} (hL : L ≤ n + 1) (w : Fin L → (Fin (n + 1) → Bool))
    (hw : ∃ (k : ℕ) (_ : k + L ≤ N), ∀ j : Fin L, v ⟨k + j.1, by omega⟩ = w j) :
    cells[i].minFreq ≤ cells[i].targetFreq L w := by
  have hhv : IsConcatOf {p : Σ d : ℕ, Fin d → (Fin (n + 1) → Bool) |
      ∃ b ∈ cells[i].base,
        p = ⟨cells[i].ret b, itineraryWord e cells[i].part (cells[i].ret b) b⟩} v := by
    rcases hv with ⟨ws, hws_mem, hws_len, hws_eq⟩
    refine ⟨ws, fun p hp => ?_, hws_len, hws_eq⟩
    rcases hws_mem p hp with ⟨b, hb, hpb⟩
    refine ⟨b, hb, ?_⟩
    rw [hpb, hit_eq i (cells[i].ret b) b (cells[i].base_subset_cell hb)]
  exact cells[i].concat_pos_targetFreq v hhv L hL w hw

/-- Glue a nonempty finite list of pairwise disjoint `HTowerCell` covering `Set.univ` up to a
null set into a single global `HTowerStage`. -/
noncomputable def HTowerStage.ofCellList {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (cells : List (HTowerCell e μ n)) (hne : cells ≠ [])
    (hdisj : Pairwise fun i j : Fin cells.length => Disjoint (cells[i].cell) (cells[j].cell))
    (hfull : μ (⋃ i : Fin cells.length, cells[i].cell)ᶜ = 0)
    (errMax : ℝ) (herrMax : 0 < errMax)
    (herr_le : ∀ i : Fin cells.length, cells[i].errBound ≤ errMax) :
    HTowerStage e μ n := by
  classical
  have hlen_pos : 0 < cells.length := List.length_pos_iff.mpr hne
  let i₀ : Fin cells.length := ⟨0, hlen_pos⟩
  have hne_fin : (Finset.univ : Finset (Fin cells.length)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let dom : Set X := ⋃ i : Fin cells.length, cells[i].cell
  have hpart_eq : ∀ (i : Fin cells.length) (x : X), x ∈ cells[i].cell →
      ofCellListPart cells x = cells[i].part x := fun i x hx => by
    have hex : ∃ j : Fin cells.length, x ∈ cells[j].cell := ⟨i, hx⟩
    simp only [ofCellListPart, hex, ↓reduceDIte]
    have hch : hex.choose = i := by
      by_contra hne'
      exact Set.disjoint_left.mp (hdisj hne') hex.choose_spec hx
    exact congrFun (congrArg (fun j : Fin cells.length => cells[j].part) hch) x
  have hpart_meas : Measurable (ofCellListPart cells) := by
    intro s _
    have hpre : ofCellListPart cells ⁻¹' s =
        (⋃ i : Fin cells.length, cells[i].cell ∩ cells[i].part ⁻¹' s) ∪
          (domᶜ ∩ (fun _ : X => (fun _ : Fin (n + 1) => false)) ⁻¹' s) := by
      ext x
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, dom]
      by_cases hex : ∃ i : Fin cells.length, x ∈ cells[i].cell
      · rcases hex with ⟨i, hxi⟩
        constructor
        · intro hx; left; exact ⟨i, hxi, by rwa [← hpart_eq i x hxi]⟩
        · rintro (⟨j, hxj, hjs⟩ | ⟨hnd, _⟩)
          · rwa [hpart_eq j x hxj]
          · exact absurd ⟨i, hxi⟩ hnd
      · constructor
        · intro hx; right; exact ⟨hex, by simpa only [ofCellListPart, hex, ↓reduceDIte] using hx⟩
        · rintro (⟨j, hxj, _⟩ | ⟨_, hs⟩)
          · exact absurd ⟨j, hxj⟩ hex
          · simpa only [ofCellListPart, hex, ↓reduceDIte] using hs
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · exact MeasurableSet.iUnion fun i =>
        (cells[i].measurableSet_cell).inter (cells[i].measurable_part MeasurableSet.of_discrete)
    · exact (MeasurableSet.iUnion fun i => cells[i].measurableSet_cell).compl.inter
        (measurable_const MeasurableSet.of_discrete)
  have hiter_cell : ∀ (i : Fin cells.length) (k : ℕ) (x : X),
      x ∈ cells[i].cell → e^[k] x ∈ cells[i].cell := fun i k x hx => by
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact cells[i].mapsTo_cell ih
  have hit_eq : ∀ (i : Fin cells.length) (d : ℕ) (b : X), b ∈ cells[i].cell →
      itineraryWord e (ofCellListPart cells) d b =
        itineraryWord e cells[i].part d b := fun i d b hb => by
    funext k
    exact hpart_eq i (e^[k.1] b) (hiter_cell i k.1 b hb)
  let hMin : ℕ := Finset.univ.inf' hne_fin (fun i : Fin cells.length => cells[i].hMin)
  let hMax : ℕ := Finset.univ.sup' hne_fin (fun i : Fin cells.length => cells[i].hMax)
  let minFreq : ℝ :=
    Finset.univ.inf' hne_fin (fun i : Fin cells.length => cells[i].minFreq)
  have hhMin_pos : 0 < hMin := by
    rw [Finset.lt_inf'_iff]; intro i _; exact cells[i].hMin_pos
  have hhMin_le : ∀ i : Fin cells.length, hMin ≤ cells[i].hMin := fun i =>
    Finset.inf'_le _ (Finset.mem_univ i)
  have hhMax_ge : ∀ i : Fin cells.length, cells[i].hMax ≤ hMax := fun i =>
    Finset.le_sup' (f := fun j : Fin cells.length => cells[j].hMax) (Finset.mem_univ i)
  have hminF_pos : 0 < minFreq := by
    rw [Finset.lt_inf'_iff]; intro i _; exact cells[i].minFreq_pos
  have hminF_le : ∀ i : Fin cells.length, minFreq ≤ cells[i].minFreq := fun i =>
    Finset.inf'_le _ (Finset.mem_univ i)
  exact
    { dom := dom
      measurableSet_dom := MeasurableSet.iUnion fun i => cells[i].measurableSet_cell
      mapsTo_dom := fun x hx => by
        rcases mem_iUnion.mp hx with ⟨i, hxi⟩
        exact mem_iUnion.mpr ⟨i, cells[i].mapsTo_cell hxi⟩
      mapsTo_symm_dom := fun x hx => by
        rcases mem_iUnion.mp hx with ⟨i, hxi⟩
        exact mem_iUnion.mpr ⟨i, cells[i].mapsTo_symm_cell hxi⟩
      measure_dom_compl := hfull
      numCells := cells.length
      numCells_pos := hlen_pos
      cell := fun i => cells[i].cell
      measurableSet_cell := fun i => cells[i].measurableSet_cell
      pairwise_disjoint_cell := hdisj
      mapsTo_cell := fun i => cells[i].mapsTo_cell
      mapsTo_symm_cell := fun i => cells[i].mapsTo_symm_cell
      iUnion_cell := rfl
      measure_cell_pos := fun i => cells[i].measure_cell_pos
      base := fun i => cells[i].base
      measurableSet_base := fun i => cells[i].measurableSet_base
      base_subset_cell := fun i => cells[i].base_subset_cell
      measure_base_pos := fun i => cells[i].measure_base_pos
      hMin := hMin
      hMax := hMax
      hMin_pos := hhMin_pos
      hMin_le_hMax := le_trans (le_trans (hhMin_le i₀) cells[i₀].hMin_le_hMax) (hhMax_ge i₀)
      ret := fun i => cells[i].ret
      measurable_ret := fun i => cells[i].measurable_ret
      ret_bounds := fun i x hx =>
        ⟨le_trans (hhMin_le i) (cells[i].ret_bounds x hx).1,
         le_trans (cells[i].ret_bounds x hx).2 (hhMax_ge i)⟩
      ret_spec := fun i => cells[i].ret_spec
      cell_covered := fun i => cells[i].cell_covered
      part := ofCellListPart cells
      measurable_part := hpart_meas
      targetFreq := fun i => cells[i].targetFreq
      targetFreq_bounds := fun i => cells[i].targetFreq_bounds
      errBound := errMax
      errBound_pos := herrMax
      minFreq := minFreq
      minFreq_pos := hminF_pos
      column_uniform := fun i b hb L hL w => by
        rw [hit_eq i (cells[i].ret b) b (cells[i].base_subset_cell hb)]
        exact (cells[i].column_uniform b hb L hL w).trans (herr_le i)
      concat_pos_targetFreq := fun i {_} v hv L hL w hw =>
        (hminF_le i).trans (ofCellList_concat_pos cells hit_eq i v hv hL w hw) }

/-- Specification wrapper for `HTowerStage.ofCellList`: exposes `errBound`, `hMin` lower bound,
cell/base/return-time correspondence, and pointwise partition agreement without unfolding
`ofCellList`. -/
theorem HTowerStage.exists_ofCellList {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (cells : List (HTowerCell e μ n)) (hne : cells ≠ [])
    (hdisj : Pairwise fun i j : Fin cells.length => Disjoint (cells[i].cell) (cells[j].cell))
    (hfull : μ (⋃ i : Fin cells.length, cells[i].cell)ᶜ = 0)
    (errMax : ℝ) (herrMax : 0 < errMax)
    (herr_le : ∀ i : Fin cells.length, cells[i].errBound ≤ errMax) :
    ∃ S : HTowerStage e μ n,
      S.errBound = errMax ∧
      (∀ H : ℕ, (∀ i : Fin cells.length, H ≤ cells[i].hMin) → H ≤ S.hMin) ∧
      (∀ c : Fin S.numCells, ∃ i : Fin cells.length,
        S.cell c = cells[i].cell ∧ S.base c = cells[i].base ∧ S.ret c = cells[i].ret ∧
        ∀ x ∈ S.cell c, S.part x = cells[i].part x) ∧
      (∀ i : Fin cells.length, ∀ x ∈ cells[i].cell, S.part x = cells[i].part x) := by
  classical
  refine ⟨HTowerStage.ofCellList cells hne hdisj hfull errMax herrMax herr_le, rfl, ?_, ?_, ?_⟩
  · intro H hH
    dsimp only [HTowerStage.ofCellList]
    exact Finset.le_inf' _ _ fun i _ => hH i
  · intro c
    refine ⟨c, rfl, rfl, rfl, fun x hx => ?_⟩
    have hex : ∃ j : Fin cells.length, x ∈ cells[j].cell := ⟨c, hx⟩
    change ofCellListPart cells x = cells[c].part x
    simp only [ofCellListPart, hex, ↓reduceDIte]
    have hch : hex.choose = c := by
      by_contra hne'
      exact Set.disjoint_left.mp (hdisj hne') hex.choose_spec hx
    exact congrFun (congrArg (fun j : Fin cells.length => cells[j].part) hch) x
  · intro i x hx
    have hex : ∃ j : Fin cells.length, x ∈ cells[j].cell := ⟨i, hx⟩
    change ofCellListPart cells x = cells[i].part x
    simp only [ofCellListPart, hex, ↓reduceDIte]
    have hch : hex.choose = i := by
      by_contra hne'
      exact Set.disjoint_left.mp (hdisj hne') hex.choose_spec hx
    exact congrFun (congrArg (fun j : Fin cells.length => cells[j].part) hch) x

/-- Variant of `HTowerStage.exists_ofCellList` that also exposes the uniform lower bound on
`S.minFreq` from the constituent cells. -/
theorem HTowerStage.exists_ofCellList_minFreq {e : X ≃ᵐ X} {μ : Measure X} {n : ℕ}
    (cells : List (HTowerCell e μ n)) (hne : cells ≠ [])
    (hdisj : Pairwise fun i j : Fin cells.length => Disjoint (cells[i].cell) (cells[j].cell))
    (hfull : μ (⋃ i : Fin cells.length, cells[i].cell)ᶜ = 0)
    (errMax : ℝ) (herrMax : 0 < errMax)
    (herr_le : ∀ i : Fin cells.length, cells[i].errBound ≤ errMax) :
    ∃ S : HTowerStage e μ n,
      S.errBound = errMax ∧
      (∀ H : ℕ, (∀ i : Fin cells.length, H ≤ cells[i].hMin) → H ≤ S.hMin) ∧
      (∀ m : ℝ, (∀ i : Fin cells.length, m ≤ cells[i].minFreq) → m ≤ S.minFreq) ∧
      (∀ c : Fin S.numCells, ∃ i : Fin cells.length,
        S.cell c = cells[i].cell ∧ S.base c = cells[i].base ∧ S.ret c = cells[i].ret ∧
        ∀ x ∈ S.cell c, S.part x = cells[i].part x) ∧
      (∀ i : Fin cells.length, ∀ x ∈ cells[i].cell, S.part x = cells[i].part x) := by
  classical
  refine ⟨HTowerStage.ofCellList cells hne hdisj hfull errMax herrMax herr_le,
    rfl, ?_, ?_, ?_, ?_⟩
  · intro H hH
    dsimp only [HTowerStage.ofCellList]
    exact Finset.le_inf' _ _ fun i _ => hH i
  · intro m hm
    dsimp only [HTowerStage.ofCellList]
    exact Finset.le_inf' _ _ fun i _ => hm i
  · intro c
    refine ⟨c, rfl, rfl, rfl, fun x hx => ?_⟩
    have hex : ∃ j : Fin cells.length, x ∈ cells[j].cell := ⟨c, hx⟩
    change ofCellListPart cells x = cells[c].part x
    simp only [ofCellListPart, hex, ↓reduceDIte]
    have hch : hex.choose = c := by
      by_contra hne'
      exact Set.disjoint_left.mp (hdisj hne') hex.choose_spec hx
    exact congrFun (congrArg (fun j : Fin cells.length => cells[j].part) hch) x
  · intro i x hx
    have hex : ∃ j : Fin cells.length, x ∈ cells[j].cell := ⟨i, hx⟩
    change ofCellListPart cells x = cells[i].part x
    simp only [ofCellListPart, hex, ↓reduceDIte]
    have hch : hex.choose = i := by
      by_contra hne'
      exact Set.disjoint_left.mp (hdisj hne') hex.choose_spec hx
    exact congrFun (congrArg (fun j : Fin cells.length => cells[j].part) hch) x

/-- The trivial level-`0` multi-cell tower stage with constant `false` coding, a single cell
`Set.univ`, constant return time `1`, `errBound = 1/4`, and `minFreq = 1`. -/
noncomputable def hStageZero (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ] :
    HTowerStage e μ 0 where
  dom := Set.univ
  measurableSet_dom := .univ
  mapsTo_dom := mapsTo_univ _ _
  mapsTo_symm_dom := mapsTo_univ _ _
  measure_dom_compl := by simp
  numCells := 1
  numCells_pos := Nat.one_pos
  cell := fun _ => Set.univ
  measurableSet_cell := fun _ => .univ
  pairwise_disjoint_cell := fun i j hij => absurd (Subsingleton.elim i j) hij
  mapsTo_cell := fun _ => mapsTo_univ _ _
  mapsTo_symm_cell := fun _ => mapsTo_univ _ _
  iUnion_cell := by ext x; simp
  measure_cell_pos := fun _ => by simp
  base := fun _ => Set.univ
  measurableSet_base := fun _ => .univ
  base_subset_cell := fun _ => Subset.rfl
  measure_base_pos := fun _ => by simp
  hMin := 1
  hMax := 1
  hMin_pos := Nat.one_pos
  hMin_le_hMax := le_rfl
  ret := fun _ _ => 1
  measurable_ret := fun _ => measurable_const
  ret_bounds := fun _ _ _ => ⟨le_rfl, le_rfl⟩
  ret_spec := fun _ _ _ => ⟨trivial, fun k hk1 hk2 => by omega⟩
  cell_covered := fun _ x _ => ⟨x, trivial, 0, Nat.one_pos, rfl⟩
  part := fun _ _ => false
  measurable_part := measurable_const
  targetFreq := fun _ L w => if ∀ i : Fin L, ∀ j : Fin 1, w i j = false then 1 else 0
  targetFreq_bounds := fun _ L w => by split_ifs <;> norm_num
  errBound := 1 / 4
  errBound_pos := by norm_num
  minFreq := 1
  minFreq_pos := zero_lt_one
  column_uniform := fun _ b _ L hL w => by
    classical
    have hsf : subwordFreq (itineraryWord e (fun _ _ => false) 1 b) w =
        (((Finset.univ : Finset (Fin 1)).filter fun k =>
          ∃ h : k.1 + L ≤ 1, ∀ i : Fin L,
            itineraryWord e (fun _ _ => false) 1 b ⟨k.1 + i.1, by omega⟩ = w i).card : ℝ) /
          ((1 : ℕ) : ℝ) := rfl
    rw [hsf, Nat.cast_one, div_one]
    have hcard :
        ((Finset.univ : Finset (Fin 1)).filter fun k =>
          ∃ h : k.1 + L ≤ 1, ∀ i : Fin L,
            itineraryWord e (fun _ _ => false) 1 b ⟨k.1 + i.1, by omega⟩ = w i).card =
        if ∀ i : Fin L, ∀ j : Fin 1, w i j = false then 1 else 0 := by
      have h0 : (Finset.univ : Finset (Fin 1)) = {0} := by ext x; fin_cases x; simp
      rw [h0, Finset.filter_singleton]
      split_ifs with h1 h2 h2
      · simp
      · exfalso; apply h2; intro i j; rcases h1 with ⟨_, hi⟩
        have := congrFun (hi i) j; exact this.symm
      · exfalso; apply h1
        refine ⟨by omega, fun i => funext fun j => (h2 i j).symm⟩
      · simp
    rw [hcard]
    split_ifs <;> norm_num
  concat_pos_targetFreq := fun _ {N} v hv L hL w ⟨off, hoff, hw⟩ => by
    rcases hv with ⟨ws, hws_mem, hlen, hv_eq⟩
    have hv_false : ∀ k : Fin N, ∀ j : Fin 1, v k j = false := by
      intro k j
      rw [hv_eq k]
      have hcat_false : ∀ (l : List (Σ d : ℕ, Fin d → (Fin 1 → Bool))),
          (∀ p ∈ l, ∀ t : Fin p.1, ∀ j' : Fin 1, p.2 t j' = false) →
          ∀ m : Fin (totalLen l), ∀ j' : Fin 1, concatWords l m j' = false := by
        intro l
        induction l with
        | nil =>
          intro _ m
          have hm : m.1 < 0 := lt_of_lt_of_eq m.2 BlockConcatenation.totalLen_nil
          omega
        | cons p rest ih =>
          intro hall m j'
          by_cases hlt : m.1 < p.1
          · rw [BlockConcatenation.concatWords_cons_lt p.2 rest m hlt]
            exact hall p (List.mem_cons_self ..) ⟨m.1, hlt⟩ j'
          · rw [BlockConcatenation.concatWords_cons_ge p.2 rest m (not_lt.mp hlt)]
            exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) _ j'
      refine hcat_false ws ?_ ⟨k.1, hlen.symm ▸ k.2⟩ j
      intro p hp t j'
      rcases hws_mem p hp with ⟨b, _, rfl⟩
      rfl
    have hw_false : ∀ i : Fin L, ∀ j : Fin 1, w i j = false := fun i j => by
      rw [← hw i]; exact hv_false ⟨off + i.1, by omega⟩ j
    simp [hw_false]

end HTowerStageDef

/-! ### 2. Boundary-Synced Concatenation and `gcd = d` Frobenius Tiling -/

section BoundarySyncedFrobenius

/-- Word `u : Fin R → α` starts with prefix `pref : Fin K → α`. -/
@[expose] def StartsWith {α : Type*} {K R : ℕ} (pref : Fin K → α) (u : Fin R → α) : Prop :=
  ∃ _ : K ≤ R, ∀ i : Fin K, u ⟨i.1, by omega⟩ = pref i

/-- Word `u : Fin R → α` ends with suffix `suff : Fin K → α`. -/
@[expose] def EndsWith {α : Type*} {K R : ℕ} (suff : Fin K → α) (u : Fin R → α) : Prop :=
  ∃ _ : K ≤ R, ∀ i : Fin K, u ⟨R - K + i.1, by omega⟩ = suff i

/-- Concatenation of two length-`K` words `suff` and `pref` into a length-`(2 * K)` word. -/
@[expose] def concatPair {α : Type*} {K : ℕ} (suff pref : Fin K → α) : Fin (2 * K) → α :=
  fun i => if h : i.1 < K then suff ⟨i.1, h⟩ else pref ⟨i.1 - K, by omega⟩

@[simp] theorem concatPair_lt {α : Type*} {K : ℕ} (suff pref : Fin K → α)
    (i : Fin (2 * K)) (hi : i.1 < K) :
    concatPair suff pref i = suff ⟨i.1, hi⟩ := by
  simp [concatPair, hi]

@[simp] theorem concatPair_ge {α : Type*} {K : ℕ} (suff pref : Fin K → α)
    (i : Fin (2 * K)) (hi : K ≤ i.1) :
    concatPair suff pref i = pref ⟨i.1 - K, by omega⟩ := by
  simp [concatPair, not_lt.mpr hi]

private lemma concatWords_startsWith_endsWith {α : Type*} {K : ℕ}
    (pref suff : Fin K → α) :
    ∀ (ws : List (Σ d : ℕ, Fin d → α)), ws ≠ [] →
      (∀ p ∈ ws, StartsWith pref p.2 ∧ EndsWith suff p.2) →
      StartsWith pref (concatWords ws) ∧ EndsWith suff (concatWords ws)
  | [], hne, _ => absurd rfl hne
  | [p], _, hall => by
    rcases hall p (List.mem_cons_self ..) with ⟨⟨h1, hpref⟩, ⟨h2, hsuff⟩⟩
    have hlen : totalLen [p] = p.1 := by
      rw [BlockConcatenation.totalLen_cons, BlockConcatenation.totalLen_nil, add_zero]
    refine ⟨⟨by omega, fun i => ?_⟩, ⟨by omega, fun i => ?_⟩⟩
    · rw [BlockConcatenation.concatWords_singleton]; exact hpref i
    · rw [BlockConcatenation.concatWords_singleton]
      have : totalLen [p] - K + i.1 = p.1 - K + i.1 := by omega
      convert hsuff i using 2
      exact Fin.ext this
  | ⟨pd, pu⟩ :: q :: rest, _, hall => by
    have hp := hall ⟨pd, pu⟩ (List.mem_cons_self ..)
    have htail := concatWords_startsWith_endsWith pref suff (q :: rest) (List.cons_ne_nil q rest)
      (fun r hr => hall r (List.mem_cons_of_mem _ hr))
    rcases hp.1 with ⟨hpK, hp_pref⟩
    rcases htail.2 with ⟨htK, ht_suff⟩
    dsimp only at hpK
    have hlen : totalLen (⟨pd, pu⟩ :: q :: rest) = pd + totalLen (q :: rest) :=
      BlockConcatenation.totalLen_cons ⟨pd, pu⟩ (q :: rest)
    refine ⟨⟨by omega, fun i => ?_⟩, ⟨by omega, fun i => ?_⟩⟩
    · rw [BlockConcatenation.concatWords_cons_lt pu (q :: rest) ⟨i.1, by omega⟩
        (by dsimp only; omega)]
      exact hp_pref i
    · rw [BlockConcatenation.concatWords_cons_ge pu (q :: rest)
        ⟨totalLen (⟨pd, pu⟩ :: q :: rest) - K + i.1, by omega⟩ (by dsimp only; omega)]
      have hidx : totalLen (⟨pd, pu⟩ :: q :: rest) - K + i.1 - pd =
          totalLen (q :: rest) - K + i.1 := by omega
      convert ht_suff i using 2
      exact Fin.ext hidx

/-- **Boundary-Synced Concatenation Safety Lemma**: if every block in `𝒲` starts with `pref`
(length `K`), ends with `suff` (length `K`), and contains only allowed subwords of length `L ≤ K`,
and `concatPair suff pref` contains only allowed subwords of length `L ≤ K`, then every length-`L`
(`L ≤ K`) subword of any `IsConcatOf 𝒲` word is allowed. -/
theorem subword_allowed_of_isConcatOf_boundarySynced {α : Type*} {K : ℕ}
    (pref suff : Fin K → α) (𝒲 : Set (Σ d : ℕ, Fin d → α))
    (Allowed : ∀ L : ℕ, (Fin L → α) → Prop)
    (hblock_bd : ∀ p ∈ 𝒲, StartsWith pref p.2 ∧ EndsWith suff p.2)
    (hblock_ok : ∀ p ∈ 𝒲, ∀ L ≤ K, ∀ w : Fin L → α,
      (∃ (i : ℕ) (_ : i + L ≤ p.1), ∀ j : Fin L, p.2 ⟨i + j.1, by omega⟩ = w j) →
      Allowed L w)
    (hseam_ok : ∀ L ≤ K, ∀ w : Fin L → α,
      (∃ (i : ℕ) (_ : i + L ≤ 2 * K),
        ∀ j : Fin L, concatPair suff pref ⟨i + j.1, by omega⟩ = w j) →
      Allowed L w)
    {N : ℕ} (v : Fin N → α) (hv : IsConcatOf 𝒲 v)
    {L : ℕ} (hL : L ≤ K) (w : Fin L → α)
    (hw : ∃ (i : ℕ) (_ : i + L ≤ N), ∀ j : Fin L, v ⟨i + j.1, by omega⟩ = w j) :
    Allowed L w := by
  rcases hv with ⟨ws, hws_mem, hlen, hv_eq⟩
  rcases hw with ⟨off, hoff, hw_eq⟩
  have hcat_ok : ∀ (l : List (Σ d : ℕ, Fin d → α)),
      (∀ p ∈ l, p ∈ 𝒲) →
      ∀ (a : ℕ) (_ : a + L ≤ totalLen l),
        (∀ j : Fin L, concatWords l ⟨a + j.1, by omega⟩ = w j) →
        Allowed L w := by
    intro l
    induction l with
    | nil =>
      intro _ a ha hEq
      have hL0 : L = 0 := by rw [BlockConcatenation.totalLen_nil] at ha; omega
      subst hL0
      refine hseam_ok 0 (Nat.zero_le K) w ⟨0, by omega, fun j => Fin.elim0 j⟩
    | cons p rest ih =>
      rcases p with ⟨pd, pu⟩
      intro hmem a ha hEq
      have hlen_c : totalLen (⟨pd, pu⟩ :: rest) = pd + totalLen rest :=
        BlockConcatenation.totalLen_cons ⟨pd, pu⟩ rest
      have hp_mem : (⟨pd, pu⟩ : Σ d : ℕ, Fin d → α) ∈ 𝒲 := hmem ⟨pd, pu⟩ (List.mem_cons_self ..)
      have hrest_mem : ∀ q ∈ rest, q ∈ 𝒲 := fun q hq => hmem q (List.mem_cons_of_mem _ hq)
      by_cases h1 : a + L ≤ pd
      · refine hblock_ok ⟨pd, pu⟩ hp_mem L hL w ⟨a, h1, fun j => ?_⟩
        have hj := hEq j
        rw [BlockConcatenation.concatWords_cons_lt pu rest ⟨a + j.1, by omega⟩
          (by dsimp only; omega)] at hj
        exact hj
      · by_cases h2 : pd ≤ a
        · refine ih hrest_mem (a - pd) (by omega) fun j => ?_
          have hj := hEq j
          rw [BlockConcatenation.concatWords_cons_ge pu rest ⟨a + j.1, by omega⟩
            (by dsimp only; omega)] at hj
          have hidx : a - pd + j.1 = a + j.1 - pd := by omega
          convert hj using 2
          exact Fin.ext hidx
        · -- Subword straddles the boundary between `⟨pd, pu⟩` and `rest`!
          have hrest_ne : rest ≠ [] := by
            intro hnil
            subst hnil
            rw [BlockConcatenation.totalLen_nil, add_zero] at hlen_c
            omega
          rcases (hblock_bd ⟨pd, pu⟩ hp_mem).2 with ⟨hpK, hp_suff⟩
          dsimp only at hpK
          rcases (concatWords_startsWith_endsWith pref suff rest hrest_ne
            (fun q hq => hblock_bd q (hrest_mem q hq))).1 with ⟨hrK, hr_pref⟩
          have ha_lt : a < pd := not_le.mp h2
          have ha_ge : pd - K ≤ a := by omega
          refine hseam_ok L hL w ⟨K - (pd - a), by omega, fun j => ?_⟩
          have hj := hEq j
          dsimp only [concatPair]
          split_ifs with hlt
          · rw [BlockConcatenation.concatWords_cons_lt pu rest
              ⟨a + j.1, by omega⟩ (by dsimp only; omega)] at hj
            rw [← hj]
            have hidx : pd - K + (K - (pd - a) + j.1) = a + j.1 := by omega
            convert (hp_suff ⟨K - (pd - a) + j.1, hlt⟩).symm using 2
            exact Fin.ext hidx.symm
          · rw [BlockConcatenation.concatWords_cons_ge pu rest
              ⟨a + j.1, by omega⟩ (by dsimp only; omega)] at hj
            rw [← hj]
            have hidx : K - (pd - a) + j.1 - K = a + j.1 - pd := by omega
            convert (hr_pref ⟨K - (pd - a) + j.1 - K, by omega⟩).symm using 2
            exact Fin.ext hidx.symm
  refine hcat_ok ws hws_mem off (by omega) fun j => ?_
  rw [← hw_eq j, hv_eq ⟨off + j.1, by omega⟩]

/-- **Generalized `gcd = d` Frobenius Tiling Lemma**: given a finite family `{u i}_{i ∈ s}` whose
lengths are at least `h > 0`, all divisible by `d > 0`, with `s.gcd (fun i => (u i).1) = d`, and
approximating `c L w ∈ [0, 1]` within `δ` for all `L ≤ Lmax`, there exists `F ≥ 1` such that every
multiple `R` of `d` with `F * d ≤ R` is realized by a concatenation `v` of `{u i : i ∈ s}` whose
subword frequencies lie within `δ + Lmax / h` of `c L w` for all `L ≤ Lmax`. -/
theorem exists_frobenius_word_of_gcd_good_blocks {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (u : ι → Σ n : ℕ, Fin n → α) (d Lmax h : ℕ)
    (c : ∀ L : ℕ, (Fin L → α) → ℝ) (δ : ℝ)
    (hd : 0 < d) (hh : 0 < h) (hδ : 0 ≤ δ)
    (hc : ∀ L ≤ Lmax, ∀ w : Fin L → α, 0 ≤ c L w ∧ c L w ≤ 1)
    (hlen : ∀ i ∈ s, h ≤ (u i).1)
    (hdvd : ∀ i ∈ s, d ∣ (u i).1)
    (hgcd : s.gcd (fun i => (u i).1) = d)
    (hgood : ∀ i ∈ s, ∀ L ≤ Lmax, ∀ w : Fin L → α, |subwordFreq (u i).2 w - c L w| ≤ δ) :
    ∃ F : ℕ, 1 ≤ F ∧ ∀ R : ℕ, F * d ≤ R → d ∣ R →
      ∃ v : Fin R → α,
        IsConcatOf ((fun i => u i) '' (s : Set ι)) v ∧
        ∀ L ≤ Lmax, ∀ w : Fin L → α,
          |subwordFreq v w - c L w| ≤ δ + (Lmax : ℝ) / (h : ℝ) := by
  let q : ι → ℕ := fun i => (u i).1 / d
  have hq_mul : ∀ i ∈ s, q i * d = (u i).1 := fun i hi => Nat.div_mul_cancel (hdvd i hi)
  have hq1 : ∀ i ∈ s, 1 ≤ q i := fun i hi => by
    have h1 : 1 ≤ (u i).1 := by have := hlen i hi; omega
    have hmul := hq_mul i hi
    by_contra h0
    have hz : q i = 0 := by omega
    rw [hz, zero_mul] at hmul; omega
  have hq_gcd : s.gcd q = 1 := by
    have hd_mul : d * s.gcd q ∣ d := by
      conv_rhs => rw [← hgcd]
      refine Finset.dvd_gcd fun i hi => ?_
      rw [← hq_mul i hi, mul_comm (q i) d]
      exact Nat.mul_dvd_mul_left d (Finset.gcd_dvd hi)
    have h1 : s.gcd q ∣ 1 := (Nat.mul_dvd_mul_iff_left hd).mp (by simpa using hd_mul)
    exact Nat.eq_one_of_dvd_one h1
  rcases Dynamics.exists_sum_mul_eq_of_finset_gcd_eq_one s q hq1 hq_gcd with ⟨G, hG⟩
  refine ⟨max G 1, le_max_right G 1, fun R hR hRdvd => ?_⟩
  let Q : ℕ := R / d
  have hQd : Q * d = R := Nat.div_mul_cancel hRdvd
  have hGQ : G ≤ Q := by
    have h1 : G * d ≤ Q * d := by
      calc G * d ≤ max G 1 * d := Nat.mul_le_mul_right d (le_max_left G 1)
        _ ≤ R := hR
        _ = Q * d := hQd.symm
    exact Nat.le_of_mul_le_mul_right h1 hd
  have hRpos : 0 < R := by
    have : 1 * d ≤ max G 1 * d := Nat.mul_le_mul_right d (le_max_right G 1)
    omega
  rcases hG Q hGQ with ⟨m, hm⟩
  let ws : List (Σ n : ℕ, Fin n → α) :=
    (s.toList.map fun i => List.replicate (m i) (u i)).flatten
  have hlen_ws : totalLen ws = R := by
    have hflat : ∀ (l : List (List (Σ n : ℕ, Fin n → α))),
        totalLen l.flatten = (l.map totalLen).sum := fun l => by
      induction l with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.flatten_cons, BlockConcatenation.totalLen_append, List.map_cons,
          List.sum_cons, ih]
    rw [hflat, List.map_map]
    have hfun : (totalLen ∘ fun i => List.replicate (m i) (u i)) =
        fun i => m i * (u i).1 := funext fun i => BlockConcatenation.totalLen_replicate (m i) (u i)
    rw [hfun]
    have hsum : (s.toList.map fun i => m i * (u i).1).sum = ∑ i ∈ s, m i * (u i).1 := by
      calc (s.toList.map fun i => m i * (u i).1).sum
          = (Multiset.map (fun i => m i * (u i).1) (s.toList : Multiset ι)).sum := rfl
        _ = (s.val.map fun i => m i * (u i).1).sum := by rw [Finset.coe_toList]
        _ = ∑ i ∈ s, m i * (u i).1 := rfl
    rw [hsum]
    calc ∑ i ∈ s, m i * (u i).1
        = ∑ i ∈ s, m i * (q i * d) := Finset.sum_congr rfl fun i hi => by rw [hq_mul i hi]
      _ = (∑ i ∈ s, m i * q i) * d := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = Q * d := by rw [hm]
      _ = R := hQd
  have hws_ne : ws ≠ [] := fun hnil => by
    rw [hnil, BlockConcatenation.totalLen_nil] at hlen_ws; omega
  have hmem_ws : ∀ p ∈ ws, p ∈ (fun i => u i) '' (s : Set ι) := by
    intro p hp; rw [List.mem_flatten] at hp
    rcases hp with ⟨l, hl, hpl⟩; rw [List.mem_map] at hl
    rcases hl with ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_toList.mp hi, (List.mem_replicate.mp hpl).2.symm⟩
  let v : Fin R → α := fun k => concatWords ws ⟨k.1, hlen_ws.symm ▸ k.2⟩
  refine ⟨v, ⟨ws, hmem_ws, hlen_ws, fun _ => rfl⟩, fun L hL w => ?_⟩
  have hcongr : subwordFreq v w = subwordFreq (concatWords ws) w := by
    have hsf_v : subwordFreq v w =
        (((Finset.univ : Finset (Fin R)).filter fun k =>
          ∃ h : k.1 + L ≤ R, ∀ i : Fin L, v ⟨k.1 + i.1, by omega⟩ = w i).card : ℝ) /
          (R : ℝ) := rfl
    have hsf_ws : subwordFreq (concatWords ws) w =
        (((Finset.univ : Finset (Fin (totalLen ws))).filter fun k =>
          ∃ h : k.1 + L ≤ totalLen ws, ∀ i : Fin L,
            concatWords ws ⟨k.1 + i.1, by omega⟩ = w i).card : ℝ) /
          (totalLen ws : ℝ) := rfl
    rw [hsf_v, hsf_ws]
    congr 1
    · norm_cast
      refine Finset.card_bij (fun k _ => ⟨k.1, hlen_ws.symm ▸ k.2⟩) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rcases hk with ⟨hkL, hkw⟩
        exact ⟨by omega, fun j => by simpa [v] using hkw j⟩
      · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hk with ⟨hkL, hkw⟩
        refine ⟨⟨k.1, hlen_ws ▸ k.2⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, fun j => by simpa [v] using hkw j⟩
    · exact_mod_cast hlen_ws.symm
  rw [hcongr]
  have hstep := abs_subwordFreq_concatWords_sub_le ws L h w (c L w) δ hh hws_ne
    (hc L hL w).1 (hc L hL w).2 hδ
    (fun p hp => by rcases hmem_ws p hp with ⟨i, hi, rfl⟩; exact hlen i hi)
    (fun p hp => by rcases hmem_ws p hp with ⟨i, hi, rfl⟩; exact hgood i hi L hL w)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hL_le : (L : ℝ) / (h : ℝ) ≤ (Lmax : ℝ) / (h : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hL) hh_pos.le
  linarith

end BoundarySyncedFrobenius

/-! ### 3. Non-Ergodic Birkhoff & Conditional Expectation Helpers -/

section NonErgodicBirkhoff

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_iterate_eqv (e : X ≃ᵐ X) : ∀ k : ℕ, Measurable (e^[k])
  | 0 => measurable_id
  | k + 1 => by rw [Function.iterate_succ]; exact (measurable_iterate_eqv e k).comp e.measurable

/-- Strictly two-sided `e`-invariant Birkhoff limits for a finite family of measurable indicator
sets on a finite measure-preserving system `(X, μ, e)`, packaged on a full-measure two-sided
`e`-invariant measurable domain `Ω`. -/
theorem exists_strictly_invariant_birkhoff_limits_fin {ι : Type*} [Countable ι]
    (e : X ≃ᵐ X) (μ : Measure X) [IsFiniteMeasure μ]
    (hmp : MeasurePreserving e μ μ) (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    ∃ (f : ι → X → ℝ) (Ω : Set X),
      (∀ i, Measurable (f i)) ∧
      MeasurableSet Ω ∧
      MapsTo e Ω Ω ∧
      MapsTo e.symm Ω Ω ∧
      μ Ωᶜ = 0 ∧
      (∀ i, ∀ x ∈ Ω, f i (e x) = f i x ∧ f i (e.symm x) = f i x) ∧
      (∀ i, ∀ x ∈ Ω, 0 ≤ f i x ∧ f i x ≤ 1) ∧
      (∀ i, ∀ x ∈ Ω, Tendsto (fun W => birkhoffAverage ℝ (e : X → X)
        ((A i).indicator fun _ => (1 : ℝ)) W x) atTop (𝓝 (f i x))) ∧
      (∀ i, ∀ x ∈ Ω, f i x = 0 → x ∉ A i) := by
  classical
  let ind : ι → X → ℝ := fun i => (A i).indicator fun _ => (1 : ℝ)
  let f : ι → X → ℝ := fun i => μ[ind i | MeasurableSpace.invariants (e : X → X)]
  have hf_meas : ∀ i, Measurable (f i) := fun i =>
    (stronglyMeasurable_condExp.mono (MeasurableSpace.invariants_le _)).measurable
  have hind_int : ∀ i, Integrable (ind i) μ := fun i =>
    (integrable_const (1 : ℝ)).indicator (hA i)
  have hf_birk : ∀ i, ∀ᵐ x ∂μ,
      Tendsto (fun W => birkhoffAverage ℝ (e : X → X) (ind i) W x) atTop (𝓝 (f i x)) := fun i =>
    hmp.ae_tendsto_birkhoffAverage_condExp (hind_int i)
  -- Show μ ({x | f i x = 0} ∩ A i) = 0 via defining integral identity of condExp.
  have hzero_null : ∀ i, μ ({x : X | f i x = 0} ∩ A i) = 0 := fun i => by
    let Z : Set X := {x : X | f i x = 0}
    have hZ_inv : MeasurableSet[MeasurableSpace.invariants (e : X → X)] Z :=
      stronglyMeasurable_condExp.measurable (measurableSet_singleton (0 : ℝ))
    have hZ_m : MeasurableSet Z := MeasurableSpace.invariants_le _ Z hZ_inv
    have hint_eq : ∫ x in Z, ind i x ∂μ = ∫ x in Z, f i x ∂μ :=
      (setIntegral_condExp (MeasurableSpace.invariants_le _) (hind_int i) hZ_inv).symm
    have hrhs0 : ∫ x in Z, f i x ∂μ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => hx
    have hlhs : ∫ x in Z, ind i x ∂μ = μ.real (Z ∩ A i) := by
      rw [setIntegral_indicator (hA i), setIntegral_const, smul_eq_mul, mul_one]
    have hreal0 : μ.real (Z ∩ A i) = 0 := by rw [← hlhs, hint_eq, hrhs0]
    exact (ENNReal.toReal_eq_zero_iff (μ (Z ∩ A i))).mp hreal0 |>.resolve_right
      (measure_ne_top μ _)
  -- Measurable set where Birkhoff average of ind i converges to f i x.
  have hconv_set : ∀ i, ∃ G : Set X, MeasurableSet G ∧ μ Gᶜ = 0 ∧
      ∀ x ∈ G, Tendsto (fun W => birkhoffAverage ℝ (e : X → X) (ind i) W x) atTop (𝓝 (f i x)) := by
    intro i
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null
      (ae_iff.mp (hf_birk i))
    refine ⟨Nᶜ, hN_meas.compl, by simpa using hN_zero, fun x hx => ?_⟩
    by_contra hnc
    exact hx (hN_sub hnc)
  choose Gi hGi_m hGi_null hGi_tend using hconv_set
  -- Invariance of f i holds a.e. (and hence on a measurable full-measure set).
  have hinv_ae : ∀ i, ∀ᵐ x ∂μ, f i (e x) = f i x := fun i => by
    have h1 := hf_birk i
    have h2 : ∀ᵐ x ∂μ, Tendsto (fun W => birkhoffAverage ℝ (e : X → X) (ind i) W (e x))
        atTop (𝓝 (f i (e x))) := hmp.quasiMeasurePreserving.ae h1
    filter_upwards [h1, h2] with x hx1 hx2
    have hdiff : Tendsto (fun W => birkhoffAverage ℝ (e : X → X) (ind i) W (e x) -
        birkhoffAverage ℝ (e : X → X) (ind i) W x) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨W₀, hW₀⟩ := exists_nat_gt (2 / ε)
      refine ⟨max 1 W₀, fun W hW => ?_⟩
      have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by have := le_max_left 1 W₀; omega)
      have htel : birkhoffSum (e : X → X) (ind i) W (e x) -
          birkhoffSum (e : X → X) (ind i) W x = ind i (e^[W] x) - ind i x := by
        clear * -
        induction W with
        | zero => simp [birkhoffSum]
        | succ n ih =>
          simp only [birkhoffSum_succ, Pi.add_apply, Function.comp_apply,
            ← Function.iterate_succ_apply]
          linarith
      have hba : birkhoffAverage ℝ (e : X → X) (ind i) W (e x) -
          birkhoffAverage ℝ (e : X → X) (ind i) W x = (ind i (e^[W] x) - ind i x) / (W : ℝ) := by
        simp only [birkhoffAverage, smul_eq_mul, inv_mul_eq_div]
        rw [← sub_div, htel]
      rw [Real.dist_eq, sub_zero, hba, abs_div, abs_of_pos hWpos]
      have hbnd : ∀ y, |ind i y| ≤ 1 := fun y => by
        by_cases hy : y ∈ A i <;> simp [ind, hy]
      have hnum : |ind i (e^[W] x) - ind i x| ≤ 2 := by
        calc |ind i (e^[W] x) - ind i x|
            ≤ |ind i (e^[W] x)| + |ind i x| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hbnd _) (hbnd _)
          _ = 2 := by norm_num
      have hWgt : 2 / ε < (W : ℝ) :=
        lt_of_lt_of_le hW₀ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hW))
      rw [div_lt_iff₀ hWpos]
      rw [div_lt_iff₀ hε] at hWgt
      linarith
    exact sub_eq_zero.mp (tendsto_nhds_unique (hx2.sub hx1) hdiff)
  let Bad0 : Set X := ⋃ i : ι,
    ((Gi i)ᶜ ∪ ({x : X | f i x = 0} ∩ A i) ∪ {x : X | f i (e x) ≠ f i x})
  have hBad0_m : MeasurableSet Bad0 :=
    MeasurableSet.iUnion fun i =>
      (((hGi_m i).compl).union
        (((hf_meas i) (measurableSet_singleton 0)).inter (hA i))).union
        (measurableSet_eq_fun ((hf_meas i).comp e.measurable) (hf_meas i)).compl
  have hBad0_null : μ Bad0 = 0 := by
    refine measure_iUnion_null fun i =>
      measure_union_null (measure_union_null (hGi_null i) (hzero_null i)) ?_
    exact ae_iff.mp (hinv_ae i)
  let Nsat : Set X := orbitSaturation e Bad0
  have hNsat_m : MeasurableSet Nsat := measurableSet_orbitSaturation e hBad0_m
  have hNsat_null : μ Nsat = 0 := by
    have himg_eq : ∀ (T : X ≃ᵐ X) (n : ℕ) (S : Set X),
        (T : X → X)^[n] '' S = (T.symm : X → X)^[n] ⁻¹' S := fun T n S => by
      have hc1 : ∀ m : ℕ, ∀ x : X, (T.symm : X → X)^[m] ((T : X → X)^[m] x) = x := fun m => by
        induction m with
        | zero => intro x; rfl
        | succ m ih =>
          intro x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, T.symm_apply_apply]
      have hc2 : ∀ m : ℕ, ∀ x : X, (T : X → X)^[m] ((T.symm : X → X)^[m] x) = x := fun m => by
        induction m with
        | zero => intro x; rfl
        | succ m ih =>
          intro x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, T.apply_symm_apply]
      ext x; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨v, hv, hxv⟩ => hxv ▸ by rwa [hc1],
        fun hx => ⟨(T.symm : X → X)^[n] x, hx, hc2 n x⟩⟩
    dsimp only [Nsat]
    rw [orbitSaturation_def]
    refine measure_union_null
      (measure_iUnion_null fun n => by
        rw [himg_eq e n Bad0, ((hmp.symm e).iterate n).measure_preimage hBad0_m.nullMeasurableSet]
        exact hBad0_null)
      (measure_iUnion_null fun n => by
        rw [himg_eq e.symm n Bad0, MeasurableEquiv.symm_symm,
          (hmp.iterate n).measure_preimage hBad0_m.nullMeasurableSet]
        exact hBad0_null)
  let Ω : Set X := Nsatᶜ
  have hΩ_m : MeasurableSet Ω := hNsat_m.compl
  have hΩ_null : μ Ωᶜ = 0 := by simpa [Ω] using hNsat_null
  have hΩ_fwd : MapsTo e Ω Ω := fun x hx he => by
    have hpre : x ∈ e ⁻¹' Nsat := he
    rw [preimage_orbitSaturation] at hpre
    exact hx hpre
  have hΩ_bwd : MapsTo e.symm Ω Ω := fun x hx he => by
    have himg : e (e.symm x) ∈ e '' Nsat := ⟨e.symm x, he, rfl⟩
    rw [e.apply_symm_apply, image_orbitSaturation] at himg
    exact hx himg
  have hΩ_not_bad : ∀ x ∈ Ω, x ∉ Bad0 := fun x hx hbad =>
    hx (subset_orbitSaturation e Bad0 hbad)
  refine ⟨f, Ω, hf_meas, hΩ_m, hΩ_fwd, hΩ_bwd, hΩ_null, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    have h1 : f i (e x) = f i x := by
      by_contra hne
      exact hΩ_not_bad x hx (mem_iUnion.mpr ⟨i, Or.inr hne⟩)
    have h2 : f i (e.symm x) = f i x := by
      have hx' : e.symm x ∈ Ω := hΩ_bwd hx
      have heq : f i (e (e.symm x)) = f i (e.symm x) := by
        by_contra hne
        exact hΩ_not_bad (e.symm x) hx' (mem_iUnion.mpr ⟨i, Or.inr hne⟩)
      rw [e.apply_symm_apply] at heq
      exact heq.symm
    exact ⟨h1, h2⟩
  · intro i x hx
    have htend :
        Tendsto (fun W => birkhoffAverage ℝ (e : X → X) (ind i) W x) atTop (𝓝 (f i x)) := by
      refine hGi_tend i x ?_
      by_contra hni
      exact hΩ_not_bad x hx (mem_iUnion.mpr ⟨i, Or.inl (Or.inl hni)⟩)
    have h0 : 0 ≤ f i x := ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun W _ => by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
      by_cases hk : e^[k] x ∈ A i <;> simp [ind, hk]⟩)
    have h1 : f i x ≤ 1 := le_of_tendsto htend (eventually_atTop.mpr ⟨1, fun W hW => by
      have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
      rw [div_le_one hWpos]
      calc ∑ k ∈ Finset.range W, ind i (e^[k] x)
          ≤ ∑ _k ∈ Finset.range W, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
            by_cases hk : e^[k] x ∈ A i <;> simp [ind, hk]
        _ = (W : ℝ) := by simp⟩)
    exact ⟨h0, h1⟩
  · intro i x hx
    refine hGi_tend i x ?_
    by_contra hni
    exact hΩ_not_bad x hx (mem_iUnion.mpr ⟨i, Or.inl (Or.inl hni)⟩)
  · intro i x hx hf0 hA_mem
    exact hΩ_not_bad x hx (mem_iUnion.mpr ⟨i, Or.inl (Or.inr ⟨hf0, hA_mem⟩)⟩)

end NonErgodicBirkhoff

/-! ### 4. Pigeonhole Integral Bound for Shifted Alpern Multitowers -/

section PigeonholeAlpern

variable {U : Type*} [MeasurableSpace U]

private lemma iterate_image_eq_symm_preimage_U (T : U ≃ᵐ U) (k : ℕ) (A : Set U) :
    (T : U → U)^[k] '' A = (T.symm : U → U)^[k] ⁻¹' A := by
  have hcancel1 : ∀ m : ℕ, ∀ u : U, (T.symm : U → U)^[m] ((T : U → U)^[m] u) = u := by
    intro m; induction m with
    | zero => intro u; rfl
    | succ m ih =>
      intro u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, T.symm_apply_apply]
  have hcancel2 : ∀ m : ℕ, ∀ u : U, (T : U → U)^[m] ((T.symm : U → U)^[m] u) = u := by
    intro m; induction m with
    | zero => intro u; rfl
    | succ m ih =>
      intro u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, T.apply_symm_apply]
  ext u
  simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨v, hv, huv⟩ => huv ▸ by rwa [hcancel1],
    fun hu => ⟨(T.symm : U → U)^[k] u, hu, hcancel2 k u⟩⟩

/-- **Pigeonhole Shift Estimate for `(M, M + 1)` Alpern Multitowers**: given a finite
measure-preserving equivalence `(U, ν, T)`, a measurable return-weight `R : U → ℕ`, a measurable
bad set `Bad ⊆ U`, an integer `M ≥ 1`, a truncation threshold `N_cut`, and pairwise disjoint
measurable tower bases `C₀, C₁` whose `M` (resp. `M + 1`) forward iterates are pairwise disjoint
and cover `U` mod `ν`, there exists a shift `j : Fin M` such that the shifted bases
`C₀' = T^[j] '' C₀`, `C₁' = T^[j] '' C₁` still form a valid `(M, M + 1)` multitower covering `U`
mod `ν` and satisfy
`∫⁻ b in (C₀' ∪ C₁') ∩ Bad, (∑ i < M + 1, R (T^[i] b)) ∂ν ≤`
`((M + 1) / M) * (N_cut * ν Bad + ∫⁻ u in {R > N_cut}, R u ∂ν)`. -/
theorem exists_shifted_alpern_tower_lintegral_bound
    (T : U ≃ᵐ U) (ν : Measure U) (hT : MeasurePreserving T ν ν)
    (R : U → ℕ) (hR : Measurable R)
    (Bad : Set U) (hBad : MeasurableSet Bad)
    (M : ℕ) (hM : 1 ≤ M) (N_cut : ℕ)
    (C₀ C₁ : Set U) (hC₀ : MeasurableSet C₀) (hC₁ : MeasurableSet C₁)
    (hdisj₀₀ : ∀ k₁ < M, ∀ k₂ < M, k₁ ≠ k₂ →
      Disjoint ((T : U → U)^[k₁] '' C₀) ((T : U → U)^[k₂] '' C₀))
    (hdisj₁₁ : ∀ k₁ < M + 1, ∀ k₂ < M + 1, k₁ ≠ k₂ →
      Disjoint ((T : U → U)^[k₁] '' C₁) ((T : U → U)^[k₂] '' C₁))
    (hdisj₀₁ : ∀ k₁ < M, ∀ k₂ < M + 1, Disjoint ((T : U → U)^[k₁] '' C₀) ((T : U → U)^[k₂] '' C₁))
    (hcov : ν (Set.univ \ ((⋃ k ∈ Finset.range M, (T : U → U)^[k] '' C₀) ∪
        (⋃ k ∈ Finset.range (M + 1), (T : U → U)^[k] '' C₁))) = 0) :
    ∃ j : Fin M,
      let C₀' := (T : U → U)^[j.1] '' C₀
      let C₁' := (T : U → U)^[j.1] '' C₁
      MeasurableSet C₀' ∧ MeasurableSet C₁' ∧
      (∀ k₁ < M, ∀ k₂ < M, k₁ ≠ k₂ →
        Disjoint ((T : U → U)^[k₁] '' C₀') ((T : U → U)^[k₂] '' C₀')) ∧
      (∀ k₁ < M + 1, ∀ k₂ < M + 1, k₁ ≠ k₂ →
        Disjoint ((T : U → U)^[k₁] '' C₁') ((T : U → U)^[k₂] '' C₁')) ∧
      (∀ k₁ < M, ∀ k₂ < M + 1, Disjoint ((T : U → U)^[k₁] '' C₀') ((T : U → U)^[k₂] '' C₁')) ∧
      ν (Set.univ \ ((⋃ k ∈ Finset.range M, (T : U → U)^[k] '' C₀') ∪
        (⋃ k ∈ Finset.range (M + 1), (T : U → U)^[k] '' C₁'))) = 0 ∧
      (M : ℝ≥0∞) * ∫⁻ b in (C₀' ∪ C₁') ∩ Bad,
        (∑ i ∈ Finset.range (M + 1), (R ((T : U → U)^[i] b) : ℝ≥0∞)) ∂ν ≤
      ((M + 1 : ℕ) : ℝ≥0∞) * ((N_cut : ℝ≥0∞) * ν Bad +
        ∫⁻ u in {u : U | N_cut < R u}, (R u : ℝ≥0∞) ∂ν) := by
  classical
  have hcast_meas : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_from_top
  let f : U → ℝ≥0∞ := fun b =>
    Bad.indicator (fun u => ∑ i ∈ Finset.range (M + 1), (R ((T : U → U)^[i] u) : ℝ≥0∞)) b
  have hf_meas : Measurable f := by
    refine Measurable.indicator ?_ hBad
    refine Finset.measurable_sum _ fun i _ => ?_
    exact hcast_meas.comp (hR.comp (measurable_iterate_eqv T i))
  let B : Fin M → Set U := fun j => (T : U → U)^[j.1] '' (C₀ ∪ C₁)
  have hB_meas : ∀ j : Fin M, MeasurableSet (B j) := fun j => by
    dsimp only [B]
    rw [iterate_image_eq_symm_preimage_U]
    exact measurable_iterate_eqv T.symm j.1 (hC₀.union hC₁)
  have hB_disj : Pairwise fun j₁ j₂ : Fin M => Disjoint (B j₁) (B j₂) := fun j₁ j₂ hne => by
    have hval : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
    simp only [B, Set.image_union, Set.disjoint_union_left, Set.disjoint_union_right]
    exact ⟨⟨hdisj₀₀ j₁.1 j₁.2 j₂.1 j₂.2 hval, (hdisj₀₁ j₂.1 j₂.2 j₁.1 (by omega)).symm⟩,
      ⟨hdisj₀₁ j₁.1 j₁.2 j₂.1 (by omega), hdisj₁₁ j₁.1 (by omega) j₂.1 (by omega) hval⟩⟩
  have hsum_le : ∑ j : Fin M, ∫⁻ b in B j, f b ∂ν ≤ ∫⁻ b, f b ∂ν := by
    have hmsum : ∑ j : Fin M, ∫⁻ b in B j, f b ∂ν =
        ∫⁻ b, f b ∂(Measure.sum fun j : Fin M => ν.restrict (B j)) := by
      rw [lintegral_sum_measure, tsum_fintype]
    rw [hmsum]
    have hle : (Measure.sum fun j : Fin M => ν.restrict (B j)) ≤ ν := by
      refine Measure.le_iff.mpr fun s hs => ?_
      rw [Measure.sum_apply _ hs, tsum_fintype]
      have hdisj_s :
          ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint (fun j => s ∩ B j) :=
        fun j₁ _ j₂ _ hne => (hB_disj hne).mono inter_subset_right inter_subset_right
      have h1 : ∑ j ∈ (Finset.univ : Finset (Fin M)), (ν.restrict (B j)) s =
          ∑ j ∈ (Finset.univ : Finset (Fin M)), ν (s ∩ B j) :=
        Finset.sum_congr rfl fun j _ => Measure.restrict_apply hs
      rw [h1, ← measure_biUnion_finset hdisj_s (fun j _ => hs.inter (hB_meas j))]
      exact measure_mono (Set.iUnion₂_subset fun _ _ => inter_subset_left)
    exact lintegral_mono' hle le_rfl
  -- Pigeonhole over j : Fin M
  have hex_j : ∃ j : Fin M,
      (M : ℝ≥0∞) * ∫⁻ b in B j, f b ∂ν ≤ ∑ k : Fin M, ∫⁻ b in B k, f b ∂ν := by
    have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ :=
      Finset.exists_min_image Finset.univ (fun k : Fin M => ∫⁻ b in B k, f b ∂ν) hne
    refine ⟨j, ?_⟩
    calc (M : ℝ≥0∞) * ∫⁻ b in B j, f b ∂ν
        = ∑ _k ∈ (Finset.univ : Finset (Fin M)), ∫⁻ b in B j, f b ∂ν := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin M)), ∫⁻ b in B k, f b ∂ν :=
          Finset.sum_le_sum fun k hk => hj k hk
  obtain ⟨j, hj⟩ := hex_j
  -- Helper: lintegral of a finite sum of measurable functions
  have hlint_sum : ∀ (s : Finset ℕ) (g : ℕ → U → ℝ≥0∞) (μ' : Measure U),
      (∀ i ∈ s, Measurable (g i)) →
      ∫⁻ b, ∑ i ∈ s, g i b ∂μ' = ∑ i ∈ s, ∫⁻ b, g i b ∂μ' := fun s g μ' hg => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have hga : Measurable (g a) := hg a (Finset.mem_insert_self a t)
      have hgt : ∀ i ∈ t, Measurable (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [lintegral_add_left hga, ih hgt]
  -- Upper bound on ∫⁻ b, f b ∂ν
  have hf_bound : ∫⁻ b, f b ∂ν ≤ ((M + 1 : ℕ) : ℝ≥0∞) *
      ((N_cut : ℝ≥0∞) * ν Bad + ∫⁻ u in {u : U | N_cut < R u}, (R u : ℝ≥0∞) ∂ν) := by
    have h1 : ∫⁻ b, f b ∂ν =
        ∫⁻ b in Bad, ∑ i ∈ Finset.range (M + 1), (R ((T : U → U)^[i] b) : ℝ≥0∞) ∂ν :=
      lintegral_indicator hBad _
    rw [h1, hlint_sum (Finset.range (M + 1)) (fun i b => (R ((T : U → U)^[i] b) : ℝ≥0∞))
      (ν.restrict Bad) (fun i _ => hcast_meas.comp (hR.comp (measurable_iterate_eqv T i)))]
    calc ∑ i ∈ Finset.range (M + 1), ∫⁻ b in Bad, (R ((T : U → U)^[i] b) : ℝ≥0∞) ∂ν
        ≤ ∑ _i ∈ Finset.range (M + 1),
            ((N_cut : ℝ≥0∞) * ν Bad + ∫⁻ u in {u : U | N_cut < R u}, (R u : ℝ≥0∞) ∂ν) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hshift : ∫⁻ b in Bad, (R ((T : U → U)^[i] b) : ℝ≥0∞) ∂ν =
              ∫⁻ u in ((T : U → U)^[i] '' Bad), (R u : ℝ≥0∞) ∂ν := by
            let A_i : Set U := (T : U → U)^[i] '' Bad
            have hA_i_m : MeasurableSet A_i := by
              dsimp only [A_i]
              rw [iterate_image_eq_symm_preimage_U]; exact measurable_iterate_eqv T.symm i hBad
            have hpre : (T : U → U)^[i] ⁻¹' A_i = Bad :=
              Set.preimage_image_eq Bad (T.injective.iterate i)
            have hmp_i : MeasurePreserving ((T : U → U)^[i]) ν ν := hT.iterate i
            have hmeas_ind : Measurable (A_i.indicator fun u : U => (R u : ℝ≥0∞)) :=
              (hcast_meas.comp hR).indicator hA_i_m
            rw [← lintegral_indicator hBad, ← lintegral_indicator hA_i_m]
            rw [← hmp_i.lintegral_comp hmeas_ind]
            congr 1; funext b
            by_cases hb : b ∈ Bad
            · have : (T : U → U)^[i] b ∈ A_i := ⟨b, hb, rfl⟩
              simp [hb, this]
            · have : (T : U → U)^[i] b ∉ A_i := fun h => hb (hpre ▸ h)
              simp [hb, this]
          rw [hshift]
          let A_i : Set U := (T : U → U)^[i] '' Bad
          have hA_i_m : MeasurableSet A_i := by
            dsimp only [A_i]
            rw [iterate_image_eq_symm_preimage_U]; exact measurable_iterate_eqv T.symm i hBad
          have hA_i_meas_eq : ν A_i = ν Bad := by
            dsimp only [A_i]
            rw [iterate_image_eq_symm_preimage_U]
            exact ((hT.symm T).iterate i).measure_preimage hBad.nullMeasurableSet
          let S_le : Set U := {u : U | R u ≤ N_cut}
          let S_gt : Set U := {u : U | N_cut < R u}
          have hS_le_m : MeasurableSet S_le := hR (measurableSet_Iic)
          have hS_gt_m : MeasurableSet S_gt := hR (measurableSet_Ioi)
          have hpt : ∀ u : U, A_i.indicator (fun u => (R u : ℝ≥0∞)) u ≤
              A_i.indicator (fun _ => (N_cut : ℝ≥0∞)) u +
              S_gt.indicator (fun u => (R u : ℝ≥0∞)) u := fun u => by
            by_cases hu : u ∈ A_i
            · by_cases hle : R u ≤ N_cut
              · have hngt : u ∉ S_gt := by simp [S_gt]; omega
                simp only [indicator_of_mem hu, indicator_of_notMem hngt, add_zero]
                exact_mod_cast hle
              · have hgt : u ∈ S_gt := by simp [S_gt]; omega
                simp only [indicator_of_mem hu, indicator_of_mem hgt]
                exact le_add_self
            · simp only [indicator_of_notMem hu, zero_add]
              exact bot_le
          rw [← lintegral_indicator hA_i_m, ← lintegral_indicator hS_gt_m]
          calc ∫⁻ u, A_i.indicator (fun u => (R u : ℝ≥0∞)) u ∂ν
              ≤ ∫⁻ u, (A_i.indicator (fun _ => (N_cut : ℝ≥0∞)) u +
                  S_gt.indicator (fun u => (R u : ℝ≥0∞)) u) ∂ν := lintegral_mono hpt
            _ = (∫⁻ u, A_i.indicator (fun _ => (N_cut : ℝ≥0∞)) u ∂ν) +
                  ∫⁻ u, S_gt.indicator (fun u => (R u : ℝ≥0∞)) u ∂ν :=
                lintegral_add_left (measurable_const.indicator hA_i_m) _
            _ = (N_cut : ℝ≥0∞) * ν Bad + ∫⁻ u, S_gt.indicator (fun u => (R u : ℝ≥0∞)) u ∂ν := by
                rw [lintegral_indicator_const hA_i_m, hA_i_meas_eq]
      _ = ((M + 1 : ℕ) : ℝ≥0∞) *
            ((N_cut : ℝ≥0∞) * ν Bad + ∫⁻ u in {u : U | N_cut < R u}, (R u : ℝ≥0∞) ∂ν) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Verify shifted bases C₀', C₁'
  let C₀' : Set U := (T : U → U)^[j.1] '' C₀
  let C₁' : Set U := (T : U → U)^[j.1] '' C₁
  have hC₀' : MeasurableSet C₀' := by
    dsimp only [C₀']; rw [iterate_image_eq_symm_preimage_U]
    exact measurable_iterate_eqv T.symm j.1 hC₀
  have hC₁' : MeasurableSet C₁' := by
    dsimp only [C₁']; rw [iterate_image_eq_symm_preimage_U]
    exact measurable_iterate_eqv T.symm j.1 hC₁
  have himg_add : ∀ (k : ℕ) (S : Set U),
      (T : U → U)^[k] '' ((T : U → U)^[j.1] '' S) = (T : U → U)^[j.1] '' ((T : U → U)^[k] '' S) :=
    fun k S => by
      rw [← Set.image_comp, ← Set.image_comp, ← Function.iterate_add, add_comm k j.1,
        Function.iterate_add]
  have hdisj_img : ∀ {A₁ A₂ : Set U}, Disjoint A₁ A₂ →
      Disjoint ((T : U → U)^[j.1] '' A₁) ((T : U → U)^[j.1] '' A₂) := fun h =>
    Set.disjoint_image_of_injective (T.injective.iterate j.1) h
  refine ⟨j, hC₀', hC₁', ?_, ?_, ?_, ?_, ?_⟩
  · intro k₁ hk₁ k₂ hk₂ hne
    rw [himg_add, himg_add]; exact hdisj_img (hdisj₀₀ k₁ hk₁ k₂ hk₂ hne)
  · intro k₁ hk₁ k₂ hk₂ hne
    rw [himg_add, himg_add]; exact hdisj_img (hdisj₁₁ k₁ hk₁ k₂ hk₂ hne)
  · intro k₁ hk₁ k₂ hk₂
    rw [himg_add, himg_add]; exact hdisj_img (hdisj₀₁ k₁ hk₁ k₂ hk₂)
  · have hcov_eq :
        Set.univ \ ((⋃ k ∈ Finset.range M, (T : U → U)^[k] '' C₀') ∪
          (⋃ k ∈ Finset.range (M + 1), (T : U → U)^[k] '' C₁')) =
        (T : U → U)^[j.1] '' (Set.univ \ ((⋃ k ∈ Finset.range M, (T : U → U)^[k] '' C₀) ∪
          (⋃ k ∈ Finset.range (M + 1), (T : U → U)^[k] '' C₁))) := by
      have hsurj : Function.Surjective ((T : U → U)^[j.1]) := T.surjective.iterate j.1
      rw [Set.image_sdiff (T.injective.iterate j.1), Set.image_univ_of_surjective hsurj,
        Set.image_union, Set.image_iUnion₂, Set.image_iUnion₂]
      congr 2
      · refine Set.iUnion₂_congr fun k _ => himg_add k C₀
      · refine Set.iUnion₂_congr fun k _ => himg_add k C₁
    rw [hcov_eq, iterate_image_eq_symm_preimage_U]
    have hU₀ : MeasurableSet (⋃ k ∈ Finset.range M, (T : U → U)^[k] '' C₀) :=
      Finset.measurableSet_biUnion (Finset.range M) fun k _ => by
        rw [iterate_image_eq_symm_preimage_U]; exact measurable_iterate_eqv T.symm k hC₀
    have hU₁ : MeasurableSet (⋃ k ∈ Finset.range (M + 1), (T : U → U)^[k] '' C₁) :=
      Finset.measurableSet_biUnion (Finset.range (M + 1)) fun k _ => by
        rw [iterate_image_eq_symm_preimage_U]; exact measurable_iterate_eqv T.symm k hC₁
    have hcov_m : MeasurableSet (Set.univ \ ((⋃ k ∈ Finset.range M, (T : U → U)^[k] '' C₀) ∪
        (⋃ k ∈ Finset.range (M + 1), (T : U → U)^[k] '' C₁))) :=
      MeasurableSet.univ.diff (hU₀.union hU₁)
    rw [((hT.symm T).iterate j.1).measure_preimage hcov_m.nullMeasurableSet]
    exact hcov
  · have hBj_eq : B j = C₀' ∪ C₁' := Set.image_union _ C₀ C₁
    have hint_eq : ∫⁻ b in (C₀' ∪ C₁') ∩ Bad,
        (∑ i ∈ Finset.range (M + 1), (R ((T : U → U)^[i] b) : ℝ≥0∞)) ∂ν =
        ∫⁻ b in B j, f b ∂ν := by
      rw [hBj_eq, lintegral_indicator hBad, Measure.restrict_restrict hBad, Set.inter_comm]
    rw [hint_eq]
    exact hj.trans (hsum_le.trans hf_bound)

end PigeonholeAlpern

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerCore
