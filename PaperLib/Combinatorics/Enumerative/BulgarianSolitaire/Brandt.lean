module

public import PaperLib.Combinatorics.Enumerative.BulgarianSolitaire.Basic

/-!
# Brandt's Cycle Classification and Level Generating Polynomials for Bulgarian Solitaire

Staircase-plus-word encodings of binary words and necklaces into Young diagrams and integer
partitions, Jørgen Brandt's (1982) classification of periodic configurations, recurrent cycles, and
attracting basins for Bulgarian solitaire, transient level generating polynomials, and Nhung Pham's
geometric orbit-growth conjecture (under standard Lean axioms).

## Main definitions

- `PaperLib.YoungDiagram.ofBinaryWord`: binary-word Young diagram associated to `w : List Bool`.
- `PaperLib.List.staircasePartition`: staircase-plus-word integer partition of a binary word.
- `PaperLib.Nat.bsTriangularLen`, `PaperLib.Nat.bsTriangularRem`: canonical triangular
  decomposition $n = \binom{m}{2} + b$ with $0 \le b < m$.
- `PaperLib.Nat.Partition.congr`: equivalence `m.Partition ≃ n.Partition` from `m = n`.
- `PaperLib.Cycle.brandtCycle`, `PaperLib.Cycle.brandtOrbit`, `PaperLib.Cycle.brandtOrbitOf`,
  `PaperLib.Cycle.necklacesOf`: Brandt recurrent cycles, attracting basins, and canonical necklaces.
- `PaperLib.Cycle.bsLevel`, `PaperLib.Cycle.bsLevelGenPoly`: transient level statistic and level
  generating polynomial.
- `PaperLib.Cycle.BulgarianSolitaireOrbitGrowthConjecture`: Pham's geometric orbit-growth
  conjecture for repeated primitive binary necklaces and bead complements.

## Main results

- `PaperLib.YoungDiagram.bulgarianSolitaire_ofBinaryWord`,
  `PaperLib.List.bulgarianSolitaire_staircasePartition`,
  `PaperLib.List.revBulgarianSolitaire_zero_staircasePartition`: equivariance of forward and
  reverse Bulgarian solitaire with cyclic word rotations.
- `PaperLib.Nat.eq_bsTriangularLen_and_rem_iff`,
  `PaperLib.YoungDiagram.mem_periodicPts_bulgarianSolitaire_iff`,
  `PaperLib.Nat.Partition.mem_periodicPts_bulgarianSolitaire_iff`,
  `PaperLib.Nat.Partition.exists_iterate_mem_periodicPts_bulgarianSolitaire`: classification of
  periodic Young diagrams and integer partitions.
- `PaperLib.Cycle.card_brandtCycle_repeatPow_of_isPrimitive`,
  `PaperLib.Cycle.existsUnique_necklace_mem_brandtOrbit`, `PaperLib.Cycle.disjoint_brandtOrbitOf`,
  `PaperLib.Cycle.biUnion_brandtOrbitOf_eq_univ`,
  `PaperLib.Cycle.sum_card_brandtOrbit_eq_card_partition`,
  `PaperLib.Cycle.brandtOrbit_repeatPow_singleton_false`: cycle cardinalities, disjoint basin
  partition of `Finset.univ`, and triangular-number collapse.
- `PaperLib.Cycle.coeff_bsLevelGenPoly`, `PaperLib.Cycle.coeff_zero_bsLevelGenPoly`,
  `PaperLib.Cycle.eval_one_bsLevelGenPoly`: coefficient and evaluation formulas for level
  generating polynomials.
- `PaperLib.Cycle.BulgarianSolitaireOrbitGrowthConjecture.pos_ratio`,
  `PaperLib.Cycle.BulgarianSolitaireOrbitGrowthConjecture.pow_card_brandtOrbit_mul`,
  `PaperLib.Cycle.BulgarianSolitaireOrbitGrowthConjecture.card_brandtOrbit_beadComplement_mul`:
  unconditional structural consequences of Pham's geometric orbit-growth conjecture.

## References

- Jørgen Brandt, *Cycles of Partitions*, Proc. Amer. Math. Soc. **85** (1982), 483--486,
  doi:10.1090/s0002-9939-1982-0656129-5.
- George E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  doi:10.1017/cbo9780511608650.
- Ethan Akin and Morton Davis, *Bulgarian Solitaire*, Amer. Math. Monthly **92** (1985),
  237--250, doi:10.1080/00029890.1985.11971590.
- Kiyoshi Igusa, *Solution of the Bulgarian Solitaire Conjecture*, Math. Mag. **58** (1985),
  259--271, doi:10.1080/0025570x.1985.11977198.
- Nhung Pham, *Limiting behavior in growth of Bulgarian solitaire orbits*, Integers (2023),
  Zbl 1540.05016.
-/

public section

open scoped Finset

/-! ### Binary-word Young diagrams and staircase-plus-word partitions -/

namespace PaperLib.YoungDiagram

open _root_.YoungDiagram

/-- Monotonicity certificate for the row-length list of `PaperLib.YoungDiagram.ofBinaryWord w`. -/
theorem ofBinaryWord_sortedGE_aux (w : List Bool) :
    (List.ofFn fun i : Fin w.length ↦
      (w.length - 1 - i.1) + if w[i.1] then 1 else 0).SortedGE := by
  refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_).sortedGE
  simp only [List.length_ofFn, List.getElem_ofFn] at hi hj ⊢; split_ifs <;> omega

/-- The binary-word Young diagram associated to `w : List Bool`: `⊥` for `[]`, and for nonempty `w`
of length `m`, the diagram with `i`-th row length `(m - 1 - i) + [w[i] = true]` for `i < m`. -/
def ofBinaryWord (w : List Bool) : YoungDiagram :=
  ofRowLens (List.ofFn fun i : Fin w.length ↦ (w.length - 1 - i.1) + if w[i.1] then 1 else 0)
    (ofBinaryWord_sortedGE_aux w)

/-- Unfolded characterization of `PaperLib.YoungDiagram.ofBinaryWord` via `ofRowLens`. -/
theorem ofBinaryWord_def (w : List Bool) :
    ofBinaryWord w =
      ofRowLens (List.ofFn fun i : Fin w.length ↦ (w.length - 1 - i.1) + if w[i.1] then 1 else 0)
        (ofBinaryWord_sortedGE_aux w) := by rfl

/-- The empty binary word `[]` encodes the empty Young diagram `⊥`. -/
@[simp, grind =] theorem ofBinaryWord_nil : ofBinaryWord [] = ⊥ := by
  ext ⟨i, j⟩; simp [ofBinaryWord, mem_ofRowLens]

/-- Cell membership in `PaperLib.YoungDiagram.ofBinaryWord w` by row index and row length. -/
@[grind =] theorem mem_ofBinaryWord_iff {w : List Bool} {i j : ℕ} :
    (i, j) ∈ ofBinaryWord w ↔
      ∃ hi : i < w.length, j < (w.length - 1 - i) + if w[i] then 1 else 0 := by
  simp [ofBinaryWord, mem_ofRowLens]

/-- Row-length formula for `PaperLib.YoungDiagram.ofBinaryWord w` at every row index `i : ℕ`. -/
@[simp, grind =] theorem rowLen_ofBinaryWord (w : List Bool) (i : ℕ) :
    (ofBinaryWord w).rowLen i =
      if hi : i < w.length then (w.length - 1 - i) + (if w[i] then 1 else 0) else 0 := by
  by_cases hi : i < w.length
  · simp only [hi, ↓reduceDIte]
    simpa [ofBinaryWord] using
      rowLen_ofRowLens (hw := ofBinaryWord_sortedGE_aux w) ⟨i, by simp [hi]⟩
  · simp only [hi, ↓reduceDIte]; by_contra hne
    rcases mem_ofBinaryWord_iff.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)) with ⟨hi', _⟩
    exact hi hi'

/-- Height of column `0` (number of positive rows) of `ofBinaryWord w` for `w ≠ []`. -/
theorem colLen_zero_ofBinaryWord {w : List Bool} (hw : w ≠ []) :
    (ofBinaryWord w).colLen 0 =
      (w.length - 1) +
        if w[w.length - 1]'(Nat.sub_one_lt (List.length_pos_of_ne_nil hw).ne') then 1 else 0 := by
  have hm : 0 < w.length := List.length_pos_of_ne_nil hw
  set t := (w.length - 1) + if w[w.length - 1]'(Nat.sub_one_lt hm.ne') then 1 else 0
  have hiff : ∀ i : ℕ, i < (ofBinaryWord w).colLen 0 ↔ i < t := fun i ↦ by
    rw [← mem_iff_lt_colLen, mem_ofBinaryWord_iff]
    rcases hlast : w[w.length - 1]'(Nat.sub_one_lt hm.ne') with _ | _
    · simp only [t, hlast, Bool.false_eq_true, ↓reduceIte, add_zero]
      refine ⟨fun ⟨hi, hj⟩ ↦ ?_, fun hi ↦ ⟨by omega, by omega⟩⟩
      by_cases he : i = w.length - 1
      · subst he; simp [hlast] at hj
      · omega
    · simp only [t, hlast, ↓reduceIte]
      refine ⟨fun ⟨hi, _⟩ ↦ by omega, fun hi ↦ ⟨by omega, ?_⟩⟩
      by_cases he : i = w.length - 1
      · simp [he, hlast]
      · omega
  exact le_antisymm (not_lt.mp (mt (hiff t).mp (lt_irrefl t)))
    (not_lt.mp (mt (hiff _).mpr (lt_irrefl _)))

private lemma sum_range_sub_one_eq_choose_two :
    ∀ m : ℕ, ∑ i ∈ Finset.range m, (m - 1 - i) = m.choose 2
  | 0 => rfl
  | m + 1 => by
    have hch : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    rw [Nat.choose_one_right] at hch
    have hbij : ∑ i ∈ Finset.range (m + 1), (m - i) = m + ∑ k ∈ Finset.range m, (m - 1 - k) := by
      rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, add_comm]
      exact congrArg (m + ·) (Finset.sum_congr rfl fun k _ ↦ by omega)
    simpa [sum_range_sub_one_eq_choose_two m, hch] using hbij

private lemma sum_fin_ite_eq_countTrue :
    ∀ w : List Bool, (∑ i : Fin w.length, if w[i.1] then 1 else 0) = w.countTrue
  | [] => rfl
  | b :: w => by
    simp only [List.length_cons]; rw [Fin.sum_univ_succ, List.countTrue_cons]
    cases b <;> simp [sum_fin_ite_eq_countTrue w, add_comm]

/-- Number of cells of `ofBinaryWord w` equals `w.length.choose 2 + w.countTrue`. -/
@[simp, grind =] theorem card_ofBinaryWord (w : List Bool) :
    (ofBinaryWord w).card = w.length.choose 2 + w.countTrue := by
  have hmaps : ∀ c ∈ (ofBinaryWord w).cells, c.1 ∈ Finset.range w.length := fun c hc ↦
    Finset.mem_range.mpr ((mem_ofBinaryWord_iff.mp (mem_cells c |>.mp hc)).1)
  rw [_root_.YoungDiagram.card, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl (fun i _ ↦ by rw [rowLen_eq_card, row] :
      ∀ i ∈ Finset.range w.length, #{c ∈ (ofBinaryWord w).cells | c.1 = i} =
        (ofBinaryWord w).rowLen i),
    ← Fin.sum_univ_eq_sum_range,
    Finset.sum_congr rfl (fun (i : Fin w.length) _ ↦ by simp [rowLen_ofBinaryWord, i.2] :
      ∀ i ∈ Finset.univ, (ofBinaryWord w).rowLen i.1 =
        (w.length - 1 - i.1) + if w[i.1] then 1 else 0),
    Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k ↦ w.length - 1 - k),
    sum_range_sub_one_eq_choose_two, sum_fin_ite_eq_countTrue]

/-- Every cell `(i, j)` with `i + j + 1 < w.length` belongs to `ofBinaryWord w`. -/
theorem mem_ofBinaryWord_of_add_succ_lt {w : List Bool} {i j : ℕ} (h : i + j + 1 < w.length) :
    (i, j) ∈ ofBinaryWord w := mem_ofBinaryWord_iff.mpr ⟨by omega, by omega⟩

/-- Boundary anti-diagonal membership `(i, w.length - 1 - i) ∈ ofBinaryWord w ↔ w[i] = true`. -/
@[grind =] theorem mem_ofBinaryWord_sub_one_iff {w : List Bool} {i : ℕ}
    (hi : i < w.length) : (i, w.length - 1 - i) ∈ ofBinaryWord w ↔ w[i] = true := by
  rw [mem_ofBinaryWord_iff]
  refine ⟨fun ⟨_, hj⟩ ↦ ?_, fun htrue ↦ ⟨hi, by simp [htrue]⟩⟩
  by_cases hb : w[i] = true; · exact hb
  · simp [hb] at hj

/-- Every cell `(i, j)` on an anti-diagonal `i + j ≥ w.length` lies outside `ofBinaryWord w`. -/
theorem notMem_ofBinaryWord_of_length_le_add {w : List Bool} {i j : ℕ} (h : w.length ≤ i + j) :
    (i, j) ∉ ofBinaryWord w := by
  rw [mem_ofBinaryWord_iff]; rintro ⟨_, hj⟩; split_ifs at hj <;> omega

/-- Complete anti-diagonal characterization of cell membership in `ofBinaryWord w`. -/
theorem mem_ofBinaryWord_iff_antidiag {w : List Bool} {i j : ℕ} :
    (i, j) ∈ ofBinaryWord w ↔
      i + j + 1 < w.length ∨ ∃ hi : i < w.length, i + j + 1 = w.length ∧ w[i] = true := by
  rcases lt_trichotomy (i + j + 1) w.length with hlt | heq | hgt
  · exact iff_of_true (mem_ofBinaryWord_of_add_succ_lt hlt) (Or.inl hlt)
  · have hi : i < w.length := by omega
    have hj : j = w.length - 1 - i := by omega
    conv_lhs => rw [hj, mem_ofBinaryWord_sub_one_iff hi]
    exact ⟨fun ht ↦ Or.inr ⟨hi, heq, ht⟩, fun h ↦ h.elim (fun h' ↦ by omega) (fun ⟨_, _, ht⟩ ↦ ht)⟩
  · exact iff_of_false (notMem_ofBinaryWord_of_length_le_add (by omega))
      (by rintro (h | ⟨_, h, _⟩) <;> omega)

/-- Binary words of the same length are uniquely determined by their `ofBinaryWord` diagrams. -/
theorem ofBinaryWord_injective_of_length_eq {w₁ w₂ : List Bool} (hlen : w₁.length = w₂.length)
    (h : ofBinaryWord w₁ = ofBinaryWord w₂) : w₁ = w₂ := by
  refine List.ext_getElem hlen fun i h₁ h₂ ↦ Bool.eq_iff_iff.mpr ?_
  rw [← mem_ofBinaryWord_sub_one_iff h₁, h, ← mem_ofBinaryWord_sub_one_iff h₂, hlen]

/-- Adding a full anti-diagonal of `m` `true` beads coincides with `m + 1` `false` beads. -/
theorem ofBinaryWord_replicate_true_eq_replicate_succ_false (m : ℕ) :
    ofBinaryWord (List.replicate m true) = ofBinaryWord (List.replicate (m + 1) false) := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_ofBinaryWord_iff, List.length_replicate, List.getElem_replicate,
    ↓reduceIte, Bool.false_eq_true, add_zero]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩

private lemma bulgarianSolitaire_bot : bulgarianSolitaire (⊥ : YoungDiagram) = ⊥ := by
  have hcard : (bulgarianSolitaire (⊥ : YoungDiagram)).cells.card = 0 := by
    simp [_root_.YoungDiagram.card]
  ext c; simp [Finset.card_eq_zero.mp hcard]

/-- **Equivariance of Young-diagram Bulgarian solitaire with right cyclic rotation**:
`bulgarianSolitaire (ofBinaryWord w) = ofBinaryWord (w.rotate (w.length - 1))`. -/
@[simp, grind =] theorem bulgarianSolitaire_ofBinaryWord (w : List Bool) :
    bulgarianSolitaire (ofBinaryWord w) = ofBinaryWord (w.rotate (w.length - 1)) := by
  rcases eq_or_ne w [] with rfl | hw; · simp [bulgarianSolitaire_bot]
  have hm : 0 < w.length := List.length_pos_of_ne_nil hw
  have h0 : (ofBinaryWord w).rowLen 0 ≤ (ofBinaryWord w).colLen 0 + 1 := by
    rw [rowLen_ofBinaryWord, colLen_zero_ofBinaryWord hw]
    simp only [hm, ↓reduceDIte, Nat.sub_zero]; split_ifs <;> omega
  ext ⟨i, j⟩; rw [mem_cells, mem_cells]
  rcases i with _ | k
  · rw [mem_bulgarianSolitaire_zero_iff h0, mem_ofBinaryWord_iff_antidiag,
      mem_ofBinaryWord_iff_antidiag]
    simp only [List.length_rotate, Nat.add_zero, Nat.zero_add]
    refine or_congr_right ⟨fun ⟨hj, heq, hwj⟩ ↦ ⟨hm, heq, ?_⟩,
      fun ⟨_, heq, hu0⟩ ↦ ⟨by omega, heq, ?_⟩⟩
    · obtain rfl : j = w.length - 1 := by omega
      simpa [List.getElem_rotate, Nat.mod_eq_of_lt hj] using hwj
    · obtain rfl : j = w.length - 1 := by omega
      simpa [List.getElem_rotate, Nat.mod_eq_of_lt (Nat.sub_one_lt hm.ne')] using hu0
  · rw [mem_bulgarianSolitaire_succ_iff h0, mem_ofBinaryWord_iff_antidiag,
      mem_ofBinaryWord_iff_antidiag]
    simp only [List.length_rotate, show k + (j + 1) + 1 = k + 1 + j + 1 by omega]
    have hmod : k < w.length → (k + 1 + (w.length - 1)) % w.length = k := fun hk ↦ by
      rw [show k + 1 + (w.length - 1) = k + w.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hk]
    exact or_congr_right ⟨fun ⟨hk, heq, hwk⟩ ↦ ⟨by omega, heq,
        by simpa [List.getElem_rotate, hmod hk] using hwk⟩,
      fun ⟨hk1, heq, huk⟩ ↦ ⟨by omega, heq,
        by simpa [List.getElem_rotate, hmod (by omega)] using huk⟩⟩

end PaperLib.YoungDiagram

namespace PaperLib.List

/-- The staircase-plus-word integer partition $\pi(w) = w + \Delta_{|w|-1} \in \mathcal{P}(n)$
associated to a binary word `w : List Bool` satisfying `w.length.choose 2 + w.countTrue = n`. -/
def staircasePartition (n : ℕ) (w : List Bool) (hw : w.length.choose 2 + w.countTrue = n) :
    n.Partition :=
  (PaperLib.YoungDiagram.ofBinaryWord w).toPartition
    (by rw [PaperLib.YoungDiagram.card_ofBinaryWord, hw])

/-- Unfolded characterization of `PaperLib.List.staircasePartition` via
`YoungDiagram.toPartition`. -/
theorem staircasePartition_def (n : ℕ) (w : List Bool)
    (hw : w.length.choose 2 + w.countTrue = n) :
    staircasePartition n w hw =
      (PaperLib.YoungDiagram.ofBinaryWord w).toPartition
        (by rw [PaperLib.YoungDiagram.card_ofBinaryWord, hw]) := by rfl

/-- `YoungDiagram.ofPartition` sends `staircasePartition n w hw` back to `ofBinaryWord w`. -/
@[simp, grind =] theorem ofPartition_staircasePartition (n : ℕ) (w : List Bool)
    (hw : w.length.choose 2 + w.countTrue = n) :
    _root_.YoungDiagram.ofPartition (staircasePartition n w hw) =
      PaperLib.YoungDiagram.ofBinaryWord w :=
  _root_.YoungDiagram.ofPartition_toPartition _

private lemma staircasePartition_congr {n : ℕ} {w₁ w₂ : List Bool}
    {hw₁ : w₁.length.choose 2 + w₁.countTrue = n} {hw₂ : w₂.length.choose 2 + w₂.countTrue = n}
    (h : w₁ = w₂) : staircasePartition n w₁ hw₁ = staircasePartition n w₂ hw₂ := by subst h; rfl

/-- Binary words of equal length having the same `staircasePartition` are equal. -/
theorem staircasePartition_injective_of_length_eq {n : ℕ} {w₁ w₂ : List Bool}
    {hw₁ : w₁.length.choose 2 + w₁.countTrue = n} {hw₂ : w₂.length.choose 2 + w₂.countTrue = n}
    (hlen : w₁.length = w₂.length)
    (h : staircasePartition n w₁ hw₁ = staircasePartition n w₂ hw₂) : w₁ = w₂ := by
  have hdiag := congrArg _root_.YoungDiagram.ofPartition h
  rw [ofPartition_staircasePartition, ofPartition_staircasePartition] at hdiag
  exact PaperLib.YoungDiagram.ofBinaryWord_injective_of_length_eq hlen hdiag

/-- The sorted parts of `staircasePartition n w hw` coincide with `(ofBinaryWord w).rowLens`. -/
@[simp, grind =] theorem sortedParts_staircasePartition_eq_rowLens (n : ℕ) (w : List Bool)
    (hw : w.length.choose 2 + w.countTrue = n) :
    PaperLib.Nat.Partition.sortedParts (staircasePartition n w hw) =
      (PaperLib.YoungDiagram.ofBinaryWord w).rowLens := by
  rw [PaperLib.Nat.Partition.sortedParts_def,
    ← _root_.YoungDiagram.rowLens_ofPartition_eq_sort_parts, ofPartition_staircasePartition]

/-- Number of positive parts of `staircasePartition n w hw` when `w ≠ []`. -/
theorem length_sortedParts_staircasePartition {n : ℕ} {w : List Bool}
    (hw : w.length.choose 2 + w.countTrue = n) (hne : w ≠ []) :
    (PaperLib.Nat.Partition.sortedParts (staircasePartition n w hw)).length =
      (w.length - 1) +
        if w[w.length - 1]'(Nat.sub_one_lt (List.length_pos_of_ne_nil hne).ne') then 1 else 0 := by
  rw [sortedParts_staircasePartition_eq_rowLens, _root_.YoungDiagram.length_rowLens,
    PaperLib.YoungDiagram.colLen_zero_ofBinaryWord hne]

/-- Upper bound on the number of positive parts of `staircasePartition n w hw` (`w ≠ []`). -/
theorem length_sortedParts_staircasePartition_le {n : ℕ} {w : List Bool}
    (hw : w.length.choose 2 + w.countTrue = n) (hne : w ≠ []) :
    (PaperLib.Nat.Partition.sortedParts (staircasePartition n w hw)).length ≤ w.length := by
  have h := length_sortedParts_staircasePartition hw hne
  have := List.length_pos_of_ne_nil hne; split_ifs at h <;> omega

/-- Exact formula for length and `j`-th sorted part of `staircasePartition n w hw` (`w ≠ []`). -/
theorem sortedParts_staircasePartition {n : ℕ} {w : List Bool}
    (hw : w.length.choose 2 + w.countTrue = n) (hne : w ≠ []) :
    (PaperLib.Nat.Partition.sortedParts (staircasePartition n w hw)).length =
        (w.length - 1) +
          (if w[w.length - 1]'(Nat.sub_one_lt (List.length_pos_of_ne_nil hne).ne') then 1 else 0) ∧
      ∀ (j : ℕ) (hj : j < (PaperLib.Nat.Partition.sortedParts (staircasePartition n w hw)).length),
        (PaperLib.Nat.Partition.sortedParts (staircasePartition n w hw))[j]'hj =
          (w.length - 1 - j) +
            if w[j]'(hj.trans_le (length_sortedParts_staircasePartition_le hw hne)) then 1
            else 0 := by
  refine ⟨length_sortedParts_staircasePartition hw hne, fun j hj ↦ ?_⟩
  have hj_w := hj.trans_le (length_sortedParts_staircasePartition_le hw hne)
  have hj_rl : j < (PaperLib.YoungDiagram.ofBinaryWord w).rowLens.length := by
    rwa [← sortedParts_staircasePartition_eq_rowLens n w hw]
  calc (PaperLib.Nat.Partition.sortedParts (staircasePartition n w hw))[j]'hj
      = (PaperLib.YoungDiagram.ofBinaryWord w).rowLens[j]'hj_rl := by
          simp [sortedParts_staircasePartition_eq_rowLens]
    _ = (PaperLib.YoungDiagram.ofBinaryWord w).rowLen j := _root_.YoungDiagram.get_rowLens
    _ = (w.length - 1 - j) + if w[j] then 1 else 0 := by
          rw [PaperLib.YoungDiagram.rowLen_ofBinaryWord]; simp only [hj_w, ↓reduceDIte]

/-- **Equivariance of partition Bulgarian solitaire with right cyclic rotation**:
`PaperLib.Nat.Partition.bulgarianSolitaire (staircasePartition n w hw)` equals the staircase
partition of `w.rotate (w.length - 1)`. -/
@[simp, grind =] theorem bulgarianSolitaire_staircasePartition (n : ℕ) (w : List Bool)
    (hw : w.length.choose 2 + w.countTrue = n) :
    PaperLib.Nat.Partition.bulgarianSolitaire (staircasePartition n w hw) =
      staircasePartition n (w.rotate (w.length - 1)) (by simpa using hw) := by
  refine _root_.YoungDiagram.equivPartition.symm.injective (Subtype.ext ?_)
  change _root_.YoungDiagram.ofPartition _ = _root_.YoungDiagram.ofPartition _
  rw [← PaperLib.YoungDiagram.bulgarianSolitaire_ofPartition, ofPartition_staircasePartition,
    PaperLib.YoungDiagram.bulgarianSolitaire_ofBinaryWord, ofPartition_staircasePartition]

/-- For `0 < n`, 0-based part index `0` is playable in `staircasePartition n w hw`, and playing it
performs left cyclic rotation `w.rotate 1`. -/
theorem revBulgarianSolitaire_zero_staircasePartition {n : ℕ} (hn : 0 < n) (w : List Bool)
    (hw : w.length.choose 2 + w.countTrue = n) :
    PaperLib.Nat.Partition.revBulgarianSolitaire (staircasePartition n w hw) 0 =
      some (staircasePartition n (w.rotate 1) (by simpa using hw)) := by
  have hne : w ≠ [] := by rintro rfl; simp [← hw] at hn
  have hm : 0 < w.length := List.length_pos_of_ne_nil hne
  set p := staircasePartition n w hw
  set q := staircasePartition n (w.rotate 1) (by simpa using hw)
  have hrot_inv : (w.rotate 1).rotate ((w.rotate 1).length - 1) = w := by
    rw [List.length_rotate, List.rotate_rotate, show 1 + (w.length - 1) = w.length by omega,
      List.rotate_length]
  have hqb : PaperLib.Nat.Partition.bulgarianSolitaire q = p :=
    (bulgarianSolitaire_staircasePartition n (w.rotate 1) (by simpa using hw)).trans
      (staircasePartition_congr hrot_inv)
  obtain ⟨j, hjq⟩ :=
    PaperLib.Nat.Partition.exists_revBulgarianSolitaire_of_bulgarianSolitaire_eq hn.ne' hqb
  have hj : PaperLib.Nat.Partition.IsPlayablePart p j :=
    PaperLib.Nat.Partition.isSome_revBulgarianSolitaire_iff.mp (hjq ▸ rfl)
  have hp_pos : 0 < (PaperLib.Nat.Partition.sortedParts p).length :=
    Nat.lt_of_le_of_lt (Nat.zero_le j) hj.1
  have hq_card : q.parts.card = (w.length - 1) + if w[0]'hm then 1 else 0 := by
    rw [← PaperLib.Nat.Partition.length_sortedParts q,
      length_sortedParts_staircasePartition _ (by simpa using hne)]
    have hmod : (w.length - 1 + 1) % w.length = 0 := by
      rw [show w.length - 1 + 1 = w.length by omega, Nat.mod_self]
    simp [List.length_rotate, List.getElem_rotate, hmod]
  have hp_zero := (sortedParts_staircasePartition hw hne).2 0 hp_pos
  simp only [Nat.sub_zero] at hp_zero
  have heq_parts : (PaperLib.Nat.Partition.sortedParts p)[0]'hp_pos =
      (PaperLib.Nat.Partition.sortedParts p)[j]'hj.1 := by
    rw [hp_zero, ← hq_card, PaperLib.Nat.Partition.card_parts_of_revBulgarianSolitaire hjq]
  have h0_play : PaperLib.Nat.Partition.IsPlayablePart p 0 :=
    PaperLib.Nat.Partition.isPlayablePart_iff.mpr ⟨hp_pos, heq_parts ▸ hj.2⟩
  rw [(PaperLib.Nat.Partition.revBulgarianSolitaire_eq_revBulgarianSolitaire_iff h0_play hj).mpr
    heq_parts, hjq]

end PaperLib.List

/-! ### Canonical triangular decomposition of natural numbers -/

namespace PaperLib.Nat

/-- Canonical binary-word length $m \ge 1$ in $n = \binom{m}{2} + b$ with $0 \le b < m$. -/
def bsTriangularLen (n : ℕ) : ℕ :=
  (((fun p : ℕ × ℕ ↦ if p.2 + 1 < p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0))^[n] (1, 0)).1)

/-- Canonical remainder $b = n - \binom{m}{2} < m$ (`m = PaperLib.Nat.bsTriangularLen n`). -/
def bsTriangularRem (n : ℕ) : ℕ := n - (bsTriangularLen n).choose 2

/-- Unfolded characterization of `PaperLib.Nat.bsTriangularLen`. -/
theorem bsTriangularLen_def (n : ℕ) :
    bsTriangularLen n =
      (((fun p : ℕ × ℕ ↦ if p.2 + 1 < p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0))^[n] (1, 0)).1) :=
  by rfl

/-- Unfolded definition of `PaperLib.Nat.bsTriangularRem`. -/
theorem bsTriangularRem_def (n : ℕ) :
    bsTriangularRem n = n - (bsTriangularLen n).choose 2 := by rfl

/-- For `n = 0`, `PaperLib.Nat.bsTriangularLen 0 = 1`. -/
@[simp, grind =] theorem bsTriangularLen_zero : bsTriangularLen 0 = 1 := by rfl

/-- For `n = 0`, `PaperLib.Nat.bsTriangularRem 0 = 0`. -/
@[simp, grind =] theorem bsTriangularRem_zero : bsTriangularRem 0 = 0 := by rfl

private lemma bsTriangular_iter_spec :
    ∀ n : ℕ, (let p := (fun p : ℕ × ℕ ↦
      if p.2 + 1 < p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0))^[n] (1, 0)
      1 ≤ p.1 ∧ p.2 < p.1 ∧ p.1.choose 2 + p.2 = n)
  | 0 => ⟨le_rfl, Nat.one_pos, rfl⟩
  | n + 1 => by
    obtain ⟨h1, hlt, hsum⟩ := bsTriangular_iter_spec n
    rw [Function.iterate_succ_apply']
    set p := (fun p : ℕ × ℕ ↦ if p.2 + 1 < p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0))^[n] (1, 0)
    by_cases h : p.2 + 1 < p.1
    · simp only [h, ↓reduceIte]; exact ⟨h1, trivial, by omega⟩
    · simp only [h, ↓reduceIte]
      have hch : (p.1 + 1).choose 2 = p.1.choose 1 + p.1.choose 2 := Nat.choose_succ_succ p.1 1
      rw [Nat.choose_one_right] at hch
      exact ⟨by omega, by omega, by omega⟩

/-- `PaperLib.Nat.bsTriangularLen n` is always at least `1`. -/
theorem one_le_bsTriangularLen (n : ℕ) : 1 ≤ bsTriangularLen n := (bsTriangular_iter_spec n).1

/-- The canonical remainder `bsTriangularRem n` is strictly less than `bsTriangularLen n`. -/
theorem bsTriangularRem_lt (n : ℕ) : bsTriangularRem n < bsTriangularLen n := by
  obtain ⟨_, hlt, hsum⟩ := bsTriangular_iter_spec n
  rw [bsTriangularRem_def, bsTriangularLen_def]
  omega

/-- Exact triangular decomposition `(bsTriangularLen n).choose 2 + bsTriangularRem n = n`. -/
@[simp, grind =] theorem choose_two_bsTriangularLen_add_rem (n : ℕ) :
    (bsTriangularLen n).choose 2 + bsTriangularRem n = n := by
  obtain ⟨_, _, hsum⟩ := bsTriangular_iter_spec n
  rw [bsTriangularRem_def, bsTriangularLen_def]; omega

/-- For `0 < n`, `PaperLib.Nat.bsTriangularLen n` is at least `2`. -/
theorem two_le_bsTriangularLen_of_pos {n : ℕ} (hn : 0 < n) : 2 ≤ bsTriangularLen n := by
  have h1 := one_le_bsTriangularLen n; have hlt := bsTriangularRem_lt n
  have hsum := choose_two_bsTriangularLen_add_rem n
  by_contra h; obtain hm1 : bsTriangularLen n = 1 := by omega
  rw [hm1] at hlt hsum; simp at hsum; omega

/-- **Uniqueness of the triangular decomposition**: for `1 ≤ m` and `b < m`, one has
`m.choose 2 + b = n` if and only if `m = bsTriangularLen n` and `b = bsTriangularRem n`. -/
theorem eq_bsTriangularLen_and_rem_iff {n m b : ℕ} (hm : 1 ≤ m) (hb : b < m) :
    m.choose 2 + b = n ↔ m = bsTriangularLen n ∧ b = bsTriangularRem n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsum0 := choose_two_bsTriangularLen_add_rem n
    have hb0 := bsTriangularRem_lt n
    have hm_eq : m = bsTriangularLen n := by
      rcases lt_trichotomy m (bsTriangularLen n) with h1 | h2 | h3
      · have hch : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
        rw [Nat.choose_one_right] at hch
        have := Nat.choose_le_choose 2 (by omega : m + 1 ≤ bsTriangularLen n); omega
      · exact h2
      · have hch : (bsTriangularLen n + 1).choose 2 =
            (bsTriangularLen n).choose 1 + (bsTriangularLen n).choose 2 :=
          Nat.choose_succ_succ (bsTriangularLen n) 1
        rw [Nat.choose_one_right] at hch
        have := Nat.choose_le_choose 2 (by omega : bsTriangularLen n + 1 ≤ m); omega
    subst hm_eq; exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; exact choose_two_bsTriangularLen_add_rem n

/-- Recovering `PaperLib.Nat.bsTriangularLen` on `m.choose 2 + b` when `1 ≤ m` and `b < m`. -/
@[simp, grind =] theorem bsTriangularLen_choose_two_add {m b : ℕ} (hm : 1 ≤ m) (hb : b < m) :
    bsTriangularLen (m.choose 2 + b) = m := ((eq_bsTriangularLen_and_rem_iff hm hb).mp rfl).1.symm

/-- Recovering `PaperLib.Nat.bsTriangularRem` on `m.choose 2 + b` when `1 ≤ m` and `b < m`. -/
@[simp, grind =] theorem bsTriangularRem_choose_two_add {m b : ℕ} (hm : 1 ≤ m) (hb : b < m) :
    bsTriangularRem (m.choose 2 + b) = b := ((eq_bsTriangularLen_and_rem_iff hm hb).mp rfl).2.symm

/-- For every `0 < n`, there exists a unique pair `(m, b)` with `2 ≤ m`, `b < m`, and
`m.choose 2 + b = n`. -/
theorem existsUnique_choose_two_add_of_pos {n : ℕ} (hn : 0 < n) :
    ∃! mb : ℕ × ℕ, 2 ≤ mb.1 ∧ mb.2 < mb.1 ∧ mb.1.choose 2 + mb.2 = n := by
  refine ⟨(bsTriangularLen n, bsTriangularRem n), ⟨two_le_bsTriangularLen_of_pos hn,
    bsTriangularRem_lt n, choose_two_bsTriangularLen_add_rem n⟩, ?_⟩
  rintro ⟨m, b⟩ ⟨hm, hb, hsum⟩
  obtain ⟨rfl, rfl⟩ := (eq_bsTriangularLen_and_rem_iff (by omega) hb).mp hsum; rfl

end PaperLib.Nat

namespace PaperLib.Nat.Partition

/-- Equivalence between `m.Partition` and `n.Partition` induced by `h : m = n`. -/
def congr {m n : ℕ} (h : m = n) : m.Partition ≃ n.Partition where
  toFun p := ⟨p.parts, p.parts_pos, p.parts_sum.trans h⟩
  invFun q := ⟨q.parts, q.parts_pos, q.parts_sum.trans h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unfolded characterization of `PaperLib.Nat.Partition.congr`. -/
theorem congr_def {m n : ℕ} (h : m = n) (p : m.Partition) :
    congr h p = ⟨p.parts, p.parts_pos, p.parts_sum.trans h⟩ := by rfl

/-- `PaperLib.Nat.Partition.congr rfl` is the identity equivalence. -/
@[simp, grind =] theorem congr_rfl {n : ℕ} :
    congr (rfl : n = n) = Equiv.refl n.Partition := by rfl

/-- Composition law for `PaperLib.Nat.Partition.congr`. -/
@[simp, grind =] theorem congr_congr {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) (p : k.Partition) :
    congr h₂ (congr h₁ p) = congr (h₁.trans h₂) p := by rfl

/-- `YoungDiagram.ofPartition` is invariant under `PaperLib.Nat.Partition.congr`. -/
@[simp, grind =] theorem ofPartition_congr {m n : ℕ} (h : m = n) (p : m.Partition) :
    YoungDiagram.ofPartition (congr h p) = YoungDiagram.ofPartition p := by rfl

/-- `PaperLib.Nat.Partition.congr` commutes with forward iteration of `bulgarianSolitaire`. -/
@[simp, grind =] theorem iterate_bulgarianSolitaire_congr {m n : ℕ} (h : m = n) (t : ℕ)
    (p : m.Partition) :
    bulgarianSolitaire^[t] (congr h p) = congr h (bulgarianSolitaire^[t] p) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext1; simp [bulgarianSolitaire_def]; rfl

/-- `PaperLib.Nat.Partition.congr` transports `staircasePartition` by size equality. -/
@[simp, grind =] theorem congr_staircasePartition {m n : ℕ} (h : m = n) (w : List Bool)
    (hw : w.length.choose 2 + w.countTrue = m) :
    congr h (PaperLib.List.staircasePartition m w hw) =
      PaperLib.List.staircasePartition n w (hw.trans h) := by rfl

end PaperLib.Nat.Partition

/-! ### Brandt's classification of periodic Young diagrams and periodic partitions -/

namespace PaperLib.YoungDiagram

open _root_.YoungDiagram

private lemma diagWeight_iterate_bulgarianSolitaire_le (μ : YoungDiagram) :
    ∀ t : ℕ, diagWeight (bulgarianSolitaire^[t] μ) ≤ diagWeight μ
  | 0 => le_rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact (diagWeight_bulgarianSolitaire_le _).trans (diagWeight_iterate_bulgarianSolitaire_le μ t)

private lemma rowLen_zero_le_colLen_zero_succ_of_isPeriodicPt {μ : YoungDiagram} {T : ℕ}
    (hT : 0 < T) (hper : Function.IsPeriodicPt bulgarianSolitaire T μ) :
    μ.rowLen 0 ≤ μ.colLen 0 + 1 := by
  rw [← diagWeight_bulgarianSolitaire_eq_iff]
  have h1 := diagWeight_bulgarianSolitaire_le μ
  have hsplit : bulgarianSolitaire^[T] μ = bulgarianSolitaire^[T - 1] (bulgarianSolitaire μ) := by
    conv_lhs => rw [show T = (T - 1) + 1 by omega, Function.iterate_succ_apply]
  have h2 : diagWeight μ ≤ diagWeight (bulgarianSolitaire μ) := by
    calc diagWeight μ = diagWeight (bulgarianSolitaire^[T - 1] (bulgarianSolitaire μ)) := by
          rw [← hsplit, hper.eq]
      _ ≤ diagWeight (bulgarianSolitaire μ) := diagWeight_iterate_bulgarianSolitaire_le _ _
  omega

private lemma mem_iterate_bulgarianSolitaire_down {μ : YoungDiagram}
    (h_all : ∀ t : ℕ, (bulgarianSolitaire^[t] μ).rowLen 0 ≤
      (bulgarianSolitaire^[t] μ).colLen 0 + 1) {d i : ℕ} :
    ∀ s : ℕ, i + s ≤ d → ((i + s, d - (i + s)) ∈ bulgarianSolitaire^[s] μ ↔ (i, d - i) ∈ μ)
  | 0, _ => by simp
  | s + 1, hs => by
    rw [Function.iterate_succ_apply', show i + (s + 1) = (i + s) + 1 by omega,
      mem_bulgarianSolitaire_succ_iff (h_all s), show d - (i + s + 1) + 1 = d - (i + s) by omega,
      mem_iterate_bulgarianSolitaire_down h_all s (by omega)]

private lemma mem_zero_iterate_sub {μ : YoungDiagram}
    (h_all : ∀ t : ℕ, (bulgarianSolitaire^[t] μ).rowLen 0 ≤
      (bulgarianSolitaire^[t] μ).colLen 0 + 1) {d i : ℕ} (hi : i ≤ d) :
    (0, d) ∈ bulgarianSolitaire^[d + 1 - i] μ ↔ (i, d - i) ∈ μ := by
  rw [show d + 1 - i = (d - i) + 1 by omega, Function.iterate_succ_apply',
    mem_bulgarianSolitaire_zero_iff (h_all (d - i))]
  simpa [Nat.add_sub_of_le hi] using
    mem_iterate_bulgarianSolitaire_down h_all (d := d) (i := i) (d - i) (by omega)

private lemma mem_zero_iterate_add_mul {μ : YoungDiagram}
    (h_all : ∀ t : ℕ, (bulgarianSolitaire^[t] μ).rowLen 0 ≤
      (bulgarianSolitaire^[t] μ).colLen 0 + 1) (d r : ℕ) :
    ∀ q : ℕ, (0, d) ∈ bulgarianSolitaire^[r + (d + 1) * q] μ ↔ (0, d) ∈ bulgarianSolitaire^[r] μ
  | 0 => by simp
  | q + 1 => by
    have hstep := mem_zero_iterate_sub (μ := bulgarianSolitaire^[r + (d + 1) * q] μ)
      (fun s ↦ by rw [← Function.iterate_add_apply]; exact h_all _) (Nat.zero_le d)
    simp only [Nat.sub_zero] at hstep
    rw [show r + (d + 1) * (q + 1) = (d + 1) + (r + (d + 1) * q) by ring,
      Function.iterate_add_apply]
    exact hstep.trans (mem_zero_iterate_add_mul h_all d r q)

private lemma mem_zero_iterate_of_modEq {μ : YoungDiagram}
    (h_all : ∀ t : ℕ, (bulgarianSolitaire^[t] μ).rowLen 0 ≤
      (bulgarianSolitaire^[t] μ).colLen 0 + 1) {d i t : ℕ} (hi : i ≤ d)
    (ht : t ≡ d + 1 - i [MOD d + 1]) :
    (0, d) ∈ bulgarianSolitaire^[t] μ ↔ (i, d - i) ∈ μ := by
  have hmod : ∀ m : ℕ, (0, d) ∈ bulgarianSolitaire^[m] μ ↔
      (0, d) ∈ bulgarianSolitaire^[m % (d + 1)] μ := fun m ↦ by
    conv_lhs => rw [← Nat.mod_add_div m (d + 1)]
    exact mem_zero_iterate_add_mul h_all d (m % (d + 1)) (m / (d + 1))
  rw [hmod t, ht, ← hmod (d + 1 - i), mem_zero_iterate_sub h_all hi]

private lemma empty_ge_antidiag_of_missing {μ : YoungDiagram}
    (hper : μ ∈ Function.periodicPts bulgarianSolitaire) {d i₀ : ℕ} (hi₀ : i₀ ≤ d)
    (hmiss : (i₀, d - i₀) ∉ μ) :
    ∀ e : ℕ, d + 1 ≤ e → ∀ i ≤ e, (i, e - i) ∉ μ := by
  rcases hper with ⟨T, hT, hT_per⟩
  have h_all : ∀ t : ℕ, (bulgarianSolitaire^[t] μ).rowLen 0 ≤
      (bulgarianSolitaire^[t] μ).colLen 0 + 1 := fun t ↦
    rowLen_zero_le_colLen_zero_succ_of_isPeriodicPt hT (hT_per.apply_iterate t)
  have hstep : ∀ {c j₀ j₁ : ℕ}, j₀ ≤ c → (j₀, c - j₀) ∉ μ → j₁ ≤ c + 1 → (j₁, c + 1 - j₁) ∉ μ := by
    intro c j₀ j₁ hj₀ hmj₀ hj₁ hmem₁
    have hcop : Nat.Coprime (c + 1) (c + 2) := by
      rw [Nat.Coprime, show c + 2 = (c + 1) + 1 from rfl, Nat.gcd_self_add_right, Nat.gcd_one_right]
    obtain ⟨t, ht₀, ht₁⟩ := Nat.chineseRemainder hcop (c + 1 - j₀) (c + 2 - j₁)
    exact mt (mem_zero_iterate_of_modEq h_all hj₀ ht₀).mp hmj₀
      ((bulgarianSolitaire^[t] μ).up_left_mem le_rfl (Nat.le_succ c)
        ((mem_zero_iterate_of_modEq h_all hj₁ ht₁).mpr hmem₁))
  intro e he; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he; clear he
  induction k with
  | zero => exact fun _ hi ↦ hstep hi₀ hmiss hi
  | succ k ih =>
    exact fun i hi ↦ by
      simpa [Nat.add_assoc] using
        hstep (Nat.zero_le (d + 1 + k)) (ih 0 (Nat.zero_le _)) (by omega : i ≤ d + 1 + k + 1)

private lemma iterate_bulgarianSolitaire_ofBinaryWord (w : List Bool) :
    ∀ t : ℕ, bulgarianSolitaire^[t] (ofBinaryWord w) = ofBinaryWord (w.rotate (t * (w.length - 1)))
  | 0 => by simp
  | t + 1 => by
    rw [Function.iterate_succ_apply', iterate_bulgarianSolitaire_ofBinaryWord w t,
      bulgarianSolitaire_ofBinaryWord, List.length_rotate, List.rotate_rotate, Nat.succ_mul]

/-- Every binary-word Young diagram `ofBinaryWord w` is periodic under `bulgarianSolitaire`. -/
theorem ofBinaryWord_mem_periodicPts_bulgarianSolitaire (w : List Bool) :
    ofBinaryWord w ∈ Function.periodicPts bulgarianSolitaire := by
  rcases eq_or_ne w [] with rfl | hw
  · exact ⟨1, Nat.one_pos,
      by simp [Function.IsPeriodicPt, Function.IsFixedPt, bulgarianSolitaire_bot]⟩
  · refine ⟨w.length, List.length_pos_of_ne_nil hw, ?_⟩
    change bulgarianSolitaire^[w.length] (ofBinaryWord w) = ofBinaryWord w
    rw [iterate_bulgarianSolitaire_ofBinaryWord, List.rotate_length_mul]

/-- **Brandt's classification of periodic Young diagrams**: `μ` is periodic under
`PaperLib.YoungDiagram.bulgarianSolitaire` iff `μ = ofBinaryWord w` for a binary word `w` of length
`PaperLib.Nat.bsTriangularLen μ.card` and `true`-count `PaperLib.Nat.bsTriangularRem μ.card`. -/
theorem mem_periodicPts_bulgarianSolitaire_iff {μ : YoungDiagram} :
    μ ∈ Function.periodicPts bulgarianSolitaire ↔
      ∃ w : List Bool,
        w.length = PaperLib.Nat.bsTriangularLen μ.card ∧
          w.countTrue = PaperLib.Nat.bsTriangularRem μ.card ∧ μ = ofBinaryWord w := by
  refine ⟨fun hper ↦ ?_, fun ⟨w, _, _, hμ⟩ ↦ hμ ▸ ofBinaryWord_mem_periodicPts_bulgarianSolitaire w⟩
  classical
  have hex : ∃ d : ℕ, ∃ i ≤ d, (i, d - i) ∉ μ := by
    obtain ⟨d, hd⟩ := μ.exists_notMem_row 0; exact ⟨d, 0, Nat.zero_le d, by simpa using hd⟩
  set d₀ := Nat.find hex
  obtain ⟨i₀, hi₀, hmiss₀⟩ := Nat.find_spec hex
  have hfull : ∀ d < d₀, ∀ i ≤ d, (i, d - i) ∈ μ := fun d hd i hi ↦ by
    by_contra hnot; exact Nat.find_min hex hd ⟨i, hi, hnot⟩
  have hempty := empty_ge_antidiag_of_missing hper hi₀ hmiss₀
  set w : List Bool := List.ofFn fun i : Fin (d₀ + 1) ↦ decide ((i.1, d₀ - i.1) ∈ μ)
  have hw_len : w.length = d₀ + 1 := List.length_ofFn
  have hμ_eq : μ = ofBinaryWord w := by
    ext ⟨i, j⟩; rw [mem_cells, mem_cells]
    rcases lt_trichotomy (i + j) d₀ with hlt | heq | hgt
    · exact iff_of_true
        (by simpa [show i + j - i = j by omega] using hfull (i + j) hlt i (by omega))
        (mem_ofBinaryWord_of_add_succ_lt (by omega))
    · have hi_lt : i < w.length := by omega
      rw [show j = d₀ - i by omega,
        show (i, d₀ - i) ∈ ofBinaryWord w ↔ (i, w.length - 1 - i) ∈ ofBinaryWord w by
          rw [hw_len, Nat.add_sub_cancel],
        mem_ofBinaryWord_sub_one_iff hi_lt]
      simp only [w, List.getElem_ofFn, decide_eq_true_eq]
    · exact iff_of_false
        (by simpa [show i + j - i = j by omega] using hempty (i + j) (by omega) i (by omega))
        (notMem_ofBinaryWord_of_length_le_add (by omega))
  have hlt_count : w.countTrue < w.length := by
    by_contra hge
    have hall := le_antisymm w.countTrue_le_length (Nat.le_of_not_lt hge)
    rw [List.countTrue_def, List.count_eq_length] at hall
    have hi₀_lt : i₀ < w.length := by omega
    have hw_i₀ : w[i₀]'hi₀_lt = true := (hall _ (List.getElem_mem hi₀_lt)).symm
    simp only [w, List.getElem_ofFn, decide_eq_true_eq] at hw_i₀; exact hmiss₀ hw_i₀
  have hcard : w.length.choose 2 + w.countTrue = μ.card := by rw [hμ_eq, card_ofBinaryWord]
  obtain ⟨hlen_eq, hrem_eq⟩ :=
    (PaperLib.Nat.eq_bsTriangularLen_and_rem_iff (by omega : 1 ≤ w.length) hlt_count).mp hcard
  exact ⟨w, hlen_eq, hrem_eq, hμ_eq⟩

end PaperLib.YoungDiagram

namespace PaperLib.Nat.Partition

private lemma ofPartition_iterate_bulgarianSolitaire {n : ℕ} (p : n.Partition) :
    ∀ t : ℕ, YoungDiagram.ofPartition (bulgarianSolitaire^[t] p) =
      PaperLib.YoungDiagram.bulgarianSolitaire^[t] (YoungDiagram.ofPartition p)
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← PaperLib.YoungDiagram.bulgarianSolitaire_ofPartition,
      ofPartition_iterate_bulgarianSolitaire p t]

private lemma ofPartition_injective {n : ℕ} :
    Function.Injective (YoungDiagram.ofPartition (n := n)) :=
  fun _ _ h ↦ YoungDiagram.equivPartition.symm.injective (Subtype.ext h)

/-- **Brandt's periodic point classification on `Nat.Partition`**: `p : n.Partition` is periodic
under `PaperLib.Nat.Partition.bulgarianSolitaire` iff `p` is the staircase partition of a binary
word `w` of length `PaperLib.Nat.bsTriangularLen n` and weight
`PaperLib.Nat.bsTriangularRem n`. -/
theorem mem_periodicPts_bulgarianSolitaire_iff {n : ℕ} {p : n.Partition} :
    p ∈ Function.periodicPts bulgarianSolitaire ↔
      ∃ (w : List Bool) (hw : w.length.choose 2 + w.countTrue = n),
        w.length = PaperLib.Nat.bsTriangularLen n ∧
          w.countTrue = PaperLib.Nat.bsTriangularRem n ∧
            p = PaperLib.List.staircasePartition n w hw := by
  have hper_iff : p ∈ Function.periodicPts bulgarianSolitaire ↔
      YoungDiagram.ofPartition p ∈
        Function.periodicPts PaperLib.YoungDiagram.bulgarianSolitaire := by
    simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt]
    refine ⟨fun ⟨T, hT, hpT⟩ ↦ ⟨T, hT, by rw [← ofPartition_iterate_bulgarianSolitaire, hpT]⟩,
      fun ⟨T, hT, hμT⟩ ↦
        ⟨T, hT, ofPartition_injective (by rwa [ofPartition_iterate_bulgarianSolitaire])⟩⟩
  rw [hper_iff, PaperLib.YoungDiagram.mem_periodicPts_bulgarianSolitaire_iff,
    YoungDiagram.card_ofPartition]
  refine ⟨fun ⟨w, hlen, hrem, hμ⟩ ↦ ?_, fun ⟨w, _, hlen, hrem, hp⟩ ↦ ?_⟩
  · have hw : w.length.choose 2 + w.countTrue = n := by
      rw [hlen, hrem, PaperLib.Nat.choose_two_bsTriangularLen_add_rem]
    exact ⟨w, hw, hlen, hrem,
      ofPartition_injective (by rw [hμ, PaperLib.List.ofPartition_staircasePartition])⟩
  · exact ⟨w, hlen, hrem, by rw [hp, PaperLib.List.ofPartition_staircasePartition]⟩

/-- Every integer partition `p : n.Partition` eventually enters a periodic cycle under forward
iteration of `PaperLib.Nat.Partition.bulgarianSolitaire`. -/
theorem exists_iterate_mem_periodicPts_bulgarianSolitaire {n : ℕ} (p : n.Partition) :
    ∃ t : ℕ, bulgarianSolitaire^[t] p ∈ Function.periodicPts bulgarianSolitaire := by
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card n.Partition + 1) ↦ bulgarianSolitaire^[t.1] p) (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · refine ⟨i.1, j.1 - i.1, by omega, ?_⟩
    change bulgarianSolitaire^[j.1 - i.1] (bulgarianSolitaire^[i.1] p) = bulgarianSolitaire^[i.1] p
    rw [← Function.iterate_add_apply, show j.1 - i.1 + i.1 = j.1 by omega, heq]
  · refine ⟨j.1, i.1 - j.1, by omega, ?_⟩
    change bulgarianSolitaire^[i.1 - j.1] (bulgarianSolitaire^[j.1] p) = bulgarianSolitaire^[j.1] p
    rw [← Function.iterate_add_apply, show i.1 - j.1 + j.1 = i.1 by omega, ← heq]

end PaperLib.Nat.Partition

/-! ### Brandt cycles, attracting basins, transient levels, and level generating polynomials -/

namespace PaperLib.Cycle

open _root_.Cycle

/-- The Brandt recurrent cycle $\mathbf{C}_N \subseteq \mathcal{P}(n(N))$ of a binary necklace
`N : Cycle Bool` (`{default}` when `N = Cycle.nil`). -/
def brandtCycle (N : Cycle Bool) : Finset (necklacePartitionSize N).Partition :=
  (N.lists.pmap
    (fun (w : List Bool) (hw : (w : Cycle Bool) = N) ↦
      PaperLib.List.staircasePartition (necklacePartitionSize N) w
        (by rw [← hw, necklacePartitionSize_coe]))
    (fun _ hw ↦ mem_lists_iff_coe_eq.mp hw)).toFinset

/-- Unfolded characterization of `PaperLib.Cycle.brandtCycle` via `Cycle.lists`. -/
theorem brandtCycle_def (N : Cycle Bool) :
    brandtCycle N = (N.lists.pmap
      (fun (w : List Bool) (hw : (w : Cycle Bool) = N) ↦
        PaperLib.List.staircasePartition (necklacePartitionSize N) w
          (by rw [← hw, necklacePartitionSize_coe]))
      (fun _ hw ↦ mem_lists_iff_coe_eq.mp hw)).toFinset := by rfl

/-- Membership in `brandtCycle N` holds iff `p` is the staircase partition of a word in `N`. -/
@[grind =] theorem mem_brandtCycle_iff {N : Cycle Bool}
    {p : (necklacePartitionSize N).Partition} :
    p ∈ brandtCycle N ↔
      ∃ (w : List Bool) (hw : (w : Cycle Bool) = N),
        p = PaperLib.List.staircasePartition (necklacePartitionSize N) w
          (by rw [← hw, necklacePartitionSize_coe]) := by
  simp only [brandtCycle, Multiset.mem_toFinset, Multiset.mem_pmap, mem_lists_iff_coe_eq]
  exact ⟨fun ⟨w, hw, hp⟩ ↦ ⟨w, hw, hp.symm⟩, fun ⟨w, hw, hp⟩ ↦ ⟨w, hw, hp.symm⟩⟩

private lemma partition_eq_of_eq_zero {m : ℕ} (hm : m = 0) (p q : m.Partition) : p = q := by
  subst hm; exact Subsingleton.elim p q

/-- For the empty necklace `Cycle.nil`, `brandtCycle` is the singleton `{default}`. -/
@[simp, grind =] theorem brandtCycle_nil :
    brandtCycle (_root_.Cycle.nil : Cycle Bool) = {default} := by
  ext p; rw [mem_brandtCycle_iff, Finset.mem_singleton]
  exact ⟨fun _ ↦ partition_eq_of_eq_zero necklacePartitionSize_nil p default,
    fun _ ↦ ⟨[], rfl, partition_eq_of_eq_zero necklacePartitionSize_nil _ _⟩⟩

/-- Every representative word `w` of `N` defines a member of `brandtCycle N`. -/
theorem staircasePartition_mem_brandtCycle {N : Cycle Bool} (w : List Bool)
    (hw : (w : Cycle Bool) = N) :
    PaperLib.List.staircasePartition (necklacePartitionSize N) w
        (by rw [← hw, necklacePartitionSize_coe]) ∈ brandtCycle N :=
  mem_brandtCycle_iff.mpr ⟨w, hw, rfl⟩

/-- `brandtCycle N` is nonempty for every binary necklace `N : Cycle Bool`. -/
theorem brandtCycle_nonempty (N : Cycle Bool) : (brandtCycle N).Nonempty :=
  Quot.inductionOn N fun w ↦ ⟨_, staircasePartition_mem_brandtCycle w rfl⟩

/-- `brandtCycle N` has strictly positive cardinality for every `N : Cycle Bool`. -/
theorem card_brandtCycle_pos (N : Cycle Bool) : 0 < (brandtCycle N).card :=
  (brandtCycle_nonempty N).card_pos

/-- `brandtCycle N` is forward-invariant under `PaperLib.Nat.Partition.bulgarianSolitaire`. -/
theorem bulgarianSolitaire_mem_brandtCycle {N : Cycle Bool}
    {p : (necklacePartitionSize N).Partition} (hp : p ∈ brandtCycle N) :
    PaperLib.Nat.Partition.bulgarianSolitaire p ∈ brandtCycle N := by
  obtain ⟨w, hw, rfl⟩ := mem_brandtCycle_iff.mp hp
  have hrot : ((w.rotate (w.length - 1) : List Bool) : Cycle Bool) = N := by
    rw [← hw, coe_eq_coe]; exact List.IsRotated.symm ⟨w.length - 1, rfl⟩
  rw [PaperLib.List.bulgarianSolitaire_staircasePartition]
  exact staircasePartition_mem_brandtCycle (w.rotate (w.length - 1)) hrot

/-- Every forward iterate of `p ∈ brandtCycle N` remains in `brandtCycle N`. -/
theorem iterate_bulgarianSolitaire_mem_brandtCycle {N : Cycle Bool}
    {p : (necklacePartitionSize N).Partition} (hp : p ∈ brandtCycle N) :
    ∀ t : ℕ, PaperLib.Nat.Partition.bulgarianSolitaire^[t] p ∈ brandtCycle N
  | 0 => hp
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact bulgarianSolitaire_mem_brandtCycle (iterate_bulgarianSolitaire_mem_brandtCycle hp t)

private lemma iterate_bulgarianSolitaire_staircasePartition (n : ℕ) (w : List Bool)
    (hw : w.length.choose 2 + w.countTrue = n) :
    ∀ t : ℕ, PaperLib.Nat.Partition.bulgarianSolitaire^[t]
        (PaperLib.List.staircasePartition n w hw) =
      PaperLib.List.staircasePartition n (w.rotate (t * (w.length - 1))) (by simpa using hw)
  | 0 => by simp
  | t + 1 => by
    rw [Function.iterate_succ_apply', iterate_bulgarianSolitaire_staircasePartition n w hw t,
      PaperLib.List.bulgarianSolitaire_staircasePartition]
    simp only [List.length_rotate, List.rotate_rotate, Nat.succ_mul]

/-- Every partition in `brandtCycle N` is periodic under
`PaperLib.Nat.Partition.bulgarianSolitaire`. -/
theorem mem_periodicPts_of_mem_brandtCycle {N : Cycle Bool}
    {p : (necklacePartitionSize N).Partition} (hp : p ∈ brandtCycle N) :
    p ∈ Function.periodicPts PaperLib.Nat.Partition.bulgarianSolitaire := by
  obtain ⟨w, hw, rfl⟩ := mem_brandtCycle_iff.mp hp
  rcases eq_or_ne w [] with rfl | hne
  · exact ⟨1, Nat.one_pos,
      partition_eq_of_eq_zero (by rw [← hw, necklacePartitionSize_coe]; rfl) _ _⟩
  · refine ⟨w.length, List.length_pos_of_ne_nil hne, ?_⟩
    change PaperLib.Nat.Partition.bulgarianSolitaire^[w.length] _ = _
    rw [iterate_bulgarianSolitaire_staircasePartition]
    exact PaperLib.List.staircasePartition_congr (List.rotate_length_mul w (w.length - 1))

/-- For every `p ∈ brandtCycle N`, `{bulgarianSolitaire^[t] p | t : ℕ}` equals `brandtCycle N`. -/
theorem orbit_eq_brandtCycle_of_mem {N : Cycle Bool} {p : (necklacePartitionSize N).Partition}
    (hp : p ∈ brandtCycle N) :
    {PaperLib.Nat.Partition.bulgarianSolitaire^[t] p | t : ℕ} = (brandtCycle N : Set _) := by
  ext q; simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ iterate_bulgarianSolitaire_mem_brandtCycle hp t, fun hq ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := mem_brandtCycle_iff.mp hp
  obtain ⟨u, hu, rfl⟩ := mem_brandtCycle_iff.mp hq
  obtain ⟨r, hr⟩ := coe_eq_coe.mp (hu.trans hw.symm)
  have hlen : u.length = w.length := by simpa using congrArg List.length hr
  rcases eq_or_ne w [] with rfl | hne
  · obtain rfl : u = [] := List.length_eq_zero_iff.mp (by simpa using hlen); exact ⟨0, rfl⟩
  · have hm : 1 ≤ w.length := List.length_pos_of_ne_nil hne
    refine ⟨r, (iterate_bulgarianSolitaire_staircasePartition _ _ _ r).trans
      (PaperLib.List.staircasePartition_congr ?_)⟩
    calc w.rotate (r * (w.length - 1))
        = u.rotate (r + r * (w.length - 1)) := by rw [← hr, List.rotate_rotate]
      _ = u.rotate (u.length * r) := by
            congr 1; rw [hlen]
            calc r + r * (w.length - 1) = r * (1 + (w.length - 1)) := by ring
              _ = w.length * r := by rw [show 1 + (w.length - 1) = w.length by omega, mul_comm]
      _ = u := List.rotate_length_mul u r

private lemma getElem_flatten_replicate_aux {α : Type*} {u : List α} (hu : 0 < u.length) :
    ∀ (k i : ℕ) (hi : i < ((List.replicate k u).flatten).length),
      ((List.replicate k u).flatten)[i]'hi = u[i % u.length]'(Nat.mod_lt i hu)
  | 0, _, hi => by simp at hi
  | k + 1, i, hi => by
    simp only [List.replicate_succ, List.flatten_cons] at hi ⊢
    if hiu : i < u.length then rw [List.getElem_append_left hiu]; simp [Nat.mod_eq_of_lt hiu]
    else
      have hle := Nat.le_of_not_lt hiu
      rw [List.getElem_append_right hle,
        getElem_flatten_replicate_aux hu k (i - u.length) (by rw [List.length_append] at hi; omega)]
      congr 1; exact (Nat.mod_eq_sub_mod hle).symm

private lemma rotate_flatten_replicate_eq {α : Type*} (u : List α) (k r : ℕ) :
    ((List.replicate k u).flatten).rotate r = (List.replicate k (u.rotate r)).flatten := by
  rcases eq_or_ne u [] with rfl | hu; · simp
  rcases k with _ | m; · simp
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  have hlen_w : ((List.replicate (m + 1) u).flatten).length = (m + 1) * u.length := by
    simp [List.length_flatten, List.map_replicate]
  refine List.ext_getElem (by simp [List.length_flatten, List.map_replicate]) fun i _ hi₂ ↦ ?_
  rw [List.getElem_rotate,
    getElem_flatten_replicate_aux hu_pos (m + 1) _
      (by rw [hlen_w]; exact Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos m) hu_pos)),
    getElem_flatten_replicate_aux (by simpa using hu_pos) (m + 1) i hi₂]
  simp only [hlen_w, List.length_rotate, List.getElem_rotate]
  congr 1; rw [mul_comm (m + 1) u.length, Nat.mod_mul_right_mod, Nat.mod_add_mod]

/-- **Cycle cardinality of necklace powers**: for every primitive binary necklace `P` and every
`1 ≤ k`, `(brandtCycle (repeatPow P k)).card = P.length`. -/
theorem card_brandtCycle_repeatPow_of_isPrimitive {P : Cycle Bool} (hP : IsPrimitive P) {k : ℕ}
    (hk : 1 ≤ k) : (brandtCycle (repeatPow P k)).card = P.length := by
  induction P using Quot.inductionOn with | _ p =>
  simp only [mk_eq_coe, isPrimitive_coe, length_coe] at hP ⊢
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hP.1
  set w₀ : List Bool := (List.replicate k p).flatten with hw₀_def
  have hw₀_coe : (w₀ : Cycle Bool) = repeatPow (p : Cycle Bool) k := (repeatPow_coe p k).symm
  let g : Fin p.length → (necklacePartitionSize (repeatPow (p : Cycle Bool) k)).Partition :=
    fun i ↦ PaperLib.List.staircasePartition _ (w₀.rotate i.1)
      (by rw [← hw₀_coe, necklacePartitionSize_coe]; simp)
  have himg : Finset.univ.image g = brandtCycle (repeatPow (p : Cycle Bool) k) := by
    ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_brandtCycle_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨w₀.rotate i.1, ?_, hi.symm⟩, fun ⟨u, hu, hq⟩ ↦ ?_⟩
    · rw [← hw₀_coe, coe_eq_coe]; exact List.IsRotated.symm ⟨i.1, rfl⟩
    · obtain ⟨r, rfl⟩ := coe_eq_coe.mp (hw₀_coe.trans hu.symm)
      have hr_mod : w₀.rotate r = w₀.rotate (r % p.length) := by
        rw [hw₀_def, rotate_flatten_replicate_eq, rotate_flatten_replicate_eq, List.rotate_mod]
      exact ⟨⟨r % p.length, Nat.mod_lt r hp_pos⟩,
        (PaperLib.List.staircasePartition_congr hr_mod.symm).trans hq.symm⟩
  have hinj : Function.Injective g := by
    intro i j hij
    have hw_eq := PaperLib.List.staircasePartition_injective_of_length_eq (by simp) hij
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have htake : ∀ r : ℕ, (w₀.rotate r).take p.length = p.rotate r := fun r ↦ by
      rw [hw₀_def, rotate_flatten_replicate_eq, Nat.add_comm 1 m, List.replicate_succ,
        List.flatten_cons, List.take_left' (List.length_rotate p r)]
    have hp_eq : p.rotate i.1 = p.rotate j.1 := by
      have := congrArg (List.take p.length) hw_eq; rwa [htake, htake] at this
    have hrot_cancel : ∀ {a b : ℕ}, a < b → b < p.length → p.rotate a = p.rotate b → False := by
      intro a b hab hblt hab_eq
      refine (List.isPrimitive_iff.mp hP).2 (b - a) (by omega) (by omega) ?_
      calc p.rotate (b - a)
          = (p.rotate (b - a)).rotate p.length := by
              conv_lhs => rw [← List.rotate_length (p.rotate (b - a)), List.length_rotate]
        _ = (p.rotate b).rotate (p.length - a) := by
              rw [List.rotate_rotate, List.rotate_rotate,
                show b - a + p.length = b + (p.length - a) by omega]
        _ = p := by rw [← hab_eq, List.rotate_rotate,
              show a + (p.length - a) = p.length by omega, List.rotate_length]
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact False.elim (hrot_cancel hlt j.2 hp_eq)
    · exact Fin.ext heq
    · exact False.elim (hrot_cancel hgt i.2 hp_eq.symm)
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- For a primitive binary necklace `P`, `(brandtCycle P).card = P.length`. -/
theorem card_brandtCycle_of_isPrimitive {P : Cycle Bool} (hP : IsPrimitive P) :
    (brandtCycle P).card = P.length := by
  rw [← congrArg (fun N : Cycle Bool ↦ (brandtCycle N).card) (repeatPow_one P)]
  exact card_brandtCycle_repeatPow_of_isPrimitive hP le_rfl

/-- The Brandt orbit (attracting basin) $\mathcal{O}_N \subseteq \mathcal{P}(n(N))$ of `N`. -/
noncomputable def brandtOrbit (N : Cycle Bool) : Finset (necklacePartitionSize N).Partition := by
  classical
  exact Finset.univ.filter fun p ↦
    ∃ t : ℕ, PaperLib.Nat.Partition.bulgarianSolitaire^[t] p ∈ brandtCycle N

/-- Unfolded characterization of `PaperLib.Cycle.brandtOrbit`. -/
theorem brandtOrbit_def (N : Cycle Bool) :
    brandtOrbit N = by
      classical
      exact Finset.univ.filter fun p ↦
        ∃ t : ℕ, PaperLib.Nat.Partition.bulgarianSolitaire^[t] p ∈ brandtCycle N := by rfl

/-- Membership in `brandtOrbit N` holds iff some forward iterate of `p` enters `brandtCycle N`. -/
@[grind =] theorem mem_brandtOrbit_iff {N : Cycle Bool}
    {p : (necklacePartitionSize N).Partition} :
    p ∈ brandtOrbit N ↔
      ∃ t : ℕ, PaperLib.Nat.Partition.bulgarianSolitaire^[t] p ∈ brandtCycle N := by
  classical
  simp [brandtOrbit]

/-- The recurrent cycle `brandtCycle N` is contained in its attracting basin `brandtOrbit N`. -/
theorem brandtCycle_subset_brandtOrbit (N : Cycle Bool) : brandtCycle N ⊆ brandtOrbit N :=
  fun _ hp ↦ mem_brandtOrbit_iff.mpr ⟨0, hp⟩

/-- `brandtOrbit N` is nonempty for every binary necklace `N : Cycle Bool`. -/
theorem brandtOrbit_nonempty (N : Cycle Bool) : (brandtOrbit N).Nonempty :=
  (brandtCycle_nonempty N).mono (brandtCycle_subset_brandtOrbit N)

/-- `brandtOrbit N` has strictly positive cardinality for every `N : Cycle Bool`. -/
theorem card_brandtOrbit_pos (N : Cycle Bool) : 0 < (brandtOrbit N).card :=
  (brandtOrbit_nonempty N).card_pos

/-- `(brandtCycle N).card` is bounded above by `(brandtOrbit N).card`. -/
theorem card_brandtCycle_le_card_brandtOrbit (N : Cycle Bool) :
    (brandtCycle N).card ≤ (brandtOrbit N).card :=
  Finset.card_le_card (brandtCycle_subset_brandtOrbit N)

/-- For every primitive binary necklace `P`, `P.length ≤ (brandtOrbit P).card`. -/
theorem length_le_card_brandtOrbit_of_isPrimitive {P : Cycle Bool} (hP : IsPrimitive P) :
    P.length ≤ (brandtOrbit P).card := by
  rw [← card_brandtCycle_of_isPrimitive hP]; exact card_brandtCycle_le_card_brandtOrbit P

/-- Complete forward/backward invariance of `brandtOrbit N` under one Bulgarian solitaire step. -/
@[grind =] theorem bulgarianSolitaire_mem_brandtOrbit_iff {N : Cycle Bool}
    {p : (necklacePartitionSize N).Partition} :
    PaperLib.Nat.Partition.bulgarianSolitaire p ∈ brandtOrbit N ↔ p ∈ brandtOrbit N := by
  simp only [mem_brandtOrbit_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t + 1, by rwa [Function.iterate_succ_apply]⟩, fun ⟨t, ht⟩ ↦ ?_⟩
  rcases t with _ | m
  · exact ⟨0, bulgarianSolitaire_mem_brandtCycle ht⟩
  · exact ⟨m, by rwa [Function.iterate_succ_apply] at ht⟩

/-- Invariance of `brandtOrbit N` under arbitrary forward iteration of Bulgarian solitaire. -/
@[grind =] theorem iterate_bulgarianSolitaire_mem_brandtOrbit_iff {N : Cycle Bool} (t : ℕ)
    {p : (necklacePartitionSize N).Partition} :
    PaperLib.Nat.Partition.bulgarianSolitaire^[t] p ∈ brandtOrbit N ↔ p ∈ brandtOrbit N := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, ih, bulgarianSolitaire_mem_brandtOrbit_iff]

/-- Transported Brandt basin `brandtOrbit N` inside `Finset n.Partition` along
`hN : necklacePartitionSize N = n`. -/
noncomputable def brandtOrbitOf (N : Cycle Bool) {n : ℕ}
    (hN : necklacePartitionSize N = n) : Finset n.Partition :=
  (brandtOrbit N).map (PaperLib.Nat.Partition.congr hN).toEmbedding

/-- Unfolded definition of `PaperLib.Cycle.brandtOrbitOf`. -/
theorem brandtOrbitOf_def (N : Cycle Bool) {n : ℕ} (hN : necklacePartitionSize N = n) :
    brandtOrbitOf N hN = (brandtOrbit N).map (PaperLib.Nat.Partition.congr hN).toEmbedding := by rfl

/-- Membership in `brandtOrbitOf N hN` via `PaperLib.Nat.Partition.congr hN.symm`. -/
@[simp, grind =] theorem mem_brandtOrbitOf_iff {N : Cycle Bool} {n : ℕ}
    {hN : necklacePartitionSize N = n} {p : n.Partition} :
    p ∈ brandtOrbitOf N hN ↔ PaperLib.Nat.Partition.congr hN.symm p ∈ brandtOrbit N := by
  rw [brandtOrbitOf_def, Finset.mem_map]
  exact ⟨fun ⟨q, hq, heq⟩ ↦ by simpa [← heq] using hq, fun hp ↦ ⟨_, hp, by simp⟩⟩

/-- Cardinality of `brandtOrbitOf N hN` equals `(brandtOrbit N).card`. -/
@[simp, grind =] theorem card_brandtOrbitOf (N : Cycle Bool) {n : ℕ}
    (hN : necklacePartitionSize N = n) : (brandtOrbitOf N hN).card = (brandtOrbit N).card :=
  Finset.card_map _

/-! ### Finite set of necklaces $\mathcal{N}_{m, b}$, disjoint basins, and triangular numbers -/

private lemma mem_iterate_binaryWords_iff :
    ∀ {m : ℕ} {w : List Bool},
      w ∈ ((fun S : Finset (List Bool) ↦ S.image (false :: ·) ∪ S.image (true :: ·))^[m] {[]}) ↔
        w.length = m
  | 0, _ => by simp
  | m + 1, [] => by simp [Function.iterate_succ_apply']
  | m + 1, b :: _ => by
    rw [Function.iterate_succ_apply']; cases b <;> simp [mem_iterate_binaryWords_iff]

/-- The finite set $\mathcal{N}_{m, b}$ of binary necklaces of length `m` and `true`-count `b`. -/
def necklacesOf (m b : ℕ) : Finset (Cycle Bool) :=
  ((((fun S : Finset (List Bool) ↦ S.image (false :: ·) ∪ S.image (true :: ·))^[m] {[]}).image
    _root_.Cycle.ofList).filter fun N ↦ countTrue N = b)

/-- Unfolded characterization of `PaperLib.Cycle.necklacesOf`. -/
theorem necklacesOf_def (m b : ℕ) :
    necklacesOf m b =
      ((((fun S : Finset (List Bool) ↦ S.image (false :: ·) ∪ S.image (true :: ·))^[m] {[]}).image
        _root_.Cycle.ofList).filter fun N ↦ countTrue N = b) := by rfl

/-- Membership in `PaperLib.Cycle.necklacesOf m b` holds iff `N.length = m` and
`countTrue N = b`. -/
@[simp, grind =] theorem mem_necklacesOf_iff {m b : ℕ} {N : Cycle Bool} :
    N ∈ necklacesOf m b ↔ N.length = m ∧ countTrue N = b := by
  simp only [necklacesOf, Finset.mem_filter, Finset.mem_image, mem_iterate_binaryWords_iff]
  refine ⟨fun ⟨⟨w, hw_len, hwN⟩, hb⟩ ↦ ⟨by rw [← hwN, length_coe, hw_len], hb⟩, ?_⟩
  induction N using Quot.inductionOn with | _ w => exact fun ⟨hm, hb⟩ ↦ ⟨⟨w, hm, rfl⟩, hb⟩

/-- Every necklace `N ∈ necklacesOf (bsTriangularLen n) (bsTriangularRem n)` has
`necklacePartitionSize N = n`. -/
theorem necklacePartitionSize_eq_of_mem_necklacesOf {n : ℕ} {N : Cycle Bool}
    (hN : N ∈ necklacesOf (PaperLib.Nat.bsTriangularLen n) (PaperLib.Nat.bsTriangularRem n)) :
    necklacePartitionSize N = n := by
  obtain ⟨hm, hb⟩ := mem_necklacesOf_iff.mp hN
  rw [necklacePartitionSize_def, hm, hb, PaperLib.Nat.choose_two_bsTriangularLen_add_rem]

private lemma mem_brandtCycle_eventually_of_mem_brandtOrbitOf {n : ℕ} {N : Cycle Bool}
    {hN : necklacePartitionSize N = n} {p : n.Partition} (hp : p ∈ brandtOrbitOf N hN) :
    ∃ t : ℕ, ∀ T, t ≤ T →
      PaperLib.Nat.Partition.bulgarianSolitaire^[T]
        (PaperLib.Nat.Partition.congr hN.symm p) ∈ brandtCycle N := by
  obtain ⟨t, ht⟩ := mem_brandtOrbit_iff.mp (mem_brandtOrbitOf_iff.mp hp)
  exact ⟨t, fun T hT ↦ by
    rw [show T = (T - t) + t by omega, Function.iterate_add_apply]
    exact iterate_bulgarianSolitaire_mem_brandtCycle ht (T - t)⟩

/-- **Existence and uniqueness of the attracting Brandt basin**: every `p : n.Partition` belongs to
`brandtOrbitOf N _` for a unique canonical necklace `N`. -/
theorem existsUnique_necklace_mem_brandtOrbit {n : ℕ} (p : n.Partition) :
    ∃! N : Cycle Bool,
      ∃ hN : N ∈ necklacesOf (PaperLib.Nat.bsTriangularLen n) (PaperLib.Nat.bsTriangularRem n),
        p ∈ brandtOrbitOf N (necklacePartitionSize_eq_of_mem_necklacesOf hN) := by
  obtain ⟨t₀, hper⟩ :=
    PaperLib.Nat.Partition.exists_iterate_mem_periodicPts_bulgarianSolitaire p
  obtain ⟨w, hw, hlen, hrem, hpt⟩ :=
    PaperLib.Nat.Partition.mem_periodicPts_bulgarianSolitaire_iff.mp hper
  have hw_mem : (w : Cycle Bool) ∈
      necklacesOf (PaperLib.Nat.bsTriangularLen n) (PaperLib.Nat.bsTriangularRem n) :=
    mem_necklacesOf_iff.mpr ⟨hlen, by rwa [countTrue_coe]⟩
  have hp₀ : p ∈ brandtOrbitOf (w : Cycle Bool)
      (necklacePartitionSize_eq_of_mem_necklacesOf hw_mem) := by
    rw [mem_brandtOrbitOf_iff, mem_brandtOrbit_iff]
    refine ⟨t₀, ?_⟩
    rw [PaperLib.Nat.Partition.iterate_bulgarianSolitaire_congr, hpt,
      PaperLib.Nat.Partition.congr_staircasePartition]
    exact staircasePartition_mem_brandtCycle w rfl
  refine ⟨(w : Cycle Bool), ⟨hw_mem, hp₀⟩, fun N' ⟨hN', hp'⟩ ↦ ?_⟩
  obtain ⟨t₁, ht₁⟩ := mem_brandtCycle_eventually_of_mem_brandtOrbitOf hp₀
  obtain ⟨t₂, ht₂⟩ := mem_brandtCycle_eventually_of_mem_brandtOrbitOf hp'
  obtain ⟨u₁, hu₁, heq₁⟩ := mem_brandtCycle_iff.mp (ht₁ (max t₁ t₂) (le_max_left _ _))
  obtain ⟨u₂, hu₂, heq₂⟩ := mem_brandtCycle_iff.mp (ht₂ (max t₁ t₂) (le_max_right _ _))
  have d₁ := congrArg YoungDiagram.ofPartition heq₁
  have d₂ := congrArg YoungDiagram.ofPartition heq₂
  simp only [PaperLib.Nat.Partition.iterate_bulgarianSolitaire_congr,
    PaperLib.Nat.Partition.ofPartition_congr,
    PaperLib.List.ofPartition_staircasePartition] at d₁ d₂
  have hu_len : u₁.length = u₂.length := by
    rw [show u₁.length = (w : Cycle Bool).length by rw [← hu₁, length_coe], length_coe, hlen,
      show u₂.length = N'.length by rw [← hu₂, length_coe], (mem_necklacesOf_iff.mp hN').1]
  rw [← hu₂,
    ← PaperLib.YoungDiagram.ofBinaryWord_injective_of_length_eq hu_len (d₁.symm.trans d₂), hu₁]

/-- Distinct necklaces in `necklacesOf (bsTriangularLen n) (bsTriangularRem n)` have
disjoint Brandt basins in `n.Partition`. -/
theorem disjoint_brandtOrbitOf {n : ℕ} {N₁ N₂ : Cycle Bool}
    (hN₁ : N₁ ∈ necklacesOf (PaperLib.Nat.bsTriangularLen n) (PaperLib.Nat.bsTriangularRem n))
    (hN₂ : N₂ ∈ necklacesOf (PaperLib.Nat.bsTriangularLen n) (PaperLib.Nat.bsTriangularRem n))
    (hne : N₁ ≠ N₂) :
    Disjoint (brandtOrbitOf N₁ (necklacePartitionSize_eq_of_mem_necklacesOf hN₁))
      (brandtOrbitOf N₂ (necklacePartitionSize_eq_of_mem_necklacesOf hN₂)) :=
  Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
    hne ((existsUnique_necklace_mem_brandtOrbit p).unique ⟨hN₁, hp₁⟩ ⟨hN₂, hp₂⟩)

/-- **Brandt's basin decomposition of `n.Partition`**: the Brandt orbits indexed by
`necklacesOf (bsTriangularLen n) (bsTriangularRem n)` partition `Finset.univ`. -/
theorem biUnion_brandtOrbitOf_eq_univ (n : ℕ) :
    (necklacesOf (PaperLib.Nat.bsTriangularLen n) (PaperLib.Nat.bsTriangularRem n)).attach.biUnion
      (fun N ↦ brandtOrbitOf N.1 (necklacePartitionSize_eq_of_mem_necklacesOf N.2)) =
      (Finset.univ : Finset n.Partition) := by
  rw [Finset.eq_univ_iff_forall]
  intro p; obtain ⟨N, ⟨hN, hp⟩, _⟩ := existsUnique_necklace_mem_brandtOrbit p
  exact Finset.mem_biUnion.mpr ⟨⟨N, hN⟩, Finset.mem_attach _ _, hp⟩

/-- Sum of Brandt basin cardinalities over canonical necklaces equals `Fintype.card n.Partition`. -/
theorem sum_card_brandtOrbit_eq_card_partition (n : ℕ) :
    ∑ N ∈ necklacesOf (PaperLib.Nat.bsTriangularLen n) (PaperLib.Nat.bsTriangularRem n),
        (brandtOrbit N).card = Fintype.card n.Partition := by
  have hpart := congrArg Finset.card (biUnion_brandtOrbitOf_eq_univ n)
  rw [Finset.card_univ, Finset.card_biUnion] at hpart
  · rw [← hpart, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun N _ ↦ (card_brandtOrbitOf N.1 _).symm
  · exact fun N₁ _ N₂ _ hne ↦ disjoint_brandtOrbitOf N₁.2 N₂.2 (Subtype.coe_ne_coe.mpr hne)

private lemma countTrue_replicate_false : ∀ m : ℕ, (List.replicate m false).countTrue = 0
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, countTrue_replicate_false m]

private lemma flatten_replicate_singleton_false :
    ∀ m : ℕ, (List.replicate m [false]).flatten = List.replicate m false
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons, flatten_replicate_singleton_false m,
      List.replicate_succ, List.singleton_append]

/-- Partition size of `repeatPow ([false] : Cycle Bool) (k + 1)` is `(k + 1).choose 2`. -/
@[grind =] theorem necklacePartitionSize_repeatPow_singleton_false (k : ℕ) :
    necklacePartitionSize (repeatPow ([false] : Cycle Bool) (k + 1)) = (k + 1).choose 2 := by
  rw [necklacePartitionSize_repeatPow, length_coe, countTrue_coe]
  have h0 : ([false] : List Bool).countTrue = 0 := countTrue_replicate_false 1; simp [h0]

/-- The Brandt cycle of `repeatPow ([false] : Cycle Bool) (k + 1)` has cardinality `1`. -/
@[grind =] theorem card_brandtCycle_repeatPow_singleton_false (k : ℕ) :
    (brandtCycle (repeatPow ([false] : Cycle Bool) (k + 1))).card = 1 :=
  card_brandtCycle_repeatPow_of_isPrimitive isPrimitive_singleton_false (Nat.succ_pos k)

/-- **Triangular-number collapse**: at every triangular number `(k + 1).choose 2`, the all-`false`
necklace `repeatPow ([false] : Cycle Bool) (k + 1)` attracts the entire space `Finset.univ`. -/
@[grind =] theorem brandtOrbit_repeatPow_singleton_false (k : ℕ) :
    brandtOrbit (repeatPow ([false] : Cycle Bool) (k + 1)) = Finset.univ := by
  set Wk : Cycle Bool := repeatPow ([false] : Cycle Bool) (k + 1) with hWk_def
  have hsize : necklacePartitionSize Wk = (k + 1).choose 2 + 0 := by
    rw [necklacePartitionSize_repeatPow_singleton_false, add_zero]
  have hlen_n : PaperLib.Nat.bsTriangularLen (necklacePartitionSize Wk) = k + 1 := by
    rw [hsize, PaperLib.Nat.bsTriangularLen_choose_two_add (Nat.succ_pos k) (Nat.succ_pos k)]
  have hrem_n : PaperLib.Nat.bsTriangularRem (necklacePartitionSize Wk) = 0 := by
    rw [hsize, PaperLib.Nat.bsTriangularRem_choose_two_add (Nat.succ_pos k) (Nat.succ_pos k)]
  rw [Finset.eq_univ_iff_forall]; intro p
  obtain ⟨N, ⟨hN, hp⟩, _⟩ := existsUnique_necklace_mem_brandtOrbit p
  obtain ⟨hN_len, hN_rem⟩ := mem_necklacesOf_iff.mp hN
  rw [hlen_n] at hN_len; rw [hrem_n] at hN_rem
  have hN_eq : N = Wk := by
    induction N using Quot.inductionOn with | _ w =>
    simp only [mk_eq_coe, length_coe, countTrue_coe] at hN_len hN_rem ⊢
    rw [List.countTrue_def, List.count_eq_zero] at hN_rem
    have hw_rep : w = List.replicate (k + 1) false := List.eq_replicate_iff.mpr
      ⟨hN_len, fun b hb ↦ by cases b with | false => rfl | true => exact False.elim (hN_rem hb)⟩
    rw [hWk_def, repeatPow_coe, flatten_replicate_singleton_false, hw_rep]
  subst hN_eq; simpa using mem_brandtOrbitOf_iff.mp hp

/-! ### Transient level statistic and level generating polynomials -/

/-- The transient level (first hitting time of `brandtCycle N` under forward Bulgarian solitaire)
of `p`, equal to `0` when `p ∉ brandtOrbit N`. -/
noncomputable def bsLevel (N : Cycle Bool) (p : (necklacePartitionSize N).Partition) : ℕ := by
  classical
  exact if hp : p ∈ brandtOrbit N then Nat.find (mem_brandtOrbit_iff.mp hp) else 0

/-- Unfolded characterization of `PaperLib.Cycle.bsLevel`. -/
theorem bsLevel_def (N : Cycle Bool) (p : (necklacePartitionSize N).Partition) :
    bsLevel N p = by
      classical
      exact if hp : p ∈ brandtOrbit N then Nat.find (mem_brandtOrbit_iff.mp hp) else 0 := by rfl

/-- Outside `brandtOrbit N`, `bsLevel N p` defaults to `0`. -/
theorem bsLevel_of_notMem_brandtOrbit {N : Cycle Bool} {p : (necklacePartitionSize N).Partition}
    (hp : p ∉ brandtOrbit N) : bsLevel N p = 0 := by
  classical
  simp [bsLevel, hp]

/-- Iterating Bulgarian solitaire `bsLevel N p` times on `p ∈ brandtOrbit N` lands in
`brandtCycle N`. -/
theorem iterate_bulgarianSolitaire_bsLevel_mem {N : Cycle Bool}
    {p : (necklacePartitionSize N).Partition} (hp : p ∈ brandtOrbit N) :
    PaperLib.Nat.Partition.bulgarianSolitaire^[bsLevel N p] p ∈ brandtCycle N := by
  classical
  simp only [bsLevel, hp, ↓reduceDIte]; exact Nat.find_spec (mem_brandtOrbit_iff.mp hp)

/-- Minimality of `bsLevel N p`: if the `m`-th iterate hits `brandtCycle N`, `bsLevel N p ≤ m`. -/
theorem bsLevel_le_of_iterate_mem {N : Cycle Bool} {p : (necklacePartitionSize N).Partition}
    {m : ℕ} (hm : PaperLib.Nat.Partition.bulgarianSolitaire^[m] p ∈ brandtCycle N) :
    bsLevel N p ≤ m := by
  classical
  have hp : p ∈ brandtOrbit N := mem_brandtOrbit_iff.mpr ⟨m, hm⟩
  simp only [bsLevel, hp, ↓reduceDIte]; exact Nat.find_min' (mem_brandtOrbit_iff.mp hp) hm

/-- No iterate strictly before `bsLevel N p` lies in `brandtCycle N`. -/
theorem notMem_brandtCycle_iterate_of_lt_bsLevel {N : Cycle Bool}
    {p : (necklacePartitionSize N).Partition} {m : ℕ} (hm : m < bsLevel N p) :
    PaperLib.Nat.Partition.bulgarianSolitaire^[m] p ∉ brandtCycle N :=
  fun hmem ↦ Nat.not_le_of_lt hm (bsLevel_le_of_iterate_mem hmem)

/-- Exact characterization of `bsLevel N p = d` for `p ∈ brandtOrbit N`. -/
theorem bsLevel_eq_iff {N : Cycle Bool} {p : (necklacePartitionSize N).Partition}
    (hp : p ∈ brandtOrbit N) {d : ℕ} :
    bsLevel N p = d ↔
      PaperLib.Nat.Partition.bulgarianSolitaire^[d] p ∈ brandtCycle N ∧
        ∀ m < d, PaperLib.Nat.Partition.bulgarianSolitaire^[m] p ∉ brandtCycle N := by
  classical
  simp only [bsLevel, hp, ↓reduceDIte]; exact Nat.find_eq_iff (mem_brandtOrbit_iff.mp hp)

/-- For `p ∈ brandtOrbit N`, `bsLevel N p = 0` if and only if `p ∈ brandtCycle N`. -/
theorem bsLevel_eq_zero_iff {N : Cycle Bool} {p : (necklacePartitionSize N).Partition}
    (hp : p ∈ brandtOrbit N) : bsLevel N p = 0 ↔ p ∈ brandtCycle N := by
  rw [bsLevel_eq_iff hp]; simp

/-- The level-`0` subset of `brandtOrbit N` is `brandtCycle N`. -/
@[simp, grind =] theorem filter_bsLevel_eq_zero (N : Cycle Bool) :
    {p ∈ brandtOrbit N | bsLevel N p = 0} = brandtCycle N := by
  ext p; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hp, h0⟩ ↦ (bsLevel_eq_zero_iff hp).mp h0,
    fun hc ↦ ⟨brandtCycle_subset_brandtOrbit N hc,
      (bsLevel_eq_zero_iff (brandtCycle_subset_brandtOrbit N hc)).mpr hc⟩⟩

/-- One forward solitaire step from `p ∈ brandtOrbit N \ brandtCycle N` decrements `bsLevel`. -/
theorem bsLevel_eq_succ_of_notMem_brandtCycle {N : Cycle Bool}
    {p : (necklacePartitionSize N).Partition} (hp : p ∈ brandtOrbit N) (hc : p ∉ brandtCycle N) :
    bsLevel N p = bsLevel N (PaperLib.Nat.Partition.bulgarianSolitaire p) + 1 := by
  have hp' : PaperLib.Nat.Partition.bulgarianSolitaire p ∈ brandtOrbit N :=
    bulgarianSolitaire_mem_brandtOrbit_iff.mpr hp
  rw [bsLevel_eq_iff hp]
  refine ⟨by rw [Function.iterate_succ_apply]; exact iterate_bulgarianSolitaire_bsLevel_mem hp',
    fun m hm ↦ ?_⟩
  rcases m with _ | k
  · exact hc
  · rw [Function.iterate_succ_apply]
    exact notMem_brandtCycle_iterate_of_lt_bsLevel (Nat.lt_of_succ_lt_succ hm)

/-- Characterization of level `d + 1` states in `brandtOrbit N` as non-cycle preimages of level `d`
states in `brandtOrbit N`. -/
theorem mem_brandtOrbit_and_bsLevel_eq_succ_iff {N : Cycle Bool}
    {q : (necklacePartitionSize N).Partition} {d : ℕ} :
    (q ∈ brandtOrbit N ∧ bsLevel N q = d + 1) ↔
      q ∉ brandtCycle N ∧ PaperLib.Nat.Partition.bulgarianSolitaire q ∈ brandtOrbit N ∧
        bsLevel N (PaperLib.Nat.Partition.bulgarianSolitaire q) = d := by
  refine ⟨fun ⟨hq, hd⟩ ↦ ?_, fun ⟨hc, hq', hd'⟩ ↦ ?_⟩
  · have hc : q ∉ brandtCycle N := fun hc ↦ by have := (bsLevel_eq_zero_iff hq).mpr hc; omega
    have hstep := bsLevel_eq_succ_of_notMem_brandtCycle hq hc
    exact ⟨hc, bulgarianSolitaire_mem_brandtOrbit_iff.mpr hq, Nat.succ.inj (hstep.symm.trans hd)⟩
  · have hq : q ∈ brandtOrbit N := bulgarianSolitaire_mem_brandtOrbit_iff.mp hq'
    exact ⟨hq, by rw [bsLevel_eq_succ_of_notMem_brandtCycle hq hc, hd']⟩

/-- The level generating polynomial
$\mathcal{D}_N(X) = \sum_{p \in \mathcal{O}_N} X^{\mathrm{bsLevel}_N(p)} \in \mathbb{Z}[X]$. -/
noncomputable def bsLevelGenPoly (N : Cycle Bool) : Polynomial ℤ :=
  ∑ p ∈ brandtOrbit N, Polynomial.X ^ bsLevel N p

/-- Unfolded formula for `PaperLib.Cycle.bsLevelGenPoly`. -/
theorem bsLevelGenPoly_def (N : Cycle Bool) :
    bsLevelGenPoly N = ∑ p ∈ brandtOrbit N, Polynomial.X ^ bsLevel N p := by rfl

/-- The `d`-th coefficient of `bsLevelGenPoly N` counts states in `brandtOrbit N` at level `d`. -/
@[simp, grind =] theorem coeff_bsLevelGenPoly (N : Cycle Bool) (d : ℕ) :
    (bsLevelGenPoly N).coeff d = (#{p ∈ brandtOrbit N | bsLevel N p = d} : ℤ) := by
  rw [bsLevelGenPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  have hswap : ∀ p : (necklacePartitionSize N).Partition,
      (if d = bsLevel N p then (1 : ℤ) else 0) = if bsLevel N p = d then 1 else 0 :=
    fun _ ↦ by simp [eq_comm]
  simp [hswap]

/-- The constant term `(bsLevelGenPoly N).coeff 0` equals `((brandtCycle N).card : ℤ)`. -/
theorem coeff_zero_bsLevelGenPoly (N : Cycle Bool) :
    (bsLevelGenPoly N).coeff 0 = ((brandtCycle N).card : ℤ) := by simp

/-- Evaluating `bsLevelGenPoly N` at `1` recovers `((brandtOrbit N).card : ℤ)`. -/
@[simp, grind =] theorem eval_one_bsLevelGenPoly (N : Cycle Bool) :
    (bsLevelGenPoly N).eval 1 = ((brandtOrbit N).card : ℤ) := by
  rw [bsLevelGenPoly_def, ← Polynomial.coe_evalRingHom, map_sum]; simp

/-! ### Pham's geometric orbit-growth conjecture and unconditional structural consequences -/

/-- Pham's geometric orbit-growth conjecture for Bulgarian solitaire (Nhung Pham,
*Limiting behavior in growth of Bulgarian solitaire orbits*, 2023): for every primitive binary
necklace `P` with `3 ≤ P.length`, there exists an integer `c P` such that
`|(brandtOrbit (repeatPow P k))| = (c P) ^ (k - 1) * |(brandtOrbit P)|`
for every `k ≥ 2`, and `c (beadComplement P) = c P`. -/
def BulgarianSolitaireOrbitGrowthConjecture : Prop :=
  ∃ c : Cycle Bool → ℤ,
    (∀ P : Cycle Bool, IsPrimitive P → 3 ≤ P.length →
      ∀ k : ℕ, 2 ≤ k →
        (((brandtOrbit (repeatPow P k)).card : ℤ) =
          c P ^ (k - 1) * ((brandtOrbit P).card : ℤ))) ∧
    (∀ P : Cycle Bool, IsPrimitive P → 3 ≤ P.length → c (beadComplement P) = c P)

/-- Unfolded definition of `PaperLib.Cycle.BulgarianSolitaireOrbitGrowthConjecture`. -/
theorem bulgarianSolitaireOrbitGrowthConjecture_def :
    BulgarianSolitaireOrbitGrowthConjecture =
      ∃ c : Cycle Bool → ℤ,
        (∀ P : Cycle Bool, IsPrimitive P → 3 ≤ P.length → ∀ k : ℕ, 2 ≤ k →
          (((brandtOrbit (repeatPow P k)).card : ℤ) =
            c P ^ (k - 1) * ((brandtOrbit P).card : ℤ))) ∧
        (∀ P : Cycle Bool, IsPrimitive P → 3 ≤ P.length → c (beadComplement P) = c P) := by rfl

/-- Existential characterization of `PaperLib.Cycle.BulgarianSolitaireOrbitGrowthConjecture`. -/
@[grind =] theorem bulgarianSolitaireOrbitGrowthConjecture_iff :
    BulgarianSolitaireOrbitGrowthConjecture ↔
      ∃ c : Cycle Bool → ℤ,
        (∀ P : Cycle Bool, IsPrimitive P → 3 ≤ P.length → ∀ k : ℕ, 2 ≤ k →
          (((brandtOrbit (repeatPow P k)).card : ℤ) =
            c P ^ (k - 1) * ((brandtOrbit P).card : ℤ))) ∧
        (∀ P : Cycle Bool, IsPrimitive P → 3 ≤ P.length → c (beadComplement P) = c P) := by
  exact Iff.rfl

/-- Any integer growth-base function `c` satisfying the geometric power law at `P` satisfies
`c P * ((brandtOrbit P).card : ℤ) = ((brandtOrbit (repeatPow P 2)).card : ℤ)` and `1 ≤ c P`. -/
theorem orbitGrowth_witness_spec {c : Cycle Bool → ℤ} {P : Cycle Bool}
    (hc : ∀ k : ℕ, 2 ≤ k →
      ((brandtOrbit (repeatPow P k)).card : ℤ) = c P ^ (k - 1) * ((brandtOrbit P).card : ℤ)) :
    c P * ((brandtOrbit P).card : ℤ) = ((brandtOrbit (repeatPow P 2)).card : ℤ) ∧ 1 ≤ c P := by
  have hk2 : ((brandtOrbit (repeatPow P 2)).card : ℤ) = c P * ((brandtOrbit P).card : ℤ) := by
    simpa using hc 2 le_rfl
  have hpos1 : (0 : ℤ) < ((brandtOrbit P).card : ℤ) := Int.natCast_pos.mpr (card_brandtOrbit_pos P)
  have hpos2 : (0 : ℤ) < ((brandtOrbit (repeatPow P 2)).card : ℤ) :=
    Int.natCast_pos.mpr (card_brandtOrbit_pos (repeatPow P 2))
  have hc_pos : 0 < c P := by
    by_contra hle; push Not at hle
    have := mul_nonpos_of_nonpos_of_nonneg hle hpos1.le; omega
  exact ⟨hk2.symm, by omega⟩

/-- Under `BulgarianSolitaireOrbitGrowthConjecture`, for every primitive necklace `P` with
`3 ≤ P.length`, there exists a unique integer growth base `cP` satisfying the geometric power law,
with `cP * |(brandtOrbit P)| = |(brandtOrbit (repeatPow P 2))|` and `1 ≤ cP`. -/
theorem BulgarianSolitaireOrbitGrowthConjecture.pos_ratio
    (h : BulgarianSolitaireOrbitGrowthConjecture) {P : Cycle Bool} (hP : IsPrimitive P)
    (hlen : 3 ≤ P.length) :
    ∃! cP : ℤ,
      cP * ((brandtOrbit P).card : ℤ) = ((brandtOrbit (repeatPow P 2)).card : ℤ) ∧
        1 ≤ cP ∧
        ∀ k : ℕ, 2 ≤ k →
          ((brandtOrbit (repeatPow P k)).card : ℤ) = cP ^ (k - 1) * ((brandtOrbit P).card : ℤ) := by
  obtain ⟨c, hc_pow, _⟩ := h
  obtain ⟨h2, h1⟩ := orbitGrowth_witness_spec (hc_pow P hP hlen)
  refine ⟨c P, ⟨h2, h1, hc_pow P hP hlen⟩, fun c' ⟨h2', _, _⟩ ↦ ?_⟩
  exact mul_right_cancel₀ (Int.natCast_pos.mpr (card_brandtOrbit_pos P)).ne' (h2'.trans h2.symm)

/-- Under `BulgarianSolitaireOrbitGrowthConjecture`, for every primitive necklace `P` with
`3 ≤ P.length` and every `2 ≤ k`,
`|(brandtOrbit (repeatPow P k))| * |(brandtOrbit P)| ^ (k - 2) =
|(brandtOrbit (repeatPow P 2))| ^ (k - 1)`. -/
theorem BulgarianSolitaireOrbitGrowthConjecture.pow_card_brandtOrbit_mul
    (h : BulgarianSolitaireOrbitGrowthConjecture) {P : Cycle Bool} (hP : IsPrimitive P)
    (hlen : 3 ≤ P.length) {k : ℕ} (hk : 2 ≤ k) :
    ((brandtOrbit (repeatPow P k)).card : ℤ) * ((brandtOrbit P).card : ℤ) ^ (k - 2) =
      ((brandtOrbit (repeatPow P 2)).card : ℤ) ^ (k - 1) := by
  obtain ⟨cP, ⟨h2, _, hpow⟩, _⟩ := h.pos_ratio hP hlen
  calc ((brandtOrbit (repeatPow P k)).card : ℤ) * ((brandtOrbit P).card : ℤ) ^ (k - 2)
      = cP ^ (k - 1) * (((brandtOrbit P).card : ℤ) * ((brandtOrbit P).card : ℤ) ^ (k - 2)) := by
          rw [hpow k hk, mul_assoc]
    _ = (cP * ((brandtOrbit P).card : ℤ)) ^ (k - 1) := by
          rw [← pow_succ', show k - 2 + 1 = k - 1 by omega, mul_pow]
    _ = ((brandtOrbit (repeatPow P 2)).card : ℤ) ^ (k - 1) := by rw [h2]

/-- Under `BulgarianSolitaireOrbitGrowthConjecture`, every primitive necklace `P` with
`3 ≤ P.length` and its bead complement `beadComplement P` satisfy
`|(brandtOrbit P)| * |(brandtOrbit (repeatPow (beadComplement P) 2))| =
|(brandtOrbit (beadComplement P))| * |(brandtOrbit (repeatPow P 2))|`. -/
theorem BulgarianSolitaireOrbitGrowthConjecture.card_brandtOrbit_beadComplement_mul
    (h : BulgarianSolitaireOrbitGrowthConjecture) {P : Cycle Bool} (hP : IsPrimitive P)
    (hlen : 3 ≤ P.length) :
    ((brandtOrbit P).card : ℤ) * ((brandtOrbit (repeatPow (beadComplement P) 2)).card : ℤ) =
      ((brandtOrbit (beadComplement P)).card : ℤ) * ((brandtOrbit (repeatPow P 2)).card : ℤ) := by
  obtain ⟨c, hc_pow, hc_comp⟩ := h
  have hP' : IsPrimitive (beadComplement P) := isPrimitive_beadComplement_iff.mpr hP
  have hlen' : 3 ≤ (beadComplement P).length := by simpa using hlen
  have h2 := (orbitGrowth_witness_spec (hc_pow P hP hlen)).1
  have h2' := (orbitGrowth_witness_spec (hc_pow (beadComplement P) hP' hlen')).1
  calc ((brandtOrbit P).card : ℤ) * ((brandtOrbit (repeatPow (beadComplement P) 2)).card : ℤ)
      = ((brandtOrbit P).card : ℤ) *
          (c (beadComplement P) * ((brandtOrbit (beadComplement P)).card : ℤ)) := by rw [← h2']
    _ = ((brandtOrbit (beadComplement P)).card : ℤ) * (c P * ((brandtOrbit P).card : ℤ)) := by
          rw [hc_comp P hP hlen]; ring
    _ = ((brandtOrbit (beadComplement P)).card : ℤ) * ((brandtOrbit (repeatPow P 2)).card : ℤ) := by
          rw [h2]

end PaperLib.Cycle
