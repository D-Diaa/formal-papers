module

public import PaperLib.Combinatorics.Young.Greene
public import PaperLib.Combinatorics.Young.GrowthDiagram

import Mathlib.Data.Finset.Sort

/-!
# Global RSK Shape and Greene's Characterization of Growth Diagrams

This module establishes the global characterization of Fomin's growth diagrams in terms of the
Robinson--Schensted correspondence and Greene's $k$-chain union invariants:

1. **Sub-rectangle cross words (`YoungDiagram.subrectCrossWord`)**: for a finite cross set
   `X : Finset (ℕ × ℕ)` and corner `(r, c)`, scanning columns `0, …, c - 1` from left to right
   and recording the row coordinates `r' < r` with `(r', c') ∈ X` yields the duplicate-free
   sub-rectangle word `subrectCrossWord X r c`, with `r + 1` and `c + 1` recurrences linking it
   to `TauCeti.rowInsert` and `TauCeti.appendToRow`.
2. **NE-chains and SE-chains (`YoungDiagram.IsNEChain`, `YoungDiagram.IsSEChain`,
   `YoungDiagram.maxNEUnion`, `YoungDiagram.maxSEUnion`)**: unions of $k$ NE-chains (row and
   column both increasing) and $k$ SE-chains (column increasing, row decreasing) inside the
   sub-rectangle `[0, r) × [0, c)`, identified via the column-ordered cross enumeration with
   `List.maxIncUnion` and `List.maxDecUnion` of `subrectCrossWord X r c`.
3. **Theorem 2 (`YoungDiagram.forwardCorner_eq_tableauShape`,
   `YoungDiagram.forwardCorner_permRookFilling_eq_ofPartition_rsk`)**: at every corner `(r, c)`,
   the growth-diagram label `forwardCorner X r c` equals the shape of the Robinson--Schensted
   insertion tableau `P(subrectCrossWord X r c)`. For the rook matrix of `σ : Equiv.Perm (Fin n)`
   on `square n`, `forwardCorner` at `(n, n)` recovers `(TauCeti.rsk n σ).1`.
4. **Greene's global characterization `(G1)`–`(G2)` (`YoungDiagram.sum_range_rowLen_forwardCorner`,
   `YoungDiagram.sum_range_colLen_forwardCorner`)**: the prefix sums of row lengths and column
   lengths of `forwardCorner F.crosses r c` equal `maxNEUnion F.crosses r c k` and
   `maxSEUnion F.crosses r c k`, respectively, with difference formulas, `k = 1` longest-chain
   corollaries, and `backwardCorner` variants.
5. **Concrete witnesses**: Krattenthaler's growth diagram example and a 4-cycle permutation in
   `Equiv.Perm (Fin 4)`.

## Main declarations

- `YoungDiagram.subrectCrosses`, `YoungDiagram.subrectCrossWord`: sub-rectangle cross set and
  left-to-right column scan word.
- `YoungDiagram.IsNEChain`, `YoungDiagram.IsSEChain`, `YoungDiagram.IsNEUnion`,
  `YoungDiagram.IsSEUnion`, `YoungDiagram.maxNEUnion`, `YoungDiagram.maxSEUnion`: NE- and
  SE-chains and their $k$-union maxima.
- `YoungDiagram.maxNEUnion_eq_maxIncUnion`, `YoungDiagram.maxSEUnion_eq_maxDecUnion`: bridge to
  word-level `List.maxIncUnion` and `List.maxDecUnion`.
- `YoungDiagram.forwardCorner_eq_tableauShape_of_inj`, `YoungDiagram.forwardCorner_eq_tableauShape`,
  `YoungDiagram.backwardCorner_eq_tableauShape`: sub-rectangle RSK shape theorem.
- `YoungDiagram.square`, `YoungDiagram.permRookFilling`,
  `YoungDiagram.forwardCorner_permRookFilling_eq_ofPartition_rsk`,
  `YoungDiagram.forwardCorner_permRookFilling_inv_eq_ofPartition_rsk`: permutation specialization.
- `YoungDiagram.sum_range_rowLen_forwardCorner`, `YoungDiagram.sum_range_colLen_forwardCorner`,
  `YoungDiagram.rowLen_forwardCorner_eq_sub`, `YoungDiagram.colLen_forwardCorner_eq_sub`,
  `YoungDiagram.rowLen_zero_forwardCorner_eq_maxNEUnion_one`,
  `YoungDiagram.colLen_zero_forwardCorner_eq_maxSEUnion_one`: Greene's `(G1)`–`(G2)`.
- `YoungDiagram.krattenthaler_global_witness`, `YoungDiagram.perm_fourCycle_growth_witness`:
  concrete witnesses.
-/

@[expose] public section

namespace YoungDiagram

/-! ### Sub-Rectangle Cross Sets and Cross Words -/

/-- The subset of crosses of `X` lying strictly inside the sub-rectangle `[0, r) × [0, c)`. -/
def subrectCrosses (X : Finset (ℕ × ℕ)) (r c : ℕ) : Finset (ℕ × ℕ) :=
  X.filter fun p ↦ p.1 < r ∧ p.2 < c

theorem subrectCrosses_def (X : Finset (ℕ × ℕ)) (r c : ℕ) :
    subrectCrosses X r c = X.filter fun p ↦ p.1 < r ∧ p.2 < c := rfl

@[simp]
theorem mem_subrectCrosses {X : Finset (ℕ × ℕ)} {r c : ℕ} {p : ℕ × ℕ} :
    p ∈ subrectCrosses X r c ↔ p ∈ X ∧ p.1 < r ∧ p.2 < c := by
  simp [subrectCrosses]

@[simp]
theorem subrectCrosses_zero_left (X : Finset (ℕ × ℕ)) (c : ℕ) :
    subrectCrosses X 0 c = ∅ := by ext p; simp

@[simp]
theorem subrectCrosses_zero_right (X : Finset (ℕ × ℕ)) (r : ℕ) :
    subrectCrosses X r 0 = ∅ := by ext p; simp

theorem subrectCrosses_subset (X : Finset (ℕ × ℕ)) (r c : ℕ) :
    subrectCrosses X r c ⊆ X := Finset.filter_subset _ _

/-- Sorted list of row coordinates `r' < r` of crosses in column `c` of `X`. -/
def colCrosses (X : Finset (ℕ × ℕ)) (r c : ℕ) : List ℕ :=
  ((Finset.range r).filter fun r' ↦ (r', c) ∈ X).sort (· ≤ ·)

private theorem mem_colCrosses_iff {X : Finset (ℕ × ℕ)} {r c r' : ℕ} :
    r' ∈ colCrosses X r c ↔ r' < r ∧ (r', c) ∈ X := by
  simp [colCrosses]

private theorem colCrosses_zero (X : Finset (ℕ × ℕ)) (c : ℕ) :
    colCrosses X 0 c = [] := by
  simp [colCrosses]

private theorem colCrosses_eq_singleton {X : Finset (ℕ × ℕ)}
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q)
    {r c r' : ℕ} (hr' : r' < r) (hx : (r', c) ∈ X) :
    colCrosses X r c = [r'] := by
  have hfilt : (Finset.range r).filter (fun r'' ↦ (r'', c) ∈ X) = {r'} := by
    ext r''
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨_, hx''⟩ ↦ congrArg Prod.fst (hcol hx'' hx rfl),
      by rintro rfl; exact ⟨hr', hx⟩⟩
  simp [colCrosses, hfilt]

private theorem colCrosses_eq_nil {X : Finset (ℕ × ℕ)} {r c : ℕ}
    (hno : ∀ r' < r, (r', c) ∉ X) :
    colCrosses X r c = [] := by
  have hfilt : (Finset.range r).filter (fun r'' ↦ (r'', c) ∈ X) = ∅ := by
    ext r''; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    exact fun ⟨hr'', hx''⟩ ↦ hno r'' hr'' hx''
  simp [colCrosses, hfilt]

/-- The **sub-rectangle cross word** `subrectCrossWord X r c`: scans columns `0, 1, …, c - 1`
from left to right and records the row coordinate `r' < r` of each cross `(r', c') ∈ X`. -/
def subrectCrossWord (X : Finset (ℕ × ℕ)) (r : ℕ) : ℕ → List ℕ
  | 0 => []
  | c + 1 => subrectCrossWord X r c ++ colCrosses X r c

theorem subrectCrossWord_zero_right (X : Finset (ℕ × ℕ)) (r : ℕ) :
    subrectCrossWord X r 0 = [] := rfl

@[simp]
theorem subrectCrossWord_zero_left (X : Finset (ℕ × ℕ)) (c : ℕ) :
    subrectCrossWord X 0 c = [] := by
  induction c with
  | zero => rfl
  | succ c ih => simp [subrectCrossWord, ih, colCrosses_zero]

theorem subrectCrossWord_succ_right (X : Finset (ℕ × ℕ)) (r c : ℕ) :
    subrectCrossWord X r (c + 1) = subrectCrossWord X r c ++ colCrosses X r c := rfl

theorem subrectCrossWord_succ_right_of_mem {X : Finset (ℕ × ℕ)}
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q)
    {r c r' : ℕ} (hr' : r' < r) (hx : (r', c) ∈ X) :
    subrectCrossWord X r (c + 1) = subrectCrossWord X r c ++ [r'] := by
  rw [subrectCrossWord_succ_right, colCrosses_eq_singleton hcol hr' hx]

theorem subrectCrossWord_succ_right_of_notMem (X : Finset (ℕ × ℕ)) {r c : ℕ}
    (hno : ∀ r' < r, (r', c) ∉ X) :
    subrectCrossWord X r (c + 1) = subrectCrossWord X r c := by
  rw [subrectCrossWord_succ_right, colCrosses_eq_nil hno, List.append_nil]

theorem mem_subrectCrossWord_iff {X : Finset (ℕ × ℕ)} {r c r' : ℕ} :
    r' ∈ subrectCrossWord X r c ↔ r' < r ∧ ∃ c' < c, (r', c') ∈ X := by
  induction c with
  | zero => simp [subrectCrossWord_zero_right]
  | succ c ih =>
    rw [subrectCrossWord_succ_right, List.mem_append, ih, mem_colCrosses_iff]
    constructor
    · rintro (⟨hr', c', hc', hx⟩ | ⟨hr', hx⟩)
      · exact ⟨hr', c', Nat.lt_succ_of_lt hc', hx⟩
      · exact ⟨hr', c, Nat.lt_succ_self c, hx⟩
    · rintro ⟨hr', c', hc', hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hc' | rfl
      · exact Or.inl ⟨hr', c', hc', hx⟩
      · exact Or.inr ⟨hr', hx⟩

theorem lt_of_mem_subrectCrossWord {X : Finset (ℕ × ℕ)} {r c z : ℕ}
    (hz : z ∈ subrectCrossWord X r c) : z < r :=
  (mem_subrectCrossWord_iff.mp hz).1

theorem subrectCrossWord_nodup {X : Finset (ℕ × ℕ)}
    (hrow : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.1 = q.1 → p = q)
    (r c : ℕ) : (subrectCrossWord X r c).Nodup := by
  induction c with
  | zero => simp [subrectCrossWord_zero_right]
  | succ c ih =>
    rw [subrectCrossWord_succ_right, List.nodup_append]
    refine ⟨ih, Finset.sort_nodup _ _, fun a ha b hb hab ↦ ?_⟩
    subst hab
    obtain ⟨_, c', hc', hxc'⟩ := mem_subrectCrossWord_iff.mp ha
    obtain ⟨_, hxc⟩ := mem_colCrosses_iff.mp hb
    have hcc' := congrArg Prod.snd (hrow hxc' hxc rfl)
    omega

theorem subrectCrossWord_succ_left_of_notMem (X : Finset (ℕ × ℕ)) {r c : ℕ}
    (hno : ∀ c' < c, (r, c') ∉ X) :
    subrectCrossWord X (r + 1) c = subrectCrossWord X r c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [subrectCrossWord_succ_right, subrectCrossWord_succ_right,
      ih fun c' hc' ↦ hno c' (Nat.lt_succ_of_lt hc')]
    congr 1
    dsimp only [colCrosses]
    congr 1
    ext r'
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hr', hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hr' | rfl
      · exact ⟨hr', hx⟩
      · exact absurd hx (hno c (Nat.lt_succ_self c))
    · rintro ⟨hr', hx⟩
      exact ⟨Nat.lt_succ_of_lt hr', hx⟩

theorem subrectCrossWord_succ_left_of_mem {X : Finset (ℕ × ℕ)}
    (hrow : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.1 = q.1 → p = q)
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q)
    {r c c₀ : ℕ} (hc₀ : c₀ < c) (hx : (r, c₀) ∈ X) :
    ∃ u v : List ℕ,
      subrectCrossWord X r c = u ++ v ∧
      subrectCrossWord X (r + 1) c = u ++ [r] ++ v ∧
      (∀ z ∈ u, z < r) ∧ (∀ z ∈ v, z < r) := by
  induction c with
  | zero => exact absurd hc₀ (Nat.not_lt_zero _)
  | succ c ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc₀ with hc₀ | rfl
    · obtain ⟨u, v, h1, h2, hu, hv⟩ := ih hc₀
      have hnot_r : (r, c) ∉ X := fun hc ↦ by
        have := congrArg Prod.snd (hrow hc hx rfl)
        omega
      have hcol_eq : colCrosses X (r + 1) c = colCrosses X r c := by
        dsimp only [colCrosses]
        congr 1
        ext r'
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨hr', hr'x⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp hr').resolve_right
          fun heq ↦ hnot_r (heq ▸ hr'x), hr'x⟩,
          fun ⟨hr', hr'x⟩ ↦ ⟨Nat.lt_succ_of_lt hr', hr'x⟩⟩
      refine ⟨u, v ++ colCrosses X r c, ?_, ?_, hu, fun z hz ↦ ?_⟩
      · rw [subrectCrossWord_succ_right, h1, List.append_assoc]
      · rw [subrectCrossWord_succ_right, h2, hcol_eq, List.append_assoc, List.append_assoc]
      · rcases List.mem_append.mp hz with hz | hz
        · exact hv z hz
        · exact (mem_colCrosses_iff.mp hz).1
    · have hno_col : ∀ r' < r, (r', c₀) ∉ X := fun r' hr' hx' ↦ by
        have := congrArg Prod.fst (hcol hx' hx rfl)
        omega
      have hno_row : ∀ c' < c₀, (r, c') ∉ X := fun c' hc' hx' ↦ by
        have := congrArg Prod.snd (hrow hx' hx rfl)
        omega
      refine ⟨subrectCrossWord X r c₀, [], ?_, ?_,
        fun z hz ↦ lt_of_mem_subrectCrossWord hz, fun _ hz ↦ by simp at hz⟩
      · rw [subrectCrossWord_succ_right_of_notMem X hno_col, List.append_nil]
      · rw [subrectCrossWord_succ_right_of_mem hcol (Nat.lt_succ_self r) hx,
          subrectCrossWord_succ_left_of_notMem X hno_row, List.append_nil]

private def subrectCrossList (X : Finset (ℕ × ℕ)) (r : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | c + 1 => subrectCrossList X r c ++ (colCrosses X r c).map fun r' ↦ (r', c)

private theorem map_fst_subrectCrossList (X : Finset (ℕ × ℕ)) (r c : ℕ) :
    (subrectCrossList X r c).map Prod.fst = subrectCrossWord X r c := by
  induction c with
  | zero => rfl
  | succ c ih => simp [subrectCrossList, subrectCrossWord_succ_right, ih, List.map_map,
      Function.comp_def]

private theorem length_subrectCrossList (X : Finset (ℕ × ℕ)) (r c : ℕ) :
    (subrectCrossList X r c).length = (subrectCrossWord X r c).length := by
  rw [← map_fst_subrectCrossList X r c, List.length_map]

private theorem mem_subrectCrossList_iff {X : Finset (ℕ × ℕ)} {r c : ℕ} {p : ℕ × ℕ} :
    p ∈ subrectCrossList X r c ↔ p ∈ subrectCrosses X r c := by
  induction c with
  | zero => simp [subrectCrossList]
  | succ c ih =>
    rw [subrectCrossList, List.mem_append, ih, List.mem_map, mem_subrectCrosses,
      mem_subrectCrosses]
    constructor
    · rintro (⟨hp, hr, hc⟩ | ⟨r', hr', rfl⟩)
      · exact ⟨hp, hr, Nat.lt_succ_of_lt hc⟩
      · obtain ⟨hr'', hx⟩ := mem_colCrosses_iff.mp hr'
        exact ⟨hx, hr'', Nat.lt_succ_self c⟩
    · rintro ⟨hp, hr, hc⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hce
      · exact Or.inl ⟨hp, hr, hc⟩
      · refine Or.inr ⟨p.1, mem_colCrosses_iff.mpr ⟨hr, ?_⟩, ?_⟩
        · rwa [← hce]
        · exact Prod.ext rfl hce.symm

private theorem pairwise_snd_lt_subrectCrossList {X : Finset (ℕ × ℕ)}
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q)
    (r c : ℕ) : (subrectCrossList X r c).Pairwise fun p q ↦ p.2 < q.2 := by
  induction c with
  | zero => simp [subrectCrossList]
  | succ c ih =>
    rw [subrectCrossList, List.pairwise_append]
    refine ⟨ih, ?_, fun a ha b hb ↦ ?_⟩
    · by_cases hex : ∃ r' < r, (r', c) ∈ X
      · obtain ⟨r', hr', hx⟩ := hex
        simp [colCrosses_eq_singleton hcol hr' hx]
      · push Not at hex
        simp [colCrosses_eq_nil hex]
    · obtain ⟨_, _, hca⟩ := mem_subrectCrosses.mp (mem_subrectCrossList_iff.mp ha)
      obtain ⟨r', _, rfl⟩ := List.mem_map.mp hb
      exact hca

theorem length_subrectCrossWord {X : Finset (ℕ × ℕ)}
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q)
    (r c : ℕ) : (subrectCrossWord X r c).length = (subrectCrosses X r c).card := by
  rw [← length_subrectCrossList]
  have hnd : (subrectCrossList X r c).Nodup :=
    (pairwise_snd_lt_subrectCrossList hcol r c).imp (fun h h' ↦ by simp [h'] at h)
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext p
  rw [List.mem_toFinset, mem_subrectCrossList_iff]

/-! ### NE-Chains, SE-Chains, and Bridge to Word-Level Greene Invariants -/

/-- A subset `S : Finset (ℕ × ℕ)` is a **NE-chain** if every two distinct points `(r₁, c₁)` and
`(r₂, c₂)` in `S` have both row and column ordered in the same direction (moving North-East). -/
def IsNEChain (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ ⦃p q : ℕ × ℕ⦄, p ∈ S → q ∈ S → p ≠ q →
    (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)

/-- A subset `S : Finset (ℕ × ℕ)` is a **SE-chain** if every two distinct points `(r₁, c₁)` and
`(r₂, c₂)` in `S` have row and column ordered oppositely (moving South-East). -/
def IsSEChain (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ ⦃p q : ℕ × ℕ⦄, p ∈ S → q ∈ S → p ≠ q →
    (q.1 < p.1 ∧ p.2 < q.2) ∨ (p.1 < q.1 ∧ q.2 < p.2)

theorem isNEChain_def (S : Finset (ℕ × ℕ)) :
    IsNEChain S ↔ ∀ ⦃p q : ℕ × ℕ⦄, p ∈ S → q ∈ S → p ≠ q →
      (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2) := Iff.rfl

theorem isSEChain_def (S : Finset (ℕ × ℕ)) :
    IsSEChain S ↔ ∀ ⦃p q : ℕ × ℕ⦄, p ∈ S → q ∈ S → p ≠ q →
      (q.1 < p.1 ∧ p.2 < q.2) ∨ (p.1 < q.1 ∧ q.2 < p.2) := Iff.rfl

theorem isNEChain_empty : IsNEChain ∅ := fun _ _ h ↦ by simp at h

theorem isSEChain_empty : IsSEChain ∅ := fun _ _ h ↦ by simp at h

theorem isNEChain_singleton (p : ℕ × ℕ) : IsNEChain {p} := fun a b ha hb hne ↦ by
  simp only [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hne

theorem isSEChain_singleton (p : ℕ × ℕ) : IsSEChain {p} := fun a b ha hb hne ↦ by
  simp only [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hne

theorem IsNEChain.subset {S T : Finset (ℕ × ℕ)} (hT : IsNEChain T) (hST : S ⊆ T) :
    IsNEChain S := fun _ _ hp hq hne ↦ hT (hST hp) (hST hq) hne

theorem IsSEChain.subset {S T : Finset (ℕ × ℕ)} (hT : IsSEChain T) (hST : S ⊆ T) :
    IsSEChain S := fun _ _ hp hq hne ↦ hT (hST hp) (hST hq) hne

/-- Predicate that `U` is a union of `k` NE-chains inside `subrectCrosses X r c`. -/
def IsNEUnion (X : Finset (ℕ × ℕ)) (r c k : ℕ) (U : Finset (ℕ × ℕ)) : Prop :=
  U ⊆ subrectCrosses X r c ∧
    ∃ C : Fin k → Finset (ℕ × ℕ), (∀ t, IsNEChain (C t)) ∧ U = Finset.univ.biUnion C

/-- Predicate that `U` is a union of `k` SE-chains inside `subrectCrosses X r c`. -/
def IsSEUnion (X : Finset (ℕ × ℕ)) (r c k : ℕ) (U : Finset (ℕ × ℕ)) : Prop :=
  U ⊆ subrectCrosses X r c ∧
    ∃ C : Fin k → Finset (ℕ × ℕ), (∀ t, IsSEChain (C t)) ∧ U = Finset.univ.biUnion C

theorem isNEUnion_def (X : Finset (ℕ × ℕ)) (r c k : ℕ) (U : Finset (ℕ × ℕ)) :
    IsNEUnion X r c k U ↔
      U ⊆ subrectCrosses X r c ∧
        ∃ C : Fin k → Finset (ℕ × ℕ), (∀ t, IsNEChain (C t)) ∧ U = Finset.univ.biUnion C :=
  Iff.rfl

theorem isSEUnion_def (X : Finset (ℕ × ℕ)) (r c k : ℕ) (U : Finset (ℕ × ℕ)) :
    IsSEUnion X r c k U ↔
      U ⊆ subrectCrosses X r c ∧
        ∃ C : Fin k → Finset (ℕ × ℕ), (∀ t, IsSEChain (C t)) ∧ U = Finset.univ.biUnion C :=
  Iff.rfl

theorem isNEUnion_empty (X : Finset (ℕ × ℕ)) (r c k : ℕ) : IsNEUnion X r c k ∅ :=
  ⟨Finset.empty_subset _, fun _ ↦ ∅, fun _ ↦ isNEChain_empty, by ext; simp⟩

theorem isSEUnion_empty (X : Finset (ℕ × ℕ)) (r c k : ℕ) : IsSEUnion X r c k ∅ :=
  ⟨Finset.empty_subset _, fun _ ↦ ∅, fun _ ↦ isSEChain_empty, by ext; simp⟩

/-- Maximum cardinality of a union of `k` NE-chains inside `subrectCrosses X r c`. -/
noncomputable def maxNEUnion (X : Finset (ℕ × ℕ)) (r c k : ℕ) : ℕ := by
  classical
  exact ((subrectCrosses X r c).powerset.filter (IsNEUnion X r c k)).sup Finset.card

/-- Maximum cardinality of a union of `k` SE-chains inside `subrectCrosses X r c`. -/
noncomputable def maxSEUnion (X : Finset (ℕ × ℕ)) (r c k : ℕ) : ℕ := by
  classical
  exact ((subrectCrosses X r c).powerset.filter (IsSEUnion X r c k)).sup Finset.card

theorem maxNEUnion_def (X : Finset (ℕ × ℕ)) (r c k : ℕ) :
    maxNEUnion X r c k =
      (by classical
          exact ((subrectCrosses X r c).powerset.filter (IsNEUnion X r c k)).sup Finset.card) :=
  rfl

theorem maxSEUnion_def (X : Finset (ℕ × ℕ)) (r c k : ℕ) :
    maxSEUnion X r c k =
      (by classical
          exact ((subrectCrosses X r c).powerset.filter (IsSEUnion X r c k)).sup Finset.card) :=
  rfl

theorem IsNEUnion.card_le_maxNEUnion {X : Finset (ℕ × ℕ)} {r c k : ℕ} {U : Finset (ℕ × ℕ)}
    (hU : IsNEUnion X r c k U) : U.card ≤ maxNEUnion X r c k := by
  classical
  rw [maxNEUnion_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU.1, hU⟩)

theorem IsSEUnion.card_le_maxSEUnion {X : Finset (ℕ × ℕ)} {r c k : ℕ} {U : Finset (ℕ × ℕ)}
    (hU : IsSEUnion X r c k U) : U.card ≤ maxSEUnion X r c k := by
  classical
  rw [maxSEUnion_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU.1, hU⟩)

theorem exists_isNEUnion_card_eq_maxNEUnion (X : Finset (ℕ × ℕ)) (r c k : ℕ) :
    ∃ U : Finset (ℕ × ℕ), IsNEUnion X r c k U ∧ U.card = maxNEUnion X r c k := by
  classical
  let s := (subrectCrosses X r c).powerset.filter (IsNEUnion X r c k)
  have hne : s.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isNEUnion_empty X r c k⟩⟩
  obtain ⟨U, hUs, hUmax⟩ := Finset.exists_mem_eq_sup s hne Finset.card
  refine ⟨U, (Finset.mem_filter.mp hUs).2, ?_⟩
  rw [maxNEUnion_def]
  exact hUmax.symm

theorem exists_isSEUnion_card_eq_maxSEUnion (X : Finset (ℕ × ℕ)) (r c k : ℕ) :
    ∃ U : Finset (ℕ × ℕ), IsSEUnion X r c k U ∧ U.card = maxSEUnion X r c k := by
  classical
  let s := (subrectCrosses X r c).powerset.filter (IsSEUnion X r c k)
  have hne : s.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isSEUnion_empty X r c k⟩⟩
  obtain ⟨U, hUs, hUmax⟩ := Finset.exists_mem_eq_sup s hne Finset.card
  refine ⟨U, (Finset.mem_filter.mp hUs).2, ?_⟩
  rw [maxSEUnion_def]
  exact hUmax.symm

@[simp]
theorem maxNEUnion_zero (X : Finset (ℕ × ℕ)) (r c : ℕ) : maxNEUnion X r c 0 = 0 := by
  obtain ⟨U, ⟨_, C, _, hU⟩, hcard⟩ := exists_isNEUnion_card_eq_maxNEUnion X r c 0
  have : U = ∅ := by rw [hU]; ext x; simp
  rw [← hcard, this, Finset.card_empty]

@[simp]
theorem maxSEUnion_zero (X : Finset (ℕ × ℕ)) (r c : ℕ) : maxSEUnion X r c 0 = 0 := by
  obtain ⟨U, ⟨_, C, _, hU⟩, hcard⟩ := exists_isSEUnion_card_eq_maxSEUnion X r c 0
  have : U = ∅ := by rw [hU]; ext x; simp
  rw [← hcard, this, Finset.card_empty]

theorem maxNEUnion_le_card (X : Finset (ℕ × ℕ)) (r c k : ℕ) :
    maxNEUnion X r c k ≤ (subrectCrosses X r c).card := by
  obtain ⟨U, hU, hcard⟩ := exists_isNEUnion_card_eq_maxNEUnion X r c k
  exact hcard ▸ Finset.card_le_card hU.1

theorem maxSEUnion_le_card (X : Finset (ℕ × ℕ)) (r c k : ℕ) :
    maxSEUnion X r c k ≤ (subrectCrosses X r c).card := by
  obtain ⟨U, hU, hcard⟩ := exists_isSEUnion_card_eq_maxSEUnion X r c k
  exact hcard ▸ Finset.card_le_card hU.1

theorem maxNEUnion_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (X : Finset (ℕ × ℕ)) (r c : ℕ) :
    maxNEUnion X r c k₁ ≤ maxNEUnion X r c k₂ := by
  obtain ⟨U, ⟨hsub, C, hC, rfl⟩, hcard⟩ := exists_isNEUnion_card_eq_maxNEUnion X r c k₁
  rw [← hcard]
  let C' : Fin k₂ → Finset (ℕ × ℕ) := fun t ↦ if ht : t.val < k₁ then C ⟨t.val, ht⟩ else ∅
  refine IsNEUnion.card_le_maxNEUnion ⟨hsub, C', fun t ↦ ?_, ?_⟩
  · dsimp only [C']; split_ifs with ht
    · exact hC ⟨t.val, ht⟩
    · exact isNEChain_empty
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨⟨t.val, t.isLt.trans_le hk⟩, ?_⟩
      have hCt : C' ⟨t.val, t.isLt.trans_le hk⟩ = C t := by simp [C', t.isLt]
      rwa [hCt]
    · rintro ⟨t, ht⟩
      by_cases hlt : t.val < k₁
      · have hCt : C' t = C ⟨t.val, hlt⟩ := by simp [C', hlt]
        rw [hCt] at ht
        exact ⟨⟨t.val, hlt⟩, ht⟩
      · have hCt : C' t = ∅ := by simp [C', hlt]
        rw [hCt] at ht
        simp at ht

theorem maxSEUnion_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (X : Finset (ℕ × ℕ)) (r c : ℕ) :
    maxSEUnion X r c k₁ ≤ maxSEUnion X r c k₂ := by
  obtain ⟨U, ⟨hsub, C, hC, rfl⟩, hcard⟩ := exists_isSEUnion_card_eq_maxSEUnion X r c k₁
  rw [← hcard]
  let C' : Fin k₂ → Finset (ℕ × ℕ) := fun t ↦ if ht : t.val < k₁ then C ⟨t.val, ht⟩ else ∅
  refine IsSEUnion.card_le_maxSEUnion ⟨hsub, C', fun t ↦ ?_, ?_⟩
  · dsimp only [C']; split_ifs with ht
    · exact hC ⟨t.val, ht⟩
    · exact isSEChain_empty
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨⟨t.val, t.isLt.trans_le hk⟩, ?_⟩
      have hCt : C' ⟨t.val, t.isLt.trans_le hk⟩ = C t := by simp [C', t.isLt]
      rwa [hCt]
    · rintro ⟨t, ht⟩
      by_cases hlt : t.val < k₁
      · have hCt : C' t = C ⟨t.val, hlt⟩ := by simp [C', hlt]
        rw [hCt] at ht
        exact ⟨⟨t.val, hlt⟩, ht⟩
      · have hCt : C' t = ∅ := by simp [C', hlt]
        rw [hCt] at ht
        simp at ht

private noncomputable def subrectEquiv {X : Finset (ℕ × ℕ)}
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q) (r c : ℕ) :
    Fin (subrectCrossWord X r c).length ≃ subrectCrosses X r c := by
  let L := subrectCrossList X r c
  have hlen : L.length = (subrectCrossWord X r c).length := length_subrectCrossList X r c
  have hpw := pairwise_snd_lt_subrectCrossList hcol r c
  have hinj : Function.Injective (fun i : Fin L.length ↦ L[i]) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := (List.pairwise_iff_getElem.mp hpw) i.val j.val i.isLt j.isLt hlt
      simp only [Fin.getElem_fin] at hij; rw [hij] at this; exact absurd this (lt_irrefl _)
    · rfl
    · have := (List.pairwise_iff_getElem.mp hpw) j.val i.val j.isLt i.isLt hgt
      simp only [Fin.getElem_fin] at hij; rw [hij] at this; exact absurd this (lt_irrefl _)
  refine (Fin.castOrderIso hlen.symm).toEquiv.trans (Equiv.ofBijective
    (fun i : Fin L.length ↦ ⟨L[i], mem_subrectCrossList_iff.mp (List.getElem_mem i.isLt)⟩)
    ⟨fun i j h ↦ hinj (congrArg Subtype.val h), fun ⟨p, hp⟩ ↦ ?_⟩)
  obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp (mem_subrectCrossList_iff.mpr hp)
  exact ⟨⟨k, hk⟩, Subtype.ext hpk⟩

private theorem subrectEquiv_fst {X : Finset (ℕ × ℕ)}
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q) (r c : ℕ)
    (i : Fin (subrectCrossWord X r c).length) :
    (subrectEquiv hcol r c i).1.1 = (subrectCrossWord X r c)[i] := by
  have hmap := map_fst_subrectCrossList X r c
  have hlen : i.val < ((subrectCrossList X r c).map Prod.fst).length := by
    rw [hmap]; exact i.isLt
  calc (subrectEquiv hcol r c i).1.1
      = ((subrectCrossList X r c).map Prod.fst)[i.val]'hlen := by
        simp [subrectEquiv, List.getElem_map]
    _ = (subrectCrossWord X r c)[i] := by
        simp [hmap]

private theorem subrectEquiv_snd_lt_iff {X : Finset (ℕ × ℕ)}
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q) (r c : ℕ)
    (i j : Fin (subrectCrossWord X r c).length) :
    i < j ↔ (subrectEquiv hcol r c i).1.2 < (subrectEquiv hcol r c j).1.2 := by
  have hpw := pairwise_snd_lt_subrectCrossList hcol r c
  have hlt_map : ∀ {a b : Fin (subrectCrossWord X r c).length},
      a < b → (subrectEquiv hcol r c a).1.2 < (subrectEquiv hcol r c b).1.2 := fun {a b} hab ↦ by
    exact (List.pairwise_iff_getElem.mp hpw) a.val b.val
      (a.isLt.trans_eq (length_subrectCrossList X r c).symm)
      (b.isLt.trans_eq (length_subrectCrossList X r c).symm) hab
  constructor
  · exact hlt_map
  · intro h
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt
    · exact absurd h (lt_irrefl _)
    · exact absurd (h.trans (hlt_map hgt)) (lt_irrefl _)

/-- Under column-uniqueness of `X`, the maximum cardinality of a union of `k` NE-chains in
`subrectCrosses X r c` equals `List.maxIncUnion k (subrectCrossWord X r c)`. -/
theorem maxNEUnion_eq_maxIncUnion {X : Finset (ℕ × ℕ)}
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q) (r c k : ℕ) :
    maxNEUnion X r c k = List.maxIncUnion k (subrectCrossWord X r c) := by
  let e := subrectEquiv hcol r c
  have hchain : ∀ S : Finset (Fin (subrectCrossWord X r c).length),
      List.IsIncPosChain (subrectCrossWord X r c) S ↔
        IsNEChain (S.image fun i ↦ (e i).1) := by
    intro S
    constructor
    · intro hS p q hp hq hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      have hij : i ≠ j := fun h ↦ hne (congrArg (fun x ↦ (e x).1) h)
      rcases lt_trichotomy i j with hlt | heq | hlt
      · exact Or.inl ⟨by rw [subrectEquiv_fst, subrectEquiv_fst]; exact hS hi hj hlt,
          (subrectEquiv_snd_lt_iff hcol r c i j).mp hlt⟩
      · exact absurd heq hij
      · exact Or.inr ⟨by rw [subrectEquiv_fst, subrectEquiv_fst]; exact hS hj hi hlt,
          (subrectEquiv_snd_lt_iff hcol r c j i).mp hlt⟩
    · intro hS i j hi hj hij
      have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij.ne (e.injective (Subtype.ext h))
      rcases hS (Finset.mem_image_of_mem _ hi) (Finset.mem_image_of_mem _ hj) hne with
        ⟨h1, _⟩ | ⟨_, h2⟩
      · rwa [← subrectEquiv_fst hcol r c i, ← subrectEquiv_fst hcol r c j]
      · exact absurd ((subrectEquiv_snd_lt_iff hcol r c i j).mp hij) (not_lt.mpr h2.le)
  refine le_antisymm ?_ ?_
  · obtain ⟨U, ⟨hsub, C, hC, hU⟩, hcard⟩ := exists_isNEUnion_card_eq_maxNEUnion X r c k
    let D : Fin k → Finset (Fin (subrectCrossWord X r c).length) := fun t ↦
      Finset.univ.filter fun i ↦ (e i).1 ∈ C t
    have hD : ∀ t, List.IsIncPosChain (subrectCrossWord X r c) (D t) := fun t ↦ by
      rw [hchain (D t)]
      exact (hC t).subset (fun p hp ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        simpa [D] using hi)
    let V := Finset.univ.biUnion D
    have hV : List.IsIncUnion k (subrectCrossWord X r c) V := ⟨D, hD, rfl⟩
    have hcard_eq : V.card = U.card := by
      refine Finset.card_nbij (fun i ↦ (e i).1) (fun i hi ↦ ?_)
        (fun i₁ _ i₂ _ h ↦ e.injective (Subtype.ext h)) (fun p hp ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_filter, V, D] at hi
        obtain ⟨t, ht⟩ := hi
        exact hU ▸ Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩
      · have hp' : p ∈ subrectCrosses X r c := hsub hp
        refine ⟨e.symm ⟨p, hp'⟩, ?_, by simp⟩
        simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_filter, V, D, Equiv.apply_symm_apply]
        rw [hU, Finset.mem_coe, Finset.mem_biUnion] at hp
        obtain ⟨t, _, ht⟩ := hp
        exact ⟨t, ht⟩
    rw [← hcard, ← hcard_eq]
    exact hV.card_le_maxIncUnion
  · obtain ⟨U, ⟨C, hC, hU⟩, hcard⟩ :=
      List.exists_isIncUnion_card_eq_maxIncUnion k (subrectCrossWord X r c)
    let D : Fin k → Finset (ℕ × ℕ) := fun t ↦ (C t).image fun i ↦ (e i).1
    let V := Finset.univ.biUnion D
    have hsub : V ⊆ subrectCrosses X r c := fun p hp ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, V, D] at hp
      obtain ⟨_, i, _, rfl⟩ := hp
      exact (e i).2
    have hD : ∀ t, IsNEChain (D t) := fun t ↦ (hchain (C t)).mp (hC t)
    have hV : IsNEUnion X r c k V := ⟨hsub, D, hD, rfl⟩
    have hcard_eq : V.card = U.card := by
      rw [hU]
      symm
      refine Finset.card_nbij (fun i ↦ (e i).1) (fun i hi ↦ ?_)
        (fun i₁ _ i₂ _ h ↦ e.injective (Subtype.ext h)) (fun p hp ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, V, D] at hi ⊢
        obtain ⟨t, ht⟩ := hi
        exact ⟨t, i, ht, rfl⟩
      · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, V, D] at hp
        obtain ⟨t, i, hi, rfl⟩ := hp
        exact ⟨i, Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hi⟩, rfl⟩
    rw [← hcard, ← hcard_eq]
    exact hV.card_le_maxNEUnion

/-- Under column-uniqueness of `X`, the maximum cardinality of a union of `k` SE-chains in
`subrectCrosses X r c` equals `List.maxDecUnion k (subrectCrossWord X r c)`. -/
theorem maxSEUnion_eq_maxDecUnion {X : Finset (ℕ × ℕ)}
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q) (r c k : ℕ) :
    maxSEUnion X r c k = List.maxDecUnion k (subrectCrossWord X r c) := by
  let e := subrectEquiv hcol r c
  have hchain : ∀ S : Finset (Fin (subrectCrossWord X r c).length),
      List.IsDecPosChain (subrectCrossWord X r c) S ↔
        IsSEChain (S.image fun i ↦ (e i).1) := by
    intro S
    constructor
    · intro hS p q hp hq hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      have hij : i ≠ j := fun h ↦ hne (congrArg (fun x ↦ (e x).1) h)
      rcases lt_trichotomy i j with hlt | heq | hlt
      · exact Or.inl ⟨by rw [subrectEquiv_fst, subrectEquiv_fst]; exact hS hi hj hlt,
          (subrectEquiv_snd_lt_iff hcol r c i j).mp hlt⟩
      · exact absurd heq hij
      · exact Or.inr ⟨by rw [subrectEquiv_fst, subrectEquiv_fst]; exact hS hj hi hlt,
          (subrectEquiv_snd_lt_iff hcol r c j i).mp hlt⟩
    · intro hS i j hi hj hij
      have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij.ne (e.injective (Subtype.ext h))
      rcases hS (Finset.mem_image_of_mem _ hi) (Finset.mem_image_of_mem _ hj) hne with
        ⟨h1, _⟩ | ⟨_, h2⟩
      · rwa [← subrectEquiv_fst hcol r c i, ← subrectEquiv_fst hcol r c j]
      · exact absurd ((subrectEquiv_snd_lt_iff hcol r c i j).mp hij) (not_lt.mpr h2.le)
  refine le_antisymm ?_ ?_
  · obtain ⟨U, ⟨hsub, C, hC, hU⟩, hcard⟩ := exists_isSEUnion_card_eq_maxSEUnion X r c k
    let D : Fin k → Finset (Fin (subrectCrossWord X r c).length) := fun t ↦
      Finset.univ.filter fun i ↦ (e i).1 ∈ C t
    have hD : ∀ t, List.IsDecPosChain (subrectCrossWord X r c) (D t) := fun t ↦ by
      rw [hchain (D t)]
      exact (hC t).subset (fun p hp ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        simpa [D] using hi)
    let V := Finset.univ.biUnion D
    have hV : List.IsDecUnion k (subrectCrossWord X r c) V := ⟨D, hD, rfl⟩
    have hcard_eq : V.card = U.card := by
      refine Finset.card_nbij (fun i ↦ (e i).1) (fun i hi ↦ ?_)
        (fun i₁ _ i₂ _ h ↦ e.injective (Subtype.ext h)) (fun p hp ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_filter, V, D] at hi
        obtain ⟨t, ht⟩ := hi
        exact hU ▸ Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩
      · have hp' : p ∈ subrectCrosses X r c := hsub hp
        refine ⟨e.symm ⟨p, hp'⟩, ?_, by simp⟩
        simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_filter, V, D, Equiv.apply_symm_apply]
        rw [hU, Finset.mem_coe, Finset.mem_biUnion] at hp
        obtain ⟨t, _, ht⟩ := hp
        exact ⟨t, ht⟩
    rw [← hcard, ← hcard_eq]
    exact hV.card_le_maxDecUnion
  · obtain ⟨U, ⟨C, hC, hU⟩, hcard⟩ :=
      List.exists_isDecUnion_card_eq_maxDecUnion k (subrectCrossWord X r c)
    let D : Fin k → Finset (ℕ × ℕ) := fun t ↦ (C t).image fun i ↦ (e i).1
    let V := Finset.univ.biUnion D
    have hsub : V ⊆ subrectCrosses X r c := fun p hp ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, V, D] at hp
      obtain ⟨_, i, _, rfl⟩ := hp
      exact (e i).2
    have hD : ∀ t, IsSEChain (D t) := fun t ↦ (hchain (C t)).mp (hC t)
    have hV : IsSEUnion X r c k V := ⟨hsub, D, hD, rfl⟩
    have hcard_eq : V.card = U.card := by
      rw [hU]
      symm
      refine Finset.card_nbij (fun i ↦ (e i).1) (fun i hi ↦ ?_)
        (fun i₁ _ i₂ _ h ↦ e.injective (Subtype.ext h)) (fun p hp ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, V, D] at hi ⊢
        obtain ⟨t, ht⟩ := hi
        exact ⟨t, i, ht, rfl⟩
      · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, V, D] at hp
        obtain ⟨t, i, hi, rfl⟩ := hp
        exact ⟨i, Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hi⟩, rfl⟩
    rw [← hcard, ← hcard_eq]
    exact hV.card_le_maxSEUnion

/-! ### Theorem 2: Sub-Rectangle RSK Shape Identity -/

section RSKShape

private theorem rowLen_tableauShape {α : Type*} [Preorder α] {rows : List (List α)}
    (hrows : rows.IsTableauRows) (i : ℕ) :
    (List.tableauShape rows hrows).rowLen i = (rows.getD i []).length := by
  rw [← getD_rowLens, List.rowLens_tableauShape]
  by_cases hi : i < rows.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hi),
      List.getD_eq_default _ _ (Nat.le_of_not_lt hi), List.length_nil]

private theorem rowLen_sup (μ ν : YoungDiagram) (i : ℕ) :
    (μ ⊔ ν).rowLen i = max (μ.rowLen i) (ν.rowLen i) :=
  eq_of_forall_lt_iff fun j ↦ by
    simp only [← mem_iff_lt_rowLen, mem_sup, lt_sup_iff]

private theorem tableauShape_nil_eq_bot {α : Type*} [Preorder α] :
    List.tableauShape ([] : List (List α)) List.isTableauRows_nil = ⊥ := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_tableauShape]
  simp

private theorem rowLen_tableauShape_appendToRow {α : Type*} [Preorder α] {r : α} {s : ℕ}
    {T : List (List α)} (hs : s ≤ T.length)
    (hTa : (TauCeti.appendToRow r s T).IsTableauRows) (i : ℕ) :
    (List.tableauShape (TauCeti.appendToRow r s T) hTa).rowLen i =
      (T.getD i []).length + if i = s then 1 else 0 := by
  rw [rowLen_tableauShape, TauCeti.getD_appendToRow r hs i]
  by_cases h : i = s
  · subst h; simp
  · simp [h]

private theorem isAddable_tableauShape_appendToRow {α : Type*} [Preorder α] {r : α} {s : ℕ}
    {T : List (List α)} (hT : T.IsTableauRows) (hs : s ≤ T.length)
    (hTa : (TauCeti.appendToRow r s T).IsTableauRows) :
    (List.tableauShape T hT).IsAddable (s, (List.tableauShape T hT).rowLen s) := by
  refine isAddable_iff_rowLen.mpr ⟨rfl, fun i hi ↦ ?_⟩
  have hle := hTa.length_getD_succ_le i
  rw [TauCeti.getD_appendToRow r hs (i + 1), TauCeti.getD_appendToRow r hs i] at hle
  simp only [← hi, ↓reduceIte, show i ≠ s by omega, List.length_append,
    List.length_singleton] at hle
  rw [rowLen_tableauShape, rowLen_tableauShape]
  omega

private theorem tableauShape_appendToRow_eq_addCell {α : Type*} [Preorder α] {r : α} {s : ℕ}
    {T : List (List α)} (hT : T.IsTableauRows) (hs : s ≤ T.length)
    (hTa : (TauCeti.appendToRow r s T).IsTableauRows) :
    List.tableauShape (TauCeti.appendToRow r s T) hTa =
      (List.tableauShape T hT).addCell (s, (List.tableauShape T hT).rowLen s) := by
  have hadd := isAddable_tableauShape_appendToRow hT hs hTa
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [hadd.rowLen_addCell, rowLen_tableauShape_appendToRow hs hTa i]
  rcases eq_or_ne i s with rfl | h1
  · simp [rowLen_tableauShape]
  · simp [h1, Ne.symm h1, rowLen_tableauShape]

private theorem isAddable_tableauShape_rowInsert {α : Type*} [LinearOrder α] {x : α}
    {T : List (List α)} (hT : T.IsTableauRows) :
    (List.tableauShape T hT).IsAddable
      (TauCeti.rowInsertIndex x T,
        (List.tableauShape T hT).rowLen (TauCeti.rowInsertIndex x T)) := by
  refine isAddable_iff_rowLen.mpr ⟨rfl, fun i hi ↦ ?_⟩
  have hle := (hT.rowInsert x).length_getD_succ_le i
  simp only [TauCeti.length_getD_rowInsert, ← hi, ↓reduceIte,
    show i ≠ TauCeti.rowInsertIndex x T by omega] at hle
  rw [rowLen_tableauShape, rowLen_tableauShape]
  omega

private theorem tableauShape_rowInsert_eq_addCell {α : Type*} [LinearOrder α] {x : α}
    {T : List (List α)} (hT : T.IsTableauRows) :
    List.tableauShape (TauCeti.rowInsert x T) (hT.rowInsert x) =
      (List.tableauShape T hT).addCell
        (TauCeti.rowInsertIndex x T,
          (List.tableauShape T hT).rowLen (TauCeti.rowInsertIndex x T)) := by
  have hadd := isAddable_tableauShape_rowInsert (x := x) hT
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [hadd.rowLen_addCell, rowLen_tableauShape, TauCeti.length_getD_rowInsert]
  rcases eq_or_ne i (TauCeti.rowInsertIndex x T) with rfl | h1
  · simp [rowLen_tableauShape]
  · simp [h1, Ne.symm h1, rowLen_tableauShape]

private theorem mem_headD_flatten {α : Type*} {rows : List (List α)} {z : α}
    (hz : z ∈ rows.headD []) : z ∈ rows.flatten := by
  cases rows with
  | nil => simp at hz
  | cons row rows => exact List.mem_flatten.mpr ⟨row, List.mem_cons_self, hz⟩

private theorem robinsonSchensted_fst_insert_gt {r : ℕ} {u v : List ℕ}
    (hu : ∀ z ∈ u, z < r) (hv : ∀ z ∈ v, z < r) :
    ∃ s ≤ (TauCeti.robinsonSchensted (u ++ v)).1.length,
      (TauCeti.robinsonSchensted (u ++ [r] ++ v)).1 =
        TauCeti.appendToRow r s (TauCeti.robinsonSchensted (u ++ v)).1 := by
  induction v using List.reverseRecOn with
  | nil =>
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [List.append_nil, List.append_nil, TauCeti.robinsonSchensted_append_singleton]
    refine TauCeti.rowInsert_of_forall_le fun z hz ↦ ?_
    exact (hu z ((TauCeti.flatten_robinsonSchensted_fst_perm u).subset
      (mem_headD_flatten hz))).le
  | append_singleton v x ih =>
    have hv' : ∀ z ∈ v, z < r := fun z hz ↦ hv z (List.mem_append_left [x] hz)
    have hx : x < r := hv x (by simp)
    obtain ⟨s, hs, heq⟩ := ih hv'
    rw [← List.append_assoc u v [x], ← List.append_assoc (u ++ [r]) v [x],
      TauCeti.robinsonSchensted_append_singleton, TauCeti.robinsonSchensted_append_singleton]
    dsimp only
    rw [heq]
    refine ⟨if TauCeti.rowInsertIndex x (TauCeti.robinsonSchensted (u ++ v)).1 = s
      then s + 1 else s, TauCeti.le_length_rowInsert x hs, ?_⟩
    refine TauCeti.rowInsert_appendToRow hx (fun z hz ↦ ?_)
    have hzm := (TauCeti.flatten_robinsonSchensted_fst_perm (u ++ v)).subset hz
    rcases List.mem_append.mp hzm with hz | hz
    · exact hu z hz
    · exact hv' z hz

private theorem robinsonSchensted_fst_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (w : List α) :
    (TauCeti.robinsonSchensted (w.map f)).1 =
      (TauCeti.robinsonSchensted w).1.map (List.map f) := by
  have hbump : ∀ (x : α) (row : List α),
      TauCeti.rowBump (f x) (row.map f) =
        ((TauCeti.rowBump x row).1.map f, (TauCeti.rowBump x row).2.map f) := by
    intro x row
    induction row with
    | nil => simp
    | cons y row ih =>
      by_cases hxy : x < y
      · simp [hxy, hf hxy]
      · simp [TauCeti.rowBump_cons, hxy,
          show ¬ f x < f y from fun h ↦ hxy (hf.lt_iff_lt.mp h), ih]
  have hins : ∀ (x : α) (rows : List (List α)),
      TauCeti.rowInsert (f x) (rows.map (List.map f)) =
        (TauCeti.rowInsert x rows).map (List.map f) := by
    intro x rows
    induction rows generalizing x with
    | nil => simp
    | cons row rows ih =>
      rw [List.map_cons]
      cases hb : (TauCeti.rowBump x row).2 with
      | none =>
        have hb' : (TauCeti.rowBump (f x) (row.map f)).2 = none := by rw [hbump, hb]; rfl
        rw [TauCeti.rowInsert_cons_of_eq_none _ hb, TauCeti.rowInsert_cons_of_eq_none _ hb',
          hbump]
        simp
      | some y =>
        have hb' : (TauCeti.rowBump (f x) (row.map f)).2 = some (f y) := by rw [hbump, hb]; rfl
        rw [TauCeti.rowInsert_cons_of_eq_some _ hb, TauCeti.rowInsert_cons_of_eq_some _ hb',
          hbump, ih]
        simp
  induction w using List.reverseRecOn with
  | nil => simp [TauCeti.robinsonSchensted_nil]
  | append_singleton w x ih =>
    rw [List.map_append, List.map_singleton, TauCeti.robinsonSchensted_append_singleton,
      TauCeti.robinsonSchensted_append_singleton]
    dsimp only
    rw [ih, hins]

private theorem tableauShape_map_eq {α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    {rows : List (List α)} (hrows : rows.IsTableauRows)
    (hrows' : (rows.map (List.map f)).IsTableauRows) :
    List.tableauShape (rows.map (List.map f)) hrows' = List.tableauShape rows hrows := by
  refine equivListRowLens.injective (Subtype.ext ?_)
  change (List.tableauShape (rows.map (List.map f)) hrows').rowLens =
    (List.tableauShape rows hrows).rowLens
  simp [List.rowLens_tableauShape, List.map_map, Function.comp_def]

private theorem tableauShape_robinsonSchensted_congr {u v : List ℕ} (h : u = v) :
    List.tableauShape (TauCeti.robinsonSchensted u).1
      (TauCeti.isTableauRows_robinsonSchensted_fst u) =
        List.tableauShape (TauCeti.robinsonSchensted v).1
          (TauCeti.isTableauRows_robinsonSchensted_fst v) := by
  subst h; rfl

private theorem forwardCell_self_true (ρ : YoungDiagram) :
    forwardCell true ρ ρ ρ = ρ.addCell (0, ρ.rowLen 0) := by
  change (if ρ.cells = ρ.cells ∧ ρ.cells = ρ.cells then
    if true then ρ.addCell (0, ρ.rowLen 0) else ρ else _) = _
  simp

private theorem forwardCell_eq_right_of_eq_left {ρ μ ν : YoungDiagram} (h : ρ = μ) :
    forwardCell false ρ μ ν = ν := by
  subst h
  change (if ρ.cells = ρ.cells ∧ ρ.cells = ν.cells then
    if false then ρ.addCell (0, ρ.rowLen 0) else ρ
    else if ρ.cells = ρ.cells then ν else _) = _
  by_cases hν : ρ.cells = ν.cells
  · simp [YoungDiagram.ext hν]
  · simp [hν]

private theorem forwardCell_eq_left_of_eq_right {ρ μ ν : YoungDiagram} (h : ρ = ν) :
    forwardCell false ρ μ ν = μ := by
  rw [forwardCell_symm]
  exact forwardCell_eq_right_of_eq_left h

private theorem forwardCell_eq_sup {ρ μ ν : YoungDiagram}
    (hrm : ρ.cells ≠ μ.cells) (hrn : ρ.cells ≠ ν.cells) (hmn : μ.cells ≠ ν.cells) :
    forwardCell false ρ μ ν = μ ⊔ ν := by
  change (if ρ.cells = μ.cells ∧ ρ.cells = ν.cells then _
    else if ρ.cells = μ.cells then ν
    else if ρ.cells = ν.cells then μ
    else if μ.cells ≠ ν.cells then μ ⊔ ν else _) = _
  simp [hrm, hrn, hmn]

private theorem forwardCell_eq_add_succ {ρ μ : YoungDiagram} (hrm : ρ.cells ≠ μ.cells) :
    forwardCell false ρ μ μ =
      μ.addCell ((μ.cells \ ρ.cells).sum Prod.fst + 1,
        μ.rowLen ((μ.cells \ ρ.cells).sum Prod.fst + 1)) := by
  change (if ρ.cells = μ.cells ∧ ρ.cells = μ.cells then _
    else if ρ.cells = μ.cells then μ
    else if ρ.cells = μ.cells then μ
    else if μ.cells ≠ μ.cells then μ ⊔ μ
    else μ.addCell ((μ.cells \ ρ.cells).sum Prod.fst + 1,
      μ.rowLen ((μ.cells \ ρ.cells).sum Prod.fst + 1))) = _
  simp [hrm]

/-- **Theorem 2 (Sub-rectangle RSK shape identity, general injective form)**: for any row- and
column-unique cross set `X : Finset (ℕ × ℕ)`, the growth-diagram corner label `forwardCorner X r c`
equals the shape of the Robinson--Schensted insertion tableau of `subrectCrossWord X r c`. -/
theorem forwardCorner_eq_tableauShape_of_inj (X : Finset (ℕ × ℕ))
    (hrow : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.1 = q.1 → p = q)
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q)
    (r c : ℕ) :
    forwardCorner X r c =
      List.tableauShape (TauCeti.robinsonSchensted (subrectCrossWord X r c)).1
        (TauCeti.isTableauRows_robinsonSchensted_fst _) := by
  suffices h : ∀ n r c, r + c = n →
      forwardCorner X r c =
        List.tableauShape (TauCeti.robinsonSchensted (subrectCrossWord X r c)).1
          (TauCeti.isTableauRows_robinsonSchensted_fst _) from
    h (r + c) r c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r c hrc
    cases r with
    | zero =>
      rw [forwardCorner_zero_left]
      simp only [subrectCrossWord_zero_left, TauCeti.robinsonSchensted_nil]
      exact tableauShape_nil_eq_bot.symm
    | succ r =>
      cases c with
      | zero =>
        rw [forwardCorner_zero_right]
        simp only [subrectCrossWord_zero_right, TauCeti.robinsonSchensted_nil]
        exact tableauShape_nil_eq_bot.symm
      | succ c =>
        have ih00 := ih (r + c) (by omega) r c rfl
        have ih01 := ih (r + (c + 1)) (by omega) r (c + 1) rfl
        have ih10 := ih ((r + 1) + c) (by omega) (r + 1) c rfl
        rw [forwardCorner_succ_succ, ih00, ih01, ih10]
        set w00 := subrectCrossWord X r c
        set w01 := subrectCrossWord X r (c + 1)
        set w10 := subrectCrossWord X (r + 1) c
        set w11 := subrectCrossWord X (r + 1) (c + 1)
        set T00 := (TauCeti.robinsonSchensted w00).1
        set hT00 := TauCeti.isTableauRows_robinsonSchensted_fst w00
        set ρ := List.tableauShape T00 hT00
        by_cases hmem : (r, c) ∈ X
        · have hno_col : ∀ r' < r, (r', c) ∉ X := fun r' hr' hx' ↦ by
            have := congrArg Prod.fst (hcol hx' hmem rfl); omega
          have hno_row : ∀ c' < c, (r, c') ∉ X := fun c' hc' hx' ↦ by
            have := congrArg Prod.snd (hrow hx' hmem rfl); omega
          have hw01 : w01 = w00 := subrectCrossWord_succ_right_of_notMem X hno_col
          have hw10 : w10 = w00 := subrectCrossWord_succ_left_of_notMem X hno_row
          have hw11 : w11 = w00 ++ [r] := by
            rw [show w11 = subrectCrossWord X (r + 1) (c + 1) from rfl,
              subrectCrossWord_succ_right_of_mem hcol (Nat.lt_succ_self r) hmem,
              show subrectCrossWord X (r + 1) c = w10 from rfl, hw10]
          have hT11_eq : (TauCeti.robinsonSchensted w11).1 = TauCeti.appendToRow r 0 T00 := by
            rw [hw11, TauCeti.robinsonSchensted_append_singleton]
            exact TauCeti.rowInsert_of_forall_le fun z hz ↦
              (lt_of_mem_subrectCrossWord
                ((TauCeti.flatten_robinsonSchensted_fst_perm w00).subset
                  (mem_headD_flatten hz))).le
          have hμ : List.tableauShape (TauCeti.robinsonSchensted w01).1
              (TauCeti.isTableauRows_robinsonSchensted_fst w01) = ρ :=
            tableauShape_robinsonSchensted_congr hw01
          have hν : List.tableauShape (TauCeti.robinsonSchensted w10).1
              (TauCeti.isTableauRows_robinsonSchensted_fst w10) = ρ :=
            tableauShape_robinsonSchensted_congr hw10
          rw [decide_eq_true hmem, hμ, hν, forwardCell_self_true]
          have hTa : (TauCeti.appendToRow r 0 T00).IsTableauRows := by
            rw [← hT11_eq]; exact TauCeti.isTableauRows_robinsonSchensted_fst w11
          have hs_eq : List.tableauShape (TauCeti.robinsonSchensted w11).1
              (TauCeti.isTableauRows_robinsonSchensted_fst w11) =
                List.tableauShape (TauCeti.appendToRow r 0 T00) hTa := by congr 1
          rw [hs_eq, tableauShape_appendToRow_eq_addCell hT00 (Nat.zero_le _) hTa]
        · rw [decide_eq_false hmem]
          by_cases hcol_below : ∃ b < r, (b, c) ∈ X
          · obtain ⟨b, hb, hbx⟩ := hcol_below
            have hw01 : w01 = w00 ++ [b] := subrectCrossWord_succ_right_of_mem hcol hb hbx
            have hw11 : w11 = w10 ++ [b] :=
              subrectCrossWord_succ_right_of_mem hcol (Nat.lt_succ_of_lt hb) hbx
            have hT01_eq : (TauCeti.robinsonSchensted w01).1 = TauCeti.rowInsert b T00 := by
              rw [hw01, TauCeti.robinsonSchensted_append_singleton]
            set r₁ := TauCeti.rowInsertIndex b T00
            have hadd_μ := isAddable_tableauShape_rowInsert (x := b) hT00
            have hμ_eq : List.tableauShape (TauCeti.robinsonSchensted w01).1
                (TauCeti.isTableauRows_robinsonSchensted_fst w01) =
                  ρ.addCell (r₁, ρ.rowLen r₁) := by
              have h1 : List.tableauShape (TauCeti.robinsonSchensted w01).1
                  (TauCeti.isTableauRows_robinsonSchensted_fst w01) =
                    List.tableauShape (TauCeti.rowInsert b T00) (hT00.rowInsert b) := by
                congr 1
              rw [h1, tableauShape_rowInsert_eq_addCell]
            set μ := ρ.addCell (r₁, ρ.rowLen r₁)
            have hrm : ρ.cells ≠ μ.cells := fun h ↦ hadd_μ.notMem (by
              have hm := mem_addCell_self ρ (r₁, ρ.rowLen r₁)
              change _ ∈ μ at hm; rw [← mem_cells, ← h] at hm; exact hm)
            by_cases hrow_left : ∃ c₀ < c, (r, c₀) ∈ X
            · obtain ⟨c₀, hc₀, hcx⟩ := hrow_left
              obtain ⟨u, v, huv0, huv1, hu, hv⟩ :=
                subrectCrossWord_succ_left_of_mem hrow hcol hc₀ hcx
              obtain ⟨s, hs, hT10_eq⟩ := robinsonSchensted_fst_insert_gt hu hv
              change w00 = u ++ v at huv0
              change w10 = u ++ [r] ++ v at huv1
              rw [← huv0] at hs hT10_eq
              have hT10_eq' : (TauCeti.robinsonSchensted w10).1 = TauCeti.appendToRow r s T00 := by
                rw [huv1]; exact hT10_eq
              have hTa10 : (TauCeti.appendToRow r s T00).IsTableauRows := by
                rw [← hT10_eq']; exact TauCeti.isTableauRows_robinsonSchensted_fst w10
              have hadd_ν := isAddable_tableauShape_appendToRow hT00 hs hTa10
              have hν_eq : List.tableauShape (TauCeti.robinsonSchensted w10).1
                  (TauCeti.isTableauRows_robinsonSchensted_fst w10) =
                    ρ.addCell (s, ρ.rowLen s) := by
                have h1 : List.tableauShape (TauCeti.robinsonSchensted w10).1
                    (TauCeti.isTableauRows_robinsonSchensted_fst w10) =
                      List.tableauShape (TauCeti.appendToRow r s T00) hTa10 := by congr 1
                rw [h1, tableauShape_appendToRow_eq_addCell hT00 hs hTa10]
              set ν := ρ.addCell (s, ρ.rowLen s)
              have hrn : ρ.cells ≠ ν.cells := fun h ↦ hadd_ν.notMem (by
                have hm := mem_addCell_self ρ (s, ρ.rowLen s)
                change _ ∈ ν at hm; rw [← mem_cells, ← h] at hm; exact hm)
              have hT11_eq : (TauCeti.robinsonSchensted w11).1 =
                  TauCeti.appendToRow r (if r₁ = s then s + 1 else s)
                    (TauCeti.rowInsert b T00) := by
                rw [hw11, TauCeti.robinsonSchensted_append_singleton]
                dsimp only
                rw [hT10_eq']
                exact TauCeti.rowInsert_appendToRow hb (fun z hz ↦
                  lt_of_mem_subrectCrossWord
                    ((TauCeti.flatten_robinsonSchensted_fst_perm w00).subset hz))
              have hTa11 : (TauCeti.appendToRow r (if r₁ = s then s + 1 else s)
                  (TauCeti.rowInsert b T00)).IsTableauRows := by
                rw [← hT11_eq]; exact TauCeti.isTableauRows_robinsonSchensted_fst w11
              have hle11 : (if r₁ = s then s + 1 else s) ≤ (TauCeti.rowInsert b T00).length :=
                TauCeti.le_length_rowInsert b hs
              rw [hμ_eq, hν_eq]
              by_cases hrs : r₁ = s
              · subst hrs
                have hsdiff : (μ.cells \ ρ.cells).sum Prod.fst = r₁ := by
                  rw [hadd_μ.cells_addCell_eq_insert]
                  have hnot : (r₁, ρ.rowLen r₁) ∉ ρ.cells := by simpa using hadd_μ.notMem
                  have : insert (r₁, ρ.rowLen r₁) ρ.cells \ ρ.cells = {(r₁, ρ.rowLen r₁)} := by
                    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                    exact ⟨fun ⟨hx, hns⟩ ↦ hx.resolve_right hns,
                      by rintro rfl; exact ⟨Or.inl rfl, hnot⟩⟩
                  rw [this, Finset.sum_singleton]
                have hμν : μ = ν := rfl
                rw [← hμν, forwardCell_eq_add_succ hrm, hsdiff]
                have hs_eq11 : List.tableauShape (TauCeti.robinsonSchensted w11).1
                    (TauCeti.isTableauRows_robinsonSchensted_fst w11) =
                      List.tableauShape
                        (TauCeti.appendToRow r (r₁ + 1) (TauCeti.rowInsert b T00))
                        (by simp only [↓reduceIte] at hTa11; exact hTa11) := by
                  congr 1; simpa only [↓reduceIte] using hT11_eq
                simp only [↓reduceIte] at hle11 hTa11
                rw [hs_eq11, tableauShape_appendToRow_eq_addCell (hT00.rowInsert b) hle11 hTa11,
                  tableauShape_rowInsert_eq_addCell hT00]
              · have hmn : μ.cells ≠ ν.cells := fun h ↦ by
                  have hm1 : (r₁, ρ.rowLen r₁) ∈ μ.cells := mem_addCell_self ρ _
                  rw [h, mem_cells, hadd_ν.mem_addCell_iff] at hm1
                  rcases hm1 with hm1 | heq
                  · exact hadd_μ.notMem hm1
                  · exact hrs (congrArg Prod.fst heq)
                rw [forwardCell_eq_sup hrm hrn hmn]
                refine rowLen_injective (funext fun i ↦ ?_)
                have hs_eq11 : List.tableauShape (TauCeti.robinsonSchensted w11).1
                    (TauCeti.isTableauRows_robinsonSchensted_fst w11) =
                      List.tableauShape (TauCeti.appendToRow r s (TauCeti.rowInsert b T00))
                        (by simp only [hrs, ↓reduceIte] at hTa11; exact hTa11) := by
                  congr 1; simpa only [hrs, ↓reduceIte] using hT11_eq
                simp only [hrs, ↓reduceIte] at hle11 hTa11
                rw [rowLen_sup, hs_eq11, rowLen_tableauShape_appendToRow hle11 hTa11 i,
                  TauCeti.length_getD_rowInsert, ← rowLen_tableauShape hT00 i,
                  hadd_μ.rowLen_addCell, hadd_ν.rowLen_addCell]
                have hr1a : TauCeti.rowInsertIndex b (TauCeti.robinsonSchensted w00).1 = r₁ := rfl
                have hr1b : TauCeti.rowInsertIndex b T00 = r₁ := rfl
                simp only [hr1a, hr1b]
                by_cases h1 : i = r₁ <;> by_cases h2 : i = s
                · exact absurd (h1.symm.trans h2) hrs
                · subst h1; simp [h2, Ne.symm h2]
                · subst h2; simp [h1, Ne.symm h1]
                · simp [h1, h2, Ne.symm h1, Ne.symm h2]
            · push Not at hrow_left
              have hw10 : w10 = w00 := subrectCrossWord_succ_left_of_notMem X hrow_left
              have hw11 : w11 = w01 := by rw [hw11, hw01, hw10]
              have hν_eq : List.tableauShape (TauCeti.robinsonSchensted w10).1
                  (TauCeti.isTableauRows_robinsonSchensted_fst w10) = ρ :=
                tableauShape_robinsonSchensted_congr hw10
              rw [hμ_eq, hν_eq, forwardCell_eq_left_of_eq_right rfl]
              exact (hμ_eq ▸ tableauShape_robinsonSchensted_congr hw11).symm
          · push Not at hcol_below
            have hw01 : w01 = w00 := subrectCrossWord_succ_right_of_notMem X hcol_below
            have hw11 : w11 = w10 := by
              refine subrectCrossWord_succ_right_of_notMem X fun r' hr' hx' ↦ ?_
              rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hr' | rfl
              · exact hcol_below r' hr' hx'
              · exact hmem hx'
            have hμ_eq : List.tableauShape (TauCeti.robinsonSchensted w01).1
                (TauCeti.isTableauRows_robinsonSchensted_fst w01) = ρ :=
              tableauShape_robinsonSchensted_congr hw01
            rw [hμ_eq, forwardCell_eq_right_of_eq_left rfl]
            exact (tableauShape_robinsonSchensted_congr hw11).symm

/-- **Theorem 2 (Sub-rectangle RSK shape identity for rook fillings)**: for any rook filling
`F : RookFilling C` and any corner `(r, c)`, `forwardCorner F.crosses r c` equals the shape of
the Robinson--Schensted insertion tableau of `subrectCrossWord F.crosses r c`. -/
theorem forwardCorner_eq_tableauShape (C : YoungDiagram) (F : RookFilling C) (r c : ℕ) :
    forwardCorner F.crosses r c =
      List.tableauShape (TauCeti.robinsonSchensted (subrectCrossWord F.crosses r c)).1
        (TauCeti.isTableauRows_robinsonSchensted_fst _) :=
  forwardCorner_eq_tableauShape_of_inj F.crosses F.row_inj F.col_inj r c

/-- **Boundary-labeling specialization of Theorem 2**: for any valid top-right boundary labeling
`seq` of `C` and any grid vertex `(r, c)`, `backwardCorner C seq r c` equals the shape of the
Robinson--Schensted insertion tableau of `subrectCrossWord (backwardCrosses C seq) r c`. -/
theorem backwardCorner_eq_tableauShape (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram)
    (hseq : IsBoundaryLabeling C seq) {r c : ℕ} (hv : IsGridVertex C (r, c)) :
    backwardCorner C seq r c =
      List.tableauShape
        (TauCeti.robinsonSchensted (subrectCrossWord (backwardCrosses C seq) r c)).1
        (TauCeti.isTableauRows_robinsonSchensted_fst _) := by
  rw [backwardCorner_eq_forwardCorner C seq hseq _ r c rfl hv]
  exact forwardCorner_eq_tableauShape C (rookFillingOfBoundary C seq hseq) r c

/-- The `n × n` square cell arrangement `{(r, c) | r < n ∧ c < n}`. -/
def square (n : ℕ) : YoungDiagram :=
  ofRowLens (List.replicate n n)
    (List.sortedGE_iff_pairwise.mpr (List.pairwise_replicate.mpr (Or.inr le_rfl)))

@[simp]
theorem mem_square {n r c : ℕ} : (r, c) ∈ square n ↔ r < n ∧ c < n := by
  simp only [square, mem_ofRowLens]
  constructor
  · rintro ⟨hr, hc⟩
    rw [List.length_replicate] at hr
    simp only [List.getElem_replicate] at hc
    exact ⟨hr, hc⟩
  · rintro ⟨hr, hc⟩
    refine ⟨by simpa [List.length_replicate] using hr, ?_⟩
    simpa [List.getElem_replicate] using hc

/-- The rook filling on `square n` associated to a permutation `σ : Equiv.Perm (Fin n)`,
placing a cross at `((σ i).val, i.val)` for each column `i : Fin n`. -/
def permRookFilling {n : ℕ} (σ : Equiv.Perm (Fin n)) : RookFilling (square n) where
  crosses := Finset.univ.image fun i : Fin n ↦ ((σ i).val, i.val)
  mem_cell p hp := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact mem_square.mpr ⟨(σ i).isLt, i.isLt⟩
  row_inj p q hp hq h1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    have hij : i = j := σ.injective (Fin.ext h1)
    subst hij; rfl
  col_inj p q hp hq h2 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    have hij : i = j := Fin.ext h2
    subst hij; rfl

theorem subrectCrossWord_permRookFilling {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    subrectCrossWord (permRookFilling σ).crosses n n = (List.ofFn σ).map Fin.val := by
  suffices h : ∀ k ≤ n,
      subrectCrossWord (permRookFilling σ).crosses n k = ((List.ofFn σ).take k).map Fin.val by
    rw [h n le_rfl, List.take_of_length_le (by simp)]
  intro k hk
  induction k with
  | zero => simp [subrectCrossWord_zero_right]
  | succ k ih =>
    have hk' : k < n := hk
    have hx : ((σ ⟨k, hk'⟩).val, k) ∈ (permRookFilling σ).crosses :=
      Finset.mem_image.mpr ⟨⟨k, hk'⟩, Finset.mem_univ _, rfl⟩
    rw [subrectCrossWord_succ_right_of_mem (permRookFilling σ).col_inj (σ ⟨k, hk'⟩).isLt hx,
      ih (Nat.le_of_lt hk'), List.take_succ_eq_append_getElem (by simpa using hk'),
      List.map_append, List.map_singleton, List.getElem_ofFn]

/-- **Theorem 2 (Permutation specialization)**: for any `σ : Equiv.Perm (Fin n)`, the top-right
corner `(n, n)` of `permRookFilling σ` equals `ofPartition (TauCeti.rsk n σ).1`. -/
theorem forwardCorner_permRookFilling_eq_ofPartition_rsk {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    forwardCorner (permRookFilling σ).crosses n n = ofPartition (TauCeti.rsk n σ).1 := by
  rw [forwardCorner_eq_tableauShape _ (permRookFilling σ) n n, subrectCrossWord_permRookFilling σ,
    Equiv.Perm.ofPartition_rsk_fst_eq_tableauShape σ]
  have hmap := robinsonSchensted_fst_map Fin.val_strictMono (List.ofFn σ)
  have h1 : List.tableauShape (TauCeti.robinsonSchensted ((List.ofFn σ).map Fin.val)).1
      (TauCeti.isTableauRows_robinsonSchensted_fst _) =
        List.tableauShape ((TauCeti.robinsonSchensted (List.ofFn σ)).1.map (List.map Fin.val))
          (by rw [← hmap]; exact TauCeti.isTableauRows_robinsonSchensted_fst _) := by
    congr 1
  rw [h1]
  exact tableauShape_map_eq _ _

/-- Transposition/symmetry form for `σ⁻¹`: `forwardCorner (permRookFilling σ⁻¹).crosses n n`
also equals `ofPartition (TauCeti.rsk n σ).1`. -/
theorem forwardCorner_permRookFilling_inv_eq_ofPartition_rsk {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    forwardCorner (permRookFilling σ⁻¹).crosses n n = ofPartition (TauCeti.rsk n σ).1 := by
  rw [forwardCorner_permRookFilling_eq_ofPartition_rsk σ⁻¹, Equiv.Perm.rsk_inv σ]

end RSKShape

/-! ### Greene's Global Characterization (G1)–(G2) -/

section GlobalGreene

/-- **Greene's global characterization `(G1)` (general injective form)**: for any row- and
column-unique `X`, the sum of the first `k` row lengths of `forwardCorner X r c` equals
`maxNEUnion X r c k`. -/
theorem sum_range_rowLen_forwardCorner_of_inj (X : Finset (ℕ × ℕ))
    (hrow : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.1 = q.1 → p = q)
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q)
    (r c k : ℕ) :
    ∑ i ∈ Finset.range k, (forwardCorner X r c).rowLen i = maxNEUnion X r c k := by
  rw [forwardCorner_eq_tableauShape_of_inj X hrow hcol r c, maxNEUnion_eq_maxIncUnion hcol r c k]
  exact (List.maxIncUnion_eq_sum_rowLen k (subrectCrossWord_nodup hrow r c)).symm

/-- **Greene's global characterization `(G2)` (general injective form)**: for any row- and
column-unique `X`, the sum of the first `k` column lengths of `forwardCorner X r c` equals
`maxSEUnion X r c k`. -/
theorem sum_range_colLen_forwardCorner_of_inj (X : Finset (ℕ × ℕ))
    (hrow : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.1 = q.1 → p = q)
    (hcol : ∀ ⦃p q : ℕ × ℕ⦄, p ∈ X → q ∈ X → p.2 = q.2 → p = q)
    (r c k : ℕ) :
    ∑ j ∈ Finset.range k, (forwardCorner X r c).colLen j = maxSEUnion X r c k := by
  rw [forwardCorner_eq_tableauShape_of_inj X hrow hcol r c, maxSEUnion_eq_maxDecUnion hcol r c k]
  exact (List.maxDecUnion_eq_sum_colLen k (subrectCrossWord_nodup hrow r c)).symm

/-- **Greene's global characterization `(G1)` for rook fillings**: the sum of the first `k` row
lengths of `forwardCorner F.crosses r c` equals `maxNEUnion F.crosses r c k`. -/
theorem sum_range_rowLen_forwardCorner (C : YoungDiagram) (F : RookFilling C) (r c k : ℕ) :
    ∑ i ∈ Finset.range k, (forwardCorner F.crosses r c).rowLen i = maxNEUnion F.crosses r c k :=
  sum_range_rowLen_forwardCorner_of_inj F.crosses F.row_inj F.col_inj r c k

/-- **Greene's global characterization `(G2)` for rook fillings**: the sum of the first `k` column
lengths of `forwardCorner F.crosses r c` equals `maxSEUnion F.crosses r c k`. -/
theorem sum_range_colLen_forwardCorner (C : YoungDiagram) (F : RookFilling C) (r c k : ℕ) :
    ∑ j ∈ Finset.range k, (forwardCorner F.crosses r c).colLen j = maxSEUnion F.crosses r c k :=
  sum_range_colLen_forwardCorner_of_inj F.crosses F.row_inj F.col_inj r c k

/-- **Row-length difference formula from `(G1)`**: the `k`-th row length of
`forwardCorner F.crosses r c` is `maxNEUnion F.crosses r c (k + 1) - maxNEUnion F.crosses r c k`. -/
theorem rowLen_forwardCorner_eq_sub (C : YoungDiagram) (F : RookFilling C) (r c k : ℕ) :
    (forwardCorner F.crosses r c).rowLen k =
      maxNEUnion F.crosses r c (k + 1) - maxNEUnion F.crosses r c k := by
  rw [← sum_range_rowLen_forwardCorner C F r c (k + 1),
    ← sum_range_rowLen_forwardCorner C F r c k, Finset.sum_range_succ, Nat.add_sub_cancel_left]

/-- **Column-length difference formula from `(G2)`**: the `k`-th column length of
`forwardCorner F.crosses r c` is `maxSEUnion F.crosses r c (k + 1) - maxSEUnion F.crosses r c k`. -/
theorem colLen_forwardCorner_eq_sub (C : YoungDiagram) (F : RookFilling C) (r c k : ℕ) :
    (forwardCorner F.crosses r c).colLen k =
      maxSEUnion F.crosses r c (k + 1) - maxSEUnion F.crosses r c k := by
  rw [← sum_range_colLen_forwardCorner C F r c (k + 1),
    ← sum_range_colLen_forwardCorner C F r c k, Finset.sum_range_succ, Nat.add_sub_cancel_left]

/-- **Longest NE-chain characterization (`k = 1` of `(G1)`)**: the first row length
`(forwardCorner F.crosses r c).rowLen 0` equals `maxNEUnion F.crosses r c 1`. -/
theorem rowLen_zero_forwardCorner_eq_maxNEUnion_one (C : YoungDiagram) (F : RookFilling C)
    (r c : ℕ) :
    (forwardCorner F.crosses r c).rowLen 0 = maxNEUnion F.crosses r c 1 := by
  simpa using sum_range_rowLen_forwardCorner C F r c 1

/-- **Longest SE-chain characterization (`k = 1` of `(G2)`)**: the first column length
`(forwardCorner F.crosses r c).colLen 0` equals `maxSEUnion F.crosses r c 1`. -/
theorem colLen_zero_forwardCorner_eq_maxSEUnion_one (C : YoungDiagram) (F : RookFilling C)
    (r c : ℕ) :
    (forwardCorner F.crosses r c).colLen 0 = maxSEUnion F.crosses r c 1 := by
  simpa using sum_range_colLen_forwardCorner C F r c 1

theorem card_le_rowLen_zero_forwardCorner_of_isNEChain (C : YoungDiagram) (F : RookFilling C)
    {r c : ℕ} {S : Finset (ℕ × ℕ)} (hsub : S ⊆ subrectCrosses F.crosses r c)
    (hS : IsNEChain S) :
    S.card ≤ (forwardCorner F.crosses r c).rowLen 0 := by
  rw [rowLen_zero_forwardCorner_eq_maxNEUnion_one C F r c]
  refine IsNEUnion.card_le_maxNEUnion ⟨hsub, fun _ ↦ S, fun _ ↦ hS, ?_⟩
  ext x; simp

theorem exists_isNEChain_card_eq_rowLen_zero_forwardCorner (C : YoungDiagram) (F : RookFilling C)
    (r c : ℕ) :
    ∃ S ⊆ subrectCrosses F.crosses r c,
      IsNEChain S ∧ S.card = (forwardCorner F.crosses r c).rowLen 0 := by
  obtain ⟨U, ⟨hsub, C', hC', hU⟩, hcard⟩ :=
    exists_isNEUnion_card_eq_maxNEUnion F.crosses r c 1
  have hUeq : U = C' 0 := by rw [hU]; ext x; simp
  refine ⟨C' 0, hUeq ▸ hsub, hC' 0, ?_⟩
  rw [← hUeq, hcard, rowLen_zero_forwardCorner_eq_maxNEUnion_one C F r c]

theorem card_le_colLen_zero_forwardCorner_of_isSEChain (C : YoungDiagram) (F : RookFilling C)
    {r c : ℕ} {S : Finset (ℕ × ℕ)} (hsub : S ⊆ subrectCrosses F.crosses r c)
    (hS : IsSEChain S) :
    S.card ≤ (forwardCorner F.crosses r c).colLen 0 := by
  rw [colLen_zero_forwardCorner_eq_maxSEUnion_one C F r c]
  refine IsSEUnion.card_le_maxSEUnion ⟨hsub, fun _ ↦ S, fun _ ↦ hS, ?_⟩
  ext x; simp

theorem exists_isSEChain_card_eq_colLen_zero_forwardCorner (C : YoungDiagram) (F : RookFilling C)
    (r c : ℕ) :
    ∃ S ⊆ subrectCrosses F.crosses r c,
      IsSEChain S ∧ S.card = (forwardCorner F.crosses r c).colLen 0 := by
  obtain ⟨U, ⟨hsub, C', hC', hU⟩, hcard⟩ :=
    exists_isSEUnion_card_eq_maxSEUnion F.crosses r c 1
  have hUeq : U = C' 0 := by rw [hU]; ext x; simp
  refine ⟨C' 0, hUeq ▸ hsub, hC' 0, ?_⟩
  rw [← hUeq, hcard, colLen_zero_forwardCorner_eq_maxSEUnion_one C F r c]

/-- **`(G1)` for boundary labelings**: at any grid vertex `(r, c)`, the prefix sum of the first
`k` row lengths of `backwardCorner C seq r c` equals `maxNEUnion (backwardCrosses C seq) r c k`. -/
theorem sum_range_rowLen_backwardCorner (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram)
    (hseq : IsBoundaryLabeling C seq) {r c : ℕ} (hv : IsGridVertex C (r, c)) (k : ℕ) :
    ∑ i ∈ Finset.range k, (backwardCorner C seq r c).rowLen i =
      maxNEUnion (backwardCrosses C seq) r c k := by
  rw [backwardCorner_eq_forwardCorner C seq hseq _ r c rfl hv]
  exact sum_range_rowLen_forwardCorner C (rookFillingOfBoundary C seq hseq) r c k

/-- **`(G2)` for boundary labelings**: at any grid vertex `(r, c)`, the prefix sum of the first
`k` column lengths of `backwardCorner C seq r c` is `maxSEUnion (backwardCrosses C seq) r c k`. -/
theorem sum_range_colLen_backwardCorner (C : YoungDiagram)
    (seq : Fin (C.colLen 0 + C.rowLen 0 + 1) → YoungDiagram)
    (hseq : IsBoundaryLabeling C seq) {r c : ℕ} (hv : IsGridVertex C (r, c)) (k : ℕ) :
    ∑ j ∈ Finset.range k, (backwardCorner C seq r c).colLen j =
      maxSEUnion (backwardCrosses C seq) r c k := by
  rw [backwardCorner_eq_forwardCorner C seq hseq _ r c rfl hv]
  exact sum_range_colLen_forwardCorner C (rookFillingOfBoundary C seq hseq) r c k

end GlobalGreene

/-! ### Concrete Witnesses -/

section Witnesses

/-- Concrete verification of Theorem 2 and `(G1)`–`(G2)` on Krattenthaler's growth diagram
example (`[5, 3, 3, 2, 2, 1]` with crosses at `(0, 4)`, `(1, 1)`, `(3, 0)`): at corner `(4, 2)`
the sub-rectangle cross word is `[3, 1]`, the shape matches `robinsonSchensted [3, 1]` (`[1, 1]`),
and `maxNEUnion` / `maxSEUnion` recover `(1, 2)` and `(2)`. -/
theorem krattenthaler_global_witness :
    let C : YoungDiagram := ofRowLens [5, 3, 3, 2, 2, 1] (by decide)
    let F : RookFilling C :=
      { crosses := {(0, 4), (1, 1), (3, 0)}
        mem_cell p hp := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> simp [C, mem_ofRowLens]
        row_inj p q hp hq h1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
            first | rfl | (simp at h1)
        col_inj p q hp hq h2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
            first | rfl | (simp at h2) }
    subrectCrossWord F.crosses 4 2 = [3, 1] ∧
      (forwardCorner F.crosses 4 2).rowLens = [1, 1] ∧
      maxNEUnion F.crosses 4 2 1 = 1 ∧
      maxNEUnion F.crosses 4 2 2 = 2 ∧
      maxSEUnion F.crosses 4 2 1 = 2 := by
  intro C F
  have hw : subrectCrossWord F.crosses 4 2 = [3, 1] := by
    have h0 : (3, 0) ∈ F.crosses := by simp [F]
    have h1 : (1, 1) ∈ F.crosses := by simp [F]
    rw [subrectCrossWord_succ_right_of_mem F.col_inj (by decide) h1,
      subrectCrossWord_succ_right_of_mem F.col_inj (by decide) h0, subrectCrossWord_zero_right]
    rfl
  have hrs : (TauCeti.robinsonSchensted ([3, 1] : List ℕ)).1 = [[1], [3]] := by
    have h1 : (TauCeti.robinsonSchensted ([3] : List ℕ)).1 = [[3]] := by
      rw [show ([3] : List ℕ) = [] ++ [3] from rfl, TauCeti.robinsonSchensted_append_singleton]
      simp [TauCeti.robinsonSchensted_nil, TauCeti.rowInsert_nil]
    have hb : TauCeti.rowBump (1 : ℕ) [3] = ([1], some 3) :=
      TauCeti.rowBump_cons_of_lt [] (by decide)
    rw [show ([3, 1] : List ℕ) = [3] ++ [1] from rfl,
      TauCeti.robinsonSchensted_append_singleton, h1,
      TauCeti.rowInsert_cons_of_eq_some [] (by rw [hb]), congrArg Prod.fst hb,
      TauCeti.rowInsert_nil]
  have hshape : (forwardCorner F.crosses 4 2).rowLens = [1, 1] := by
    rw [forwardCorner_eq_tableauShape C F 4 2, hw]
    simp only [List.rowLens_tableauShape, hrs]
    rfl
  have hg1_1 : maxNEUnion F.crosses 4 2 1 = 1 := by
    rw [← sum_range_rowLen_forwardCorner C F 4 2 1, Finset.sum_range_one,
      ← getD_rowLens, hshape]
    rfl
  have hg1_2 : maxNEUnion F.crosses 4 2 2 = 2 := by
    rw [← sum_range_rowLen_forwardCorner C F 4 2 2, Finset.sum_range_succ, Finset.sum_range_one,
      ← getD_rowLens, ← getD_rowLens, hshape]
    rfl
  have hg2_1 : maxSEUnion F.crosses 4 2 1 = 2 := by
    have hnd : (subrectCrossWord F.crosses 4 2).Nodup := by rw [hw]; decide
    rw [← sum_range_colLen_forwardCorner C F 4 2 1,
      forwardCorner_eq_tableauShape C F 4 2, ← List.maxDecUnion_eq_sum_colLen 1 hnd,
      hw, List.maxDecUnion_robinsonSchensted 1 (by decide), hrs]
    decide
  exact ⟨hw, hshape, hg1_1, hg1_2, hg2_1⟩

/-- Concrete permutation growth-diagram witness on the 4-cycle
`σ = Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1`: `forwardCorner` at `(4, 4)` matches
`ofPartition (TauCeti.rsk 4 σ).1` and `(G1)`/`(G2)` evaluate to `maxNEUnion ... 1 = 2`,
`maxNEUnion ... 2 = 4`, `maxSEUnion ... 1 = 2`, `maxSEUnion ... 2 = 4`. -/
theorem perm_fourCycle_growth_witness :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1
    forwardCorner (permRookFilling σ).crosses 4 4 = ofPartition (TauCeti.rsk 4 σ).1 ∧
      maxNEUnion (permRookFilling σ).crosses 4 4 1 = 2 ∧
      maxNEUnion (permRookFilling σ).crosses 4 4 2 = 4 ∧
      maxSEUnion (permRookFilling σ).crosses 4 4 1 = 2 ∧
      maxSEUnion (permRookFilling σ).crosses 4 4 2 = 4 := by
  intro σ
  have hshape := forwardCorner_permRookFilling_eq_ofPartition_rsk σ
  obtain ⟨hr0, hr1, hc0, hc1⟩ := Equiv.Perm.greene_witness_finFour
  refine ⟨hshape, ?_, ?_, ?_, ?_⟩
  · rw [← sum_range_rowLen_forwardCorner _ (permRookFilling σ) 4 4 1, hshape, Finset.sum_range_one]
    exact hr0
  · rw [← sum_range_rowLen_forwardCorner _ (permRookFilling σ) 4 4 2, hshape,
      Finset.sum_range_succ, Finset.sum_range_one, hr0, hr1]
  · rw [← sum_range_colLen_forwardCorner _ (permRookFilling σ) 4 4 1, hshape, Finset.sum_range_one]
    exact hc0
  · rw [← sum_range_colLen_forwardCorner _ (permRookFilling σ) 4 4 2, hshape,
      Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]

end Witnesses

end YoungDiagram
