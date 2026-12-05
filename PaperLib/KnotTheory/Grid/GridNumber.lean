module

public import PaperLib.KnotTheory.Grid.Symmetry
public import TauCeti.KnotTheory.Grid.CrossingChange.UnknottingNumber
public import TauCeti.KnotTheory.Grid.Diagram.Crossings

import PaperLib.KnotTheory.FloerHomology.GridConcordance

/-!
# Grid Number, Sharp Planar Crossing Bounds, and Small-Grid Classification

Every grid link `L : TauCeti.GridLink` is presented by at least one toroidal grid diagram, so the
minimal presenting grid size defines its grid number (arc index) `L.gridNumber : ℕ`. This module
develops `GridLink.gridNumber`, sharp columnwise and universal quadratic crossing bounds on `n × n`
grid diagrams, and the classification of grid diagrams of sizes `2`, `3`, and (for knots) `4`,
together with exact grid and unknotting numbers for the Hopf link and `(2, 2k + 1)` torus knots:

1. **Empty grid link, grid number, symmetry invariance, and sharp component bound**:
   `GridDiagram.empty` is the unique diagram in `GridDiagram 0`, descending to `GridLink.empty`.
   `GridLink.gridNumber` is invariant under `transpose`, `reverse`, `rotate`, and `mirror`, never
   takes the value `1`, vanishes iff `L = GridLink.empty` (`L.componentCount = 0`), and satisfies
   `2 * L.componentCount ≤ L.gridNumber` lifted from `2 * G.componentCount ≤ n`.
2. **Sharp planar crossing bounds and extremal bipartite diagrams**:
   each column `c : Fin n` satisfies
   `(G.columnCrossings c).card ≤ min (min (2 * c) (2 * (n - 1 - c))) (n - 2)` and vanishes on
   boundary columns and rows, summing to `G.crossings.card ≤ n * (n - 2) / 2`. For every even size
   `2 * m`, `GridDiagram.bipartite m` achieves `(bipartite m).crossings.card = 2 * m * (m - 1)`.
3. **Small-grid classification and exact torus-link invariants**:
   every `G : GridDiagram 2`, every `G : GridDiagram 3`, and every knot `G : GridDiagram 4` moves
   to `unknot 0`. Hence `L.gridNumber = 2 ↔ L = GridLink.unknot`, `L.gridNumber ≠ 3`, nontrivial
   links have `4 ≤ L.gridNumber` (realized by `(torusLink 1 1).toGridLink`), and nontrivial knots
   have `5 ≤ L.gridNumber`. On `(torusLink 1 (2 * k)).toGridLink`, `τ = -k` over characteristic-`2`
   fields separates all members, yielding `5 ≤ gridNumber ≤ 2 * k + 3` and
   `1 ≤ unknottingNumber ≤ k` for `1 ≤ k`, and `gridNumber = 5`, `unknottingNumber = 1` at `k = 1`.

## Main declarations

* `TauCeti.GridDiagram.empty`, `TauCeti.GridDiagram.instUniqueZero`, `TauCeti.GridLink.empty`:
  the unique size-`0` grid diagram and empty grid link.
* `TauCeti.GridLink.gridNumber`, `TauCeti.GridLink.exists_gridDiagram_gridNumber`,
  `TauCeti.GridLink.gridNumber_toGridLink_le`, `TauCeti.GridLink.gridNumber_le_iff`,
  `TauCeti.GridLink.gridNumber_eq_iff`, `TauCeti.GridLink.gridNumber_transpose`,
  `TauCeti.GridLink.gridNumber_reverse`, `TauCeti.GridLink.gridNumber_rotate`,
  `TauCeti.GridLink.gridNumber_mirror`, `TauCeti.GridLink.gridNumber_ne_one`,
  `TauCeti.GridLink.gridNumber_eq_zero_iff`, `TauCeti.GridDiagram.two_mul_componentCount_le`,
  `TauCeti.GridLink.two_mul_componentCount_le_gridNumber`: minimal grid size, symmetries, and sharp
  component-count bounds.
* `TauCeti.GridDiagram.columnCrossings`, `TauCeti.GridDiagram.sum_card_columnCrossings`,
  `TauCeti.GridDiagram.card_columnCrossings_le`, `TauCeti.GridDiagram.card_crossings_le`,
  `TauCeti.GridDiagram.bipartite`, `TauCeti.GridDiagram.card_crossings_bipartite`:
  columnwise and quadratic crossing bounds and extremal even-size bipartite diagrams.
* `TauCeti.GridDiagram.movesTo_unknot_of_two`, `TauCeti.GridDiagram.isKnot_of_three`,
  `TauCeti.GridDiagram.movesTo_unknot_of_three`,
  `TauCeti.GridDiagram.IsKnot.movesTo_unknot_of_four`, `TauCeti.GridLink.gridNumber_unknot`,
  `TauCeti.GridLink.gridNumber_eq_two_iff`, `TauCeti.GridLink.gridNumber_ne_three`,
  `TauCeti.GridLink.four_le_gridNumber_of_ne_empty_of_ne_unknot`,
  `TauCeti.GridLink.IsKnot.five_le_gridNumber_of_ne_unknot`: small-grid unknot classification and
  universal lower bounds on grid number.
* `TauCeti.GridLink.gridNumber_toGridLink_torusLink_one_one`,
  `TauCeti.GridLink.unknottingNumber_toGridLink_torusLink_one_two_mul_mem_Icc`,
  `TauCeti.GridLink.gridNumber_toGridLink_torusLink_one_two`: exact grid numbers and unknotting
  bounds for the Hopf link, `(2, 2k + 1)` torus knots, and the trefoil knot.
-/

public section

open Set

namespace TauCeti

/-! ### Empty grid diagram, grid number, symmetry invariance, and component bounds -/

namespace GridDiagram

/-- The unique empty grid diagram of size `0`. -/
def empty : GridDiagram 0 := ⟨default, default, fun c ↦ c.elim0⟩

/-- The $O$-marking state of `GridDiagram.empty` is the unique empty grid state `default`. -/
@[simp, grind =] theorem empty_O : empty.O = default := (rfl)

/-- The $X$-marking state of `GridDiagram.empty` is the unique empty grid state `default`. -/
@[simp, grind =] theorem empty_X : empty.X = default := (rfl)

/-- Every grid diagram of size `0` equals `GridDiagram.empty`. -/
theorem eq_empty (G : GridDiagram 0) : G = empty := by ext c <;> exact c.elim0

/-- There is a unique grid diagram of size `0`. -/
instance instUniqueZero : Unique (GridDiagram 0) := ⟨⟨empty⟩, eq_empty⟩

/-- The `default` element of `GridDiagram 0` is `GridDiagram.empty`. -/
@[simp] theorem default_zero_eq_empty : (default : GridDiagram 0) = empty := rfl

/-- A grid diagram of size `n` is move-equivalent to `GridDiagram.empty` if and only if `n = 0`. -/
@[simp, grind =] theorem movesTo_empty_iff {n : ℕ} (G : GridDiagram n) : G.MovesTo empty ↔ n = 0 :=
  ⟨fun h ↦ G.componentCount_eq_zero_iff.mp
    (h.symm.componentCount_eq.trans empty.componentCount_eq_zero_of_zero),
    by rintro rfl; rw [eq_empty G]⟩

/-- Sharp diagram-level component bound: `2 * G.componentCount ≤ n` for `G : GridDiagram n`. -/
theorem two_mul_componentCount_le {n : ℕ} (G : GridDiagram n) : 2 * G.componentCount ≤ n := by
  have hle : G.componentCycleType.card • 2 ≤ G.componentCycleType.sum :=
    Multiset.card_nsmul_le_sum fun m hm ↦
      Equiv.Perm.two_le_of_mem_cycleType (G.componentCycleType_def ▸ hm)
  simpa only [smul_eq_mul, mul_comm, G.componentCount_def, G.sum_componentCycleType] using hle

end GridDiagram

namespace GridLink

/-- The unique empty grid link, presented by `GridDiagram.empty` of size `0`. -/
def empty : GridLink := GridDiagram.empty.toGridLink

/-- Defining equation for `GridLink.empty`. -/
theorem empty_def : empty = GridDiagram.empty.toGridLink := (rfl)

/-- Every grid diagram of size `0` represents `GridLink.empty`. -/
@[simp, grind =] theorem toGridLink_of_zero (G : GridDiagram 0) : G.toGridLink = empty := by
  rw [GridDiagram.eq_empty G, empty_def]

/-- The empty grid link has `0` components. -/
@[simp, grind =] theorem componentCount_empty : empty.componentCount = 0 := by
  rw [empty_def, componentCount_toGridLink, GridDiagram.componentCount_eq_zero_of_zero]

/-- A grid link has `0` components if and only if it is `GridLink.empty`. -/
@[simp, grind =] theorem componentCount_eq_zero_iff {L : GridLink} :
    L.componentCount = 0 ↔ L = empty := by
  induction L using GridLink.ind with
  | h G =>
    rw [componentCount_toGridLink, GridDiagram.componentCount_eq_zero_iff, empty_def,
      G.toGridLink_eq_iff_movesTo, G.movesTo_empty_iff]

/-- The empty grid link is not a knot. -/
@[simp] theorem not_isKnot_empty : ¬ empty.IsKnot := by
  rw [isKnot_def, componentCount_empty]; exact Nat.zero_ne_one

/-- Transposition fixes `GridLink.empty`. -/
@[simp] theorem transpose_empty : GridLink.empty.transpose = GridLink.empty := by
  rw [empty_def, transpose_toGridLink]; exact toGridLink_of_zero _

/-- Orientation reversal fixes `GridLink.empty`. -/
@[simp] theorem reverse_empty : GridLink.empty.reverse = GridLink.empty := by
  rw [empty_def, reverse_toGridLink]; exact toGridLink_of_zero _

/-- Half-turn rotation fixes `GridLink.empty`. -/
@[simp] theorem rotate_empty : GridLink.empty.rotate = GridLink.empty := by
  rw [empty_def, rotate_toGridLink]; exact toGridLink_of_zero _

/-- Mirroring fixes `GridLink.empty`. -/
@[simp] theorem mirror_empty : GridLink.empty.mirror = GridLink.empty := by
  rw [empty_def, mirror_toGridLink]; exact toGridLink_of_zero _

/-- Every grid link is presented by a grid diagram of some size `n : ℕ`. -/
theorem exists_size_gridDiagram (L : GridLink) :
    ∃ n : ℕ, ∃ G : GridDiagram n, G.toGridLink = L :=
  let ⟨⟨n, G⟩, hG⟩ := L.exists_gridDiagram; ⟨n, G, hG⟩

/-- The grid number (or arc index) $g_{\mathrm{grid}}(L)$ of a grid link `L`: the least nonnegative
integer `n` for which there exists a grid diagram `G : GridDiagram n` with `G.toGridLink = L`. -/
noncomputable def gridNumber (L : GridLink) : ℕ :=
  @Nat.find _ (Classical.decPred _) L.exists_size_gridDiagram

/-- Defining formula for `GridLink.gridNumber` via `Nat.find`. -/
theorem gridNumber_def (L : GridLink) :
    L.gridNumber = @Nat.find _ (Classical.decPred _) L.exists_size_gridDiagram := (rfl)

/-- Every grid link `L` admits a minimal presenting grid diagram of size `L.gridNumber`. -/
theorem exists_gridDiagram_gridNumber (L : GridLink) :
    ∃ G : GridDiagram L.gridNumber, G.toGridLink = L :=
  @Nat.find_spec _ (Classical.decPred _) L.exists_size_gridDiagram

/-- If `G` is a grid diagram of size `n`, the grid number of `G.toGridLink` is at most `n`. -/
theorem gridNumber_toGridLink_le {n : ℕ} (G : GridDiagram n) : G.toGridLink.gridNumber ≤ n :=
  @Nat.find_min' _ (Classical.decPred _) G.toGridLink.exists_size_gridDiagram n ⟨G, rfl⟩

/-- `L.gridNumber ≤ n` iff `L` is presented by a grid diagram of size at most `n`. -/
theorem gridNumber_le_iff {L : GridLink} {n : ℕ} :
    L.gridNumber ≤ n ↔ ∃ m ≤ n, ∃ G : GridDiagram m, G.toGridLink = L :=
  ⟨fun h ↦ ⟨L.gridNumber, h, L.exists_gridDiagram_gridNumber⟩,
    fun ⟨_, hmn, G, hG⟩ ↦ hG ▸ (gridNumber_toGridLink_le G).trans hmn⟩

/-- `L.gridNumber = n` iff `L` has a size-`n` diagram and no strictly smaller diagram. -/
theorem gridNumber_eq_iff {L : GridLink} {n : ℕ} :
    L.gridNumber = n ↔
      (∃ G : GridDiagram n, G.toGridLink = L) ∧
        ∀ m < n, ∀ G : GridDiagram m, G.toGridLink ≠ L := by
  refine ⟨?_, fun ⟨⟨G, hG⟩, hmin⟩ ↦ ?_⟩
  · rintro rfl; refine ⟨L.exists_gridDiagram_gridNumber, fun m hm G hG ↦ ?_⟩
    subst hG; exact hm.not_ge (gridNumber_toGridLink_le G)
  · subst hG; refine le_antisymm (gridNumber_toGridLink_le G) (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨H, hH⟩ := G.toGridLink.exists_gridDiagram_gridNumber; exact hmin _ hlt H hH

private theorem gridNumber_involution_eq (f : GridLink → GridLink) (hf : Function.Involutive f)
    (hle : ∀ M : GridLink, (f M).gridNumber ≤ M.gridNumber) (L : GridLink) :
    (f L).gridNumber = L.gridNumber :=
  le_antisymm (hle L) (by simpa only [hf L] using hle (f L))

/-- Diagonal transposition preserves grid number. -/
@[simp, grind =] theorem gridNumber_transpose (L : GridLink) :
    L.transpose.gridNumber = L.gridNumber :=
  gridNumber_involution_eq transpose transpose_transpose (fun M ↦ by
    obtain ⟨G, hG⟩ := M.exists_gridDiagram_gridNumber
    have htr : G.transpose.toGridLink = M.transpose := by rw [← transpose_toGridLink, hG]
    exact htr ▸ gridNumber_toGridLink_le G.transpose) L

/-- Orientation reversal preserves grid number. -/
@[simp, grind =] theorem gridNumber_reverse (L : GridLink) :
    L.reverse.gridNumber = L.gridNumber :=
  gridNumber_involution_eq reverse reverse_reverse (fun M ↦ by
    obtain ⟨G, hG⟩ := M.exists_gridDiagram_gridNumber
    have hrev : G.swapMarkings.toGridLink = M.reverse := by rw [← reverse_toGridLink, hG]
    exact hrev ▸ gridNumber_toGridLink_le G.swapMarkings) L

/-- Coordinate half-turn rotation preserves grid number. -/
@[simp, grind =] theorem gridNumber_rotate (L : GridLink) :
    L.rotate.gridNumber = L.gridNumber :=
  gridNumber_involution_eq rotate rotate_rotate (fun M ↦ by
    obtain ⟨G, hG⟩ := M.exists_gridDiagram_gridNumber
    have hrot : G.rotate.toGridLink = M.rotate := by rw [← rotate_toGridLink, hG]
    exact hrot ▸ gridNumber_toGridLink_le G.rotate) L

/-- Planar mirroring preserves grid number. -/
@[simp, grind =] theorem gridNumber_mirror (L : GridLink) :
    L.mirror.gridNumber = L.gridNumber :=
  gridNumber_involution_eq mirror mirror_mirror (fun M ↦ by
    obtain ⟨G, hG⟩ := M.exists_gridDiagram_gridNumber
    have hmir : (G.relabelRows Fin.revPerm).toGridLink = M.mirror := by
      rw [← mirror_toGridLink, hG]
    exact hmir ▸ gridNumber_toGridLink_le (G.relabelRows Fin.revPerm)) L

/-- No grid link has grid number `1`, since `GridDiagram 1` is empty. -/
theorem gridNumber_ne_one (L : GridLink) : L.gridNumber ≠ 1 := by
  intro h; obtain ⟨G, -⟩ := L.exists_gridDiagram_gridNumber; rw [h] at G; exact isEmptyElim G

/-- The empty grid link has grid number `0`. -/
@[simp, grind =] theorem gridNumber_empty : empty.gridNumber = 0 :=
  Nat.le_zero.mp (empty_def ▸ gridNumber_toGridLink_le GridDiagram.empty)

/-- A grid link has grid number `0` if and only if it is `GridLink.empty`. -/
@[simp, grind =] theorem gridNumber_eq_zero_iff {L : GridLink} : L.gridNumber = 0 ↔ L = empty := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gridNumber_empty⟩
  have hex : ∃ G : GridDiagram L.gridNumber, G.toGridLink = L := L.exists_gridDiagram_gridNumber
  rw [h] at hex; obtain ⟨G, rfl⟩ := hex; exact toGridLink_of_zero G

/-- Every nonempty grid link has grid number at least `2`. -/
theorem two_le_gridNumber_of_ne_empty {L : GridLink} (hL : L ≠ empty) : 2 ≤ L.gridNumber := by
  have := mt gridNumber_eq_zero_iff.mp hL; have := L.gridNumber_ne_one; omega

/-- Sharp component bound on grid number: `2 * L.componentCount ≤ L.gridNumber`. -/
theorem two_mul_componentCount_le_gridNumber (L : GridLink) :
    2 * L.componentCount ≤ L.gridNumber := by
  obtain ⟨G, hG⟩ := L.exists_gridDiagram_gridNumber
  simpa only [← hG, componentCount_toGridLink] using G.two_mul_componentCount_le

end GridLink

/-! ### Sharp columnwise and universal quadratic crossing bounds -/

private theorem sum_min_crossing_bound : ∀ n : ℕ,
    ∑ c : Fin n, min (min (2 * (c : ℕ)) (2 * (n - 1 - (c : ℕ)))) (n - 2) = n * (n - 2) / 2
  | 0 | 1 | 2 | 3 => rfl
  | n + 4 => by
    rw [Fin.sum_univ_succ, show min (min (2 * ((0 : Fin (n + 4)) : ℕ)) _) _ = 0 by simp, zero_add,
      Fin.sum_univ_castSucc,
      show min (min (2 * (((Fin.last (n + 2)).succ : Fin (n + 4)) : ℕ)) _) _ = 0 by simp, add_zero]
    have hmid (i : Fin (n + 2)) :
        min (min (2 * ((i.castSucc.succ : Fin (n + 4)) : ℕ))
          (2 * (n + 4 - 1 - ((i.castSucc.succ : Fin (n + 4)) : ℕ)))) (n + 4 - 2) =
          min (min (2 * (i : ℕ)) (2 * (n + 2 - 1 - (i : ℕ)))) (n + 2 - 2) + 2 := by
      have hi := i.isLt; simp only [Fin.val_succ, Fin.val_castSucc, min_def]; split_ifs <;> omega
    simp_rw [hmid]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      sum_min_crossing_bound (n + 2)]
    have heq : (n + 4) * (n + 2) = (n + 2) * n + 2 * ((n + 2) * 2) := by ring
    change (n + 2) * n / 2 + (n + 2) * 2 = (n + 4) * (n + 2) / 2
    rw [heq, Nat.add_mul_div_left _ _ Nat.two_pos]

namespace GridDiagram

section CrossingBounds

variable {n : ℕ} (G : GridDiagram n)

/-- The finite set $\mathcal{C}_c(G) = \{r \in [n] : (c, r) \in \mathcal{C}(G)\}$ of row indices at
which column `c` contains a planar crossing of `G`. -/
def columnCrossings (c : Fin n) : Finset (Fin n) := Finset.univ.filter fun r ↦ G.IsCrossing (c, r)

/-- Defining formula for `GridDiagram.columnCrossings`. -/
theorem columnCrossings_def (c : Fin n) :
    G.columnCrossings c = Finset.univ.filter fun r ↦ G.IsCrossing (c, r) := (rfl)

/-- Membership characterization for `GridDiagram.columnCrossings`. -/
@[simp, grind =] theorem mem_columnCrossings {c r : Fin n} :
    r ∈ G.columnCrossings c ↔ G.IsCrossing (c, r) := by simp [columnCrossings_def]

/-- Summing `(G.columnCrossings c).card` over all columns `c` recovers `G.crossings.card`. -/
theorem sum_card_columnCrossings : ∑ c : Fin n, (G.columnCrossings c).card = G.crossings.card := by
  have heq : G.crossings = Finset.univ.biUnion fun c : Fin n ↦
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = c ∧ G.IsCrossing p := by ext ⟨c, r⟩; simp
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    have himg : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = c ∧ G.IsCrossing p) =
        (G.columnCrossings c).image fun r ↦ (c, r) := by
      ext ⟨c', r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        mem_columnCrossings, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r, h1 ▸ h2, h1.symm, rfl⟩,
        fun ⟨r', hr', hc', hr''⟩ ↦ ⟨hc'.symm, hc' ▸ hr'' ▸ hr'⟩⟩
    rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
  · intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    exact fun _ hp₁ hp₂ ↦ hne ((Finset.mem_filter.mp hp₁).2.1.symm.trans
      (Finset.mem_filter.mp hp₂).2.1)

/-- Column `c` contains at most `n - 2` planar crossings, avoiding `G.O c` and `G.X c`. -/
theorem card_columnCrossings_le_sub_two (c : Fin n) : (G.columnCrossings c).card ≤ n - 2 := by
  have hsub : G.columnCrossings c ⊆ (Finset.univ.erase (G.O c)).erase (G.X c) := by
    intro r hr; rw [mem_columnCrossings, isCrossing_iff, mem_uIoo] at hr
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_, Finset.mem_univ r⟩ <;> rintro rfl
    · rcases hr.1 with ⟨_, hlt⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt
    · rcases hr.1 with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
  have hne : G.X c ∈ Finset.univ.erase (G.O c) :=
    Finset.mem_erase.mpr ⟨(G.disjoint c).symm, Finset.mem_univ _⟩
  calc (G.columnCrossings c).card
      ≤ ((Finset.univ.erase (G.O c)).erase (G.X c)).card := Finset.card_le_card hsub
    _ = (Finset.univ.erase (G.O c)).card - 1 := Finset.card_erase_of_mem hne
    _ = n - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; rfl

/-- Column `c` contains at most `2 * c` planar crossings. -/
theorem card_columnCrossings_le_two_mul_val (c : Fin n) :
    (G.columnCrossings c).card ≤ 2 * (c : ℕ) := by
  let leftCols : Finset (Fin n) := Finset.Iio c
  have hsub : G.columnCrossings c ⊆ leftCols.image G.O ∪ leftCols.image G.X := by
    intro r hr; rw [mem_columnCrossings, isCrossing_iff_lt] at hr
    rcases min_lt_iff.mp hr.2.1 with hO | hX
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨G.O.transpose r, Finset.mem_Iio.mpr hO, G.O.apply_transpose_apply r⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨G.X.transpose r, Finset.mem_Iio.mpr hX, G.X.apply_transpose_apply r⟩)
  calc (G.columnCrossings c).card
      ≤ (leftCols.image G.O ∪ leftCols.image G.X).card := Finset.card_le_card hsub
    _ ≤ (leftCols.image G.O).card + (leftCols.image G.X).card := Finset.card_union_le _ _
    _ ≤ leftCols.card + leftCols.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (c : ℕ) := by rw [Fin.card_Iio, two_mul]

/-- Column `c` contains at most `2 * (n - 1 - c)` planar crossings. -/
theorem card_columnCrossings_le_two_mul_rev (c : Fin n) :
    (G.columnCrossings c).card ≤ 2 * (n - 1 - (c : ℕ)) := by
  let rightCols : Finset (Fin n) := Finset.Ioi c
  have hsub : G.columnCrossings c ⊆ rightCols.image G.O ∪ rightCols.image G.X := by
    intro r hr; rw [mem_columnCrossings, isCrossing_iff_lt] at hr
    rcases lt_max_iff.mp hr.2.2 with hO | hX
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨G.O.transpose r, Finset.mem_Ioi.mpr hO, G.O.apply_transpose_apply r⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨G.X.transpose r, Finset.mem_Ioi.mpr hX, G.X.apply_transpose_apply r⟩)
  calc (G.columnCrossings c).card
      ≤ (rightCols.image G.O ∪ rightCols.image G.X).card := Finset.card_le_card hsub
    _ ≤ (rightCols.image G.O).card + (rightCols.image G.X).card := Finset.card_union_le _ _
    _ ≤ rightCols.card + rightCols.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (n - 1 - (c : ℕ)) := by rw [Fin.card_Ioi, two_mul]

/-- Sharp columnwise crossing bound on `(G.columnCrossings c).card`. -/
theorem card_columnCrossings_le (c : Fin n) :
    (G.columnCrossings c).card ≤ min (min (2 * (c : ℕ)) (2 * (n - 1 - (c : ℕ)))) (n - 2) :=
  le_min (le_min (G.card_columnCrossings_le_two_mul_val c)
    (G.card_columnCrossings_le_two_mul_rev c)) (G.card_columnCrossings_le_sub_two c)

/-- The leftmost column `0` of any grid diagram contains no planar crossings. -/
@[simp] theorem columnCrossings_zero (hn : 0 < n) : G.columnCrossings ⟨0, hn⟩ = ∅ := by
  rw [← Finset.card_eq_zero, ← Nat.le_zero_eq]
  simpa using G.card_columnCrossings_le_two_mul_val ⟨0, hn⟩

/-- The rightmost column `Fin.last m` of `G : GridDiagram (m + 1)` contains no crossings. -/
@[simp] theorem columnCrossings_last {m : ℕ} (G : GridDiagram (m + 1)) :
    G.columnCrossings (Fin.last m) = ∅ := by
  rw [← Finset.card_eq_zero, ← Nat.le_zero_eq]
  simpa using G.card_columnCrossings_le_two_mul_rev (Fin.last m)

/-- The rightmost column `n - 1` of any nonempty `n × n` grid diagram contains no crossings. -/
theorem columnCrossings_sub_one (hn : 0 < n) :
    G.columnCrossings ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = ∅ := by
  rw [← Finset.card_eq_zero, ← Nat.le_zero_eq]
  simpa using G.card_columnCrossings_le_two_mul_rev ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- No planar crossing lies in the leftmost column `0` of a nonempty grid diagram. -/
@[simp] theorem not_isCrossing_zero_left (hn : 0 < n) (r : Fin n) :
    ¬ G.IsCrossing (⟨0, hn⟩, r) := by
  rw [← mem_columnCrossings, columnCrossings_zero]; exact Finset.notMem_empty r

/-- No planar crossing lies in the rightmost column `Fin.last m` of an `(m + 1) × (m + 1)` grid. -/
@[simp] theorem not_isCrossing_last_left {m : ℕ} (G : GridDiagram (m + 1)) (r : Fin (m + 1)) :
    ¬ G.IsCrossing (Fin.last m, r) := by
  rw [← mem_columnCrossings, columnCrossings_last]; exact Finset.notMem_empty r

/-- No planar crossing lies in the bottom row `0` of a nonempty grid diagram. -/
@[simp] theorem not_isCrossing_zero_right (hn : 0 < n) (c : Fin n) :
    ¬ G.IsCrossing (c, ⟨0, hn⟩) := by
  intro h; apply G.transpose.not_isCrossing_zero_left hn c
  rw [isCrossing_iff] at h ⊢; simpa [transpose_O, transpose_X] using h.symm

/-- No planar crossing lies in the top row `Fin.last m` of an `(m + 1) × (m + 1)` grid. -/
@[simp] theorem not_isCrossing_last_right {m : ℕ} (G : GridDiagram (m + 1)) (c : Fin (m + 1)) :
    ¬ G.IsCrossing (c, Fin.last m) := by
  intro h; apply G.transpose.not_isCrossing_last_left c
  rw [isCrossing_iff] at h ⊢; simpa [transpose_O, transpose_X] using h.symm

/-- Universal quadratic crossing bound: `G.crossings.card ≤ n * (n - 2) / 2`. -/
theorem card_crossings_le : G.crossings.card ≤ n * (n - 2) / 2 := by
  rw [← G.sum_card_columnCrossings, ← sum_min_crossing_bound n]
  exact Finset.sum_le_sum fun c _ ↦ G.card_columnCrossings_le c

/-- Every grid diagram of size `n ≤ 2` has `0` planar crossings. -/
theorem card_crossings_eq_zero_of_le_two (hn : n ≤ 2) : G.crossings.card = 0 := by
  have hle := G.card_crossings_le
  have hsub : n - 2 = 0 := by omega
  rw [hsub] at hle; simpa using hle

/-- Every `3 × 3` grid diagram has at most `1` planar crossing. -/
theorem card_crossings_le_one_of_three (G : GridDiagram 3) : G.crossings.card ≤ 1 :=
  G.card_crossings_le

end CrossingBounds

/-! ### Extremal even-size bipartite grid diagrams -/

private def bipartiteOFun (m : ℕ) (c : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if (c : ℕ) < m then m - 1 - (c : ℕ) else 3 * m - 1 - (c : ℕ),
    by have := c.isLt; split_ifs <;> omega⟩

private def bipartiteXFun (m : ℕ) (c : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if (c : ℕ) < m then m + (c : ℕ) else (c : ℕ) - m, by have := c.isLt; split_ifs <;> omega⟩

private theorem bipartiteOFun_involutive (m : ℕ) : Function.Involutive (bipartiteOFun m) :=
  fun c ↦ by have := c.isLt; ext; simp only [bipartiteOFun]; split_ifs <;> omega

private theorem bipartiteXFun_involutive (m : ℕ) : Function.Involutive (bipartiteXFun m) :=
  fun c ↦ by have := c.isLt; ext; simp only [bipartiteXFun]; split_ifs <;> omega

/-- The explicit extremal bipartite grid diagram $B_m$ of even size `2 * m` (`m : ℕ`), whose
`O`-marking and `X`-marking permutations are involutions defined by
`O_m(c) = m - 1 - c` (`c < m`), `3 * m - 1 - c` (`c ≥ m`), and
`X_m(c) = m + c` (`c < m`), `c - m` (`c ≥ m`), achieving the maximal crossing count
`2 * m * (m - 1) = (2 * m) * (2 * m - 2) / 2`. -/
def bipartite (m : ℕ) : GridDiagram (2 * m) where
  O := ⟨(bipartiteOFun_involutive m).toPerm⟩
  X := ⟨(bipartiteXFun_involutive m).toPerm⟩
  disjoint c := by
    have := c.isLt; intro h; have hv := congrArg Fin.val h
    change (if (c : ℕ) < m then m - 1 - (c : ℕ) else 3 * m - 1 - (c : ℕ)) =
      (if (c : ℕ) < m then m + (c : ℕ) else (c : ℕ) - m) at hv
    split_ifs at hv <;> omega

/-- Value of the $O$-marking row `(bipartite m).O c` as a natural number. -/
@[simp, grind =] theorem val_bipartite_O (m : ℕ) (c : Fin (2 * m)) :
    ((bipartite m).O c : ℕ) = if (c : ℕ) < m then m - 1 - (c : ℕ) else 3 * m - 1 - (c : ℕ) :=
  (rfl)

/-- Value of the $X$-marking row `(bipartite m).X c` as a natural number. -/
@[simp, grind =] theorem val_bipartite_X (m : ℕ) (c : Fin (2 * m)) :
    ((bipartite m).X c : ℕ) = if (c : ℕ) < m then m + (c : ℕ) else (c : ℕ) - m :=
  (rfl)

/-- Pointwise evaluation of `(bipartite m).O c` for `c < m`. -/
theorem val_bipartite_O_of_lt {m : ℕ} {c : Fin (2 * m)} (hc : (c : ℕ) < m) :
    ((bipartite m).O c : ℕ) = m - 1 - (c : ℕ) := by simp [hc]

/-- Pointwise evaluation of `(bipartite m).O c` for `m ≤ c`. -/
theorem val_bipartite_O_of_le {m : ℕ} {c : Fin (2 * m)} (hc : m ≤ (c : ℕ)) :
    ((bipartite m).O c : ℕ) = 3 * m - 1 - (c : ℕ) := by simp [Nat.not_lt.mpr hc]

/-- Pointwise evaluation of `(bipartite m).X c` for `c < m`. -/
theorem val_bipartite_X_of_lt {m : ℕ} {c : Fin (2 * m)} (hc : (c : ℕ) < m) :
    ((bipartite m).X c : ℕ) = m + (c : ℕ) := by simp [hc]

/-- Pointwise evaluation of `(bipartite m).X c` for `m ≤ c`. -/
theorem val_bipartite_X_of_le {m : ℕ} {c : Fin (2 * m)} (hc : m ≤ (c : ℕ)) :
    ((bipartite m).X c : ℕ) = (c : ℕ) - m := by simp [Nat.not_lt.mpr hc]

/-- The $O$-marking permutation of `bipartite m` is involutive (equal to its transpose). -/
@[simp] theorem bipartite_O_transpose (m : ℕ) : (bipartite m).O.transpose = (bipartite m).O := by
  refine GridState.ext fun r ↦ (bipartite m).O.toPerm.injective ?_
  rw [GridState.apply_transpose_apply]; have := r.isLt; ext
  simp only [val_bipartite_O]; split_ifs <;> omega

/-- The $X$-marking permutation of `bipartite m` is involutive (equal to its transpose). -/
@[simp] theorem bipartite_X_transpose (m : ℕ) : (bipartite m).X.transpose = (bipartite m).X := by
  refine GridState.ext fun r ↦ (bipartite m).X.toPerm.injective ?_
  rw [GridState.apply_transpose_apply]; have := r.isLt; ext
  simp only [val_bipartite_X]; split_ifs <;> omega

/-- Exact characterization of planar crossings in `GridDiagram.bipartite m`. -/
theorem isCrossing_bipartite_iff (m : ℕ) (c r : Fin (2 * m)) :
    (bipartite m).IsCrossing (c, r) ↔
      if (c : ℕ) < m then m - (c : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) < m + (c : ℕ)
      else (c : ℕ) - m + 1 ≤ (r : ℕ) ∧ (r : ℕ) < 3 * m - 1 - (c : ℕ) := by
  have := c.isLt; have := r.isLt
  rw [isCrossing_iff, bipartite_O_transpose, bipartite_X_transpose, mem_uIoo, mem_uIoo]
  simp only [Fin.lt_def, val_bipartite_O, val_bipartite_X]; split_ifs <;> omega

/-- Every column `c` of `GridDiagram.bipartite m` realizes the columnwise crossing upper bound. -/
theorem card_columnCrossings_bipartite (m : ℕ) (c : Fin (2 * m)) :
    ((bipartite m).columnCrossings c).card =
      if (c : ℕ) < m then 2 * (c : ℕ) else 2 * (2 * m - 1 - (c : ℕ)) := by
  have hc := c.isLt; rw [← Finset.card_image_of_injective _ Fin.val_injective]
  by_cases hcm : (c : ℕ) < m
  · simp only [hcm, ↓reduceIte]
    have heq : ((bipartite m).columnCrossings c).image Fin.val =
        Finset.Ico (m - (c : ℕ)) (m + (c : ℕ)) := by
      ext k; simp only [Finset.mem_image, mem_columnCrossings, isCrossing_bipartite_iff, hcm,
        ↓reduceIte, Finset.mem_Ico]
      exact ⟨fun ⟨r, hr, hkr⟩ ↦ hkr ▸ hr, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
    rw [heq, Nat.card_Ico]; omega
  · simp only [hcm, ↓reduceIte]
    have heq : ((bipartite m).columnCrossings c).image Fin.val =
        Finset.Ico ((c : ℕ) - m + 1) (3 * m - 1 - (c : ℕ)) := by
      ext k; simp only [Finset.mem_image, mem_columnCrossings, isCrossing_bipartite_iff, hcm,
        ↓reduceIte, Finset.mem_Ico]
      exact ⟨fun ⟨r, hr, hkr⟩ ↦ hkr ▸ hr, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
    rw [heq, Nat.card_Ico]; omega

/-- `GridDiagram.bipartite m` of size `2 * m` has `2 * m * (m - 1)` planar crossings. -/
@[simp, grind =] theorem card_crossings_bipartite (m : ℕ) :
    (bipartite m).crossings.card = 2 * m * (m - 1) := by
  rw [← sum_card_columnCrossings]; simp_rw [card_columnCrossings_bipartite]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < m then 2 * k else 2 * (2 * m - 1 - k)) (2 * m)]
  have hsplit : Finset.range (2 * m) = Finset.Ico 0 m ∪ Finset.Ico m (2 * m) := by
    rw [Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) (by omega)]
  rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 m (2 * m))]
  have h1 : ∑ k ∈ Finset.Ico 0 m, (if k < m then 2 * k else 2 * (2 * m - 1 - k)) =
      ∑ k ∈ Finset.range m, 2 * k := by
    rw [← Finset.range_eq_Ico]
    exact Finset.sum_congr rfl fun k hk ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h
  have h2 : ∑ k ∈ Finset.Ico m (2 * m), (if k < m then 2 * k else 2 * (2 * m - 1 - k)) =
      ∑ j ∈ Finset.range m, 2 * j := by
    refine Finset.sum_bij (fun k _ ↦ 2 * m - 1 - k)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨2 * m - 1 - j, by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega,
        by rw [Finset.mem_range] at hj; omega⟩)
      fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_Ico] at hk; omega
  rw [h1, h2, ← two_mul, ← Finset.mul_sum, Finset.sum_range_id]
  rcases m with _ | k
  · simp
  · obtain ⟨d, hd⟩ := (Nat.even_mul_succ_self k).two_dvd
    rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k, hd, Nat.mul_div_right d Nat.two_pos]
    calc 2 * (2 * d) = 2 * (k * (k + 1)) := by rw [← hd]
      _ = 2 * (k + 1) * k := by ring

/-- Sharpness of the universal quadratic crossing bound at every even grid size `2 * m`:
`(bipartite m).crossings.card = 2 * m * (2 * m - 2) / 2`. -/
theorem card_crossings_bipartite_eq_div (m : ℕ) :
    (bipartite m).crossings.card = 2 * m * (2 * m - 2) / 2 := by
  rw [card_crossings_bipartite]
  have hsub : 2 * m - 2 = 2 * (m - 1) := by omega
  rw [hsub, Nat.mul_left_comm (2 * m) 2 (m - 1), Nat.mul_div_right _ Nat.two_pos]

/-! ### Small-grid classification in sizes `2`, `3`, and `4` -/

private theorem movesTo_relabelRows_finRotate_pow {n : ℕ} (G : GridDiagram n) :
    ∀ k : ℕ, G.MovesTo (G.relabelRows (finRotate n ^ k))
  | 0 => by rw [pow_zero, Equiv.Perm.one_def, relabelRows_refl]
  | k + 1 => by
    have htr : (finRotate n ^ k).trans (finRotate n) = finRotate n ^ (k + 1) := by
      rw [pow_succ']; rfl
    rw [← htr, ← relabelRows_relabelRows]
    exact (movesTo_relabelRows_finRotate_pow G k).trans (cyclicRows_movesTo _)

private theorem movesTo_relabelColumns_finRotate_pow {n : ℕ} (G : GridDiagram n) :
    ∀ k : ℕ, G.MovesTo (G.relabelColumns (finRotate n ^ k))
  | 0 => by rw [pow_zero, Equiv.Perm.one_def, relabelColumns_refl]
  | k + 1 => by
    have htr : (finRotate n ^ k).trans (finRotate n) = finRotate n ^ (k + 1) := by
      rw [pow_succ']; rfl
    rw [← htr, ← relabelColumns_relabelColumns]
    exact (movesTo_relabelColumns_finRotate_pow G k).trans (cyclicColumns_movesTo _)

private theorem exists_O_zero_of_pos {m : ℕ} (G : GridDiagram (m + 1)) (s : Fin (m + 1)) :
    ∃ G₁ : GridDiagram (m + 1), G.MovesTo G₁ ∧ G₁.O 0 = 0 ∧
      (G.X s = finRotate (m + 1) (G.O s) → G₁.X 0 = finRotate (m + 1) 0) := by
  let k_col : ℕ := m + 1 - (s : ℕ)
  let D₁ := G.relabelColumns (finRotate (m + 1) ^ k_col)
  have hm₁ : G.MovesTo D₁ := movesTo_relabelColumns_finRotate_pow G k_col
  have hs0 : (finRotate (m + 1) ^ k_col).symm 0 = s := by
    apply (finRotate (m + 1) ^ k_col).injective
    rw [Equiv.apply_symm_apply, Fin.ext_iff, Fin.coe_finRotate_pow]; have := s.isLt
    have hadd : (s : ℕ) + k_col = m + 1 := by omega
    rw [hadd, Nat.mod_self, Fin.val_zero]
  let r₀ := D₁.O 0
  let k_row : ℕ := m + 1 - (r₀ : ℕ)
  let G₁ := D₁.relabelRows (finRotate (m + 1) ^ k_row)
  have hm₂ : D₁.MovesTo G₁ := movesTo_relabelRows_finRotate_pow D₁ k_row
  have hr0 : (finRotate (m + 1) ^ k_row) r₀ = 0 := by
    rw [Fin.ext_iff, Fin.coe_finRotate_pow]; have := r₀.isLt
    have hadd : (r₀ : ℕ) + k_row = m + 1 := by omega
    rw [hadd, Nat.mod_self, Fin.val_zero]
  refine ⟨G₁, hm₁.trans hm₂, hr0, fun hs ↦ ?_⟩
  change (finRotate (m + 1) ^ k_row) (G.X ((finRotate (m + 1) ^ k_col).symm 0)) =
    finRotate (m + 1) 0
  rw [hs0, hs]
  have hcomm : Commute (finRotate (m + 1) ^ k_row) (finRotate (m + 1)) :=
    (Commute.self_pow _ k_row).symm
  change ((finRotate (m + 1) ^ k_row) * finRotate (m + 1)) (G.O s) = finRotate (m + 1) 0
  have hr₀_eq : r₀ = G.O s := by change G.O ((finRotate (m + 1) ^ k_col).symm 0) = G.O s; rw [hs0]
  rw [hcomm.eq, Equiv.Perm.mul_apply, ← hr₀_eq, hr0]

private theorem destabilize_zero_of_O_zero_X_zero {m : ℕ} (G : GridDiagram (m + 2))
    (hO0 : G.O 0 = 0) (hX0 : G.X 0 = 1) (hX1 : G.X 1 = 0) (hO1 : G.O 1 ≠ 1) :
    ∃ H : GridDiagram (m + 1), G.MovesTo H := by
  have hc0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
  have hs0 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
  obtain ⟨hO, hhO⟩ := GridState.exists_insertPoint_eq (y := G.O)
    (hc0.symm ▸ hO0 : G.O (0 : Fin (m + 1)).castSucc = 0)
  obtain ⟨hX, hhX⟩ := GridState.exists_insertPoint_eq (y := G.X)
    (hs0.symm ▸ hX1 : G.X (0 : Fin (m + 1)).succ = 0)
  have hdisj (i : Fin (m + 1)) : hO i ≠ hX i := by
    intro hi; rcases eq_or_ne i 0 with rfl | hi0
    · have hp1 : G.O 1 = (0 : Fin (m + 2)).succAbove (hO 0) := by
        rw [← hs0, ← hhO, ← Fin.succAbove_castSucc_self (0 : Fin (m + 1)),
          GridState.insertPoint_apply_succAbove]
      have hp2 : G.X 0 = (0 : Fin (m + 2)).succAbove (hX 0) := by
        have hsub : ((0 : Fin (m + 1)).succ).succAbove (0 : Fin (m + 1)) = (0 : Fin (m + 2)) :=
          Fin.succAbove_succ_self (0 : Fin (m + 1))
        rw [← hsub, ← hhX]
        exact GridState.insertPoint_apply_succAbove hX (0 : Fin (m + 1)).succ 0 0
      exact hO1 (by rw [hp1, hi, ← hp2, hX0])
    · have hpos : 0 < i := Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv)
      have hs_eq : (0 : Fin (m + 1)).castSucc.succAbove i = (0 : Fin (m + 1)).succ.succAbove i := by
        rw [Fin.succAbove_castSucc_of_le _ _ hpos.le, Fin.succAbove_succ_of_lt _ _ hpos]
      apply G.disjoint ((0 : Fin (m + 1)).castSucc.succAbove i)
      rw [← hhO, GridState.insertPoint_apply_succAbove, hs_eq, ← hhX,
        GridState.insertPoint_apply_succAbove, hi]
  let H : GridDiagram (m + 1) := ⟨hO, hX, hdisj⟩
  have hstab : G = H.stabilizeX (0 : Fin (m + 1)).castSucc 0 0 :=
    GridDiagram.ext (by rw [stabilizeX_O]; exact hhO.symm)
      (by rw [stabilizeX_castSucc_X]; exact hhX.symm)
  exact ⟨H, hstab ▸ H.movesTo_stabilizeX_castSucc 0 0⟩

private theorem movesTo_unknot_swapMarkings : (unknot 0).swapMarkings.MovesTo (unknot 0) := by
  have heq : (unknot 0).swapMarkings.toGridLink = (unknot 0).toGridLink := by
    rw [← GridLink.reverse_toGridLink, toGridLink_unknot, GridLink.reverse_unknot]
  exact ((unknot 0).swapMarkings.toGridLink_eq_iff_movesTo).mp heq

/-- Every `2 × 2` grid diagram is move-equivalent to the standard `2 × 2` unknot grid `unknot 0`. -/
theorem movesTo_unknot_of_two (G : GridDiagram 2) : G.MovesTo (unknot 0) := by
  rcases GridState.eq_equivPerm_symm_one_or_eq_equivPerm_symm_swap G.O with hO | hO <;>
    rcases GridState.eq_equivPerm_symm_one_or_eq_equivPerm_symm_swap G.X with hX | hX
  · exact (G.disjoint 0 (by rw [hO, hX])).elim
  · have hG : G = unknot 0 := by rw [unknot_zero]; exact GridDiagram.ext hO hX
    rw [hG]
  · have hG : G = (unknot 0).swapMarkings := by rw [unknot_zero]; exact GridDiagram.ext hO hX
    exact hG ▸ movesTo_unknot_swapMarkings
  · exact (G.disjoint 0 (by rw [hO, hX])).elim

/-- Every `2 × 2` grid diagram presents `GridLink.unknot`. -/
@[simp, grind =] theorem toGridLink_of_two (G : GridDiagram 2) : G.toGridLink = GridLink.unknot :=
  by rw [← toGridLink_unknot 0, G.toGridLink_eq_iff_movesTo]; exact G.movesTo_unknot_of_two

/-- Every `3 × 3` grid diagram represents a single-component knot. -/
@[simp] theorem isKnot_of_three (G : GridDiagram 3) : G.IsKnot := by
  have hle := G.two_mul_componentCount_le
  have hne : G.componentCount ≠ 0 := by simp
  rw [isKnot_def]; omega

/-- Every `3 × 3` grid diagram is move-equivalent to the standard `2 × 2` unknot grid `unknot 0`. -/
theorem movesTo_unknot_of_three (G : GridDiagram 3) : G.MovesTo (unknot 0) := by
  have aux {D : GridDiagram 3} (hD : D.X 0 = finRotate 3 (D.O 0)) : D.MovesTo (unknot 0) := by
    obtain ⟨G₁, hm₁, hO0, hX0'⟩ := exists_O_zero_of_pos D 0
    have hX0 : G₁.X 0 = 1 := hX0' hD
    have hnon0 (b : Fin 3) : G₁.ColumnsNoninterleaving 0 b :=
      G₁.columnsNoninterleaving_of_X_eq_finRotate_O (by rw [hO0, hX0]; decide) b
    have step : ∃ G₂ : GridDiagram 3, G₁.MovesTo G₂ ∧ G₂.O 0 = 0 ∧ G₂.X 0 = 1 ∧ G₂.X 1 = 0 := by
      let t := G₁.X.transpose 0
      have ht : G₁.X t = 0 := G₁.X.apply_transpose_apply 0
      have ht0 : t ≠ 0 := fun h ↦ by rw [h, hX0] at ht; exact absurd ht (by decide)
      have htcases : t = 1 ∨ t = 2 := by revert ht0; generalize t = x; fin_cases x <;> decide
      rcases htcases with h1 | h2
      · exact ⟨G₁, .refl G₁, hO0, hX0, h1 ▸ ht⟩
      · let K := (G₁.swapColumns 2 0).relabelColumns (finRotate 3)
        have hms : G₁.MovesTo (G₁.swapColumns 2 0) := by
          have hrot : finRotate 3 2 = 0 := by decide
          simpa [hrot] using G₁.movesTo_swapColumns 2
            (by rw [hrot, columnsNoninterleaving_comm]; exact hnon0 2)
        have h2t : G₁.X 2 = 0 := h2 ▸ ht
        refine ⟨K, hms.trans (cyclicColumns_movesTo _), ?_, ?_, ?_⟩ <;>
          simp only [K, relabelColumns_O_apply, relabelColumns_X_apply, swapColumns_O,
            swapColumns_X, GridState.swapColumns_apply]
        · rw [show Equiv.swap (2 : Fin 3) 0 ((finRotate 3).symm 0) = 0 by decide, hO0]
        · rw [show Equiv.swap (2 : Fin 3) 0 ((finRotate 3).symm 0) = 0 by decide, hX0]
        · rw [show Equiv.swap (2 : Fin 3) 0 ((finRotate 3).symm 1) = 2 by decide, h2t]
    obtain ⟨G₂, hm₂, h2O0, h2X0, h2X1⟩ := step
    have last3 {f : GridState 3} {a b : Fin 3} (hab : a ≠ b) (h0 : f a = 0) (h1 : f b = 1)
        (c : Fin 3) (hca : c ≠ a) (hcb : c ≠ b) : f c = 2 := by
      have ne0 : f c ≠ 0 := fun h ↦ hca (f.toPerm.injective (h.trans h0.symm))
      have ne1 : f c ≠ 1 := fun h ↦ hcb (f.toPerm.injective (h.trans h1.symm))
      revert ne0 ne1; generalize f c = y; clear hab h0 h1 hca hcb; fin_cases y <;> decide
    have h2O1_ne : G₂.O 1 ≠ 1 := fun hO1 ↦ G₂.disjoint 2
      ((last3 (by decide) h2O0 hO1 2 (by decide) (by decide)).trans
        (last3 (by decide) h2X1 h2X0 2 (by decide) (by decide)).symm)
    obtain ⟨H, hmH⟩ := destabilize_zero_of_O_zero_X_zero G₂ h2O0 h2X0 h2X1 h2O1_ne
    exact hm₁.trans (hm₂.trans (hmH.trans (movesTo_unknot_of_two H)))
  have hadj : G.X 0 = finRotate 3 (G.O 0) ∨ G.O 0 = finRotate 3 (G.X 0) := by
    have hd := G.disjoint 0; revert hd; generalize G.O 0 = o, G.X 0 = x
    fin_cases o <;> fin_cases x <;> decide
  rcases hadj with h1 | h2
  · exact aux h1
  · have hm : G.MovesTo (unknot 0).swapMarkings := by
      simpa only [swapMarkings_swapMarkings] using (aux (D := G.swapMarkings) h2).swapMarkings
    exact hm.trans movesTo_unknot_swapMarkings

/-- Every `3 × 3` grid diagram presents `GridLink.unknot`. -/
@[simp, grind =] theorem toGridLink_of_three (G : GridDiagram 3) : G.toGridLink = GridLink.unknot :=
  by rw [← toGridLink_unknot 0, G.toGridLink_eq_iff_movesTo]; exact G.movesTo_unknot_of_three

private theorem isKnot_four_exists_adjacent {G : GridDiagram 4} (hG : G.IsKnot) :
    ∃ s : Fin 4, G.X s = finRotate 4 (G.O s) ∨ G.O s = finRotate 4 (G.X s) := by
  by_contra h; push Not at h
  have hsq (c : Fin 4) : G.X c = (finRotate 4 ^ 2) (G.O c) := by
    have key : ∀ o x : Fin 4,
        o ≠ x → x ≠ finRotate 4 o → o ≠ finRotate 4 x → x = (finRotate 4 ^ 2) o := by decide
    exact key (G.O c) (G.X c) (G.disjoint c) (h c).1 (h c).2
  have hperm : G.componentPerm = G.O.toPerm⁻¹ * (finRotate 4 ^ 2)⁻¹ * G.O.toPerm := by
    ext c
    have h1 : G.X (G.componentPerm c) = G.O c := G.X_componentPerm_apply c
    have h2 : G.X ((G.O.toPerm⁻¹ * (finRotate 4 ^ 2)⁻¹ * G.O.toPerm) c) = G.O c := by
      rw [hsq]; simp [Equiv.Perm.mul_apply]
    exact congrArg Fin.val (G.X.toPerm.injective (h1.trans h2.symm))
  have htorus : (finRotate 4 ^ 2)⁻¹ = (torusLink 1 1).componentPerm := by
    rw [componentPerm_torusLink]
  have hcnt : G.componentCount = 2 := by
    rw [componentCount_def, componentCycleType_def, hperm, htorus, mul_assoc,
      show G.O.toPerm⁻¹ * ((torusLink 1 1).componentPerm * G.O.toPerm) =
        G.O.toPerm⁻¹ * (torusLink 1 1).componentPerm * G.O.toPerm⁻¹⁻¹ by simp [mul_assoc],
      Equiv.Perm.cycleType_conj, ← componentCycleType_def, ← componentCount_def,
      componentCount_torusLink_one_one]
  exact absurd (hcnt.symm.trans (G.isKnot_def.mp hG)) (by decide)

/-- Every single-component `4 × 4` knot grid diagram is move-equivalent to `unknot 0`. -/
theorem IsKnot.movesTo_unknot_of_four {G : GridDiagram 4} (hG : G.IsKnot) :
    G.MovesTo (unknot 0) := by
  have aux {D : GridDiagram 4} (hDK : D.IsKnot) {s : Fin 4}
      (hDs : D.X s = finRotate 4 (D.O s)) : D.MovesTo (unknot 0) := by
    obtain ⟨G₁, hm₁, hO0, hX0'⟩ := exists_O_zero_of_pos D s
    have hX0 : G₁.X 0 = 1 := hX0' hDs
    have step : ∃ G₂ : GridDiagram 4, G₁.MovesTo G₂ ∧ G₂.O 0 = 0 ∧ G₂.X 0 = 1 ∧ G₂.X 1 = 0 := by
      let t := G₁.X.transpose 0
      have ht : G₁.X t = 0 := G₁.X.apply_transpose_apply 0
      have ht0 : t ≠ 0 := fun h ↦ by rw [h, hX0] at ht; exact absurd ht (by decide)
      have hnon0 (b : Fin 4) : G₁.ColumnsNoninterleaving 0 b :=
        G₁.columnsNoninterleaving_of_X_eq_finRotate_O (by rw [hO0, hX0]; decide) b
      have htcases : t = 1 ∨ t = 2 ∨ t = 3 := by
        revert ht0; generalize t = x; fin_cases x <;> decide
      rcases htcases with h1 | h2 | h3
      · exact ⟨G₁, .refl G₁, hO0, hX0, h1 ▸ ht⟩
      · let K := (G₁.swapColumns 0 1).relabelColumns (finRotate 4 ^ 3)
        have hms : G₁.MovesTo (G₁.swapColumns 0 1) := by
          simpa [show finRotate 4 0 = 1 by decide] using
            G₁.movesTo_swapColumns 0 (hnon0 (finRotate 4 0))
        have h2t : G₁.X 2 = 0 := h2 ▸ ht
        refine ⟨K, hms.trans (movesTo_relabelColumns_finRotate_pow _ 3), ?_, ?_, ?_⟩ <;>
          simp only [K, relabelColumns_O_apply, relabelColumns_X_apply, swapColumns_O,
            swapColumns_X, GridState.swapColumns_apply]
        · rw [show Equiv.swap (0 : Fin 4) 1 ((finRotate 4 ^ 3).symm 0) = 0 by decide, hO0]
        · rw [show Equiv.swap (0 : Fin 4) 1 ((finRotate 4 ^ 3).symm 0) = 0 by decide, hX0]
        · rw [show Equiv.swap (0 : Fin 4) 1 ((finRotate 4 ^ 3).symm 1) = 2 by decide, h2t]
      · let K := (G₁.swapColumns 3 0).relabelColumns (finRotate 4)
        have hms : G₁.MovesTo (G₁.swapColumns 3 0) := by
          have hrot : finRotate 4 3 = 0 := by decide
          simpa [hrot] using G₁.movesTo_swapColumns 3
            (by rw [hrot, columnsNoninterleaving_comm]; exact hnon0 3)
        have h3t : G₁.X 3 = 0 := h3 ▸ ht
        refine ⟨K, hms.trans (cyclicColumns_movesTo _), ?_, ?_, ?_⟩ <;>
          simp only [K, relabelColumns_O_apply, relabelColumns_X_apply, swapColumns_O,
            swapColumns_X, GridState.swapColumns_apply]
        · rw [show Equiv.swap (3 : Fin 4) 0 ((finRotate 4).symm 0) = 0 by decide, hO0]
        · rw [show Equiv.swap (3 : Fin 4) 0 ((finRotate 4).symm 0) = 0 by decide, hX0]
        · rw [show Equiv.swap (3 : Fin 4) 0 ((finRotate 4).symm 1) = 3 by decide, h3t]
    obtain ⟨G₂, hm₂, h2O0, h2X0, h2X1⟩ := step
    have h2K : G₂.IsKnot := (hm₁.trans hm₂).isKnot_iff.mpr hDK
    have h2O1_ne : G₂.O 1 ≠ 1 := by
      intro hO1
      have hc0 : G₂.componentPerm 0 = 1 := G₂.componentPerm_apply_eq_iff.mpr (h2X1.trans h2O0.symm)
      have hc1 : G₂.componentPerm 1 = 0 := G₂.componentPerm_apply_eq_iff.mpr (h2X0.trans hO1.symm)
      obtain ⟨k, hk⟩ := h2K.exists_pow_componentPerm_apply_eq 0 2
      have hmod (m : ℕ) : (G₂.componentPerm ^ m) 0 = 0 ∨ (G₂.componentPerm ^ m) 0 = 1 := by
        induction m with
        | zero => exact .inl rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact ih.elim (fun h ↦ .inr (by rw [h, hc0])) (fun h ↦ .inl (by rw [h, hc1]))
      rcases hmod k with h0 | h1 <;> [exact absurd (hk ▸ h0) (by decide);
        exact absurd (hk ▸ h1) (by decide)]
    obtain ⟨H, hmH⟩ := destabilize_zero_of_O_zero_X_zero G₂ h2O0 h2X0 h2X1 h2O1_ne
    exact hm₁.trans (hm₂.trans (hmH.trans (movesTo_unknot_of_three H)))
  obtain ⟨s, hs | hs⟩ := isKnot_four_exists_adjacent hG
  · exact aux hG hs
  · have hm : G.MovesTo (unknot 0).swapMarkings := by
      simpa only [swapMarkings_swapMarkings] using
        (aux (D := G.swapMarkings) (by simpa using hG) hs).swapMarkings
    exact hm.trans movesTo_unknot_swapMarkings

/-- Every single-component `4 × 4` knot grid diagram presents `GridLink.unknot`. -/
theorem IsKnot.toGridLink_of_four {G : GridDiagram 4} (hG : G.IsKnot) :
    G.toGridLink = GridLink.unknot := by
  rw [← toGridLink_unknot 0, G.toGridLink_eq_iff_movesTo]; exact hG.movesTo_unknot_of_four

end GridDiagram

/-! ### Grid-number classification and exact invariants of Hopf and `(2, 2k + 1)` torus links -/

namespace GridLink

/-- The unknot has exact grid number `2`. -/
@[simp, grind =] theorem gridNumber_unknot : unknot.gridNumber = 2 := by
  have hle : unknot.gridNumber ≤ 2 := by
    rw [← GridDiagram.toGridLink_unknot 0]; exact gridNumber_toGridLink_le (GridDiagram.unknot 0)
  exact le_antisymm hle (two_le_gridNumber_of_ne_empty fun h ↦ not_isKnot_empty (h ▸ isKnot_unknot))

/-- A grid link has grid number `2` if and only if it is `GridLink.unknot`. -/
@[simp, grind =] theorem gridNumber_eq_two_iff {L : GridLink} : L.gridNumber = 2 ↔ L = unknot := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gridNumber_unknot⟩
  have hex : ∃ G : GridDiagram L.gridNumber, G.toGridLink = L := L.exists_gridDiagram_gridNumber
  rw [h] at hex; obtain ⟨G, rfl⟩ := hex; exact G.toGridLink_of_two

/-- No grid link has grid number `3`: every `3 × 3` grid diagram presents `unknot`. -/
theorem gridNumber_ne_three (L : GridLink) : L.gridNumber ≠ 3 := by
  intro h
  have hex : ∃ G : GridDiagram L.gridNumber, G.toGridLink = L := L.exists_gridDiagram_gridNumber
  rw [h] at hex; obtain ⟨G, rfl⟩ := hex
  rw [G.toGridLink_of_three, gridNumber_unknot] at h; exact absurd h (by decide)

/-- Every nontrivial grid link (`L ≠ empty` and `L ≠ unknot`) has grid number at least `4`. -/
theorem four_le_gridNumber_of_ne_empty_of_ne_unknot {L : GridLink}
    (h0 : L ≠ empty) (hU : L ≠ unknot) : 4 ≤ L.gridNumber := by
  have := two_le_gridNumber_of_ne_empty h0; have := mt gridNumber_eq_two_iff.mp hU
  have := L.gridNumber_ne_three; omega

/-- Every nontrivial grid knot (`L.IsKnot` and `L ≠ unknot`) has grid number at least `5`. -/
theorem IsKnot.five_le_gridNumber_of_ne_unknot {L : GridLink} (hL : L.IsKnot) (hU : L ≠ unknot) :
    5 ≤ L.gridNumber := by
  have h0 : L ≠ empty := fun h ↦ not_isKnot_empty (h ▸ hL)
  have hge4 := four_le_gridNumber_of_ne_empty_of_ne_unknot h0 hU
  have hne4 : L.gridNumber ≠ 4 := by
    intro h4
    have hex : ∃ G : GridDiagram L.gridNumber, G.toGridLink = L := L.exists_gridDiagram_gridNumber
    rw [h4] at hex; obtain ⟨G, rfl⟩ := hex
    exact hU (((isKnot_toGridLink G).mp hL).toGridLink_of_four)
  omega

/-- The Hopf grid link `(GridDiagram.torusLink 1 1).toGridLink` has `2` components. -/
theorem componentCount_toGridLink_torusLink_one_one :
    (GridDiagram.torusLink 1 1).toGridLink.componentCount = 2 := by
  rw [componentCount_toGridLink, GridDiagram.componentCount_torusLink_one_one]

/-- The standard `4 × 4` Hopf grid link `(torusLink 1 1).toGridLink` has grid number `4`. -/
@[simp, grind =] theorem gridNumber_toGridLink_torusLink_one_one :
    (GridDiagram.torusLink 1 1).toGridLink.gridNumber = 4 := by
  have hle : (GridDiagram.torusLink 1 1).toGridLink.gridNumber ≤ 4 :=
    gridNumber_toGridLink_le (GridDiagram.torusLink 1 1)
  have hge := two_mul_componentCount_le_gridNumber (GridDiagram.torusLink 1 1).toGridLink
  rw [componentCount_toGridLink_torusLink_one_one] at hge; omega

/-- For every `k ≥ 1`, the `(2, 2k + 1)` torus grid knot is distinct from `GridLink.unknot`. -/
theorem toGridLink_torusLink_one_two_mul_ne_unknot {k : ℕ} (hk : 1 ≤ k) :
    (GridDiagram.torusLink 1 (2 * k)).toGridLink ≠ unknot := by
  have h0 : (GridDiagram.torusLink 1 (2 * 0)).toGridLink = unknot := by
    rw [mul_zero, GridDiagram.torusLink_zero_right, GridDiagram.toGridLink_unknot]
  rw [← h0]; exact fun h ↦ absurd (injective_toGridLink_torusLink_one_two_mul h) (by omega)

/-- For every `k ≥ 1`, the `(2, 2k + 1)` torus grid knot has grid number at least `5`. -/
theorem five_le_gridNumber_toGridLink_torusLink_one_two_mul {k : ℕ} (hk : 1 ≤ k) :
    5 ≤ (GridDiagram.torusLink 1 (2 * k)).toGridLink.gridNumber :=
  (isKnot_toGridLink_torusLink_one_two_mul k).five_le_gridNumber_of_ne_unknot
    (toGridLink_torusLink_one_two_mul_ne_unknot hk)

/-- For every `k : ℕ`, the `(2, 2k + 1)` torus grid knot has grid number at most `2 * k + 3`. -/
theorem gridNumber_toGridLink_torusLink_one_two_mul_le (k : ℕ) :
    (GridDiagram.torusLink 1 (2 * k)).toGridLink.gridNumber ≤ 2 * k + 3 :=
  (gridNumber_toGridLink_le (GridDiagram.torusLink 1 (2 * k))).trans_eq (by omega)

/-- For every `k ≥ 1`, the `(2, 2k + 1)` torus grid knot has grid unknotting number at least `1`. -/
theorem one_le_unknottingNumber_toGridLink_torusLink_one_two_mul {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (GridDiagram.torusLink 1 (2 * k)).toGridLink.unknottingNumber :=
  Order.one_le_iff_ne_zero.mpr
    (mt unknottingNumber_eq_zero_iff.mp (toGridLink_torusLink_one_two_mul_ne_unknot hk))

/-- For `1 ≤ k`, `(torusLink 1 (2 * k)).toGridLink.unknottingNumber ∈ Set.Icc 1 k`. -/
theorem unknottingNumber_toGridLink_torusLink_one_two_mul_mem_Icc {k : ℕ} (hk : 1 ≤ k) :
    (GridDiagram.torusLink 1 (2 * k)).toGridLink.unknottingNumber ∈ Set.Icc 1 (k : ℕ∞) :=
  ⟨one_le_unknottingNumber_toGridLink_torusLink_one_two_mul hk,
    unknottingNumber_toGridLink_torusLink_one_two_mul_le k⟩

/-- The trefoil grid knot `(GridDiagram.torusLink 1 2).toGridLink` has exact grid number `5`. -/
@[simp, grind =] theorem gridNumber_toGridLink_torusLink_one_two :
    (GridDiagram.torusLink 1 2).toGridLink.gridNumber = 5 :=
  le_antisymm (by simpa using gridNumber_toGridLink_torusLink_one_two_mul_le 1)
    (by simpa using five_le_gridNumber_toGridLink_torusLink_one_two_mul (k := 1) le_rfl)

/-! ### Non-vacuity and separation witnesses -/

/-- `GridLink` is nontrivial: `gridNumber` separates `unknot` (`2`) from the trefoil (`5`). -/
instance instNontrivial : Nontrivial GridLink :=
  ⟨unknot, (GridDiagram.torusLink 1 2).toGridLink, fun h ↦ by
    have hg := congrArg gridNumber h
    rw [gridNumber_unknot, gridNumber_toGridLink_torusLink_one_two] at hg
    exact absurd hg (by decide)⟩

/-- Explicit witness of four pairwise distinct grid links realizing exact grid numbers `0`, `2`,
`4`, and `5`, together with finite zero (`0`), finite nonzero (`1`), and infinite (`⊤`) grid
unknotting numbers. -/
theorem exists_gridNumber_separation_witnesses :
    ∃ L₀ L₂ L₄ L₅ : GridLink, L₀.gridNumber = 0 ∧
      L₂.gridNumber = 2 ∧ L₂.IsKnot ∧ L₂.unknottingNumber = 0 ∧
      L₄.gridNumber = 4 ∧ ¬ L₄.IsKnot ∧ L₄.unknottingNumber = ⊤ ∧
      L₅.gridNumber = 5 ∧ L₅.IsKnot ∧ L₅.unknottingNumber = 1 :=
  ⟨empty, unknot, (GridDiagram.torusLink 1 1).toGridLink, (GridDiagram.torusLink 1 2).toGridLink,
    gridNumber_empty, gridNumber_unknot, isKnot_unknot, unknottingNumber_unknot,
    gridNumber_toGridLink_torusLink_one_one,
    (isKnot_toGridLink _).not.mpr GridDiagram.not_isKnot_torusLink_one_one,
    unknottingNumber_toGridLink_torusLink_one_one, gridNumber_toGridLink_torusLink_one_two,
    (isKnot_toGridLink _).mpr GridDiagram.isKnot_torusLink_one_two,
    unknottingNumber_toGridLink_torusLink_one_two⟩

end GridLink

/-- Explicit witness on `4 × 4` grids separating the minimum crossing count (`0` on `unknot 2`)
from the sharp quadratic upper bound (`4` on `bipartite 2`). -/
theorem GridDiagram.exists_four_crossing_extremes :
    ∃ G₀ G₄ : GridDiagram 4, G₀.crossings.card = 0 ∧ G₄.crossings.card = 4 := by
  refine ⟨GridDiagram.unknot 2, GridDiagram.bipartite 2, ?_, GridDiagram.card_crossings_bipartite 2⟩
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro ⟨c, r⟩
  simp only [GridDiagram.mem_crossings, GridDiagram.isCrossing_iff, mem_uIoo,
    GridState.transpose_apply, GridDiagram.unknot_O_toPerm, GridDiagram.unknot_X_toPerm]
  revert c r; decide

end TauCeti
