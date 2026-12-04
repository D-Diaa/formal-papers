module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Combinatorial Complexes: Foundations, Subcomplexes, Isomorphisms, and Canonical Embeddings

Formalizes combinatorial complexes (Hajij et al. 2023), rank-graded cell filtrations (`rankCells`),
combinatorial dimension (`dim`), node-zero-ranked complexes (`IsNodeZeroRanked`), subcomplexes
(`IsSubcomplex`), vertex-bijection isomorphisms (`Iso`), and canonical embeddings from sets
(`discrete`), simple graphs (`SimpleGraph.toCombinatorialComplex`), hypergraphs
(`Hypergraph.toCombinatorialComplex`), and abstract simplicial complexes
(`AbstractSimplicialComplex.toCombinatorialComplex`).

## Main declarations

- `CombinatorialComplex`, `CombinatorialComplex.instSetLike`, `CombinatorialComplex.ext`,
  `CombinatorialComplex.ext_of_mem_iff`: core structure, `SetLike` on `Set S × ℕ`, extensionality.
- `CombinatorialComplex.rankCells`, `CombinatorialComplex.pairwiseDisjoint_rankCells`,
  `CombinatorialComplex.iUnion_rankCells`: rank-`r` cell fibers and partition of `cells`.
- `CombinatorialComplex.dim`, `CombinatorialComplex.rank_image_nonempty`,
  `CombinatorialComplex.bddAbove_rank_image_of_finite`, `CombinatorialComplex.bddAbove_rank_image`,
  `CombinatorialComplex.bddAbove_rank_image_of_le`, `CombinatorialComplex.rank_le_dim`,
  `CombinatorialComplex.dim_le_of_forall_rank_le`,
  `CombinatorialComplex.exists_mem_cells_rank_eq_dim`,
  `CombinatorialComplex.dim_eq_of_le_of_exists`,
  `CombinatorialComplex.rankCells_eq_empty_of_dim_lt`.
- `CombinatorialComplex.IsNodeZeroRanked`, `CombinatorialComplex.IsSubcomplex`,
  `CombinatorialComplex.IsSubcomplex.refl`, `CombinatorialComplex.IsSubcomplex.trans`,
  `CombinatorialComplex.IsSubcomplex.antisymm`,
  `CombinatorialComplex.IsSubcomplex.rankCells_subset`,
  `CombinatorialComplex.IsSubcomplex.dim_le`.
- `CombinatorialComplex.Iso`, `CombinatorialComplex.Iso.refl`, `CombinatorialComplex.Iso.symm`,
  `CombinatorialComplex.Iso.trans`, `CombinatorialComplex.Iso.dim_eq`.
- `CombinatorialComplex.discrete`, `CombinatorialComplex.ofEdgeFamily`,
  `SimpleGraph.toCombinatorialComplex`, `Hypergraph.toCombinatorialComplex`,
  `Hypergraph.toCombinatorialComplex_cells_of_hasNonemptyEdges`,
  `AbstractSimplicialComplex.toCombinatorialComplex`.
-/

public section

/-- A *combinatorial complex* on vertex type `S` consists of a family `cells` of nonempty subsets
of `S` containing every singleton `{s}`, together with an order-preserving rank function
`rank : Set S → ℕ` guarded to `0` outside `cells`. -/
@[ext]
structure CombinatorialComplex (S : Type*) where
  /-- The underlying family of nonempty cell subsets of `S`. -/
  cells : Set (Set S)
  /-- Every cell is nonempty. -/
  nonempty_of_mem_cells : ∀ ⦃x : Set S⦄, x ∈ cells → x.Nonempty
  /-- Every singleton `{s}` is a cell. -/
  singleton_mem_cells : ∀ s : S, {s} ∈ cells
  /-- The rank function assigning a natural-number rank to each cell (and `0` off `cells`). -/
  rank : Set S → ℕ
  /-- Sets outside `cells` have totalized rank `0`. -/
  rank_eq_zero_of_notMem : ∀ ⦃x : Set S⦄, x ∉ cells → rank x = 0
  /-- The rank function is order-preserving with respect to cell inclusion. -/
  rank_mono : ∀ ⦃x y : Set S⦄, x ∈ cells → y ∈ cells → x ⊆ y → rank x ≤ rank y

namespace CombinatorialComplex

section Core

variable {S : Type*}

instance instSetLike : SetLike (CombinatorialComplex S) (Set S × ℕ) where
  coe CC := {p : Set S × ℕ | p.1 ∈ CC.cells ∧ CC.rank p.1 = p.2}
  coe_injective CC₁ CC₂ h := by
    dsimp only at h
    have hmem : ∀ x r, (x ∈ CC₁.cells ∧ CC₁.rank x = r) ↔ (x ∈ CC₂.cells ∧ CC₂.rank x = r) :=
      fun x r ↦ Set.ext_iff.mp h (x, r)
    have hcells : CC₁.cells = CC₂.cells :=
      Set.ext fun x ↦ ⟨fun hx ↦ ((hmem x _).mp ⟨hx, rfl⟩).1, fun hx ↦ ((hmem x _).mpr ⟨hx, rfl⟩).1⟩
    refine CombinatorialComplex.ext hcells (funext fun x ↦ ?_)
    by_cases hx : x ∈ CC₁.cells
    · exact ((hmem x _).mp ⟨hx, rfl⟩).2.symm
    · rw [CC₁.rank_eq_zero_of_notMem hx, CC₂.rank_eq_zero_of_notMem (hcells ▸ hx)]

/-- Membership of a ranked cell `(x, r)` in `CC`. -/
@[simp, grind =] theorem mem_iff {CC : CombinatorialComplex S} {p : Set S × ℕ} :
    p ∈ CC ↔ p.1 ∈ CC.cells ∧ CC.rank p.1 = p.2 := Iff.rfl

/-- Extensionality for combinatorial complexes from cell membership and rank agreement on cells. -/
theorem ext_of_mem_iff {CC₁ CC₂ : CombinatorialComplex S}
    (hcells : ∀ x : Set S, x ∈ CC₁.cells ↔ x ∈ CC₂.cells)
    (hrank : ∀ x ∈ CC₁.cells, CC₁.rank x = CC₂.rank x) : CC₁ = CC₂ := by
  refine CombinatorialComplex.ext (Set.ext hcells) (funext fun x ↦ ?_)
  by_cases hx : x ∈ CC₁.cells
  · exact hrank x hx
  · rw [CC₁.rank_eq_zero_of_notMem hx, CC₂.rank_eq_zero_of_notMem (mt (hcells x).mpr hx)]

/-- The set `CC.rankCells r` of cells of rank `r` in `CC`. -/
@[expose] def rankCells (CC : CombinatorialComplex S) (r : ℕ) : Set (Set S) :=
  {x ∈ CC.cells | CC.rank x = r}

/-- Definitional unfolding of `CombinatorialComplex.rankCells`. -/
lemma rankCells_def (CC : CombinatorialComplex S) (r : ℕ) :
    CC.rankCells r = {x ∈ CC.cells | CC.rank x = r} := rfl

/-- Membership characterization for `CC.rankCells r`. -/
@[simp, grind =] theorem mem_rankCells_iff {CC : CombinatorialComplex S} {r : ℕ} {x : Set S} :
    x ∈ CC.rankCells r ↔ x ∈ CC.cells ∧ CC.rank x = r := Iff.rfl

/-- Every rank-`r` cell belongs to `CC.cells`. -/
theorem rankCells_subset_cells (CC : CombinatorialComplex S) (r : ℕ) :
    CC.rankCells r ⊆ CC.cells := fun _ h ↦ h.1

/-- Distinct rank fibers `CC.rankCells r₁` and `CC.rankCells r₂` are disjoint. -/
theorem disjoint_rankCells (CC : CombinatorialComplex S) {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint (CC.rankCells r₁) (CC.rankCells r₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)

/-- The family `CC.rankCells : ℕ → Set (Set S)` is pairwise disjoint. -/
theorem pairwiseDisjoint_rankCells (CC : CombinatorialComplex S) :
    Pairwise fun r₁ r₂ ↦ Disjoint (CC.rankCells r₁) (CC.rankCells r₂) :=
  fun _ _ hne ↦ CC.disjoint_rankCells hne

/-- The union of `CC.rankCells r` over all `r : ℕ` equals `CC.cells`. -/
theorem iUnion_rankCells (CC : CombinatorialComplex S) :
    (⋃ r : ℕ, CC.rankCells r) = CC.cells := by
  ext x; simp only [Set.mem_iUnion, mem_rankCells_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨CC.rank x, hx, rfl⟩⟩

/-- The combinatorial dimension `dim CC := sSup (CC.rank '' CC.cells)` of `CC`. -/
@[expose] noncomputable def dim (CC : CombinatorialComplex S) : ℕ := sSup (CC.rank '' CC.cells)

/-- Definitional unfolding of `CombinatorialComplex.dim`. -/
lemma dim_def (CC : CombinatorialComplex S) : CC.dim = sSup (CC.rank '' CC.cells) := rfl

/-- When `S` is nonempty, `CC.rank '' CC.cells` is nonempty. -/
theorem rank_image_nonempty [Nonempty S] (CC : CombinatorialComplex S) :
    (CC.rank '' CC.cells).Nonempty := by
  obtain ⟨s⟩ := ‹Nonempty S›; exact ⟨CC.rank {s}, ⟨{s}, CC.singleton_mem_cells s, rfl⟩⟩

/-- If `CC.cells` is finite, then `CC.rank '' CC.cells` is bounded above. -/
theorem bddAbove_rank_image_of_finite {CC : CombinatorialComplex S} (hfin : CC.cells.Finite) :
    BddAbove (CC.rank '' CC.cells) := (hfin.image CC.rank).bddAbove

/-- On a finite vertex type `S`, `CC.rank '' CC.cells` is bounded above. -/
theorem bddAbove_rank_image [Finite S] (CC : CombinatorialComplex S) :
    BddAbove (CC.rank '' CC.cells) := bddAbove_rank_image_of_finite (Set.toFinite CC.cells)

/-- If every cell of `CC` has rank at most `n`, then `CC.rank '' CC.cells` is bounded above. -/
theorem bddAbove_rank_image_of_le {CC : CombinatorialComplex S} {n : ℕ}
    (h : ∀ x ∈ CC.cells, CC.rank x ≤ n) : BddAbove (CC.rank '' CC.cells) :=
  ⟨n, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩

/-- When `CC.rank '' CC.cells` is bounded above, every cell `x ∈ CC.cells` has `CC.rank x ≤ CC.dim`.
-/
theorem rank_le_dim {CC : CombinatorialComplex S} (hBdd : BddAbove (CC.rank '' CC.cells))
    {x : Set S} (hx : x ∈ CC.cells) : CC.rank x ≤ CC.dim :=
  le_csSup hBdd (Set.mem_image_of_mem CC.rank hx)

/-- If every cell of `CC` has rank at most `n`, then `CC.dim ≤ n`. -/
theorem dim_le_of_forall_rank_le {CC : CombinatorialComplex S} {n : ℕ}
    (h : ∀ x ∈ CC.cells, CC.rank x ≤ n) : CC.dim ≤ n := by
  by_cases hne : CC.cells.Nonempty
  · exact csSup_le (hne.image CC.rank) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [dim_def, hne]

/-- When `S` is nonempty and `CC.rank '' CC.cells` is bounded above, `CC.dim` is attained. -/
theorem exists_mem_cells_rank_eq_dim [Nonempty S] {CC : CombinatorialComplex S}
    (hBdd : BddAbove (CC.rank '' CC.cells)) : ∃ x ∈ CC.cells, CC.rank x = CC.dim := by
  simpa [dim_def] using Nat.sSup_mem CC.rank_image_nonempty hBdd

/-- If every cell of `CC` has rank at most `n` and some cell has rank `n`, then `CC.dim = n`. -/
theorem dim_eq_of_le_of_exists {CC : CombinatorialComplex S} {n : ℕ}
    (hle : ∀ x ∈ CC.cells, CC.rank x ≤ n) (hex : ∃ x ∈ CC.cells, CC.rank x = n) :
    CC.dim = n := by
  refine le_antisymm (dim_le_of_forall_rank_le hle) ?_
  obtain ⟨x, hx, hrx⟩ := hex; exact hrx ▸ rank_le_dim (bddAbove_rank_image_of_le hle) hx

/-- When `CC.rank '' CC.cells` is bounded above, `CC.rankCells r` is empty for `r > CC.dim`. -/
theorem rankCells_eq_empty_of_dim_lt {CC : CombinatorialComplex S}
    (hBdd : BddAbove (CC.rank '' CC.cells)) {r : ℕ} (hr : CC.dim < r) :
    CC.rankCells r = ∅ := by
  ext x; simp only [mem_rankCells_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hx hrx ↦ absurd (hrx ▸ rank_le_dim hBdd hx) (Nat.not_le_of_gt hr)

/-- A combinatorial complex `CC` is *node-zero-ranked* if every singleton `{s}` has rank `0`. -/
@[expose] def IsNodeZeroRanked (CC : CombinatorialComplex S) : Prop := ∀ s : S, CC.rank {s} = 0

/-- Definitional unfolding of `CombinatorialComplex.IsNodeZeroRanked`. -/
lemma isNodeZeroRanked_def (CC : CombinatorialComplex S) :
    CC.IsNodeZeroRanked ↔ ∀ s : S, CC.rank {s} = 0 := Iff.rfl

/-- Logical characterization of `CombinatorialComplex.IsNodeZeroRanked`. -/
@[simp, grind =] theorem isNodeZeroRanked_iff {CC : CombinatorialComplex S} :
    CC.IsNodeZeroRanked ↔ ∀ s : S, CC.rank {s} = 0 := Iff.rfl

/-- In a node-zero-ranked complex `CC`, every singleton `{s}` lies in `CC.rankCells 0`. -/
theorem singleton_mem_rankCells_zero {CC : CombinatorialComplex S} (h : CC.IsNodeZeroRanked)
    (s : S) : {s} ∈ CC.rankCells 0 := ⟨CC.singleton_mem_cells s, h s⟩

/-- `CC₁` is a *subcomplex* of `CC₂` if `CC₁.cells ⊆ CC₂.cells` and `CC₁.rank = CC₂.rank` on
`CC₁.cells`. -/
@[expose] def IsSubcomplex (CC₁ CC₂ : CombinatorialComplex S) : Prop :=
  CC₁.cells ⊆ CC₂.cells ∧ ∀ x ∈ CC₁.cells, CC₁.rank x = CC₂.rank x

/-- Definitional unfolding of `CombinatorialComplex.IsSubcomplex`. -/
lemma isSubcomplex_def (CC₁ CC₂ : CombinatorialComplex S) : IsSubcomplex CC₁ CC₂ ↔
    CC₁.cells ⊆ CC₂.cells ∧ ∀ x ∈ CC₁.cells, CC₁.rank x = CC₂.rank x := Iff.rfl

/-- Logical characterization of `CombinatorialComplex.IsSubcomplex`. -/
@[grind =] theorem isSubcomplex_iff {CC₁ CC₂ : CombinatorialComplex S} : IsSubcomplex CC₁ CC₂ ↔
    CC₁.cells ⊆ CC₂.cells ∧ ∀ x ∈ CC₁.cells, CC₁.rank x = CC₂.rank x := Iff.rfl

/-- `IsSubcomplex CC₁ CC₂` is equivalent to inclusion of their `SetLike` ranked-cell carriers. -/
theorem isSubcomplex_iff_coe_subset {CC₁ CC₂ : CombinatorialComplex S} :
    IsSubcomplex CC₁ CC₂ ↔ (CC₁ : Set (Set S × ℕ)) ⊆ (CC₂ : Set (Set S × ℕ)) := by
  refine ⟨fun ⟨hsub, hrank⟩ ⟨x, r⟩ ⟨hx, hrx⟩ ↦ ⟨hsub hx, (hrank x hx).symm.trans hrx⟩, fun h ↦ ?_⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hp : (x, CC₁.rank x) ∈ (CC₁ : Set (Set S × ℕ)) := ⟨hx, rfl⟩; exact (h hp).1
  · have hp : (x, CC₁.rank x) ∈ (CC₁ : Set (Set S × ℕ)) := ⟨hx, rfl⟩; exact (h hp).2.symm

/-- Subcomplex inclusion is reflexive. -/
theorem IsSubcomplex.refl (CC : CombinatorialComplex S) : IsSubcomplex CC CC :=
  ⟨Set.Subset.rfl, fun _ _ ↦ rfl⟩

/-- Subcomplex inclusion is transitive. -/
theorem IsSubcomplex.trans {CC₁ CC₂ CC₃ : CombinatorialComplex S}
    (h₁₂ : IsSubcomplex CC₁ CC₂) (h₂₃ : IsSubcomplex CC₂ CC₃) : IsSubcomplex CC₁ CC₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun x hx ↦ (h₁₂.2 x hx).trans (h₂₃.2 x (h₁₂.1 hx))⟩

/-- Subcomplex inclusion is antisymmetric. -/
theorem IsSubcomplex.antisymm {CC₁ CC₂ : CombinatorialComplex S}
    (h₁₂ : IsSubcomplex CC₁ CC₂) (h₂₁ : IsSubcomplex CC₂ CC₁) : CC₁ = CC₂ :=
  ext_of_mem_iff (fun _ ↦ ⟨fun h ↦ h₁₂.1 h, fun h ↦ h₂₁.1 h⟩) h₁₂.2

/-- If `IsSubcomplex CC₁ CC₂`, then `CC₁.rankCells r ⊆ CC₂.rankCells r` for every `r`. -/
theorem IsSubcomplex.rankCells_subset {CC₁ CC₂ : CombinatorialComplex S}
    (h : IsSubcomplex CC₁ CC₂) (r : ℕ) : CC₁.rankCells r ⊆ CC₂.rankCells r :=
  fun x ⟨hx, hrx⟩ ↦ ⟨h.1 hx, (h.2 x hx).symm.trans hrx⟩

/-- If `IsSubcomplex CC₁ CC₂` and `CC₂.rank '' CC₂.cells` is bounded above, then
`CC₁.dim ≤ CC₂.dim`. -/
theorem IsSubcomplex.dim_le {CC₁ CC₂ : CombinatorialComplex S}
    (h : IsSubcomplex CC₁ CC₂) (hBdd : BddAbove (CC₂.rank '' CC₂.cells)) :
    CC₁.dim ≤ CC₂.dim :=
  dim_le_of_forall_rank_le fun x hx ↦ (h.2 x hx).trans_le (rank_le_dim hBdd (h.1 hx))

/-- `IsSubcomplex CC₁ CC₂` preserves and reflects `IsNodeZeroRanked`. -/
theorem IsSubcomplex.isNodeZeroRanked_iff {CC₁ CC₂ : CombinatorialComplex S}
    (h : IsSubcomplex CC₁ CC₂) : CC₁.IsNodeZeroRanked ↔ CC₂.IsNodeZeroRanked :=
  ⟨fun h₁ s ↦ (h.2 {s} (CC₁.singleton_mem_cells s)).symm.trans (h₁ s),
    fun h₂ s ↦ (h.2 {s} (CC₁.singleton_mem_cells s)).trans (h₂ s)⟩

end Core

/-! ### Isomorphisms -/

section Iso

variable {S₁ S₂ S₃ : Type*}

/-- An *isomorphism* between combinatorial complexes `CC₁` and `CC₂` is a vertex bijection
`toEquiv : S₁ ≃ S₂` inducing a bijection on cells and preserving cell ranks. -/
@[ext]
structure Iso (CC₁ : CombinatorialComplex S₁) (CC₂ : CombinatorialComplex S₂) where
  /-- The underlying bijection on vertices. -/
  toEquiv : S₁ ≃ S₂
  /-- The induced subset image maps `CC₁.cells` onto `CC₂.cells`. -/
  map_cells' : Set.image toEquiv '' CC₁.cells = CC₂.cells
  /-- The vertex bijection preserves cell ranks on `CC₁.cells`. -/
  map_rank' : ∀ ⦃x : Set S₁⦄, x ∈ CC₁.cells → CC₂.rank (toEquiv '' x) = CC₁.rank x

namespace Iso

/-- The induced subset image of `CC₁.cells` under `φ.toEquiv` equals `CC₂.cells`. -/
@[simp] theorem map_cells {CC₁ : CombinatorialComplex S₁} {CC₂ : CombinatorialComplex S₂}
    (φ : Iso CC₁ CC₂) : Set.image φ.toEquiv '' CC₁.cells = CC₂.cells := φ.map_cells'

/-- A subset `x ⊆ S₁` belongs to `CC₁.cells` iff `φ.toEquiv '' x` belongs to `CC₂.cells`. -/
@[simp, grind =] theorem mem_cells_image_iff {CC₁ : CombinatorialComplex S₁}
    {CC₂ : CombinatorialComplex S₂} (φ : Iso CC₁ CC₂) (x : Set S₁) :
    φ.toEquiv '' x ∈ CC₂.cells ↔ x ∈ CC₁.cells := by
  rw [← φ.map_cells]
  refine ⟨fun ⟨x', hx', heq⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rwa [← φ.toEquiv.injective.image_injective heq]

/-- `φ.toEquiv` preserves ranks on all subsets `x : Set S₁`. -/
@[simp] theorem rank_image_eq {CC₁ : CombinatorialComplex S₁} {CC₂ : CombinatorialComplex S₂}
    (φ : Iso CC₁ CC₂) (x : Set S₁) : CC₂.rank (φ.toEquiv '' x) = CC₁.rank x := by
  by_cases hx : x ∈ CC₁.cells
  · exact φ.map_rank' hx
  · rw [CC₂.rank_eq_zero_of_notMem (mt (φ.mem_cells_image_iff x).mp hx),
      CC₁.rank_eq_zero_of_notMem hx]

/-- The image of `CC₁.rankCells r` under `φ.toEquiv` equals `CC₂.rankCells r`. -/
@[simp]
theorem image_rankCells {CC₁ : CombinatorialComplex S₁} {CC₂ : CombinatorialComplex S₂}
    (φ : Iso CC₁ CC₂) (r : ℕ) : Set.image φ.toEquiv '' CC₁.rankCells r = CC₂.rankCells r := by
  ext y; simp only [Set.mem_image, mem_rankCells_iff]
  constructor
  · rintro ⟨x, ⟨hx, hrx⟩, rfl⟩
    exact ⟨(φ.mem_cells_image_iff x).mpr hx, (φ.rank_image_eq x).trans hrx⟩
  · rintro ⟨hy, hry⟩
    have hy' : y ∈ CC₂.cells := hy; rw [← φ.map_cells] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨x, ⟨hx, (φ.rank_image_eq x).symm.trans hry⟩, rfl⟩

/-- The identity isomorphism on `CC`. -/
@[expose] def refl (CC : CombinatorialComplex S₁) : Iso CC CC where
  toEquiv := Equiv.refl S₁
  map_cells' := by simp
  map_rank' _ _ := by simp

/-- The inverse of a combinatorial complex isomorphism `φ : Iso CC₁ CC₂`. -/
@[expose] def symm {CC₁ : CombinatorialComplex S₁} {CC₂ : CombinatorialComplex S₂}
    (φ : Iso CC₁ CC₂) : Iso CC₂ CC₁ where
  toEquiv := φ.toEquiv.symm
  map_cells' := by
    ext x; simp only [Set.mem_image]
    refine ⟨?_, fun hx ↦ ⟨φ.toEquiv '' x, (φ.mem_cells_image_iff x).mpr hx, by ext s; simp⟩⟩
    rintro ⟨y, hy, rfl⟩; rw [← φ.map_cells] at hy; obtain ⟨x', hx', rfl⟩ := hy; simpa using hx'
  map_rank' y hy := by
    have hinv : φ.toEquiv '' (φ.toEquiv.symm '' y) = y := by ext s; simp
    rw [← φ.map_rank' ((φ.mem_cells_image_iff _).mp (hinv.symm ▸ hy)), hinv]

/-- Composition of combinatorial complex isomorphisms. -/
@[expose] def trans {CC₁ : CombinatorialComplex S₁} {CC₂ : CombinatorialComplex S₂}
    {CC₃ : CombinatorialComplex S₃} (φ : Iso CC₁ CC₂) (ψ : Iso CC₂ CC₃) : Iso CC₁ CC₃ where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_cells' := by
    rw [← ψ.map_cells, ← φ.map_cells]; ext z; simp only [Set.mem_image]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨φ.toEquiv '' x, ⟨x, hx, rfl⟩,
        Set.image_image ψ.toEquiv φ.toEquiv x⟩,
      by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx,
        (Set.image_image ψ.toEquiv φ.toEquiv x).symm⟩⟩
  map_rank' x hx := by
    have himg : (φ.toEquiv.trans ψ.toEquiv) '' x = ψ.toEquiv '' (φ.toEquiv '' x) :=
      (Set.image_image ψ.toEquiv φ.toEquiv x).symm
    rw [himg, ψ.map_rank' ((φ.mem_cells_image_iff x).mpr hx), φ.map_rank' hx]

/-- Isomorphic combinatorial complexes have equal dimensions. -/
theorem dim_eq {CC₁ : CombinatorialComplex S₁} {CC₂ : CombinatorialComplex S₂}
    (φ : Iso CC₁ CC₂) : CC₁.dim = CC₂.dim := by
  have himg : CC₁.rank '' CC₁.cells = CC₂.rank '' CC₂.cells := by
    rw [← φ.map_cells]; ext r; simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨φ.toEquiv '' x, ⟨x, hx, rfl⟩, h ▸ φ.rank_image_eq x⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h ▸ (φ.rank_image_eq x).symm⟩⟩
  rw [dim_def, dim_def, himg]

/-- Isomorphisms preserve and reflect `IsNodeZeroRanked`. -/
theorem isNodeZeroRanked_iff {CC₁ : CombinatorialComplex S₁} {CC₂ : CombinatorialComplex S₂}
    (φ : Iso CC₁ CC₂) : CC₁.IsNodeZeroRanked ↔ CC₂.IsNodeZeroRanked :=
  ⟨fun h₁ s₂ ↦ by have h : φ.toEquiv '' {φ.toEquiv.symm s₂} = {s₂} := by simp
                  rw [← h, φ.rank_image_eq, h₁],
   fun h₂ s₁ ↦ by have h : φ.toEquiv '' {s₁} = {φ.toEquiv s₁} := by simp
                  rw [← φ.rank_image_eq {s₁}, h, h₂]⟩

end Iso

end Iso

/-! ### Discrete Combinatorial Complex and Edge-Family Construction -/

section DiscreteAndEdgeFamily

variable {S V : Type*}

/-- The *discrete combinatorial complex* on `S`, whose cells are the singletons `{s}` with rank
`0`. -/
@[expose] def discrete (S : Type*) : CombinatorialComplex S where
  cells := Set.range (fun s : S ↦ ({s} : Set S))
  nonempty_of_mem_cells := by rintro _ ⟨s, rfl⟩; exact ⟨s, rfl⟩
  singleton_mem_cells s := ⟨s, rfl⟩
  rank _ := 0
  rank_eq_zero_of_notMem _ _ := rfl
  rank_mono _ _ _ _ _ := le_rfl

/-- The cells of `discrete S` are precisely the singletons `{s}`. -/
@[simp] theorem discrete_cells (S : Type*) :
    (discrete S).cells = Set.range (fun s : S ↦ ({s} : Set S)) := rfl

/-- Every set has rank `0` in `discrete S`. -/
@[simp] theorem discrete_rank (S : Type*) (x : Set S) : (discrete S).rank x = 0 := rfl

/-- Characterization of cell membership in `discrete S`. -/
@[grind =] theorem mem_discrete_cells_iff {x : Set S} :
    x ∈ (discrete S).cells ↔ ∃ s : S, x = {s} := by simp [discrete_cells, eq_comm]

/-- `discrete S` is node-zero-ranked. -/
theorem isNodeZeroRanked_discrete (S : Type*) : (discrete S).IsNodeZeroRanked := fun _ ↦ rfl

/-- `discrete S` has combinatorial dimension `0`. -/
@[simp] theorem discrete_dim (S : Type*) : (discrete S).dim = 0 :=
  le_antisymm (dim_le_of_forall_rank_le fun _ _ ↦ le_rfl) (Nat.zero_le _)

/-- `discrete S` is a subcomplex of `CC` if and only if `CC` is node-zero-ranked. -/
theorem isSubcomplex_discrete_iff {CC : CombinatorialComplex S} :
    IsSubcomplex (discrete S) CC ↔ CC.IsNodeZeroRanked := by
  refine ⟨fun h s ↦ (h.2 {s} ⟨s, rfl⟩).symm, fun h ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨s, rfl⟩; exact CC.singleton_mem_cells s
  · rintro _ ⟨s, rfl⟩; exact (h s).symm

/-- Canonical `1`-dimensional combinatorial complex generated by a family `E : Set (Set V)` of
subsets, with rank `0` on singletons and rank `1` on nontrivial subsets `e ∈ E`. -/
@[expose] noncomputable def ofEdgeFamily (E : Set (Set V)) : CombinatorialComplex V where
  cells := Set.range (fun v : V ↦ ({v} : Set V)) ∪ {e ∈ E | e.Nonempty}
  nonempty_of_mem_cells := by
    rintro x (⟨v, rfl⟩ | ⟨_, hne⟩); exacts [⟨v, rfl⟩, hne]
  singleton_mem_cells v := Or.inl ⟨v, rfl⟩
  rank x := by classical exact if x ∈ E ∧ x.Nontrivial then 1 else 0
  rank_eq_zero_of_notMem x hx := by
    classical
    split_ifs with h
    · exact absurd (Or.inr ⟨h.1, h.2.nonempty⟩) hx
    · rfl
  rank_mono {x y} hx hy hxy := by
    classical
    split_ifs with hx_e hy_e hy_e
    · exact le_rfl
    · have hy_nt : y.Nontrivial := hx_e.2.mono hxy
      rcases hy with ⟨v, rfl⟩ | ⟨hyE, _⟩
      · exact absurd hy_nt Set.not_nontrivial_singleton
      · exact absurd ⟨hyE, hy_nt⟩ hy_e
    · exact Nat.zero_le _
    · exact Nat.zero_le _

/-- Definitional description of the cells of `ofEdgeFamily E`. -/
theorem ofEdgeFamily_cells (E : Set (Set V)) :
    (ofEdgeFamily E).cells = Set.range (fun v : V ↦ ({v} : Set V)) ∪ {e ∈ E | e.Nonempty} := rfl

/-- Every singleton `{v}` has rank `0` in `ofEdgeFamily E`. -/
@[simp]
theorem ofEdgeFamily_rank_singleton (E : Set (Set V)) (v : V) :
    (ofEdgeFamily E).rank {v} = 0 := by
  classical
  change (if ({v} : Set V) ∈ E ∧ ({v} : Set V).Nontrivial then 1 else 0) = 0
  split_ifs with h
  · exact absurd h.2 Set.not_nontrivial_singleton
  · rfl

/-- Every nontrivial subset `e ∈ E` has rank `1` in `ofEdgeFamily E`. -/
@[simp]
theorem ofEdgeFamily_rank_of_nontrivial {E : Set (Set V)} {e : Set V}
    (he : e ∈ E) (hnt : e.Nontrivial) : (ofEdgeFamily E).rank e = 1 := by
  classical
  change (if e ∈ E ∧ e.Nontrivial then 1 else 0) = 1
  split_ifs with h
  · rfl
  · exact absurd ⟨he, hnt⟩ h

/-- `ofEdgeFamily E` has combinatorial dimension at most `1`. -/
theorem ofEdgeFamily_dim_le_one (E : Set (Set V)) : (ofEdgeFamily E).dim ≤ 1 := by
  refine dim_le_of_forall_rank_le fun x _ ↦ ?_
  classical
  change (if x ∈ E ∧ x.Nontrivial then 1 else 0) ≤ 1
  split_ifs <;> omega

/-- Inclusion of edge families `E₁ ⊆ E₂` induces a subcomplex inclusion. -/
theorem isSubcomplex_ofEdgeFamily_mono {E₁ E₂ : Set (Set V)} (hE : E₁ ⊆ E₂) :
    IsSubcomplex (ofEdgeFamily E₁) (ofEdgeFamily E₂) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hx with ⟨v, rfl⟩ | ⟨he, hne⟩; exacts [Or.inl ⟨v, rfl⟩, Or.inr ⟨hE he, hne⟩]
  · rcases hx with ⟨v, rfl⟩ | ⟨he, _⟩
    · rw [ofEdgeFamily_rank_singleton, ofEdgeFamily_rank_singleton]
    · by_cases hnt : x.Nontrivial
      · rw [ofEdgeFamily_rank_of_nontrivial he hnt, ofEdgeFamily_rank_of_nontrivial (hE he) hnt]
      · classical
        change (if x ∈ E₁ ∧ x.Nontrivial then 1 else 0) =
          (if x ∈ E₂ ∧ x.Nontrivial then 1 else 0)
        split_ifs with h₁ h₂ h₂ <;> first | rfl | exact absurd h₁.2 hnt | exact absurd h₂.2 hnt

end DiscreteAndEdgeFamily

end CombinatorialComplex

/-! ### Canonical Embeddings from Graphs, Hypergraphs, and Simplicial Complexes -/

namespace SimpleGraph

variable {V : Type*}

/-- Canonical combinatorial complex associated with a simple graph `G : SimpleGraph V`. -/
@[expose] noncomputable def toCombinatorialComplex (G : SimpleGraph V) : CombinatorialComplex V :=
  CombinatorialComplex.ofEdgeFamily {e : Set V | ∃ u v, G.Adj u v ∧ e = {u, v}}

/-- Characterization of cell membership in `G.toCombinatorialComplex`. -/
@[simp, grind =]
theorem mem_toCombinatorialComplex_cells_iff {G : SimpleGraph V} {x : Set V} :
    x ∈ G.toCombinatorialComplex.cells ↔ (∃ v, x = {v}) ∨ (∃ u v, G.Adj u v ∧ x = {u, v}) := by
  simp only [toCombinatorialComplex, CombinatorialComplex.ofEdgeFamily_cells, Set.mem_union,
    Set.mem_range, eq_comm, Set.mem_ofPred_eq]
  exact or_congr_right ⟨fun h ↦ h.1, fun ⟨u, v, hadj, heq⟩ ↦
    ⟨⟨u, v, hadj, heq⟩, heq ▸ ⟨u, Set.mem_insert u {v}⟩⟩⟩

/-- Every singleton `{v}` has rank `0` in `G.toCombinatorialComplex`. -/
@[simp]
theorem toCombinatorialComplex_rank_singleton (G : SimpleGraph V) (v : V) :
    G.toCombinatorialComplex.rank {v} = 0 :=
  CombinatorialComplex.ofEdgeFamily_rank_singleton _ v

/-- Every edge `{u, v}` (`G.Adj u v`) has rank `1` in `G.toCombinatorialComplex`. -/
@[simp]
theorem toCombinatorialComplex_rank_pair {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.toCombinatorialComplex.rank {u, v} = 1 :=
  CombinatorialComplex.ofEdgeFamily_rank_of_nontrivial ⟨u, v, h, rfl⟩
    ⟨u, Set.mem_insert u {v}, v, Set.mem_insert_of_mem u rfl, G.ne_of_adj h⟩

/-- The rank-`0` cells of `G.toCombinatorialComplex` are the singletons. -/
@[simp]
theorem toCombinatorialComplex_rankCells_zero (G : SimpleGraph V) :
    G.toCombinatorialComplex.rankCells 0 = Set.range (fun v : V ↦ ({v} : Set V)) := by
  ext x; simp only [CombinatorialComplex.mem_rankCells_iff, mem_toCombinatorialComplex_cells_iff]
  constructor
  · rintro ⟨⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩, hrank⟩
    · exact ⟨v, rfl⟩
    · rw [G.toCombinatorialComplex_rank_pair hadj] at hrank; omega
  · rintro ⟨v, rfl⟩; exact ⟨Or.inl ⟨v, rfl⟩, G.toCombinatorialComplex_rank_singleton v⟩

/-- The rank-`1` cells of `G.toCombinatorialComplex` are the graph edges `{u, v}`. -/
@[simp]
theorem toCombinatorialComplex_rankCells_one (G : SimpleGraph V) :
    G.toCombinatorialComplex.rankCells 1 = {e : Set V | ∃ u v, G.Adj u v ∧ e = {u, v}} := by
  ext x; simp only [CombinatorialComplex.mem_rankCells_iff, mem_toCombinatorialComplex_cells_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨v, rfl⟩ | h, hrank⟩
    · rw [G.toCombinatorialComplex_rank_singleton] at hrank; omega
    · exact h
  · rintro ⟨u, v, hadj, rfl⟩
    exact ⟨Or.inr ⟨u, v, hadj, rfl⟩, G.toCombinatorialComplex_rank_pair hadj⟩

/-- `G.toCombinatorialComplex` has combinatorial dimension at most `1`. -/
theorem toCombinatorialComplex_dim_le_one (G : SimpleGraph V) :
    G.toCombinatorialComplex.dim ≤ 1 := CombinatorialComplex.ofEdgeFamily_dim_le_one _

/-- The empty simple graph `⊥` embeds as `CombinatorialComplex.discrete V`. -/
@[simp]
theorem toCombinatorialComplex_bot (V : Type*) :
    (⊥ : SimpleGraph V).toCombinatorialComplex = CombinatorialComplex.discrete V := by
  refine CombinatorialComplex.ext_of_mem_iff (fun x ↦ ?_) (fun x hx ↦ ?_)
  · simp [mem_toCombinatorialComplex_cells_iff, eq_comm]
  · simp only [mem_toCombinatorialComplex_cells_iff, bot_adj, false_and, exists_false,
      or_false] at hx
    obtain ⟨v, rfl⟩ := hx; simp

/-- Any simple graph `G` with at least one edge has combinatorial dimension `1`. -/
theorem toCombinatorialComplex_dim_eq_one_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.toCombinatorialComplex.dim = 1 := by
  refine CombinatorialComplex.dim_eq_of_le_of_exists (fun x _ ↦ ?_)
    ⟨{u, v}, G.mem_toCombinatorialComplex_cells_iff.mpr (Or.inr ⟨u, v, h, rfl⟩),
      G.toCombinatorialComplex_rank_pair h⟩
  classical
  change (if _ then 1 else 0) ≤ 1
  split_ifs <;> omega

/-- Subgraph inclusion `G ≤ H` is equivalent to subcomplex inclusion of their associated
combinatorial complexes. -/
theorem isSubcomplex_toCombinatorialComplex_iff {G H : SimpleGraph V} :
    CombinatorialComplex.IsSubcomplex G.toCombinatorialComplex H.toCombinatorialComplex ↔
      G ≤ H := by
  refine ⟨fun hsub u v hadj ↦ ?_, fun hle ↦ CombinatorialComplex.isSubcomplex_ofEdgeFamily_mono
    (by rintro e ⟨u, v, hadj, rfl⟩; exact ⟨u, v, hle hadj, rfl⟩)⟩
  have hmem : ({u, v} : Set V) ∈ G.toCombinatorialComplex.cells :=
    G.mem_toCombinatorialComplex_cells_iff.mpr (Or.inr ⟨u, v, hadj, rfl⟩)
  have hrankH : H.toCombinatorialComplex.rank {u, v} = 1 :=
    (hsub.2 {u, v} hmem).symm.trans (G.toCombinatorialComplex_rank_pair hadj)
  rcases H.mem_toCombinatorialComplex_cells_iff.mp (hsub.1 hmem) with
    ⟨w, hw⟩ | ⟨a, b, hab, heq⟩
  · rw [hw, H.toCombinatorialComplex_rank_singleton] at hrankH; omega
  · have ha : a ∈ ({u, v} : Set V) := heq ▸ Set.mem_insert a {b}
    have hb : b ∈ ({u, v} : Set V) := heq ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
    rcases ha with hau | hav <;> rcases hb with hbu | hbv
    · exact absurd (hau.trans hbu.symm) (H.ne_of_adj hab)
    · exact hau ▸ hbv ▸ hab
    · exact hav ▸ hbu ▸ hab.symm
    · exact absurd (hav.trans hbv.symm) (H.ne_of_adj hab)

end SimpleGraph

namespace Hypergraph

variable {V : Type*}

/-- Canonical combinatorial complex associated with a hypergraph `H : Hypergraph V`. -/
@[expose] noncomputable def toCombinatorialComplex (H : Hypergraph V) : CombinatorialComplex V :=
  CombinatorialComplex.ofEdgeFamily E(H)

/-- Characterization of cell membership in `H.toCombinatorialComplex`. -/
@[simp, grind =] theorem mem_toCombinatorialComplex_cells_iff {H : Hypergraph V} {x : Set V} :
    x ∈ H.toCombinatorialComplex.cells ↔ (∃ v, x = {v}) ∨ (x ∈ E(H) ∧ x.Nonempty) := by
  simp [toCombinatorialComplex, CombinatorialComplex.ofEdgeFamily_cells, eq_comm]

/-- When every hyperedge of `H` is nonempty (`H.HasNonemptyEdges`), the cells of
`H.toCombinatorialComplex` are precisely the vertex singletons together with `E(H)`. -/
theorem toCombinatorialComplex_cells_of_hasNonemptyEdges {H : Hypergraph V}
    (hH : H.HasNonemptyEdges) :
    H.toCombinatorialComplex.cells = Set.range (fun v : V ↦ ({v} : Set V)) ∪ E(H) := by
  ext x; simp only [mem_toCombinatorialComplex_cells_iff, Set.mem_union, Set.mem_range]
  exact ⟨by rintro (⟨v, rfl⟩ | ⟨hx, _⟩); exacts [Or.inl ⟨v, rfl⟩, Or.inr hx],
    by rintro (⟨v, rfl⟩ | hx); exacts [Or.inl ⟨v, rfl⟩, Or.inr ⟨hx, hH x hx⟩]⟩

/-- Every singleton `{v}` has rank `0` in `H.toCombinatorialComplex`. -/
@[simp] theorem toCombinatorialComplex_rank_singleton (H : Hypergraph V) (v : V) :
    H.toCombinatorialComplex.rank {v} = 0 :=
  CombinatorialComplex.ofEdgeFamily_rank_singleton E(H) v

/-- Every nontrivial hyperedge `e ∈ E(H)` has rank `1` in `H.toCombinatorialComplex`. -/
@[simp] theorem toCombinatorialComplex_rank_of_nontrivial {H : Hypergraph V} {e : Set V}
    (he : e ∈ E(H)) (hnt : e.Nontrivial) : H.toCombinatorialComplex.rank e = 1 :=
  CombinatorialComplex.ofEdgeFamily_rank_of_nontrivial he hnt

/-- `H.toCombinatorialComplex` has combinatorial dimension at most `1`. -/
theorem toCombinatorialComplex_dim_le_one (H : Hypergraph V) : H.toCombinatorialComplex.dim ≤ 1 :=
  CombinatorialComplex.ofEdgeFamily_dim_le_one E(H)

/-- Hyperedge inclusion `E(H₁) ⊆ E(H₂)` implies subcomplex inclusion of the associated
combinatorial complexes. -/
theorem isSubcomplex_toCombinatorialComplex_of_edgeSet_subset {H₁ H₂ : Hypergraph V}
    (hE : E(H₁) ⊆ E(H₂)) :
    CombinatorialComplex.IsSubcomplex H₁.toCombinatorialComplex H₂.toCombinatorialComplex :=
  CombinatorialComplex.isSubcomplex_ofEdgeFamily_mono hE

end Hypergraph

namespace AbstractSimplicialComplex

variable {V : Type*}

/-- Canonical combinatorial complex associated with an abstract simplicial complex `K`, with
rank `x.ncard - 1` on cells (guarded to `0` off `cells`). -/
@[expose] noncomputable def toCombinatorialComplex (K : AbstractSimplicialComplex V) :
    CombinatorialComplex V where
  cells := {x : Set V | ∃ s ∈ K.faces, (s : Set V) = x}
  nonempty_of_mem_cells := by
    rintro _ ⟨s, hs, rfl⟩; exact Finset.coe_nonempty.mpr (K.isRelLowerSet_faces hs).1
  singleton_mem_cells v := ⟨{v}, K.singleton_mem v, Finset.coe_singleton v⟩
  rank x := by
    classical
    exact if x ∈ {y : Set V | ∃ s ∈ K.faces, (s : Set V) = y} then x.ncard - 1 else 0
  rank_eq_zero_of_notMem x hx := by classical split_ifs; rfl
  rank_mono {x y} hx hy hxy := by
    classical
    change (if x ∈ {z : Set V | ∃ s ∈ K.faces, (s : Set V) = z} then x.ncard - 1 else 0) ≤
      (if y ∈ {z : Set V | ∃ s ∈ K.faces, (s : Set V) = z} then y.ncard - 1 else 0)
    split_ifs; obtain ⟨t, _, rfl⟩ := hy
    exact Nat.sub_le_sub_right (Set.ncard_le_ncard hxy t.finite_toSet) 1

/-- Characterization of cell membership in `K.toCombinatorialComplex`. -/
@[simp, grind =] theorem mem_toCombinatorialComplex_cells_iff {K : AbstractSimplicialComplex V}
    {x : Set V} : x ∈ K.toCombinatorialComplex.cells ↔ ∃ s ∈ K.faces, (s : Set V) = x := Iff.rfl

/-- A finite set `s : Finset V` gives a cell `(s : Set V)` iff `s ∈ K`. -/
theorem coe_mem_toCombinatorialComplex_cells_iff {K : AbstractSimplicialComplex V}
    {s : Finset V} : (s : Set V) ∈ K.toCombinatorialComplex.cells ↔ s ∈ K := by
  simp only [mem_toCombinatorialComplex_cells_iff, Finset.coe_inj, exists_eq_right]; rfl

/-- On every cell `x ∈ K.toCombinatorialComplex.cells`, the rank equals `x.ncard - 1`. -/
@[simp] theorem toCombinatorialComplex_rank_of_mem {K : AbstractSimplicialComplex V} {x : Set V}
    (hx : x ∈ K.toCombinatorialComplex.cells) : K.toCombinatorialComplex.rank x = x.ncard - 1 := by
  classical
  change (if x ∈ K.toCombinatorialComplex.cells then x.ncard - 1 else 0) = x.ncard - 1
  split_ifs; rfl

/-- Every singleton `{v}` has rank `0` in `K.toCombinatorialComplex`. -/
@[simp] theorem toCombinatorialComplex_rank_singleton (K : AbstractSimplicialComplex V) (v : V) :
    K.toCombinatorialComplex.rank {v} = 0 := by
  rw [toCombinatorialComplex_rank_of_mem (K.toCombinatorialComplex.singleton_mem_cells v),
    Set.ncard_singleton]

/-- The minimal simplicial complex `⊥` embeds as `CombinatorialComplex.discrete V`. -/
@[simp] theorem toCombinatorialComplex_bot (V : Type*) :
    (⊥ : AbstractSimplicialComplex V).toCombinatorialComplex = CombinatorialComplex.discrete V := by
  refine CombinatorialComplex.ext_of_mem_iff (fun x ↦ ?_) (fun x hx ↦ ?_)
  · simp only [mem_toCombinatorialComplex_cells_iff, CombinatorialComplex.discrete_cells,
      Set.mem_range]
    change (∃ s : Finset V, (∃ v : V, s = {v}) ∧ (s : Set V) = x) ↔ ∃ v : V, {v} = x
    exact ⟨by rintro ⟨s, ⟨v, rfl⟩, rfl⟩; exact ⟨v, (Finset.coe_singleton v).symm⟩,
      by rintro ⟨v, rfl⟩; exact ⟨{v}, ⟨v, rfl⟩, Finset.coe_singleton v⟩⟩
  · rw [toCombinatorialComplex_rank_of_mem hx]
    obtain ⟨s, hs, rfl⟩ := hx; change ∃ v : V, s = {v} at hs; obtain ⟨v, rfl⟩ := hs; simp

/-- Subcomplex inclusion `K ≤ L` is equivalent to subcomplex inclusion of the associated
combinatorial complexes. -/
theorem isSubcomplex_toCombinatorialComplex_iff {K L : AbstractSimplicialComplex V} :
    CombinatorialComplex.IsSubcomplex K.toCombinatorialComplex L.toCombinatorialComplex ↔
      K ≤ L := by
  refine ⟨fun hsub s hs ↦ L.coe_mem_toCombinatorialComplex_cells_iff.mp
    (hsub.1 (K.coe_mem_toCombinatorialComplex_cells_iff.mpr hs)), fun hle ↦ ?_⟩
  have hcells : K.toCombinatorialComplex.cells ⊆ L.toCombinatorialComplex.cells := by
    rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hle hs, rfl⟩
  exact ⟨hcells, fun x hx ↦ (K.toCombinatorialComplex_rank_of_mem hx).trans
    (L.toCombinatorialComplex_rank_of_mem (hcells hx)).symm⟩

/-- Monotonicity of `AbstractSimplicialComplex.toCombinatorialComplex` with respect to
`IsSubcomplex`. -/
theorem isSubcomplex_toCombinatorialComplex_mono {K L : AbstractSimplicialComplex V} (h : K ≤ L) :
    CombinatorialComplex.IsSubcomplex K.toCombinatorialComplex L.toCombinatorialComplex :=
  isSubcomplex_toCombinatorialComplex_iff.mpr h

end AbstractSimplicialComplex
