module

public import PaperLib.Combinatorics.Digraph.Hanoi.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Order.UpperLower.Basic

/-!
# Slice Decomposition, Undirected Hanoi Graphs, Facets, and Boundary Matchings

This module develops downward-closed projection, recursive slice decomposition, undirected Hanoi
graphs, degree bounds, connectedness, non-interfering facets, and boundary matchings for
restricted Tower of Hanoi state spaces:

1. **Downward-closed projections and slice decomposition of `PaperLib.Digraph.restrictedHanoi`**:
   `PaperLib.Digraph.hanoiRestrict` restricts configurations to a disc subset `I₀ : Set ι`;
   `PaperLib.Digraph.restrictedHanoi_adj_restrict_of_isLowerSet` and
   `PaperLib.Digraph.restrictedHanoi_adj_restrict_iff_of_isLowerSet` formalize downward-closed disc
   projections; `PaperLib.Digraph.hanoiSlice n r` partitions `Fin (n + 1) → V` by the position `r`
   of the largest disc `Fin.last n`; `PaperLib.Digraph.hanoiSliceRestrict` and
   `PaperLib.Digraph.hanoiSliceExtend` provide the slice coordinate round-trips;
   `PaperLib.Digraph.hanoiSliceIso` establishes the canonical digraph isomorphism
   `(restrictedHanoi D (Fin (n + 1))).induce (hanoiSlice n r) ≃ restrictedHanoi D (Fin n)`; and
   `PaperLib.Digraph.restrictedHanoi_adj_between_slices_iff` characterizes all inter-slice moves.
2. **Undirected restricted Hanoi graphs, degree bounds, and connectedness**:
   `PaperLib.SimpleGraph.hanoiGraph G ι` defines the undirected restricted Hanoi graph
   `(restrictedHanoi G.toDigraph ι).toSimpleGraphInclusive`, with functoriality
   `PaperLib.SimpleGraph.Iso.hanoiGraph`, slice isomorphism
   `PaperLib.SimpleGraph.hanoiGraphSliceIso`, the pairwise edge-injection degree bound
   `PaperLib.SimpleGraph.hanoiGraph_degree_le` (`≤ Nat.choose |V| 2`) and
   `PaperLib.SimpleGraph.maxDegree_hanoiGraph_le`, and connectedness
   `PaperLib.SimpleGraph.connected_hanoiGraph_top` for `3 ≤ Fintype.card V`.
3. **Facets, slice boundary vertices, and inter-slice matchings**:
   `PaperLib.SimpleGraph.hanoiFacet i j ι` collects all configurations avoiding pegs `i` and `j`,
   with exact cardinality `(Fintype.card V - 2) ^ Fintype.card ι`
   (`PaperLib.SimpleGraph.ncard_hanoiFacet`) and recursive slice decomposition
   (`PaperLib.SimpleGraph.hanoiFacet_inter_hanoiSlice_eq_image`);
   `PaperLib.SimpleGraph.hanoiSliceBoundary G n i j` captures vertices in `hanoiSlice n i`
   adjacent to `hanoiSlice n j`, proving
   `hanoiSliceBoundary G n i j = hanoiSliceExtend n i '' hanoiFacet i j (Fin n)` when `G.Adj i j`,
   unique-partner matching (`PaperLib.SimpleGraph.existsUnique_hanoiSlice_adj_of_mem_boundary`,
   `PaperLib.SimpleGraph.hanoiSliceBoundaryEquiv`, `PaperLib.SimpleGraph.hanoiSliceMatching`, and
   `PaperLib.SimpleGraph.isMatching_hanoiSliceMatching`) of exact size `(Fintype.card V - 2) ^ n`,
   and concrete benchmarks on `Fin 2`, `Fin 3`, and `Fin 4`.

## Main declarations

- `PaperLib.Digraph.hanoiRestrict`,
  `PaperLib.Digraph.restrictedHanoi_adj_restrict_iff_of_isLowerSet`,
  `PaperLib.Digraph.restrictedHanoi_adj_restrict_of_isLowerSet`, `PaperLib.Digraph.hanoiSlice`,
  `PaperLib.Digraph.disjoint_hanoiSlice`, `PaperLib.Digraph.iUnion_hanoiSlice`,
  `PaperLib.Digraph.ncard_hanoiSlice`, `PaperLib.Digraph.hanoiSliceRestrict`,
  `PaperLib.Digraph.hanoiSliceExtend`, `PaperLib.Digraph.hanoiSliceIso`,
  `PaperLib.Digraph.restrictedHanoi_adj_between_slices_iff`
- `PaperLib.SimpleGraph.hanoiGraph`, `PaperLib.SimpleGraph.hanoiGraph_adj_iff`,
  `PaperLib.SimpleGraph.toDigraph_hanoiGraph`, `PaperLib.SimpleGraph.Iso.hanoiGraph`,
  `PaperLib.SimpleGraph.hanoiGraphSliceIso`,
  `PaperLib.SimpleGraph.hanoiGraph_degree_le_card_edgeFinset`,
  `PaperLib.SimpleGraph.hanoiGraph_degree_le`,
  `PaperLib.SimpleGraph.maxDegree_hanoiGraph_le_card_edgeFinset`,
  `PaperLib.SimpleGraph.maxDegree_hanoiGraph_le`,
  `PaperLib.SimpleGraph.connected_hanoiGraph_top`,
  `PaperLib.SimpleGraph.connected_hanoiGraph_top_of_finite`
- `PaperLib.SimpleGraph.hanoiFacet`, `PaperLib.SimpleGraph.hanoiFacet_symm`,
  `PaperLib.SimpleGraph.ncard_hanoiFacet`,
  `PaperLib.SimpleGraph.hanoiFacet_inter_hanoiSlice_of_eq_left`,
  `PaperLib.SimpleGraph.hanoiFacet_inter_hanoiSlice_of_eq_right`,
  `PaperLib.SimpleGraph.hanoiFacet_inter_hanoiSlice_eq_extend_image`,
  `PaperLib.SimpleGraph.hanoiFacet_inter_hanoiSlice_eq_image`,
  `PaperLib.SimpleGraph.ncard_hanoiFacet_inter_hanoiSlice`
- `PaperLib.SimpleGraph.hanoiSliceBoundary`,
  `PaperLib.SimpleGraph.hanoiSliceBoundary_eq_empty_of_ne_of_not_adj`,
  `PaperLib.SimpleGraph.hanoiSliceBoundary_eq_image_hanoiFacet`,
  `PaperLib.SimpleGraph.ncard_hanoiSliceBoundary`,
  `PaperLib.SimpleGraph.existsUnique_hanoiSlice_adj_of_mem_boundary`,
  `PaperLib.SimpleGraph.hanoiSliceBoundaryEquiv`, `PaperLib.SimpleGraph.hanoiSliceMatching`,
  `PaperLib.SimpleGraph.isMatching_hanoiSliceMatching`,
  `PaperLib.SimpleGraph.ncard_edgeSet_hanoiSliceMatching`

## References

- A. M. Hinz, S. Klavžar, U. Milutinović, and C. Petr, *The Tower of Hanoi – Myths and Maths*,
  Birkhäuser, 2013, doi:10.1007/978-3-0348-0237-6.
- S. Klavžar and U. Milutinović, *Graphs $S(n, k)$ and a Variant of the Tower of Hanoi Problem*,
  Czechoslovak Math. J. 47 (1997), 95–104, doi:10.1023/A:1022444205860.
- A. M. Hinz, S. Klavžar, U. Milutinović, D. Parisse, and C. Petr, *Metric properties of the
  Tower of Hanoi graphs and Stern's diatomic sequence*, European J. Combin. 26 (2005), 693–708,
  doi:10.1016/j.ejc.2004.04.009.
- A. Sapir, *The Tower of Hanoi with Forbidden Moves*, The Computer Journal 47 (2004), 20–24,
  doi:10.1093/comjnl/47.1.20.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998, doi:10.1007/978-1-4612-0619-4.
-/

public section

open Finset Function

namespace PaperLib.Digraph

open _root_.Digraph

section LowerSetProjection
variable {V ι : Type*}

/-- Restrict a Hanoi configuration `u : ι → V` to a subset of discs `I₀ : Set ι`. -/
@[expose] def hanoiRestrict (I₀ : Set ι) (u : ι → V) : I₀ → V := fun d ↦ u d.1

/-- Evaluation of `PaperLib.Digraph.hanoiRestrict I₀ u` at a disc `d : I₀`. -/
theorem hanoiRestrict_apply (I₀ : Set ι) (u : ι → V) (d : I₀) :
    hanoiRestrict I₀ u d = u d.1 := rfl

/-- When `I₀` is downward-closed and `u, v` agree outside `I₀`, adjacency in `restrictedHanoi D ι`
is equivalent to adjacency of their restrictions in `restrictedHanoi D I₀`. -/
theorem restrictedHanoi_adj_restrict_iff_of_isLowerSet {D : _root_.Digraph V} [LinearOrder ι]
    {I₀ : Set ι} (hI₀ : IsLowerSet I₀) {u v : ι → V} (hfix : ∀ d, d ∉ I₀ → u d = v d) :
    (restrictedHanoi D ι).Adj u v ↔
      (restrictedHanoi D I₀).Adj (hanoiRestrict I₀ u) (hanoiRestrict I₀ v) := by
  rw [restrictedHanoi_adj_iff, restrictedHanoi_adj_iff]
  constructor
  · rintro ⟨k, ⟨hne, hsame⟩, hu, hv, hadj⟩
    have hkI : k ∈ I₀ := by_contra fun hk_not ↦ hne (hfix k hk_not)
    refine ⟨⟨k, hkI⟩, ⟨hne, fun d hd ↦ ?_⟩, fun d hdk ↦ ?_, fun d hdk ↦ ?_, hadj⟩
    · exact hsame d.1 fun h ↦ hd (Subtype.ext h)
    · exact hu d.1 hdk
    · exact hv d.1 hdk
  · rintro ⟨⟨k, hkI⟩, ⟨hne, hsame⟩, hu, hv, hadj⟩
    refine ⟨k, ⟨hne, fun d hd ↦ ?_⟩, fun d hdk ↦ ?_, fun d hdk ↦ ?_, hadj⟩
    · by_cases hdI : d ∈ I₀
      · exact hsame ⟨d, hdI⟩ fun h ↦ hd (congrArg Subtype.val h)
      · exact hfix d hdI
    · exact hu ⟨d, hI₀ (le_of_lt hdk) hkI⟩ hdk
    · exact hv ⟨d, hI₀ (le_of_lt hdk) hkI⟩ hdk

/-- Projecting a legal move `(restrictedHanoi D ι).Adj u v` (moving disc `k`) onto a downward-closed
disc subset `I₀`: either `k ∈ I₀` and the projected states are adjacent in `restrictedHanoi D I₀`,
or `k ∉ I₀` and the projections coincide. -/
theorem restrictedHanoi_adj_restrict_of_isLowerSet {D : _root_.Digraph V} [LinearOrder ι]
    {I₀ : Set ι} (hI₀ : IsLowerSet I₀) {u v : ι → V} {k : ι}
    (hadj : (restrictedHanoi D ι).Adj u v) (hk : u k ≠ v k) :
    (k ∈ I₀ ∧ (restrictedHanoi D I₀).Adj (hanoiRestrict I₀ u) (hanoiRestrict I₀ v)) ∨
      (k ∉ I₀ ∧ hanoiRestrict I₀ u = hanoiRestrict I₀ v) := by
  have hmove := restrictedHanoi_adj_and_ne_iff.mp ⟨hadj, hk⟩
  by_cases hkI : k ∈ I₀
  · refine .inl ⟨hkI, ?_⟩
    have hfix : ∀ d, d ∉ I₀ → u d = v d := fun d hdI ↦
      (hmove.2.2.1 d fun h ↦ hdI (h ▸ hkI)).symm
    exact (restrictedHanoi_adj_restrict_iff_of_isLowerSet hI₀ hfix).mp hadj
  · refine .inr ⟨hkI, ?_⟩
    ext d
    have hd_ne : d.1 ≠ k := fun h ↦ hkI (h ▸ d.2)
    exact (hmove.2.2.1 d.1 hd_ne).symm

/-- Projection dichotomy without naming the moving disc in advance. -/
theorem restrictedHanoi_adj_restrict_or_eq_of_isLowerSet {D : _root_.Digraph V} [LinearOrder ι]
    {I₀ : Set ι} (hI₀ : IsLowerSet I₀) {u v : ι → V} (hadj : (restrictedHanoi D ι).Adj u v) :
    (restrictedHanoi D I₀).Adj (hanoiRestrict I₀ u) (hanoiRestrict I₀ v) ∨
      hanoiRestrict I₀ u = hanoiRestrict I₀ v := by
  obtain ⟨k, ⟨hne, _⟩, _⟩ := restrictedHanoi_adj_iff.mp hadj
  rcases restrictedHanoi_adj_restrict_of_isLowerSet hI₀ hadj hne with ⟨_, h⟩ | ⟨_, h⟩
  exacts [.inl h, .inr h]

end LowerSetProjection

section SliceDecomposition
variable {V : Type*}

/-- The slice `{u : Fin (n + 1) → V | u (Fin.last n) = r}` of configurations placing the largest
disc `Fin.last n` on peg `r`. -/
@[expose] def hanoiSlice (n : ℕ) (r : V) : Set (Fin (n + 1) → V) := {u | u (Fin.last n) = r}

/-- Membership characterization for `PaperLib.Digraph.hanoiSlice`. -/
@[simp, grind =]
theorem mem_hanoiSlice_iff {n : ℕ} {r : V} {u : Fin (n + 1) → V} :
    u ∈ hanoiSlice n r ↔ u (Fin.last n) = r := .rfl

/-- Distinct pegs determine disjoint slices in `Fin (n + 1) → V`. -/
theorem disjoint_hanoiSlice (n : ℕ) {r s : V} (hrs : r ≠ s) :
    Disjoint (hanoiSlice n r) (hanoiSlice n s) :=
  Set.disjoint_left.mpr fun _ hur hus ↦ hrs (hur.symm.trans hus)

/-- The slices `hanoiSlice n r` (`r : V`) partition `Fin (n + 1) → V`. -/
@[simp]
theorem iUnion_hanoiSlice (n : ℕ) : (⋃ r : V, hanoiSlice n r) = Set.univ :=
  Set.ext fun u ↦ ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨u (Fin.last n), rfl⟩⟩

/-- Restrict a `(n + 1)`-disc configuration to its first `n` discs. -/
@[expose] def hanoiSliceRestrict (n : ℕ) (u : Fin (n + 1) → V) : Fin n → V := fun d ↦ u d.castSucc

/-- Evaluation of `PaperLib.Digraph.hanoiSliceRestrict`. -/
theorem hanoiSliceRestrict_apply (n : ℕ) (u : Fin (n + 1) → V) (d : Fin n) :
    hanoiSliceRestrict n u d = u d.castSucc := rfl

/-- Extend an `n`-disc configuration `w` by placing the largest disc `Fin.last n` on peg `r`. -/
@[expose] def hanoiSliceExtend (n : ℕ) (r : V) (w : Fin n → V) : Fin (n + 1) → V :=
  Fin.snoc (α := fun _ ↦ V) w r

/-- Evaluation of `PaperLib.Digraph.hanoiSliceExtend` at an arbitrary disc `d : Fin (n + 1)`. -/
theorem hanoiSliceExtend_apply (n : ℕ) (r : V) (w : Fin n → V) (d : Fin (n + 1)) :
    hanoiSliceExtend n r w d = Fin.snoc (α := fun _ ↦ V) w r d := rfl

/-- Evaluation of `PaperLib.Digraph.hanoiSliceExtend` on the first `n` discs. -/
@[simp]
theorem hanoiSliceExtend_apply_castSucc (n : ℕ) (r : V) (w : Fin n → V) (d : Fin n) :
    hanoiSliceExtend n r w d.castSucc = w d := by
  simp [hanoiSliceExtend]

/-- Evaluation of `PaperLib.Digraph.hanoiSliceExtend` on the largest disc `Fin.last n`. -/
@[simp]
theorem hanoiSliceExtend_apply_last (n : ℕ) (r : V) (w : Fin n → V) :
    hanoiSliceExtend n r w (Fin.last n) = r := by
  simp [hanoiSliceExtend]

/-- Extending an `n`-disc configuration by `r` lands in `hanoiSlice n r`. -/
theorem hanoiSliceExtend_mem_hanoiSlice (n : ℕ) (r : V) (w : Fin n → V) :
    hanoiSliceExtend n r w ∈ hanoiSlice n r := by
  simp

/-- Restricting an extended configuration recovers the original `n`-disc configuration. -/
@[simp]
theorem hanoiSliceRestrict_hanoiSliceExtend (n : ℕ) (r : V) (w : Fin n → V) :
    hanoiSliceRestrict n (hanoiSliceExtend n r w) = w := by
  ext d
  simp [hanoiSliceRestrict]

/-- Extending the restriction of a state `u ∈ hanoiSlice n r` by `r` recovers `u`. -/
theorem hanoiSliceExtend_hanoiSliceRestrict {n : ℕ} {r : V} {u : Fin (n + 1) → V}
    (hu : u ∈ hanoiSlice n r) :
    hanoiSliceExtend n r (hanoiSliceRestrict n u) = u := by
  ext d
  cases d using Fin.lastCases with
  | last => simpa using (mem_hanoiSlice_iff.mp hu).symm
  | cast d' => simp [hanoiSliceRestrict]

/-- Extending by a fixed largest-disc peg `r` is injective. -/
theorem hanoiSliceExtend_injective (n : ℕ) (r : V) :
    Injective (hanoiSliceExtend (V := V) n r) := by
  intro w₁ w₂ h
  ext d
  have hd := congrFun h d.castSucc
  simpa using hd

/-- Restricting to the first `n` discs is injective on each slice `hanoiSlice n r`. -/
theorem hanoiSliceRestrict_injOn (n : ℕ) (r : V) :
    Set.InjOn (hanoiSliceRestrict (V := V) n) (hanoiSlice n r) := by
  intro u hu v hv huv
  rw [← hanoiSliceExtend_hanoiSliceRestrict hu, ← hanoiSliceExtend_hanoiSliceRestrict hv, huv]

/-- Canonical equivalence between `hanoiSlice n r` and `Fin n → V`. -/
@[expose] def hanoiSliceEquiv (n : ℕ) (r : V) : hanoiSlice (V := V) n r ≃ (Fin n → V) where
  toFun u := hanoiSliceRestrict n u.1
  invFun w := ⟨hanoiSliceExtend n r w, hanoiSliceExtend_mem_hanoiSlice n r w⟩
  left_inv u := Subtype.ext (hanoiSliceExtend_hanoiSliceRestrict u.2)
  right_inv w := hanoiSliceRestrict_hanoiSliceExtend n r w

/-- Each slice `hanoiSlice n r` has `Nat.card V ^ n` states in `Nat.card`. -/
theorem ncard_hanoiSlice_of_finite (n : ℕ) (r : V) :
    (hanoiSlice n r).ncard = Nat.card V ^ n := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (hanoiSliceEquiv n r), Nat.card_fun,
    show Nat.card (Fin n) = n by simp]

/-- On a `Fintype` peg type `V`, each slice `hanoiSlice n r` has `Fintype.card V ^ n` states. -/
theorem ncard_hanoiSlice [Fintype V] (n : ℕ) (r : V) :
    (hanoiSlice n r).ncard = Fintype.card V ^ n := by
  rw [ncard_hanoiSlice_of_finite, Nat.card_eq_fintype_card]

/-- **Slice self-similarity isomorphism**: the subdigraph of `restrictedHanoi D (Fin (n + 1))`
induced on `hanoiSlice n r` is canonically isomorphic to `restrictedHanoi D (Fin n)`. -/
@[expose] def hanoiSliceIso (D : _root_.Digraph V) (n : ℕ) (r : V) :
    ((restrictedHanoi D (Fin (n + 1))).induce (hanoiSlice n r)).Iso
      (restrictedHanoi D (Fin n)) where
  toEquiv := hanoiSliceEquiv n r
  map_rel_iff' {u v} := by
    simp only [hanoiSliceEquiv, Equiv.coe_fn_mk, induce_adj, restrictedHanoi_adj_iff]
    constructor
    · rintro ⟨k', ⟨hne, hsame⟩, hu, hv, hadj⟩
      refine ⟨k'.castSucc, ⟨hne, fun d hd ↦ ?_⟩, fun d hdk ↦ ?_, fun d hdk ↦ ?_, hadj⟩
      · cases d using Fin.lastCases with
        | last => exact u.2.trans v.2.symm
        | cast d' => exact hsame d' (fun h ↦ hd (congrArg Fin.castSucc h))
      · cases d using Fin.lastCases with
        | last => exact absurd hdk (not_lt_of_ge (Fin.le_last _))
        | cast d' => exact hu d' (Fin.castSucc_lt_castSucc_iff.mp hdk)
      · cases d using Fin.lastCases with
        | last => exact absurd hdk (not_lt_of_ge (Fin.le_last _))
        | cast d' => exact hv d' (Fin.castSucc_lt_castSucc_iff.mp hdk)
    · rintro ⟨k, ⟨hne, hsame⟩, hu, hv, hadj⟩
      cases k using Fin.lastCases with
      | last => exact absurd (u.2.trans v.2.symm) hne
      | cast k' =>
        refine ⟨k', ⟨hne, fun d hd ↦ hsame d.castSucc (fun h ↦ hd (Fin.castSucc_inj.mp h))⟩,
          fun d hdk ↦ hu d.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hdk),
          fun d hdk ↦ hv d.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hdk), hadj⟩

/-- Evaluation of `PaperLib.Digraph.hanoiSliceIso`. -/
@[simp]
theorem hanoiSliceIso_apply (D : _root_.Digraph V) (n : ℕ) (r : V) (u : hanoiSlice (V := V) n r) :
    hanoiSliceIso D n r u = hanoiSliceRestrict n u.1 := rfl

/-- Evaluation of `(PaperLib.Digraph.hanoiSliceIso D n r).symm`. -/
@[simp]
theorem hanoiSliceIso_symm_apply (D : _root_.Digraph V) (n : ℕ) (r : V) (w : Fin n → V) :
    (hanoiSliceIso D n r).symm w =
      ⟨hanoiSliceExtend n r w, hanoiSliceExtend_mem_hanoiSlice n r w⟩ := rfl

/-- **Inter-slice move characterization**: for `r ≠ s`, `u ∈ hanoiSlice n r`, and
`v ∈ hanoiSlice n s`, `(u, v)` is an arc of `restrictedHanoi D (Fin (n + 1))` if and only if
`(r, s)` is an arc of `D`, all smaller discs avoid both `r` and `s`, and `u, v` agree on the
first `n` discs. -/
theorem restrictedHanoi_adj_between_slices_iff {D : _root_.Digraph V} {n : ℕ} {r s : V}
    (hrs : r ≠ s) {u v : Fin (n + 1) → V} (hu : u ∈ hanoiSlice n r) (hv : v ∈ hanoiSlice n s) :
    (restrictedHanoi D (Fin (n + 1))).Adj u v ↔
      D.Adj r s ∧ (∀ d : Fin n, u d.castSucc ≠ r ∧ u d.castSucc ≠ s) ∧
        hanoiSliceRestrict n v = hanoiSliceRestrict n u := by
  have hu' : u (Fin.last n) = r := hu
  have hv' : v (Fin.last n) = s := hv
  have hne : u (Fin.last n) ≠ v (Fin.last n) := by simpa [hu', hv'] using hrs
  constructor
  · intro hadj
    have hmove := restrictedHanoi_adj_and_ne_iff.mp ⟨hadj, hne⟩
    refine ⟨by simpa [hu', hv'] using hmove.2.1, fun d ↦ ?_, ?_⟩
    · exact ⟨by simpa [hu'] using hmove.2.2.2.1 d.castSucc (Fin.castSucc_lt_last d),
        by simpa [hv'] using hmove.2.2.2.2 d.castSucc (Fin.castSucc_lt_last d)⟩
    · ext d
      exact hmove.2.2.1 d.castSucc (Fin.ne_of_lt (Fin.castSucc_lt_last d))
  · rintro ⟨hadj, hfac, hrest⟩
    have hv_eq : v = Function.update u (Fin.last n) s := by
      ext d
      cases d using Fin.lastCases with
      | last => simpa using hv'
      | cast d' =>
        simpa [hanoiSliceRestrict_apply, Fin.ne_of_lt (Fin.castSucc_lt_last d')] using
          congrFun hrest d'
    rw [hv_eq, restrictedHanoi_adj_update_iff]
    refine ⟨by simpa [hu'] using hrs, by simpa [hu'] using hadj, fun d hdk ↦ ?_, fun d hdk ↦ ?_⟩
    · cases d using Fin.lastCases with
      | last => exact absurd hdk (lt_irrefl _)
      | cast d' => simpa [hu'] using (hfac d').1
    · cases d using Fin.lastCases with
      | last => exact absurd hdk (lt_irrefl _)
      | cast d' => exact (hfac d').2

/-- Single-coordinate update form of `PaperLib.Digraph.restrictedHanoi_adj_between_slices_iff`. -/
theorem restrictedHanoi_adj_between_slices_update_iff {D : _root_.Digraph V} {n : ℕ} {r s : V}
    (hrs : r ≠ s) {u v : Fin (n + 1) → V} (hu : u ∈ hanoiSlice n r)
    (hv : v ∈ hanoiSlice n s) :
    (restrictedHanoi D (Fin (n + 1))).Adj u v ↔
      D.Adj r s ∧ (∀ d : Fin n, u d.castSucc ≠ r ∧ u d.castSucc ≠ s) ∧
        v = Function.update u (Fin.last n) s := by
  rw [restrictedHanoi_adj_between_slices_iff hrs hu hv]
  have hv' : v (Fin.last n) = s := hv
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hrest ↦ ?_, fun hv_eq ↦ ?_⟩
  · ext d
    cases d using Fin.lastCases with
    | last => simpa using hv'
    | cast d' =>
      simpa [hanoiSliceRestrict_apply, Fin.ne_of_lt (Fin.castSucc_lt_last d')] using
        congrFun hrest d'
  · ext d
    simp [hanoiSliceRestrict, hv_eq, Fin.ne_of_lt (Fin.castSucc_lt_last d)]

end SliceDecomposition

end PaperLib.Digraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph PaperLib.Digraph

section HanoiGraph
variable {V : Type*}

/-- The undirected restricted Tower of Hanoi graph on configurations `ι → V` over a simple
movement graph `G : SimpleGraph V` and linearly ordered disc type `ι`. -/
@[expose] def hanoiGraph (G : _root_.SimpleGraph V) (ι : Type*) [LinearOrder ι] :
    _root_.SimpleGraph (ι → V) :=
  (restrictedHanoi G.toDigraph ι).toSimpleGraphInclusive

/-- Adjacency in `hanoiGraph G ι` coincides with directed adjacency in
`restrictedHanoi G.toDigraph ι`. -/
@[simp, grind =]
theorem hanoiGraph_adj_iff {G : _root_.SimpleGraph V} {ι : Type*} [LinearOrder ι]
    {u v : ι → V} :
    (hanoiGraph G ι).Adj u v ↔ (restrictedHanoi G.toDigraph ι).Adj u v := by
  rw [hanoiGraph, _root_.Digraph.toSimpleGraphInclusive, _root_.SimpleGraph.fromRel_adj]
  have hsymm : (restrictedHanoi G.toDigraph ι).IsSymmetric :=
    IsSymmetric.restrictedHanoi G.isSymmetric_toDigraph ι
  have hloop : (restrictedHanoi G.toDigraph ι).IsLoopless :=
    isLoopless_restrictedHanoi G.toDigraph ι
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id (@hsymm _ _), fun h ↦ ⟨hloop.ne_of_adj h, .inl h⟩⟩

/-- Passing from `hanoiGraph G ι` back to its bidirected digraph recovers
`restrictedHanoi G.toDigraph ι`. -/
@[simp]
theorem toDigraph_hanoiGraph (G : _root_.SimpleGraph V) (ι : Type*) [LinearOrder ι] :
    (hanoiGraph G ι).toDigraph = restrictedHanoi G.toDigraph ι := by
  ext u v
  simp [toDigraph_adj]

/-- Adjacency in `hanoiGraph G ι` is decidable when `ι` is finite and equality on `V` and
adjacency in `G` are decidable. -/
instance instDecidableRelHanoiGraphAdj {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (hanoiGraph G ι).Adj := by
  intro u v
  let hdec : DecidableRel G.toDigraph.Adj := fun a b ↦ ‹DecidableRel G.Adj› a b
  exact @decidable_of_iff _ _ hanoiGraph_adj_iff.symm
    (@instDecidableRelRestrictedHanoiAdj _ _ _ _ _ G.toDigraph hdec u v)

/-- `PaperLib.SimpleGraph.hanoiGraph` is monotone with respect to subgraph inclusion on `G`. -/
@[gcongr, mono]
theorem hanoiGraph_mono {ι : Type*} [LinearOrder ι] {G₁ G₂ : _root_.SimpleGraph V}
    (h : G₁ ≤ G₂) :
    hanoiGraph G₁ ι ≤ hanoiGraph G₂ ι := by
  intro u v huv
  rw [hanoiGraph_adj_iff] at huv ⊢
  exact restrictedHanoi_mono (_root_.SimpleGraph.toDigraph_mono h) huv

/-- Over the empty graph `⊥`, `hanoiGraph` has no edges. -/
@[simp]
theorem hanoiGraph_bot (V ι : Type*) [LinearOrder ι] :
    hanoiGraph (⊥ : _root_.SimpleGraph V) ι = ⊥ := by
  ext u v
  simp [hanoiGraph_adj_iff]

/-- Over an empty disc type `ι`, `hanoiGraph G ι` has no edges. -/
@[simp]
theorem hanoiGraph_of_isEmpty (G : _root_.SimpleGraph V) (ι : Type*) [LinearOrder ι]
    [IsEmpty ι] :
    hanoiGraph G ι = ⊥ := by
  ext u v
  simp [hanoiGraph_adj_iff]

/-- Graph isomorphisms `φ : G ≃g H` and disc-order isomorphisms `e : ι ≃o κ` induce an
isomorphism `hanoiGraph G ι ≃g hanoiGraph H κ`. -/
@[expose] def Iso.hanoiGraph {W ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (φ : G ≃g H) (e : ι ≃o κ) :
    hanoiGraph G ι ≃g hanoiGraph H κ where
  toEquiv := (PaperLib.Digraph.Iso.restrictedHanoi (D := G.toDigraph) (E := H.toDigraph)
    ⟨φ.toEquiv, φ.map_rel_iff'⟩ e).toEquiv
  map_rel_iff' {u v} := by
    simp only [RelIso.coe_fn_toEquiv, hanoiGraph_adj_iff]
    exact (PaperLib.Digraph.Iso.restrictedHanoi (D := G.toDigraph) (E := H.toDigraph)
      ⟨φ.toEquiv, φ.map_rel_iff'⟩ e).map_rel_iff

/-- Evaluation of `PaperLib.SimpleGraph.Iso.hanoiGraph`. -/
@[simp]
theorem Iso.hanoiGraph_apply {W ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (φ : G ≃g H) (e : ι ≃o κ) (u : ι → V) :
    PaperLib.SimpleGraph.Iso.hanoiGraph φ e u = φ ∘ u ∘ e.symm := rfl

/-- Evaluation of `(PaperLib.SimpleGraph.Iso.hanoiGraph φ e).symm`. -/
@[simp]
theorem Iso.hanoiGraph_symm_apply {W ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (φ : G ≃g H) (e : ι ≃o κ) (w : κ → W) :
    (PaperLib.SimpleGraph.Iso.hanoiGraph φ e).symm w = φ.symm ∘ w ∘ e := rfl

/-- **Slice self-similarity isomorphism for undirected Hanoi graphs**: the subgraph of
`hanoiGraph G (Fin (n + 1))` induced on `hanoiSlice n r` is isomorphic to
`hanoiGraph G (Fin n)`. -/
@[expose] def hanoiGraphSliceIso (G : _root_.SimpleGraph V) (n : ℕ) (r : V) :
    ((hanoiGraph G (Fin (n + 1))).induce (hanoiSlice n r)) ≃g hanoiGraph G (Fin n) where
  toEquiv := (hanoiSliceIso G.toDigraph n r).toEquiv
  map_rel_iff' {u v} := by
    simp only [RelIso.coe_fn_toEquiv, _root_.SimpleGraph.induce_adj, hanoiGraph_adj_iff]
    simpa [_root_.Digraph.induce_adj] using (hanoiSliceIso G.toDigraph n r).map_rel_iff

/-- Evaluation of `PaperLib.SimpleGraph.hanoiGraphSliceIso`. -/
@[simp]
theorem hanoiGraphSliceIso_apply (G : _root_.SimpleGraph V) (n : ℕ) (r : V)
    (u : hanoiSlice (V := V) n r) :
    hanoiGraphSliceIso G n r u = hanoiSliceRestrict n u.1 := rfl

/-- Evaluation of `(PaperLib.SimpleGraph.hanoiGraphSliceIso G n r).symm`. -/
@[simp]
theorem hanoiGraphSliceIso_symm_apply (G : _root_.SimpleGraph V) (n : ℕ) (r : V) (w : Fin n → V) :
    (hanoiGraphSliceIso G n r).symm w =
      ⟨hanoiSliceExtend n r w, hanoiSliceExtend_mem_hanoiSlice n r w⟩ := rfl

end HanoiGraph

section DegreeAndConnectivity

/-- Every configuration `u` in `hanoiGraph G ι` has at most `#G.edgeFinset` neighbors, because
at most one legal move from `u` traverses each edge `{p, q}` of `G`. -/
theorem hanoiGraph_degree_le_card_edgeFinset {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [LinearOrder ι] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (u : ι → V) :
    (hanoiGraph G ι).degree u ≤ #G.edgeFinset := by
  rw [← _root_.SimpleGraph.card_neighborSet_eq_degree, ← _root_.SimpleGraph.card_edgeSet]
  classical
  let f : (hanoiGraph G ι).neighborSet u → G.edgeSet := fun v ↦
    let hk := restrictedHanoi_adj_iff.mp (hanoiGraph_adj_iff.mp v.2)
    ⟨s(u hk.choose, v.1 hk.choose), G.mem_edgeSet.mpr hk.choose_spec.2.2.2⟩
  refine Fintype.card_le_of_injective f ?_
  rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hEq
  have h1 := restrictedHanoi_adj_iff.mp (hanoiGraph_adj_iff.mp hv₁)
  have h2 := restrictedHanoi_adj_iff.mp (hanoiGraph_adj_iff.mp hv₂)
  let k₁ : ι := h1.choose
  let k₂ : ι := h2.choose
  have hk₁ : (u k₁ ≠ v₁ k₁ ∧ ∀ d, d ≠ k₁ → u d = v₁ d) ∧
      (∀ d < k₁, u d ≠ u k₁) ∧ (∀ d < k₁, v₁ d ≠ v₁ k₁) ∧ G.toDigraph.Adj (u k₁) (v₁ k₁) :=
    h1.choose_spec
  have hk₂ : (u k₂ ≠ v₂ k₂ ∧ ∀ d, d ≠ k₂ → u d = v₂ d) ∧
      (∀ d < k₂, u d ≠ u k₂) ∧ (∀ d < k₂, v₂ d ≠ v₂ k₂) ∧ G.toDigraph.Adj (u k₂) (v₂ k₂) :=
    h2.choose_spec
  have hsEq : s(u k₁, v₁ k₁) = s(u k₂, v₂ k₂) := congrArg Subtype.val hEq
  rcases Sym2.eq_iff.mp hsEq with ⟨hu_eq, hv_eq⟩ | ⟨huv, hvu⟩
  · have hk_eq : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
      · exact absurd hu_eq (hk₂.2.1 k₁ hlt)
      · exact heq
      · exact absurd hu_eq.symm (hk₁.2.1 k₂ hgt)
    apply Subtype.ext
    ext d
    dsimp only
    by_cases hdk : d = k₁
    · subst hdk; simpa [hk_eq] using hv_eq
    · rw [← hk₁.1.2 d hdk, ← hk₂.1.2 d (hk_eq ▸ hdk)]
  · exfalso
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · have hv₂k₁ : v₂ k₁ = v₂ k₂ :=
        (hk₂.1.2 k₁ (ne_of_lt hlt)).symm.trans huv
      exact hk₂.2.2.1 k₁ hlt hv₂k₁
    · exact hk₁.1.1 (hvu.trans (congrArg u heq.symm)).symm
    · have hv₁k₂ : v₁ k₂ = v₁ k₁ :=
        (hk₁.1.2 k₂ (ne_of_lt hgt)).symm.trans hvu.symm
      exact hk₁.2.2.1 k₂ hgt hv₁k₂

/-- **Pairwise-peg degree bound**: every configuration `u` in `hanoiGraph G ι` has degree at most
`(Fintype.card V).choose 2`. -/
theorem hanoiGraph_degree_le {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [LinearOrder ι] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (u : ι → V) :
    (hanoiGraph G ι).degree u ≤ Nat.choose (Fintype.card V) 2 :=
  (hanoiGraph_degree_le_card_edgeFinset G u).trans G.card_edgeFinset_le_card_choose_two

/-- The maximum degree of `hanoiGraph G ι` is at most `#G.edgeFinset`. -/
theorem maxDegree_hanoiGraph_le_card_edgeFinset {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [LinearOrder ι] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (hanoiGraph G ι).maxDegree ≤ #G.edgeFinset :=
  _root_.SimpleGraph.maxDegree_le_of_forall_degree_le _ _ (hanoiGraph_degree_le_card_edgeFinset G)

/-- **Maximum degree bound**: `(hanoiGraph G ι).maxDegree ≤ Nat.choose (Fintype.card V) 2`. -/
theorem maxDegree_hanoiGraph_le {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [LinearOrder ι] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (hanoiGraph G ι).maxDegree ≤ Nat.choose (Fintype.card V) 2 :=
  (maxDegree_hanoiGraph_le_card_edgeFinset G).trans G.card_edgeFinset_le_card_choose_two

/-- **Connectedness of classical multi-peg Hanoi graphs**: whenever there are at least `3` pegs
(`3 ≤ Fintype.card V`), `hanoiGraph (⊤ : SimpleGraph V) (Fin n)` is connected for every
`n : ℕ`. -/
theorem connected_hanoiGraph_top {V : Type*} [Fintype V] (hV : 3 ≤ Fintype.card V) :
    ∀ n : ℕ, (hanoiGraph (⊤ : _root_.SimpleGraph V) (Fin n)).Connected
  | 0 => by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact _root_.SimpleGraph.Connected.of_subsingleton
  | n + 1 => by
    classical
    have ih := connected_hanoiGraph_top hV n
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine (_root_.SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ ?_, inferInstance⟩
    let G := hanoiGraph (⊤ : _root_.SimpleGraph V) (Fin (n + 1))
    have hslice_reach : ∀ r : V, ∀ x y : Fin (n + 1) → V,
        x ∈ hanoiSlice n r → y ∈ hanoiSlice n r → G.Reachable x y := by
      intro r x y hx hy
      have hconn_slice : (G.induce (hanoiSlice n r)).Connected :=
        (hanoiGraphSliceIso (⊤ : _root_.SimpleGraph V) n r).connected_iff.mpr ih
      exact (hconn_slice ⟨x, hx⟩ ⟨y, hy⟩).map
        (_root_.SimpleGraph.Embedding.induce (G := G) (hanoiSlice n r)).toHom
    set r := u (Fin.last n)
    set s := v (Fin.last n)
    by_cases hrs : r = s
    · exact hslice_reach r u v rfl hrs.symm
    · have hlt : ({r, s} : Finset V).card < Fintype.card V := by
        rw [Finset.card_pair hrs]
        omega
      obtain ⟨t, ht⟩ := Finset.exists_notMem_of_card_lt_enatCard (α := V) (by simpa)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      let u' : Fin (n + 1) → V := hanoiSliceExtend n r (fun _ ↦ t)
      let v' : Fin (n + 1) → V := hanoiSliceExtend n s (fun _ ↦ t)
      have hu'_mem : u' ∈ hanoiSlice n r := hanoiSliceExtend_mem_hanoiSlice _ _ _
      have hv'_mem : v' ∈ hanoiSlice n s := hanoiSliceExtend_mem_hanoiSlice _ _ _
      have hadj_u'v' : G.Adj u' v' := by
        rw [hanoiGraph_adj_iff, restrictedHanoi_adj_between_slices_iff hrs hu'_mem hv'_mem]
        refine ⟨by simpa using hrs, fun d ↦ ?_, ?_⟩
        · simpa [u'] using ht
        · ext d
          simp [u', v', hanoiSliceRestrict]
      exact (hslice_reach r u u' rfl hu'_mem).trans
        (hadj_u'v'.reachable.trans (hslice_reach s v' v hv'_mem rfl))

/-- Generalization of `PaperLib.SimpleGraph.connected_hanoiGraph_top` to an arbitrary finite
linearly ordered disc set `ι`. -/
theorem connected_hanoiGraph_top_of_finite {V ι : Type*} [Fintype V] [Finite ι] [LinearOrder ι]
    (hV : 3 ≤ Fintype.card V) :
    (hanoiGraph (⊤ : _root_.SimpleGraph V) ι).Connected := by
  let inst : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃o Fin (@Fintype.card ι inst) :=
    (@Fintype.orderIsoFinOfCardEq ι _ inst _ rfl).symm
  exact (PaperLib.SimpleGraph.Iso.hanoiGraph
    (RelIso.refl (⊤ : _root_.SimpleGraph V).Adj) e).connected_iff.mpr
    (connected_hanoiGraph_top hV (@Fintype.card ι inst))

end DegreeAndConnectivity

section FacetsAndBoundaries
variable {V : Type*}

/-- The **Hanoi facet** `hanoiFacet i j ι`: the set of configurations `u : ι → V` in which no disc
rests on peg `i` or peg `j`. -/
@[expose] def hanoiFacet (i j : V) (ι : Type*) : Set (ι → V) :=
  {u | ∀ d : ι, u d ≠ i ∧ u d ≠ j}

/-- Membership characterization for `PaperLib.SimpleGraph.hanoiFacet`. -/
@[grind =]
theorem mem_hanoiFacet_iff {i j : V} {ι : Type*} {u : ι → V} :
    u ∈ hanoiFacet i j ι ↔ ∀ d : ι, u d ≠ i ∧ u d ≠ j := .rfl

/-- `PaperLib.SimpleGraph.hanoiFacet` is symmetric in the two excluded pegs `i` and `j`. -/
theorem hanoiFacet_symm (i j : V) (ι : Type*) : hanoiFacet i j ι = hanoiFacet j i ι := by
  ext u
  simp [mem_hanoiFacet_iff, and_comm]

/-- Canonical equivalence between `hanoiFacet i j ι` and functions `ι → ({i, j}ᶜ : Set V)`. -/
@[expose] def hanoiFacetEquiv (i j : V) (ι : Type*) :
    hanoiFacet i j ι ≃ (ι → ({i, j}ᶜ : Set V)) where
  toFun u d := ⟨u.1 d, fun h ↦ h.elim (u.2 d).1 (u.2 d).2⟩
  invFun f := ⟨fun d ↦ (f d).1, fun d ↦ ⟨fun h ↦ (f d).2 (.inl h), fun h ↦ (f d).2 (.inr h)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- On finite `V` and `ι` with `i ≠ j`, `(hanoiFacet i j ι).ncard = (Nat.card V - 2) ^ Nat.card ι`.
-/
theorem ncard_hanoiFacet_of_finite {ι : Type*} [Finite V] [Finite ι] {i j : V} (hij : i ≠ j) :
    (hanoiFacet i j ι).ncard = (Nat.card V - 2) ^ Nat.card ι := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (hanoiFacetEquiv i j ι), Nat.card_fun,
    Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_pair hij]

/-- On `Fintype` `V` and `ι` with `i ≠ j`,
`(hanoiFacet i j ι).ncard = (Fintype.card V - 2) ^ Fintype.card ι`. -/
theorem ncard_hanoiFacet {ι : Type*} [Fintype V] [Fintype ι] {i j : V} (hij : i ≠ j) :
    (hanoiFacet i j ι).ncard = (Fintype.card V - 2) ^ Fintype.card ι := by
  rw [ncard_hanoiFacet_of_finite hij, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- Intersecting `hanoiFacet i j (Fin (n + 1))` with the `i`-slice is empty. -/
@[simp]
theorem hanoiFacet_inter_hanoiSlice_of_eq_left (i j : V) (n : ℕ) :
    hanoiFacet i j (Fin (n + 1)) ∩ hanoiSlice n i = ∅ := by
  ext u
  simp only [Set.mem_inter_iff, mem_hanoiFacet_iff, mem_hanoiSlice_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hu hlast
  exact (hu (Fin.last n)).1 hlast

/-- Intersecting `hanoiFacet i j (Fin (n + 1))` with the `j`-slice is empty. -/
@[simp]
theorem hanoiFacet_inter_hanoiSlice_of_eq_right (i j : V) (n : ℕ) :
    hanoiFacet i j (Fin (n + 1)) ∩ hanoiSlice n j = ∅ := by
  rw [hanoiFacet_symm, hanoiFacet_inter_hanoiSlice_of_eq_left]

/-- For a third peg `k ∉ {i, j}`, extending `hanoiFacet i j (Fin n)` by `k` yields
`hanoiFacet i j (Fin (n + 1)) ∩ hanoiSlice n k`. -/
theorem hanoiFacet_inter_hanoiSlice_eq_extend_image {i j k : V} (hki : k ≠ i) (hkj : k ≠ j)
    (n : ℕ) :
    hanoiFacet i j (Fin (n + 1)) ∩ hanoiSlice n k =
      hanoiSliceExtend n k '' hanoiFacet i j (Fin n) := by
  ext u
  simp only [Set.mem_inter_iff, mem_hanoiFacet_iff, mem_hanoiSlice_iff, Set.mem_image]
  constructor
  · rintro ⟨hu, hlast⟩
    refine ⟨hanoiSliceRestrict n u, fun d ↦ ?_, ?_⟩
    · exact hu d.castSucc
    · exact hanoiSliceExtend_hanoiSliceRestrict hlast
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun d ↦ ?_, by simp⟩
    cases d using Fin.lastCases with
    | last => simpa using ⟨hki, hkj⟩
    | cast d' => simpa using hw d'

/-- **Slice projection of a facet**: for `k ≠ i` and `k ≠ j`, restricting
`hanoiFacet i j (Fin (n + 1)) ∩ hanoiSlice n k` to the first `n` discs gives
`hanoiFacet i j (Fin n)`. -/
theorem hanoiFacet_inter_hanoiSlice_eq_image {i j k : V} (hki : k ≠ i) (hkj : k ≠ j) (n : ℕ) :
    hanoiSliceRestrict n '' (hanoiFacet i j (Fin (n + 1)) ∩ hanoiSlice n k) =
      hanoiFacet i j (Fin n) := by
  rw [hanoiFacet_inter_hanoiSlice_eq_extend_image hki hkj n, Set.image_image]
  ext w
  simp

/-- Cardinality of a facet slice `hanoiFacet i j (Fin (n + 1)) ∩ hanoiSlice n k` for
finite `V` (`Nat.card` form). -/
theorem ncard_hanoiFacet_inter_hanoiSlice_of_finite [Finite V] {i j k : V} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (n : ℕ) :
    (hanoiFacet i j (Fin (n + 1)) ∩ hanoiSlice n k).ncard = (Nat.card V - 2) ^ n := by
  rw [hanoiFacet_inter_hanoiSlice_eq_extend_image hki hkj n,
    Set.ncard_image_of_injective _ (hanoiSliceExtend_injective n k),
    ncard_hanoiFacet_of_finite hij, show Nat.card (Fin n) = n by simp]

/-- Cardinality of a facet slice `hanoiFacet i j (Fin (n + 1)) ∩ hanoiSlice n k` for
`Fintype V`. -/
theorem ncard_hanoiFacet_inter_hanoiSlice [Fintype V] {i j k : V} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) (n : ℕ) :
    (hanoiFacet i j (Fin (n + 1)) ∩ hanoiSlice n k).ncard =
      (Fintype.card V - 2) ^ n := by
  rw [ncard_hanoiFacet_inter_hanoiSlice_of_finite hij hki hkj n, Nat.card_eq_fintype_card]

/-- The **slice boundary** `hanoiSliceBoundary G n i j`: configurations in `hanoiSlice n i`
that admit at least one neighbor in `hanoiSlice n j` inside `hanoiGraph G (Fin (n + 1))`. -/
@[expose] def hanoiSliceBoundary (G : _root_.SimpleGraph V) (n : ℕ) (i j : V) :
    Set (Fin (n + 1) → V) :=
  {u ∈ hanoiSlice n i | ∃ v ∈ hanoiSlice n j, (hanoiGraph G (Fin (n + 1))).Adj u v}

/-- Membership characterization for `PaperLib.SimpleGraph.hanoiSliceBoundary`. -/
@[grind =]
theorem mem_hanoiSliceBoundary_iff {G : _root_.SimpleGraph V} {n : ℕ} {i j : V}
    {u : Fin (n + 1) → V} :
    u ∈ hanoiSliceBoundary G n i j ↔
      u ∈ hanoiSlice n i ∧
        ∃ v ∈ hanoiSlice n j, (hanoiGraph G (Fin (n + 1))).Adj u v := .rfl

/-- If distinct pegs `i ≠ j` are not adjacent in `G`, no edge crosses between `hanoiSlice n i`
and `hanoiSlice n j`, so `hanoiSliceBoundary G n i j = ∅`. -/
theorem hanoiSliceBoundary_eq_empty_of_ne_of_not_adj {G : _root_.SimpleGraph V} (n : ℕ) {i j : V}
    (hij : i ≠ j) (hnot : ¬ G.Adj i j) : hanoiSliceBoundary G n i j = ∅ := by
  ext u
  simp only [mem_hanoiSliceBoundary_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hu ⟨v, hv, hadj⟩
  rw [hanoiGraph_adj_iff] at hadj
  exact hnot ((restrictedHanoi_adj_between_slices_iff hij hu hv).mp hadj).1

/-- **Boundary-facet characterization**: whenever `G.Adj i j`, the slice boundary
`hanoiSliceBoundary G n i j` is the `hanoiSliceExtend n i`-image of `hanoiFacet i j (Fin n)`. -/
theorem hanoiSliceBoundary_eq_image_hanoiFacet {G : _root_.SimpleGraph V} (n : ℕ) {i j : V}
    (hadj : G.Adj i j) :
    hanoiSliceBoundary G n i j = hanoiSliceExtend n i '' hanoiFacet i j (Fin n) := by
  ext u
  simp only [mem_hanoiSliceBoundary_iff, Set.mem_image, mem_hanoiFacet_iff]
  constructor
  · rintro ⟨hu, v, hv, huv⟩
    rw [hanoiGraph_adj_iff] at huv
    have hbet := (restrictedHanoi_adj_between_slices_iff hadj.ne hu hv).mp huv
    refine ⟨hanoiSliceRestrict n u, fun d ↦ ?_, ?_⟩
    · exact hbet.2.1 d
    · exact hanoiSliceExtend_hanoiSliceRestrict hu
  · rintro ⟨w, hw, rfl⟩
    refine ⟨hanoiSliceExtend_mem_hanoiSlice n i w, hanoiSliceExtend n j w,
      hanoiSliceExtend_mem_hanoiSlice n j w, ?_⟩
    rw [hanoiGraph_adj_iff,
      restrictedHanoi_adj_between_slices_iff hadj.ne
        (hanoiSliceExtend_mem_hanoiSlice n i w)
        (hanoiSliceExtend_mem_hanoiSlice n j w)]
    refine ⟨hadj, fun d ↦ ?_, by ext d; simp [hanoiSliceRestrict]⟩
    simpa using hw d

/-- Restricting `hanoiSliceBoundary G n i j` to the first `n` discs recovers
`hanoiFacet i j (Fin n)` whenever `G.Adj i j`. -/
theorem hanoiSliceRestrict_image_hanoiSliceBoundary {G : _root_.SimpleGraph V} (n : ℕ) {i j : V}
    (hadj : G.Adj i j) :
    hanoiSliceRestrict n '' hanoiSliceBoundary G n i j = hanoiFacet i j (Fin n) := by
  rw [hanoiSliceBoundary_eq_image_hanoiFacet n hadj, Set.image_image]
  ext w
  simp

/-- Exact boundary size between adjacent slices on finite `V` (`Nat.card` form). -/
theorem ncard_hanoiSliceBoundary_of_finite [Finite V] {G : _root_.SimpleGraph V} (n : ℕ) {i j : V}
    (hadj : G.Adj i j) :
    (hanoiSliceBoundary G n i j).ncard = (Nat.card V - 2) ^ n := by
  rw [hanoiSliceBoundary_eq_image_hanoiFacet n hadj,
    Set.ncard_image_of_injective _ (hanoiSliceExtend_injective n i),
    ncard_hanoiFacet_of_finite hadj.ne, show Nat.card (Fin n) = n by simp]

/-- Exact boundary size between adjacent slices on `Fintype V`:
`(hanoiSliceBoundary G n i j).ncard = (Fintype.card V - 2) ^ n`. -/
theorem ncard_hanoiSliceBoundary [Fintype V] {G : _root_.SimpleGraph V} (n : ℕ) {i j : V}
    (hadj : G.Adj i j) :
    (hanoiSliceBoundary G n i j).ncard = (Fintype.card V - 2) ^ n := by
  rw [ncard_hanoiSliceBoundary_of_finite n hadj, Nat.card_eq_fintype_card]

/-- Any state `v ∈ hanoiSlice n j` adjacent to `u ∈ hanoiSlice n i` across
distinct slices `i ≠ j` must equal `Function.update u (Fin.last n) j`. -/
theorem eq_update_last_of_mem_hanoiSlice_adj {G : _root_.SimpleGraph V} {n : ℕ} {i j : V}
    (hij : i ≠ j) {u v : Fin (n + 1) → V} (hu : u ∈ hanoiSlice n i) (hv : v ∈ hanoiSlice n j)
    (hadj : (hanoiGraph G (Fin (n + 1))).Adj u v) :
    v = Function.update u (Fin.last n) j :=
  ((restrictedHanoi_adj_between_slices_update_iff hij hu hv).mp
    (hanoiGraph_adj_iff.mp hadj)).2.2

/-- Every boundary configuration `u ∈ hanoiSliceBoundary G n i j` (with `G.Adj i j`) is adjacent
in `hanoiGraph G (Fin (n + 1))` to `Function.update u (Fin.last n) j`, which lies in
`hanoiSliceBoundary G n j i`. -/
theorem hanoiSliceBoundary_adj_update {G : _root_.SimpleGraph V} {n : ℕ} {i j : V}
    (hadj : G.Adj i j) {u : Fin (n + 1) → V} (hu : u ∈ hanoiSliceBoundary G n i j) :
    Function.update u (Fin.last n) j ∈ hanoiSliceBoundary G n j i ∧
      (hanoiGraph G (Fin (n + 1))).Adj u (Function.update u (Fin.last n) j) := by
  rcases hu with ⟨hu_slice, v, hv_slice, huv⟩
  have hv_eq := eq_update_last_of_mem_hanoiSlice_adj hadj.ne hu_slice hv_slice huv
  subst hv_eq
  exact ⟨⟨hv_slice, u, hu_slice, huv.symm⟩, huv⟩

/-- **Unique partner property**: when `G.Adj i j`, each `u ∈ hanoiSliceBoundary G n i j` has a
unique neighbor `v ∈ hanoiSlice n j` in `hanoiGraph G (Fin (n + 1))`, namely
`Function.update u (Fin.last n) j`. -/
theorem existsUnique_hanoiSlice_adj_of_mem_boundary {G : _root_.SimpleGraph V} {n : ℕ} {i j : V}
    (hadj : G.Adj i j) {u : Fin (n + 1) → V} (hu : u ∈ hanoiSliceBoundary G n i j) :
    ∃! v, v ∈ hanoiSlice n j ∧ (hanoiGraph G (Fin (n + 1))).Adj u v := by
  have hupd := hanoiSliceBoundary_adj_update hadj hu
  refine ⟨Function.update u (Fin.last n) j, ⟨hupd.1.1, hupd.2⟩, fun v ⟨hv, huv⟩ ↦ ?_⟩
  exact eq_update_last_of_mem_hanoiSlice_adj hadj.ne hu.1 hv huv

/-- Canonical matching bijection between `hanoiSliceBoundary G n i j` and
`hanoiSliceBoundary G n j i` via `u ↦ Function.update u (Fin.last n) j` when `G.Adj i j`. -/
@[expose] def hanoiSliceBoundaryEquiv {G : _root_.SimpleGraph V} (n : ℕ) {i j : V}
    (hadj : G.Adj i j) :
    hanoiSliceBoundary G n i j ≃ hanoiSliceBoundary G n j i where
  toFun u := ⟨Function.update u.1 (Fin.last n) j, (hanoiSliceBoundary_adj_update hadj u.2).1⟩
  invFun v := ⟨Function.update v.1 (Fin.last n) i, (hanoiSliceBoundary_adj_update hadj.symm v.2).1⟩
  left_inv u := Subtype.ext <| by
    dsimp only
    have hu : u.1 (Fin.last n) = i := u.2.1
    rw [Function.update_idem, Function.update_eq_self_iff.mpr hu.symm]
  right_inv v := Subtype.ext <| by
    dsimp only
    have hv : v.1 (Fin.last n) = j := v.2.1
    rw [Function.update_idem, Function.update_eq_self_iff.mpr hv.symm]

/-- Evaluation of `PaperLib.SimpleGraph.hanoiSliceBoundaryEquiv`. -/
@[simp]
theorem hanoiSliceBoundaryEquiv_apply {G : _root_.SimpleGraph V} (n : ℕ) {i j : V}
    (hadj : G.Adj i j) (u : hanoiSliceBoundary G n i j) :
    (hanoiSliceBoundaryEquiv n hadj u : Fin (n + 1) → V) = Function.update u.1 (Fin.last n) j :=
  rfl

/-- Evaluation of `(PaperLib.SimpleGraph.hanoiSliceBoundaryEquiv n hadj).symm`. -/
@[simp]
theorem hanoiSliceBoundaryEquiv_symm_apply {G : _root_.SimpleGraph V} (n : ℕ) {i j : V}
    (hadj : G.Adj i j) (v : hanoiSliceBoundary G n j i) :
    ((hanoiSliceBoundaryEquiv n hadj).symm v : Fin (n + 1) → V) =
      Function.update v.1 (Fin.last n) i :=
  rfl

/-- Every vertex `u ∈ hanoiSliceBoundary G n i j` is adjacent in `hanoiGraph G (Fin (n + 1))` to
its image under `hanoiSliceBoundaryEquiv n hadj`. -/
theorem hanoiSliceBoundaryEquiv_adj {G : _root_.SimpleGraph V} (n : ℕ) {i j : V}
    (hadj : G.Adj i j) (u : hanoiSliceBoundary G n i j) :
    (hanoiGraph G (Fin (n + 1))).Adj u.1 (hanoiSliceBoundaryEquiv n hadj u).1 :=
  (hanoiSliceBoundary_adj_update hadj u.2).2

/-- The bipartite subgraph of `hanoiGraph G (Fin (n + 1))` formed by all edges crossing between
`hanoiSlice n i` and `hanoiSlice n j`, supported on
`hanoiSliceBoundary G n i j ∪ hanoiSliceBoundary G n j i`. -/
@[expose] def hanoiSliceMatching (G : _root_.SimpleGraph V) (n : ℕ) (i j : V) :
    (hanoiGraph G (Fin (n + 1))).Subgraph where
  verts := hanoiSliceBoundary G n i j ∪ hanoiSliceBoundary G n j i
  Adj u v :=
    ((u ∈ hanoiSlice n i ∧ v ∈ hanoiSlice n j) ∨
      (u ∈ hanoiSlice n j ∧ v ∈ hanoiSlice n i)) ∧
      (hanoiGraph G (Fin (n + 1))).Adj u v
  adj_sub h := h.2
  edge_vert := by
    rintro u v ⟨⟨hu, hv⟩ | ⟨hu, hv⟩, hadj⟩
    · exact .inl ⟨hu, v, hv, hadj⟩
    · exact .inr ⟨hu, v, hv, hadj⟩
  symm.symm u v h := by
    rcases h with ⟨⟨hu, hv⟩ | ⟨hu, hv⟩, hadj⟩
    · exact ⟨.inr ⟨hv, hu⟩, hadj.symm⟩
    · exact ⟨.inl ⟨hv, hu⟩, hadj.symm⟩

/-- Definitional characterization of adjacency in `PaperLib.SimpleGraph.hanoiSliceMatching`. -/
@[grind =]
theorem hanoiSliceMatching_adj_iff (G : _root_.SimpleGraph V) (n : ℕ) (i j : V)
    (u v : Fin (n + 1) → V) :
    (hanoiSliceMatching G n i j).Adj u v ↔
      ((u ∈ hanoiSlice n i ∧ v ∈ hanoiSlice n j) ∨
        (u ∈ hanoiSlice n j ∧ v ∈ hanoiSlice n i)) ∧
        (hanoiGraph G (Fin (n + 1))).Adj u v := .rfl

/-- Whenever `G.Adj i j`, the inter-slice cut subgraph `hanoiSliceMatching G n i j` is a matching
in `hanoiGraph G (Fin (n + 1))`. -/
theorem isMatching_hanoiSliceMatching {G : _root_.SimpleGraph V} (n : ℕ) {i j : V}
    (hadj : G.Adj i j) :
    (hanoiSliceMatching G n i j).IsMatching := by
  intro u hu
  change u ∈ hanoiSliceBoundary G n i j ∨ u ∈ hanoiSliceBoundary G n j i at hu
  rcases hu with hu | hu
  · refine ⟨Function.update u (Fin.last n) j, ?_, fun v hv ↦ ?_⟩
    · have hupd := hanoiSliceBoundary_adj_update hadj hu
      exact (hanoiSliceMatching_adj_iff G n i j _ _).mpr ⟨.inl ⟨hu.1, hupd.1.1⟩, hupd.2⟩
    · dsimp only at hv
      rw [hanoiSliceMatching_adj_iff] at hv
      rcases hv with ⟨⟨_, hvj⟩ | ⟨huj, _⟩, huv⟩
      · exact eq_update_last_of_mem_hanoiSlice_adj hadj.ne hu.1 hvj huv
      · exact absurd (hu.1.symm.trans huj) hadj.ne
  · refine ⟨Function.update u (Fin.last n) i, ?_, fun v hv ↦ ?_⟩
    · have hupd := hanoiSliceBoundary_adj_update hadj.symm hu
      exact (hanoiSliceMatching_adj_iff G n i j _ _).mpr ⟨.inr ⟨hu.1, hupd.1.1⟩, hupd.2⟩
    · dsimp only at hv
      rw [hanoiSliceMatching_adj_iff] at hv
      rcases hv with ⟨⟨hui, _⟩ | ⟨_, hvi⟩, huv⟩
      · exact absurd (hui.symm.trans hu.1) hadj.ne
      · exact eq_update_last_of_mem_hanoiSlice_adj hadj.ne.symm hu.1 hvi huv

/-- Equivalence between `hanoiSliceBoundary G n i j` and the edge set of
`hanoiSliceMatching G n i j` whenever `G.Adj i j`. -/
@[expose] noncomputable def hanoiSliceBoundaryEquivMatchingEdgeSet {G : _root_.SimpleGraph V}
    (n : ℕ) {i j : V} (hadj : G.Adj i j) :
    hanoiSliceBoundary G n i j ≃ (hanoiSliceMatching G n i j).edgeSet where
  toFun u :=
    ⟨s(u.1, Function.update u.1 (Fin.last n) j), by
      have hupd := hanoiSliceBoundary_adj_update hadj u.2
      exact (hanoiSliceMatching G n i j).mem_edgeSet.mpr
        ((hanoiSliceMatching_adj_iff G n i j _ _).mpr ⟨.inl ⟨u.2.1, hupd.1.1⟩, hupd.2⟩)⟩
  invFun e := by
    classical
    refine ⟨if e.1.out.1 ∈ hanoiSlice n i then e.1.out.1 else e.1.out.2, ?_⟩
    have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
    have hadj_out : (hanoiSliceMatching G n i j).Adj e.1.out.1 e.1.out.2 :=
      (hanoiSliceMatching G n i j).mem_edgeSet.mp (hout.symm ▸ e.2)
    rw [hanoiSliceMatching_adj_iff] at hadj_out
    split_ifs with h1
    · rcases hadj_out with ⟨⟨_, h2⟩ | ⟨h2, _⟩, hadj'⟩
      · exact ⟨h1, e.1.out.2, h2, hadj'⟩
      · exact absurd (h1.symm.trans h2) hadj.ne
    · rcases hadj_out with ⟨⟨h1', _⟩ | ⟨h2, h1'⟩, hadj'⟩
      · exact absurd h1' h1
      · exact ⟨h1', e.1.out.1, h2, hadj'.symm⟩
  left_inv u := Subtype.ext <| by
    classical
    dsimp only
    let e : Sym2 (Fin (n + 1) → V) := s(u.1, Function.update u.1 (Fin.last n) j)
    have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
    have hupd : Function.update u.1 (Fin.last n) j ∈ hanoiSlice n j :=
      (hanoiSliceBoundary_adj_update hadj u.2).1.1
    rcases Sym2.eq_iff.mp hout with ⟨h1, _⟩ | ⟨h1, h2⟩
    · simp [e, h1, u.2.1]
    · have hnot : e.out.1 ∉ hanoiSlice n i := fun hmem ↦
        hadj.ne ((h1 ▸ hmem).symm.trans hupd)
      simp [e, hnot, h2]
  right_inv e := Subtype.ext <| by
    classical
    dsimp only
    have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
    have hadj_out : (hanoiSliceMatching G n i j).Adj e.1.out.1 e.1.out.2 :=
      (hanoiSliceMatching G n i j).mem_edgeSet.mp (hout.symm ▸ e.2)
    rw [hanoiSliceMatching_adj_iff] at hadj_out
    split_ifs with h1
    · rcases hadj_out with ⟨⟨_, h2⟩ | ⟨h2, _⟩, hadj'⟩
      · have hupd := eq_update_last_of_mem_hanoiSlice_adj hadj.ne h1 h2 hadj'
        rw [← hupd]
        exact hout
      · exact absurd (h1.symm.trans h2) hadj.ne
    · rcases hadj_out with ⟨⟨h1', _⟩ | ⟨h2, h1'⟩, hadj'⟩
      · exact absurd h1' h1
      · have hupd := eq_update_last_of_mem_hanoiSlice_adj hadj.ne h1' h2 hadj'.symm
        rw [← hupd, Sym2.eq_swap]
        exact hout

/-- The matching `hanoiSliceMatching G n i j` contains `(Nat.card V - 2) ^ n` edges on finite
`V` whenever `G.Adj i j` (`Nat.card` form). -/
theorem ncard_edgeSet_hanoiSliceMatching_of_finite [Finite V] {G : _root_.SimpleGraph V} (n : ℕ)
    {i j : V} (hadj : G.Adj i j) :
    (hanoiSliceMatching G n i j).edgeSet.ncard = (Nat.card V - 2) ^ n := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (hanoiSliceBoundaryEquivMatchingEdgeSet n hadj),
    Nat.card_coe_set_eq, ncard_hanoiSliceBoundary_of_finite n hadj]

/-- The matching `hanoiSliceMatching G n i j` contains `(Fintype.card V - 2) ^ n` edges whenever
`G.Adj i j`. -/
theorem ncard_edgeSet_hanoiSliceMatching [Fintype V] {G : _root_.SimpleGraph V} (n : ℕ) {i j : V}
    (hadj : G.Adj i j) :
    (hanoiSliceMatching G n i j).edgeSet.ncard = (Fintype.card V - 2) ^ n := by
  rw [ncard_edgeSet_hanoiSliceMatching_of_finite n hadj, Nat.card_eq_fintype_card]

end FacetsAndBoundaries

section BenchmarkWitnesses

/- `hanoiGraph (⊤ : SimpleGraph (Fin 3)) (Fin 2)` (classical `H_2^3`) is connected. -/
example :
    (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 3)) (Fin 2)).Connected :=
  connected_hanoiGraph_top (by decide) 2

/-- Sharpness of `3 ≤ Fintype.card V`: `hanoiGraph (⊤ : SimpleGraph (Fin 2)) (Fin 2)` (`H_2^2`)
is disconnected because the large disc cannot change peg on `2` pegs. -/
theorem not_connected_hanoiGraph_top_fin_two_fin_two :
    ¬ (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 2)) (Fin 2)).Connected := by
  intro hconn
  have hreach : (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 2)) (Fin 2)).Reachable
      (fun _ ↦ 0) (fun _ ↦ 1) := hconn _ _
  obtain ⟨w⟩ := hreach
  have hlast : ∀ u v : Fin 2 → Fin 2,
      (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 2)) (Fin 2)).Adj u v → u 1 = v 1 := by
    intro u v hadj
    by_contra hne
    have h01 : u 1 ≠ v 1 := hne
    have hu : u ∈ hanoiSlice 1 (u 1) := rfl
    have hv : v ∈ hanoiSlice 1 (v 1) := rfl
    have hbet := (restrictedHanoi_adj_between_slices_iff h01 hu hv).mp
      (hanoiGraph_adj_iff.mp hadj)
    have h0 := hbet.2.1 0
    have hdom : u 0 = u 1 ∨ u 0 = v 1 := by omega
    exact hdom.elim h0.1 h0.2
  have hwalk : ∀ {u v : Fin 2 → Fin 2},
      (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 2)) (Fin 2)).Walk u v → u 1 = v 1 := by
    intro u v p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hlast _ _ hadj).trans ih
  exact absurd (hwalk w) (by decide)

/- Sharpness of `PaperLib.SimpleGraph.hanoiGraph_degree_le` and `maxDegree_hanoiGraph_le` on
`Fin 3`: split configuration `![0, 1]` achieves `degree = Nat.choose 3 2 = 3`, and `maxDegree = 3`.
-/
example :
    (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 3)) (Fin 2)).degree ![0, 1] = 3 ∧
      (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 3)) (Fin 2)).maxDegree = 3 := by
  have hle : (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 3)) (Fin 2)).maxDegree ≤ 3 := by
    simpa using maxDegree_hanoiGraph_le (ι := Fin 2) (⊤ : _root_.SimpleGraph (Fin 3))
  have hdeg : (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 3)) (Fin 2)).degree ![0, 1] = 3 := by
    have hdeg_le : (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 3)) (Fin 2)).degree ![0, 1] ≤ 3 :=
      (_root_.SimpleGraph.degree_le_maxDegree
        (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 3)) (Fin 2)) ![0, 1]).trans hle
    have hsub : ({![1, 1], ![2, 1], ![0, 2]} : Finset (Fin 2 → Fin 3)) ⊆
        (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 3)) (Fin 2)).neighborFinset ![0, 1] := by
      intro v hv
      rw [_root_.SimpleGraph.mem_neighborFinset, hanoiGraph_adj_iff, restrictedHanoi_adj_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · refine ⟨0, ⟨by decide, fun d hd ↦ by fin_cases d <;> simp_all⟩,
          fun d hd ↦ by fin_cases d <;> simp_all, fun d hd ↦ by fin_cases d <;> simp_all,
          by simp⟩
      · refine ⟨0, ⟨by decide, fun d hd ↦ by fin_cases d <;> simp_all⟩,
          fun d hd ↦ by fin_cases d <;> simp_all, fun d hd ↦ by fin_cases d <;> simp_all,
          by simp⟩
      · refine ⟨1, ⟨by decide, fun d hd ↦ by fin_cases d <;> simp_all⟩,
          fun d hd ↦ by fin_cases d <;> simp_all, fun d hd ↦ by fin_cases d <;> simp_all,
          by simp⟩
    have hcard : ({![1, 1], ![2, 1], ![0, 2]} : Finset (Fin 2 → Fin 3)).card = 3 := by decide
    have h3 : 3 ≤ (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 3)) (Fin 2)).degree ![0, 1] := by
      rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
      exact hcard.symm.trans_le (Finset.card_le_card hsub)
    omega
  refine ⟨hdeg, le_antisymm hle ?_⟩
  rw [← hdeg]
  exact _root_.SimpleGraph.degree_le_maxDegree
    (hanoiGraph (⊤ : _root_.SimpleGraph (Fin 3)) (Fin 2)) ![0, 1]

/- On `Fin 3` with `Fin 2` discs, each adjacent slice boundary of `⊤` has size `(3 - 2)^1 = 1`
(and the corresponding facet `hanoiFacet 0 1 (Fin 1)` has size `1`). -/
example :
    (hanoiSliceBoundary (⊤ : _root_.SimpleGraph (Fin 3)) 1 0 1).ncard = 1 ∧
      (hanoiFacet (0 : Fin 3) 1 (Fin 1)).ncard = 1 := by
  have hadj : (⊤ : _root_.SimpleGraph (Fin 3)).Adj 0 1 := by decide
  rw [ncard_hanoiSliceBoundary 1 hadj, ncard_hanoiFacet (show (0 : Fin 3) ≠ 1 by decide)]
  norm_num

/- On `Fin 4` with `Fin 2` discs, each adjacent slice boundary of `⊤` has size `(4 - 2)^1 = 2`
(and `hanoiFacet 0 1 (Fin 1)` has size `2`). -/
example :
    (hanoiSliceBoundary (⊤ : _root_.SimpleGraph (Fin 4)) 1 0 1).ncard = 2 ∧
      (hanoiFacet (0 : Fin 4) 1 (Fin 1)).ncard = 2 := by
  have hadj : (⊤ : _root_.SimpleGraph (Fin 4)).Adj 0 1 := by decide
  rw [ncard_hanoiSliceBoundary 1 hadj, ncard_hanoiFacet (show (0 : Fin 4) ≠ 1 by decide)]
  norm_num

/- On `Fin 4` with `Fin 3` discs, each adjacent slice boundary of `⊤` has size `(4 - 2)^2 = 4`,
and the matching subgraph `hanoiSliceMatching ⊤ 2 0 1` has `4` edges. -/
example :
    (hanoiSliceBoundary (⊤ : _root_.SimpleGraph (Fin 4)) 2 0 1).ncard = 4 ∧
      (hanoiSliceMatching (⊤ : _root_.SimpleGraph (Fin 4)) 2 0 1).edgeSet.ncard = 4 := by
  have hadj : (⊤ : _root_.SimpleGraph (Fin 4)).Adj 0 1 := by decide
  rw [ncard_hanoiSliceBoundary 2 hadj, ncard_edgeSet_hanoiSliceMatching 2 hadj]
  norm_num

/- On `Fin 2` with `Fin 2` discs, the slice boundary between `0` and `1` is empty
(`(2 - 2)^1 = 0`). -/
example :
    (hanoiSliceBoundary (⊤ : _root_.SimpleGraph (Fin 2)) 1 0 1).ncard = 0 := by
  have hadj : (⊤ : _root_.SimpleGraph (Fin 2)).Adj 0 1 := by decide
  rw [ncard_hanoiSliceBoundary 1 hadj]
  norm_num

/- Non-complete movement graph example on `Fin 3`: in the path `0 - 1 - 2`, non-adjacent pegs
`0` and `2` have empty slice boundary (`= ∅`), whereas adjacent pegs `0` and `1` have a matching
of size `1`. -/
example :
    let P3 : _root_.SimpleGraph (Fin 3) :=
      _root_.SimpleGraph.fromRel (fun a b : Fin 3 ↦ a.val + 1 = b.val)
    hanoiSliceBoundary P3 1 0 2 = ∅ ∧ (hanoiSliceBoundary P3 1 0 1).ncard = 1 := by
  intro P3
  have hnot : ¬ P3.Adj 0 2 := by simp [P3]
  have hadj : P3.Adj 0 1 := by simp [P3]
  refine ⟨hanoiSliceBoundary_eq_empty_of_ne_of_not_adj 1 (by decide) hnot, ?_⟩
  rw [ncard_hanoiSliceBoundary 1 hadj]
  norm_num

end BenchmarkWitnesses

end PaperLib.SimpleGraph
