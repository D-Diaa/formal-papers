module

public import PaperLib.Combinatorics.GraphConvexity.Basic
public import PaperLib.Combinatorics.SimpleGraph.IntervalIndex.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic

import Mathlib.Tactic.FinCases

/-!
# Geodesic Hulls, Local Convexity, Halfspaces, and Shadows

This module develops geodesic convexity spaces, geodesic convex hulls, local geodesic convexity
(2-convexity), geodesic halfspaces, osculating sets, Chepoi's shadow operator, and iterated shadow
closure on `SimpleGraph V` carriers, reusing `PaperLib.SimpleGraph.IsConvexSet`,
`PaperLib.SimpleGraph.geodesicInterval`, and `Set.IsConvexityFamily` / `Set.convexityHull`.

## Main declarations

- **Geodesic convexity & hulls**: `SimpleGraph.isConvexSet_iff_geodesicInterval_subset`,
  `SimpleGraph.IsClique.isConvexSet`, `SimpleGraph.geodesicConvexity`,
  `SimpleGraph.isConvexityFamily_geodesicConvexity`, `SimpleGraph.geodesicHull`,
  `SimpleGraph.Iso.image_geodesicHull`, `SimpleGraph.geodesicConvexityClosureOperator`.
- **Local geodesic convexity**: `SimpleGraph.IsLocallyGeodesicConvex`,
  `SimpleGraph.isLocallyGeodesicConvex_iff_dist`,
  `SimpleGraph.isLocallyGeodesicConvex_iff_commonNeighbors`,
  `SimpleGraph.IsConvexSet.isLocallyGeodesicConvex`, `SimpleGraph.IsLocallyGeodesicConvex.inter`,
  `SimpleGraph.Iso.isLocallyGeodesicConvex_image_iff`.
- **Halfspaces, osculation & shadows**: `SimpleGraph.IsGeodesicHalfspace`,
  `SimpleGraph.HalfspaceSeparates`, `SimpleGraph.IsGeodesicHalfspace.separates_iff_geodesicHull`,
  `SimpleGraph.IsOsculating`, `SimpleGraph.geodesicShadow`, `SimpleGraph.IsShadowClosed`,
  `SimpleGraph.IsGeodesicHalfspace.separates_geodesicShadow_iff`.
- **Iterated shadow closure**: `SimpleGraph.geodesicShadowStep`,
  `SimpleGraph.geodesicShadowStep_iterate_stabilizes`, `SimpleGraph.geodesicShadowClosure`,
  `SimpleGraph.IsGeodesicHalfspace.separates_geodesicShadowClosure_iff`,
  `SimpleGraph.not_exists_halfspace_separates_of_not_disjoint_geodesicShadowClosure`.
- **Concrete witnesses**: halfspaces, osculation, shadow closure, local-vs-global convexity, and
  non-separability on `pathGraph 3`, `pathGraph 4`, `cycleGraph 4`, and `diamondGraph`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Geodesic Convexity Space and Geodesic Hulls -/

section GeodesicConvexity

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Characterization of `PaperLib.SimpleGraph.IsConvexSet` via geodesic intervals. -/
theorem isConvexSet_iff_geodesicInterval_subset {S : Set V} :
    IsConvexSet G S ↔ ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → geodesicInterval G u v ⊆ S := by
  rw [isConvexSet_iff_edist_add_edist]
  exact ⟨fun h _ _ hu hv _ hz ↦ let ⟨hr, hsum⟩ := mem_geodesicInterval.mp hz; h hu hv hr _ hsum,
    fun h _ _ hu hv hr _ hsum ↦ h hu hv (mem_geodesicInterval.mpr ⟨hr, hsum⟩)⟩

theorem IsConvexSet.geodesicInterval_subset {S : Set V} (hS : IsConvexSet G S) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) : geodesicInterval G u v ⊆ S :=
  isConvexSet_iff_geodesicInterval_subset.mp hS hu hv

theorem IsConvexSet.sInter {D : Set (Set V)} (hD : ∀ S ∈ D, IsConvexSet G S) :
    IsConvexSet G (⋂₀ D) :=
  fun _ _ hu hv p hlen z hz S hSD ↦ hD S hSD (hu S hSD) (hv S hSD) p hlen z hz

/-- Every clique in `G` is geodesically convex. -/
theorem IsClique.isConvexSet {S : Set V} (hS : G.IsClique S) : IsConvexSet G S := by
  rw [isConvexSet_iff_geodesicInterval_subset]
  intro u v hu hv z hz
  rcases eq_or_ne u v with rfl | huv
  · rw [geodesicInterval_self, Set.mem_singleton_iff] at hz; exact hz ▸ hu
  · rw [geodesicInterval_of_adj (hS hu hv huv)] at hz
    rcases hz with rfl | rfl <;> assumption

/-- The *geodesic convexity family* `G.geodesicConvexity : Set (Set V)` of `G`-convex sets. -/
def geodesicConvexity (G : SimpleGraph V) : Set (Set V) := {S : Set V | IsConvexSet G S}

theorem geodesicConvexity_def (G : SimpleGraph V) :
    G.geodesicConvexity = {S : Set V | IsConvexSet G S} := rfl

@[simp, grind =] theorem mem_geodesicConvexity_iff {S : Set V} :
    S ∈ G.geodesicConvexity ↔ IsConvexSet G S := Iff.rfl

/-- For every simple graph `G` (finite or infinite), `G.geodesicConvexity` is an abstract
convexity space. -/
theorem isConvexityFamily_geodesicConvexity (G : SimpleGraph V) :
    Set.IsConvexityFamily G.geodesicConvexity := by
  rw [Set.isConvexityFamily_iff]
  refine ⟨isConvexSet_empty G, isConvexSet_univ G, fun _ _ hDC ↦ IsConvexSet.sInter hDC,
    fun _ _ hDC hch ↦ ?_⟩
  rw [mem_geodesicConvexity_iff]
  intro u v hu hv p hlen z hz
  obtain ⟨S₁, hS₁D, huS₁⟩ := Set.mem_sUnion.mp hu
  obtain ⟨S₂, hS₂D, hvS₂⟩ := Set.mem_sUnion.mp hv
  rcases hch.total hS₁D hS₂D with h12 | h21
  · exact Set.mem_sUnion_of_mem ((hDC hS₂D) (h12 huS₁) hvS₂ p hlen z hz) hS₂D
  · exact Set.mem_sUnion_of_mem ((hDC hS₁D) huS₁ (h21 hvS₂) p hlen z hz) hS₁D

/-- The *geodesic convex hull* `G.geodesicHull S` of `S : Set V`. -/
def geodesicHull (G : SimpleGraph V) (S : Set V) : Set V :=
  Set.convexityHull G.geodesicConvexity S

theorem geodesicHull_def (G : SimpleGraph V) (S : Set V) :
    G.geodesicHull S = Set.convexityHull G.geodesicConvexity S := rfl

@[grind =] theorem mem_geodesicHull_iff {S : Set V} {x : V} :
    x ∈ G.geodesicHull S ↔ ∀ ⦃T : Set V⦄, IsConvexSet G T → S ⊆ T → x ∈ T := by
  rw [geodesicHull_def, Set.mem_convexityHull_iff]; simp only [mem_geodesicConvexity_iff]

theorem subset_geodesicHull (G : SimpleGraph V) (S : Set V) : S ⊆ G.geodesicHull S :=
  Set.subset_convexityHull G.geodesicConvexity S

theorem isConvexSet_geodesicHull (G : SimpleGraph V) (S : Set V) :
    IsConvexSet G (G.geodesicHull S) :=
  Set.convexityHull_mem G.isConvexityFamily_geodesicConvexity S

theorem geodesicHull_min {S T : Set V} (hST : S ⊆ T) (hT : IsConvexSet G T) :
    G.geodesicHull S ⊆ T := Set.convexityHull_min hST hT

@[gcongr] theorem geodesicHull_mono {S T : Set V} (hST : S ⊆ T) :
    G.geodesicHull S ⊆ G.geodesicHull T := Set.convexityHull_mono hST

theorem geodesicHull_eq_self {S : Set V} (hS : IsConvexSet G S) : G.geodesicHull S = S :=
  Set.convexityHull_eq_self hS

theorem geodesicHull_eq_self_iff {S : Set V} : G.geodesicHull S = S ↔ IsConvexSet G S :=
  Set.convexityHull_eq_self_iff G.isConvexityFamily_geodesicConvexity

@[simp] theorem geodesicHull_idem (G : SimpleGraph V) (S : Set V) :
    G.geodesicHull (G.geodesicHull S) = G.geodesicHull S :=
  Set.convexityHull_idem G.isConvexityFamily_geodesicConvexity S

@[simp] theorem geodesicHull_empty (G : SimpleGraph V) : G.geodesicHull ∅ = ∅ :=
  Set.convexityHull_empty (isConvexSet_empty G)

@[simp] theorem geodesicHull_univ (G : SimpleGraph V) : G.geodesicHull Set.univ = Set.univ :=
  Set.convexityHull_univ G.geodesicConvexity

@[simp] theorem geodesicHull_singleton (G : SimpleGraph V) (v : V) : G.geodesicHull {v} = {v} :=
  G.geodesicHull_eq_self (isConvexSet_singleton G v)

theorem geodesicHull_pair_of_adj {u v : V} (hadj : G.Adj u v) : G.geodesicHull {u, v} = {u, v} :=
  G.geodesicHull_eq_self (isConvexSet_pair_of_adj hadj)

theorem geodesicInterval_subset_geodesicHull {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    geodesicInterval G u v ⊆ G.geodesicHull S :=
  IsConvexSet.geodesicInterval_subset (G.isConvexSet_geodesicHull S)
    (G.subset_geodesicHull S hu) (G.subset_geodesicHull S hv)

@[simp] theorem geodesicHull_insert_geodesicHull (G : SimpleGraph V) (x : V) (S : Set V) :
    G.geodesicHull (insert x (G.geodesicHull S)) = G.geodesicHull (insert x S) :=
  Set.Subset.antisymm
    (G.geodesicHull_min (Set.insert_subset (G.subset_geodesicHull _ (Set.mem_insert x S))
      (G.geodesicHull_mono (Set.subset_insert x S))) (G.isConvexSet_geodesicHull _))
    (G.geodesicHull_mono (Set.insert_subset_insert (G.subset_geodesicHull S)))

/-- The bundled `ClosureOperator (Set V)` induced by geodesic convexity in `G`. -/
def geodesicConvexityClosureOperator (G : SimpleGraph V) : ClosureOperator (Set V) :=
  G.isConvexityFamily_geodesicConvexity.closureOperator

@[simp] theorem coe_geodesicConvexityClosureOperator (G : SimpleGraph V) :
    ⇑G.geodesicConvexityClosureOperator = G.geodesicHull := rfl

@[simp] theorem isClosed_geodesicConvexityClosureOperator_iff (G : SimpleGraph V) {S : Set V} :
    G.geodesicConvexityClosureOperator.IsClosed S ↔ IsConvexSet G S := Iff.rfl

theorem Iso.mem_geodesicConvexity_image_iff (e : G ≃g H) {S : Set V} :
    e '' S ∈ H.geodesicConvexity ↔ S ∈ G.geodesicConvexity :=
  PaperLib.SimpleGraph.Iso.isConvexSet_image_iff e

/-- Graph isomorphisms commute with `geodesicHull` under direct image. -/
@[simp] theorem Iso.image_geodesicHull (e : G ≃g H) (S : Set V) :
    e '' G.geodesicHull S = H.geodesicHull (e '' S) := by
  refine Set.Subset.antisymm ?_ (H.geodesicHull_min (Set.image_mono (G.subset_geodesicHull S))
    ((PaperLib.SimpleGraph.Iso.isConvexSet_image_iff e).mpr (G.isConvexSet_geodesicHull S)))
  rw [Set.image_subset_iff]
  exact G.geodesicHull_min ((Set.subset_preimage_image e S).trans
    (Set.preimage_mono (H.subset_geodesicHull (e '' S))))
    ((PaperLib.SimpleGraph.Iso.isConvexSet_preimage_iff e).mpr
      (H.isConvexSet_geodesicHull (e '' S)))

@[simp] theorem Iso.preimage_geodesicHull (e : G ≃g H) (T : Set W) :
    e ⁻¹' H.geodesicHull T = G.geodesicHull (e ⁻¹' T) := by
  apply e.injective.image_injective
  rw [Set.image_preimage_eq _ e.surjective, e.image_geodesicHull,
    Set.image_preimage_eq _ e.surjective]

end GeodesicConvexity

/-! ### 2. Local Geodesic Convexity -/

section LocalConvexity

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex subset `S : Set V` is *locally geodesically convex* (2-convex) in `G` if
`geodesicInterval G x y ⊆ S` whenever `x, y ∈ S` satisfy `G.edist x y = 2`. -/
def IsLocallyGeodesicConvex (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → G.edist x y = 2 → geodesicInterval G x y ⊆ S

theorem isLocallyGeodesicConvex_def (G : SimpleGraph V) (S : Set V) :
    G.IsLocallyGeodesicConvex S =
      (∀ ⦃x y : V⦄, x ∈ S → y ∈ S → G.edist x y = 2 → geodesicInterval G x y ⊆ S) := rfl

@[grind =] theorem isLocallyGeodesicConvex_iff {S : Set V} :
    G.IsLocallyGeodesicConvex S ↔
      ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → G.edist x y = 2 → geodesicInterval G x y ⊆ S := Iff.rfl

/-- Characterization of local geodesic convexity via `SimpleGraph.dist` with reachability guards.
-/
theorem isLocallyGeodesicConvex_iff_dist {S : Set V} :
    G.IsLocallyGeodesicConvex S ↔
      ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → G.Reachable x y ∧ G.dist x y = 2 →
        geodesicInterval G x y ⊆ S := by
  have heq : ∀ ⦃x y : V⦄, G.edist x y = 2 ↔ G.Reachable x y ∧ G.dist x y = 2 := fun x y ↦
    ⟨fun hed ↦ ⟨edist_ne_top_iff_reachable.mp (by rw [hed]; decide), by rw [dist, hed]; rfl⟩,
      fun ⟨hr, hd⟩ ↦ by rw [← hr.coe_dist_eq_edist, hd]; rfl⟩
  simp only [isLocallyGeodesicConvex_iff, heq]

private lemma edist_eq_one_pair_of_add_eq_two {a b : ℕ∞} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b = 2) : a = 1 ∧ b = 1 := by
  cases a with
  | top => simp at hab
  | coe m => cases b with
    | top => simp at hab
    | coe k =>
      have hm := ENat.natCast_le_natCast.mp ha
      have hk := ENat.natCast_le_natCast.mp hb
      have hmk : m + k = 2 := Nat.cast_injective (by simpa using hab)
      exact ⟨congrArg Nat.cast (by omega), congrArg Nat.cast (by omega)⟩

/-- Common-neighborhood characterization of local geodesic convexity. -/
theorem isLocallyGeodesicConvex_iff_commonNeighbors {S : Set V} :
    G.IsLocallyGeodesicConvex S ↔
      ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → x ≠ y → ¬ G.Adj x y → G.commonNeighbors x y ⊆ S := by
  constructor
  · intro hS x y hx hy hxy hnadj z hz
    have hed : G.edist x y = 2 := edist_eq_two_iff.mpr ⟨hxy, hnadj, ⟨z, hz⟩⟩
    refine hS hx hy hed (mem_geodesicInterval.mpr
      ⟨edist_ne_top_iff_reachable.mp (by rw [hed]; decide), ?_⟩)
    rw [edist_eq_one_iff_adj.mpr (G.mem_commonNeighbors.mp hz).1,
      edist_eq_one_iff_adj.mpr (G.mem_commonNeighbors.mp hz).2.symm, hed]; decide
  · intro h x y hx hy hed z hz
    obtain ⟨hxy, hnadj, -⟩ := edist_eq_two_iff.mp hed
    obtain ⟨-, hsum⟩ := mem_geodesicInterval.mp hz
    by_cases hzx : z = x
    · exact hzx ▸ hx
    · by_cases hzy : z = y
      · exact hzy ▸ hy
      · obtain ⟨heq1, heq2⟩ := edist_eq_one_pair_of_add_eq_two
          (Order.one_le_iff_pos.mpr (edist_pos_of_ne (Ne.symm hzx)))
          (Order.one_le_iff_pos.mpr (edist_pos_of_ne hzy)) (hed ▸ hsum)
        exact h hx hy hxy hnadj (G.mem_commonNeighbors.mpr
          ⟨edist_eq_one_iff_adj.mp heq1, (edist_eq_one_iff_adj.mp heq2).symm⟩)

theorem IsConvexSet.isLocallyGeodesicConvex {S : Set V} (hS : IsConvexSet G S) :
    G.IsLocallyGeodesicConvex S := fun _ _ hu hv _ ↦ IsConvexSet.geodesicInterval_subset hS hu hv

@[simp] theorem isLocallyGeodesicConvex_empty (G : SimpleGraph V) :
    G.IsLocallyGeodesicConvex ∅ := IsConvexSet.isLocallyGeodesicConvex (isConvexSet_empty G)

@[simp] theorem isLocallyGeodesicConvex_singleton (G : SimpleGraph V) (v : V) :
    G.IsLocallyGeodesicConvex {v} := IsConvexSet.isLocallyGeodesicConvex (isConvexSet_singleton G v)

@[simp] theorem isLocallyGeodesicConvex_univ (G : SimpleGraph V) :
    G.IsLocallyGeodesicConvex Set.univ := IsConvexSet.isLocallyGeodesicConvex (isConvexSet_univ G)

theorem IsLocallyGeodesicConvex.inter {S T : Set V} (hS : G.IsLocallyGeodesicConvex S)
    (hT : G.IsLocallyGeodesicConvex T) : G.IsLocallyGeodesicConvex (S ∩ T) :=
  fun _ _ hx hy hed _ hz ↦ ⟨hS hx.1 hy.1 hed hz, hT hx.2 hy.2 hed hz⟩

theorem IsLocallyGeodesicConvex.sInter {D : Set (Set V)}
    (hD : ∀ S ∈ D, G.IsLocallyGeodesicConvex S) : G.IsLocallyGeodesicConvex (⋂₀ D) :=
  fun _ _ hx hy hed _ hz S hSD ↦ hD S hSD (hx S hSD) (hy S hSD) hed hz

theorem IsLocallyGeodesicConvex.iInter {ι : Sort*} {S : ι → Set V}
    (hS : ∀ i, G.IsLocallyGeodesicConvex (S i)) : G.IsLocallyGeodesicConvex (⋂ i, S i) :=
  IsLocallyGeodesicConvex.sInter <| Set.forall_mem_range.mpr hS

theorem Iso.isLocallyGeodesicConvex_image_iff (e : G ≃g H) {S : Set V} :
    H.IsLocallyGeodesicConvex (e '' S) ↔ G.IsLocallyGeodesicConvex S := by
  refine ⟨fun h x y hx hy hed z hz ↦ ?_, fun h x' y' hx' hy' hed z' hz' ↦ ?_⟩
  · have hed' : H.edist (e x) (e y) = 2 := by simpa [e.edist_eq] using hed
    have hz' : e z ∈ geodesicInterval H (e x) (e y) := by
      rw [PaperLib.SimpleGraph.Iso.geodesicInterval e]; exact ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwe⟩ := h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hed' hz'
    exact e.injective hwe ▸ hw
  · obtain ⟨x, hx, rfl⟩ := hx'; obtain ⟨y, hy, rfl⟩ := hy'
    have hed' : G.edist x y = 2 := by simpa [e.edist_eq] using hed
    rw [PaperLib.SimpleGraph.Iso.geodesicInterval e] at hz'; obtain ⟨z, hz, rfl⟩ := hz'
    exact ⟨z, h hx hy hed' hz, rfl⟩

theorem Iso.isLocallyGeodesicConvex_preimage_iff (e : G ≃g H) {T : Set W} :
    G.IsLocallyGeodesicConvex (e ⁻¹' T) ↔ H.IsLocallyGeodesicConvex T := by
  simpa [Set.image_preimage_eq T e.surjective] using
    (e.isLocallyGeodesicConvex_image_iff (S := e ⁻¹' T)).symm

end LocalConvexity

/-! ### 3. Geodesic Halfspaces, Separation, and Osculating Sets -/

section HalfspaceAndOsculation

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A subset `S : Set V` is a *geodesic halfspace* in `G` if `S` and `Sᶜ` are both convex. -/
def IsGeodesicHalfspace (G : SimpleGraph V) (S : Set V) : Prop :=
  IsConvexSet G S ∧ IsConvexSet G Sᶜ

theorem isGeodesicHalfspace_def (G : SimpleGraph V) (S : Set V) :
    G.IsGeodesicHalfspace S = (IsConvexSet G S ∧ IsConvexSet G Sᶜ) := rfl

@[grind =] theorem isGeodesicHalfspace_iff {S : Set V} :
    G.IsGeodesicHalfspace S ↔ IsConvexSet G S ∧ IsConvexSet G Sᶜ := Iff.rfl

theorem IsGeodesicHalfspace.isConvexSet {S : Set V} (hS : G.IsGeodesicHalfspace S) :
    IsConvexSet G S := hS.1

theorem IsGeodesicHalfspace.isConvexSet_compl {S : Set V} (hS : G.IsGeodesicHalfspace S) :
    IsConvexSet G Sᶜ := hS.2

theorem IsGeodesicHalfspace.compl {S : Set V} (hS : G.IsGeodesicHalfspace S) :
    G.IsGeodesicHalfspace Sᶜ := ⟨hS.2, by simpa using hS.1⟩

@[simp] theorem isGeodesicHalfspace_compl_iff {S : Set V} :
    G.IsGeodesicHalfspace Sᶜ ↔ G.IsGeodesicHalfspace S :=
  ⟨fun h ↦ by simpa using h.compl, IsGeodesicHalfspace.compl⟩

@[simp] theorem isGeodesicHalfspace_empty (G : SimpleGraph V) : G.IsGeodesicHalfspace ∅ :=
  ⟨isConvexSet_empty G, by simpa using isConvexSet_univ G⟩

@[simp] theorem isGeodesicHalfspace_univ (G : SimpleGraph V) : G.IsGeodesicHalfspace Set.univ :=
  ⟨isConvexSet_univ G, by simpa using isConvexSet_empty G⟩

theorem Iso.isGeodesicHalfspace_image_iff (e : G ≃g H) {S : Set V} :
    H.IsGeodesicHalfspace (e '' S) ↔ G.IsGeodesicHalfspace S := by
  have hcompl : (e '' S)ᶜ = e '' Sᶜ := (Set.image_compl_eq e.bijective).symm
  rw [isGeodesicHalfspace_iff, isGeodesicHalfspace_iff, hcompl,
    PaperLib.SimpleGraph.Iso.isConvexSet_image_iff e,
    PaperLib.SimpleGraph.Iso.isConvexSet_image_iff e]

theorem Iso.isGeodesicHalfspace_preimage_iff (e : G ≃g H) {T : Set W} :
    G.IsGeodesicHalfspace (e ⁻¹' T) ↔ H.IsGeodesicHalfspace T := by
  simpa [Set.image_preimage_eq T e.surjective] using
    (e.isGeodesicHalfspace_image_iff (S := e ⁻¹' T)).symm

/-- A set `K : Set V` *halfspace-separates* `A` and `B` if `A ⊆ K` and `B ⊆ Kᶜ`. -/
def HalfspaceSeparates (K A B : Set V) : Prop := A ⊆ K ∧ B ⊆ Kᶜ

theorem halfspaceSeparates_def (K A B : Set V) :
    HalfspaceSeparates K A B = (A ⊆ K ∧ B ⊆ Kᶜ) := rfl

@[grind =] theorem halfspaceSeparates_iff {K A B : Set V} :
    HalfspaceSeparates K A B ↔ A ⊆ K ∧ B ⊆ Kᶜ := Iff.rfl

theorem HalfspaceSeparates.symm_compl {K A B : Set V} (h : HalfspaceSeparates K A B) :
    HalfspaceSeparates Kᶜ B A := ⟨h.2, by simpa using h.1⟩

@[simp] theorem halfspaceSeparates_compl_iff {K A B : Set V} :
    HalfspaceSeparates Kᶜ B A ↔ HalfspaceSeparates K A B :=
  ⟨fun h ↦ by simpa using h.symm_compl, HalfspaceSeparates.symm_compl⟩

theorem HalfspaceSeparates.disjoint {K A B : Set V} (h : HalfspaceSeparates K A B) :
    Disjoint A B := Disjoint.mono h.1 h.2 disjoint_compl_right

/-- A geodesic halfspace separates `A` and `B` iff it separates their geodesic convex hulls. -/
theorem IsGeodesicHalfspace.separates_iff_geodesicHull {K A B : Set V}
    (hK : G.IsGeodesicHalfspace K) :
    (A ⊆ K ∧ B ⊆ Kᶜ) ↔ (G.geodesicHull A ⊆ K ∧ G.geodesicHull B ⊆ Kᶜ) :=
  ⟨fun ⟨hA, hB⟩ ↦ ⟨G.geodesicHull_min hA hK.1, G.geodesicHull_min hB hK.2⟩,
    fun ⟨hA, hB⟩ ↦ ⟨(G.subset_geodesicHull A).trans hA, (G.subset_geodesicHull B).trans hB⟩⟩

theorem IsGeodesicHalfspace.halfspaceSeparates_geodesicHull_iff {K A B : Set V}
    (hK : G.IsGeodesicHalfspace K) :
    HalfspaceSeparates K (G.geodesicHull A) (G.geodesicHull B) ↔ HalfspaceSeparates K A B :=
  hK.separates_iff_geodesicHull.symm

/-- Two subsets `A, B : Set V` are *osculating* in `G` if they are disjoint and joined by an
edge. -/
def IsOsculating (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

theorem isOsculating_def (G : SimpleGraph V) (A B : Set V) :
    G.IsOsculating A B = (Disjoint A B ∧ ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) := rfl

@[grind =] theorem isOsculating_iff {A B : Set V} :
    G.IsOsculating A B ↔ Disjoint A B ∧ ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := Iff.rfl

theorem IsOsculating.disjoint {A B : Set V} (h : G.IsOsculating A B) : Disjoint A B := h.1

theorem IsOsculating.symm {A B : Set V} (h : G.IsOsculating A B) : G.IsOsculating B A :=
  let ⟨hdisj, a, ha, b, hb, hab⟩ := h; ⟨hdisj.symm, b, hb, a, ha, hab.symm⟩

theorem isOsculating_comm {A B : Set V} : G.IsOsculating A B ↔ G.IsOsculating B A :=
  ⟨IsOsculating.symm, IsOsculating.symm⟩

theorem IsOsculating.nonempty_left {A B : Set V} (h : G.IsOsculating A B) : A.Nonempty :=
  let ⟨_, a, ha, _⟩ := h; ⟨a, ha⟩

theorem IsOsculating.nonempty_right {A B : Set V} (h : G.IsOsculating A B) : B.Nonempty :=
  h.symm.nonempty_left

@[simp] theorem not_isOsculating_empty_left (G : SimpleGraph V) (B : Set V) :
    ¬ G.IsOsculating ∅ B := fun h ↦ h.nonempty_left.ne_empty rfl

@[simp] theorem not_isOsculating_empty_right (G : SimpleGraph V) (A : Set V) :
    ¬ G.IsOsculating A ∅ := fun h ↦ h.nonempty_right.ne_empty rfl

theorem Iso.isOsculating_image_iff (e : G ≃g H) {A B : Set V} :
    H.IsOsculating (e '' A) (e '' B) ↔ G.IsOsculating A B := by
  refine ⟨fun ⟨hd, _, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ ↦
    ⟨(Set.disjoint_image_iff e.injective).mp hd, a, ha, b, hb, e.map_adj_iff.mp hab⟩,
    fun ⟨hd, a, ha, b, hb, hab⟩ ↦ ⟨(Set.disjoint_image_iff e.injective).mpr hd,
      e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, e.map_adj_iff.mpr hab⟩⟩

end HalfspaceAndOsculation

/-! ### 4. Geodesic Shadows, Shadow Closure, and Chepoi's Lemma -/

section GeodesicShadow

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The *geodesic shadow* `G.geodesicShadow A B` (`A / B`) of `A` from `B` in `G`. -/
def geodesicShadow (G : SimpleGraph V) (A B : Set V) : Set V :=
  {x : V | (G.geodesicHull (insert x B) ∩ A).Nonempty}

theorem geodesicShadow_def (G : SimpleGraph V) (A B : Set V) :
    G.geodesicShadow A B = {x : V | (G.geodesicHull (insert x B) ∩ A).Nonempty} := rfl

@[simp, grind =] theorem mem_geodesicShadow_iff {A B : Set V} {x : V} :
    x ∈ G.geodesicShadow A B ↔ (G.geodesicHull (insert x B) ∩ A).Nonempty := Iff.rfl

theorem subset_geodesicShadow (G : SimpleGraph V) (A B : Set V) : A ⊆ G.geodesicShadow A B :=
  fun x hx ↦ ⟨x, G.subset_geodesicHull _ (Set.mem_insert x B), hx⟩

@[gcongr] theorem geodesicShadow_mono_left {A₁ A₂ : Set V} (hA : A₁ ⊆ A₂) (B : Set V) :
    G.geodesicShadow A₁ B ⊆ G.geodesicShadow A₂ B :=
  fun _ ⟨a, haH, haA⟩ ↦ ⟨a, haH, hA haA⟩

@[gcongr] theorem geodesicShadow_mono_right (A : Set V) {B₁ B₂ : Set V} (hB : B₁ ⊆ B₂) :
    G.geodesicShadow A B₁ ⊆ G.geodesicShadow A B₂ :=
  fun _ ⟨a, haH, haA⟩ ↦ ⟨a, G.geodesicHull_mono (Set.insert_subset_insert hB) haH, haA⟩

@[simp] theorem geodesicShadow_empty_left (G : SimpleGraph V) (B : Set V) :
    G.geodesicShadow ∅ B = ∅ := by ext; simp

@[simp] theorem geodesicShadow_empty_right (G : SimpleGraph V) (A : Set V) :
    G.geodesicShadow A ∅ = A := by
  ext x; have hins : insert x (∅ : Set V) = {x} := by simp
  rw [mem_geodesicShadow_iff, hins, geodesicHull_singleton]
  exact ⟨fun ⟨a, ha, haA⟩ ↦ (Set.mem_singleton_iff.mp ha) ▸ haA,
    fun hx ↦ ⟨x, Set.mem_singleton x, hx⟩⟩

@[simp] theorem geodesicShadow_univ_left (G : SimpleGraph V) (B : Set V) :
    G.geodesicShadow Set.univ B = Set.univ :=
  Set.eq_univ_of_univ_subset (G.subset_geodesicShadow Set.univ B)

@[simp] theorem geodesicShadow_geodesicHull_right (G : SimpleGraph V) (A B : Set V) :
    G.geodesicShadow A (G.geodesicHull B) = G.geodesicShadow A B := by
  ext x; simp only [mem_geodesicShadow_iff, geodesicHull_insert_geodesicHull]

theorem geodesicShadow_eq_univ_of_not_disjoint {A B : Set V} (h : ¬ Disjoint A B) :
    G.geodesicShadow A B = Set.univ := by
  obtain ⟨z, hzA, hzB⟩ := Set.not_disjoint_iff.mp h
  exact Set.eq_univ_of_forall fun x ↦
    ⟨z, G.subset_geodesicHull _ (Set.mem_insert_of_mem x hzB), hzA⟩

theorem geodesicInterval_mem_geodesicShadow {A B : Set V} {x a b : V} (ha : a ∈ A)
    (hb : b ∈ B) (haxb : a ∈ geodesicInterval G x b) : x ∈ G.geodesicShadow A B :=
  ⟨a, G.geodesicInterval_subset_geodesicHull (Set.mem_insert x B)
    (Set.mem_insert_of_mem x hb) haxb, ha⟩

@[simp] theorem Iso.image_geodesicShadow (e : G ≃g H) (A B : Set V) :
    e '' G.geodesicShadow A B = H.geodesicShadow (e '' A) (e '' B) := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [e.injective.mem_set_image, mem_geodesicShadow_iff]
  rw [← Set.image_insert_eq, ← e.image_geodesicHull, ← Set.image_inter e.injective]
  exact Set.image_nonempty.symm

/-- A pair `(A, B)` is *shadow-closed* in `G` if `G.geodesicShadow A B = A` and
`G.geodesicShadow B A = B`. -/
def IsShadowClosed (G : SimpleGraph V) (A B : Set V) : Prop :=
  G.geodesicShadow A B = A ∧ G.geodesicShadow B A = B

theorem isShadowClosed_def (G : SimpleGraph V) (A B : Set V) :
    G.IsShadowClosed A B = (G.geodesicShadow A B = A ∧ G.geodesicShadow B A = B) := rfl

@[grind =] theorem isShadowClosed_iff {A B : Set V} :
    G.IsShadowClosed A B ↔ G.geodesicShadow A B = A ∧ G.geodesicShadow B A = B := Iff.rfl

theorem IsShadowClosed.symm {A B : Set V} (h : G.IsShadowClosed A B) : G.IsShadowClosed B A :=
  ⟨h.2, h.1⟩

theorem isShadowClosed_comm {A B : Set V} : G.IsShadowClosed A B ↔ G.IsShadowClosed B A :=
  ⟨IsShadowClosed.symm, IsShadowClosed.symm⟩

@[simp] theorem isShadowClosed_empty (G : SimpleGraph V) : G.IsShadowClosed ∅ ∅ := by
  simp [isShadowClosed_iff]

@[simp] theorem isShadowClosed_univ (G : SimpleGraph V) : G.IsShadowClosed Set.univ Set.univ := by
  simp [isShadowClosed_iff]

theorem IsShadowClosed.eq_univ_of_not_disjoint {A B : Set V} (h : G.IsShadowClosed A B)
    (hnd : ¬ Disjoint A B) : A = Set.univ ∧ B = Set.univ :=
  ⟨h.1.symm.trans (geodesicShadow_eq_univ_of_not_disjoint hnd),
    h.2.symm.trans (geodesicShadow_eq_univ_of_not_disjoint (fun hd ↦ hnd hd.symm))⟩

theorem IsShadowClosed.disjoint_of_ne_univ {A B : Set V} (h : G.IsShadowClosed A B)
    (hA : A ≠ Set.univ) : Disjoint A B := by
  by_contra hnd; exact hA (h.eq_univ_of_not_disjoint hnd).1

theorem IsShadowClosed.disjoint_of_ne_univ_right {A B : Set V} (h : G.IsShadowClosed A B)
    (hB : B ≠ Set.univ) : Disjoint A B :=
  (h.symm.disjoint_of_ne_univ hB).symm

theorem Iso.isShadowClosed_image_iff (e : G ≃g H) {A B : Set V} :
    H.IsShadowClosed (e '' A) (e '' B) ↔ G.IsShadowClosed A B := by
  simp only [isShadowClosed_iff, ← e.image_geodesicShadow, Set.image_eq_image e.injective]

theorem IsGeodesicHalfspace.geodesicShadow_subset_left {K A B : Set V}
    (hK : G.IsGeodesicHalfspace K) (hA : A ⊆ K) (hB : B ⊆ Kᶜ) :
    G.geodesicShadow A B ⊆ K := by
  intro x hx; by_contra hxK
  obtain ⟨a, haH, haA⟩ := mem_geodesicShadow_iff.mp hx
  exact (G.geodesicHull_min (Set.insert_subset hxK hB) hK.2 haH) (hA haA)

theorem IsGeodesicHalfspace.geodesicShadow_subset_right {K A B : Set V}
    (hK : G.IsGeodesicHalfspace K) (hA : A ⊆ K) (hB : B ⊆ Kᶜ) :
    G.geodesicShadow B A ⊆ Kᶜ :=
  hK.compl.geodesicShadow_subset_left hB (by simpa using hA)

/-- **Chepoi's shadow-closure separation lemma**: a geodesic halfspace `K` separates `A` and `B`
iff `K` separates `G.geodesicHull (G.geodesicShadow A B)` and
`G.geodesicHull (G.geodesicShadow B A)`. -/
theorem IsGeodesicHalfspace.separates_geodesicShadow_iff {K A B : Set V}
    (hK : G.IsGeodesicHalfspace K) :
    (A ⊆ K ∧ B ⊆ Kᶜ) ↔
      (G.geodesicHull (G.geodesicShadow A B) ⊆ K ∧
        G.geodesicHull (G.geodesicShadow B A) ⊆ Kᶜ) :=
  ⟨fun ⟨hA, hB⟩ ↦ ⟨G.geodesicHull_min (hK.geodesicShadow_subset_left hA hB) hK.1,
      G.geodesicHull_min (hK.geodesicShadow_subset_right hA hB) hK.2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(G.subset_geodesicShadow A B).trans ((G.subset_geodesicHull _).trans h1),
      (G.subset_geodesicShadow B A).trans ((G.subset_geodesicHull _).trans h2)⟩⟩

theorem IsGeodesicHalfspace.isShadowClosed {K : Set V} (hK : G.IsGeodesicHalfspace K) :
    G.IsShadowClosed K Kᶜ :=
  ⟨Set.Subset.antisymm (hK.geodesicShadow_subset_left Set.Subset.rfl Set.Subset.rfl)
      (G.subset_geodesicShadow K Kᶜ),
    Set.Subset.antisymm (hK.geodesicShadow_subset_right Set.Subset.rfl Set.Subset.rfl)
      (G.subset_geodesicShadow Kᶜ K)⟩

end GeodesicShadow

/-! ### 5. Iterated Shadow Closure and Finite Stabilization -/

section IteratedShadowClosure

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- One step of the coupled shadow-closure operator on pairs `(A, B)`. -/
def geodesicShadowStep (G : SimpleGraph V) (p : Set V × Set V) : Set V × Set V :=
  (G.geodesicHull (G.geodesicShadow p.1 p.2), G.geodesicHull (G.geodesicShadow p.2 p.1))

theorem geodesicShadowStep_def (G : SimpleGraph V) (p : Set V × Set V) :
    G.geodesicShadowStep p =
      (G.geodesicHull (G.geodesicShadow p.1 p.2),
        G.geodesicHull (G.geodesicShadow p.2 p.1)) := rfl

@[simp] theorem geodesicShadowStep_fst (G : SimpleGraph V) (p : Set V × Set V) :
    (G.geodesicShadowStep p).1 = G.geodesicHull (G.geodesicShadow p.1 p.2) := rfl

@[simp] theorem geodesicShadowStep_snd (G : SimpleGraph V) (p : Set V × Set V) :
    (G.geodesicShadowStep p).2 = G.geodesicHull (G.geodesicShadow p.2 p.1) := rfl

theorem subset_geodesicShadowStep_fst (G : SimpleGraph V) (p : Set V × Set V) :
    p.1 ⊆ (G.geodesicShadowStep p).1 :=
  (G.subset_geodesicShadow p.1 p.2).trans (G.subset_geodesicHull _)

theorem subset_geodesicShadowStep_snd (G : SimpleGraph V) (p : Set V × Set V) :
    p.2 ⊆ (G.geodesicShadowStep p).2 :=
  (G.subset_geodesicShadow p.2 p.1).trans (G.subset_geodesicHull _)

theorem geodesicShadowStep_mono {p q : Set V × Set V} (h1 : p.1 ⊆ q.1) (h2 : p.2 ⊆ q.2) :
    (G.geodesicShadowStep p).1 ⊆ (G.geodesicShadowStep q).1 ∧
      (G.geodesicShadowStep p).2 ⊆ (G.geodesicShadowStep q).2 :=
  ⟨G.geodesicHull_mono ((geodesicShadow_mono_left h1 p.2).trans (geodesicShadow_mono_right q.1 h2)),
    G.geodesicHull_mono ((geodesicShadow_mono_left h2 p.1).trans
      (geodesicShadow_mono_right q.2 h1))⟩

/-- A pair `(A, B)` is fixed by `SimpleGraph.geodesicShadowStep` iff both components are
geodesically convex and `(A, B)` is shadow-closed. -/
theorem geodesicShadowStep_eq_self_iff {p : Set V × Set V} :
    G.geodesicShadowStep p = p ↔
      IsConvexSet G p.1 ∧ IsConvexSet G p.2 ∧ G.IsShadowClosed p.1 p.2 := by
  refine ⟨fun h ↦ ?_, fun ⟨hc1, hc2, hs1, hs2⟩ ↦ Prod.ext
    (by rw [geodesicShadowStep_fst, hs1, G.geodesicHull_eq_self hc1])
    (by rw [geodesicShadowStep_snd, hs2, G.geodesicHull_eq_self hc2])⟩
  have h1 : G.geodesicHull (G.geodesicShadow p.1 p.2) = p.1 := congrArg Prod.fst h
  have h2 : G.geodesicHull (G.geodesicShadow p.2 p.1) = p.2 := congrArg Prod.snd h
  exact ⟨h1 ▸ G.isConvexSet_geodesicHull _, h2 ▸ G.isConvexSet_geodesicHull _,
    Set.Subset.antisymm ((G.subset_geodesicHull _).trans h1.le) (G.subset_geodesicShadow _ _),
    Set.Subset.antisymm ((G.subset_geodesicHull _).trans h2.le) (G.subset_geodesicShadow _ _)⟩

theorem geodesicShadowStep_iterate_subset_succ (G : SimpleGraph V) (p : Set V × Set V) (n : ℕ) :
    (G.geodesicShadowStep^[n] p).1 ⊆ (G.geodesicShadowStep^[n + 1] p).1 ∧
      (G.geodesicShadowStep^[n] p).2 ⊆ (G.geodesicShadowStep^[n + 1] p).2 := by
  rw [Function.iterate_succ_apply']
  exact ⟨G.subset_geodesicShadowStep_fst _, G.subset_geodesicShadowStep_snd _⟩

theorem subset_geodesicShadowStep_iterate (G : SimpleGraph V) (p : Set V × Set V) :
    ∀ n : ℕ, p.1 ⊆ (G.geodesicShadowStep^[n] p).1 ∧ p.2 ⊆ (G.geodesicShadowStep^[n] p).2
  | 0 => ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  | n + 1 =>
    let ⟨h1, h2⟩ := subset_geodesicShadowStep_iterate G p n
    let ⟨s1, s2⟩ := G.geodesicShadowStep_iterate_subset_succ p n
    ⟨h1.trans s1, h2.trans s2⟩

theorem IsGeodesicHalfspace.separates_geodesicShadowStep_iterate_iff {K : Set V}
    (hK : G.IsGeodesicHalfspace K) (p : Set V × Set V) :
    ∀ n : ℕ, (p.1 ⊆ K ∧ p.2 ⊆ Kᶜ) ↔
        ((G.geodesicShadowStep^[n] p).1 ⊆ K ∧ (G.geodesicShadowStep^[n] p).2 ⊆ Kᶜ)
  | 0 => Iff.rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (hK.separates_geodesicShadowStep_iterate_iff p n).trans
      (hK.separates_geodesicShadow_iff (A := (G.geodesicShadowStep^[n] p).1)
        (B := (G.geodesicShadowStep^[n] p).2))

private lemma geodesicShadowStep_iterate_eq_of_eq {f : Set V × Set V → Set V × Set V}
    {p : Set V × Set V} {m : ℕ} (hm : f^[m + 1] p = f^[m] p) :
    ∀ k : ℕ, m ≤ k → f^[k] p = f^[m] p
  | 0, h0 => by have : m = 0 := Nat.eq_zero_of_le_zero h0; subst this; rfl
  | k + 1, hk => by
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have ih := geodesicShadowStep_iterate_eq_of_eq hm k (Nat.lt_succ_iff.mp hlt)
      rw [Function.iterate_succ_apply' f k p, ih, ← Function.iterate_succ_apply' f m p, hm]

private lemma geodesicShadowStep_not_disjoint_stabilizes {p : Set V × Set V}
    (hnd : ¬ Disjoint p.1 p.2) : G.geodesicShadowStep p = (Set.univ, Set.univ) := by
  ext x <;> simp [geodesicShadow_eq_univ_of_not_disjoint hnd,
    geodesicShadow_eq_univ_of_not_disjoint (fun h ↦ hnd h.symm)]

private lemma geodesicShadowStep_univ_pair (G : SimpleGraph V) :
    G.geodesicShadowStep (Set.univ, Set.univ) = (Set.univ, Set.univ) := by
  simp [geodesicShadowStep]

private lemma geodesicShadowStep_stabilizes_of_step2 [Finite V] (G : SimpleGraph V)
    {p : Set V × Set V} (h2 : G.geodesicShadowStep^[2] p = G.geodesicShadowStep^[1] p) :
    G.geodesicShadowStep^[Nat.card V + 1] p = G.geodesicShadowStep^[Nat.card V] p := by
  rcases Nat.eq_zero_or_pos (Nat.card V) with h0 | hpos
  · have _ := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card] at h0
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0; exact Subsingleton.elim _ _
  · exact (geodesicShadowStep_iterate_eq_of_eq h2 (Nat.card V + 1) (by omega)).trans
      (geodesicShadowStep_iterate_eq_of_eq h2 (Nat.card V) hpos).symm

private lemma ncard_lt_of_ssubset [Finite V] {S T : Set V} (h : S ⊂ T) : S.ncard < T.ncard := by
  obtain ⟨x, hxT, hxS⟩ : ∃ x ∈ T, x ∉ S := by
    by_contra hall; push Not at hall; exact h.2 hall
  have hsub : S ⊆ T \ {x} :=
    fun y hy ↦ ⟨h.1 hy, fun heq ↦ hxS ((Set.mem_singleton_iff.mp heq) ▸ hy)⟩
  exact lt_of_le_of_lt (Set.ncard_le_ncard hsub) (Set.ncard_sdiff_singleton_lt_of_mem hxT)

/-- **Finite stabilization of iterated shadow closure**: on a finite vertex type `V`,
`G.geodesicShadowStep^[n] (A, B)` stabilizes in at most `Nat.card V` steps. -/
theorem geodesicShadowStep_iterate_stabilizes [Finite V] (G : SimpleGraph V) (A B : Set V)
    {n : ℕ} (hn : Nat.card V ≤ n) :
    G.geodesicShadowStep^[n] (A, B) = G.geodesicShadowStep^[Nat.card V] (A, B) := by
  suffices hfix : G.geodesicShadowStep^[Nat.card V + 1] (A, B) =
      G.geodesicShadowStep^[Nat.card V] (A, B) from
    geodesicShadowStep_iterate_eq_of_eq hfix n hn
  by_cases hA : A = ∅
  · subst hA; exact geodesicShadowStep_stabilizes_of_step2 G (by simp [geodesicShadowStep])
  · by_cases hB : B = ∅
    · subst hB; exact geodesicShadowStep_stabilizes_of_step2 G (by simp [geodesicShadowStep])
    · obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hA
      obtain ⟨b₀, hb₀⟩ := Set.nonempty_iff_ne_empty.mpr hB
      by_cases hdisj0 : Disjoint A B
      · by_contra hneq
        let seq : ℕ → Set V × Set V := fun k ↦ G.geodesicShadowStep^[k] (A, B)
        have hstrict : ∀ i ≤ Nat.card V, seq (i + 1) ≠ seq i := fun i hi heq ↦ hneq
          ((geodesicShadowStep_iterate_eq_of_eq heq (Nat.card V + 1) (by omega)).trans
            (geodesicShadowStep_iterate_eq_of_eq heq (Nat.card V) hi).symm)
        have hdisj_lt : ∀ i < Nat.card V, Disjoint (seq i).1 (seq i).2 := by
          intro i hi; by_contra hnd
          have h1 : seq (i + 1) = (Set.univ, Set.univ) := by
            simpa [seq, Function.iterate_succ_apply'] using
              G.geodesicShadowStep_not_disjoint_stabilizes hnd
          have h2 : seq (i + 2) = seq (i + 1) := by
            simp only [seq] at h1 ⊢
            rw [Function.iterate_succ_apply', h1, G.geodesicShadowStep_univ_pair]
          exact hstrict (i + 1) hi h2
        let f : ℕ → ℕ := fun i ↦ (seq i).1.ncard + (seq i).2.ncard
        have hf_strict : ∀ i ≤ Nat.card V, f i < f (i + 1) := by
          intro i hi
          have hsub : (seq i).1 ⊆ (seq (i + 1)).1 ∧ (seq i).2 ⊆ (seq (i + 1)).2 :=
            G.geodesicShadowStep_iterate_subset_succ (A, B) i
          have hle1 := Set.ncard_le_ncard hsub.1; have hle2 := Set.ncard_le_ncard hsub.2
          have hor : (seq i).1 ≠ (seq (i + 1)).1 ∨ (seq i).2 ≠ (seq (i + 1)).2 := by
            by_contra hb; push Not at hb; exact hstrict i hi (Prod.ext hb.1.symm hb.2.symm)
          dsimp only [f]; rcases hor with hne1 | hne2
          · have hlt1 := ncard_lt_of_ssubset (ssubset_of_subset_of_ne hsub.1 hne1); omega
          · have hlt2 := ncard_lt_of_ssubset (ssubset_of_subset_of_ne hsub.2 hne2); omega
        have hf_lower : ∀ m ≤ Nat.card V, f 0 + m ≤ f m := by
          intro m hm; induction m with
          | zero => simp
          | succ k ih =>
            have hk := ih (Nat.le_of_succ_le hm)
            have hs := hf_strict k (Nat.le_of_succ_le hm); omega
        have ha1 := Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem ha₀)
        have hb1 := Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem hb₀)
        have hposV : 0 < Nat.card V := lt_of_lt_of_le ha1 (Set.ncard_le_card A)
        have hf0 : 2 ≤ f 0 := by dsimp only [f, seq]; simp only [Function.iterate_zero_apply]; omega
        have hkm1 : Nat.card V - 1 < Nat.card V := Nat.sub_lt hposV Nat.zero_lt_one
        have hf_lb : Nat.card V + 1 ≤ f (Nat.card V - 1) := by
          have := hf_lower (Nat.card V - 1) (Nat.le_of_lt hkm1); omega
        have hf_ub : f (Nat.card V - 1) ≤ Nat.card V := by
          dsimp only [f]; rw [← Set.ncard_union_eq (hdisj_lt (Nat.card V - 1) hkm1)]
          exact Set.ncard_le_card _
        omega
      · refine geodesicShadowStep_stabilizes_of_step2 G ?_
        rw [Function.iterate_succ_apply' G.geodesicShadowStep 1 (A, B), Function.iterate_one,
          G.geodesicShadowStep_not_disjoint_stabilizes (p := (A, B)) hdisj0,
          G.geodesicShadowStep_univ_pair]

theorem geodesicShadowStep_iterate_stabilizes_fintype [Fintype V] (G : SimpleGraph V)
    (A B : Set V) {n : ℕ} (hn : Fintype.card V ≤ n) :
    G.geodesicShadowStep^[n] (A, B) = G.geodesicShadowStep^[Fintype.card V] (A, B) := by
  simpa [Nat.card_eq_fintype_card] using G.geodesicShadowStep_iterate_stabilizes A B (by simpa)

/-- The stabilized *iterated geodesic shadow closure* `(A*, B*)` on a finite graph `G`. -/
noncomputable def geodesicShadowClosure (G : SimpleGraph V) (A B : Set V) :
    Set V × Set V :=
  G.geodesicShadowStep^[Nat.card V] (A, B)

theorem geodesicShadowClosure_def (G : SimpleGraph V) (A B : Set V) :
    G.geodesicShadowClosure A B = G.geodesicShadowStep^[Nat.card V] (A, B) := rfl

@[simp] theorem geodesicShadowStep_geodesicShadowClosure [Finite V] (G : SimpleGraph V)
    (A B : Set V) :
    G.geodesicShadowStep (G.geodesicShadowClosure A B) = G.geodesicShadowClosure A B := by
  rw [geodesicShadowClosure_def, ← Function.iterate_succ_apply' G.geodesicShadowStep]
  exact G.geodesicShadowStep_iterate_stabilizes A B (Nat.le_succ _)

theorem isConvexSet_geodesicShadowClosure_fst [Finite V] (G : SimpleGraph V)
    (A B : Set V) : IsConvexSet G (G.geodesicShadowClosure A B).1 :=
  (geodesicShadowStep_eq_self_iff.mp (G.geodesicShadowStep_geodesicShadowClosure A B)).1

theorem isConvexSet_geodesicShadowClosure_snd [Finite V] (G : SimpleGraph V)
    (A B : Set V) : IsConvexSet G (G.geodesicShadowClosure A B).2 :=
  (geodesicShadowStep_eq_self_iff.mp (G.geodesicShadowStep_geodesicShadowClosure A B)).2.1

theorem isShadowClosed_geodesicShadowClosure [Finite V] (G : SimpleGraph V) (A B : Set V) :
    G.IsShadowClosed (G.geodesicShadowClosure A B).1 (G.geodesicShadowClosure A B).2 :=
  (geodesicShadowStep_eq_self_iff.mp (G.geodesicShadowStep_geodesicShadowClosure A B)).2.2

theorem subset_geodesicShadowClosure_fst (G : SimpleGraph V) (A B : Set V) :
    A ⊆ (G.geodesicShadowClosure A B).1 :=
  (G.subset_geodesicShadowStep_iterate (A, B) (Nat.card V)).1

theorem subset_geodesicShadowClosure_snd (G : SimpleGraph V) (A B : Set V) :
    B ⊆ (G.geodesicShadowClosure A B).2 :=
  (G.subset_geodesicShadowStep_iterate (A, B) (Nat.card V)).2

/-- Minimality of `SimpleGraph.geodesicShadowClosure`. -/
theorem geodesicShadowClosure_min {A B A' B' : Set V} (hAA' : A ⊆ A')
    (hBB' : B ⊆ B') (hA' : IsConvexSet G A') (hB' : IsConvexSet G B')
    (hSC : G.IsShadowClosed A' B') :
    (G.geodesicShadowClosure A B).1 ⊆ A' ∧ (G.geodesicShadowClosure A B).2 ⊆ B' := by
  have hfix : G.geodesicShadowStep (A', B') = (A', B') :=
    geodesicShadowStep_eq_self_iff.mpr ⟨hA', hB', hSC⟩
  have hiter : ∀ k : ℕ, (G.geodesicShadowStep^[k] (A, B)).1 ⊆ A' ∧
      (G.geodesicShadowStep^[k] (A, B)).2 ⊆ B' := by
    intro k; induction k with
    | zero => exact ⟨hAA', hBB'⟩
    | succ k ih =>
      have hm := G.geodesicShadowStep_mono
        (p := G.geodesicShadowStep^[k] (A, B)) (q := (A', B')) ih.1 ih.2
      rw [hfix] at hm; rw [Function.iterate_succ_apply' G.geodesicShadowStep k (A, B)]; exact hm
  exact hiter (Nat.card V)

/-- A geodesic halfspace `K` separates `A` and `B` iff it separates `G.geodesicShadowClosure A B`.
-/
theorem IsGeodesicHalfspace.separates_geodesicShadowClosure_iff {K A B : Set V}
    (hK : G.IsGeodesicHalfspace K) :
    (A ⊆ K ∧ B ⊆ Kᶜ) ↔
      ((G.geodesicShadowClosure A B).1 ⊆ K ∧ (G.geodesicShadowClosure A B).2 ⊆ Kᶜ) :=
  hK.separates_geodesicShadowStep_iterate_iff (A, B) (Nat.card V)

theorem not_exists_halfspace_separates_of_not_disjoint_geodesicShadowClosure
    {A B : Set V} (hnd : ¬ Disjoint (G.geodesicShadowClosure A B).1
      (G.geodesicShadowClosure A B).2) :
    ¬ ∃ K : Set V, G.IsGeodesicHalfspace K ∧ A ⊆ K ∧ B ⊆ Kᶜ := by
  rintro ⟨K, hK, hAK, hBK⟩
  obtain ⟨h1, h2⟩ := hK.separates_geodesicShadowClosure_iff.mp ⟨hAK, hBK⟩
  exact hnd (Disjoint.mono h1 h2 disjoint_compl_right)

theorem Iso.image_geodesicShadowStep (e : G ≃g H) (p : Set V × Set V) :
    (e '' (G.geodesicShadowStep p).1, e '' (G.geodesicShadowStep p).2) =
      H.geodesicShadowStep (e '' p.1, e '' p.2) := by
  ext y <;> simp [geodesicShadowStep]

@[simp] theorem Iso.image_geodesicShadowClosure (e : G ≃g H)
    (A B : Set V) :
    (e '' (G.geodesicShadowClosure A B).1, e '' (G.geodesicShadowClosure A B).2) =
      H.geodesicShadowClosure (e '' A) (e '' B) := by
  have hcard : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  rw [geodesicShadowClosure_def, geodesicShadowClosure_def, ← hcard]
  induction Nat.card V with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e.image_geodesicShadowStep, ih]

end IteratedShadowClosure

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma mem_geodesicInterval_of_adj_adj {V : Type*} {G : SimpleGraph V} {u m v : V}
    (hum : G.Adj u m) (hmv : G.Adj m v) (hed : G.edist u v = 2) :
    m ∈ geodesicInterval G u v := by
  refine mem_geodesicInterval.mpr ⟨edist_ne_top_iff_reachable.mp (by rw [hed]; decide), ?_⟩
  rw [edist_eq_one_iff_adj.mpr hum, edist_eq_one_iff_adj.mpr hmv, hed]; decide

private lemma notMem_geodesicShadow_of_hull_subset {V : Type*} {G : SimpleGraph V}
    {A B T : Set V} {x : V} (hT : IsConvexSet G T) (hxB : insert x B ⊆ T) (hAT : Disjoint A T) :
    x ∉ G.geodesicShadow A B := by
  intro hx; obtain ⟨a, haH, haA⟩ := mem_geodesicShadow_iff.mp hx
  exact Set.disjoint_left.mp hAT haA (G.geodesicHull_min hxB hT haH)

private lemma pathGraph3_shadow_singleton_sub {a c : Fin 3} (b : Fin 3)
    (hadj : (pathGraph 3).Adj b c) (hda : a ≠ b) (hdb : a ≠ c)
    (hxbc : ∀ x : Fin 3, x ≠ a → x = b ∨ x = c) :
    (pathGraph 3).geodesicShadow ({a} : Set (Fin 3)) ({c} : Set (Fin 3)) ⊆ {a} := by
  have hbc : IsConvexSet (pathGraph 3) ({b, c} : Set (Fin 3)) := isConvexSet_pair_of_adj hadj
  have hd : Disjoint ({a} : Set (Fin 3)) {b, c} := by
    rw [Set.disjoint_left]; intro y hy; simp_all
  intro x hx; by_cases hxa : x = a
  · exact hxa ▸ rfl
  · exfalso; refine notMem_geodesicShadow_of_hull_subset hbc ?_ hd hx
    intro y hy; rcases hy with rfl | rfl
    · exact hxbc y hxa
    · exact Or.inr rfl

theorem isGeodesicHalfspace_pathGraph_three_zero :
    (pathGraph 3).IsGeodesicHalfspace ({0} : Set (Fin 3)) := by
  refine ⟨isConvexSet_singleton (pathGraph 3) 0, ?_⟩
  have hc : ({0} : Set (Fin 3))ᶜ = {1, 2} := by ext x; fin_cases x <;> simp
  rw [hc]; exact isConvexSet_pair_of_adj (by decide : (pathGraph 3).Adj 1 2)

theorem isOsculating_pathGraph_three_zero_one_two :
    (pathGraph 3).IsOsculating ({0, 1} : Set (Fin 3)) ({2} : Set (Fin 3)) := by
  refine ⟨?_, 1, by simp, 2, by simp, by decide⟩
  rw [Set.disjoint_left]; intro x hx; fin_cases x <;> simp at hx ⊢

theorem isShadowClosed_pathGraph_three_zero_two :
    (pathGraph 3).IsShadowClosed ({0} : Set (Fin 3)) ({2} : Set (Fin 3)) :=
  ⟨Set.Subset.antisymm
      (pathGraph3_shadow_singleton_sub 1 (by decide) (by decide) (by decide)
        fun x h ↦ by fin_cases x <;> simp_all)
      ((pathGraph 3).subset_geodesicShadow _ _),
    Set.Subset.antisymm
      (pathGraph3_shadow_singleton_sub 1 (by decide) (by decide) (by decide)
        fun x h ↦ by fin_cases x <;> simp_all)
      ((pathGraph 3).subset_geodesicShadow _ _)⟩

theorem geodesicShadow_pathGraph_three_one_two :
    (pathGraph 3).geodesicShadow ({1} : Set (Fin 3)) ({2} : Set (Fin 3)) = {0, 1} := by
  ext x; fin_cases x
  · have hed02 : (pathGraph 3).edist 0 2 = 2 :=
      edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩
    simpa using geodesicInterval_mem_geodesicShadow (A := ({1} : Set (Fin 3)))
      (B := ({2} : Set (Fin 3))) (Set.mem_singleton 1) (Set.mem_singleton 2)
      (mem_geodesicInterval_of_adj_adj
        (by decide : (pathGraph 3).Adj 0 1) (by decide : (pathGraph 3).Adj 1 2) hed02)
  · exact iff_of_true ((pathGraph 3).subset_geodesicShadow _ _ (by simp)) (by simp)
  · simp

theorem geodesicShadowClosure_pathGraph_three_one_two :
    (pathGraph 3).geodesicShadowClosure ({1} : Set (Fin 3)) ({2} : Set (Fin 3)) =
      ({0, 1}, {2}) := by
  have h01 : ({0, 1} : Set (Fin 3)) = ({2} : Set (Fin 3))ᶜ := by ext x; fin_cases x <;> simp
  have h01_conv : IsConvexSet (pathGraph 3) ({0, 1} : Set (Fin 3)) :=
    isConvexSet_pair_of_adj (by decide : (pathGraph 3).Adj 0 1)
  have h2_half : (pathGraph 3).IsGeodesicHalfspace ({2} : Set (Fin 3)) :=
    ⟨isConvexSet_singleton (pathGraph 3) 2, h01 ▸ h01_conv⟩
  have h21 : (pathGraph 3).geodesicShadow ({2} : Set (Fin 3)) ({1} : Set (Fin 3)) = {2} :=
    Set.Subset.antisymm
      (pathGraph3_shadow_singleton_sub 0 (by decide) (by decide) (by decide)
        fun x h ↦ by fin_cases x <;> simp_all)
      ((pathGraph 3).subset_geodesicShadow _ _)
  have hstep1 : (pathGraph 3).geodesicShadowStep ({1}, {2}) = ({0, 1}, {2}) := by
    rw [geodesicShadowStep_def, geodesicShadow_pathGraph_three_one_two, h21,
      (pathGraph 3).geodesicHull_pair_of_adj (by decide : (pathGraph 3).Adj 0 1),
      (pathGraph 3).geodesicHull_singleton 2]
  have hsc : (pathGraph 3).IsShadowClosed ({0, 1} : Set (Fin 3)) ({2} : Set (Fin 3)) := by
    have hsc0 := h2_half.compl.isShadowClosed; rwa [compl_compl, ← h01] at hsc0
  have hfix : (pathGraph 3).geodesicShadowStep ({0, 1}, {2}) = ({0, 1}, {2}) :=
    geodesicShadowStep_eq_self_iff.mpr ⟨h01_conv, isConvexSet_singleton (pathGraph 3) 2, hsc⟩
  have hfix1 : (pathGraph 3).geodesicShadowStep^[1 + 1] ({1}, {2}) =
      (pathGraph 3).geodesicShadowStep^[1] ({1}, {2}) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hstep1, hfix]
  rw [geodesicShadowClosure_def, Nat.card_eq_fintype_card, Fintype.card_fin]
  simpa [Function.iterate_one, hstep1] using geodesicShadowStep_iterate_eq_of_eq hfix1 3 (by decide)

private lemma edist_pathGraph_four_zero_three : (pathGraph 4).edist 0 3 = 3 := by
  let p : (pathGraph 4).Walk 0 3 :=
    Walk.cons (by decide : (pathGraph 4).Adj 0 1)
      (Walk.cons (by decide : (pathGraph 4).Adj 1 2)
        (Walk.cons (by decide : (pathGraph 4).Adj 2 3) .nil))
  have hle : (pathGraph 4).edist 0 3 ≤ ((3 : ℕ) : ℕ∞) := by simpa [p] using p.edist_le
  have hcn : (pathGraph 4).commonNeighbors 0 3 = ∅ := by
    ext x; rw [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]; fin_cases x <;> decide
  have hgt : ((2 : ℕ) : ℕ∞) < (pathGraph 4).edist 0 3 :=
    two_lt_edist_iff.mpr ⟨by decide, by decide, hcn⟩
  let d := ((pathGraph 4).edist 0 3).toNat
  have hd : (d : ℕ∞) = (pathGraph 4).edist 0 3 :=
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top 3) hle)
  have hle' : d ≤ 3 := ENat.natCast_le_natCast.mp (hd.symm ▸ hle)
  have hgt' : 2 < d := ENat.natCast_lt_natCast.mp (hd.symm ▸ hgt)
  have hd3 : d = 3 := by omega
  rw [← hd, hd3]; rfl

theorem isLocallyGeodesicConvex_pathGraph_four_zero_three :
    (pathGraph 4).IsLocallyGeodesicConvex ({0, 3} : Set (Fin 4)) := by
  intro x y hx hy hed
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp at hed
  · exact absurd (edist_pathGraph_four_zero_three ▸ hed) (by decide)
  · rw [edist_comm, edist_pathGraph_four_zero_three] at hed; exact absurd hed (by decide)
  · simp at hed

theorem not_isConvexSet_pathGraph_four_zero_three :
    ¬ IsConvexSet (pathGraph 4) ({0, 3} : Set (Fin 4)) := by
  intro hconv
  have hed13 : (pathGraph 4).edist 1 3 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨2, by decide, by decide⟩⟩
  have h1_int : (1 : Fin 4) ∈ geodesicInterval (pathGraph 4) 0 3 := by
    refine mem_geodesicInterval.mpr
      ⟨edist_ne_top_iff_reachable.mp (by rw [edist_pathGraph_four_zero_three]; decide), ?_⟩
    rw [edist_eq_one_iff_adj.mpr (by decide : (pathGraph 4).Adj 0 1), hed13,
      edist_pathGraph_four_zero_three]; decide
  have h1 : (1 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) :=
    IsConvexSet.geodesicInterval_subset hconv (by simp) (by simp) h1_int
  simp at h1

theorem isConvexSet_cycleGraph_four_zero_one :
    IsConvexSet (cycleGraph 4) ({0, 1} : Set (Fin 4)) :=
  isConvexSet_pair_of_adj (by decide : (cycleGraph 4).Adj 0 1)

theorem isLocallyGeodesicConvex_cycleGraph_four_zero_one :
    (cycleGraph 4).IsLocallyGeodesicConvex ({0, 1} : Set (Fin 4)) :=
  IsConvexSet.isLocallyGeodesicConvex isConvexSet_cycleGraph_four_zero_one

theorem isGeodesicHalfspace_cycleGraph_four_zero_one :
    (cycleGraph 4).IsGeodesicHalfspace ({0, 1} : Set (Fin 4)) := by
  refine ⟨isConvexSet_cycleGraph_four_zero_one, ?_⟩
  have hc : ({0, 1} : Set (Fin 4))ᶜ = {2, 3} := by ext x; fin_cases x <;> simp
  rw [hc]; exact isConvexSet_pair_of_adj (by decide : (cycleGraph 4).Adj 2 3)

theorem isShadowClosed_cycleGraph_four_zero_one_two_three :
    (cycleGraph 4).IsShadowClosed ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) := by
  have hc : ({0, 1} : Set (Fin 4))ᶜ = {2, 3} := by ext x; fin_cases x <;> simp
  simpa [hc] using isGeodesicHalfspace_cycleGraph_four_zero_one.isShadowClosed

theorem not_isLocallyGeodesicConvex_cycleGraph_four_zero_two :
    ¬ (cycleGraph 4).IsLocallyGeodesicConvex ({0, 2} : Set (Fin 4)) := by
  intro hloc
  have hed02 : (cycleGraph 4).edist 0 2 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩
  have h1 : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := hloc (by simp) (by simp) hed02
    (mem_geodesicInterval_of_adj_adj (by decide) (by decide) hed02)
  simp at h1

theorem not_isConvexSet_cycleGraph_four_zero_two :
    ¬ IsConvexSet (cycleGraph 4) ({0, 2} : Set (Fin 4)) :=
  fun h ↦ not_isLocallyGeodesicConvex_cycleGraph_four_zero_two
    (IsConvexSet.isLocallyGeodesicConvex h)

private lemma fin4_hull_pair_univ {G : SimpleGraph (Fin 4)} (u v m₁ m₂ : Fin 4)
    (hm₁ : G.Adj u m₁ ∧ G.Adj m₁ v) (hm₂ : G.Adj u m₂ ∧ G.Adj m₂ v)
    (hed : G.edist u v = 2) (hset : ∀ x : Fin 4, x = u ∨ x = m₁ ∨ x = m₂ ∨ x = v) :
    G.geodesicHull {u, v} = Set.univ := by
  apply Set.eq_univ_of_forall; intro x
  rcases hset x with rfl | rfl | rfl | rfl
  · exact G.subset_geodesicHull _ (Set.mem_insert x {v})
  · exact G.geodesicInterval_subset_geodesicHull (u := u) (v := v) (Set.mem_insert u {v})
      (Set.mem_insert_of_mem u rfl) (mem_geodesicInterval_of_adj_adj hm₁.1 hm₁.2 hed)
  · exact G.geodesicInterval_subset_geodesicHull (u := u) (v := v) (Set.mem_insert u {v})
      (Set.mem_insert_of_mem u rfl) (mem_geodesicInterval_of_adj_adj hm₂.1 hm₂.2 hed)
  · exact G.subset_geodesicHull _ (Set.mem_insert_of_mem u rfl)

theorem geodesicHull_cycleGraph_four_zero_two :
    (cycleGraph 4).geodesicHull ({0, 2} : Set (Fin 4)) = Set.univ :=
  fin4_hull_pair_univ 0 2 1 3 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩)
    (fun x ↦ by fin_cases x <;> simp)

theorem isGeodesicHalfspace_diamondGraph_zero :
    diamondGraph.IsGeodesicHalfspace ({0} : Set (Fin 4)) := by
  refine ⟨isConvexSet_singleton diamondGraph 0, ?_⟩
  have hc : ({0} : Set (Fin 4))ᶜ = {1, 2, 3} := by ext x; fin_cases x <;> simp
  rw [hc]; refine IsClique.isConvexSet fun a ha b hb hne ↦ ?_
  fin_cases a <;> fin_cases b <;> simp_all

theorem isGeodesicHalfspace_diamondGraph_zero_one :
    diamondGraph.IsGeodesicHalfspace ({0, 1} : Set (Fin 4)) := by
  refine ⟨isConvexSet_pair_of_adj (by decide : diamondGraph.Adj 0 1), ?_⟩
  have hc : ({0, 1} : Set (Fin 4))ᶜ = {2, 3} := by ext x; fin_cases x <;> simp
  rw [hc]; exact isConvexSet_pair_of_adj (by decide : diamondGraph.Adj 2 3)

theorem isShadowClosed_diamondGraph_zero_one_two_three :
    diamondGraph.IsShadowClosed ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) := by
  have hc : ({0, 1} : Set (Fin 4))ᶜ = {2, 3} := by ext x; fin_cases x <;> simp
  simpa [hc] using isGeodesicHalfspace_diamondGraph_zero_one.isShadowClosed

theorem geodesicHull_diamondGraph_zero_three :
    diamondGraph.geodesicHull ({0, 3} : Set (Fin 4)) = Set.univ :=
  fin4_hull_pair_univ 0 3 1 2 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (edist_eq_two_iff.mpr ⟨by decide, not_adj_diamondGraph_zero_three, ⟨1, by decide, by decide⟩⟩)
    (fun x ↦ by fin_cases x <;> simp)

theorem geodesicShadowClosure_diamondGraph_zero_three_one :
    diamondGraph.geodesicShadowClosure ({0, 3} : Set (Fin 4)) ({1} : Set (Fin 4)) =
      (Set.univ, Set.univ) := by
  let p := diamondGraph.geodesicShadowClosure ({0, 3} : Set (Fin 4)) ({1} : Set (Fin 4))
  have hp1 : p.1 = Set.univ := Set.eq_univ_of_univ_subset <|
    geodesicHull_diamondGraph_zero_three ▸
      (diamondGraph.geodesicHull_mono (diamondGraph.subset_geodesicShadowClosure_fst _ _)).trans
        (diamondGraph.geodesicHull_eq_self
          (diamondGraph.isConvexSet_geodesicShadowClosure_fst _ _)).le
  have heq := (diamondGraph.isShadowClosed_geodesicShadowClosure _ _).eq_univ_of_not_disjoint
    (Set.not_disjoint_iff.mpr ⟨1, hp1 ▸ Set.mem_univ 1,
      diamondGraph.subset_geodesicShadowClosure_snd _ _ rfl⟩)
  exact Prod.ext heq.1 heq.2

theorem not_exists_isGeodesicHalfspace_separates_diamondGraph_zero_three_one :
    ¬ ∃ K : Set (Fin 4), diamondGraph.IsGeodesicHalfspace K ∧
      ({0, 3} : Set (Fin 4)) ⊆ K ∧ ({1} : Set (Fin 4)) ⊆ Kᶜ := by
  refine not_exists_halfspace_separates_of_not_disjoint_geodesicShadowClosure ?_
  rw [geodesicShadowClosure_diamondGraph_zero_three_one]
  exact Set.not_disjoint_iff.mpr ⟨1, Set.mem_univ 1, Set.mem_univ 1⟩

end Witnesses

end SimpleGraph
