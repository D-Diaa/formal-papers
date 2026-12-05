module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Orientability

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Nonfacial Triangles, Boundary Edges, Combinatorial Rods, Cables, and Pylonic Vertices

Decidability-free theory of nonfacial triangles, boundary edges/chords, combinatorial rods and
cables, the cable subgraph, combinatorially irreducible triangulations, pylonic vertices, and
disjoint cables on `AbstractSimplicialComplex`, with `SimplicialEquiv` transport, closed and
once-punctured characterizations, degree bounds, pylonic uniqueness, and degree handshaking.

## Main declarations

- `AbstractSimplicialComplex.IsNonfacialTriangle`, `AbstractSimplicialComplex.InNonfacialTriangle`,
  `AbstractSimplicialComplex.IsBoundaryEdge`, `AbstractSimplicialComplex.IsBoundaryChord`,
  `AbstractSimplicialComplex.IsBoundaryThreeCycle`.
- `AbstractSimplicialComplex.IsCombinatorialRod`, `AbstractSimplicialComplex.IsCombinatorialCable`,
  `AbstractSimplicialComplex.cableSubgraph`,
  `AbstractSimplicialComplex.IsCombinatoriallyIrreducible`,
  `AbstractSimplicialComplex.IsPylonicVertex`, `AbstractSimplicialComplex.IsPylonicTriangulation`,
  `AbstractSimplicialComplex.HasDisjointCables`.
- `AbstractSimplicialComplex.IsClosedSurfaceTriangulation` rod, degree, and handshaking theorems,
  `AbstractSimplicialComplex.IsOncePuncturedSurfaceTriangulation.isCombinatorialRod_iff`,
  `AbstractSimplicialComplex.IsPylonicVertex.unique_of_two_cables`,
  `AbstractSimplicialComplex.HasDisjointCables.not_isPylonicTriangulation`.
-/

public section

namespace AbstractSimplicialComplex

/-! ### 1. Nonfacial triangles, boundary edges, rods, cables, and pylonic vertices -/

section CableDefs
variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

private lemma card_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma exists_third_of_card_three [DecidableEq ι] {a b : ι} {σ : Finset ι}
    (hab : a ≠ b) (hsub : ({a, b} : Finset ι) ⊆ σ) (hcard : σ.card = 3) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset ι) = σ := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hab] : (σ \ {a, b}).card = 1)
  obtain ⟨hcσ, hcnot⟩ := Finset.mem_sdiff.mp (hc.symm ▸ Finset.mem_singleton_self c)
  have hca : c ≠ a := fun h ↦ hcnot (by simp [h])
  have hcb : c ≠ b := fun h ↦ hcnot (by simp [h])
  refine ⟨c, hca, hcb, Finset.eq_of_subset_of_card_le ?_
    (by rw [hcard, card_triple hab hca.symm hcb.symm])⟩
  rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub; exact ⟨hsub.1, hsub.2, hcσ⟩

private lemma pair_eq_pair_iff [DecidableEq ι] {a b c d : ι} :
    ({a, b} : Finset ι) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  ⟨fun h ↦ by
    have ha : a ∈ ({c, d} : Finset ι) := h ▸ by simp
    have hb : b ∈ ({c, d} : Finset ι) := h ▸ by simp
    have hc : c ∈ ({a, b} : Finset ι) := h.symm ▸ by simp
    have hd : d ∈ ({a, b} : Finset ι) := h.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd; tauto,
   fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Finset.pair_comm _ _)⟩

/-- Three vertices `u, v, w` form a nonfacial triangle in `K` if they are pairwise distinct,
pairwise adjacent in `K.oneSkeleton`, and do not lie together in any face of `K`. -/
def IsNonfacialTriangle (K : AbstractSimplicialComplex ι) (u v w : ι) : Prop :=
  u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ K.oneSkeleton.Adj u v ∧ K.oneSkeleton.Adj v w ∧
    K.oneSkeleton.Adj u w ∧ ¬ ∃ σ ∈ K.faces, u ∈ σ ∧ v ∈ σ ∧ w ∈ σ

theorem isNonfacialTriangle_def (K : AbstractSimplicialComplex ι) (u v w : ι) :
    K.IsNonfacialTriangle u v w ↔ u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ K.oneSkeleton.Adj u v ∧
      K.oneSkeleton.Adj v w ∧ K.oneSkeleton.Adj u w ∧ ¬ ∃ σ ∈ K.faces, u ∈ σ ∧ v ∈ σ ∧ w ∈ σ := by
  rfl

@[simp, grind =]
theorem isNonfacialTriangle_iff {u v w : ι} :
    K.IsNonfacialTriangle u v w ↔ u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ K.oneSkeleton.Adj u v ∧
      K.oneSkeleton.Adj v w ∧ K.oneSkeleton.Adj u w ∧ ¬ ∃ σ ∈ K.faces, u ∈ σ ∧ v ∈ σ ∧ w ∈ σ := by
  rfl

/-- Over `[DecidableEq ι]`, `IsNonfacialTriangle` is equivalent to pairwise distinctness,
pairwise adjacency in `K.oneSkeleton`, and `{u, v, w} ∉ K.faces`. -/
theorem isNonfacialTriangle_iff_not_mem [DecidableEq ι] {u v w : ι} :
    K.IsNonfacialTriangle u v w ↔ u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ K.oneSkeleton.Adj u v ∧
      K.oneSkeleton.Adj v w ∧ K.oneSkeleton.Adj u w ∧ ({u, v, w} : Finset ι) ∉ K.faces := by
  have hex : (∃ σ ∈ K.faces, u ∈ σ ∧ v ∈ σ ∧ w ∈ σ) ↔ ({u, v, w} : Finset ι) ∈ K.faces :=
    ⟨fun ⟨σ, hσ, hu, hv, hw⟩ ↦ (K.isRelLowerSet_faces hσ).2
        (by simp [Finset.insert_subset_iff, hu, hv, hw]) (Finset.insert_nonempty u {v, w}),
     fun h ↦ ⟨{u, v, w}, h, by simp⟩⟩
  rw [isNonfacialTriangle_iff, hex]

/-- An edge `{u, v}` lies in a nonfacial triangle of `K`. -/
def InNonfacialTriangle (K : AbstractSimplicialComplex ι) (u v : ι) : Prop :=
  ∃ w, K.IsNonfacialTriangle u v w

theorem inNonfacialTriangle_def (K : AbstractSimplicialComplex ι) (u v : ι) :
    K.InNonfacialTriangle u v ↔ ∃ w, K.IsNonfacialTriangle u v w := by rfl

@[simp, grind =]
theorem inNonfacialTriangle_iff {u v : ι} :
    K.InNonfacialTriangle u v ↔ ∃ w, K.IsNonfacialTriangle u v w := by rfl

theorem inNonfacialTriangle_comm {u v : ι} :
    K.InNonfacialTriangle u v ↔ K.InNonfacialTriangle v u := by
  refine ⟨fun ⟨w, h⟩ ↦ ⟨w, ?_⟩, fun ⟨w, h⟩ ↦ ⟨w, ?_⟩⟩ <;>
  · obtain ⟨h1, h2, h3, ha1, ha2, ha3, hnf⟩ := isNonfacialTriangle_iff.mp h
    exact isNonfacialTriangle_iff.mpr ⟨h1.symm, h3, h2, ha1.symm, ha3, ha2,
      fun ⟨σ, hσ, a, b, c⟩ ↦ hnf ⟨σ, hσ, b, a, c⟩⟩

/-- An edge `{u, v}` is a boundary edge of `K` if `u` and `v` are adjacent in `K.oneSkeleton` and
belong together to a unique $2$-simplex of `K` (expressed via its unique third vertex `w`). -/
def IsBoundaryEdge (K : AbstractSimplicialComplex ι) (u v : ι) : Prop :=
  K.oneSkeleton.Adj u v ∧
    ∃! w : ι, w ≠ u ∧ w ≠ v ∧ ∃ σ ∈ K.faces, σ.card = 3 ∧ u ∈ σ ∧ v ∈ σ ∧ w ∈ σ

theorem isBoundaryEdge_def (K : AbstractSimplicialComplex ι) (u v : ι) :
    K.IsBoundaryEdge u v ↔ K.oneSkeleton.Adj u v ∧
      ∃! w : ι, w ≠ u ∧ w ≠ v ∧ ∃ σ ∈ K.faces, σ.card = 3 ∧ u ∈ σ ∧ v ∈ σ ∧ w ∈ σ := by rfl

@[simp, grind =]
theorem isBoundaryEdge_iff {u v : ι} :
    K.IsBoundaryEdge u v ↔ K.oneSkeleton.Adj u v ∧
      ∃! w : ι, w ≠ u ∧ w ≠ v ∧ ∃ σ ∈ K.faces, σ.card = 3 ∧ u ∈ σ ∧ v ∈ σ ∧ w ∈ σ := by rfl

theorem isBoundaryEdge_comm {u v : ι} : K.IsBoundaryEdge u v ↔ K.IsBoundaryEdge v u := by
  rw [isBoundaryEdge_iff, isBoundaryEdge_iff, K.oneSkeleton.adj_comm]
  refine and_congr_right fun _ ↦ existsUnique_congr fun w ↦ ⟨?_, ?_⟩
  · rintro ⟨hwu, hwv, σ, hσ, hc, hu, hv, hw⟩; exact ⟨hwv, hwu, σ, hσ, hc, hv, hu, hw⟩
  · rintro ⟨hwv, hwu, σ, hσ, hc, hv, hu, hw⟩; exact ⟨hwu, hwv, σ, hσ, hc, hu, hv, hw⟩

/-- Over `[DecidableEq ι]`, `K.IsBoundaryEdge u v` is equivalent to `{u, v}` being a
$2$-dimensional boundary ridge of `K`. -/
theorem isBoundaryEdge_iff_isBoundaryRidge [DecidableEq ι] {u v : ι} :
    K.IsBoundaryEdge u v ↔ K.toPreAbstractSimplicialComplex.IsBoundaryRidge 2 {u, v} := by
  rw [isBoundaryEdge_iff, PreAbstractSimplicialComplex.isBoundaryRidge_iff,
    PreAbstractSimplicialComplex.isRidge_iff, Set.encard_eq_one,
    mem_toPreAbstractSimplicialComplex, oneSkeleton_adj]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ne_eq, not_false_eq_true, Finset.card_pair, and_true, true_and]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨w, ⟨hwu, hwv, σ, hσ, hc, hu, hv, hw⟩, huniq⟩
      have hσeq : ({u, v, w} : Finset ι) = σ := Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hu, hv, hw])
        (by rw [hc, card_triple huv (Ne.symm hwu) (Ne.symm hwv)])
      refine ⟨σ, Set.ext fun τ ↦ ?_⟩
      simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff,
        mem_toPreAbstractSimplicialComplex, Set.mem_singleton_iff]
      refine ⟨fun ⟨hτK, hsub, hτc⟩ ↦ ?_,
        fun h ↦ h ▸ ⟨hσ, by simp [Finset.insert_subset_iff, hu, hv], hc⟩⟩
      obtain ⟨w', hw'u, hw'v, hτeq⟩ := exists_third_of_card_three huv hsub hτc
      have hw' : w' = w := huniq w' ⟨hw'u, hw'v, τ, hτK, hτc, hτeq ▸ by simp, hτeq ▸ by simp,
        hτeq ▸ by simp⟩
      exact hτeq.symm.trans (hw' ▸ hσeq)
    · rintro ⟨σ, hinc⟩
      obtain ⟨hσK, hsub, hσc⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
        (hinc.symm ▸ Set.mem_singleton σ)
      obtain ⟨w, hwu, hwv, hσeq⟩ := exists_third_of_card_three huv hsub hσc
      refine ⟨w, ⟨hwu, hwv, σ, hσK, hσc, hσeq ▸ by simp, hσeq ▸ by simp, hσeq ▸ by simp⟩, ?_⟩
      rintro w' ⟨hw'u, hw'v, τ, hτK, hτc, hu', hv', hw'⟩
      have hτeq : τ = σ := Set.mem_singleton_iff.mp (hinc ▸
        PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
          ⟨hτK, by simp [Finset.insert_subset_iff, hu', hv'], hτc⟩)
      have hw'm : w' ∈ ({u, v, w} : Finset ι) := hσeq.symm ▸ hτeq ▸ hw'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'm
      rcases hw'm with rfl | rfl | rfl <;> [exact (hw'u rfl).elim; exact (hw'v rfl).elim; rfl]

/-- An edge `{u, v}` is a boundary chord of `K` if both endpoints are boundary vertices and
`{u, v}` is not a boundary edge. -/
def IsBoundaryChord (K : AbstractSimplicialComplex ι) (u v : ι) : Prop :=
  K.oneSkeleton.Adj u v ∧ K.IsBoundaryVertex u ∧ K.IsBoundaryVertex v ∧ ¬ K.IsBoundaryEdge u v

theorem isBoundaryChord_def (K : AbstractSimplicialComplex ι) (u v : ι) :
    K.IsBoundaryChord u v ↔ K.oneSkeleton.Adj u v ∧ K.IsBoundaryVertex u ∧
      K.IsBoundaryVertex v ∧ ¬ K.IsBoundaryEdge u v := by rfl

@[simp, grind =]
theorem isBoundaryChord_iff {u v : ι} :
    K.IsBoundaryChord u v ↔ K.oneSkeleton.Adj u v ∧ K.IsBoundaryVertex u ∧
      K.IsBoundaryVertex v ∧ ¬ K.IsBoundaryEdge u v := by rfl

theorem isBoundaryChord_comm {u v : ι} : K.IsBoundaryChord u v ↔ K.IsBoundaryChord v u := by
  rw [isBoundaryChord_iff, isBoundaryChord_iff, K.oneSkeleton.adj_comm, isBoundaryEdge_comm]; tauto

/-- `K` has a boundary $3$-cycle when it has exactly three boundary vertices. -/
def IsBoundaryThreeCycle (K : AbstractSimplicialComplex ι) : Prop :=
  Set.ncard {v : ι | K.IsBoundaryVertex v} = 3

theorem isBoundaryThreeCycle_def (K : AbstractSimplicialComplex ι) :
    K.IsBoundaryThreeCycle ↔ Set.ncard {v : ι | K.IsBoundaryVertex v} = 3 := by rfl

@[simp, grind =]
theorem isBoundaryThreeCycle_iff :
    K.IsBoundaryThreeCycle ↔ Set.ncard {v : ι | K.IsBoundaryVertex v} = 3 := by rfl

/-- An edge `{u, v}` of `K` is a combinatorial rod (non-contractible edge) when it lies in a
nonfacial triangle, is a boundary chord, is a boundary edge of a boundary $3$-cycle, or belongs
to a closed surface triangulation on at most four vertices. -/
def IsCombinatorialRod (K : AbstractSimplicialComplex ι) (u v : ι) : Prop :=
  K.oneSkeleton.Adj u v ∧ (K.InNonfacialTriangle u v ∨ K.IsBoundaryChord u v ∨
    (K.IsBoundaryEdge u v ∧ K.IsBoundaryThreeCycle) ∨
    (K.IsClosedSurfaceTriangulation ∧ Nat.card ι ≤ 4))

theorem isCombinatorialRod_def (K : AbstractSimplicialComplex ι) (u v : ι) :
    K.IsCombinatorialRod u v ↔ K.oneSkeleton.Adj u v ∧
      (K.InNonfacialTriangle u v ∨ K.IsBoundaryChord u v ∨
        (K.IsBoundaryEdge u v ∧ K.IsBoundaryThreeCycle) ∨
        (K.IsClosedSurfaceTriangulation ∧ Nat.card ι ≤ 4)) := by rfl

@[simp, grind =]
theorem isCombinatorialRod_iff {u v : ι} :
    K.IsCombinatorialRod u v ↔ K.oneSkeleton.Adj u v ∧
      (K.InNonfacialTriangle u v ∨ K.IsBoundaryChord u v ∨
        (K.IsBoundaryEdge u v ∧ K.IsBoundaryThreeCycle) ∨
        (K.IsClosedSurfaceTriangulation ∧ Nat.card ι ≤ 4)) := by rfl

theorem isCombinatorialRod_comm {u v : ι} :
    K.IsCombinatorialRod u v ↔ K.IsCombinatorialRod v u := by
  rw [isCombinatorialRod_iff, isCombinatorialRod_iff, K.oneSkeleton.adj_comm,
    inNonfacialTriangle_comm, isBoundaryChord_comm, isBoundaryEdge_comm]

/-- An edge `{u, v}` of `K` is a combinatorial cable (contractible edge) when it is an edge of
`K.oneSkeleton` that is not a combinatorial rod. -/
def IsCombinatorialCable (K : AbstractSimplicialComplex ι) (u v : ι) : Prop :=
  K.oneSkeleton.Adj u v ∧ ¬ K.IsCombinatorialRod u v

theorem isCombinatorialCable_def (K : AbstractSimplicialComplex ι) (u v : ι) :
    K.IsCombinatorialCable u v ↔ K.oneSkeleton.Adj u v ∧ ¬ K.IsCombinatorialRod u v := by rfl

@[simp, grind =]
theorem isCombinatorialCable_iff {u v : ι} :
    K.IsCombinatorialCable u v ↔ K.oneSkeleton.Adj u v ∧ ¬ K.IsCombinatorialRod u v := by rfl

theorem isCombinatorialCable_comm {u v : ι} :
    K.IsCombinatorialCable u v ↔ K.IsCombinatorialCable v u := by
  rw [isCombinatorialCable_iff, isCombinatorialCable_iff, K.oneSkeleton.adj_comm,
    isCombinatorialRod_comm]

/-- The simple graph on `ι` whose edges are the combinatorial cables of `K`. -/
def cableSubgraph (K : AbstractSimplicialComplex ι) : SimpleGraph ι where
  Adj := K.IsCombinatorialCable
  symm := ⟨fun _ _ h ↦ isCombinatorialCable_comm.mp h⟩
  loopless := ⟨fun v h ↦ K.oneSkeleton.loopless.irrefl v h.1⟩

theorem cableSubgraph_def (K : AbstractSimplicialComplex ι) :
    K.cableSubgraph.Adj = K.IsCombinatorialCable := by rfl

@[simp, grind =]
theorem cableSubgraph_adj {u v : ι} :
    K.cableSubgraph.Adj u v ↔ K.IsCombinatorialCable u v := by rfl

/-- `K` is combinatorially irreducible when it admits no combinatorial cables. -/
def IsCombinatoriallyIrreducible (K : AbstractSimplicialComplex ι) : Prop :=
  ∀ u v, ¬ K.IsCombinatorialCable u v

theorem isCombinatoriallyIrreducible_def (K : AbstractSimplicialComplex ι) :
    K.IsCombinatoriallyIrreducible ↔ ∀ u v, ¬ K.IsCombinatorialCable u v := by rfl

@[simp, grind =]
theorem isCombinatoriallyIrreducible_iff :
    K.IsCombinatoriallyIrreducible ↔ ∀ u v, ¬ K.IsCombinatorialCable u v := by rfl

/-- A vertex `p` is a pylonic vertex of `K` when `K` has at least one combinatorial cable and
every combinatorial cable of `K` is incident to `p`. -/
def IsPylonicVertex (K : AbstractSimplicialComplex ι) (p : ι) : Prop :=
  (∃ u v, K.IsCombinatorialCable u v) ∧ ∀ u v, K.IsCombinatorialCable u v → p = u ∨ p = v

theorem isPylonicVertex_def (K : AbstractSimplicialComplex ι) (p : ι) :
    K.IsPylonicVertex p ↔ (∃ u v, K.IsCombinatorialCable u v) ∧
      ∀ u v, K.IsCombinatorialCable u v → p = u ∨ p = v := by rfl

@[simp, grind =]
theorem isPylonicVertex_iff {p : ι} :
    K.IsPylonicVertex p ↔ (∃ u v, K.IsCombinatorialCable u v) ∧
      ∀ u v, K.IsCombinatorialCable u v → p = u ∨ p = v := by rfl

/-- `K` is a pylonic triangulation when it admits a pylonic vertex. -/
def IsPylonicTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  ∃ p, K.IsPylonicVertex p

theorem isPylonicTriangulation_def (K : AbstractSimplicialComplex ι) :
    K.IsPylonicTriangulation ↔ ∃ p, K.IsPylonicVertex p := by rfl

@[simp, grind =]
theorem isPylonicTriangulation_iff :
    K.IsPylonicTriangulation ↔ ∃ p, K.IsPylonicVertex p := by rfl

/-- `K` has disjoint cables when there exist two vertex-disjoint combinatorial cables in `K`. -/
def HasDisjointCables (K : AbstractSimplicialComplex ι) : Prop :=
  ∃ u₁ v₁ u₂ v₂, K.IsCombinatorialCable u₁ v₁ ∧ K.IsCombinatorialCable u₂ v₂ ∧
    u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂

theorem hasDisjointCables_def (K : AbstractSimplicialComplex ι) :
    K.HasDisjointCables ↔ ∃ u₁ v₁ u₂ v₂, K.IsCombinatorialCable u₁ v₁ ∧
      K.IsCombinatorialCable u₂ v₂ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by rfl

@[simp, grind =]
theorem hasDisjointCables_iff :
    K.HasDisjointCables ↔ ∃ u₁ v₁ u₂ v₂, K.IsCombinatorialCable u₁ v₁ ∧
      K.IsCombinatorialCable u₂ v₂ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by rfl

/-! ### 2. `SimplicialEquiv` transport -/

theorem isNonfacialTriangle_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (u v w : ι) : L.IsNonfacialTriangle (e u) (e v) (e w) ↔ K.IsNonfacialTriangle u v w := by
  classical
  have hi := EquivLike.injective e
  rw [isNonfacialTriangle_iff_not_mem, isNonfacialTriangle_iff_not_mem, hi.ne_iff, hi.ne_iff,
    hi.ne_iff, oneSkeleton_adj_iff_of_simplicialEquiv e, oneSkeleton_adj_iff_of_simplicialEquiv e,
    oneSkeleton_adj_iff_of_simplicialEquiv e,
    ← show ({u, v, w} : Finset ι).image e = {e u, e v, e w} by simp [Finset.image_insert]]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      not_congr (e.image_mem_iff {u, v, w})

theorem inNonfacialTriangle_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (u v : ι) : L.InNonfacialTriangle (e u) (e v) ↔ K.InNonfacialTriangle u v :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, (isNonfacialTriangle_iff_of_simplicialEquiv e u v (e.symm w)).mp
      (by simpa using hw)⟩,
   fun ⟨w, hw⟩ ↦ ⟨e w, (isNonfacialTriangle_iff_of_simplicialEquiv e u v w).mpr hw⟩⟩

theorem isBoundaryEdge_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (u v : ι) : L.IsBoundaryEdge (e u) (e v) ↔ K.IsBoundaryEdge u v := by
  classical
  rw [isBoundaryEdge_iff_isBoundaryRidge, isBoundaryEdge_iff_isBoundaryRidge,
    ← show ({u, v} : Finset ι).map e.toEquiv.toEmbedding = {e u, e v} by ext; simp]
  exact e.isBoundaryRidge_iff 2 {u, v}

theorem isBoundaryChord_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (u v : ι) : L.IsBoundaryChord (e u) (e v) ↔ K.IsBoundaryChord u v := by
  rw [isBoundaryChord_iff, isBoundaryChord_iff, oneSkeleton_adj_iff_of_simplicialEquiv e,
    isBoundaryVertex_iff_of_simplicialEquiv e, isBoundaryVertex_iff_of_simplicialEquiv e,
    isBoundaryEdge_iff_of_simplicialEquiv e]

theorem isBoundaryThreeCycle_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.IsBoundaryThreeCycle ↔ K.IsBoundaryThreeCycle := by
  have himg : {v : κ | L.IsBoundaryVertex v} = e.toEquiv '' {v : ι | K.IsBoundaryVertex v} :=
    Set.ext fun y ↦ ⟨fun hy ↦ ⟨e.symm y,
        (isBoundaryVertex_iff_of_simplicialEquiv e (e.symm y)).mp (by simpa using hy),
        e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (isBoundaryVertex_iff_of_simplicialEquiv e x).mpr hx⟩
  rw [isBoundaryThreeCycle_iff, isBoundaryThreeCycle_iff, himg,
    Set.ncard_image_of_injective _ e.toEquiv.injective]

theorem isCombinatorialRod_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (u v : ι) : L.IsCombinatorialRod (e u) (e v) ↔ K.IsCombinatorialRod u v := by
  rw [isCombinatorialRod_iff, isCombinatorialRod_iff, oneSkeleton_adj_iff_of_simplicialEquiv e,
    inNonfacialTriangle_iff_of_simplicialEquiv e, isBoundaryChord_iff_of_simplicialEquiv e,
    isBoundaryEdge_iff_of_simplicialEquiv e, isBoundaryThreeCycle_iff_of_simplicialEquiv e,
    isClosedSurfaceTriangulation_iff_of_simplicialEquiv e, Nat.card_congr e.toEquiv.symm]

theorem isCombinatorialCable_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (u v : ι) : L.IsCombinatorialCable (e u) (e v) ↔ K.IsCombinatorialCable u v := by
  rw [isCombinatorialCable_iff, isCombinatorialCable_iff, oneSkeleton_adj_iff_of_simplicialEquiv e,
    isCombinatorialRod_iff_of_simplicialEquiv e]

theorem isCombinatoriallyIrreducible_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.IsCombinatoriallyIrreducible ↔ K.IsCombinatoriallyIrreducible :=
  ⟨fun h u v hc ↦ h (e u) (e v) ((isCombinatorialCable_iff_of_simplicialEquiv e u v).mpr hc),
   fun h u v hc ↦ h (e.symm u) (e.symm v)
     ((isCombinatorialCable_iff_of_simplicialEquiv e _ _).mp (by simpa using hc))⟩

theorem isPylonicVertex_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (p : ι) : L.IsPylonicVertex (e p) ↔ K.IsPylonicVertex p :=
  and_congr
    ⟨fun ⟨u, v, h⟩ ↦ ⟨e.symm u, e.symm v,
        (isCombinatorialCable_iff_of_simplicialEquiv e _ _).mp (by simpa using h)⟩,
     fun ⟨u, v, h⟩ ↦ ⟨e u, e v, (isCombinatorialCable_iff_of_simplicialEquiv e u v).mpr h⟩⟩
    ⟨fun h u v hc ↦ (h (e u) (e v) ((isCombinatorialCable_iff_of_simplicialEquiv e u v).mpr hc)).imp
        (EquivLike.injective e ·) (EquivLike.injective e ·),
     fun h u v hc ↦ (h (e.symm u) (e.symm v)
        ((isCombinatorialCable_iff_of_simplicialEquiv e _ _).mp (by simpa using hc))).imp
        (fun h1 ↦ by rw [h1, e.apply_symm_apply]) (fun h2 ↦ by rw [h2, e.apply_symm_apply])⟩

theorem isPylonicTriangulation_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.IsPylonicTriangulation ↔ K.IsPylonicTriangulation :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨e.symm p, (isPylonicVertex_iff_of_simplicialEquiv e (e.symm p)).mp
      (by simpa using hp)⟩,
   fun ⟨p, hp⟩ ↦ ⟨e p, (isPylonicVertex_iff_of_simplicialEquiv e p).mpr hp⟩⟩

theorem hasDisjointCables_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.HasDisjointCables ↔ K.HasDisjointCables := by
  have hi := EquivLike.injective e; have his := EquivLike.injective e.symm
  exact ⟨fun ⟨u₁, v₁, u₂, v₂, hc₁, hc₂, h1, h2, h3, h4⟩ ↦
      ⟨e.symm u₁, e.symm v₁, e.symm u₂, e.symm v₂,
        (isCombinatorialCable_iff_of_simplicialEquiv e _ _).mp (by simpa using hc₁),
        (isCombinatorialCable_iff_of_simplicialEquiv e _ _).mp (by simpa using hc₂),
        his.ne h1, his.ne h2, his.ne h3, his.ne h4⟩,
    fun ⟨u₁, v₁, u₂, v₂, hc₁, hc₂, h1, h2, h3, h4⟩ ↦
      ⟨e u₁, e v₁, e u₂, e v₂, (isCombinatorialCable_iff_of_simplicialEquiv e u₁ v₁).mpr hc₁,
        (isCombinatorialCable_iff_of_simplicialEquiv e u₂ v₂).mpr hc₂,
        hi.ne h1, hi.ne h2, hi.ne h3, hi.ne h4⟩⟩

/-! ### 3. Structural characterizations on closed and once-punctured surfaces -/

/-- A closed surface triangulation has no boundary vertices. -/
theorem IsClosedSurfaceTriangulation.not_isBoundaryVertex
    (h : K.IsClosedSurfaceTriangulation) (v : ι) : ¬ K.IsBoundaryVertex v :=
  (h.isInteriorVertex v).not_isBoundaryVertex

/-- A closed surface triangulation has no boundary edges. -/
theorem IsClosedSurfaceTriangulation.not_isBoundaryEdge
    (h : K.IsClosedSurfaceTriangulation) (u v : ι) : ¬ K.IsBoundaryEdge u v := by
  classical
  intro he
  have hbot := (isClosedWeakPseudomanifold_iff.mp
    (isClosedSurfaceTriangulation_iff_isClosedWeakPseudomanifold.mp h).2).2
  rw [← pseudomanifoldBoundary_toPreAbstractSimplicialComplex] at hbot
  exact PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hbot {u, v}
    (isBoundaryEdge_iff_isBoundaryRidge.mp he)

/-- On a closed surface triangulation with at least five vertices, an edge is a combinatorial rod
iff it lies in a nonfacial triangle. -/
theorem IsClosedSurfaceTriangulation.isCombinatorialRod_iff_inNonfacialTriangle
    (h : K.IsClosedSurfaceTriangulation) (hcard : 5 ≤ Nat.card ι) {u v : ι} :
    K.IsCombinatorialRod u v ↔ K.InNonfacialTriangle u v := by
  rw [isCombinatorialRod_iff]
  refine ⟨fun ⟨_, hdisj⟩ ↦ ?_, fun hnf ↦ ?_⟩
  · rcases hdisj with hnf | hch | ⟨hbe, _⟩ | ⟨_, hle⟩
    · exact hnf
    · exact (h.not_isBoundaryVertex u (isBoundaryChord_iff.mp hch).2.1).elim
    · exact (h.not_isBoundaryEdge u v hbe).elim
    · omega
  · obtain ⟨w, hw⟩ := inNonfacialTriangle_iff.mp hnf
    exact ⟨(isNonfacialTriangle_iff.mp hw).2.2.2.1, Or.inl hnf⟩

/-- On a closed surface triangulation with $\chi(K) \le 1$, an edge is a combinatorial rod iff it
lies in a nonfacial triangle. -/
theorem IsClosedSurfaceTriangulation.isCombinatorialRod_iff_of_eulerChar_le_one
    (h : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar ≤ 1) {u v : ι} :
    K.IsCombinatorialRod u v ↔ K.InNonfacialTriangle u v :=
  h.isCombinatorialRod_iff_inNonfacialTriangle
    (le_trans (by omega) (h.six_le_natCard_of_eulerChar_le_one hchi))

/-- On a projective plane triangulation, combinatorial rods are edges in nonfacial triangles. -/
theorem IsProjectivePlaneTriangulation.isCombinatorialRod_iff_inNonfacialTriangle
    (h : K.IsProjectivePlaneTriangulation) {u v : ι} :
    K.IsCombinatorialRod u v ↔ K.InNonfacialTriangle u v := by
  obtain ⟨hc, -, hχ⟩ := isProjectivePlaneTriangulation_iff.mp h
  exact hc.isCombinatorialRod_iff_of_eulerChar_le_one (by omega)

/-- On a torus triangulation, combinatorial rods are edges in nonfacial triangles. -/
theorem IsTorusTriangulation.isCombinatorialRod_iff_inNonfacialTriangle
    (h : K.IsTorusTriangulation) {u v : ι} :
    K.IsCombinatorialRod u v ↔ K.InNonfacialTriangle u v := by
  obtain ⟨hc, -, hχ⟩ := isTorusTriangulation_iff.mp h
  exact hc.isCombinatorialRod_iff_of_eulerChar_le_one (by omega)

/-- On a once-punctured surface triangulation, an edge is a combinatorial rod iff it lies in a
nonfacial triangle, is a boundary chord, or is a boundary edge of a boundary $3$-cycle. -/
theorem IsOncePuncturedSurfaceTriangulation.isCombinatorialRod_iff
    (h : K.IsOncePuncturedSurfaceTriangulation) {u v : ι} :
    K.IsCombinatorialRod u v ↔ K.oneSkeleton.Adj u v ∧
      (K.InNonfacialTriangle u v ∨ K.IsBoundaryChord u v ∨
        (K.IsBoundaryEdge u v ∧ K.IsBoundaryThreeCycle)) := by
  rw [AbstractSimplicialComplex.isCombinatorialRod_iff]
  refine and_congr_right fun _ ↦ ⟨fun hdisj ↦ ?_, fun hdisj ↦ ?_⟩
  · rcases hdisj with h1 | h2 | h3 | ⟨hclosed, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · exact (h.not_isClosedSurfaceTriangulation hclosed).elim
  · rcases hdisj with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))

/-! ### 4. Degree-$3$ cables, irreducibility degree bound, pylonic uniqueness, and handshaking -/

/-- In a closed surface triangulation on at least five vertices, every edge incident to a
degree-$3$ vertex is a combinatorial cable. -/
theorem IsClosedSurfaceTriangulation.isCombinatorialCable_of_degree_three
    (h : K.IsClosedSurfaceTriangulation) (hcard : 5 ≤ Nat.card ι) {v u : ι}
    (hdeg : ({w : ι | K.oneSkeleton.Adj v w}).ncard = 3) (hvu : K.oneSkeleton.Adj v u) :
    K.IsCombinatorialCable v u := by
  classical
  refine isCombinatorialCable_iff.mpr ⟨hvu, fun hrod ↦ ?_⟩
  obtain ⟨w, hnf⟩ := inNonfacialTriangle_iff.mp
    ((h.isCombinatorialRod_iff_inNonfacialTriangle hcard).mp hrod)
  obtain ⟨-, huw, -, -, -, hvw, hnotmem⟩ := isNonfacialTriangle_iff_not_mem.mp hnf
  have hcyc := isInteriorVertex_iff.mp (h.isInteriorVertex v)
  have hverts : (K.vertexLink v).vertices = {x : ι | K.oneSkeleton.Adj v x} :=
    Set.ext fun x ↦ mem_vertices_vertexLink_iff
  have hu_v : u ∈ (K.vertexLink v).vertices := mem_vertices_vertexLink_iff.mpr hvu
  have hsub : {x : ι | (K.vertexLink v).oneSkeleton.Adj u x} ⊆ (K.vertexLink v).vertices \ {u} :=
    fun x hx ↦ ⟨PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hx,
      fun hxu ↦ (K.vertexLink v).oneSkeleton.loopless.irrefl u (hxu ▸ hx)⟩
  have hfin_diff : ((K.vertexLink v).vertices \ {u}).Finite :=
    (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hcyc).1.sdiff
  have hcard_diff : ((K.vertexLink v).vertices \ {u}).ncard = 2 := by
    have hnc : ((K.vertexLink v).vertices \ {u}).ncard + 1 = 3 := by
      rw [← Set.ncard_insert_of_notMem (a := u) (by simp) hfin_diff,
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hu_v, hverts, hdeg]
    omega
  have hcard_nb := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hcyc).2.2.2.2 u hu_v
  have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) hfin_diff
  have hadj_lk : (K.vertexLink v).oneSkeleton.Adj u w := by
    have hm : w ∈ (K.vertexLink v).vertices \ {u} :=
      ⟨mem_vertices_vertexLink_iff.mpr hvw, fun hwu ↦ huw hwu.symm⟩
    rwa [← heq] at hm
  exact hnotmem (oneSkeleton_vertexLink_adj_iff.mp hadj_lk).2.2.2

/-- Every vertex in a combinatorially irreducible closed surface triangulation on at least five
vertices has degree at least $4$. -/
theorem IsClosedSurfaceTriangulation.four_le_degree_of_irreducible
    (h : K.IsClosedSurfaceTriangulation) (hcard : 5 ≤ Nat.card ι)
    (hirr : K.IsCombinatoriallyIrreducible) (v : ι) :
    4 ≤ ({w : ι | K.oneSkeleton.Adj v w}).ncard := by
  have hge3 : 3 ≤ ({w : ι | K.oneSkeleton.Adj v w}).ncard := by
    rw [← show (K.vertexLink v).vertices = {w : ι | K.oneSkeleton.Adj v w} from
      Set.ext fun _ ↦ mem_vertices_vertexLink_iff]
    exact (isInteriorVertex_iff.mp (h.isInteriorVertex v)).three_le_ncard_vertices
  by_contra hlt; have hdeg3 : ({w : ι | K.oneSkeleton.Adj v w}).ncard = 3 := by omega
  obtain ⟨u, hvu⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    ({w : ι | K.oneSkeleton.Adj v w}).ncard ≠ 0)
  exact isCombinatoriallyIrreducible_iff.mp hirr v u
    (h.isCombinatorialCable_of_degree_three hcard hdeg3 hvu)

/-- If a complex has two distinct combinatorial cables, then its pylonic vertex is unique. -/
theorem IsPylonicVertex.unique_of_two_cables {p₁ p₂ u₁ v₁ u₂ v₂ : ι}
    (hp₁ : K.IsPylonicVertex p₁) (hp₂ : K.IsPylonicVertex p₂)
    (hc₁ : K.IsCombinatorialCable u₁ v₁) (hc₂ : K.IsCombinatorialCable u₂ v₂)
    (hdiff : ¬ (u₁ = u₂ ∧ v₁ = v₂) ∧ ¬ (u₁ = v₂ ∧ v₁ = u₂)) : p₁ = p₂ := by
  have h11 := (isPylonicVertex_iff.mp hp₁).2 u₁ v₁ hc₁
  have h12 := (isPylonicVertex_iff.mp hp₁).2 u₂ v₂ hc₂
  have h21 := (isPylonicVertex_iff.mp hp₂).2 u₁ v₁ hc₁
  have h22 := (isPylonicVertex_iff.mp hp₂).2 u₂ v₂ hc₂
  clear hp₁ hp₂ hc₁ hc₂; by_contra hne
  rcases h11 with rfl | rfl <;> rcases h12 with h1 | h1 <;>
    rcases h21 with h2 | h2 <;> rcases h22 with h3 | h3 <;> subst_vars <;> tauto

/-- A complex with disjoint combinatorial cables is not pylonic. -/
theorem HasDisjointCables.not_isPylonicTriangulation (h : K.HasDisjointCables) :
    ¬ K.IsPylonicTriangulation := by
  rintro ⟨p, hp⟩
  obtain ⟨u₁, v₁, u₂, v₂, hc₁, hc₂, h1, h2, h3, h4⟩ := hasDisjointCables_iff.mp h
  rcases (isPylonicVertex_iff.mp hp).2 u₁ v₁ hc₁ with rfl | rfl <;>
    rcases (isPylonicVertex_iff.mp hp).2 u₂ v₂ hc₂ with rfl | rfl <;>
    [exact h1 rfl; exact h2 rfl; exact h3 rfl; exact h4 rfl]

/-- A complex with disjoint combinatorial cables is not combinatorially irreducible. -/
theorem HasDisjointCables.not_isCombinatoriallyIrreducible (h : K.HasDisjointCables) :
    ¬ K.IsCombinatoriallyIrreducible := by
  obtain ⟨u₁, v₁, _, _, hc₁, _⟩ := hasDisjointCables_iff.mp h
  exact fun hirr ↦ isCombinatoriallyIrreducible_iff.mp hirr u₁ v₁ hc₁

/-- Vertex-degree handshaking identity: $\sum_{v} \deg(v) = 2 f_1(K)$. -/
theorem sum_ncard_oneSkeleton_neighbors_eq_two_mul_faceCount_one [Fintype ι]
    (K : AbstractSimplicialComplex ι) :
    ∑ v : ι, ({w : ι | K.oneSkeleton.Adj v w}).ncard = 2 * K.faceCount 1 := by
  classical
  have hdeg : ∀ v : ι, ({w : ι | K.oneSkeleton.Adj v w}).ncard = K.oneSkeleton.degree v := fun v ↦
    by rw [show {w : ι | K.oneSkeleton.Adj v w} = ↑(K.oneSkeleton.neighborFinset v) by ext; simp,
      Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree]
  have hedge : K.oneSkeleton.edgeFinset.card = K.faceCount 1 := by
    let KEdges : Finset (Finset ι) := Finset.univ.filter fun e ↦ e ∈ K ∧ e.card = 2
    let symToFin : Sym2 ι → Finset ι :=
      Sym2.lift ⟨fun u v ↦ ({u, v} : Finset ι), fun _ _ ↦ Finset.pair_comm _ _⟩
    have hcard : K.oneSkeleton.edgeFinset.card = KEdges.card :=
      Finset.card_bij (fun p _ ↦ symToFin p)
        (fun p hp ↦ by induction p using Sym2.ind with | _ u v =>
          obtain ⟨huv, hmem⟩ := oneSkeleton_adj.mp (SimpleGraph.mem_edgeFinset.mp hp)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem, Finset.card_pair huv⟩)
        (fun p₁ _ p₂ _ heq ↦ by
          induction p₁ using Sym2.ind with | _ u₁ v₁ =>
          induction p₂ using Sym2.ind with | _ u₂ v₂ =>
            simp only [symToFin, Sym2.lift_mk, pair_eq_pair_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        (fun e he ↦ by
          obtain ⟨-, hmem, hc⟩ := Finset.mem_filter.mp he
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc
          exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (oneSkeleton_adj.mpr ⟨huv, hmem⟩), rfl⟩)
    rw [hcard, faceCount_def, PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
    congr 1; ext e; simp [KEdges]
  simp_rw [hdeg]; rw [K.oneSkeleton.sum_degrees_eq_twice_card_edges, hedge]

/-- Degree handshaking identity for closed surface triangulations:
$\sum_{v} \deg(v) = 6 |V(K)| - 6 \chi(K)$. -/
theorem IsClosedSurfaceTriangulation.sum_degree_eq [Fintype ι]
    (h : K.IsClosedSurfaceTriangulation) :
    (∑ v : ι, (({w : ι | K.oneSkeleton.Adj v w}).ncard : ℤ)) =
      6 * (Nat.card ι : ℤ) - 6 * K.eulerChar := by
  have hsum := sum_ncard_oneSkeleton_neighbors_eq_two_mul_faceCount_one K
  have hf1 := h.faceCount_one_eq; rw [faceCount_zero_eq_natCard K] at hf1
  have hcast : (∑ v : ι, (({w : ι | K.oneSkeleton.Adj v w}).ncard : ℤ)) =
      2 * (K.faceCount 1 : ℤ) := by exact_mod_cast hsum
  omega

/-- Every closed surface triangulation with $\chi(K) \ge 1$ has a vertex of degree at most $5$. -/
theorem IsClosedSurfaceTriangulation.exists_degree_le_five
    (h : K.IsClosedSurfaceTriangulation) (hchi : 1 ≤ K.eulerChar) :
    ∃ v : ι, ({w : ι | K.oneSkeleton.Adj v w}).ncard ≤ 5 := by
  have _ : Finite ι := h.isSurfaceTriangulation.finite; let _ := Fintype.ofFinite ι
  by_contra hall; push Not at hall
  have hge : (∑ _v : ι, (6 : ℤ)) ≤ ∑ v : ι, (({w : ι | K.oneSkeleton.Adj v w}).ncard : ℤ) :=
    Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hall v
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    h.sum_degree_eq] at hge; omega

/-- Positive and negative witnesses for `IsNonfacialTriangle` on `Fin 3`. -/
theorem exists_isNonfacialTriangle_and_not_fin_three :
    (∃ K : AbstractSimplicialComplex (Fin 3), K.IsNonfacialTriangle 0 1 2) ∧
      (∃ K : AbstractSimplicialComplex (Fin 3), ¬ K.IsNonfacialTriangle 0 1 2) := by
  refine ⟨⟨standardSuccSimplexBoundary 1, isNonfacialTriangle_iff_not_mem.mpr ⟨by decide, by decide,
    by decide, oneSkeleton_adj.mpr ⟨by decide, mem_standardSuccSimplexBoundary_iff.mpr (by decide)⟩,
    oneSkeleton_adj.mpr ⟨by decide, mem_standardSuccSimplexBoundary_iff.mpr (by decide)⟩,
    oneSkeleton_adj.mpr ⟨by decide, mem_standardSuccSimplexBoundary_iff.mpr (by decide)⟩, ?_⟩⟩,
    ⟨⊤, fun h ↦ (isNonfacialTriangle_iff_not_mem.mp h).2.2.2.2.2.2
      (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _))⟩⟩
  change ¬ ({0, 1, 2} : Finset (Fin 3)) ∈ standardSuccSimplexBoundary 1
  rw [mem_standardSuccSimplexBoundary_iff]; decide

end CableDefs
end AbstractSimplicialComplex
