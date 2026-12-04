module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sort
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Euclidean Open-Simplex Realizations of Simplicial Complexes and Hypergraphs

This module develops Euclidean geometric realizations of set families (`Set (Finset V)`),
simplicial precomplexes (`PreAbstractSimplicialComplex V`), and abstract simplicial complexes
(`AbstractSimplicialComplex V`) inside `EuclideanSpace ℝ V`, together with hypergraph bridges to
`Hypergraph V` and `TauCeti.UniformHypergraph (n + 1) V`.

## Main declarations

- `PreAbstractSimplicialComplex.toHypergraph`, `PreAbstractSimplicialComplex.uniformHypergraph`:
  embeddings of simplicial precomplexes into `Hypergraph V` and (for finite `V`) uniform slices
  `TauCeti.UniformHypergraph (n + 1) V`.
- `PreAbstractSimplicialComplex.stdVertex`,
  `PreAbstractSimplicialComplex.affineIndependent_stdVertex`,
  `PreAbstractSimplicialComplex.euclideanOrderIso`: standard Euclidean basis vertices, affine
  independence, and order-preserving linear isometry to `EuclideanSpace ℝ (Fin (Fintype.card V))`.
- `PreAbstractSimplicialComplex.openSimplex`,
  `PreAbstractSimplicialComplex.mem_openSimplex_iff_barycentric`,
  `PreAbstractSimplicialComplex.mem_openSimplex_iff_strict_Ioo`,
  `PreAbstractSimplicialComplex.disjoint_openSimplex_of_ne`,
  `PreAbstractSimplicialComplex.convexHull_eq_biUnion_openSimplex`: open geometric simplices,
  pairwise disjointness, and closed-simplex decompositions.
- `PreAbstractSimplicialComplex.simplexPlane`,
  `PreAbstractSimplicialComplex.finrank_direction_simplexPlane`,
  `PreAbstractSimplicialComplex.preimage_openSimplex_simplexPlane_eq_interior`,
  `PreAbstractSimplicialComplex.isOpen_preimage_openSimplex_simplexPlane`: affine-hull dimension
  and openness of an open simplex in its affine span.
- `PreAbstractSimplicialComplex.hypergraphRealization`,
  `PreAbstractSimplicialComplex.realization`,
  `PreAbstractSimplicialComplex.hypergraphRealization_sdiff`,
  `PreAbstractSimplicialComplex.isCompact_realization`,
  `PreAbstractSimplicialComplex.isClosed_realization`,
  `PreAbstractSimplicialComplex.realizationEquivCoord`,
  `AbstractSimplicialComplex.realizationHomeomorphEuclidean`: Euclidean realizations, compactness
  and closedness over finite vertex sets, and homeomorphisms to coordinate and weak realizations.
-/

@[expose] public section

namespace PreAbstractSimplicialComplex

section HypergraphBridge

variable {V : Type*}

/-- View a pre-abstract simplicial complex `K` on `V` as a Mathlib `Hypergraph V` with vertex set
`Set.univ` and edge set `{e | ∃ σ ∈ K, (σ : Set V) = e}`. -/
def toHypergraph (K : PreAbstractSimplicialComplex V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e | ∃ σ ∈ K, (σ : Set V) = e}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional unfolding of `PreAbstractSimplicialComplex.toHypergraph`. -/
lemma toHypergraph_def (K : PreAbstractSimplicialComplex V) :
    K.toHypergraph =
      { vertexSet := Set.univ
        edgeSet := {e | ∃ σ ∈ K, (σ : Set V) = e}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- The vertex set of `K.toHypergraph` is `Set.univ`. -/
@[simp]
theorem toHypergraph_vertexSet (K : PreAbstractSimplicialComplex V) :
    K.toHypergraph.vertexSet = Set.univ := rfl

/-- The edge set of `K.toHypergraph` consists of the coercions of faces of `K`. -/
theorem toHypergraph_edgeSet (K : PreAbstractSimplicialComplex V) :
    K.toHypergraph.edgeSet = {e | ∃ σ ∈ K, (σ : Set V) = e} := rfl

/-- A coerced finite set is an edge of `K.toHypergraph` iff it is a face of `K`. -/
@[simp, grind =]
theorem coe_mem_toHypergraph_edgeSet {K : PreAbstractSimplicialComplex V} {σ : Finset V} :
    (σ : Set V) ∈ K.toHypergraph.edgeSet ↔ σ ∈ K := by
  rw [toHypergraph_edgeSet]
  exact ⟨fun ⟨τ, hτ, heq⟩ ↦ Finset.coe_injective heq ▸ hτ, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩

/-- `PreAbstractSimplicialComplex.toHypergraph` is injective. -/
theorem toHypergraph_injective : Function.Injective (toHypergraph (V := V)) := by
  intro K M h
  refine SetLike.ext fun σ ↦ ?_
  rw [← coe_mem_toHypergraph_edgeSet, h, coe_mem_toHypergraph_edgeSet]

/-- Two simplicial precomplexes determine the same hypergraph iff they are equal. -/
@[simp]
theorem toHypergraph_inj {K M : PreAbstractSimplicialComplex V} :
    K.toHypergraph = M.toHypergraph ↔ K = M :=
  toHypergraph_injective.eq_iff

/-- Every hyperedge of `K.toHypergraph` is nonempty. -/
theorem nonempty_of_mem_toHypergraph_edgeSet {K : PreAbstractSimplicialComplex V} {e : Set V}
    (he : e ∈ K.toHypergraph.edgeSet) : e.Nonempty := by
  obtain ⟨σ, hσ, rfl⟩ := he
  exact Finset.coe_nonempty.mpr (K.isRelLowerSet_faces hσ).1

/-- The hypergraph associated to `⊥ : PreAbstractSimplicialComplex V` is
`Hypergraph.trivialOn Set.univ`. -/
@[simp]
theorem toHypergraph_bot :
    (⊥ : PreAbstractSimplicialComplex V).toHypergraph = Hypergraph.trivialOn Set.univ := by
  ext x
  · simp
  · simp only [toHypergraph_edgeSet, Set.mem_ofPred_eq, Hypergraph.trivialOn_edgeSet,
      Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun _ hσ _ ↦ hσ

end HypergraphBridge

section UniformSlice

variable {V : Type*}

/-- Over a finite vertex type `V`, the `n`-dimensional face slice of `K` is finite. -/
theorem finite_uniformFaces [Finite V] (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    ({σ ∈ K.faces | σ.card = n + 1} : Set (Finset V)).Finite := by
  have : Fintype V := Fintype.ofFinite V
  exact Set.toFinite _

/-- Over a finite vertex type `V`, the `n`-dimensional uniform slice of a simplicial precomplex `K`
packaged as a `TauCeti.UniformHypergraph (n + 1) V`. -/
noncomputable def uniformHypergraph [Finite V] (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    TauCeti.UniformHypergraph (n + 1) V where
  edges := (finite_uniformFaces K n).toFinset
  edge_card _ he := ((Set.Finite.mem_toFinset _).mp he).2

/-- A finite set is an edge of `K.uniformHypergraph n` iff it is a face of `K` of cardinality
`n + 1`. -/
@[simp, grind =]
theorem mem_uniformHypergraph_edges_iff [Finite V] {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {σ : Finset V} :
    σ ∈ (K.uniformHypergraph n).edges ↔ σ ∈ K ∧ σ.card = n + 1 := by
  change σ ∈ (finite_uniformFaces K n).toFinset ↔ _
  rw [Set.Finite.mem_toFinset]
  rfl

/-- The `(n + 1)`-uniform hypergraph slice of `⊥ : PreAbstractSimplicialComplex V` is empty. -/
@[simp]
theorem uniformHypergraph_bot [Finite V] (n : ℕ) :
    (⊥ : PreAbstractSimplicialComplex V).uniformHypergraph n =
      TauCeti.UniformHypergraph.empty (n + 1) V := by
  ext σ
  simp only [mem_uniformHypergraph_edges_iff, TauCeti.UniformHypergraph.edges_empty,
    Finset.notMem_empty, iff_false, not_and]
  exact fun h _ ↦ h

/-- The `(n + 1)`-uniform hypergraph slice of `⊤ : PreAbstractSimplicialComplex V` is the complete
`(n + 1)`-uniform hypergraph on `V`. -/
@[simp]
theorem uniformHypergraph_top [Fintype V] (n : ℕ) :
    (⊤ : PreAbstractSimplicialComplex V).uniformHypergraph n =
      TauCeti.UniformHypergraph.complete (n + 1) V := by
  ext σ
  simp only [mem_uniformHypergraph_edges_iff, TauCeti.UniformHypergraph.mem_edges_complete]
  refine ⟨fun h ↦ h.2, fun hcard ↦ ⟨?_, hcard⟩⟩
  change σ.Nonempty
  exact Finset.card_pos.mp (hcard ▸ Nat.succ_pos n)

end UniformSlice

end PreAbstractSimplicialComplex

noncomputable section

namespace PreAbstractSimplicialComplex

section StandardVertexAndOpenSimplex

variable {V : Type*} [DecidableEq V]

/-- The standard Euclidean basis vertex corresponding to `v : V` in `EuclideanSpace ℝ V`. -/
def stdVertex (v : V) : EuclideanSpace ℝ V := EuclideanSpace.single v (1 : ℝ)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.stdVertex`. -/
lemma stdVertex_def (v : V) : stdVertex v = EuclideanSpace.single v (1 : ℝ) := rfl

/-- Coordinatewise evaluation of `stdVertex v`. -/
@[simp]
theorem stdVertex_apply (v w : V) : stdVertex v w = if w = v then 1 else 0 := by
  rw [stdVertex_def, PiLp.single_apply]

/-- Distinct vertices map to distinct standard basis vectors. -/
theorem stdVertex_injective : Function.Injective (stdVertex (V := V)) := by
  intro v w h
  have hv : stdVertex v v = stdVertex w v := congrArg (fun x : EuclideanSpace ℝ V ↦ x v) h
  rw [stdVertex_apply, stdVertex_apply] at hv
  by_contra hne
  simp [hne] at hv

/-- Two standard basis vertices are equal iff their vertex indices coincide. -/
@[simp]
theorem stdVertex_inj {v w : V} : stdVertex v = stdVertex w ↔ v = w := stdVertex_injective.eq_iff

/-- Coordinate evaluation of a finite linear combination of standard basis vertices. -/
theorem sum_smul_stdVertex_apply (σ : Finset V) (t : V → ℝ) (w : V) :
    (∑ v ∈ σ, t v • stdVertex v) w = if w ∈ σ then t w else 0 := by
  have hcoe : (∑ v ∈ σ, t v • stdVertex v) w = ∑ v ∈ σ, (t v • stdVertex v) w := by
    change (WithLp.ofLp (∑ v ∈ σ, t v • stdVertex v)) w = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hcoe]
  simp_rw [PiLp.smul_apply, smul_eq_mul, stdVertex_apply, mul_ite, mul_one, mul_zero]
  by_cases hw : w ∈ σ
  · rw [Finset.sum_eq_single w]
    · simp [hw]
    · exact fun v _ hvw ↦ by simp [hvw.symm]
    · exact fun hnot ↦ (hnot hw).elim
  · exact (Finset.sum_eq_zero fun v hv ↦ by simp [show w ≠ v from fun h ↦ hw (h ▸ hv)]).trans
      (by simp [hw])

/-- The standard unit basis vertices in `EuclideanSpace ℝ V` are affinely independent over `ℝ`. -/
theorem affineIndependent_stdVertex : AffineIndependent ℝ (stdVertex (V := V)) := by
  change AffineIndependent ℝ (fun v : V ↦ PiLp.single 2 v (1 : ℝ))
  exact (PiLp.linearIndependent_single_one 2 (𝕜 := ℝ) (ι := V)).affineIndependent

/-- The open simplex spanned by a finite vertex subset `σ : Finset V` in `EuclideanSpace ℝ V`,
consisting of all strictly positive barycentric combinations of the vertices in `σ`. -/
def openSimplex (σ : Finset V) : Set (EuclideanSpace ℝ V) :=
  {x | ∃ t : V → ℝ, (∀ v ∈ σ, 0 < t v) ∧ ∑ v ∈ σ, t v = 1 ∧ x = ∑ v ∈ σ, t v • stdVertex v}

/-- Definitional unfolding of `PreAbstractSimplicialComplex.openSimplex`. -/
lemma openSimplex_def (σ : Finset V) :
    openSimplex σ = {x | ∃ t : V → ℝ,
      (∀ v ∈ σ, 0 < t v) ∧ ∑ v ∈ σ, t v = 1 ∧ x = ∑ v ∈ σ, t v • stdVertex v} := rfl

/-- The open simplex on the empty vertex set is empty. -/
@[simp]
theorem openSimplex_empty : openSimplex (∅ : Finset V) = ∅ := by
  ext x; simp only [openSimplex, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, hsum, _⟩; simp at hsum

/-- The open simplex on a singleton `{v}` consists solely of `stdVertex v`. -/
@[simp]
theorem openSimplex_singleton (v : V) : openSimplex ({v} : Finset V) = {stdVertex v} := by
  ext x; simp only [openSimplex, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨t, _, htsum, hx⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨fun _ ↦ 1, fun _ _ ↦ zero_lt_one, by simp⟩⟩
  simp only [Finset.sum_singleton] at htsum hx; rwa [htsum, one_smul] at hx

/-- When `σ` has at least two vertices, all positive barycentric weights in `openSimplex σ` are
strictly less than `1`. -/
theorem mem_openSimplex_iff_strict_Ioo {σ : Finset V} (hcard : 2 ≤ σ.card)
    {x : EuclideanSpace ℝ V} :
    x ∈ openSimplex σ ↔
      ∃ t : V → ℝ, (∀ v ∈ σ, 0 < t v ∧ t v < 1) ∧
        ∑ v ∈ σ, t v = 1 ∧ x = ∑ v ∈ σ, t v • stdVertex v := by
  constructor
  · rintro ⟨t, htpos, htsum, rfl⟩
    refine ⟨t, fun v hv ↦ ⟨htpos v hv, ?_⟩, htsum, rfl⟩
    obtain ⟨w, hw⟩ := show (σ.erase v).Nonempty by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv]; omega
    obtain ⟨hwne, hwσ⟩ := Finset.mem_erase.mp hw
    have hsub : {v, w} ⊆ σ := fun u hu ↦
      (Finset.mem_insert.mp hu).elim (fun h ↦ h ▸ hv) (fun h ↦ Finset.mem_singleton.mp h ▸ hwσ)
    have hle : t v + t w ≤ ∑ u ∈ σ, t u := by
      rw [← Finset.sum_pair hwne.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ ↦ (htpos u hu).le
    linarith [htpos w hwσ]
  · exact fun ⟨t, ht, htsum, hx⟩ ↦ ⟨t, fun v hv ↦ (ht v hv).1, htsum, hx⟩

/-- The centroid of a nonempty finite vertex set `σ` belongs to `openSimplex σ`. -/
theorem centroid_mem_openSimplex {σ : Finset V} (hσ : σ.Nonempty) :
    (∑ v ∈ σ, (σ.card : ℝ)⁻¹ • stdVertex v) ∈ openSimplex σ := by
  have hcpos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr hσ.card_pos
  exact ⟨fun _ ↦ (σ.card : ℝ)⁻¹, fun _ _ ↦ inv_pos.mpr hcpos,
    by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcpos.ne'], rfl⟩

/-- An open simplex `openSimplex σ` is nonempty iff `σ` is nonempty. -/
@[simp]
theorem nonempty_openSimplex_iff {σ : Finset V} : (openSimplex σ).Nonempty ↔ σ.Nonempty :=
  ⟨fun ⟨_, hx⟩ ↦ by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, openSimplex_empty] at hx; exact hx, fun hσ ↦ ⟨_, centroid_mem_openSimplex hσ⟩⟩

/-- Every point of `openSimplex σ` has support equal to `(σ : Set V)`. -/
theorem support_eq_of_mem_openSimplex {σ : Finset V} {x : EuclideanSpace ℝ V}
    (hx : x ∈ openSimplex σ) : Function.support x = (σ : Set V) := by
  obtain ⟨t, htpos, _, rfl⟩ := hx; ext v
  simp only [Function.mem_support, sum_smul_stdVertex_apply, Finset.mem_coe]
  split_ifs with hv
  · exact iff_of_true (htpos v hv).ne' hv
  · exact iff_of_false (not_not.mpr rfl) hv

/-- Distinct finite vertex sets determine disjoint open simplices. -/
theorem disjoint_openSimplex_of_ne {σ τ : Finset V} (h : σ ≠ τ) :
    Disjoint (openSimplex σ) (openSimplex τ) := by
  rw [Set.disjoint_left]; intro x hxσ hxτ
  exact h <| Finset.coe_injective
    ((support_eq_of_mem_openSimplex hxσ).symm.trans (support_eq_of_mem_openSimplex hxτ))

/-- Two open simplices are equal iff their vertex sets are equal. -/
@[simp]
theorem openSimplex_inj {σ τ : Finset V} (hσ : σ.Nonempty) :
    openSimplex σ = openSimplex τ ↔ σ = τ := by
  refine ⟨fun h ↦ ?_, congrArg openSimplex⟩; by_contra hne
  obtain ⟨x, hx⟩ := nonempty_openSimplex_iff.mpr hσ
  exact (Set.disjoint_left.mp (disjoint_openSimplex_of_ne hne) hx (h ▸ hx)).elim

/-- Every open simplex is contained in the convex hull of its standard basis vertices. -/
theorem openSimplex_subset_convexHull (σ : Finset V) :
    openSimplex σ ⊆ convexHull ℝ (stdVertex '' (σ : Set V)) := by
  rintro x ⟨t, htpos, htsum, rfl⟩
  exact (convex_convexHull ℝ (stdVertex '' (σ : Set V))).sum_mem
    (fun v hv ↦ (htpos v hv).le) htsum
    (fun v hv ↦ subset_convexHull ℝ _ (Set.mem_image_of_mem stdVertex hv))

/-- A closed simplex `convexHull ℝ (stdVertex '' (σ : Set V))` decomposes as the union of the open
simplices on all nonempty subsets `τ ⊆ σ`. -/
theorem convexHull_eq_biUnion_openSimplex (σ : Finset V) :
    convexHull ℝ (stdVertex '' (σ : Set V)) =
      ⋃ τ ∈ {τ : Finset V | τ.Nonempty ∧ τ ⊆ σ}, openSimplex τ := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rw [← Finset.coe_image, Finset.mem_convexHull'] at hx
    obtain ⟨w, hw0, hw1, hwx⟩ := hx
    let t : V → ℝ := fun v ↦ w (stdVertex v)
    have ht0 : ∀ v ∈ σ, 0 ≤ t v := fun v hv ↦
      hw0 (stdVertex v) (Finset.mem_image_of_mem stdVertex hv)
    have htsum : ∑ v ∈ σ, t v = 1 := by
      simpa only [t, Finset.sum_image stdVertex_injective.injOn] using hw1
    have htx : ∑ v ∈ σ, t v • stdVertex v = x := by
      simpa only [t, Finset.sum_image stdVertex_injective.injOn] using hwx
    let τ : Finset V := σ.filter (fun v ↦ 0 < t v)
    have hτσ : τ ⊆ σ := Finset.filter_subset _ _
    have hτsum : ∑ v ∈ τ, t v = 1 := by
      have hsum_eq : ∑ v ∈ τ, t v = ∑ v ∈ σ, t v := Finset.sum_subset hτσ fun v hv hnot ↦
        le_antisymm (not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hv, hlt⟩)) (ht0 v hv)
      rw [hsum_eq, htsum]
    have hτne : τ.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hτsum
      exact zero_ne_one hτsum
    have hτx : x = ∑ v ∈ τ, t v • stdVertex v := by
      have hsum_eq : ∑ v ∈ τ, t v • stdVertex v = ∑ v ∈ σ, t v • stdVertex v := by
        refine Finset.sum_subset hτσ fun v hv hnot ↦ ?_
        have hle := not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hv, hlt⟩)
        rw [le_antisymm hle (ht0 v hv), zero_smul]
      rw [hsum_eq, htx]
    exact Set.mem_biUnion ⟨hτne, hτσ⟩ ⟨t, fun _ hv ↦ (Finset.mem_filter.mp hv).2, hτsum, hτx⟩
  · exact Set.iUnion₂_subset fun τ hτ ↦
      (openSimplex_subset_convexHull τ).trans (convexHull_mono (Set.image_mono hτ.2))

end StandardVertexAndOpenSimplex

section FiniteEuclidean

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Barycentric-coordinate and support characterization of membership in `openSimplex σ`. -/
theorem mem_openSimplex_iff_barycentric {σ : Finset V} {x : EuclideanSpace ℝ V} :
    x ∈ openSimplex σ ↔
      (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ Function.support x = (σ : Set V) := by
  constructor
  · rintro ⟨t, htpos, htsum, rfl⟩
    refine ⟨fun v ↦ ?_, ?_, support_eq_of_mem_openSimplex ⟨t, htpos, htsum, rfl⟩⟩
    · rw [sum_smul_stdVertex_apply]; split_ifs with hv
      · exact (htpos v hv).le
      · exact le_rfl
    · simp_rw [sum_smul_stdVertex_apply]; rw [Finset.sum_ite_mem, Finset.univ_inter]; exact htsum
  · rintro ⟨hnn, hsum, hsupp⟩
    refine ⟨fun v ↦ x v, fun v hv ↦ (hnn v).lt_of_ne' (Function.mem_support.mp (hsupp ▸ hv)),
      ?_, ?_⟩
    · have hsum_eq : ∑ v ∈ σ, x v = ∑ v ∈ Finset.univ, x v :=
        Finset.sum_subset (Finset.subset_univ σ) fun _ _ hv ↦
          Function.notMem_support.mp (hsupp ▸ hv)
      rw [hsum_eq, hsum]
    · ext w; rw [sum_smul_stdVertex_apply]; split_ifs with hw
      · rfl
      · exact Function.notMem_support.mp (hsupp ▸ hw)

end FiniteEuclidean

section OrderIso

variable {V : Type*} [Fintype V]

/-- Under a linear order on a finite vertex type `V`, `Fintype.orderIsoFinOfCardEq V rfl`
induces a linear isometric equivalence from `EuclideanSpace ℝ V` to
`EuclideanSpace ℝ (Fin (Fintype.card V))`. -/
def euclideanOrderIso [LinearOrder V] :
    EuclideanSpace ℝ V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card V)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.orderIsoFinOfCardEq V rfl).symm.toEquiv

/-- Definitional unfolding of `PreAbstractSimplicialComplex.euclideanOrderIso`. -/
lemma euclideanOrderIso_def [LinearOrder V] : (euclideanOrderIso (V := V)) =
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.orderIsoFinOfCardEq V rfl).symm.toEquiv := rfl

/-- Coordinatewise forward evaluation of `euclideanOrderIso`. -/
@[simp, grind =]
theorem euclideanOrderIso_apply [LinearOrder V] (x : EuclideanSpace ℝ V)
    (i : Fin (Fintype.card V)) :
    euclideanOrderIso x i = x (Fintype.orderIsoFinOfCardEq V rfl i) := by
  rw [euclideanOrderIso_def, LinearIsometryEquiv.piLpCongrLeft_apply]; rfl

/-- Coordinatewise inverse evaluation of `euclideanOrderIso`. -/
@[simp, grind =]
theorem euclideanOrderIso_symm_apply [LinearOrder V]
    (y : EuclideanSpace ℝ (Fin (Fintype.card V))) (v : V) :
    euclideanOrderIso.symm y v = y ((Fintype.orderIsoFinOfCardEq V rfl).symm v) := by
  rw [euclideanOrderIso_def, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]; rfl

/-- `euclideanOrderIso` sends `stdVertex v` to the corresponding standard vertex in
`EuclideanSpace ℝ (Fin (Fintype.card V))`. -/
@[simp]
theorem euclideanOrderIso_stdVertex [DecidableEq V] [LinearOrder V] (v : V) :
    euclideanOrderIso (stdVertex v) = stdVertex ((Fintype.orderIsoFinOfCardEq V rfl).symm v) := by
  rw [euclideanOrderIso_def, stdVertex_def, stdVertex_def]
  exact EuclideanSpace.piLpCongrLeft_single _ v (1 : ℝ)

/-- Inverse of `euclideanOrderIso` on `stdVertex i`. -/
@[simp]
theorem euclideanOrderIso_symm_stdVertex [DecidableEq V] [LinearOrder V]
    (i : Fin (Fintype.card V)) :
    euclideanOrderIso.symm (stdVertex i) = stdVertex (Fintype.orderIsoFinOfCardEq V rfl i) := by
  rw [euclideanOrderIso_def, LinearIsometryEquiv.piLpCongrLeft_symm, stdVertex_def, stdVertex_def]
  exact EuclideanSpace.piLpCongrLeft_single _ i (1 : ℝ)

end OrderIso

section AffinePlaneBasic

variable {V : Type*} [DecidableEq V]

/-- The affine subspace of `EuclideanSpace ℝ V` spanned by the standard basis vertices of
`σ : Finset V`. -/
def simplexPlane (σ : Finset V) : AffineSubspace ℝ (EuclideanSpace ℝ V) :=
  affineSpan ℝ (stdVertex '' (σ : Set V))

/-- Definitional unfolding of `PreAbstractSimplicialComplex.simplexPlane`. -/
lemma simplexPlane_def (σ : Finset V) :
    simplexPlane σ = affineSpan ℝ (stdVertex '' (σ : Set V)) := rfl

/-- `simplexPlane σ` is nonempty iff `σ` is nonempty. -/
theorem nonempty_simplexPlane_iff {σ : Finset V} : Nonempty (simplexPlane σ) ↔ σ.Nonempty := by
  refine ⟨fun ⟨⟨_, hp⟩⟩ ↦ ?_, fun ⟨v, hv⟩ ↦
    ⟨⟨stdVertex v, subset_affineSpan ℝ _ (Set.mem_image_of_mem stdVertex hv)⟩⟩⟩
  by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
  rw [simplexPlane_def, hempty, Finset.coe_empty, Set.image_empty, AffineSubspace.span_empty] at hp
  exact hp

/-- Every open simplex lies inside its affine hull `simplexPlane σ`. -/
theorem openSimplex_subset_simplexPlane (σ : Finset V) :
    openSimplex σ ⊆ (simplexPlane σ : Set (EuclideanSpace ℝ V)) :=
  (openSimplex_subset_convexHull σ).trans (convexHull_subset_affineSpan _)

/-- When `σ` has `n + 1` vertices, the direction of `simplexPlane σ` has real dimension `n`. -/
theorem finrank_direction_simplexPlane {σ : Finset V} {n : ℕ} (hc : σ.card = n + 1) :
    Module.finrank ℝ (simplexPlane σ).direction = n := by
  classical
  rw [simplexPlane_def, direction_affineSpan, ← Finset.coe_image]
  exact affineIndependent_stdVertex.finrank_vectorSpan_image_finset hc

end AffinePlaneBasic

private lemma vaddConst_symm_basis_coord {ι E P : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace P] [NormedAddTorsor E P]
    (b : AffineBasis ι ℝ P) (i₀ : ι) :
    ∃ b' : AffineBasis ι ℝ E,
      (∀ i, b' i = (AffineIsometryEquiv.vaddConst ℝ (b i₀)).symm (b i)) ∧
      (∀ (i : ι) (q : P),
        b'.coord i ((AffineIsometryEquiv.vaddConst ℝ (b i₀)).symm q) = b.coord i q) := by
  cases nonempty_fintype ι
  let e : E ≃ᵃⁱ[ℝ] P := AffineIsometryEquiv.vaddConst ℝ (b i₀)
  let b' : AffineBasis ι ℝ E :=
    ⟨e.symm.toAffineEquiv ∘ b, (e.symm.toAffineEquiv.affineIndependent_iff).mpr b.ind, by
      rw [Set.range_comp]
      change affineSpan ℝ (e.symm.toAffineEquiv.toAffineMap '' Set.range b) = ⊤
      rw [← AffineSubspace.map_span, b.tot, eq_top_iff]
      exact fun v _ ↦ ⟨e v, AffineSubspace.mem_top ℝ _ (e v), e.symm_apply_apply v⟩⟩
  refine ⟨b', fun _ ↦ rfl, fun i q ↦ ?_⟩
  have hcomb : Finset.univ.affineCombination ℝ b' (fun j ↦ b.coord j q) = e.symm q := by
    have hmap := Finset.univ.map_affineCombination b (fun j ↦ b.coord j q)
      (b.sum_coord_apply_eq_one q) e.symm.toAffineEquiv.toAffineMap
    rw [b.affineCombination_coord_eq_self q] at hmap; exact hmap.symm
  rw [← hcomb, b'.coord_apply_combination_of_mem (Finset.mem_univ i) (b.sum_coord_apply_eq_one q)]

section AffinePlaneOpenness

variable {V : Type*} [Finite V] [DecidableEq V]

/-- Inside `simplexPlane σ` (for nonempty `σ`), the preimage of `openSimplex σ` coincides with
the interior of the preimage of the closed simplex `convexHull ℝ (stdVertex '' (σ : Set V))`. -/
theorem preimage_openSimplex_simplexPlane_eq_interior {σ : Finset V} (hσ : σ.Nonempty) :
    (Subtype.val : simplexPlane σ → EuclideanSpace ℝ V) ⁻¹' openSimplex σ =
      interior ((Subtype.val : simplexPlane σ → EuclideanSpace ℝ V) ⁻¹'
        convexHull ℝ (stdVertex '' (σ : Set V))) := by
  cases nonempty_fintype V
  have : Nonempty (simplexPlane σ) := nonempty_simplexPlane_iff.mpr hσ
  let p : σ → simplexPlane σ := fun v ↦
    ⟨stdVertex v.1, subset_affineSpan ℝ _ (Set.mem_image_of_mem stdVertex v.2)⟩
  have hp_ind : AffineIndependent ℝ p := by
    have hp_comp : (simplexPlane σ).subtype ∘ p = stdVertex ∘ Subtype.val := rfl
    refine AffineIndependent.of_comp (simplexPlane σ).subtype ?_
    rw [hp_comp]; exact affineIndependent_stdVertex.comp_embedding (Function.Embedding.subtype _)
  have hp_tot : affineSpan ℝ (Set.range p) = ⊤ := by
    have hpre : ((Subtype.val : simplexPlane σ → EuclideanSpace ℝ V) ⁻¹'
        (stdVertex '' (σ : Set V))) = Set.range p := by
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
      exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, Subtype.ext h⟩,
        fun ⟨v, hv, h⟩ ↦ ⟨v, hv, congrArg Subtype.val h⟩⟩
    rw [← hpre]
    have : Nonempty (stdVertex '' (σ : Set V)) :=
      ⟨⟨stdVertex hσ.choose, Set.mem_image_of_mem stdVertex hσ.choose_spec⟩⟩
    change affineSpan ℝ (((↑) : affineSpan ℝ (stdVertex '' (σ : Set V)) → EuclideanSpace ℝ V) ⁻¹'
      (stdVertex '' (σ : Set V))) = ⊤
    exact affineSpan_coe_preimage_eq_top (stdVertex '' (σ : Set V))
  let b : AffineBasis σ ℝ (simplexPlane σ) := ⟨p, hp_ind, hp_tot⟩
  obtain ⟨v₀, hv₀⟩ := id hσ
  let e : (simplexPlane σ).direction ≃ᵃⁱ[ℝ] simplexPlane σ :=
    AffineIsometryEquiv.vaddConst ℝ (b ⟨v₀, hv₀⟩)
  obtain ⟨b', hb'_apply, hcoord⟩ := vaddConst_symm_basis_coord b ⟨v₀, hv₀⟩
  have hconvex_pre :
      e ⁻¹' ((Subtype.val : simplexPlane σ → EuclideanSpace ℝ V) ⁻¹'
          convexHull ℝ (stdVertex '' (σ : Set V))) = convexHull ℝ (Set.range b') := by
    let f : (simplexPlane σ).direction →ᵃ[ℝ] EuclideanSpace ℝ V :=
      (simplexPlane σ).subtype.comp e.toAffineEquiv.toAffineMap
    have hf_inj : Function.Injective f := Subtype.coe_injective.comp e.injective
    have hcomp : f ∘ b' = fun i : σ ↦ stdVertex i.1 := funext fun i ↦ by
      dsimp [f]; rw [hb'_apply i, e.apply_symm_apply (b i)]; rfl
    have him : f '' convexHull ℝ (Set.range b') = convexHull ℝ (stdVertex '' (σ : Set V)) := by
      rw [f.image_convexHull, ← Set.range_comp, hcomp]; congr 1; ext x
      simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists, exists_prop]
    ext v; change f v ∈ convexHull ℝ (stdVertex '' (σ : Set V)) ↔ v ∈ convexHull ℝ (Set.range b')
    rw [← him]; exact ⟨fun ⟨w, hw, hfw⟩ ↦ hf_inj hfw ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
  have hinter :
      e ⁻¹' interior ((Subtype.val : simplexPlane σ → EuclideanSpace ℝ V) ⁻¹'
          convexHull ℝ (stdVertex '' (σ : Set V))) =
        {v : (simplexPlane σ).direction | ∀ i, 0 < b'.coord i v} := by
    have hpre_eq : (e : (simplexPlane σ).direction → simplexPlane σ) ⁻¹'
        interior ((Subtype.val : simplexPlane σ → EuclideanSpace ℝ V) ⁻¹'
          convexHull ℝ (stdVertex '' (σ : Set V))) =
        e.toHomeomorph ⁻¹' interior ((Subtype.val : simplexPlane σ → EuclideanSpace ℝ V) ⁻¹'
          convexHull ℝ (stdVertex '' (σ : Set V))) := rfl
    rw [hpre_eq, e.toHomeomorph.preimage_interior]
    have hpre_eq2 : e.toHomeomorph ⁻¹' ((Subtype.val : simplexPlane σ → EuclideanSpace ℝ V) ⁻¹'
        convexHull ℝ (stdVertex '' (σ : Set V))) = convexHull ℝ (Set.range b') := hconvex_pre
    rw [hpre_eq2, b'.interior_convexHull]
  ext q
  have hmem_int : q ∈ interior ((Subtype.val : simplexPlane σ → EuclideanSpace ℝ V) ⁻¹'
      convexHull ℝ (stdVertex '' (σ : Set V))) ↔ ∀ i, 0 < b.coord i q := by
    have hpre := Set.mem_preimage (f := e)
      (s := interior ((Subtype.val : simplexPlane σ → EuclideanSpace ℝ V) ⁻¹'
        convexHull ℝ (stdVertex '' (σ : Set V)))) (a := e.symm q)
    rw [e.apply_symm_apply q, hinter] at hpre; rw [← hpre]; dsimp only [Set.mem_ofPred_eq]
    exact forall_congr' fun i ↦ by dsimp only [e]; rw [hcoord]
  rw [hmem_int, Set.mem_preimage]
  constructor
  · rintro ⟨t, htpos, htsum, hqx⟩ ⟨v, hv⟩
    have htsum' : (∑ i : σ, t i.1) = 1 := (Finset.sum_coe_sort σ t).trans htsum
    have hcomb : Finset.univ.affineCombination ℝ b (fun i : σ ↦ t i.1) = q := by
      apply Subtype.coe_injective
      have hmap := Finset.univ.map_affineCombination b (fun i : σ ↦ t i.1) htsum'
        (simplexPlane σ).subtype
      rw [AffineSubspace.subtype_apply,
        Finset.univ.affineCombination_eq_linear_combination _ _ htsum'] at hmap
      have hsum_eq : (∑ i : σ, t i.1 • (⇑(simplexPlane σ).subtype ∘ ⇑b) i) =
          ∑ v ∈ σ, t v • stdVertex v := by
        rw [← Finset.sum_coe_sort σ (fun v ↦ t v • stdVertex v)]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      change ((Finset.univ.affineCombination ℝ b fun i : σ ↦ t i.1 : simplexPlane σ) :
        EuclideanSpace ℝ V) = q.1
      rw [hmap, hsum_eq, ← hqx]
    rw [← hcomb, b.coord_apply_combination_of_mem (Finset.mem_univ ⟨v, hv⟩) htsum']
    exact htpos v hv
  · intro hpos
    refine ⟨fun v ↦ if hv : v ∈ σ then b.coord ⟨v, hv⟩ q else 0,
      fun v hv ↦ by simpa [hv] using hpos ⟨v, hv⟩, ?_, ?_⟩
    · rw [← Finset.sum_coe_sort σ (fun v ↦ if hv : v ∈ σ then b.coord ⟨v, hv⟩ q else 0)]
      exact (Finset.sum_congr rfl fun _ _ ↦ by simp).trans (b.sum_coord_apply_eq_one q)
    · have hmap := Finset.univ.map_affineCombination b (fun i : σ ↦ b.coord i q)
        (b.sum_coord_apply_eq_one q) (simplexPlane σ).subtype
      rw [b.affineCombination_coord_eq_self q, AffineSubspace.subtype_apply,
        Finset.univ.affineCombination_eq_linear_combination _ _ (b.sum_coord_apply_eq_one q)]
          at hmap
      have hsum_eq : (∑ v ∈ σ, (if hv : v ∈ σ then b.coord ⟨v, hv⟩ q else 0) • stdVertex v) =
          ∑ i : σ, b.coord i q • (⇑(simplexPlane σ).subtype ∘ ⇑b) i := by
        rw [← Finset.sum_coe_sort σ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hif : (if hv : i.1 ∈ σ then b.coord ⟨i.1, hv⟩ q else 0) = b.coord i q := by
          split_ifs with h
          · rfl
          · exact False.elim (h i.2)
        rw [hif]; rfl
      exact hmap.trans hsum_eq.symm

/-- For every nonempty `σ : Finset V`, the preimage of `openSimplex σ` in `simplexPlane σ` is
open in the subspace topology on `simplexPlane σ`. -/
theorem isOpen_preimage_openSimplex_simplexPlane {σ : Finset V} (hσ : σ.Nonempty) :
    IsOpen ((Subtype.val : simplexPlane σ → EuclideanSpace ℝ V) ⁻¹' openSimplex σ) := by
  rw [preimage_openSimplex_simplexPlane_eq_interior hσ]; exact isOpen_interior

/-- Bundled `AffineSubspace.subtype` version of `isOpen_preimage_openSimplex_simplexPlane`. -/
theorem isOpen_subtype_preimage_openSimplex {σ : Finset V} [Nonempty (simplexPlane σ)] :
    IsOpen ((simplexPlane σ).subtype ⁻¹' openSimplex σ) := by
  rw [AffineSubspace.coe_subtype]
  exact isOpen_preimage_openSimplex_simplexPlane (nonempty_simplexPlane_iff.mp ‹_›)

end AffinePlaneOpenness

section HypergraphRealization

variable {V : Type*} [DecidableEq V]

/-- The Euclidean geometric realization of a hypergraph `H : Set (Finset V)` in
`EuclideanSpace ℝ V`, defined as the disjoint union of the open simplices of its hyperedges. -/
def hypergraphRealization (H : Set (Finset V)) : Set (EuclideanSpace ℝ V) :=
  ⋃ σ ∈ H, openSimplex σ

/-- Definitional unfolding of `PreAbstractSimplicialComplex.hypergraphRealization`. -/
lemma hypergraphRealization_def (H : Set (Finset V)) :
    hypergraphRealization H = ⋃ σ ∈ H, openSimplex σ := rfl

/-- A point lies in `hypergraphRealization H` iff it belongs to `openSimplex σ` for some `σ ∈ H`. -/
@[simp, grind =]
theorem mem_hypergraphRealization_iff {H : Set (Finset V)} {x : EuclideanSpace ℝ V} :
    x ∈ hypergraphRealization H ↔ ∃ σ ∈ H, x ∈ openSimplex σ := by
  rw [hypergraphRealization_def, Set.mem_iUnion₂]; simp only [exists_prop]

/-- The geometric realization of the empty hypergraph is empty. -/
@[simp]
theorem hypergraphRealization_empty : hypergraphRealization (∅ : Set (Finset V)) = ∅ := by
  ext x; simp

/-- Inclusion of hypergraphs induces inclusion of their geometric realizations. -/
theorem hypergraphRealization_mono {H₁ H₂ : Set (Finset V)} (h : H₁ ⊆ H₂) :
    hypergraphRealization H₁ ⊆ hypergraphRealization H₂ := fun _ hx ↦
  let ⟨σ, hσ, hxσ⟩ := mem_hypergraphRealization_iff.mp hx
  mem_hypergraphRealization_iff.mpr ⟨σ, h hσ, hxσ⟩

/-- The geometric realization of a union of hypergraphs is the union of their realizations. -/
@[simp]
theorem hypergraphRealization_union (H₁ H₂ : Set (Finset V)) :
    hypergraphRealization (H₁ ∪ H₂) = hypergraphRealization H₁ ∪ hypergraphRealization H₂ := by
  ext x; simp only [mem_hypergraphRealization_iff, Set.mem_union]
  exact ⟨fun ⟨σ, hσ, hxσ⟩ ↦ hσ.elim (fun h ↦ Or.inl ⟨σ, h, hxσ⟩) (fun h ↦ Or.inr ⟨σ, h, hxσ⟩),
    fun h ↦ h.elim (fun ⟨σ, hσ, hxσ⟩ ↦ ⟨σ, Or.inl hσ, hxσ⟩)
      (fun ⟨σ, hσ, hxσ⟩ ↦ ⟨σ, Or.inr hσ, hxσ⟩)⟩

/-- Because distinct open simplices are disjoint, `hypergraphRealization (H₂ \ H₁)` equals
`hypergraphRealization H₂ \ hypergraphRealization H₁`. -/
theorem hypergraphRealization_sdiff (H₁ H₂ : Set (Finset V)) :
    hypergraphRealization (H₂ \ H₁) = hypergraphRealization H₂ \ hypergraphRealization H₁ := by
  ext x; simp only [Set.mem_sdiff, mem_hypergraphRealization_iff]
  refine ⟨fun ⟨σ, ⟨hσ2, hσ1⟩, hxσ⟩ ↦ ⟨⟨σ, hσ2, hxσ⟩, fun ⟨τ, hτ1, hxτ⟩ ↦ ?_⟩,
    fun ⟨⟨σ, hσ2, hxσ⟩, hnot⟩ ↦ ⟨σ, ⟨hσ2, fun hσ1 ↦ hnot ⟨σ, hσ1, hxσ⟩⟩, hxσ⟩⟩
  have heq : σ = τ := by
    by_contra hne; exact (Set.disjoint_left.mp (disjoint_openSimplex_of_ne hne) hxσ hxτ).elim
  exact hσ1 (heq ▸ hτ1)

/-- Barycentric-coordinate and support characterization of `hypergraphRealization H`. -/
theorem mem_hypergraphRealization_iff_barycentric [Fintype V] {H : Set (Finset V)}
    {x : EuclideanSpace ℝ V} :
    x ∈ hypergraphRealization H ↔
      (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ (Finsupp.equivFunOnFinite.symm x).support ∈ H := by
  rw [mem_hypergraphRealization_iff]
  refine ⟨fun ⟨σ, hσ, hx⟩ ↦ ?_, fun ⟨hnn, hsum, hsupp⟩ ↦
    ⟨(Finsupp.equivFunOnFinite.symm x).support, hsupp,
      mem_openSimplex_iff_barycentric.mpr ⟨hnn, hsum, by simp⟩⟩⟩
  obtain ⟨hnn, hsum, hsupp⟩ := mem_openSimplex_iff_barycentric.mp hx
  have heq : (Finsupp.equivFunOnFinite.symm x).support = σ :=
    Finset.coe_injective (by simpa [Finsupp.coe_equivFunOnFinite_symm] using hsupp)
  exact ⟨hnn, hsum, heq ▸ hσ⟩

end HypergraphRealization

section RealizationBasic

variable {V : Type*} [DecidableEq V]

/-- The Euclidean geometric realization `|K|` of a simplicial precomplex
`K : PreAbstractSimplicialComplex V` inside `EuclideanSpace ℝ V`. -/
def realization (K : PreAbstractSimplicialComplex V) : Set (EuclideanSpace ℝ V) :=
  hypergraphRealization K.faces

/-- Definitional unfolding of `PreAbstractSimplicialComplex.realization`. -/
lemma realization_def (K : PreAbstractSimplicialComplex V) :
    K.realization = hypergraphRealization K.faces := rfl

/-- A point belongs to `K.realization` iff it belongs to `openSimplex σ` for some `σ ∈ K`. -/
@[simp, grind =]
theorem mem_realization_iff {K : PreAbstractSimplicialComplex V} {x : EuclideanSpace ℝ V} :
    x ∈ K.realization ↔ ∃ σ ∈ K, x ∈ openSimplex σ :=
  mem_hypergraphRealization_iff

/-- The geometric realization of `⊥ : PreAbstractSimplicialComplex V` is empty. -/
@[simp]
theorem realization_bot : (⊥ : PreAbstractSimplicialComplex V).realization = ∅ := by
  ext x; simp only [mem_realization_iff, Set.mem_empty_iff_false, iff_false]
  exact fun ⟨_, hσ, _⟩ ↦ hσ

/-- Inclusion of simplicial precomplexes induces inclusion of their realizations. -/
theorem realization_mono {K M : PreAbstractSimplicialComplex V} (hKM : K ≤ M) :
    K.realization ⊆ M.realization := hypergraphRealization_mono hKM

/-- Every simplicial precomplex realization lies inside `|(⊤ : PreAbstractSimplicialComplex V)|`. -/
theorem realization_subset_top (K : PreAbstractSimplicialComplex V) :
    K.realization ⊆ (⊤ : PreAbstractSimplicialComplex V).realization := realization_mono le_top

/-- The realization of `K ⊔ M` is the union of the realizations of `K` and `M`. -/
@[simp]
theorem realization_sup (K M : PreAbstractSimplicialComplex V) :
    (K ⊔ M).realization = K.realization ∪ M.realization := by
  rw [realization_def, realization_def, realization_def, ← hypergraphRealization_union]
  rfl

/-- A simplicial precomplex realization equals the union of the closed convex hulls of its faces. -/
theorem realization_eq_biUnion_convexHull (K : PreAbstractSimplicialComplex V) :
    K.realization =
      ⋃ σ ∈ K.faces, convexHull ℝ (stdVertex '' (σ : Set V)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [realization_def, hypergraphRealization_def]
    exact Set.iUnion₂_mono fun σ _ ↦ openSimplex_subset_convexHull σ
  · refine Set.iUnion₂_subset fun σ hσ ↦ ?_
    rw [convexHull_eq_biUnion_openSimplex]
    exact Set.iUnion₂_subset fun _ ⟨hτne, hτσ⟩ ↦
      Set.subset_biUnion_of_mem ((K.isRelLowerSet_faces hσ).2 hτσ hτne)

end RealizationBasic

section RealizationTopological

variable {V : Type*} [Finite V] [DecidableEq V]

/-- The realization of `⊤ : PreAbstractSimplicialComplex V` equals
`convexHull ℝ (Set.range stdVertex)`. -/
theorem realization_top_eq_convexHull_range :
    (⊤ : PreAbstractSimplicialComplex V).realization =
      convexHull ℝ (Set.range (stdVertex (V := V))) := by
  cases nonempty_fintype V
  rw [← Set.image_univ, ← Finset.coe_univ, convexHull_eq_biUnion_openSimplex]
  ext x
  simp only [mem_realization_iff, Set.mem_iUnion, exists_prop,
    Finset.subset_univ, and_true, Set.mem_ofPred_eq]
  rfl

/-- Over a finite vertex type `V`, the Euclidean realization `K.realization` is compact. -/
theorem isCompact_realization (K : PreAbstractSimplicialComplex V) : IsCompact K.realization := by
  cases nonempty_fintype V; rw [realization_eq_biUnion_convexHull]
  exact (Set.toFinite K.faces).isCompact_biUnion fun σ _ ↦
    (σ.finite_toSet.image stdVertex).isCompact_convexHull ℝ

/-- Over a finite vertex type `V`, `K.realization` is closed in `EuclideanSpace ℝ V`. -/
theorem isClosed_realization (K : PreAbstractSimplicialComplex V) : IsClosed K.realization := by
  cases nonempty_fintype V; exact K.isCompact_realization.isClosed

/-- Over a finite vertex type `V`, `K.realization` is closed inside
`|(⊤ : PreAbstractSimplicialComplex V)|`. -/
theorem isClosed_realization_in_top (K : PreAbstractSimplicialComplex V) :
    IsClosed ((Subtype.val :
      ((⊤ : PreAbstractSimplicialComplex V).realization) → EuclideanSpace ℝ V) ⁻¹'
        K.realization) :=
  K.isClosed_realization.preimage continuous_subtype_val

end RealizationTopological

section RealizationFinite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Barycentric-coordinate characterization of `K.realization`. -/
theorem mem_realization_iff_barycentric {K : PreAbstractSimplicialComplex V}
    {x : EuclideanSpace ℝ V} :
    x ∈ K.realization ↔
      (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ (Finsupp.equivFunOnFinite.symm x).support ∈ K :=
  mem_hypergraphRealization_iff_barycentric

/-- Canonical homeomorphism between `K.realization` in `EuclideanSpace ℝ V` and the barycentric
coordinate subspace of `V → ℝ`. -/
def realizationEquivCoord (K : PreAbstractSimplicialComplex V) :
    K.realization ≃ₜ
      {z : V → ℝ | (∀ v, 0 ≤ z v) ∧ ∑ v, z v = 1 ∧
        (Finsupp.equivFunOnFinite.symm z).support ∈ K} :=
  (EuclideanSpace.equiv V ℝ).toHomeomorph.sets (by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ContinuousLinearEquiv.coe_toHomeomorph,
      PiLp.continuousLinearEquiv_apply, mem_realization_iff_barycentric]; rfl)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.realizationEquivCoord`. -/
lemma realizationEquivCoord_def (K : PreAbstractSimplicialComplex V) :
    K.realizationEquivCoord = (EuclideanSpace.equiv V ℝ).toHomeomorph.sets (by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ContinuousLinearEquiv.coe_toHomeomorph,
        PiLp.continuousLinearEquiv_apply, mem_realization_iff_barycentric]; rfl) := rfl

/-- Forward coordinate evaluation of `PreAbstractSimplicialComplex.realizationEquivCoord`. -/
@[simp]
theorem realizationEquivCoord_apply (K : PreAbstractSimplicialComplex V) (x : K.realization) :
    (K.realizationEquivCoord x : V → ℝ) = x.1 := rfl

/-- Inverse coordinate evaluation of `PreAbstractSimplicialComplex.realizationEquivCoord`. -/
@[simp]
theorem realizationEquivCoord_symm_apply (K : PreAbstractSimplicialComplex V)
    (z : {z : V → ℝ | (∀ v, 0 ≤ z v) ∧ ∑ v, z v = 1 ∧
      (Finsupp.equivFunOnFinite.symm z).support ∈ K}) (v : V) :
    (K.realizationEquivCoord.symm z : EuclideanSpace ℝ V) v = z.1 v := rfl

end RealizationFinite

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

section EuclideanBridge

variable {V : Type*} [Fintype V]

/-- Coordinatewise identification of the range of `K.Realization` in `V → ℝ` with the barycentric
support condition for `K.toPreAbstractSimplicialComplex`. -/
theorem range_realization_coe_eq (K : AbstractSimplicialComplex V) :
    Set.range (fun x : K.Realization ↦ (x.1 : V → ℝ)) =
      {z : V → ℝ | (∀ v, 0 ≤ z v) ∧ ∑ v, z v = 1 ∧
        (Finsupp.equivFunOnFinite.symm z).support ∈ K.toPreAbstractSimplicialComplex} := by
  ext z; simpa [mem_toPreAbstractSimplicialComplex] using
    (AbstractSimplicialComplex.mem_range_realization_coe_iff (K := K) (z := z))

variable [DecidableEq V]

/-- Canonical homeomorphism between `TauCeti`'s weak realization `K.Realization` and the Euclidean
realization `K.toPreAbstractSimplicialComplex.realization` in `EuclideanSpace ℝ V`. -/
def realizationHomeomorphEuclidean (K : AbstractSimplicialComplex V) :
    K.Realization ≃ₜ K.toPreAbstractSimplicialComplex.realization :=
  ((K.realizationHomeomorphRange (Set.toFinite K.faces)).trans
    (Homeomorph.setCongr (range_realization_coe_eq K))).trans
    K.toPreAbstractSimplicialComplex.realizationEquivCoord.symm

/-- Definitional unfolding of `AbstractSimplicialComplex.realizationHomeomorphEuclidean`. -/
lemma realizationHomeomorphEuclidean_def (K : AbstractSimplicialComplex V) :
    K.realizationHomeomorphEuclidean =
      ((K.realizationHomeomorphRange (Set.toFinite K.faces)).trans
        (Homeomorph.setCongr (range_realization_coe_eq K))).trans
        K.toPreAbstractSimplicialComplex.realizationEquivCoord.symm := rfl

/-- Forward coordinate evaluation of `AbstractSimplicialComplex.realizationHomeomorphEuclidean`. -/
@[simp]
theorem realizationHomeomorphEuclidean_apply (K : AbstractSimplicialComplex V)
    (x : K.Realization) (v : V) :
    (K.realizationHomeomorphEuclidean x : EuclideanSpace ℝ V) v = x.1 v := by
  rw [realizationHomeomorphEuclidean_def]
  simp only [Homeomorph.trans_apply, PreAbstractSimplicialComplex.realizationEquivCoord_symm_apply]
  exact congrFun (K.coe_realizationHomeomorphRange_apply (Set.toFinite K.faces) x) v

/-- Inverse coordinate evaluation of `AbstractSimplicialComplex.realizationHomeomorphEuclidean`. -/
@[simp]
theorem realizationHomeomorphEuclidean_symm_apply (K : AbstractSimplicialComplex V)
    (y : K.toPreAbstractSimplicialComplex.realization) (v : V) :
    ((K.realizationHomeomorphEuclidean.symm y).1 : V → ℝ) v = y.1 v := by
  rw [realizationHomeomorphEuclidean_def]
  exact congrFun (K.coe_realizationHomeomorphRange_symm_apply (Set.toFinite K.faces) _) v

end EuclideanBridge

end AbstractSimplicialComplex

end
