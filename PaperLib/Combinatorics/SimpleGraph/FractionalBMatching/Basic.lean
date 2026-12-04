module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card

/-!
# Integral $b$-Matchings and the Fractional $b$-Matching Polytope

Foundational theory for integral $b$-matchings and the fractional $b$-matching polytope on simple
graphs `G : SimpleGraph V`, proved under standard Lean axioms:

- **Integral $b$-matchings** (`PaperLib.SimpleGraph.IsBMatching`): edge subsets `M ⊆ G.edgeSet`
  whose incident edge set `M ∩ G.incidenceSet v` has extended cardinality at most `b v` at every
  vertex `v` (enforcing finiteness of `M ∩ G.incidenceSet v`), with unconditional downward closure,
  unconditional `0`-matching characterization over arbitrary vertex types, monotonicity in
  capacities and ambient graphs, isomorphism invariance along `G ≃g G'`, and `Finset` degree
  characterizations.
- **Incident edge-weight sums** (`PaperLib.SimpleGraph.incidentWeightSum`): linear evaluation of
  incident edge weights `z : G.edgeSet → ℝ`, bundled linear and continuous-linear functionals,
  equivalences with `G.incidenceFinset v` and `G.incMatrix ℝ`, and the handshaking identity.
- **Fractional $b$-matching polytopes** (`PaperLib.SimpleGraph.fractionalBMatchingPolytope`):
  downward closure, nonemptiness (`∀ v, 0 ≤ b v`), collapse to `{0}` at `b = 0`, `{0, 1}`
  indicator bridge, `Convex.IsCompactPolyhedron` (iff `∀ v, 0 ≤ b v`), unconditional
  `Convex.IsPolytope`, extreme-point finiteness, convex-hull generation, active-constraint
  characterization, and linear maximization.
- **Unit-capacity and Euclidean bridges**: unit-capacity (`b = 1`) bridge with
  `SimpleGraph.fractionalMatchingPolytope` (including bipartite extreme-point integrality and
  integer-hull exactness) and `EuclideanSpace ℝ G.edgeSet` bridge via
  `WithLp.equiv 2 (G.edgeSet → ℝ)`. Concrete graph examples live in
  `PaperLib.Combinatorics.SimpleGraph.FractionalBMatching.Examples`.

## Main declarations

- `PaperLib.SimpleGraph.IsBMatching`, `PaperLib.SimpleGraph.isBMatching_iff`,
  `PaperLib.SimpleGraph.isBMatching_iff_finite_ncard`,
  `PaperLib.SimpleGraph.IsBMatching.encard_inter_incidenceSet_le`,
  `PaperLib.SimpleGraph.IsBMatching.finite_inter_incidenceSet`,
  `PaperLib.SimpleGraph.IsBMatching.subset`, `PaperLib.SimpleGraph.isBMatching_zero_iff`,
  `PaperLib.SimpleGraph.IsBMatching.mono_b`, `PaperLib.SimpleGraph.IsBMatching.congr`,
  `PaperLib.SimpleGraph.isBMatching_coe_iff`.
- `PaperLib.SimpleGraph.incidentWeightSum`, `PaperLib.SimpleGraph.incidentWeightLinearMap`,
  `PaperLib.SimpleGraph.incidentWeightCLM`, `PaperLib.SimpleGraph.continuous_incidentWeightSum`,
  `PaperLib.SimpleGraph.incidentWeightSum_eq_sum_incidenceFinset`,
  `PaperLib.SimpleGraph.sum_incidentWeightSum`.
- `PaperLib.SimpleGraph.fractionalBMatchingPolytope`,
  `PaperLib.SimpleGraph.mem_fractionalBMatchingPolytope_iff`,
  `PaperLib.SimpleGraph.fractionalBMatchingPolytope_downward_closed`,
  `PaperLib.SimpleGraph.nonempty_fractionalBMatchingPolytope_iff`,
  `PaperLib.SimpleGraph.fractionalBMatchingPolytope_zero`,
  `PaperLib.SimpleGraph.isCompactPolyhedron_fractionalBMatchingPolytope`,
  `PaperLib.SimpleGraph.isCompactPolyhedron_fractionalBMatchingPolytope_iff`,
  `PaperLib.SimpleGraph.isPolytope_fractionalBMatchingPolytope`,
  `PaperLib.SimpleGraph.finite_extremePoints_fractionalBMatchingPolytope`,
  `PaperLib.SimpleGraph.convexHull_extremePoints_fractionalBMatchingPolytope`,
  `PaperLib.SimpleGraph.mem_extremePoints_fractionalBMatchingPolytope_iff`,
  `PaperLib.SimpleGraph.exists_mem_extremePoints_isMaxOn_linear_fractionalBMatchingPolytope`.
- `PaperLib.SimpleGraph.extendEdgeWeight`, `PaperLib.SimpleGraph.restrictEdgeWeight`,
  `PaperLib.SimpleGraph.mem_fractionalBMatchingPolytope_one_iff_extendEdgeWeight_mem`,
  `PaperLib.SimpleGraph.mem_extremePoints_fractionalBMatchingPolytope_one_iff`,
  `PaperLib.SimpleGraph.IsBipartite.extremePoints_fractionalBMatchingPolytope_one_subset_intPoints`,
  `PaperLib.SimpleGraph.IsBipartite.integerHull_fractionalBMatchingPolytope_one_eq`,
  `PaperLib.SimpleGraph.euclideanFractionalBMatchingPolytope`,
  `PaperLib.SimpleGraph.isCompactPolyhedron_euclideanFractionalBMatchingPolytope_iff`,
  `PaperLib.SimpleGraph.isPolytope_euclideanFractionalBMatchingPolytope`,
  `PaperLib.SimpleGraph.
    exists_mem_extremePoints_isMaxOn_inner_euclideanFractionalBMatchingPolytope`.

## References

- J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*, J. Res. Nat. Bur. Standards
  Sect. B **69B** (1965), 125–130, DOI `10.6028/jres.069b.013`.
- W. R. Pulleyblank, *Fractional matchings and the Edmonds–Gallai theorem*, Discrete Appl. Math.
  **16** (1987), no. 1, 51–58, DOI `10.1016/0166-218x(87)90053-9`.
- J.-M. Bourjolly and W. R. Pulleyblank, *König–Egerváry graphs, 2-bicritical graphs and
  fractional matchings*, Discrete Appl. Math. **24** (1989), 63–82,
  DOI `10.1016/0166-218x(92)90273-d`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  DOI `10.1002/9781118627372`.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003.
- L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009,
  DOI `10.1090/chel/367`.
-/

open Set
open scoped Finset Matrix RealInnerProductSpace

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Integral $b$-matchings -/

section IsBMatchingGeneral
variable {V W : Type*}

/-- An edge subset `M ⊆ G.edgeSet` is a **`b`-matching** in `G` if at every vertex `v : V`, the
set `M ∩ G.incidenceSet v` of selected edges incident to `v` has extended cardinality at most
`b v` (in particular, is finite of size at most `b v`). -/
@[expose] public def IsBMatching (G : SimpleGraph V) (b : V → ℕ) (M : Set (Sym2 V)) : Prop :=
  M ⊆ G.edgeSet ∧ ∀ v, (M ∩ G.incidenceSet v).encard ≤ b v

/-- Membership-and-degree characterization of `PaperLib.SimpleGraph.IsBMatching`. -/
@[grind =] public theorem isBMatching_iff {G : SimpleGraph V} {b : V → ℕ} {M : Set (Sym2 V)} :
    IsBMatching G b M ↔ M ⊆ G.edgeSet ∧ ∀ v, (M ∩ G.incidenceSet v).encard ≤ b v := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsBMatching` via explicit finiteness and `Set.ncard`
of each incident edge set `M ∩ G.incidenceSet v`. -/
public theorem isBMatching_iff_finite_ncard {G : SimpleGraph V} {b : V → ℕ} {M : Set (Sym2 V)} :
    IsBMatching G b M ↔
      M ⊆ G.edgeSet ∧ ∀ v, (M ∩ G.incidenceSet v).Finite ∧ (M ∩ G.incidenceSet v).ncard ≤ b v := by
  rw [isBMatching_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ⟨fun h ↦ ?_, fun ⟨hfin, hle⟩ ↦ ?_⟩
  · refine ⟨Set.finite_of_encard_le_coe h, ?_⟩
    rw [Set.ncard_def]
    exact ENat.toNat_le_of_le_natCast h
  · rw [← hfin.cast_ncard_eq]
    exact Nat.cast_le.mpr hle

/-- Every `b`-matching in `G` is contained in `G.edgeSet`. -/
public theorem IsBMatching.subset_edgeSet {G : SimpleGraph V} {b : V → ℕ} {M : Set (Sym2 V)}
    (hM : IsBMatching G b M) : M ⊆ G.edgeSet := hM.1

/-- At every vertex `v`, a `b`-matching meets `G.incidenceSet v` in extended cardinality at most
`b v`. -/
public theorem IsBMatching.encard_inter_incidenceSet_le {G : SimpleGraph V} {b : V → ℕ}
    {M : Set (Sym2 V)} (hM : IsBMatching G b M) (v : V) :
    (M ∩ G.incidenceSet v).encard ≤ b v := hM.2 v

/-- At every vertex `v`, a `b`-matching meets `G.incidenceSet v` in a finite set of edges. -/
public theorem IsBMatching.finite_inter_incidenceSet {G : SimpleGraph V} {b : V → ℕ}
    {M : Set (Sym2 V)} (hM : IsBMatching G b M) (v : V) :
    (M ∩ G.incidenceSet v).Finite := Set.finite_of_encard_le_coe (hM.2 v)

/-- At every vertex `v`, a `b`-matching meets `G.incidenceSet v` in at most `b v` edges. -/
public theorem IsBMatching.ncard_inter_incidenceSet_le {G : SimpleGraph V} {b : V → ℕ}
    {M : Set (Sym2 V)} (hM : IsBMatching G b M) (v : V) :
    (M ∩ G.incidenceSet v).ncard ≤ b v := by
  rw [Set.ncard_def]
  exact ENat.toNat_le_of_le_natCast (hM.2 v)

/-- The empty edge set is a `b`-matching for every capacity function `b`. -/
public theorem isBMatching_empty (G : SimpleGraph V) (b : V → ℕ) : IsBMatching G b ∅ :=
  ⟨empty_subset _, fun _ ↦ by simp⟩

/-- Unconditional downward closure of `IsBMatching` under edge subsets over arbitrary vertex
types. -/
public theorem IsBMatching.subset {G : SimpleGraph V} {b : V → ℕ} {M' M : Set (Sym2 V)}
    (hM : IsBMatching G b M) (hsub : M' ⊆ M) : IsBMatching G b M' :=
  ⟨hsub.trans hM.1, fun v ↦ (Set.encard_le_encard (inter_subset_inter_left _ hsub)).trans (hM.2 v)⟩

/-- Over any vertex type, a `0`-matching is necessarily empty. -/
public theorem isBMatching_zero_iff {G : SimpleGraph V} {M : Set (Sym2 V)} :
    IsBMatching G 0 M ↔ M = ∅ := by
  refine ⟨fun hM ↦ eq_empty_iff_forall_notMem.mpr fun e heM ↦ ?_,
    fun h ↦ h ▸ isBMatching_empty G 0⟩
  refine Sym2.ind (fun u w (huw : s(u, w) ∈ M) (hadj : s(u, w) ∈ G.edgeSet) ↦ ?_) e heM (hM.1 heM)
  have hmem : s(u, w) ∈ M ∩ G.incidenceSet u := ⟨huw, hadj, Sym2.mem_mk_left u w⟩
  have h0 : (M ∩ G.incidenceSet u).encard = 0 := nonpos_iff_eq_zero.mp (by simpa using hM.2 u)
  exact notMem_empty _ (Set.encard_eq_zero.mp h0 ▸ hmem)

/-- Monotonicity of `IsBMatching` in the vertex capacity bound `b`. -/
public theorem IsBMatching.mono_b {G : SimpleGraph V} {b b' : V → ℕ} {M : Set (Sym2 V)}
    (hM : IsBMatching G b M) (hb : ∀ v, b v ≤ b' v) : IsBMatching G b' M :=
  ⟨hM.1, fun v ↦ (hM.2 v).trans (Nat.cast_le.mpr (hb v))⟩

/-- Every `b`-matching in `G` remains a `b`-matching in any supergraph `G'` with `G ≤ G'`. -/
public theorem IsBMatching.mono_graph {G G' : SimpleGraph V} {b : V → ℕ} {M : Set (Sym2 V)}
    (hM : IsBMatching G b M) (hG : G ≤ G') : IsBMatching G' b M := by
  refine ⟨hM.1.trans (edgeSet_mono hG), fun v ↦ ?_⟩
  have hinter : M ∩ G'.incidenceSet v = M ∩ G.incidenceSet v :=
    Set.ext fun e ↦ ⟨fun ⟨heM, _, hve⟩ ↦ ⟨heM, hM.1 heM, hve⟩,
      fun ⟨heM, heG, hve⟩ ↦ ⟨heM, edgeSet_mono hG heG, hve⟩⟩
  exact hinter ▸ hM.2 v

private lemma image_sym2Map_inter_incidenceSet {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') (M : Set (Sym2 V)) (v : V) :
    Sym2.map f '' M ∩ G'.incidenceSet (f v) = Sym2.map f '' (M ∩ G.incidenceSet v) := by
  ext e'; simp only [mem_inter_iff, mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨e, heM, rfl⟩, heG', hfv⟩
    refine ⟨e, ⟨heM, f.map_mem_edgeSet_iff.mp heG', ?_⟩, rfl⟩
    rcases Sym2.mem_map.mp hfv with ⟨u, hue, hfuv⟩; exact f.injective hfuv ▸ hue
  · rintro ⟨e, ⟨heM, heG, hve⟩, rfl⟩
    exact ⟨⟨e, heM, rfl⟩, f.map_mem_edgeSet_iff.mpr heG, Sym2.mem_map.mpr ⟨v, hve, rfl⟩⟩

/-- Pushing a `b`-matching forward along a graph isomorphism `f : G ≃g G'` yields a `b'`-matching
whenever `b` and `b'` intertwine `f`. -/
public theorem IsBMatching.congr {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    {b : V → ℕ} {b' : W → ℕ} (hb : ∀ v, b v = b' (f v)) {M : Set (Sym2 V)}
    (hM : IsBMatching G b M) : IsBMatching G' b' (Sym2.map f '' M) := by
  refine ⟨fun _ ⟨e, heM, heq⟩ ↦ heq ▸ f.map_mem_edgeSet_iff.mpr (hM.1 heM), fun w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := f.surjective w
  rw [image_sym2Map_inter_incidenceSet f M v,
    (Sym2.map.injective f.injective).encard_image _, ← hb v]
  exact hM.2 v

/-- Graph isomorphisms preserve `IsBMatching` under edge-set pushforward. -/
public theorem Iso.isBMatching_image_iff {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (b : W → ℕ) (M : Set (Sym2 V)) :
    IsBMatching G' b (Sym2.map f '' M) ↔ IsBMatching G (b ∘ f) M := by
  refine ⟨fun hM' ↦ ?_, fun hM ↦ hM.congr f (fun _ ↦ rfl)⟩
  have hmap_id (q : Sym2 V) : Sym2.map f.symm (Sym2.map f q) = q :=
    Sym2.ind (fun x y ↦ by simp) q
  have himg : Sym2.map f.symm '' (Sym2.map f '' M) = M := by ext e; simp [hmap_id]
  simpa [himg] using hM'.congr f.symm (b' := b ∘ f) (fun w ↦ by simp)

end IsBMatchingGeneral

section IsBMatchingFinset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Finset` degree characterization of `IsBMatching` via `G.edgeFinset` and
`G.incidenceFinset v`. -/
public theorem isBMatching_coe_iff (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ)
    (M : Finset (Sym2 V)) :
    IsBMatching G b (M : Set (Sym2 V)) ↔
      M ⊆ G.edgeFinset ∧ ∀ v, #(M ∩ G.incidenceFinset v) ≤ b v := by
  rw [isBMatching_iff, ← G.coe_edgeFinset, Finset.coe_subset]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [← G.coe_incidenceFinset v, ← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- `Finset` degree characterization of `IsBMatching` via vertex-incident edge filtering. -/
public theorem isBMatching_coe_iff_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ)
    (M : Finset (Sym2 V)) :
    IsBMatching G b (M : Set (Sym2 V)) ↔ M ⊆ G.edgeFinset ∧ ∀ v, #{e ∈ M | v ∈ e} ≤ b v := by
  rw [isBMatching_coe_iff G]
  refine and_congr_right fun hsub ↦ forall_congr' fun v ↦ ?_
  have heq : M ∩ G.incidenceFinset v = {e ∈ M | v ∈ e} := by
    ext e; simp only [Finset.mem_inter, mem_incidenceFinset, Finset.mem_filter]
    exact ⟨fun ⟨heM, _, hve⟩ ↦ ⟨heM, hve⟩,
      fun ⟨heM, hve⟩ ↦ ⟨heM, G.mem_edgeFinset.mp (hsub heM), hve⟩⟩
  rw [heq]

end IsBMatchingFinset

/-! ### 2. Ambient/edge-subtype maps and incident edge-weight sums -/

section RestrictEdgeWeight
variable {V : Type*}

/-- Restriction of an ambient pair-weight vector `x : Sym2 V → ℝ` to `G.edgeSet → ℝ`. -/
@[expose] public def restrictEdgeWeight (G : SimpleGraph V) (x : Sym2 V → ℝ) : G.edgeSet → ℝ :=
  fun e ↦ x e.1

/-- Pointwise evaluation of `PaperLib.SimpleGraph.restrictEdgeWeight`. -/
@[simp, grind =] public theorem restrictEdgeWeight_apply (G : SimpleGraph V) (x : Sym2 V → ℝ)
    (e : G.edgeSet) : restrictEdgeWeight G x e = x e.1 := rfl

end RestrictEdgeWeight

section ExtendEdgeWeight
variable {V : Type*}

/-- Zero-extension of an edge-weight vector `z : G.edgeSet → ℝ` to `Sym2 V → ℝ`. -/
@[expose] public def extendEdgeWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : G.edgeSet → ℝ) : Sym2 V → ℝ :=
  fun e ↦ if h : e ∈ G.edgeSet then z ⟨e, h⟩ else 0

/-- Pointwise evaluation of `PaperLib.SimpleGraph.extendEdgeWeight`. -/
public theorem extendEdgeWeight_apply (G : SimpleGraph V) [DecidableRel G.Adj] (z : G.edgeSet → ℝ)
    (e : Sym2 V) : extendEdgeWeight G z e = if h : e ∈ G.edgeSet then z ⟨e, h⟩ else 0 := rfl

/-- Evaluating `G.extendEdgeWeight z` on `e : G.edgeSet` recovers `z e`. -/
@[simp, grind =] public theorem extendEdgeWeight_coe (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : G.edgeSet → ℝ) (e : G.edgeSet) : extendEdgeWeight G z e.1 = z e := by
  simp [extendEdgeWeight_apply, e.2]

/-- Evaluating `G.extendEdgeWeight z` outside `G.edgeSet` gives `0`. -/
public theorem extendEdgeWeight_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : G.edgeSet → ℝ) {e : Sym2 V} (he : e ∉ G.edgeSet) : extendEdgeWeight G z e = 0 := by
  simp [extendEdgeWeight_apply, he]

/-- Restricting `G.extendEdgeWeight z` back to `G.edgeSet` recovers `z`. -/
@[simp] public theorem restrictEdgeWeight_extendEdgeWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : G.edgeSet → ℝ) : restrictEdgeWeight G (extendEdgeWeight G z) = z := by ext e; simp

end ExtendEdgeWeight

section EdgeFinsetIndicator
variable {V : Type*} [DecidableEq V]

/-- Characteristic indicator vector on `G.edgeSet → ℝ` of `M : Finset (Sym2 V)`. -/
@[expose] public def edgeFinsetIndicator (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    G.edgeSet → ℝ :=
  fun e ↦ if e.1 ∈ M then 1 else 0

/-- Pointwise evaluation of `PaperLib.SimpleGraph.edgeFinsetIndicator`. -/
@[simp, grind =] public theorem edgeFinsetIndicator_apply (G : SimpleGraph V) (M : Finset (Sym2 V))
    (e : G.edgeSet) : edgeFinsetIndicator G M e = if e.1 ∈ M then 1 else 0 := rfl

end EdgeFinsetIndicator

section IncidentWeightSum
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum of weights `z e` over all edges `e : G.edgeSet` incident to a vertex `v : V`. -/
@[expose] public def incidentWeightSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : G.edgeSet → ℝ) (v : V) : ℝ :=
  ∑ e : G.edgeSet, if v ∈ e.1 then z e else 0

/-- Pointwise evaluation of `PaperLib.SimpleGraph.incidentWeightSum` at a vertex `v`. -/
public theorem incidentWeightSum_apply (G : SimpleGraph V) [DecidableRel G.Adj] (z : G.edgeSet → ℝ)
    (v : V) : incidentWeightSum G z v = ∑ e : G.edgeSet, if v ∈ e.1 then z e else 0 := rfl

/-- Zero edge weights produce zero incident weight sums at every vertex. -/
@[simp, grind =] public theorem incidentWeightSum_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : incidentWeightSum G 0 v = 0 := by simp [incidentWeightSum_apply]

/-- Additivity of `PaperLib.SimpleGraph.incidentWeightSum` in the edge-weight vector. -/
@[simp, grind =] public theorem incidentWeightSum_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (z₁ z₂ : G.edgeSet → ℝ) (v : V) :
    incidentWeightSum G (z₁ + z₂) v = incidentWeightSum G z₁ v + incidentWeightSum G z₂ v := by
  simp only [incidentWeightSum_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring

/-- Scalar homogeneity of `PaperLib.SimpleGraph.incidentWeightSum` in the edge-weight vector. -/
@[simp, grind =] public theorem incidentWeightSum_smul (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℝ) (z : G.edgeSet → ℝ) (v : V) :
    incidentWeightSum G (c • z) v = c * incidentWeightSum G z v := by
  simp only [incidentWeightSum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring

/-- Negation equivariance of `PaperLib.SimpleGraph.incidentWeightSum`. -/
@[simp, grind =] public theorem incidentWeightSum_neg (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : G.edgeSet → ℝ) (v : V) : incidentWeightSum G (-z) v = -incidentWeightSum G z v := by
  simpa using incidentWeightSum_smul G (-1) z v

/-- Subtraction equivariance of `PaperLib.SimpleGraph.incidentWeightSum`. -/
@[simp, grind =] public theorem incidentWeightSum_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (z₁ z₂ : G.edgeSet → ℝ) (v : V) :
    incidentWeightSum G (z₁ - z₂) v = incidentWeightSum G z₁ v - incidentWeightSum G z₂ v := by
  rw [sub_eq_add_neg, incidentWeightSum_add G, incidentWeightSum_neg G, sub_eq_add_neg]

/-- Finite-sum linearity of `PaperLib.SimpleGraph.incidentWeightSum`. -/
public theorem incidentWeightSum_sum {ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset ι) (f : ι → G.edgeSet → ℝ) (v : V) :
    incidentWeightSum G (∑ i ∈ s, f i) v = ∑ i ∈ s, incidentWeightSum G (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, incidentWeightSum_add G, ih, Finset.sum_insert ha]

/-- Nonnegativity of `PaperLib.SimpleGraph.incidentWeightSum` for nonnegative edge weights. -/
public theorem incidentWeightSum_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : G.edgeSet → ℝ} (hz : ∀ e, 0 ≤ z e) (v : V) : 0 ≤ incidentWeightSum G z v :=
  Finset.sum_nonneg fun e _ ↦ by split_ifs; exacts [hz e, le_rfl]

/-- Monotonicity of `PaperLib.SimpleGraph.incidentWeightSum` under pointwise comparison of edge
weights. -/
public theorem incidentWeightSum_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    {z₁ z₂ : G.edgeSet → ℝ} (hle : ∀ e, z₁ e ≤ z₂ e) (v : V) :
    incidentWeightSum G z₁ v ≤ incidentWeightSum G z₂ v :=
  Finset.sum_le_sum fun e _ ↦ by split_ifs; exacts [hle e, le_rfl]

/-- For nonnegative edge weights `z`, `incidentWeightSum G z v = 0` iff every edge incident to
`v` has weight `0`. -/
public theorem incidentWeightSum_eq_zero_iff_of_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : G.edgeSet → ℝ} (hz : ∀ e, 0 ≤ z e) (v : V) :
    incidentWeightSum G z v = 0 ↔ ∀ e : G.edgeSet, v ∈ e.1 → z e = 0 := by
  rw [incidentWeightSum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ by
    split_ifs; exacts [hz e, le_rfl])]
  exact ⟨fun h e hve ↦ by simpa [hve] using h e (Finset.mem_univ e),
    fun h e _ ↦ by by_cases hve : v ∈ e.1 <;> simp [hve, h e]⟩

/-- Bundled linear functional `(G.edgeSet → ℝ) →ₗ[ℝ] ℝ` evaluating `G.incidentWeightSum · v`. -/
@[expose] public def incidentWeightLinearMap (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.edgeSet → ℝ) →ₗ[ℝ] ℝ where
  toFun z := incidentWeightSum G z v
  map_add' z₁ z₂ := incidentWeightSum_add G z₁ z₂ v
  map_smul' _ _ := by simp

/-- Evaluation of `PaperLib.SimpleGraph.incidentWeightLinearMap`. -/
@[simp, grind =] public theorem incidentWeightLinearMap_apply (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (z : G.edgeSet → ℝ) :
    incidentWeightLinearMap G v z = incidentWeightSum G z v := rfl

/-- Continuity of `z ↦ G.incidentWeightSum z v` on `G.edgeSet → ℝ`. -/
public theorem continuous_incidentWeightSum (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Continuous (fun z : G.edgeSet → ℝ ↦ incidentWeightSum G z v) := by
  let L : StrongDual ℝ (G.edgeSet → ℝ) :=
    ∑ e : G.edgeSet, if v ∈ e.1 then ContinuousLinearMap.proj e else 0
  have hL : (fun z : G.edgeSet → ℝ ↦ incidentWeightSum G z v) = L := by
    ext z; simp only [incidentWeightSum_apply, L, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  exact hL ▸ L.continuous

/-- Bundled continuous linear functional `StrongDual ℝ (G.edgeSet → ℝ)` evaluating
`incidentWeightSum G · v`. -/
@[expose] public def incidentWeightCLM (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    StrongDual ℝ (G.edgeSet → ℝ) where
  toLinearMap := incidentWeightLinearMap G v
  cont := continuous_incidentWeightSum G v

/-- Evaluation of `PaperLib.SimpleGraph.incidentWeightCLM`. -/
@[simp, grind =] public theorem incidentWeightCLM_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (z : G.edgeSet → ℝ) : incidentWeightCLM G v z = incidentWeightSum G z v := rfl

/-- Equivalence between `G.incidentWeightSum z v` and summing `z` over
`(G.incidenceFinset v).attach`. -/
public theorem incidentWeightSum_eq_sum_incidenceFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : G.edgeSet → ℝ) (v : V) :
    incidentWeightSum G z v =
      ∑ e ∈ (G.incidenceFinset v).attach,
        z ⟨e.1, G.incidenceSet_subset v (G.mem_incidenceFinset.mp e.2)⟩ := by
  rw [incidentWeightSum_apply, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun (e : G.edgeSet) (he : e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ e.1)) ↦
      (⟨e.1, G.mem_incidenceFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩⟩ : G.incidenceFinset v))
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ heq ↦
      Subtype.ext (congrArg (Subtype.val : G.incidenceFinset v → Sym2 V) heq))
    (fun ⟨e, he⟩ _ ↦ ⟨⟨e, G.incidenceSet_subset v (G.mem_incidenceFinset.mp he)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_incidenceFinset.mp he).2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Equivalence between `G.incidentWeightSum z v` and summing `G.extendEdgeWeight z` over
`G.incidenceFinset v`. -/
public theorem incidentWeightSum_eq_sum_incidenceFinset_extendEdgeWeight (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : G.edgeSet → ℝ) (v : V) :
    incidentWeightSum G z v = ∑ e ∈ G.incidenceFinset v, extendEdgeWeight G z e := by
  rw [incidentWeightSum_eq_sum_incidenceFinset G z v, ← Finset.sum_attach (G.incidenceFinset v)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp [extendEdgeWeight_apply, G.incidenceSet_subset v (G.mem_incidenceFinset.mp e.2)]

/-- Evaluating `G.incidentWeightSum` on `G.restrictEdgeWeight x` sums `x` over
`G.incidenceFinset v`. -/
public theorem incidentWeightSum_restrictEdgeWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) (v : V) :
    incidentWeightSum G (restrictEdgeWeight G x) v = ∑ e ∈ G.incidenceFinset v, x e := by
  rw [incidentWeightSum_eq_sum_incidenceFinset G, ← Finset.sum_attach (G.incidenceFinset v)]
  rfl

/-- Applying `G.incMatrix ℝ` to `G.extendEdgeWeight z` evaluates `G.incidentWeightSum z`. -/
public theorem incMatrix_mulVec_extendEdgeWeight_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : G.edgeSet → ℝ) (v : V) :
    (G.incMatrix ℝ *ᵥ extendEdgeWeight G z) v = incidentWeightSum G z v := by
  rw [G.incMatrix_mulVec_apply, incidentWeightSum_eq_sum_incidenceFinset_extendEdgeWeight G]

/-- **Weighted handshaking identity**: summing `G.incidentWeightSum z v` over all vertices `v : V`
equals twice the total edge weight `2 * ∑ e : G.edgeSet, z e`. -/
public theorem sum_incidentWeightSum (G : SimpleGraph V) [DecidableRel G.Adj] (z : G.edgeSet → ℝ) :
    ∑ v : V, incidentWeightSum G z v = 2 * ∑ e : G.edgeSet, z e := by
  simp only [incidentWeightSum_apply]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ Sym2.ind (fun u w (hadj : G.Adj u w) ↦ ?_) e he
  have hfilter : Finset.univ.filter (fun v : V ↦ v ∈ s(u, w)) = {u, w} := by
    ext v; simp [Sym2.mem_iff]
  rw [← Finset.sum_filter, hfilter, Finset.sum_pair hadj.ne]; ring

/-- Evaluating `G.incidentWeightSum` on `G.edgeFinsetIndicator M` counts the edges in
`M ∩ G.incidenceFinset v`. -/
public theorem incidentWeightSum_edgeFinsetIndicator (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (v : V) :
    incidentWeightSum G (edgeFinsetIndicator G M) v = (#(M ∩ G.incidenceFinset v) : ℝ) := by
  rw [incidentWeightSum_eq_sum_incidenceFinset_extendEdgeWeight G]
  have hcongr : ∑ e ∈ G.incidenceFinset v, extendEdgeWeight G (edgeFinsetIndicator G M) e =
      ∑ e ∈ G.incidenceFinset v, if e ∈ M then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun e he ↦ by
      simp [extendEdgeWeight_apply, G.incidenceSet_subset v (G.mem_incidenceFinset.mp he)]
  have hfilt : (G.incidenceFinset v).filter (· ∈ M) = M ∩ G.incidenceFinset v := by
    ext e; simp [Finset.mem_inter, and_comm]
  rw [hcongr, Finset.sum_boole, hfilt]

end IncidentWeightSum

/-! ### 3. The fractional $b$-matching polytope -/

section FractionalBMatchingPolytope
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **fractional `b`-matching polytope** of a finite simple graph `G` with vertex capacity
vector `b : V → ℝ`, consisting of edge-weight vectors `z : G.edgeSet → ℝ` satisfying `0 ≤ z e ≤ 1`
for every edge `e` and `incidentWeightSum G z v ≤ b v` at every vertex `v`. -/
@[expose] public def fractionalBMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) : Set (G.edgeSet → ℝ) :=
  {z | (∀ e, 0 ≤ z e) ∧ (∀ e, z e ≤ 1) ∧ ∀ v, incidentWeightSum G z v ≤ b v}

/-- Membership characterization for `PaperLib.SimpleGraph.fractionalBMatchingPolytope`. -/
@[grind =] public theorem mem_fractionalBMatchingPolytope_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : V → ℝ} {z : G.edgeSet → ℝ} :
    z ∈ fractionalBMatchingPolytope G b ↔
      (∀ e, 0 ≤ z e) ∧ (∀ e, z e ≤ 1) ∧ ∀ v, incidentWeightSum G z v ≤ b v := Iff.rfl

/-- Every point of `G.fractionalBMatchingPolytope b` lies in the unit hypercube `Set.Icc 0 1`. -/
public theorem fractionalBMatchingPolytope_subset_Icc (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) : fractionalBMatchingPolytope G b ⊆ Set.Icc 0 1 :=
  fun _ ⟨h0, h1, _⟩ ↦ ⟨h0, h1⟩

/-- **Downward closure** of `G.fractionalBMatchingPolytope b`: if `z` belongs to the polytope and
`0 ≤ z' e ≤ z e` for every edge `e`, then `z'` belongs to `fractionalBMatchingPolytope G b`. -/
public theorem fractionalBMatchingPolytope_downward_closed {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℝ} {z' z : G.edgeSet → ℝ} (hz : z ∈ fractionalBMatchingPolytope G b)
    (h0 : ∀ e, 0 ≤ z' e) (hle : ∀ e, z' e ≤ z e) :
    z' ∈ fractionalBMatchingPolytope G b :=
  ⟨h0, fun e ↦ (hle e).trans (hz.2.1 e),
    fun v ↦ (incidentWeightSum_mono G hle v).trans (hz.2.2 v)⟩

/-- Monotonicity of `G.fractionalBMatchingPolytope b` under pointwise comparison `b ≤ b'`. -/
public theorem fractionalBMatchingPolytope_mono_b (G : SimpleGraph V) [DecidableRel G.Adj]
    {b b' : V → ℝ} (hb : ∀ v, b v ≤ b' v) :
    fractionalBMatchingPolytope G b ⊆ fractionalBMatchingPolytope G b' :=
  fun _ ⟨h0, h1, hdeg⟩ ↦ ⟨h0, h1, fun v ↦ (hdeg v).trans (hb v)⟩

/-- The zero edge-weight vector lies in `G.fractionalBMatchingPolytope b` iff `∀ v, 0 ≤ b v`. -/
public theorem zero_mem_fractionalBMatchingPolytope_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) : (0 : G.edgeSet → ℝ) ∈ fractionalBMatchingPolytope G b ↔ ∀ v, 0 ≤ b v := by
  simp [mem_fractionalBMatchingPolytope_iff]

/-- `G.fractionalBMatchingPolytope b` is nonempty if and only if `0 ≤ b v` for every vertex `v`. -/
public theorem nonempty_fractionalBMatchingPolytope_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) : (fractionalBMatchingPolytope G b).Nonempty ↔ ∀ v, 0 ≤ b v :=
  ⟨fun ⟨_, hz0, _, hzdeg⟩ v ↦ (incidentWeightSum_nonneg G hz0 v).trans (hzdeg v),
    fun hb ↦ ⟨0, (zero_mem_fractionalBMatchingPolytope_iff G b).mpr hb⟩⟩

/-- When `b = 0`, the fractional `b`-matching polytope collapses to `{0}`. -/
@[simp] public theorem fractionalBMatchingPolytope_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    fractionalBMatchingPolytope G 0 = {0} := by
  refine Subset.antisymm (fun z ⟨hz0, _, hzdeg⟩ ↦ ?_)
    (singleton_subset_iff.mpr ((zero_mem_fractionalBMatchingPolytope_iff G 0).mpr fun _ ↦ le_rfl))
  rw [mem_singleton_iff]; ext ⟨e, he⟩
  refine Sym2.ind (fun u w (hadj : G.Adj u w) ↦ ?_) e he
  have hsum0 : incidentWeightSum G z u = 0 :=
    le_antisymm (hzdeg u) (incidentWeightSum_nonneg G hz0 u)
  exact (incidentWeightSum_eq_zero_iff_of_nonneg G hz0 u).mp hsum0 ⟨s(u, w), hadj⟩
    (Sym2.mem_mk_left u w)

/-- For `M ⊆ G.edgeFinset` and integer capacities `b : V → ℕ`, `M` is an integral `b`-matching iff
its indicator `edgeFinsetIndicator G M` lies in `fractionalBMatchingPolytope G (fun v ↦ b v)`. -/
public theorem isBMatching_coe_iff_edgeFinsetIndicator_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℕ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsBMatching G b (M : Set (Sym2 V)) ↔
      edgeFinsetIndicator G M ∈ fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ)) := by
  rw [isBMatching_coe_iff G, mem_fractionalBMatchingPolytope_iff]
  simp only [hM, true_and, edgeFinsetIndicator_apply, incidentWeightSum_edgeFinsetIndicator,
    Nat.cast_le]
  exact ⟨fun h ↦ ⟨fun _ ↦ by split_ifs <;> norm_num, fun _ ↦ by split_ifs <;> norm_num, h⟩,
    fun ⟨_, _, h⟩ ↦ h⟩

/-- Any integer vector `z ∈ G.fractionalBMatchingPolytope (fun v ↦ b v) ∩ intPoints G.edgeSet` is
`{0, 1}`-valued and its `1`-support `Subtype.val '' {e : G.edgeSet | z e = 1}` is an integral
`b`-matching in `G`. -/
public theorem isBMatching_of_mem_fractionalBMatchingPolytope_intPoints {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : V → ℕ} {z : G.edgeSet → ℝ}
    (hz : z ∈ fractionalBMatchingPolytope G (fun v ↦ (b v : ℝ)))
    (hint : z ∈ intPoints G.edgeSet) :
    (∀ e, z e = 0 ∨ z e = 1) ∧ IsBMatching G b (Subtype.val '' {e : G.edgeSet | z e = 1}) := by
  classical
  have h01 : ∀ e : G.edgeSet, z e = 0 ∨ z e = 1 := fun e ↦ by
    obtain ⟨k, hk⟩ := mem_intPoints_iff.mp hint e
    have hk0 : 0 ≤ k := by exact_mod_cast (hk ▸ hz.1 e : (0 : ℝ) ≤ (k : ℝ))
    have hk1 : k ≤ 1 := by exact_mod_cast (hk ▸ hz.2.1 e : (k : ℝ) ≤ 1)
    have hkeq : k = 0 ∨ k = 1 := by omega
    rcases hkeq with rfl | rfl <;> simp [← hk]
  let M : Finset (Sym2 V) := (Finset.univ.filter (fun e : G.edgeSet ↦ z e = 1)).image Subtype.val
  have hMsub : M ⊆ G.edgeFinset := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩; exact G.mem_edgeFinset.mpr e'.2
  have hind : edgeFinsetIndicator G M = z := by
    ext e; simp only [edgeFinsetIndicator_apply, M, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Subtype.coe_inj, exists_eq_right]
    rcases h01 e with h0 | h1; exacts [by simp [h0], by simp [h1]]
  have hcoe : (M : Set (Sym2 V)) = Subtype.val '' {e : G.edgeSet | z e = 1} := by ext e; simp [M]
  exact ⟨h01, hcoe ▸ (isBMatching_coe_iff_edgeFinsetIndicator_mem G b hMsub).mpr (hind ▸ hz)⟩

/-! ### 4. Polyhedral, topological, polytope, and extreme-point structure -/

private def fbmAffineFamily (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ) :
    (G.edgeSet ⊕ G.edgeSet ⊕ V) → ((G.edgeSet → ℝ) →ᴬ[ℝ] ℝ)
  | .inl e => -(ContinuousLinearMap.proj e).toContinuousAffineMap
  | .inr (.inl e) =>
      (ContinuousLinearMap.proj e).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1
  | .inr (.inr v) =>
      (incidentWeightCLM G v).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (b v)

private def fbmDualFamily (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.edgeSet ⊕ G.edgeSet ⊕ V) → Module.Dual ℝ (G.edgeSet → ℝ)
  | .inl e => LinearMap.proj e
  | .inr (.inl e) => -LinearMap.proj e
  | .inr (.inr v) => -incidentWeightLinearMap G v

private def fbmBoundFamily (G : SimpleGraph V) (b : V → ℝ) : (G.edgeSet ⊕ G.edgeSet ⊕ V) → ℝ
  | .inl _ => 0
  | .inr (.inl _) => -1
  | .inr (.inr v) => -b v

private lemma fractionalBMatchingPolytope_eq_polyhedron (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) :
    fractionalBMatchingPolytope G b =
      TauCeti.polyhedron (fbmDualFamily G) (fbmBoundFamily G b) := by
  ext z; simp only [mem_fractionalBMatchingPolytope_iff, TauCeti.mem_polyhedron, Sum.forall,
    fbmDualFamily, fbmBoundFamily, LinearMap.proj_apply, LinearMap.neg_apply,
    incidentWeightLinearMap_apply, neg_le_neg_iff]

private lemma isConvexPolyhedron_fractionalBMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) :
    TauCeti.IsConvexPolyhedron (fractionalBMatchingPolytope G b) := by
  have heq : fractionalBMatchingPolytope G b = {z | ∀ i, fbmAffineFamily G b i z ≤ 0} := by
    ext z; rw [mem_fractionalBMatchingPolytope_iff, mem_ofPred_eq, Sum.forall, Sum.forall]
    exact ⟨fun ⟨h0, h1, hdeg⟩ ↦ ⟨fun e ↦ neg_nonpos.mpr (h0 e),
        fun e ↦ sub_nonpos.mpr (h1 e), fun v ↦ sub_nonpos.mpr (hdeg v)⟩,
      fun ⟨h0, h1, hdeg⟩ ↦ ⟨fun e ↦ neg_nonpos.mp (h0 e),
        fun e ↦ sub_nonpos.mp (h1 e), fun v ↦ sub_nonpos.mp (hdeg v)⟩⟩
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall (fbmAffineFamily G b)

/-- `G.fractionalBMatchingPolytope b` is convex. -/
public theorem convex_fractionalBMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) : Convex ℝ (fractionalBMatchingPolytope G b) :=
  (isConvexPolyhedron_fractionalBMatchingPolytope G b).convex

/-- `G.fractionalBMatchingPolytope b` is closed. -/
public theorem isClosed_fractionalBMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) : IsClosed (fractionalBMatchingPolytope G b) :=
  (isConvexPolyhedron_fractionalBMatchingPolytope G b).isClosed

/-- `G.fractionalBMatchingPolytope b` is compact. -/
public theorem isCompact_fractionalBMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) : IsCompact (fractionalBMatchingPolytope G b) :=
  isCompact_Icc.of_isClosed_subset (isClosed_fractionalBMatchingPolytope G b)
    (fractionalBMatchingPolytope_subset_Icc G b)

/-- `G.fractionalBMatchingPolytope b` is metrically bounded. -/
public theorem isBounded_fractionalBMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) : Bornology.IsBounded (fractionalBMatchingPolytope G b) :=
  (isCompact_fractionalBMatchingPolytope G b).isBounded

/-- When `∀ v, 0 ≤ b v`, `G.fractionalBMatchingPolytope b` is a compact convex polyhedron
(`Convex.IsCompactPolyhedron`). -/
public theorem isCompactPolyhedron_fractionalBMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) :
    Convex.IsCompactPolyhedron (fractionalBMatchingPolytope G b) :=
  ⟨(nonempty_fractionalBMatchingPolytope_iff G b).mpr hb,
    isCompact_fractionalBMatchingPolytope G b,
    isConvexPolyhedron_fractionalBMatchingPolytope G b⟩

/-- `G.fractionalBMatchingPolytope b` is a compact convex polyhedron iff `∀ v, 0 ≤ b v`. -/
public theorem isCompactPolyhedron_fractionalBMatchingPolytope_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) :
    Convex.IsCompactPolyhedron (fractionalBMatchingPolytope G b) ↔ ∀ v, 0 ≤ b v :=
  ⟨fun h ↦ (nonempty_fractionalBMatchingPolytope_iff G b).mp h.nonempty,
    isCompactPolyhedron_fractionalBMatchingPolytope G⟩

/-- `G.fractionalBMatchingPolytope b` is a convex polytope (`Convex.IsPolytope`) for every
`b : V → ℝ`. -/
public theorem isPolytope_fractionalBMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) : Convex.IsPolytope (fractionalBMatchingPolytope G b) := by
  by_cases hb : ∀ v, 0 ≤ b v
  · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (isCompactPolyhedron_fractionalBMatchingPolytope G hb)).2
  · rw [not_nonempty_iff_eq_empty.mp (mt (nonempty_fractionalBMatchingPolytope_iff G b).mp hb)]
    exact Convex.isPolytope_empty

/-- `G.fractionalBMatchingPolytope b` has finitely many extreme points for every `b : V → ℝ`. -/
public theorem finite_extremePoints_fractionalBMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) :
    ((fractionalBMatchingPolytope G b).extremePoints ℝ).Finite :=
  (isPolytope_fractionalBMatchingPolytope G b).extremePoints_finite

/-- `G.fractionalBMatchingPolytope b` equals the convex hull of its extreme points for every
`b : V → ℝ`. -/
public theorem convexHull_extremePoints_fractionalBMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) :
    convexHull ℝ ((fractionalBMatchingPolytope G b).extremePoints ℝ) =
      fractionalBMatchingPolytope G b :=
  (isPolytope_fractionalBMatchingPolytope G b).convexHull_extremePoints.symm

/-- **Active-constraint characterization of extreme points** of `G.fractionalBMatchingPolytope b`:
`z` is an extreme point iff `z ∈ fractionalBMatchingPolytope G b` and every perturbation
`d : G.edgeSet → ℝ` vanishing on edges with `z e = 0` or `z e = 1` and satisfying
`incidentWeightSum G d v = 0` at every tight vertex `v` (`incidentWeightSum G z v = b v`) is `0`. -/
public theorem mem_extremePoints_fractionalBMatchingPolytope_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) (z : G.edgeSet → ℝ) :
    z ∈ (fractionalBMatchingPolytope G b).extremePoints ℝ ↔
      z ∈ fractionalBMatchingPolytope G b ∧
        ∀ d : G.edgeSet → ℝ, (∀ e, z e = 0 → d e = 0) → (∀ e, z e = 1 → d e = 0) →
          (∀ v, incidentWeightSum G z v = b v → incidentWeightSum G d v = 0) → d = 0 := by
  rw [fractionalBMatchingPolytope_eq_polyhedron G b, TauCeti.mem_extremePoints_polyhedron_iff,
    ← fractionalBMatchingPolytope_eq_polyhedron G b]
  refine and_congr_right fun _ ↦ ⟨fun hker d h0 h1 hdeg ↦ hker d ?_, fun hker d hact ↦ ?_⟩
  · rintro (e | e | v) hj
    · exact h0 e (by simpa [TauCeti.mem_activeSet, fbmDualFamily, fbmBoundFamily] using hj)
    · simpa [fbmDualFamily] using h1 e
        (neg_inj.mp (by simpa [TauCeti.mem_activeSet, fbmDualFamily, fbmBoundFamily] using hj))
    · simpa [fbmDualFamily] using hdeg v
        (neg_inj.mp (by simpa [TauCeti.mem_activeSet, fbmDualFamily, fbmBoundFamily] using hj))
  · refine hker d (fun e hz0 ↦ ?_) (fun e hz1 ↦ ?_) (fun v hzv ↦ ?_)
    · exact hact (.inl e) (by simp [TauCeti.mem_activeSet, fbmDualFamily, fbmBoundFamily, hz0])
    · exact neg_eq_zero.mp (hact (.inr (.inl e))
        (by simp [TauCeti.mem_activeSet, fbmDualFamily, fbmBoundFamily, hz1]))
    · exact neg_eq_zero.mp (hact (.inr (.inr v))
        (by simp [TauCeti.mem_activeSet, fbmDualFamily, fbmBoundFamily, hzv]))

/-- Every linear objective `z ↦ ∑ e, w e * z e` attains its maximum over a nonempty fractional
`b`-matching polytope (`∀ v, 0 ≤ b v`) at an extreme point. -/
public theorem exists_mem_extremePoints_isMaxOn_linear_fractionalBMatchingPolytope
    (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (w : G.edgeSet → ℝ) :
    ∃ z ∈ (fractionalBMatchingPolytope G b).extremePoints ℝ,
      IsMaxOn (fun y ↦ ∑ e, w e * y e) (fractionalBMatchingPolytope G b) z := by
  have hEfin := finite_extremePoints_fractionalBMatchingPolytope G b
  have hPne := (nonempty_fractionalBMatchingPolytope_iff G b).mpr hb
  rw [← convexHull_extremePoints_fractionalBMatchingPolytope G b, convexHull_nonempty_iff] at hPne
  obtain ⟨z, hzS, hzmax⟩ :=
    hEfin.toFinset.exists_max_image (fun y ↦ ∑ e, w e * y e) (hEfin.toFinset_nonempty.mpr hPne)
  let φ : (G.edgeSet → ℝ) →ₗ[ℝ] ℝ := ∑ e : G.edgeSet, w e • LinearMap.proj e
  have hset : {y : G.edgeSet → ℝ | ∑ e, w e * y e ≤ ∑ e, w e * z e} = φ ⁻¹' Iic (φ z) := by
    ext y; simp [φ, LinearMap.sum_apply]
  have hsub : fractionalBMatchingPolytope G b ⊆
      {y : G.edgeSet → ℝ | ∑ e, w e * y e ≤ ∑ e, w e * z e} := by
    rw [← convexHull_extremePoints_fractionalBMatchingPolytope G b]
    exact convexHull_min (fun y hy ↦ hzmax y (hEfin.mem_toFinset.mpr hy))
      (hset ▸ (convex_Iic (φ z)).linear_preimage φ)
  exact ⟨z, hEfin.mem_toFinset.mp hzS, fun y hy ↦ hsub hy⟩

end FractionalBMatchingPolytope

/-! ### 5. Unit-capacity (`b = 1`) and `EuclideanSpace ℝ G.edgeSet` bridges -/

section UnitCapacityBridge
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At unit capacity `b = 1`, `z ∈ G.fractionalBMatchingPolytope 1` iff its zero-extension
`extendEdgeWeight G z` belongs to `G.fractionalMatchingPolytope`. -/
public theorem mem_fractionalBMatchingPolytope_one_iff_extendEdgeWeight_mem (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : G.edgeSet → ℝ) :
    z ∈ fractionalBMatchingPolytope G 1 ↔ extendEdgeWeight G z ∈ G.fractionalMatchingPolytope := by
  rw [mem_fractionalBMatchingPolytope_iff, mem_fractionalMatchingPolytope_iff_sum_incidenceFinset]
  simp only [Pi.one_apply, ← incidentWeightSum_eq_sum_incidenceFinset_extendEdgeWeight G]
  refine ⟨fun ⟨h0, h1, hdeg⟩ ↦ ⟨fun e ↦ ?_, fun e ↦ ?_, hdeg⟩,
    fun ⟨h0, h1, hdeg⟩ ↦ ⟨fun e ↦ by simpa using h0 e.1, fun e ↦ by simpa using h1 e.1, hdeg⟩⟩
  · by_cases he : e ∈ G.edgeSet <;> simp [extendEdgeWeight_apply, he, h0]
  · by_cases he : e ∈ G.edgeSet
    · simpa [extendEdgeWeight_apply, he] using h1 ⟨e, he⟩
    · simp [extendEdgeWeight_apply, he]

/-- The preimage of `G.fractionalMatchingPolytope` under `G.extendEdgeWeight` is
`fractionalBMatchingPolytope G 1`. -/
@[simp] public theorem preimage_extendEdgeWeight_fractionalMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    extendEdgeWeight G ⁻¹' G.fractionalMatchingPolytope = fractionalBMatchingPolytope G 1 :=
  Set.ext fun z ↦ (mem_fractionalBMatchingPolytope_one_iff_extendEdgeWeight_mem G z).symm

/-- Restricting any `x ∈ G.fractionalMatchingPolytope` to `G.edgeSet` yields a point of
`fractionalBMatchingPolytope G 1`. -/
public theorem restrictEdgeWeight_mem_fractionalBMatchingPolytope_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : Sym2 V → ℝ} (hx : x ∈ G.fractionalMatchingPolytope) :
    restrictEdgeWeight G x ∈ fractionalBMatchingPolytope G 1 := by
  rcases mem_fractionalMatchingPolytope_iff_sum_incidenceFinset.mp hx with ⟨h0, h1, hdeg⟩
  exact ⟨fun e ↦ h0 e.1, fun e ↦ h1 e.1,
    fun v ↦ (incidentWeightSum_restrictEdgeWeight G x v).trans_le (hdeg v)⟩

/-- Projecting `G.fractionalMatchingPolytope` onto `G.edgeSet` via `G.restrictEdgeWeight`
surjects onto `fractionalBMatchingPolytope G 1`. -/
public theorem image_restrictEdgeWeight_fractionalMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    restrictEdgeWeight G '' G.fractionalMatchingPolytope = fractionalBMatchingPolytope G 1 := by
  refine Subset.antisymm ?_ (fun z hz ↦ ⟨extendEdgeWeight G z,
    (mem_fractionalBMatchingPolytope_one_iff_extendEdgeWeight_mem G z).mp hz,
    restrictEdgeWeight_extendEdgeWeight G z⟩)
  rintro _ ⟨x, hx, rfl⟩; exact restrictEdgeWeight_mem_fractionalBMatchingPolytope_one hx

/-- `z` is an extreme point of `G.fractionalBMatchingPolytope 1` iff `G.extendEdgeWeight z` is an
extreme point of `G.fractionalMatchingPolytope`. -/
public theorem mem_extremePoints_fractionalBMatchingPolytope_one_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : G.edgeSet → ℝ) :
    z ∈ (fractionalBMatchingPolytope G 1).extremePoints ℝ ↔
      extendEdgeWeight G z ∈ G.fractionalMatchingPolytope.extremePoints ℝ := by
  simp only [mem_extremePoints_iff_left,
    ← mem_fractionalBMatchingPolytope_one_iff_extendEdgeWeight_mem G]
  refine and_congr_right fun _ ↦ ⟨fun hext x hx y hy hseg ↦ ?_, fun hext x hx y hy hseg ↦ ?_⟩
  · rw [openSegment_eq_image] at hseg; obtain ⟨t, ⟨ht0, ht1⟩, htxy⟩ := hseg
    have hseg' : z ∈ openSegment ℝ (restrictEdgeWeight G x) (restrictEdgeWeight G y) := by
      rw [openSegment_eq_image]; refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
      ext e; simpa [AffineMap.lineMap_apply_module] using congrFun htxy e.1
    have hrest_eq : restrictEdgeWeight G x = z :=
      hext _ (restrictEdgeWeight_mem_fractionalBMatchingPolytope_one hx)
        _ (restrictEdgeWeight_mem_fractionalBMatchingPolytope_one hy) hseg'
    ext e; by_cases he : e ∈ G.edgeSet
    · simpa [extendEdgeWeight_apply, he] using congrFun hrest_eq ⟨e, he⟩
    · have hcomb : (1 - t) * x e + t * y e = 0 := by
        simpa [AffineMap.lineMap_apply_module, extendEdgeWeight_apply, he] using congrFun htxy e
      have hxe0 : x e = 0 := by
        nlinarith [(mem_fractionalMatchingPolytope_iff.mp hx).1 e,
          (mem_fractionalMatchingPolytope_iff.mp hy).1 e]
      simp [extendEdgeWeight_apply, he, hxe0]
  · rw [openSegment_eq_image] at hseg; obtain ⟨t, ⟨ht0, ht1⟩, htxy⟩ := hseg
    have hseg_ext :
        extendEdgeWeight G z ∈ openSegment ℝ (extendEdgeWeight G x) (extendEdgeWeight G y) := by
      rw [openSegment_eq_image]; refine ⟨t, ⟨ht0, ht1⟩, ?_⟩; ext e
      by_cases he : e ∈ G.edgeSet
      · simpa [AffineMap.lineMap_apply_module, extendEdgeWeight_apply, he] using
          congrFun htxy ⟨e, he⟩
      · simp [extendEdgeWeight_apply, he]
    have heq := hext _ ((mem_fractionalBMatchingPolytope_one_iff_extendEdgeWeight_mem G x).mp hx)
      _ ((mem_fractionalBMatchingPolytope_one_iff_extendEdgeWeight_mem G y).mp hy) hseg_ext
    simpa using congrArg (restrictEdgeWeight G) heq

/-- **Bipartite extreme-point integrality at unit capacity**: for any finite bipartite simple graph
`G`, every extreme point of `fractionalBMatchingPolytope G 1` belongs to `intPoints G.edgeSet`. -/
public theorem IsBipartite.extremePoints_fractionalBMatchingPolytope_one_subset_intPoints
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) :
    (fractionalBMatchingPolytope G 1).extremePoints ℝ ⊆ intPoints G.edgeSet := by
  intro z hz
  have hext : extendEdgeWeight G z ∈ intPoints (Sym2 V) :=
    hG.extremePoints_fractionalMatchingPolytope_subset_intPoints
      ((mem_extremePoints_fractionalBMatchingPolytope_one_iff G z).mp hz)
  rw [mem_intPoints_iff] at hext ⊢; exact fun e ↦ by simpa using hext e.1

/-- **Bipartite integer-hull exactness at unit capacity**: for any finite bipartite simple graph
`G`, `integerHull (fractionalBMatchingPolytope G 1) = fractionalBMatchingPolytope G 1`. -/
public theorem IsBipartite.integerHull_fractionalBMatchingPolytope_one_eq
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) :
    integerHull (fractionalBMatchingPolytope G 1) = fractionalBMatchingPolytope G 1 := by
  refine Subset.antisymm
    (integerHull_def _ ▸ convexHull_min inter_subset_left
      (convex_fractionalBMatchingPolytope G 1)) ?_
  calc fractionalBMatchingPolytope G 1
      = convexHull ℝ ((fractionalBMatchingPolytope G 1).extremePoints ℝ) :=
        (convexHull_extremePoints_fractionalBMatchingPolytope G 1).symm
    _ ⊆ integerHull (fractionalBMatchingPolytope G 1) := by
        rw [integerHull_def]
        exact convexHull_mono fun z hz ↦
          ⟨extremePoints_subset hz,
            IsBipartite.extremePoints_fractionalBMatchingPolytope_one_subset_intPoints hG hz⟩

end UnitCapacityBridge

section EuclideanBridge
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The fractional `b`-matching polytope embedded in `EuclideanSpace ℝ G.edgeSet` via
`WithLp.equiv 2 (G.edgeSet → ℝ)`. -/
@[expose] public def euclideanFractionalBMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) : Set (EuclideanSpace ℝ G.edgeSet) :=
  WithLp.equiv 2 (G.edgeSet → ℝ) ⁻¹' fractionalBMatchingPolytope G b

/-- Membership characterization for `PaperLib.SimpleGraph.euclideanFractionalBMatchingPolytope`. -/
@[simp, grind =] public theorem mem_euclideanFractionalBMatchingPolytope_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : V → ℝ} {z : EuclideanSpace ℝ G.edgeSet} :
    z ∈ euclideanFractionalBMatchingPolytope G b ↔
      WithLp.equiv 2 (G.edgeSet → ℝ) z ∈ fractionalBMatchingPolytope G b := Iff.rfl

/-- `WithLp.equiv 2 (G.edgeSet → ℝ)` maps `G.euclideanFractionalBMatchingPolytope b` onto
`fractionalBMatchingPolytope G b`. -/
public theorem image_withLp_equiv_euclideanFractionalBMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) :
    WithLp.equiv 2 (G.edgeSet → ℝ) '' euclideanFractionalBMatchingPolytope G b =
      fractionalBMatchingPolytope G b :=
  (WithLp.equiv 2 (G.edgeSet → ℝ)).image_preimage (fractionalBMatchingPolytope G b)

/-- `G.euclideanFractionalBMatchingPolytope b` is the image of `G.fractionalBMatchingPolytope b`
under `(WithLp.equiv 2 (G.edgeSet → ℝ)).symm`. -/
public theorem euclideanFractionalBMatchingPolytope_eq_symm_image (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) :
    euclideanFractionalBMatchingPolytope G b =
      (WithLp.equiv 2 (G.edgeSet → ℝ)).symm '' fractionalBMatchingPolytope G b := by
  ext z; refine ⟨fun hz ↦ ⟨WithLp.equiv 2 (G.edgeSet → ℝ) z, hz, by simp⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩; simpa using hy

/-- `G.euclideanFractionalBMatchingPolytope b` is nonempty iff `∀ v, 0 ≤ b v`. -/
public theorem nonempty_euclideanFractionalBMatchingPolytope_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) :
    (euclideanFractionalBMatchingPolytope G b).Nonempty ↔ ∀ v, 0 ≤ b v := by
  rw [euclideanFractionalBMatchingPolytope_eq_symm_image G, image_nonempty,
    nonempty_fractionalBMatchingPolytope_iff G]

private lemma isConvexPolyhedron_euclideanFractionalBMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) :
    TauCeti.IsConvexPolyhedron (euclideanFractionalBMatchingPolytope G b) :=
  (isConvexPolyhedron_fractionalBMatchingPolytope G b).preimage
    (EuclideanSpace.equiv G.edgeSet ℝ).toContinuousLinearMap.toContinuousAffineMap

/-- `G.euclideanFractionalBMatchingPolytope b` is convex in `EuclideanSpace ℝ G.edgeSet`. -/
public theorem convex_euclideanFractionalBMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) : Convex ℝ (euclideanFractionalBMatchingPolytope G b) :=
  (isConvexPolyhedron_euclideanFractionalBMatchingPolytope G b).convex

/-- `G.euclideanFractionalBMatchingPolytope b` is closed in `EuclideanSpace ℝ G.edgeSet`. -/
public theorem isClosed_euclideanFractionalBMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) : IsClosed (euclideanFractionalBMatchingPolytope G b) :=
  (isConvexPolyhedron_euclideanFractionalBMatchingPolytope G b).isClosed

/-- `G.euclideanFractionalBMatchingPolytope b` is compact in `EuclideanSpace ℝ G.edgeSet`. -/
public theorem isCompact_euclideanFractionalBMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) : IsCompact (euclideanFractionalBMatchingPolytope G b) := by
  rw [euclideanFractionalBMatchingPolytope_eq_symm_image G]
  exact (isCompact_fractionalBMatchingPolytope G b).image
    (EuclideanSpace.equiv G.edgeSet ℝ).symm.continuous

/-- `G.euclideanFractionalBMatchingPolytope b` is metrically bounded in
`EuclideanSpace ℝ G.edgeSet`. -/
public theorem isBounded_euclideanFractionalBMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) :
    Bornology.IsBounded (euclideanFractionalBMatchingPolytope G b) :=
  (isCompact_euclideanFractionalBMatchingPolytope G b).isBounded

/-- When `∀ v, 0 ≤ b v`, `G.euclideanFractionalBMatchingPolytope b` is a compact convex polyhedron
in `EuclideanSpace ℝ G.edgeSet`. -/
public theorem isCompactPolyhedron_euclideanFractionalBMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) :
    Convex.IsCompactPolyhedron (euclideanFractionalBMatchingPolytope G b) :=
  ⟨(nonempty_euclideanFractionalBMatchingPolytope_iff G b).mpr hb,
    isCompact_euclideanFractionalBMatchingPolytope G b,
    isConvexPolyhedron_euclideanFractionalBMatchingPolytope G b⟩

/-- `G.euclideanFractionalBMatchingPolytope b` is a compact convex polyhedron in
`EuclideanSpace ℝ G.edgeSet` iff `∀ v, 0 ≤ b v`. -/
public theorem isCompactPolyhedron_euclideanFractionalBMatchingPolytope_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) :
    Convex.IsCompactPolyhedron (euclideanFractionalBMatchingPolytope G b) ↔ ∀ v, 0 ≤ b v :=
  ⟨fun h ↦ (nonempty_euclideanFractionalBMatchingPolytope_iff G b).mp h.nonempty,
    isCompactPolyhedron_euclideanFractionalBMatchingPolytope G⟩

/-- `G.euclideanFractionalBMatchingPolytope b` is a convex polytope in
`EuclideanSpace ℝ G.edgeSet` for every `b : V → ℝ`. -/
public theorem isPolytope_euclideanFractionalBMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) :
    Convex.IsPolytope (euclideanFractionalBMatchingPolytope G b) := by
  by_cases hb : ∀ v, 0 ≤ b v
  · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (isCompactPolyhedron_euclideanFractionalBMatchingPolytope G hb)).2
  · rw [not_nonempty_iff_eq_empty.mp
      (mt (nonempty_euclideanFractionalBMatchingPolytope_iff G b).mp hb)]
    exact Convex.isPolytope_empty

/-- `WithLp.equiv 2 (G.edgeSet → ℝ)` preserves extreme points of the fractional `b`-matching
polytope. -/
@[simp, grind =] public theorem mem_extremePoints_euclideanFractionalBMatchingPolytope_iff
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : V → ℝ} {z : EuclideanSpace ℝ G.edgeSet} :
    z ∈ (euclideanFractionalBMatchingPolytope G b).extremePoints ℝ ↔
      WithLp.equiv 2 (G.edgeSet → ℝ) z ∈ (fractionalBMatchingPolytope G b).extremePoints ℝ := by
  simp only [mem_extremePoints_iff_left, mem_euclideanFractionalBMatchingPolytope_iff]
  refine and_congr_right fun _ ↦ ⟨fun hext x hx y hy hseg ↦ ?_, fun hext x hx y hy hseg ↦ ?_⟩
  · rw [openSegment_eq_image] at hseg; obtain ⟨t, ht, htxy⟩ := hseg
    have hseg' : z ∈ openSegment ℝ ((WithLp.equiv 2 (G.edgeSet → ℝ)).symm x)
        ((WithLp.equiv 2 (G.edgeSet → ℝ)).symm y) := by
      rw [openSegment_eq_image]; refine ⟨t, ht, (WithLp.equiv 2 (G.edgeSet → ℝ)).injective ?_⟩
      ext e; simpa [AffineMap.lineMap_apply_module] using congrFun htxy e
    simpa using congrArg (WithLp.equiv 2 (G.edgeSet → ℝ))
      (hext _ (by simpa using hx) _ (by simpa using hy) hseg')
  · rw [openSegment_eq_image] at hseg; obtain ⟨t, ht, htxy⟩ := hseg
    have hseg' : WithLp.equiv 2 (G.edgeSet → ℝ) z ∈
        openSegment ℝ (WithLp.equiv 2 (G.edgeSet → ℝ) x) (WithLp.equiv 2 (G.edgeSet → ℝ) y) := by
      rw [openSegment_eq_image]; refine ⟨t, ht, ?_⟩
      ext e; simpa [AffineMap.lineMap_apply_module] using
        congrFun (congrArg (WithLp.equiv 2 (G.edgeSet → ℝ)) htxy) e
    exact (WithLp.equiv 2 (G.edgeSet → ℝ)).injective (hext _ hx _ hy hseg')

/-- `WithLp.equiv 2 (G.edgeSet → ℝ)` maps the extreme points of
`euclideanFractionalBMatchingPolytope G b` bijectively onto those of
`fractionalBMatchingPolytope G b`. -/
public theorem image_withLp_equiv_extremePoints_euclideanFractionalBMatchingPolytope
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ) :
    WithLp.equiv 2 (G.edgeSet → ℝ) '' (euclideanFractionalBMatchingPolytope G b).extremePoints ℝ =
      (fractionalBMatchingPolytope G b).extremePoints ℝ := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨(WithLp.equiv 2 (G.edgeSet → ℝ)).symm y,
    mem_extremePoints_euclideanFractionalBMatchingPolytope_iff.mpr (by simpa using hy), by simp⟩⟩
  rintro ⟨z, hz, rfl⟩; exact mem_extremePoints_euclideanFractionalBMatchingPolytope_iff.mp hz

/-- `G.euclideanFractionalBMatchingPolytope b` has finitely many extreme points. -/
public theorem finite_extremePoints_euclideanFractionalBMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) :
    ((euclideanFractionalBMatchingPolytope G b).extremePoints ℝ).Finite :=
  (isPolytope_euclideanFractionalBMatchingPolytope G b).extremePoints_finite

/-- `G.euclideanFractionalBMatchingPolytope b` equals the convex hull of its extreme points. -/
public theorem convexHull_extremePoints_euclideanFractionalBMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) :
    convexHull ℝ ((euclideanFractionalBMatchingPolytope G b).extremePoints ℝ) =
      euclideanFractionalBMatchingPolytope G b :=
  (isPolytope_euclideanFractionalBMatchingPolytope G b).convexHull_extremePoints.symm

/-- Every inner-product linear functional `y ↦ ⟪w, y⟫` attains its maximum over a nonempty
`euclideanFractionalBMatchingPolytope G b` (`∀ v, 0 ≤ b v`) at an extreme point. -/
public theorem exists_mem_extremePoints_isMaxOn_inner_euclideanFractionalBMatchingPolytope
    (G : SimpleGraph V) [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (w : EuclideanSpace ℝ G.edgeSet) :
    ∃ z ∈ (euclideanFractionalBMatchingPolytope G b).extremePoints ℝ,
      IsMaxOn (fun y ↦ ⟪w, y⟫) (euclideanFractionalBMatchingPolytope G b) z := by
  obtain ⟨z₀, hz₀_ext, hz₀_max⟩ :=
    exists_mem_extremePoints_isMaxOn_linear_fractionalBMatchingPolytope G hb
      (WithLp.equiv 2 (G.edgeSet → ℝ) w)
  refine ⟨(WithLp.equiv 2 (G.edgeSet → ℝ)).symm z₀,
    mem_extremePoints_euclideanFractionalBMatchingPolytope_iff.mpr (by simpa using hz₀_ext),
    fun y hy ↦ ?_⟩
  change ⟪w, y⟫ ≤ ⟪w, (WithLp.equiv 2 (G.edgeSet → ℝ)).symm z₀⟫
  have hinner (u : EuclideanSpace ℝ G.edgeSet) :
      ⟪w, u⟫ = ∑ e : G.edgeSet,
        WithLp.equiv 2 (G.edgeSet → ℝ) w e * WithLp.equiv 2 (G.edgeSet → ℝ) u e := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner y, hinner ((WithLp.equiv 2 (G.edgeSet → ℝ)).symm z₀)]; simpa using hz₀_max hy

end EuclideanBridge

end PaperLib.SimpleGraph
