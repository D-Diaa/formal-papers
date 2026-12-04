module

public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import PaperLib.Combinatorics.PlanarExtremal.EdgeWeights
public import PaperLib.Combinatorics.SimpleGraph.FractionalBMatching.Basic
public import PaperLib.Combinatorics.GraphFactor.FractionalMatching
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Fractional Matchings and Fractional Matching Numbers of Finite Simple Graphs

Foundational theory of fractional matchings, fractional matching numbers, and fractional perfect
matchings on finite simple graphs `G : SimpleGraph V`, proved under standard Lean axioms. Edge and
incident weight sums are defined on canonical `Sym2 V → ℝ` weight functions via
`(Set.toFinite ...).toFinset` (reusing `SimpleGraph.totalEdgeWeight` from
`PaperLib.Combinatorics.PlanarExtremal.EdgeWeights`) so that public signatures require `[Fintype V]`
without `[DecidableEq V]` or `[DecidableRel G.Adj]`. We establish the weighted handshaking
identity, bridges to `SimpleGraph.fractionalMatchingPolytope`,
`PaperLib.SimpleGraph.incidentWeightSum`
(`PaperLib.Combinatorics.SimpleGraph.FractionalBMatching.Basic`),
`SimpleGraph.IsFractionalPerfectMatching`
(`PaperLib.Combinatorics.GraphFactor.FractionalMatching`), and integral subgraph matchings
(`SimpleGraph.Subgraph.IsMatching`), compactness of `SimpleGraph.fractionalMatchingPolytope` and
attainment of `PaperLib.SimpleGraph.fractionalMatchingNumber`, functoriality under graph
containment, isomorphism, induced subgraphs, and disjoint unions, and exact evaluations on cycle,
complete, complete bipartite, and star graphs.

## Main declarations

- **Edge and incident weight sums**: `PaperLib.SimpleGraph.totalEdgeWeight_congr`,
  `PaperLib.SimpleGraph.totalEdgeWeight_nonneg_of_mem_edgeSet`,
  `PaperLib.SimpleGraph.incidentEdgeWeight`,
  `PaperLib.SimpleGraph.incidentEdgeWeight_eq_sum_neighborSet`,
  `PaperLib.SimpleGraph.sum_incidentEdgeWeight_eq_two_mul_totalEdgeWeight`,
  `PaperLib.SimpleGraph.incidentEdgeWeight_eq_incidentWeightSum`.
- **Fractional matchings and polytope bridge**: `PaperLib.SimpleGraph.IsFractionalMatching`,
  `PaperLib.SimpleGraph.IsFractionalMatching.two_mul_totalEdgeWeight_le_card`,
  `PaperLib.SimpleGraph.IsFractionalMatching.totalEdgeWeight_le_half_card`,
  `PaperLib.SimpleGraph.restrictPairWeight`,
  `PaperLib.SimpleGraph.restrictPairWeight_mem_fractionalMatchingPolytope_iff`,
  `PaperLib.SimpleGraph.mem_fractionalMatchingPolytope_iff_isFractionalMatching`,
  `PaperLib.SimpleGraph.nonempty_fractionalMatchingPolytope`,
  `PaperLib.SimpleGraph.isCompact_fractionalMatchingPolytope`.
- **Fractional matching number and fractional perfect matchings**:
  `PaperLib.SimpleGraph.fractionalMatchingNumber`,
  `PaperLib.SimpleGraph.exists_isFractionalMatching_totalEdgeWeight_eq`,
  `PaperLib.SimpleGraph.fractionalMatchingNumber_nonneg`,
  `PaperLib.SimpleGraph.fractionalMatchingNumber_le_half_card`,
  `PaperLib.SimpleGraph.fractionalMatchingNumber_eq_zero_iff`,
  `PaperLib.SimpleGraph.one_le_fractionalMatchingNumber_of_adj`,
  `PaperLib.SimpleGraph.one_le_fractionalMatchingNumber_of_ne_bot`,
  `PaperLib.SimpleGraph.IsFractionalPerfectMatching`,
  `PaperLib.SimpleGraph.IsFractionalPerfectMatching.fractionalMatchingNumber_eq`,
  `PaperLib.SimpleGraph.exists_isFractionalPerfectMatching_iff_fractionalMatchingNumber_eq`,
  `PaperLib.SimpleGraph.isFractionalPerfectMatching_iff_eq_fractionalMatchingNumber`,
  `PaperLib.SimpleGraph.isFractionalPerfectMatching_iff_forall_incidentEdgeWeight_eq_one`,
  `PaperLib.SimpleGraph.isFractionalPerfectMatching_iff_restrictEdgeWeight`.
- **Graph operations and integral matching bridge**:
  `PaperLib.SimpleGraph.Copy.exists_isFractionalMatching_eq`,
  `PaperLib.SimpleGraph.IsContained.fractionalMatchingNumber_le`,
  `PaperLib.SimpleGraph.fractionalMatchingNumber_mono`,
  `PaperLib.SimpleGraph.Iso.fractionalMatchingNumber_eq`,
  `PaperLib.SimpleGraph.exists_isFractionalMatching_of_induce`,
  `PaperLib.SimpleGraph.fractionalMatchingNumber_induce_le`,
  `PaperLib.SimpleGraph.fractionalMatchingNumber_sum`,
  `PaperLib.SimpleGraph.Subgraph.edgeIndicator`,
  `PaperLib.SimpleGraph.Subgraph.IsMatching.isFractionalMatching_edgeIndicator`,
  `PaperLib.SimpleGraph.Subgraph.IsMatching.card_edgeSet_le_fractionalMatchingNumber`,
  `PaperLib.SimpleGraph.Subgraph.IsMatching.two_mul_card_edgeSet_eq_card_verts`,
  `PaperLib.SimpleGraph.Subgraph.IsPerfectMatching.isFractionalPerfectMatching_edgeIndicator`,
  `PaperLib.SimpleGraph.Subgraph.IsPerfectMatching.fractionalMatchingNumber_eq`.
- **Exact evaluations and concrete witnesses**:
  `PaperLib.SimpleGraph.fractionalMatchingNumber_cycleGraph`,
  `PaperLib.SimpleGraph.fractionalMatchingNumber_top_of_two_le`,
  `PaperLib.SimpleGraph.fractionalMatchingNumber_top_of_card_le_one`,
  `PaperLib.SimpleGraph.fractionalMatchingNumber_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.fractionalMatchingNumber_starGraph`,
  `PaperLib.SimpleGraph.isFractionalPerfectMatching_k3HalfMatching`,
  `PaperLib.SimpleGraph.not_isFractionalMatching_const_one_top_fin_three`,
  `PaperLib.SimpleGraph.exists_isFractionalMatching_not_isFractionalPerfectMatching_top_fin_three`,
  `PaperLib.SimpleGraph.not_exists_isFractionalPerfectMatching_bot_fin_two`.

## References

- J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*, J. Res. Nat. Bur. Standards
  Sect. B **69B** (1965), 125–130, DOI `10.6028/jres.069b.013`.
- G. L. Nemhauser and L. E. Trotter Jr., *Vertex packings: Structural properties and algorithms*,
  Math. Programming **8** (1975), 232–248, DOI `10.1007/bf01580444`.
- W. R. Pulleyblank, *Fractional matchings and the Edmonds–Gallai theorem*, Discrete Appl. Math.
  **16** (1987), no. 1, 51–58, DOI `10.1016/0166-218x(87)90053-9`.
- J.-M. Bourjolly and W. R. Pulleyblank, *König–Egerváry graphs, 2-bicritical graphs and
  fractional matchings*, Discrete Appl. Math. **24** (1989), 63–82,
  DOI `10.1016/0166-218x(92)90273-d`.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003.
- L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009,
  DOI `10.1090/chel/367`.
-/

public section

open Set
open _root_.SimpleGraph hiding IsFractionalPerfectMatching isFractionalPerfectMatching_iff

namespace PaperLib.SimpleGraph

/-! ### 1. Edge and Incident Weight Sums, Fractional Matchings, and Polytope Bridge -/

section FiniteWeightSums

variable {V : Type*} [Finite V]

/-- `SimpleGraph.totalEdgeWeight` depends only on the values of `f` on `G.edgeSet`. -/
theorem totalEdgeWeight_congr {G : SimpleGraph V} {f₁ f₂ : Sym2 V → ℝ}
    (h : ∀ e ∈ G.edgeSet, f₁ e = f₂ e) : G.totalEdgeWeight f₁ = G.totalEdgeWeight f₂ :=
  Finset.sum_congr rfl fun e he ↦ h e ((Set.Finite.mem_toFinset _).mp he)

/-- Nonnegativity of `SimpleGraph.totalEdgeWeight` for edge-nonnegative weight functions on
`G.edgeSet` (without requiring `[DecidableRel G.Adj]`). -/
theorem totalEdgeWeight_nonneg_of_mem_edgeSet {G : SimpleGraph V} {f : Sym2 V → ℝ}
    (hf : ∀ e ∈ G.edgeSet, 0 ≤ f e) : 0 ≤ G.totalEdgeWeight f :=
  Finset.sum_nonneg fun e he ↦ hf e ((Set.Finite.mem_toFinset _).mp he)

end FiniteWeightSums

section WeightSums

variable {V : Type*} [Fintype V]

/-- Total weight assigned by `f : Sym2 V → ℝ` to edges of `G` incident to a vertex `v`
(ambient `Sym2 V → ℝ` variant not requiring `[DecidableRel G.Adj]`). -/
@[expose] noncomputable def incidentEdgeWeight (G : SimpleGraph V) (f : Sym2 V → ℝ) (v : V) : ℝ :=
  ∑ e ∈ (Set.toFinite (G.incidenceSet v)).toFinset, f e

theorem incidentEdgeWeight_def (G : SimpleGraph V) (f : Sym2 V → ℝ) (v : V) :
    incidentEdgeWeight G f v = ∑ e ∈ (Set.toFinite (G.incidenceSet v)).toFinset, f e := rfl

/-- `PaperLib.SimpleGraph.incidentEdgeWeight` at `v` depends only on the values of `f` on
`G.incidenceSet v`. -/
theorem incidentEdgeWeight_congr {G : SimpleGraph V} {f₁ f₂ : Sym2 V → ℝ} {v : V}
    (h : ∀ e ∈ G.incidenceSet v, f₁ e = f₂ e) :
    incidentEdgeWeight G f₁ v = incidentEdgeWeight G f₂ v :=
  Finset.sum_congr rfl fun e he ↦ h e ((Set.Finite.mem_toFinset _).mp he)

@[simp, grind =] theorem incidentEdgeWeight_zero (G : SimpleGraph V) (v : V) :
    incidentEdgeWeight G 0 v = 0 := by simp [incidentEdgeWeight_def]

@[simp, grind =] theorem incidentEdgeWeight_bot (f : Sym2 V → ℝ) (v : V) :
    incidentEdgeWeight (⊥ : SimpleGraph V) f v = 0 := by
  have h : (⊥ : SimpleGraph V).incidenceSet v = ∅ := by ext e; simp [incidenceSet]
  simp [incidentEdgeWeight_def, h]

/-- Linearity of `PaperLib.SimpleGraph.incidentEdgeWeight` under pointwise addition. -/
theorem incidentEdgeWeight_add (G : SimpleGraph V) (f₁ f₂ : Sym2 V → ℝ) (v : V) :
    incidentEdgeWeight G (f₁ + f₂) v =
      incidentEdgeWeight G f₁ v + incidentEdgeWeight G f₂ v := by
  simp [incidentEdgeWeight_def, Finset.sum_add_distrib]

/-- Scalar homogeneity of `PaperLib.SimpleGraph.incidentEdgeWeight`. -/
theorem incidentEdgeWeight_smul (G : SimpleGraph V) (c : ℝ) (f : Sym2 V → ℝ) (v : V) :
    incidentEdgeWeight G (c • f) v = c * incidentEdgeWeight G f v := by
  simp [incidentEdgeWeight_def, Finset.mul_sum]

/-- Nonnegativity of `PaperLib.SimpleGraph.incidentEdgeWeight` when `f` is nonnegative on
incident edges. -/
theorem incidentEdgeWeight_nonneg {G : SimpleGraph V} {f : Sym2 V → ℝ} {v : V}
    (hf : ∀ e ∈ G.incidenceSet v, 0 ≤ f e) : 0 ≤ incidentEdgeWeight G f v :=
  Finset.sum_nonneg fun e he ↦ hf e ((Set.Finite.mem_toFinset _).mp he)

/-- Expresses `incidentEdgeWeight G f v` as the sum of `f s(v, w)` over all neighbors `w` of
`v`. -/
theorem incidentEdgeWeight_eq_sum_neighborSet (G : SimpleGraph V) (f : Sym2 V → ℝ) (v : V) :
    incidentEdgeWeight G f v = ∑ w ∈ (Set.toFinite (G.neighborSet v)).toFinset, f s(v, w) := by
  rw [incidentEdgeWeight_def]
  symm
  refine Finset.sum_bij (fun w _ ↦ s(v, w)) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Sym2.congr_right.mp h)
    (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  · exact (Set.Finite.mem_toFinset _).mpr ((G.mem_incidenceSet v w).mpr
      ((Set.Finite.mem_toFinset _).mp hw))
  · rw [Set.Finite.mem_toFinset] at he
    refine ⟨Sym2.Mem.other he.2, ?_, Sym2.other_spec he.2⟩
    rw [Set.Finite.mem_toFinset, mem_neighborSet, ← mem_edgeSet, Sym2.other_spec he.2]
    exact he.1

/-- **Weighted handshaking identity.** Summing `incidentEdgeWeight G f v` over all vertices `v`
counts every edge of `G` twice, yielding `2 * G.totalEdgeWeight f`. -/
theorem sum_incidentEdgeWeight_eq_two_mul_totalEdgeWeight (G : SimpleGraph V) (f : Sym2 V → ℝ) :
    ∑ v : V, incidentEdgeWeight G f v = 2 * G.totalEdgeWeight f := by
  classical
  have hinc : ∀ v : V, (Set.toFinite (G.incidenceSet v)).toFinset =
      (Set.toFinite G.edgeSet).toFinset.filter (fun e ↦ v ∈ e) := fun v ↦ by
    ext e; simp [incidenceSet]
  simp_rw [incidentEdgeWeight_def, hinc, Finset.sum_filter]
  rw [Finset.sum_comm, totalEdgeWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset] at he
  induction e using Sym2.ind with
  | _ u w =>
    have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ s(u, w)) = {u, w} := by ext v; simp
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair (G.ne_of_adj he)]
    ring

/-! ### Fractional Matchings -/

/-- An edge-weight function `f : Sym2 V → ℝ` is a fractional matching of `G` if `0 ≤ f e ≤ 1` for
every edge `e ∈ G.edgeSet` and `incidentEdgeWeight G f v ≤ 1` at every vertex `v : V`. -/
@[expose] def IsFractionalMatching (G : SimpleGraph V) (f : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeSet, 0 ≤ f e ∧ f e ≤ 1) ∧ ∀ v : V, incidentEdgeWeight G f v ≤ 1

@[grind =]
theorem isFractionalMatching_iff {G : SimpleGraph V} {f : Sym2 V → ℝ} :
    IsFractionalMatching G f ↔
      (∀ e ∈ G.edgeSet, 0 ≤ f e ∧ f e ≤ 1) ∧ ∀ v : V, incidentEdgeWeight G f v ≤ 1 := Iff.rfl

/-- Every edge weight of a fractional matching is nonnegative on `G.edgeSet`. -/
theorem IsFractionalMatching.nonneg {G : SimpleGraph V} {f : Sym2 V → ℝ}
    (hf : IsFractionalMatching G f) {e : Sym2 V} (he : e ∈ G.edgeSet) : 0 ≤ f e := (hf.1 e he).1

/-- Every edge weight of a fractional matching is at most `1` on `G.edgeSet`. -/
theorem IsFractionalMatching.le_one {G : SimpleGraph V} {f : Sym2 V → ℝ}
    (hf : IsFractionalMatching G f) {e : Sym2 V} (he : e ∈ G.edgeSet) : f e ≤ 1 := (hf.1 e he).2

/-- At every vertex `v`, the incident weight sum of a fractional matching is at most `1`. -/
theorem IsFractionalMatching.incidentEdgeWeight_le_one {G : SimpleGraph V} {f : Sym2 V → ℝ}
    (hf : IsFractionalMatching G f) (v : V) : incidentEdgeWeight G f v ≤ 1 := hf.2 v

/-- At every vertex `v`, the incident weight sum of a fractional matching is nonnegative. -/
theorem IsFractionalMatching.incidentEdgeWeight_nonneg {G : SimpleGraph V} {f : Sym2 V → ℝ}
    (hf : IsFractionalMatching G f) (v : V) : 0 ≤ incidentEdgeWeight G f v :=
  PaperLib.SimpleGraph.incidentEdgeWeight_nonneg fun _ he ↦ hf.nonneg (G.incidenceSet_subset v he)

@[simp] theorem isFractionalMatching_zero (G : SimpleGraph V) : IsFractionalMatching G 0 :=
  ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp⟩

@[simp] theorem isFractionalMatching_bot (f : Sym2 V → ℝ) :
    IsFractionalMatching (⊥ : SimpleGraph V) f := by simp [isFractionalMatching_iff]

/-- Every fractional matching has nonnegative total edge weight. -/
theorem IsFractionalMatching.totalEdgeWeight_nonneg {G : SimpleGraph V} {f : Sym2 V → ℝ}
    (hf : IsFractionalMatching G f) : 0 ≤ G.totalEdgeWeight f :=
  totalEdgeWeight_nonneg_of_mem_edgeSet fun _ he ↦ hf.nonneg he

/-- Twice the total edge weight of any fractional matching of `G` is at most `|V|`. -/
theorem IsFractionalMatching.two_mul_totalEdgeWeight_le_card {G : SimpleGraph V} {f : Sym2 V → ℝ}
    (hf : IsFractionalMatching G f) : 2 * G.totalEdgeWeight f ≤ Fintype.card V := by
  rw [← sum_incidentEdgeWeight_eq_two_mul_totalEdgeWeight G f]
  exact (Finset.sum_le_sum fun v _ ↦ hf.incidentEdgeWeight_le_one v).trans_eq (by simp)

/-- The total edge weight of any fractional matching of `G` is at most `|V| / 2`. -/
theorem IsFractionalMatching.totalEdgeWeight_le_half_card {G : SimpleGraph V} {f : Sym2 V → ℝ}
    (hf : IsFractionalMatching G f) : G.totalEdgeWeight f ≤ (Fintype.card V : ℝ) / 2 := by
  linarith [hf.two_mul_totalEdgeWeight_le_card]

end WeightSums

/-! ### Support Restriction and Bridge to `fractionalMatchingPolytope` -/

section SupportRestriction

variable {V : Type*}

/-- Restrict an ambient edge-weight function `f : Sym2 V → ℝ` to `G.edgeSet` by setting it to `0`
outside `G.edgeSet`. -/
@[expose] noncomputable def restrictPairWeight (G : SimpleGraph V) (f : Sym2 V → ℝ) :
    Sym2 V → ℝ :=
  fun e ↦ by classical exact if e ∈ G.edgeSet then f e else 0

theorem restrictPairWeight_def (G : SimpleGraph V) (f : Sym2 V → ℝ) :
    restrictPairWeight G f = fun e ↦ by classical exact if e ∈ G.edgeSet then f e else 0 := rfl

@[simp, grind =] theorem restrictPairWeight_of_mem {G : SimpleGraph V} {f : Sym2 V → ℝ} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : restrictPairWeight G f e = f e := by simp [restrictPairWeight, he]

@[simp, grind =] theorem restrictPairWeight_of_notMem {G : SimpleGraph V} {f : Sym2 V → ℝ}
    {e : Sym2 V} (he : e ∉ G.edgeSet) : restrictPairWeight G f e = 0 := by
  simp [restrictPairWeight, he]

@[simp] theorem restrictPairWeight_idem (G : SimpleGraph V) (f : Sym2 V → ℝ) :
    restrictPairWeight G (restrictPairWeight G f) = restrictPairWeight G f := by
  ext e; by_cases he : e ∈ G.edgeSet <;> simp [he]

@[simp] theorem totalEdgeWeight_restrictPairWeight [Finite V] (G : SimpleGraph V)
    (f : Sym2 V → ℝ) :
    G.totalEdgeWeight (restrictPairWeight G f) = G.totalEdgeWeight f :=
  totalEdgeWeight_congr fun _ he ↦ restrictPairWeight_of_mem he

section FiniteRestriction

variable [Fintype V]

@[simp] theorem incidentEdgeWeight_restrictPairWeight (G : SimpleGraph V) (f : Sym2 V → ℝ)
    (v : V) :
    incidentEdgeWeight G (restrictPairWeight G f) v = incidentEdgeWeight G f v :=
  incidentEdgeWeight_congr fun _ he ↦ restrictPairWeight_of_mem (G.incidenceSet_subset v he)

@[simp] theorem isFractionalMatching_restrictPairWeight_iff (G : SimpleGraph V) (f : Sym2 V → ℝ) :
    IsFractionalMatching G (restrictPairWeight G f) ↔ IsFractionalMatching G f := by
  simp only [isFractionalMatching_iff, incidentEdgeWeight_restrictPairWeight]
  exact and_congr_left' (forall₂_congr fun _ he ↦ by simp [he])

private lemma incidentEdgeWeight_eq_sum_incidenceFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → ℝ) (v : V) :
    incidentEdgeWeight G f v = ∑ e ∈ G.incidenceFinset v, f e := by
  rw [incidentEdgeWeight_def]; congr 1; ext e; simp

/-- Bridge between ambient `PaperLib.SimpleGraph.incidentEdgeWeight` and edge-subtype
`PaperLib.SimpleGraph.incidentWeightSum`
(`PaperLib.Combinatorics.SimpleGraph.FractionalBMatching.Basic`). -/
theorem incidentEdgeWeight_eq_incidentWeightSum (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (f : Sym2 V → ℝ) (v : V) :
    incidentEdgeWeight G f v = incidentWeightSum G (restrictEdgeWeight G f) v := by
  rw [incidentEdgeWeight_eq_sum_incidenceFinset, incidentWeightSum_restrictEdgeWeight]

end FiniteRestriction

section PolytopeBridge

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any vector in `G.fractionalMatchingPolytope` is a fractional matching of `G`. -/
theorem IsFractionalMatching.of_mem_fractionalMatchingPolytope {f : Sym2 V → ℝ}
    (hf : f ∈ G.fractionalMatchingPolytope) : IsFractionalMatching G f := by
  rcases mem_fractionalMatchingPolytope_iff_sum_incidenceFinset.mp hf with ⟨h0, h1, hinc⟩
  exact ⟨fun e _ ↦ ⟨h0 e, h1 e⟩,
    fun v ↦ (incidentEdgeWeight_eq_sum_incidenceFinset G f v).trans_le (hinc v)⟩

/-- An edge-weight vector `f` supported on `G.edgeSet` belongs to `G.fractionalMatchingPolytope`
if and only if `f` is a fractional matching of `G`. -/
theorem mem_fractionalMatchingPolytope_iff_isFractionalMatching {f : Sym2 V → ℝ}
    (hsupp : ∀ e ∉ G.edgeSet, f e = 0) :
    f ∈ G.fractionalMatchingPolytope ↔ IsFractionalMatching G f := by
  rw [mem_fractionalMatchingPolytope_iff_sum_incidenceFinset, isFractionalMatching_iff]
  simp_rw [← incidentEdgeWeight_eq_sum_incidenceFinset G f]
  refine ⟨fun ⟨h0, h1, hinc⟩ ↦ ⟨fun e _ ↦ ⟨h0 e, h1 e⟩, hinc⟩, fun ⟨he, hinc⟩ ↦ ⟨?_, ?_, hinc⟩⟩
  · intro e; by_cases hmem : e ∈ G.edgeSet; · exact (he e hmem).1
    rw [hsupp e hmem]
  · intro e; by_cases hmem : e ∈ G.edgeSet; · exact (he e hmem).2
    rw [hsupp e hmem]; exact zero_le_one

/-- Restricting `f` to `G.edgeSet` lands in `G.fractionalMatchingPolytope` if and only if `f` is a
fractional matching of `G`. -/
theorem restrictPairWeight_mem_fractionalMatchingPolytope_iff (f : Sym2 V → ℝ) :
    restrictPairWeight G f ∈ G.fractionalMatchingPolytope ↔ IsFractionalMatching G f := by
  rw [mem_fractionalMatchingPolytope_iff_isFractionalMatching
    (fun _ he ↦ restrictPairWeight_of_notMem he), isFractionalMatching_restrictPairWeight_iff]

end PolytopeBridge

private lemma continuous_finset_apply_sum {ι : Type*} (s : Finset ι) :
    Continuous (fun f : ι → ℝ ↦ ∑ e ∈ s, f e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simpa [Finset.sum_insert ha, Pi.add_def] using (continuous_apply a).add ih

section PolytopeTopology

variable [Fintype V] [DecidableEq V]

/-- `G.fractionalMatchingPolytope` is nonempty (witnessed by `0`). -/
theorem nonempty_fractionalMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.fractionalMatchingPolytope.Nonempty :=
  ⟨0, (mem_fractionalMatchingPolytope_iff_isFractionalMatching fun _ _ ↦ rfl).mpr
    (isFractionalMatching_zero G)⟩

/-- `G.fractionalMatchingPolytope` is compact in `Sym2 V → ℝ`. -/
theorem isCompact_fractionalMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCompact G.fractionalMatchingPolytope := by
  have hsub : G.fractionalMatchingPolytope ⊆
      Set.univ.pi (fun _ : Sym2 V ↦ Set.Icc (0 : ℝ) 1) := by
    intro f hf e _
    rcases mem_fractionalMatchingPolytope_iff_sum_incidenceFinset.mp hf with ⟨h0, h1, _⟩
    exact ⟨h0 e, h1 e⟩
  have hclosed : IsClosed G.fractionalMatchingPolytope := by
    have heq : G.fractionalMatchingPolytope =
        (⋂ e : Sym2 V, {f : Sym2 V → ℝ | 0 ≤ f e}) ∩
        (⋂ e : Sym2 V, {f : Sym2 V → ℝ | f e ≤ 1}) ∩
        (⋂ v : V, {f : Sym2 V → ℝ | ∑ e ∈ G.incidenceFinset v, f e ≤ 1}) := by
      ext f
      simp only [mem_fractionalMatchingPolytope_iff_sum_incidenceFinset, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
    rw [heq]
    refine ((isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)).inter
      (isClosed_iInter fun e ↦ isClosed_le (continuous_apply e) continuous_const)).inter
      (isClosed_iInter fun v ↦
        isClosed_le (continuous_finset_apply_sum (G.incidenceFinset v)) continuous_const)
  exact (isCompact_univ_pi fun _ : Sym2 V ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

end PolytopeTopology

end SupportRestriction

/-! ### 2. Fractional Matching Number and Fractional Perfect Matchings -/

section FractionalMatchingNumber

variable {V : Type*} [Fintype V]

/-- The fractional matching number $\alpha_f(G)$ of a finite simple graph `G`: the supremum of
`G.totalEdgeWeight f` over all fractional matchings `f` of `G`. -/
@[expose] noncomputable def fractionalMatchingNumber (G : SimpleGraph V) : ℝ :=
  sSup (G.totalEdgeWeight '' {f : Sym2 V → ℝ | IsFractionalMatching G f})

theorem fractionalMatchingNumber_def (G : SimpleGraph V) :
    fractionalMatchingNumber G =
      sSup (G.totalEdgeWeight '' {f : Sym2 V → ℝ | IsFractionalMatching G f}) := rfl

/-- The set of total edge weights of fractional matchings of `G` is nonempty (witnessed by `0`). -/
theorem nonempty_totalEdgeWeight_isFractionalMatching (G : SimpleGraph V) :
    (G.totalEdgeWeight '' {f : Sym2 V → ℝ | IsFractionalMatching G f}).Nonempty :=
  ⟨0, 0, isFractionalMatching_zero G, G.totalEdgeWeight_zero⟩

/-- The set of total edge weights of fractional matchings of `G` is bounded above by `|V| / 2`. -/
theorem bddAbove_totalEdgeWeight_isFractionalMatching (G : SimpleGraph V) :
    BddAbove (G.totalEdgeWeight '' {f : Sym2 V → ℝ | IsFractionalMatching G f}) :=
  ⟨(Fintype.card V : ℝ) / 2, by rintro _ ⟨_, hf, rfl⟩; exact hf.totalEdgeWeight_le_half_card⟩

/-- Every fractional matching of `G` has total edge weight at most `fractionalMatchingNumber G`. -/
theorem IsFractionalMatching.totalEdgeWeight_le_fractionalMatchingNumber {G : SimpleGraph V}
    {f : Sym2 V → ℝ} (hf : IsFractionalMatching G f) :
    G.totalEdgeWeight f ≤ fractionalMatchingNumber G :=
  le_csSup (bddAbove_totalEdgeWeight_isFractionalMatching G) ⟨f, hf, rfl⟩

/-- Upper bound criterion for `fractionalMatchingNumber G`: if every fractional matching has total
edge weight at most `B`, then `fractionalMatchingNumber G ≤ B`. -/
theorem fractionalMatchingNumber_le_of_forall {G : SimpleGraph V} {B : ℝ}
    (hB : ∀ f : Sym2 V → ℝ, IsFractionalMatching G f → G.totalEdgeWeight f ≤ B) :
    fractionalMatchingNumber G ≤ B :=
  csSup_le (nonempty_totalEdgeWeight_isFractionalMatching G)
    (by rintro _ ⟨f, hf, rfl⟩; exact hB f hf)

/-- The supremum defining `fractionalMatchingNumber G` is attained by some fractional matching `f`
of `G`. -/
theorem exists_isFractionalMatching_totalEdgeWeight_eq (G : SimpleGraph V) :
    ∃ f : Sym2 V → ℝ,
      IsFractionalMatching G f ∧ G.totalEdgeWeight f = fractionalMatchingNumber G := by
  classical
  have hcont : Continuous (fun f : Sym2 V → ℝ ↦ G.totalEdgeWeight f) := by
    simpa [totalEdgeWeight_def] using
      continuous_finset_apply_sum (Set.toFinite G.edgeSet).toFinset
  obtain ⟨f, hf_mem, hf_max⟩ := (isCompact_fractionalMatchingPolytope G).exists_isMaxOn
    (nonempty_fractionalMatchingPolytope G) hcont.continuousOn
  have hf : IsFractionalMatching G f :=
    IsFractionalMatching.of_mem_fractionalMatchingPolytope hf_mem
  refine ⟨f, hf, le_antisymm hf.totalEdgeWeight_le_fractionalMatchingNumber
    (fractionalMatchingNumber_le_of_forall fun g hg ↦ ?_)⟩
  have hg_mem : restrictPairWeight G g ∈ G.fractionalMatchingPolytope :=
    (restrictPairWeight_mem_fractionalMatchingPolytope_iff g).mpr hg
  simpa [totalEdgeWeight_restrictPairWeight] using hf_max hg_mem

/-- The fractional matching number of any finite simple graph is nonnegative. -/
theorem fractionalMatchingNumber_nonneg (G : SimpleGraph V) : 0 ≤ fractionalMatchingNumber G :=
  G.totalEdgeWeight_zero ▸ (isFractionalMatching_zero G).totalEdgeWeight_le_fractionalMatchingNumber

/-- The fractional matching number of a finite simple graph on `V` is at most `|V| / 2`. -/
theorem fractionalMatchingNumber_le_half_card (G : SimpleGraph V) :
    fractionalMatchingNumber G ≤ (Fintype.card V : ℝ) / 2 :=
  fractionalMatchingNumber_le_of_forall fun _ hf ↦ hf.totalEdgeWeight_le_half_card

@[simp]
theorem fractionalMatchingNumber_bot : fractionalMatchingNumber (⊥ : SimpleGraph V) = 0 :=
  le_antisymm (fractionalMatchingNumber_le_of_forall fun _ _ ↦ by simp [totalEdgeWeight_bot])
    (fractionalMatchingNumber_nonneg _)

/-- Any single edge `G.Adj u v` certifies `1 ≤ fractionalMatchingNumber G` via its indicator
fractional matching. -/
theorem one_le_fractionalMatchingNumber_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    1 ≤ fractionalMatchingNumber G := by
  classical
  let f : Sym2 V → ℝ := fun e ↦ if e = s(u, v) then 1 else 0
  have hf : IsFractionalMatching G f := by
    refine ⟨fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num, fun w ↦ ?_⟩
    rw [incidentEdgeWeight_def]; dsimp [f]; rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have hsum : G.totalEdgeWeight f = 1 := by simp [totalEdgeWeight_def, f, h]
  exact hsum ▸ hf.totalEdgeWeight_le_fractionalMatchingNumber

/-- Every finite simple graph with at least one edge has fractional matching number at least `1`. -/
theorem one_le_fractionalMatchingNumber_of_ne_bot {G : SimpleGraph V} (h : G ≠ ⊥) :
    1 ≤ fractionalMatchingNumber G := by
  obtain ⟨e, he⟩ := edgeSet_nonempty.mpr h
  induction e using Sym2.ind with | _ _ _ => exact one_le_fractionalMatchingNumber_of_adj he

/-- The fractional matching number of `G` vanishes if and only if `G` is edgeless (`G = ⊥`). -/
@[simp]
theorem fractionalMatchingNumber_eq_zero_iff {G : SimpleGraph V} :
    fractionalMatchingNumber G = 0 ↔ G = ⊥ :=
  ⟨fun h0 ↦ by by_contra hne; linarith [one_le_fractionalMatchingNumber_of_ne_bot hne],
   fun hbot ↦ hbot ▸ fractionalMatchingNumber_bot⟩

/-! ### Fractional Perfect Matchings -/

/-- Ambient `Sym2 V → ℝ` fractional perfect matching predicate requiring only `[Fintype V]`
(without `[Fintype G.edgeSet]`): `f` is a fractional matching of `G` with total edge weight
`|V| / 2`. -/
@[expose] def IsFractionalPerfectMatching (G : SimpleGraph V) (f : Sym2 V → ℝ) : Prop :=
  IsFractionalMatching G f ∧ G.totalEdgeWeight f = (Fintype.card V : ℝ) / 2

@[grind =]
theorem isFractionalPerfectMatching_iff {G : SimpleGraph V} {f : Sym2 V → ℝ} :
    IsFractionalPerfectMatching G f ↔
      IsFractionalMatching G f ∧ G.totalEdgeWeight f = (Fintype.card V : ℝ) / 2 := Iff.rfl

/-- Every fractional perfect matching is a fractional matching. -/
theorem IsFractionalPerfectMatching.isFractionalMatching {G : SimpleGraph V} {f : Sym2 V → ℝ}
    (hf : IsFractionalPerfectMatching G f) : IsFractionalMatching G f := hf.1

/-- Total edge weight of a fractional perfect matching equals `|V| / 2`. -/
theorem IsFractionalPerfectMatching.totalEdgeWeight_eq {G : SimpleGraph V} {f : Sym2 V → ℝ}
    (hf : IsFractionalPerfectMatching G f) : G.totalEdgeWeight f = (Fintype.card V : ℝ) / 2 := hf.2

/-- Existence of a fractional perfect matching forces `fractionalMatchingNumber G = |V| / 2`. -/
theorem IsFractionalPerfectMatching.fractionalMatchingNumber_eq {G : SimpleGraph V}
    {f : Sym2 V → ℝ} (hf : IsFractionalPerfectMatching G f) :
    fractionalMatchingNumber G = (Fintype.card V : ℝ) / 2 :=
  le_antisymm (fractionalMatchingNumber_le_half_card G)
    (hf.totalEdgeWeight_eq ▸ hf.isFractionalMatching.totalEdgeWeight_le_fractionalMatchingNumber)

/-- `G` admits a fractional perfect matching if and only if
`fractionalMatchingNumber G = |V| / 2`. -/
theorem exists_isFractionalPerfectMatching_iff_fractionalMatchingNumber_eq (G : SimpleGraph V) :
    (∃ f : Sym2 V → ℝ, IsFractionalPerfectMatching G f) ↔
      fractionalMatchingNumber G = (Fintype.card V : ℝ) / 2 := by
  refine ⟨fun ⟨_, hf⟩ ↦ hf.fractionalMatchingNumber_eq, fun hcard ↦ ?_⟩
  obtain ⟨f, hf, htot⟩ := exists_isFractionalMatching_totalEdgeWeight_eq G
  exact ⟨f, hf, htot.trans hcard⟩

/-- `f` is a fractional perfect matching of `G` if and only if `f` attains
`fractionalMatchingNumber G` and `fractionalMatchingNumber G = |V| / 2`. -/
theorem isFractionalPerfectMatching_iff_eq_fractionalMatchingNumber {G : SimpleGraph V}
    {f : Sym2 V → ℝ} :
    IsFractionalPerfectMatching G f ↔
      IsFractionalMatching G f ∧
      G.totalEdgeWeight f = fractionalMatchingNumber G ∧
      fractionalMatchingNumber G = (Fintype.card V : ℝ) / 2 :=
  ⟨fun hf ↦ ⟨hf.1, hf.2.trans hf.fractionalMatchingNumber_eq.symm, hf.fractionalMatchingNumber_eq⟩,
   fun ⟨hf, h1, h2⟩ ↦ ⟨hf, h1.trans h2⟩⟩

/-- `f` is a fractional perfect matching of `G` if and only if `f` is a fractional matching of `G`
saturating every vertex (`incidentEdgeWeight G f v = 1` for all `v : V`). -/
theorem isFractionalPerfectMatching_iff_forall_incidentEdgeWeight_eq_one {G : SimpleGraph V}
    {f : Sym2 V → ℝ} :
    IsFractionalPerfectMatching G f ↔
      IsFractionalMatching G f ∧ ∀ v : V, incidentEdgeWeight G f v = 1 := by
  refine ⟨fun ⟨hf, htot⟩ ↦ ⟨hf, fun v ↦ ?_⟩, fun ⟨hf, hsat⟩ ↦ ⟨hf, ?_⟩⟩
  · have hsum : ∑ u : V, (1 - incidentEdgeWeight G f u) = 0 := by
      rw [Finset.sum_sub_distrib, sum_incidentEdgeWeight_eq_two_mul_totalEdgeWeight G f, htot]
      simp; ring
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      sub_nonneg.mpr (hf.incidentEdgeWeight_le_one u)).mp hsum v (Finset.mem_univ v)
    linarith
  · have h2 := sum_incidentEdgeWeight_eq_two_mul_totalEdgeWeight G f
    simp only [hsat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
    linarith

/-- Bridge between ambient `PaperLib.SimpleGraph.IsFractionalPerfectMatching` (`Sym2 V → ℝ`,
requiring only `[Fintype V]`) and `SimpleGraph.IsFractionalPerfectMatching` (`G.edgeSet → ℝ`,
`PaperLib.Combinatorics.GraphFactor.FractionalMatching`). -/
theorem isFractionalPerfectMatching_iff_restrictEdgeWeight
    (G : SimpleGraph V) [Fintype G.edgeSet] (f : Sym2 V → ℝ) :
    IsFractionalPerfectMatching G f ↔
      _root_.SimpleGraph.IsFractionalPerfectMatching G (restrictEdgeWeight G f) := by
  classical
  have hsum : ∀ v : V,
      (∑ e : G.edgeSet,
        @ite ℝ (v ∈ (e : Sym2 V)) (Classical.propDecidable _)
          (restrictEdgeWeight G f e) 0) =
      incidentEdgeWeight G f v := fun v ↦ by
    have h1 :
        (∑ e : G.edgeSet,
          @ite ℝ (v ∈ (e : Sym2 V)) (Classical.propDecidable _)
          (restrictEdgeWeight G f e) 0) =
        ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)), f e.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [restrictEdgeWeight_apply]
    rw [h1, incidentEdgeWeight_def]
    refine Finset.sum_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ?_) (fun _ _ ↦ rfl)
    · exact (Set.Finite.mem_toFinset _).mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
    · have he' := (Set.Finite.mem_toFinset _).mp he
      exact ⟨⟨e, he'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩, rfl⟩
  rw [isFractionalPerfectMatching_iff_forall_incidentEdgeWeight_eq_one,
    _root_.SimpleGraph.isFractionalPerfectMatching_iff]
  simp_rw [hsum]
  exact ⟨fun ⟨hf, hsat⟩ ↦ ⟨fun e ↦ hf.1 e.1 e.2, hsat⟩,
    fun ⟨he, hsat⟩ ↦ ⟨⟨fun e hee ↦ he ⟨e, hee⟩, fun v ↦ (hsat v).le⟩, hsat⟩⟩

end FractionalMatchingNumber

/-! ### 3. Graph Operations, Integral Matching Bridge, and Exact Evaluations -/

section GraphOperations

variable {V W : Type*}

/-- Pushing forward a fractional matching `f` of `H` along a graph copy `φ : Copy H G` yields a
fractional matching of `G` with the same total edge weight. -/
theorem Copy.exists_isFractionalMatching_eq [Fintype V] [Fintype W] {H : SimpleGraph W}
    {G : SimpleGraph V} (φ : Copy H G) {f : Sym2 W → ℝ} (hf : IsFractionalMatching H f) :
    ∃ g : Sym2 V → ℝ, IsFractionalMatching G g ∧ G.totalEdgeWeight g = H.totalEdgeWeight f := by
  classical
  let g : Sym2 V → ℝ := fun e' ↦
    if h : ∃ e ∈ H.edgeSet, Sym2.map φ e = e' then f h.choose else 0
  have hφ_inj : Function.Injective ⇑φ := φ.injective
  have hinj : Function.Injective (Sym2.map φ) := Sym2.map.injective hφ_inj
  have hg_map : ∀ {e : Sym2 W}, e ∈ H.edgeSet → g (Sym2.map φ e) = f e := fun {e} he ↦ by
    have hex : ∃ e₀ ∈ H.edgeSet, Sym2.map φ e₀ = Sym2.map φ e := ⟨e, he, rfl⟩
    have heq : hex.choose = e := hinj hex.choose_spec.2
    simp only [g, hex, ↓reduceDIte, heq]
  have hmap_edge : ∀ {e : Sym2 W}, e ∈ H.edgeSet → Sym2.map φ e ∈ G.edgeSet := fun {e} he ↦ by
    induction e using Sym2.ind with | _ _ _ => exact φ.toHom.map_adj he
  have htot : G.totalEdgeWeight g = H.totalEdgeWeight f := by
    rw [totalEdgeWeight_def, totalEdgeWeight_def]
    have hsub : (Set.toFinite H.edgeSet).toFinset.image (Sym2.map φ) ⊆
        (Set.toFinite G.edgeSet).toFinset := fun e' he' ↦ by
      rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      exact (Set.Finite.mem_toFinset _).mpr (hmap_edge ((Set.Finite.mem_toFinset _).mp he))
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ hab ↦ hinj hab)]
      exact Finset.sum_congr rfl fun _ he ↦ hg_map ((Set.Finite.mem_toFinset _).mp he)
    · intro e' _ hnot
      simp only [Finset.mem_image, Set.Finite.mem_toFinset, not_exists, not_and] at hnot
      have hex : ¬ ∃ e ∈ H.edgeSet, Sym2.map φ e = e' := fun ⟨e, he, hEq⟩ ↦ hnot e he hEq
      simp [g, hex]
  refine ⟨g, ⟨fun _ _ ↦ ?_, fun v ↦ ?_⟩, htot⟩
  · dsimp only [g]; split_ifs with hex
    · exact hf.1 hex.choose hex.choose_spec.1
    · exact ⟨le_rfl, zero_le_one⟩
  · by_cases hv : v ∈ Set.range φ
    · rcases hv with ⟨u, rfl⟩
      suffices hinc_eq : incidentEdgeWeight G g (φ u) = incidentEdgeWeight H f u by
        exact hinc_eq ▸ hf.incidentEdgeWeight_le_one u
      rw [incidentEdgeWeight_eq_sum_neighborSet, incidentEdgeWeight_eq_sum_neighborSet]
      have hsub : (Set.toFinite (H.neighborSet u)).toFinset.image ⇑φ ⊆
          (Set.toFinite (G.neighborSet (φ u))).toFinset := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
        exact (Set.Finite.mem_toFinset _).mpr (φ.toHom.map_adj ((Set.Finite.mem_toFinset _).mp hw))
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun _ _ _ _ hab ↦ hφ_inj hab)]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hadj : H.Adj u w := (Set.Finite.mem_toFinset _).mp hw
        exact hg_map (e := s(u, w)) hadj
      · intro x _ hnot
        simp only [Finset.mem_image, Set.Finite.mem_toFinset, not_exists, not_and] at hnot
        have hex : ¬ ∃ e ∈ H.edgeSet, Sym2.map φ e = s(φ u, x) := by
          rintro ⟨e, he, hEq⟩
          induction e using Sym2.ind with
          | _ a b =>
            rcases Sym2.eq_iff.mp hEq with ⟨ha, rfl⟩ | ⟨rfl, hb⟩
            · cases hφ_inj ha; exact hnot b he rfl
            · cases hφ_inj hb; exact hnot a he.symm rfl
        simp [g, hex]
    · have hzero : incidentEdgeWeight G g v = 0 := by
        rw [incidentEdgeWeight_eq_sum_neighborSet]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hex : ¬ ∃ e ∈ H.edgeSet, Sym2.map φ e = s(v, x) := by
          rintro ⟨e, _, hEq⟩
          have hmem : v ∈ Sym2.map φ e := hEq ▸ Sym2.mem_mk_left v x
          rcases Sym2.mem_map.mp hmem with ⟨u, _, rfl⟩
          exact hv ⟨u, rfl⟩
        simp [g, hex]
      linarith

/-- Subgraph containment (`H ⊑ G`) is monotone for
`PaperLib.SimpleGraph.fractionalMatchingNumber`. -/
theorem IsContained.fractionalMatchingNumber_le [Fintype V] [Fintype W] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : H ⊑ G) :
    fractionalMatchingNumber H ≤ fractionalMatchingNumber G := by
  obtain ⟨φ⟩ := h
  refine fractionalMatchingNumber_le_of_forall fun f hf ↦ ?_
  obtain ⟨g, hg, heq⟩ := Copy.exists_isFractionalMatching_eq φ hf
  exact heq ▸ hg.totalEdgeWeight_le_fractionalMatchingNumber

/-- Spanning-subgraph monotonicity of `PaperLib.SimpleGraph.fractionalMatchingNumber`. -/
theorem fractionalMatchingNumber_mono [Fintype V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    fractionalMatchingNumber G₁ ≤ fractionalMatchingNumber G₂ :=
  IsContained.fractionalMatchingNumber_le (IsContained.of_le h)

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.fractionalMatchingNumber`. -/
theorem Iso.fractionalMatchingNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    fractionalMatchingNumber G = fractionalMatchingNumber H :=
  le_antisymm (IsContained.fractionalMatchingNumber_le ⟨e.toCopy⟩)
    (IsContained.fractionalMatchingNumber_le ⟨e.symm.toCopy⟩)

/-- Every fractional matching of an induced subgraph `G.induce s` extends to a fractional matching
of `G` with the same total edge weight. -/
theorem exists_isFractionalMatching_of_induce [Fintype V] (G : SimpleGraph V) (s : Set V)
    [Fintype s] {f : Sym2 s → ℝ} (hf : IsFractionalMatching (G.induce s) f) :
    ∃ g : Sym2 V → ℝ,
      IsFractionalMatching G g ∧ G.totalEdgeWeight g = (G.induce s).totalEdgeWeight f :=
  Copy.exists_isFractionalMatching_eq (Copy.induce G s) hf

/-- Passing to an induced subgraph does not increase
`PaperLib.SimpleGraph.fractionalMatchingNumber`. -/
theorem fractionalMatchingNumber_induce_le [Fintype V] (G : SimpleGraph V) (s : Set V)
    [Fintype s] :
    fractionalMatchingNumber (G.induce s) ≤ fractionalMatchingNumber G :=
  IsContained.fractionalMatchingNumber_le ⟨Copy.induce G s⟩

/-! ### Disjoint Union (`G ⊕g H`) -/

private lemma incidentEdgeWeight_sum_inl [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (f : Sym2 (V ⊕ W) → ℝ) (v : V) :
    incidentEdgeWeight (G ⊕g H) f (.inl v) =
      incidentEdgeWeight G (fun e ↦ f (Sym2.map Sum.inl e)) v := by
  rw [incidentEdgeWeight_eq_sum_neighborSet, incidentEdgeWeight_eq_sum_neighborSet]
  have hnb : (Set.toFinite ((G ⊕g H).neighborSet (.inl v))).toFinset =
      (Set.toFinite (G.neighborSet v)).toFinset.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; cases x <;> simp
  rw [hnb, Finset.sum_map]; rfl

private lemma incidentEdgeWeight_sum_inr [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (f : Sym2 (V ⊕ W) → ℝ) (w : W) :
    incidentEdgeWeight (G ⊕g H) f (.inr w) =
      incidentEdgeWeight H (fun e ↦ f (Sym2.map Sum.inr e)) w := by
  rw [incidentEdgeWeight_eq_sum_neighborSet, incidentEdgeWeight_eq_sum_neighborSet]
  have hnb : (Set.toFinite ((G ⊕g H).neighborSet (.inr w))).toFinset =
      (Set.toFinite (H.neighborSet w)).toFinset.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x <;> simp
  rw [hnb, Finset.sum_map]; rfl

private lemma totalEdgeWeight_sum_decomp [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) (f : Sym2 (V ⊕ W) → ℝ) :
    (G ⊕g H).totalEdgeWeight f =
      G.totalEdgeWeight (fun e ↦ f (Sym2.map Sum.inl e)) +
      H.totalEdgeWeight (fun e ↦ f (Sym2.map Sum.inr e)) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  have h2 := sum_incidentEdgeWeight_eq_two_mul_totalEdgeWeight (G ⊕g H) f
  rw [Fintype.sum_sum_type] at h2
  simp_rw [incidentEdgeWeight_sum_inl, incidentEdgeWeight_sum_inr,
    sum_incidentEdgeWeight_eq_two_mul_totalEdgeWeight] at h2
  linarith

/-- Additivity of `PaperLib.SimpleGraph.fractionalMatchingNumber` over disjoint unions
`G ⊕g H`. -/
theorem fractionalMatchingNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    fractionalMatchingNumber (G ⊕g H) =
      fractionalMatchingNumber G + fractionalMatchingNumber H := by
  refine le_antisymm ?_ ?_
  · refine fractionalMatchingNumber_le_of_forall fun f hf ↦ ?_
    let fG : Sym2 V → ℝ := fun e ↦ f (Sym2.map Sum.inl e)
    let fH : Sym2 W → ℝ := fun e ↦ f (Sym2.map Sum.inr e)
    have hfG : IsFractionalMatching G fG := ⟨fun e he ↦ hf.1 (Sym2.map Sum.inl e)
      (by induction e using Sym2.ind with | _ _ _ => exact he),
      fun v ↦ (incidentEdgeWeight_sum_inl G H f v) ▸ hf.incidentEdgeWeight_le_one (.inl v)⟩
    have hfH : IsFractionalMatching H fH := ⟨fun e he ↦ hf.1 (Sym2.map Sum.inr e)
      (by induction e using Sym2.ind with | _ _ _ => exact he),
      fun w ↦ (incidentEdgeWeight_sum_inr G H f w) ▸ hf.incidentEdgeWeight_le_one (.inr w)⟩
    rw [totalEdgeWeight_sum_decomp]
    exact add_le_add hfG.totalEdgeWeight_le_fractionalMatchingNumber
      hfH.totalEdgeWeight_le_fractionalMatchingNumber
  · have hpair : ∀ (fG : Sym2 V → ℝ) (fH : Sym2 W → ℝ),
        IsFractionalMatching G fG → IsFractionalMatching H fH →
        G.totalEdgeWeight fG + H.totalEdgeWeight fH ≤ fractionalMatchingNumber (G ⊕g H) := by
      intro fG fH hfG hfH
      let pairFn : (V ⊕ W) → (V ⊕ W) → ℝ
        | .inl v₁, .inl v₂ => fG s(v₁, v₂)
        | .inr w₁, .inr w₂ => fH s(w₁, w₂)
        | _, _ => 0
      have hsymm : ∀ x y : V ⊕ W, pairFn x y = pairFn y x := by
        rintro (v₁ | w₁) (v₂ | w₂) <;> simp [pairFn, Sym2.eq_swap]
      let f : Sym2 (V ⊕ W) → ℝ := Sym2.lift ⟨pairFn, hsymm⟩
      have hf_inl : (fun e ↦ f (Sym2.map Sum.inl e)) = fG := by
        ext e; induction e using Sym2.ind with | _ _ _ => rfl
      have hf_inr : (fun e ↦ f (Sym2.map Sum.inr e)) = fH := by
        ext e; induction e using Sym2.ind with | _ _ _ => rfl
      have hf : IsFractionalMatching (G ⊕g H) f := by
        refine ⟨fun e he ↦ ?_, ?_⟩
        · induction e using Sym2.ind with
          | _ x y =>
            cases x <;> cases y
            · exact hfG.1 _ he
            · simp at he
            · simp at he
            · exact hfH.1 _ he
        · rintro (v | w)
          · rw [incidentEdgeWeight_sum_inl, hf_inl]; exact hfG.incidentEdgeWeight_le_one v
          · rw [incidentEdgeWeight_sum_inr, hf_inr]; exact hfH.incidentEdgeWeight_le_one w
      have htot : (G ⊕g H).totalEdgeWeight f = G.totalEdgeWeight fG + H.totalEdgeWeight fH := by
        rw [totalEdgeWeight_sum_decomp, hf_inl, hf_inr]
      exact htot ▸ hf.totalEdgeWeight_le_fractionalMatchingNumber
    have hG_le : ∀ fH : Sym2 W → ℝ, IsFractionalMatching H fH →
        H.totalEdgeWeight fH ≤
          fractionalMatchingNumber (G ⊕g H) - fractionalMatchingNumber G := fun fH hfH ↦ by
      have h1 : fractionalMatchingNumber G ≤
          fractionalMatchingNumber (G ⊕g H) - H.totalEdgeWeight fH :=
        fractionalMatchingNumber_le_of_forall fun fG hfG ↦
          le_sub_iff_add_le.mpr (hpair fG fH hfG hfH)
      linarith
    linarith [fractionalMatchingNumber_le_of_forall hG_le]

@[simp]
theorem fractionalMatchingNumber_sum_bot_right [Fintype V] [Fintype W] (G : SimpleGraph V) :
    fractionalMatchingNumber (G ⊕g (⊥ : SimpleGraph W)) = fractionalMatchingNumber G := by
  simp [fractionalMatchingNumber_sum]

@[simp]
theorem fractionalMatchingNumber_sum_bot_left [Fintype V] [Fintype W] (H : SimpleGraph W) :
    fractionalMatchingNumber ((⊥ : SimpleGraph V) ⊕g H) = fractionalMatchingNumber H := by
  simp [fractionalMatchingNumber_sum]

end GraphOperations

/-! ### Integral Matching Bridge (`Subgraph.IsMatching`) -/

section IntegralMatchingBridge

variable {V : Type*}

/-- The `{0, 1}`-valued edge-weight indicator of a subgraph `M : G.Subgraph`, assigning `1` to
edges in `M.edgeSet` and `0` elsewhere. -/
@[expose] noncomputable def Subgraph.edgeIndicator {G : SimpleGraph V} (M : G.Subgraph) :
    Sym2 V → ℝ :=
  fun e ↦ by classical exact if e ∈ M.edgeSet then 1 else 0

theorem Subgraph.edgeIndicator_def {G : SimpleGraph V} (M : G.Subgraph) :
    Subgraph.edgeIndicator M = fun e ↦ by classical exact if e ∈ M.edgeSet then 1 else 0 := rfl

@[simp, grind =]
theorem Subgraph.edgeIndicator_of_mem {G : SimpleGraph V} {M : G.Subgraph} {e : Sym2 V}
    (he : e ∈ M.edgeSet) : Subgraph.edgeIndicator M e = 1 := by
  simp [Subgraph.edgeIndicator, he]

@[simp, grind =]
theorem Subgraph.edgeIndicator_of_notMem {G : SimpleGraph V} {M : G.Subgraph} {e : Sym2 V}
    (he : e ∉ M.edgeSet) : Subgraph.edgeIndicator M e = 0 := by
  simp [Subgraph.edgeIndicator, he]

/-- The total edge weight of `Subgraph.edgeIndicator M` in `G` equals the cardinality of
`M.edgeSet`. -/
@[simp]
theorem Subgraph.totalEdgeWeight_edgeIndicator [Finite V] {G : SimpleGraph V} (M : G.Subgraph) :
    G.totalEdgeWeight (Subgraph.edgeIndicator M) =
      ((Set.toFinite M.edgeSet).toFinset.card : ℝ) := by
  rw [totalEdgeWeight_def]
  have hsub : (Set.toFinite M.edgeSet).toFinset ⊆ (Set.toFinite G.edgeSet).toFinset := fun _ he ↦
    (Set.Finite.mem_toFinset _).mpr (M.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he))
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_congr rfl fun _ he ↦
      Subgraph.edgeIndicator_of_mem ((Set.Finite.mem_toFinset _).mp he)]; simp
  · exact fun _ _ hnot ↦ Subgraph.edgeIndicator_of_notMem fun hm ↦
      hnot ((Set.Finite.mem_toFinset _).mpr hm)

section FiniteMatching

variable [Fintype V] {G : SimpleGraph V}

private lemma Subgraph.IsMatching.incidentEdgeWeight_edgeIndicator_of_mem {M : G.Subgraph}
    (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) :
    incidentEdgeWeight G (Subgraph.edgeIndicator M) v = 1 := by
  obtain ⟨w, hvw, huniq⟩ := hM hv
  rw [incidentEdgeWeight_eq_sum_neighborSet]
  have hw_mem : w ∈ (Set.toFinite (G.neighborSet v)).toFinset :=
    (Set.Finite.mem_toFinset _).mpr (M.adj_sub hvw)
  rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hw_mem)]
  · rw [Finset.sum_singleton]; exact Subgraph.edgeIndicator_of_mem hvw
  · intro u _ hu; rw [Finset.mem_singleton] at hu
    exact Subgraph.edgeIndicator_of_notMem fun hvu ↦ hu (huniq u hvu)

private lemma Subgraph.incidentEdgeWeight_edgeIndicator_of_notMem (M : G.Subgraph) {v : V}
    (hv : v ∉ M.verts) :
    incidentEdgeWeight G (Subgraph.edgeIndicator M) v = 0 := by
  rw [incidentEdgeWeight_eq_sum_neighborSet]
  exact Finset.sum_eq_zero fun _ _ ↦
    Subgraph.edgeIndicator_of_notMem fun hvw ↦ hv (M.edge_vert hvw)

/-- The edge indicator of any subgraph matching `M` of `G` is a fractional matching of `G`. -/
theorem Subgraph.IsMatching.isFractionalMatching_edgeIndicator {M : G.Subgraph}
    (hM : M.IsMatching) : IsFractionalMatching G (Subgraph.edgeIndicator M) := by
  refine ⟨fun e _ ↦ by by_cases he : e ∈ M.edgeSet <;> simp [he], fun v ↦ ?_⟩
  by_cases hv : v ∈ M.verts
  · rw [Subgraph.IsMatching.incidentEdgeWeight_edgeIndicator_of_mem hM hv]
  · rw [Subgraph.incidentEdgeWeight_edgeIndicator_of_notMem M hv]; exact zero_le_one

/-- Every integral subgraph matching `M` of `G` has edge count at most
`fractionalMatchingNumber G`. -/
theorem Subgraph.IsMatching.card_edgeSet_le_fractionalMatchingNumber {M : G.Subgraph}
    (hM : M.IsMatching) :
    ((Set.toFinite M.edgeSet).toFinset.card : ℝ) ≤ fractionalMatchingNumber G := by
  rw [← Subgraph.totalEdgeWeight_edgeIndicator M]
  exact (Subgraph.IsMatching.isFractionalMatching_edgeIndicator
    hM).totalEdgeWeight_le_fractionalMatchingNumber

/-- The edge indicator of an integral perfect matching `M` of `G` is a fractional perfect matching
of `G`. -/
theorem Subgraph.IsPerfectMatching.isFractionalPerfectMatching_edgeIndicator {M : G.Subgraph}
    (hM : M.IsPerfectMatching) : IsFractionalPerfectMatching G (Subgraph.edgeIndicator M) := by
  rw [isFractionalPerfectMatching_iff_forall_incidentEdgeWeight_eq_one]
  exact ⟨Subgraph.IsMatching.isFractionalMatching_edgeIndicator hM.1,
    fun v ↦ Subgraph.IsMatching.incidentEdgeWeight_edgeIndicator_of_mem hM.1 (hM.2 v)⟩

/-- Any graph admitting an integral perfect matching has fractional matching number `|V| / 2`. -/
theorem Subgraph.IsPerfectMatching.fractionalMatchingNumber_eq {M : G.Subgraph}
    (hM : M.IsPerfectMatching) : fractionalMatchingNumber G = (Fintype.card V : ℝ) / 2 :=
  (Subgraph.IsPerfectMatching.isFractionalPerfectMatching_edgeIndicator
    hM).fractionalMatchingNumber_eq

end FiniteMatching

/-- For any subgraph matching `M` of `G` on a finite vertex type, twice the number of edges of `M`
equals the number of vertices in `M.verts`. -/
theorem Subgraph.IsMatching.two_mul_card_edgeSet_eq_card_verts [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    2 * (Set.toFinite M.edgeSet).toFinset.card = (Set.toFinite M.verts).toFinset.card := by
  cases nonempty_fintype V
  have hreal : (2 * (Set.toFinite M.edgeSet).toFinset.card : ℝ) =
      ((Set.toFinite M.verts).toFinset.card : ℝ) := by
    rw [← Subgraph.totalEdgeWeight_edgeIndicator M,
      ← sum_incidentEdgeWeight_eq_two_mul_totalEdgeWeight G (Subgraph.edgeIndicator M)]
    rw [← Finset.sum_subset (Finset.subset_univ (Set.toFinite M.verts).toFinset)]
    · rw [Finset.sum_congr rfl fun _ hv ↦
        Subgraph.IsMatching.incidentEdgeWeight_edgeIndicator_of_mem hM
          ((Set.Finite.mem_toFinset _).mp hv)]
      simp
    · exact fun _ _ hv ↦ Subgraph.incidentEdgeWeight_edgeIndicator_of_notMem M fun hm ↦
        hv ((Set.Finite.mem_toFinset _).mpr hm)
  exact_mod_cast hreal

end IntegralMatchingBridge

/-! ### Exact Evaluations on Classical Graph Families -/

section ExactEvaluations

variable {V W : Type*}

private lemma fractionalMatchingNumber_eq_half_card_of_neighborSet_card [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d)
    (hreg : ∀ v : V, (Set.toFinite (G.neighborSet v)).toFinset.card = d) :
    fractionalMatchingNumber G = (Fintype.card V : ℝ) / 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let f : Sym2 V → ℝ := fun _ ↦ 1 / (d : ℝ)
  have hinc : ∀ v : V, incidentEdgeWeight G f v = 1 := fun v ↦ by
    rw [incidentEdgeWeight_eq_sum_neighborSet, Finset.sum_const, hreg v, nsmul_eq_mul,
      mul_one_div_cancel hd_pos.ne']
  have hf_perf : IsFractionalPerfectMatching G f :=
    isFractionalPerfectMatching_iff_forall_incidentEdgeWeight_eq_one.mpr
      ⟨⟨fun _ _ ↦ ⟨by positivity, div_le_one_of_le₀ hd_ge (by positivity)⟩, fun v ↦ (hinc v).le⟩,
        hinc⟩
  exact hf_perf.fractionalMatchingNumber_eq

/-- For `n ≥ 3`, the cycle graph `cycleGraph n` has fractional matching number `n / 2`. -/
theorem fractionalMatchingNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    fractionalMatchingNumber (cycleGraph n) = (n : ℝ) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simpa using fractionalMatchingNumber_eq_half_card_of_neighborSet_card (G := cycleGraph (k + 3))
    (d := 2) (by omega) fun v ↦ by
      have hfin : (Set.toFinite ((cycleGraph (k + 3)).neighborSet v)).toFinset =
          (cycleGraph (k + 3)).neighborFinset v := by ext w; simp
      rw [hfin, card_neighborFinset_eq_degree, cycleGraph_degree_three_le]

/-- On `|V| ≥ 2` vertices, the complete graph `⊤ : SimpleGraph V` has fractional matching number
`(|V| : ℝ) / 2`. -/
theorem fractionalMatchingNumber_top_of_two_le [Fintype V] (hn : 2 ≤ Fintype.card V) :
    fractionalMatchingNumber (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) / 2 := by
  classical
  refine fractionalMatchingNumber_eq_half_card_of_neighborSet_card
    (d := Fintype.card V - 1) (by omega) fun v ↦ ?_
  have hfin : (Set.toFinite ((⊤ : SimpleGraph V).neighborSet v)).toFinset =
      (⊤ : SimpleGraph V).neighborFinset v := by ext w; simp
  rw [hfin, card_neighborFinset_eq_degree, complete_graph_degree]

/-- On `|V| ≤ 1` vertices, the complete graph `⊤ : SimpleGraph V` is edgeless and has fractional
matching number `0`. -/
theorem fractionalMatchingNumber_top_of_card_le_one [Fintype V] (hn : Fintype.card V ≤ 1) :
    fractionalMatchingNumber (⊤ : SimpleGraph V) = 0 := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn
  have hbot : (⊤ : SimpleGraph V) = ⊥ := by ext u v; simp [Subsingleton.elim u v]
  rw [hbot, fractionalMatchingNumber_bot]

private lemma incidentEdgeWeight_completeBipartiteGraph_inl [Fintype V] [Fintype W]
    (f : Sym2 (V ⊕ W) → ℝ) (v : V) :
    incidentEdgeWeight (completeBipartiteGraph V W) f (.inl v) =
      ∑ w : W, f s(.inl v, .inr w) := by
  rw [incidentEdgeWeight_eq_sum_neighborSet]
  have hnb : (Set.toFinite ((completeBipartiteGraph V W).neighborSet (.inl v))).toFinset =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext x; cases x <;> simp
  rw [hnb, Finset.sum_map]; rfl

private lemma incidentEdgeWeight_completeBipartiteGraph_inr [Fintype V] [Fintype W]
    (f : Sym2 (V ⊕ W) → ℝ) (w : W) :
    incidentEdgeWeight (completeBipartiteGraph V W) f (.inr w) =
      ∑ v : V, f s(.inl v, .inr w) := by
  rw [incidentEdgeWeight_eq_sum_neighborSet]
  have hnb : (Set.toFinite ((completeBipartiteGraph V W).neighborSet (.inr w))).toFinset =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by ext x; cases x <;> simp
  rw [hnb, Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp; rw [Sym2.eq_swap]

private lemma totalEdgeWeight_completeBipartiteGraph_eq_sum_inl [Fintype V] [Fintype W]
    (f : Sym2 (V ⊕ W) → ℝ) :
    (completeBipartiteGraph V W).totalEdgeWeight f =
      ∑ v : V, ∑ w : W, f s(.inl v, .inr w) := by
  have h2 := sum_incidentEdgeWeight_eq_two_mul_totalEdgeWeight (completeBipartiteGraph V W) f
  rw [Fintype.sum_sum_type] at h2
  simp_rw [incidentEdgeWeight_completeBipartiteGraph_inl,
    incidentEdgeWeight_completeBipartiteGraph_inr] at h2
  rw [Finset.sum_comm (f := fun w v ↦ f s(.inl v, .inr w))] at h2
  linarith

/-- The fractional matching number of the complete bipartite graph `completeBipartiteGraph V W`
equals `min |V| |W|`. -/
theorem fractionalMatchingNumber_completeBipartiteGraph [Fintype V] [Fintype W] :
    fractionalMatchingNumber (completeBipartiteGraph V W) =
      min (Fintype.card V : ℝ) (Fintype.card W : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine fractionalMatchingNumber_le_of_forall fun f hf ↦ ?_
    refine le_min ?_ ?_
    · rw [totalEdgeWeight_completeBipartiteGraph_eq_sum_inl]
      simp_rw [← incidentEdgeWeight_completeBipartiteGraph_inl]
      exact (Finset.sum_le_sum fun v _ ↦ hf.incidentEdgeWeight_le_one (.inl v)).trans_eq (by simp)
    · rw [totalEdgeWeight_completeBipartiteGraph_eq_sum_inl, Finset.sum_comm]
      simp_rw [← incidentEdgeWeight_completeBipartiteGraph_inr]
      exact (Finset.sum_le_sum fun w _ ↦ hf.incidentEdgeWeight_le_one (.inr w)).trans_eq (by simp)
  · by_cases hV : Fintype.card V = 0
    · simp only [hV, CharP.cast_eq_zero, min_eq_left (Nat.cast_nonneg _)]
      exact fractionalMatchingNumber_nonneg _
    · by_cases hW : Fintype.card W = 0
      · simp only [hW, CharP.cast_eq_zero, min_eq_right (Nat.cast_nonneg _)]
        exact fractionalMatchingNumber_nonneg _
      · have hV1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hV
        have hW1 : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hW
        let M : ℝ := max (Fintype.card V : ℝ) (Fintype.card W : ℝ)
        have hM1 : 1 ≤ M := hV1.trans (le_max_left _ _)
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
        let f : Sym2 (V ⊕ W) → ℝ := fun _ ↦ 1 / M
        have hf : IsFractionalMatching (completeBipartiteGraph V W) f := by
          refine ⟨fun _ _ ↦ ⟨by positivity, div_le_one_of_le₀ hM1 hM_pos.le⟩, ?_⟩
          rintro (v | w)
          · rw [incidentEdgeWeight_completeBipartiteGraph_inl, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one_div]
            exact div_le_one_of_le₀ (le_max_right _ _) hM_pos.le
          · rw [incidentEdgeWeight_completeBipartiteGraph_inr, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one_div]
            exact div_le_one_of_le₀ (le_max_left _ _) hM_pos.le
        have htot : (completeBipartiteGraph V W).totalEdgeWeight f =
            min (Fintype.card V : ℝ) (Fintype.card W : ℝ) := by
          rw [totalEdgeWeight_completeBipartiteGraph_eq_sum_inl]
          simp only [f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rcases le_total (Fintype.card V : ℝ) (Fintype.card W : ℝ) with hle | hge
          · have hW_ne : (Fintype.card W : ℝ) ≠ 0 := by linarith
            rw [min_eq_left hle]; simp only [M, max_eq_right hle]; field_simp [hW_ne]
          · have hV_ne : (Fintype.card V : ℝ) ≠ 0 := by linarith
            rw [min_eq_right hge]; simp only [M, max_eq_left hge]; field_simp [hV_ne]
        exact htot ▸ hf.totalEdgeWeight_le_fractionalMatchingNumber

/-- On `|V| ≥ 2` vertices, the star graph `starGraph r` centered at `r` has fractional matching
number `1`. -/
theorem fractionalMatchingNumber_starGraph [Fintype V] (r : V) (hn : 2 ≤ Fintype.card V) :
    fractionalMatchingNumber (starGraph r) = 1 := by
  have hedge : (starGraph r).edgeSet = (starGraph r).incidenceSet r := by
    refine Set.Subset.antisymm (fun e he ↦ ⟨he, ?_⟩) ((starGraph r).incidenceSet_subset r)
    induction e using Sym2.ind with
    | _ x y =>
      rcases (starGraph_adj.mp he).2 with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
  refine le_antisymm ?_ ?_
  · refine fractionalMatchingNumber_le_of_forall fun f hf ↦ ?_
    have heq : (starGraph r).totalEdgeWeight f = incidentEdgeWeight (starGraph r) f r := by
      rw [totalEdgeWeight_def, incidentEdgeWeight_def]; congr 1; ext e; simp [hedge]
    exact heq ▸ hf.incidentEdgeWeight_le_one r
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
    obtain ⟨v, hvr⟩ := exists_ne r
    exact one_le_fractionalMatchingNumber_of_adj (starGraph_center_adj hvr.symm)

end ExactEvaluations

/-! ### 4. Concrete Benchmark Witnesses -/

section Witnesses

/-- Positive witness on `K₃ = (⊤ : SimpleGraph (Fin 3))`: the half-integral edge vector
`k3HalfMatching` is a fractional perfect matching of `(⊤ : SimpleGraph (Fin 3))`. -/
theorem isFractionalPerfectMatching_k3HalfMatching :
    IsFractionalPerfectMatching (⊤ : SimpleGraph (Fin 3)) k3HalfMatching := by
  have hEq : k3HalfMatching = restrictPairWeight (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1 / 2) := by
    ext e
    by_cases hmem : e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet
    · have hnd := (⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet hmem
      simp [k3HalfMatching_apply, hnd]
    · have hdiag : e.IsDiag := by simpa [edgeSet_top] using hmem
      simp [k3HalfMatching_apply, hdiag]
  rw [isFractionalPerfectMatching_iff_forall_incidentEdgeWeight_eq_one, hEq,
    isFractionalMatching_restrictPairWeight_iff]
  simp_rw [incidentEdgeWeight_restrictPairWeight]
  have hinc : ∀ v : Fin 3, incidentEdgeWeight (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1 / 2) v = 1 := by
    intro v; rw [incidentEdgeWeight_eq_sum_neighborSet]
    have hnb : (Set.toFinite ((⊤ : SimpleGraph (Fin 3)).neighborSet v)).toFinset =
        (⊤ : SimpleGraph (Fin 3)).neighborFinset v := by ext w; simp
    rw [hnb, Finset.sum_const, card_neighborFinset_eq_degree, complete_graph_degree]; norm_num
  exact ⟨⟨fun _ _ ↦ by norm_num, fun v ↦ (hinc v).le⟩, hinc⟩

/-- Negative witness for `IsFractionalMatching` on `(⊤ : SimpleGraph (Fin 3))`: the constant unit
weight violates vertex capacity at `0`. -/
theorem not_isFractionalMatching_const_one_top_fin_three :
    ¬ IsFractionalMatching (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) := by
  intro hf; have h0 := hf.incidentEdgeWeight_le_one 0
  rw [incidentEdgeWeight_eq_sum_neighborSet] at h0
  have hnb : (Set.toFinite ((⊤ : SimpleGraph (Fin 3)).neighborSet 0)).toFinset =
      (⊤ : SimpleGraph (Fin 3)).neighborFinset 0 := by ext w; simp
  rw [hnb, Finset.sum_const, card_neighborFinset_eq_degree, complete_graph_degree] at h0
  norm_num at h0

/-- Separation witness on `(⊤ : SimpleGraph (Fin 3))`: the zero weight function is a fractional
matching that is not a fractional perfect matching. -/
theorem exists_isFractionalMatching_not_isFractionalPerfectMatching_top_fin_three :
    ∃ f : Sym2 (Fin 3) → ℝ,
      IsFractionalMatching (⊤ : SimpleGraph (Fin 3)) f ∧
      ¬ IsFractionalPerfectMatching (⊤ : SimpleGraph (Fin 3)) f := by
  refine ⟨0, isFractionalMatching_zero _, fun h ↦ ?_⟩
  have htot := h.totalEdgeWeight_eq
  rw [show (0 : Sym2 (Fin 3) → ℝ) = fun _ ↦ (0 : ℝ) from rfl, totalEdgeWeight_zero] at htot
  norm_num at htot

/-- Positive and negative benchmark witnesses on `(⊥ : SimpleGraph (Fin 2))`: every edge-weight
function is a fractional matching, whereas no fractional perfect matching exists. -/
theorem not_exists_isFractionalPerfectMatching_bot_fin_two :
    (∀ f : Sym2 (Fin 2) → ℝ, IsFractionalMatching (⊥ : SimpleGraph (Fin 2)) f) ∧
    ¬ ∃ f : Sym2 (Fin 2) → ℝ, IsFractionalPerfectMatching (⊥ : SimpleGraph (Fin 2)) f := by
  refine ⟨fun _ ↦ by simp, fun ⟨_, hf⟩ ↦ ?_⟩
  have htot := hf.totalEdgeWeight_eq
  rw [totalEdgeWeight_bot] at htot
  norm_num at htot

end Witnesses

end PaperLib.SimpleGraph
