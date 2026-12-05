module

public import PaperLib.Combinatorics.GrundyDomination.Bridges
public import PaperLib.Combinatorics.GrundyDomination.Hypergraph
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.EdgeCover
public import PaperLib.Combinatorics.Hypergraph.EdgeCoverNum
public import PaperLib.Combinatorics.Hypergraph.Transversal

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Hypergraph Strong Degeneracy and Mighty Degeneracy

Pairwise (`2`-independent) vertex sets, inclusion-maximal hyperedges, strong degrees, strong
degeneracy, strong subsets, and mighty degeneracy for `Hypergraph V` under standard Lean axioms.

## Main declarations

- `Hypergraph.IsTwoIndepSet`, `Hypergraph.twoIndepNum`, `Hypergraph.twoIndepNum_le_edgeCoverNum`.
- `Hypergraph.IsMaximalEdge`, `Hypergraph.maximalEdges`, `Hypergraph.strongIncEdges`,
  `Hypergraph.strongDegree`, `Hypergraph.minStrongDegree`, `Hypergraph.degeneracy`,
  `Hypergraph.strongDegeneracy`, `Hypergraph.strongSubsetOf`, `Hypergraph.IsStrongSubset`,
  `Hypergraph.mightyDegeneracy`, `Hypergraph.mightyDegeneracy_le_strongDegeneracy_le_degeneracy`,
  `Hypergraph.strongDegree_trace_le_of_subset`, `Hypergraph.strongSubsetOf_insert`.
- `Hypergraph.greedyEdgeCover`, `Hypergraph.greedyEdgeCover_spec`,
  `Hypergraph.edgeCoverNum_le_mightyDegeneracy_mul_twoIndepNum`,
  `Hypergraph.edgeCoverNum_le_strongDegeneracy_mul_twoIndepNum`,
  `Hypergraph.edgeCoverNum_dual_eq_vertexCoverNum`, `Hypergraph.twoIndepNum_dual_eq_matchingNum`,
  `Hypergraph.vertexCoverNum_le_mightyDegeneracy_dual_mul_matchingNum`.
- `Hypergraph.peelSuffix`, `Hypergraph.IsPeelOrder`, `Hypergraph.peelStrongDeg`,
  `Hypergraph.strongDegeneracy_le_peelStrongDeg`, `Hypergraph.IsGreedyStrongDegSeq`,
  `Hypergraph.exists_isGreedyStrongDegSeq`,
  `Hypergraph.IsGreedyStrongDegSeq.peelStrongDeg_eq_strongDegeneracy`,
  `Hypergraph.exists_nontrivial_strongDegeneracy_witnesses`.
-/

@[expose] public section

namespace Hypergraph

open scoped Finset

section TwoIndependence

variable {V : Type*}

/-- `X` is `2`-independent in `H` if `X ⊆ V(H)` and no two vertices in `X` share an edge. -/
def IsTwoIndepSet (H : Hypergraph V) (X : Set V) : Prop := X ⊆ V(H) ∧ H.primalGraph.IsIndepSet X

/-- Definitional unfolding of `Hypergraph.IsTwoIndepSet`. -/
lemma isTwoIndepSet_def (H : Hypergraph V) (X : Set V) :
    H.IsTwoIndepSet X = (X ⊆ V(H) ∧ H.primalGraph.IsIndepSet X) := rfl

/-- Explicit pairwise characterization of `Hypergraph.IsTwoIndepSet`. -/
@[simp] theorem isTwoIndepSet_iff {H : Hypergraph V} {X : Set V} :
    H.IsTwoIndepSet X ↔
      X ⊆ V(H) ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ e ∈ E(H), ¬ (x ∈ e ∧ y ∈ e) := by
  simp only [isTwoIndepSet_def, SimpleGraph.isIndepSet_iff, Set.Pairwise, primalGraph_adj, Adj]
  exact and_congr_right fun _ ↦
    ⟨fun h x hx y hy hne e he ⟨hx_e, hy_e⟩ ↦ h hx hy hne ⟨hne, e, he, hx_e, hy_e⟩,
     fun h x hx y hy hne ⟨_, e, he, hx_e, hy_e⟩ ↦ h x hx y hy hne e he ⟨hx_e, hy_e⟩⟩

/-- The empty vertex set is `2`-independent. -/
theorem isTwoIndepSet_empty (H : Hypergraph V) : H.IsTwoIndepSet ∅ := by simp

/-- Any subset of a `2`-independent set is `2`-independent. -/
theorem IsTwoIndepSet.subset {H : Hypergraph V} {X Y : Set V} (hYX : Y ⊆ X)
    (hX : H.IsTwoIndepSet X) : H.IsTwoIndepSet Y := ⟨hYX.trans hX.1, hX.2.mono hYX⟩

/-- The `2`-independence number $\alpha_2(H)$ of `H`. -/
noncomputable def twoIndepNum (H : Hypergraph V) : ℕ :=
  sSup {k : ℕ | ∃ X : Set V, H.IsTwoIndepSet X ∧ X.Finite ∧ X.ncard = k}

/-- Definitional unfolding of `Hypergraph.twoIndepNum`. -/
lemma twoIndepNum_def (H : Hypergraph V) :
    H.twoIndepNum = sSup {k : ℕ | ∃ X : Set V, H.IsTwoIndepSet X ∧ X.Finite ∧ X.ncard = k} := rfl

/-- Upper bound for `twoIndepNum` when `V(H)` is finite. -/
theorem bddAbove_twoIndepNum {H : Hypergraph V} (hV : V(H).Finite) :
    BddAbove {k : ℕ | ∃ X : Set V, H.IsTwoIndepSet X ∧ X.Finite ∧ X.ncard = k} :=
  ⟨V(H).ncard, by rintro k ⟨X, hX, _, rfl⟩; exact Set.ncard_le_ncard hX.1 hV⟩

/-- Cardinality of a `2`-independent set is at most `H.twoIndepNum`. -/
theorem IsTwoIndepSet.ncard_le_twoIndepNum {H : Hypergraph V} (hV : V(H).Finite) {X : Set V}
    (hX : H.IsTwoIndepSet X) : X.ncard ≤ H.twoIndepNum :=
  le_csSup (bddAbove_twoIndepNum hV) ⟨X, hX, hV.subset hX.1, rfl⟩

/-- Attainment of `H.twoIndepNum` when `V(H)` is finite. -/
theorem exists_isTwoIndepSet_ncard_eq_twoIndepNum {H : Hypergraph V} (hV : V(H).Finite) :
    ∃ X : Set V, H.IsTwoIndepSet X ∧ X.Finite ∧ X.ncard = H.twoIndepNum :=
  Nat.sSup_mem (⟨0, ∅, isTwoIndepSet_empty H, Set.finite_empty, Set.ncard_empty _⟩ :
    {k : ℕ | ∃ X : Set V, H.IsTwoIndepSet X ∧ X.Finite ∧ X.ncard = k}.Nonempty)
    (bddAbove_twoIndepNum hV)

/-- Every finite `2`-independent set has cardinality at most any finite edge cover. -/
theorem IsTwoIndepSet.ncard_le_of_isEdgeCover {H : Hypergraph V} {X : Set V} {C : Set (Set V)}
    (hX : H.IsTwoIndepSet X) (hXfin : X.Finite) (hC : H.IsEdgeCover C) (hCfin : C.Finite) :
    X.ncard ≤ C.ncard := by
  classical
  have hpick : ∀ x : X, ∃ e : C, (x : V) ∈ (e : Set V) := fun x ↦ by
    obtain ⟨e, heC, hxe⟩ := hC.exists_mem (hX.1 x.2); exact ⟨⟨e, heC⟩, hxe⟩
  let f : X → C := fun x ↦ Classical.choose (hpick x)
  have hf_mem : ∀ x : X, (x : V) ∈ (f x : Set V) := fun x ↦ Classical.choose_spec (hpick x)
  have hfinj : Function.Injective f := fun x y hxy ↦ by
    by_contra hne
    exact (isTwoIndepSet_iff.mp hX).2 x.1 x.2 y.1 y.2 (Subtype.coe_ne_coe.mpr hne) _
      (hC.subset_edgeSet (f x).2) ⟨hf_mem x, congrArg Subtype.val hxy ▸ hf_mem y⟩
  have : Finite X := hXfin; have : Finite C := hCfin
  simpa [Set.ncard_coe_finset] using Nat.card_le_card_of_injective f hfinj

/-- Lower bound `(H.twoIndepNum : ℕ∞) ≤ H.edgeCoverNum` when `V(H)` is finite. -/
theorem twoIndepNum_le_edgeCoverNum {H : Hypergraph V} (hV : V(H).Finite) :
    (H.twoIndepNum : ℕ∞) ≤ H.edgeCoverNum := by
  obtain htop | hlt := eq_top_or_lt_top H.edgeCoverNum
  · simp [htop]
  · obtain ⟨X, hX, hXfin, hXcard⟩ := exists_isTwoIndepSet_ncard_eq_twoIndepNum hV
    obtain ⟨K, hKcard, hKcov⟩ := exists_isEdgeCover_finset_card_eq_edgeCoverNum_of_lt_top hlt
    rw [← hXcard, ← hKcard]
    exact Nat.cast_le.mpr
      ((hX.ncard_le_of_isEdgeCover hXfin hKcov (Finset.finite_toSet K)).trans_eq
        (Set.ncard_coe_finset K))

end TwoIndependence

section StrongDegreeAndDegeneracy

variable {V : Type*}

/-- A hyperedge `e` of `H` is maximal if `e ∈ E(H)` and no hyperedge properly contains `e`. -/
def IsMaximalEdge (H : Hypergraph V) (e : Set V) : Prop := e ∈ E(H) ∧ ∀ f ∈ E(H), e ⊆ f → e = f

/-- Definitional unfolding of `Hypergraph.IsMaximalEdge`. -/
lemma isMaximalEdge_def (H : Hypergraph V) (e : Set V) :
    H.IsMaximalEdge e = (e ∈ E(H) ∧ ∀ f ∈ E(H), e ⊆ f → e = f) := rfl

/-- Characterization of `Hypergraph.IsMaximalEdge`. -/
@[simp] theorem isMaximalEdge_iff {H : Hypergraph V} {e : Set V} :
    H.IsMaximalEdge e ↔ e ∈ E(H) ∧ ∀ f ∈ E(H), e ⊆ f → e = f := Iff.rfl

/-- The set of inclusion-maximal hyperedges of `H`. -/
def maximalEdges (H : Hypergraph V) : Set (Set V) := {e : Set V | H.IsMaximalEdge e}

/-- Definitional unfolding of `Hypergraph.maximalEdges`. -/
lemma maximalEdges_def (H : Hypergraph V) :
    H.maximalEdges = {e : Set V | H.IsMaximalEdge e} := rfl

/-- Membership characterization for `Hypergraph.maximalEdges`. -/
@[simp] theorem mem_maximalEdges_iff {H : Hypergraph V} {e : Set V} :
    e ∈ H.maximalEdges ↔ H.IsMaximalEdge e := Iff.rfl

/-- Every maximal hyperedge belongs to `E(H)`. -/
theorem maximalEdges_subset_edgeSet (H : Hypergraph V) : H.maximalEdges ⊆ E(H) := fun _ he ↦ he.1

/-- The set of inclusion-maximal hyperedges of `H` containing `x`. -/
def strongIncEdges (H : Hypergraph V) (x : V) : Set (Set V) := {e ∈ H.maximalEdges | x ∈ e}

/-- Definitional unfolding of `Hypergraph.strongIncEdges`. -/
lemma strongIncEdges_def (H : Hypergraph V) (x : V) :
    H.strongIncEdges x = {e ∈ H.maximalEdges | x ∈ e} := rfl

/-- Membership characterization for `Hypergraph.strongIncEdges`. -/
@[simp] theorem mem_strongIncEdges_iff {H : Hypergraph V} {x : V} {e : Set V} :
    e ∈ H.strongIncEdges x ↔ H.IsMaximalEdge e ∧ x ∈ e := Iff.rfl

/-- Every strongly incident hyperedge is incident to `x`. -/
theorem strongIncEdges_subset_incEdges (H : Hypergraph V) (x : V) :
    H.strongIncEdges x ⊆ H.incEdges x := fun _ he ↦ ⟨he.1.1, he.2⟩

/-- The strong degree $s_H(x)$ of `x` in `H`. -/
noncomputable def strongDegree (H : Hypergraph V) (x : V) : ℕ := (H.strongIncEdges x).ncard

/-- Definitional unfolding of `Hypergraph.strongDegree`. -/
lemma strongDegree_def (H : Hypergraph V) (x : V) : H.strongDegree x = (H.strongIncEdges x).ncard :=
    rfl

/-- Vertices outside `V(H)` have strong degree `0`. -/
theorem strongDegree_eq_zero_of_notMem {H : Hypergraph V} {x : V} (hx : x ∉ V(H)) :
    H.strongDegree x = 0 := by
  have hempty : H.strongIncEdges x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ he ↦
    hx (H.mem_vertexSet_of_mem_edgeSet he.1.1 he.2)
  rw [strongDegree_def, hempty, Set.ncard_empty]

/-- Strong degree is at most degree whenever `H.incEdges x` is finite. -/
theorem strongDegree_le_degree {H : Hypergraph V} {x : V} (hf : (H.incEdges x).Finite) :
    H.strongDegree x ≤ H.degree x := Set.ncard_le_ncard (strongIncEdges_subset_incEdges H x) hf

/-- When `E(H)` is finite, strong degree is at most `E(H).ncard`. -/
theorem strongDegree_le_edgeSet_ncard {H : Hypergraph V} (hE : E(H).Finite) (x : V) :
    H.strongDegree x ≤ E(H).ncard :=
  Set.ncard_le_ncard ((strongIncEdges_subset_incEdges H x).trans (H.incEdges_subset_edgeSet x)) hE

/-- When `E(H)` is finite, every hyperedge is contained in a maximal hyperedge. -/
theorem exists_isMaximalEdge_superset {H : Hypergraph V} (hE : E(H).Finite) {e : Set V}
    (he : e ∈ E(H)) : ∃ m : Set V, H.IsMaximalEdge m ∧ e ⊆ m := by
  obtain ⟨m, hm⟩ := (hE.subset (fun _ hf ↦ hf.1) : {f ∈ E(H) | e ⊆ f}.Finite).exists_maximal
    ⟨e, he, Set.Subset.rfl⟩
  exact ⟨m, ⟨hm.prop.1, fun f hf hmf ↦ hm.eq_of_subset ⟨hf, hm.prop.2.trans hmf⟩ hmf⟩, hm.prop.2⟩

/-- When `E(H)` is finite and `H` is edge-covering, every `x ∈ V(H)` has `1 ≤ H.strongDegree x`. -/
theorem one_le_strongDegree_of_isEdgeCovering {H : Hypergraph V} (hE : E(H).Finite)
    (hcov : H.IsEdgeCovering) {x : V} (hx : x ∈ V(H)) : 1 ≤ H.strongDegree x := by
  obtain ⟨e, he, hxe⟩ := (isEdgeCovering_iff_forall_mem H).mp hcov x hx
  obtain ⟨m, hm, hem⟩ := exists_isMaximalEdge_superset hE he
  exact (Set.ncard_pos (hE.subset ((strongIncEdges_subset_incEdges H x).trans
    (H.incEdges_subset_edgeSet x)))).mpr ⟨m, hm, hem hxe⟩

/-- The minimum strong degree $s(H)$ of `H`. -/
noncomputable def minStrongDegree (H : Hypergraph V) : ℕ := sInf (H.strongDegree '' V(H))

/-- Definitional unfolding of `Hypergraph.minStrongDegree`. -/
lemma minStrongDegree_def (H : Hypergraph V) : H.minStrongDegree = sInf (H.strongDegree '' V(H)) :=
    rfl

/-- Minimum strong degree is at most the strong degree of any vertex in `V(H)`. -/
theorem minStrongDegree_le_strongDegree {H : Hypergraph V} {x : V} (hx : x ∈ V(H)) :
    H.minStrongDegree ≤ H.strongDegree x := Nat.sInf_le (Set.mem_image_of_mem H.strongDegree hx)

/-- Attainment of `H.minStrongDegree` when `V(H)` is nonempty. -/
theorem exists_mem_strongDegree_eq_minStrongDegree {H : Hypergraph V} (hne : V(H).Nonempty) :
    ∃ x ∈ V(H), H.strongDegree x = H.minStrongDegree := by
  obtain ⟨x, hx⟩ := hne; exact Nat.sInf_mem ⟨_, Set.mem_image_of_mem H.strongDegree hx⟩

/-- Lower-bound criterion for `H.minStrongDegree`. -/
theorem le_minStrongDegree {H : Hypergraph V} (hne : V(H).Nonempty) {k : ℕ}
    (h : ∀ x ∈ V(H), k ≤ H.strongDegree x) : k ≤ H.minStrongDegree := by
  obtain ⟨x, hx, hxeq⟩ := exists_mem_strongDegree_eq_minStrongDegree hne; exact hxeq ▸ h x hx

/-- When `E(H)` is finite and `V(H)` is nonempty, `H.minStrongDegree ≤ H.minDegree`. -/
theorem minStrongDegree_le_minDegree {H : Hypergraph V} (hE : E(H).Finite) (hne : V(H).Nonempty) :
    H.minStrongDegree ≤ H.minDegree := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, hxV, hx_min⟩ := Nat.sInf_mem ⟨_, Set.mem_image_of_mem H.degree hy⟩
  rw [minDegree_def, ← hx_min]
  exact (minStrongDegree_le_strongDegree hxV).trans
    (strongDegree_le_degree (hE.subset (H.incEdges_subset_edgeSet x)))

/-- The degeneracy $\hat{\delta}(H)$ of `H`. -/
noncomputable def degeneracy (H : Hypergraph V) : ℕ :=
  sSup {d : ℕ | ∃ S ⊆ V(H), S.Nonempty ∧ (H.trace S).minDegree = d}

/-- Definitional unfolding of `Hypergraph.degeneracy`. -/
lemma degeneracy_def (H : Hypergraph V) :
    H.degeneracy = sSup {d : ℕ | ∃ S ⊆ V(H), S.Nonempty ∧ (H.trace S).minDegree = d} := rfl

/-- The strong degeneracy $\hat{s}(H)$ of `H`. -/
noncomputable def strongDegeneracy (H : Hypergraph V) : ℕ :=
  sSup {d : ℕ | ∃ S ⊆ V(H), S.Nonempty ∧ (H.trace S).minStrongDegree = d}

/-- Definitional unfolding of `Hypergraph.strongDegeneracy`. -/
lemma strongDegeneracy_def (H : Hypergraph V) :
    H.strongDegeneracy =
      sSup {d : ℕ | ∃ S ⊆ V(H), S.Nonempty ∧ (H.trace S).minStrongDegree = d} := rfl

/-- Vertices of `H` outside `R` and outside every hyperedge meeting `R`. -/
def strongSubsetOf (H : Hypergraph V) (R : Set V) : Set V :=
  V(H) \ (R ∪ ⋃₀ {e ∈ E(H) | (e ∩ R).Nonempty})

/-- Definitional unfolding of `Hypergraph.strongSubsetOf`. -/
lemma strongSubsetOf_def (H : Hypergraph V) (R : Set V) :
    H.strongSubsetOf R = V(H) \ (R ∪ ⋃₀ {e ∈ E(H) | (e ∩ R).Nonempty}) := rfl

/-- Membership characterization for `Hypergraph.strongSubsetOf`. -/
@[simp] theorem mem_strongSubsetOf_iff {H : Hypergraph V} {R : Set V} {v : V} :
    v ∈ H.strongSubsetOf R ↔
      v ∈ V(H) ∧ v ∉ R ∧ ∀ e ∈ E(H), (e ∩ R).Nonempty → v ∉ e := by
  simp [strongSubsetOf_def, not_or]

/-- Removing `∅` yields `V(H)`. -/
@[simp] theorem strongSubsetOf_empty (H : Hypergraph V) : H.strongSubsetOf ∅ = V(H) := by
  ext v; simp

/-- Every `H.strongSubsetOf R` is a subset of `V(H)`. -/
theorem strongSubsetOf_subset_vertexSet (H : Hypergraph V) (R : Set V) :
    H.strongSubsetOf R ⊆ V(H) := Set.sdiff_subset

/-- `W` is a strong subset of `H` if `W.Nonempty` and `W = H.strongSubsetOf R` for `R ⊆ V(H)`. -/
def IsStrongSubset (H : Hypergraph V) (W : Set V) : Prop :=
  W.Nonempty ∧ ∃ R ⊆ V(H), W = H.strongSubsetOf R

/-- Definitional unfolding of `Hypergraph.IsStrongSubset`. -/
lemma isStrongSubset_def (H : Hypergraph V) (W : Set V) :
    H.IsStrongSubset W = (W.Nonempty ∧ ∃ R ⊆ V(H), W = H.strongSubsetOf R) := rfl

/-- Every strong subset is nonempty. -/
theorem IsStrongSubset.nonempty {H : Hypergraph V} {W : Set V} (hW : H.IsStrongSubset W) :
    W.Nonempty := hW.1

/-- Every strong subset is contained in `V(H)`. -/
theorem IsStrongSubset.subset_vertexSet {H : Hypergraph V} {W : Set V} (hW : H.IsStrongSubset W) :
    W ⊆ V(H) := by rcases hW with ⟨_, R, _, rfl⟩; exact strongSubsetOf_subset_vertexSet H R

/-- When `V(H)` is nonempty, `V(H)` is a strong subset of `H`. -/
theorem isStrongSubset_vertexSet {H : Hypergraph V} (hne : V(H).Nonempty) :
    H.IsStrongSubset V(H) := ⟨hne, ∅, Set.empty_subset _, (strongSubsetOf_empty H).symm⟩

/-- The mighty degeneracy $\hat{m}(H)$ of `H`. -/
noncomputable def mightyDegeneracy (H : Hypergraph V) : ℕ :=
  sSup {d : ℕ | ∃ W : Set V, H.IsStrongSubset W ∧ (H.trace W).minStrongDegree = d}

/-- Definitional unfolding of `Hypergraph.mightyDegeneracy`. -/
lemma mightyDegeneracy_def (H : Hypergraph V) :
    H.mightyDegeneracy =
      sSup {d : ℕ | ∃ W : Set V, H.IsStrongSubset W ∧ (H.trace W).minStrongDegree = d} := rfl

private lemma trace_edgeSet_subset_image (H : Hypergraph V) (S : Set V) :
    E(H.trace S) ⊆ (fun e : Set V ↦ e ∩ S) '' E(H) := by
  rintro f hf; obtain ⟨e, he, -, rfl⟩ := (H.mem_trace_edgeSet_iff).mp hf; exact ⟨e, he, rfl⟩

/-- Tracing on `S` cannot increase the number of hyperedges when `E(H)` is finite. -/
theorem trace_edgeSet_ncard_le {H : Hypergraph V} (hE : E(H).Finite) (S : Set V) :
    E(H.trace S).ncard ≤ E(H).ncard :=
  (Set.ncard_le_ncard (trace_edgeSet_subset_image H S) (hE.image _)).trans (Set.ncard_image_le hE)

/-- Tracing on `S` preserves finiteness of the hyperedge set. -/
theorem trace_finite_edgeSet {H : Hypergraph V} (hE : E(H).Finite) (S : Set V) :
    E(H.trace S).Finite := (hE.image _).subset (trace_edgeSet_subset_image H S)

/-- When `E(H)` is finite, `(H.trace S).minStrongDegree ≤ E(H).ncard` for nonempty `S ⊆ V(H)`. -/
theorem minStrongDegree_trace_le {H : Hypergraph V} (hE : E(H).Finite) {S : Set V}
    (hSV : S ⊆ V(H)) (hne : S.Nonempty) : (H.trace S).minStrongDegree ≤ E(H).ncard := by
  obtain ⟨x, hxS⟩ := hne
  exact (minStrongDegree_le_strongDegree (⟨hSV hxS, hxS⟩ : x ∈ V(H.trace S))).trans
    ((strongDegree_le_edgeSet_ncard (trace_finite_edgeSet hE S) x).trans
      (trace_edgeSet_ncard_le hE S))

/-- Upper bound for `H.degeneracy` when `E(H)` is finite. -/
theorem bddAbove_degeneracy {H : Hypergraph V} (hE : E(H).Finite) :
    BddAbove {d : ℕ | ∃ S ⊆ V(H), S.Nonempty ∧ (H.trace S).minDegree = d} :=
  ⟨E(H).ncard, by
    rintro d ⟨S, hSV, ⟨x, hxS⟩, rfl⟩
    refine (minDegree_le_degree (⟨hSV hxS, hxS⟩ : x ∈ V(H.trace S))).trans ?_
    rw [degree_def]
    exact (Set.ncard_le_ncard ((H.trace S).incEdges_subset_edgeSet x)
      (trace_finite_edgeSet hE S)).trans (trace_edgeSet_ncard_le hE S)⟩

/-- Upper bound for `H.strongDegeneracy` when `E(H)` is finite. -/
theorem bddAbove_strongDegeneracy {H : Hypergraph V} (hE : E(H).Finite) :
    BddAbove {d : ℕ | ∃ S ⊆ V(H), S.Nonempty ∧ (H.trace S).minStrongDegree = d} :=
  ⟨E(H).ncard, by rintro d ⟨S, hSV, hne, rfl⟩; exact minStrongDegree_trace_le hE hSV hne⟩

/-- Upper bound for `H.mightyDegeneracy` when `E(H)` is finite. -/
theorem bddAbove_mightyDegeneracy {H : Hypergraph V} (hE : E(H).Finite) :
    BddAbove {d : ℕ | ∃ W : Set V, H.IsStrongSubset W ∧ (H.trace W).minStrongDegree = d} :=
  ⟨E(H).ncard, by
    rintro d ⟨W, hW, rfl⟩; exact minStrongDegree_trace_le hE hW.subset_vertexSet hW.nonempty⟩

/-- When `E(H)` is finite, `(H.trace S).minStrongDegree ≤ H.strongDegeneracy`. -/
theorem minStrongDegree_trace_le_strongDegeneracy {H : Hypergraph V} (hE : E(H).Finite)
    {S : Set V} (hSV : S ⊆ V(H)) (hne : S.Nonempty) :
    (H.trace S).minStrongDegree ≤ H.strongDegeneracy :=
  le_csSup (bddAbove_strongDegeneracy hE) ⟨S, hSV, hne, rfl⟩

/-- Upper-bound criterion for `H.strongDegeneracy`. -/
theorem strongDegeneracy_le {H : Hypergraph V} {k : ℕ}
    (h : ∀ S ⊆ V(H), S.Nonempty → (H.trace S).minStrongDegree ≤ k) :
    H.strongDegeneracy ≤ k := by
  by_cases hne : {d : ℕ | ∃ S ⊆ V(H), S.Nonempty ∧ (H.trace S).minStrongDegree = d}.Nonempty
  · exact csSup_le hne fun _ ⟨S, hSV, hSne, hEq⟩ ↦ hEq ▸ h S hSV hSne
  · simp [strongDegeneracy_def, Set.not_nonempty_iff_eq_empty.mp hne]

/-- Attainment of `H.strongDegeneracy` when `E(H)` is finite and `V(H)` is nonempty. -/
theorem exists_trace_minStrongDegree_eq_strongDegeneracy {H : Hypergraph V} (hE : E(H).Finite)
    (hne : V(H).Nonempty) :
    ∃ S ⊆ V(H), S.Nonempty ∧ (H.trace S).minStrongDegree = H.strongDegeneracy :=
  Nat.sSup_mem (⟨(H.trace V(H)).minStrongDegree, V(H), Set.Subset.rfl, hne, rfl⟩ :
    {d : ℕ | ∃ S ⊆ V(H), S.Nonempty ∧ (H.trace S).minStrongDegree = d}.Nonempty)
    (bddAbove_strongDegeneracy hE)

/-- When `E(H)` is finite, `(H.trace W).minStrongDegree ≤ H.mightyDegeneracy` for `W`. -/
theorem minStrongDegree_trace_le_mightyDegeneracy {H : Hypergraph V} (hE : E(H).Finite)
    {W : Set V} (hW : H.IsStrongSubset W) :
    (H.trace W).minStrongDegree ≤ H.mightyDegeneracy :=
  le_csSup (bddAbove_mightyDegeneracy hE) ⟨W, hW, rfl⟩

/-- Upper-bound criterion for `H.mightyDegeneracy`. -/
theorem mightyDegeneracy_le {H : Hypergraph V} {k : ℕ}
    (h : ∀ W : Set V, H.IsStrongSubset W → (H.trace W).minStrongDegree ≤ k) :
    H.mightyDegeneracy ≤ k := by
  by_cases hne : {d : ℕ | ∃ W : Set V, H.IsStrongSubset W ∧
    (H.trace W).minStrongDegree = d}.Nonempty
  · exact csSup_le hne fun _ ⟨W, hW, hEq⟩ ↦ hEq ▸ h W hW
  · simp [mightyDegeneracy_def, Set.not_nonempty_iff_eq_empty.mp hne]

/-- Tracing preserves `IsEdgeCovering`. -/
theorem isEdgeCovering_trace {H : Hypergraph V} (hcov : H.IsEdgeCovering) (S : Set V) :
    (H.trace S).IsEdgeCovering := by
  rw [isEdgeCovering_iff_forall_mem]; intro x ⟨hxV, hxS⟩
  obtain ⟨e, heH, hxe⟩ := (isEdgeCovering_iff_forall_mem H).mp hcov x hxV
  exact ⟨e ∩ S, (H.mem_trace_edgeSet_iff).mpr ⟨e, heH, ⟨x, hxe, hxS⟩, rfl⟩, ⟨hxe, hxS⟩⟩

/-- When `E(H)` is finite, `(H.trace S).minDegree ≤ H.degeneracy` for nonempty `S ⊆ V(H)`. -/
theorem minDegree_trace_le_degeneracy {H : Hypergraph V} (hE : E(H).Finite)
    {S : Set V} (hSV : S ⊆ V(H)) (hne : S.Nonempty) :
    (H.trace S).minDegree ≤ H.degeneracy :=
  le_csSup (bddAbove_degeneracy hE) ⟨S, hSV, hne, rfl⟩

/-- Mighty degeneracy is at most strong degeneracy ($\hat{m}(H) \le \hat{s}(H)$). -/
theorem mightyDegeneracy_le_strongDegeneracy {H : Hypergraph V} (hE : E(H).Finite) :
    H.mightyDegeneracy ≤ H.strongDegeneracy :=
  mightyDegeneracy_le fun _ hW ↦
    minStrongDegree_trace_le_strongDegeneracy hE hW.subset_vertexSet hW.nonempty

/-- Strong degeneracy is at most degeneracy ($\hat{s}(H) \le \hat{\delta}(H)$). -/
theorem strongDegeneracy_le_degeneracy {H : Hypergraph V} (hE : E(H).Finite) :
    H.strongDegeneracy ≤ H.degeneracy :=
  strongDegeneracy_le fun S hSV hSne ↦
    (minStrongDegree_le_minDegree (trace_finite_edgeSet hE S)
      (hSne.mono fun _ hx ↦ ⟨hSV hx, hx⟩)).trans (minDegree_trace_le_degeneracy hE hSV hSne)

/-- Combined degeneracy chain $\hat{m}(H) \le \hat{s}(H) \le \hat{\delta}(H)$. -/
theorem mightyDegeneracy_le_strongDegeneracy_le_degeneracy {H : Hypergraph V} (hE : E(H).Finite) :
    H.mightyDegeneracy ≤ H.strongDegeneracy ∧ H.strongDegeneracy ≤ H.degeneracy :=
  ⟨mightyDegeneracy_le_strongDegeneracy hE, strongDegeneracy_le_degeneracy hE⟩

/-- Strong degrees in `H.trace V(H)` equal strong degrees in `H`. -/
theorem strongDegree_trace_vertexSet (H : Hypergraph V) (x : V) :
    (H.trace V(H)).strongDegree x = H.strongDegree x := by
  have heq : (H.trace V(H)).strongIncEdges x = H.strongIncEdges x := by
    ext e; simp only [mem_strongIncEdges_iff, isMaximalEdge_iff]; constructor
    · rintro ⟨⟨he_tr, hmax⟩, hxe⟩
      obtain ⟨e₀, he₀, -, rfl⟩ := (H.mem_trace_edgeSet_iff).mp he_tr
      have he0 := Set.inter_eq_left.mpr (H.subset_vertexSet_of_mem_edgeSet he₀)
      rw [he0] at hmax hxe ⊢
      exact ⟨⟨he₀, fun f hf hef ↦ hmax f ((H.mem_trace_edgeSet_iff).mpr
        ⟨f, hf, ⟨x, hef hxe, H.mem_vertexSet_of_mem_edgeSet hf (hef hxe)⟩,
          Set.inter_eq_left.mpr (H.subset_vertexSet_of_mem_edgeSet hf)⟩) hef⟩, hxe⟩
    · rintro ⟨⟨he, hmax⟩, hxe⟩
      refine ⟨⟨(H.mem_trace_edgeSet_iff).mpr ⟨e, he, ⟨x, hxe,
        H.mem_vertexSet_of_mem_edgeSet he hxe⟩,
        Set.inter_eq_left.mpr (H.subset_vertexSet_of_mem_edgeSet he)⟩, fun f hf_tr hef ↦ ?_⟩, hxe⟩
      obtain ⟨f₀, hf₀, -, rfl⟩ := (H.mem_trace_edgeSet_iff).mp hf_tr
      rw [Set.inter_eq_left.mpr (H.subset_vertexSet_of_mem_edgeSet hf₀)] at hef ⊢
      exact hmax f₀ hf₀ hef
  simp [strongDegree_def, heq]

/-- Minimum strong degree of `H.trace V(H)` equals `H.minStrongDegree`. -/
theorem minStrongDegree_trace_vertexSet (H : Hypergraph V) :
    (H.trace V(H)).minStrongDegree = H.minStrongDegree := by
  simp only [minStrongDegree_def, trace_vertexSet, Set.inter_self]
  congr 1; ext d; simp [strongDegree_trace_vertexSet]

/-- When `E(H)` is finite and `V(H)` is nonempty, `H.minStrongDegree ≤ H.mightyDegeneracy`. -/
theorem minStrongDegree_le_mightyDegeneracy {H : Hypergraph V} (hE : E(H).Finite)
    (hne : V(H).Nonempty) : H.minStrongDegree ≤ H.mightyDegeneracy := by
  rw [← minStrongDegree_trace_vertexSet H]
  exact minStrongDegree_trace_le_mightyDegeneracy hE (isStrongSubset_vertexSet hne)

/-- Iterated trace `(H.trace S).trace W` equals `H.trace W` whenever `W ⊆ S`. -/
theorem trace_trace_of_subset (H : Hypergraph V) {W S : Set V} (hWS : W ⊆ S) :
    (H.trace S).trace W = H.trace W := by
  ext x
  · simp [Set.inter_assoc, Set.inter_eq_right.mpr hWS]
  · simp only [mem_trace_edgeSet_iff]; constructor
    · rintro ⟨_, ⟨e, he, -, rfl⟩, hne, rfl⟩
      rw [Set.inter_assoc, Set.inter_eq_right.mpr hWS] at hne ⊢; exact ⟨e, he, hne, rfl⟩
    · rintro ⟨e, he, hne, rfl⟩
      refine ⟨e ∩ S, ⟨e, he, hne.mono (Set.inter_subset_inter_right e hWS), rfl⟩, ?_, ?_⟩
      · rwa [Set.inter_assoc, Set.inter_eq_right.mpr hWS]
      · rw [Set.inter_assoc, Set.inter_eq_right.mpr hWS]

/-- Trace monotonicity of strong degree when `E(H)` is finite, `W ⊆ S`, and `x ∈ W`. -/
theorem strongDegree_trace_le_of_subset {H : Hypergraph V} (hE : E(H).Finite)
    {W S : Set V} (hWS : W ⊆ S) {x : V} (hxW : x ∈ W) :
    (H.trace W).strongDegree x ≤ (H.trace S).strongDegree x := by
  classical
  have hE_S := trace_finite_edgeSet hE S; have hE_W := trace_finite_edgeSet hE W
  have hpick : ∀ m : (H.trace W).strongIncEdges x,
      ∃ g : (H.trace S).strongIncEdges x, (m : Set V) ⊆ (g : Set V) ∧ (g : Set V) ∩ W = m := by
    intro m
    obtain ⟨e, heH, -, hme⟩ := (H.mem_trace_edgeSet_iff).mp m.2.1.1
    have hxe : x ∈ e := (hme ▸ m.2.2).1
    obtain ⟨g, hgmax, heg⟩ := exists_isMaximalEdge_superset hE_S
      ((H.mem_trace_edgeSet_iff).mpr ⟨e, heH, ⟨x, hxe, hWS hxW⟩, rfl⟩)
    have hxg : x ∈ g := heg ⟨hxe, hWS hxW⟩
    have hgW_edge : g ∩ W ∈ E(H.trace W) := by
      rw [← trace_trace_of_subset H hWS]
      exact (mem_trace_edgeSet_iff).mpr ⟨g, hgmax.1, ⟨x, hxg, hxW⟩, rfl⟩
    have hm_sub : (m : Set V) ⊆ g ∩ W := fun z hz ↦ by
      have hze : z ∈ e ∧ z ∈ W := by simpa [← hme] using hz
      exact ⟨heg ⟨hze.1, hWS hze.2⟩, hze.2⟩
    exact ⟨⟨g, hgmax, hxg⟩, hm_sub.trans Set.inter_subset_left,
      (m.2.1.2 (g ∩ W) hgW_edge hm_sub).symm⟩
  let φ : (H.trace W).strongIncEdges x → (H.trace S).strongIncEdges x :=
    fun m ↦ Classical.choose (hpick m)
  have hφinj : Function.Injective φ := fun m₁ m₂ heq ↦ Subtype.ext <| by
    calc (m₁ : Set V) = (φ m₁ : Set V) ∩ W := (Classical.choose_spec (hpick m₁)).2.symm
      _ = (φ m₂ : Set V) ∩ W := by rw [congrArg Subtype.val heq]
      _ = (m₂ : Set V) := (Classical.choose_spec (hpick m₂)).2
  have : Finite ((H.trace W).strongIncEdges x) :=
    hE_W.subset ((strongIncEdges_subset_incEdges _ x).trans ((H.trace W).incEdges_subset_edgeSet x))
  have : Finite ((H.trace S).strongIncEdges x) :=
    hE_S.subset ((strongIncEdges_subset_incEdges _ x).trans ((H.trace S).incEdges_subset_edgeSet x))
  simpa [strongDegree_def, Set.ncard_coe_finset] using Nat.card_le_card_of_injective φ hφinj

/-- Strong-subset peeling invariant for `H.strongSubsetOf (insert x R)`. -/
theorem strongSubsetOf_insert {H : Hypergraph V} (hE : E(H).Finite) {R : Set V}
    {x : V} (hxW : x ∈ H.strongSubsetOf R) :
    H.strongSubsetOf (insert x R) =
      H.strongSubsetOf R \ (insert x (⋃₀ (H.trace (H.strongSubsetOf R)).strongIncEdges x)) := by
  ext v; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_sUnion,
    mem_strongIncEdges_iff, not_or, not_exists, not_and]
  rw [mem_strongSubsetOf_iff, mem_strongSubsetOf_iff]
  constructor
  · rintro ⟨hvV, hvnxR, hvedges⟩
    refine ⟨⟨hvV, fun hvR ↦ hvnxR (Or.inr hvR),
        fun e he ⟨y, hy⟩ ↦ hvedges e he ⟨y, hy.1, Or.inr hy.2⟩⟩,
      fun hvx ↦ hvnxR (Or.inl hvx), fun m hm hvm ↦ ?_⟩
    obtain ⟨e, heH, -, rfl⟩ := (H.mem_trace_edgeSet_iff).mp hm.1.1
    exact hvedges e heH ⟨x, hm.2.1, Or.inl rfl⟩ hvm.1
  · rintro ⟨⟨hvV, hvR, hv_edges⟩, hvnx, hvK⟩
    have hvW : v ∈ H.strongSubsetOf R := mem_strongSubsetOf_iff.mpr ⟨hvV, hvR, hv_edges⟩
    refine ⟨hvV, fun hmem ↦ hmem.elim hvnx hvR, fun e he ⟨y, hye, hyR⟩ hve ↦ ?_⟩
    rcases hyR with rfl | hyR
    · obtain ⟨m, hmmax, hem⟩ := exists_isMaximalEdge_superset
        (trace_finite_edgeSet hE (H.strongSubsetOf R))
        ((H.mem_trace_edgeSet_iff).mpr ⟨e, he, ⟨y, hye, hxW⟩, rfl⟩)
      exact hvK m ⟨hmmax, hem ⟨hye, hxW⟩⟩ (hem ⟨hve, hvW⟩)
    · exact hv_edges e he ⟨y, hye, hyR⟩ hve

end StrongDegreeAndDegeneracy

section GreedyHelpers

variable {V : Type*}

private lemma strongSubsetOf_insert_subset {H : Hypergraph V} (R : Set V) (x : V) :
    H.strongSubsetOf (insert x R) ⊆ H.strongSubsetOf R := fun v hv ↦ by
  rw [mem_strongSubsetOf_iff] at hv ⊢
  exact ⟨hv.1, fun hvR ↦ hv.2.1 (Set.mem_insert_of_mem x hvR),
    fun e he ⟨y, hye, hyR⟩ ↦ hv.2.2 e he ⟨y, hye, Set.mem_insert_of_mem x hyR⟩⟩

private lemma strongSubsetOf_insert_ncard_lt {H : Hypergraph V} (hV : V(H).Finite)
    {R : Set V} {x : V} (hxW : x ∈ H.strongSubsetOf R) :
    (H.strongSubsetOf (insert x R)).ncard < (H.strongSubsetOf R).ncard :=
  Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨strongSubsetOf_insert_subset R x,
    fun heq ↦ (mem_strongSubsetOf_iff.mp (heq ▸ hxW)).2.1 (Set.mem_insert x R)⟩)
    (hV.subset (strongSubsetOf_subset_vertexSet H R))

private lemma isTwoIndepSet_insert_of_mem_strongSubsetOf {H : Hypergraph V} {R : Set V}
    (hR : H.IsTwoIndepSet R) {x : V} (hxW : x ∈ H.strongSubsetOf R) :
    H.IsTwoIndepSet (insert x R) := by
  rw [isTwoIndepSet_iff] at hR ⊢
  refine ⟨Set.insert_subset (strongSubsetOf_subset_vertexSet H R hxW) hR.1,
    fun u hu v hv huv e he ⟨hue, hve⟩ ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hu with rfl | huR <;>
    rcases Set.mem_insert_iff.mp hv with rfl | hvR
  · exact huv rfl
  · exact (mem_strongSubsetOf_iff.mp hxW).2.2 e he ⟨v, hve, hvR⟩ hue
  · exact (mem_strongSubsetOf_iff.mp hxW).2.2 e he ⟨u, hue, huR⟩ hve
  · exact hR.2 u huR v hvR huv e he ⟨hue, hve⟩

private noncomputable def greedyCoverAux (H : Hypergraph V) (hV : V(H).Finite)
    (R : Set V) : Set (Set V) × List V :=
  @dite _ (H.strongSubsetOf R).Nonempty (Classical.propDecidable _)
    (fun hne ↦
      have hV_W : V(H.trace (H.strongSubsetOf R)).Nonempty := by
        rw [trace_vertexSet,
          Set.inter_eq_right.mpr (strongSubsetOf_subset_vertexSet H R)]; exact hne
      let hmin := exists_mem_strongDegree_eq_minStrongDegree hV_W
      let x := Classical.choose hmin
      let extEdge : Set V → Set V := fun m ↦
        @dite _ (m ∈ E(H.trace (H.strongSubsetOf R))) (Classical.propDecidable _)
          (fun hm ↦ Classical.choose ((H.mem_trace_edgeSet_iff).mp hm)) (fun _ ↦ ∅)
      let rest := greedyCoverAux H hV (insert x R)
      (extEdge '' (H.trace (H.strongSubsetOf R)).strongIncEdges x ∪ rest.1, x :: rest.2))
    (fun _ ↦ (∅, []))
termination_by (H.strongSubsetOf R).ncard
decreasing_by exact strongSubsetOf_insert_ncard_lt hV ((Classical.choose_spec hmin).1.2)

private lemma greedyCoverAux_spec (H : Hypergraph V) (hV : V(H).Finite) (hcov : H.IsEdgeCovering) :
    ∀ (n : ℕ) (R : Set V), (H.strongSubsetOf R).ncard = n → R ⊆ V(H) → H.IsTwoIndepSet R →
      let res := greedyCoverAux H hV R
      res.1 ⊆ E(H) ∧ res.1.Finite ∧ res.2.Nodup ∧
        (∀ v ∈ res.2, v ∈ H.strongSubsetOf R) ∧
        H.IsTwoIndepSet (R ∪ {v | v ∈ res.2}) ∧
        H.strongSubsetOf (R ∪ {v | v ∈ res.2}) = ∅ ∧
        H.strongSubsetOf R ⊆ ⋃₀ res.1 ∧
        res.1.ncard ≤ H.mightyDegeneracy * res.2.length := by
  intro n; classical
  refine Nat.strong_induction_on n fun n ih R hcard hRV hRind ↦ ?_
  have hE := H.finite_edgeSet_of_finite_vertexSet hV
  dsimp only; rw [greedyCoverAux.eq_1]
  split_ifs with hne
  · set W := H.strongSubsetOf R
    have hV_W : V(H.trace W).Nonempty := by
      rw [trace_vertexSet, Set.inter_eq_right.mpr (strongSubsetOf_subset_vertexSet H R)]; exact hne
    set hmin := exists_mem_strongDegree_eq_minStrongDegree hV_W
    set x := Classical.choose hmin
    have hxV_W := (Classical.choose_spec hmin).1; have hxW : x ∈ W := hxV_W.2
    let extEdge : Set V → Set V := fun m ↦
      if hm : m ∈ E(H.trace W) then Classical.choose ((H.mem_trace_edgeSet_iff).mp hm) else ∅
    let Cx := extEdge '' (H.trace W).strongIncEdges x
    obtain ⟨hC_sub, hC_fin, hnodup_r, hmem_r, hind_r, hemp_r, hcov_r, hncard_r⟩ :=
      ih (H.strongSubsetOf (insert x R)).ncard (hcard ▸ strongSubsetOf_insert_ncard_lt hV hxW)
        (insert x R) rfl (Set.insert_subset (strongSubsetOf_subset_vertexSet H R hxW) hRV)
        (isTwoIndepSet_insert_of_mem_strongSubsetOf hRind hxW)
    have hCx_sub : Cx ⊆ E(H) := by
      rintro _ ⟨m, hm, rfl⟩
      have hmE := (strongIncEdges_subset_incEdges _ x hm).1
      dsimp only [extEdge]; split_ifs
      exact (Classical.choose_spec ((H.mem_trace_edgeSet_iff).mp hmE)).1
    have hunion_eq : R ∪ {v | v ∈ x :: (greedyCoverAux H hV (insert x R)).2} =
        insert x R ∪ {v | v ∈ (greedyCoverAux H hV (insert x R)).2} := by
      ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]; tauto
    have hW_cov : W ⊆ ⋃₀ (Cx ∪ (greedyCoverAux H hV (insert x R)).1) := fun v hvW ↦ by
      by_cases hv_next : v ∈ H.strongSubsetOf (insert x R)
      · exact Set.sUnion_mono Set.subset_union_right (hcov_r hv_next)
      · have hv_step : v ∈ insert x (⋃₀ (H.trace W).strongIncEdges x) := by
          by_contra hv_not; exact hv_next (strongSubsetOf_insert hE hxW ▸ ⟨hvW, hv_not⟩)
        have hinc_ne : ((H.trace W).strongIncEdges x).Nonempty := by
          have hspos := one_le_strongDegree_of_isEdgeCovering (trace_finite_edgeSet hE W)
            (isEdgeCovering_trace hcov W) hxV_W
          rw [strongDegree_def] at hspos; exact Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hspos)
        obtain ⟨m, hm, hvm⟩ : ∃ m ∈ (H.trace W).strongIncEdges x, v ∈ m := by
          rcases Set.mem_insert_iff.mp hv_step with rfl | hvm
          · obtain ⟨m₀, hm₀⟩ := hinc_ne; exact ⟨m₀, hm₀, (mem_strongIncEdges_iff.mp hm₀).2⟩
          · exact Set.mem_sUnion.mp hvm
        have hmE := (strongIncEdges_subset_incEdges _ x hm).1
        have hv_ext : v ∈ extEdge m := by
          dsimp only [extEdge]; split_ifs
          exact ((Classical.choose_spec ((H.mem_trace_edgeSet_iff).mp hmE)).2.2.symm ▸ hvm).1
        exact Set.mem_sUnion.mpr ⟨extEdge m, Or.inl (Set.mem_image_of_mem extEdge hm), hv_ext⟩
    have hCx_card : Cx.ncard ≤ H.mightyDegeneracy := by
      have h1 := Set.ncard_image_le (f := extEdge) ((trace_finite_edgeSet hE W).subset
        ((strongIncEdges_subset_incEdges _ x).trans ((H.trace W).incEdges_subset_edgeSet x)))
      rw [← strongDegree_def, (Classical.choose_spec hmin).2] at h1
      exact h1.trans (minStrongDegree_trace_le_mightyDegeneracy hE ⟨hne, R, hRV, rfl⟩)
    refine ⟨Set.union_subset hCx_sub hC_sub, (hE.subset hCx_sub).union hC_fin,
      List.nodup_cons.mpr ⟨fun hxmem ↦
        (mem_strongSubsetOf_iff.mp (hmem_r x hxmem)).2.1 (Set.mem_insert x R), hnodup_r⟩,
      fun v hv ↦ (List.mem_cons.mp hv).elim (fun h ↦ h ▸ hxW)
        (fun h ↦ strongSubsetOf_insert_subset R x (hmem_r v h)),
      hunion_eq ▸ hind_r, hunion_eq ▸ hemp_r, hW_cov, ?_⟩
    calc (Cx ∪ (greedyCoverAux H hV (insert x R)).1).ncard
        ≤ Cx.ncard + (greedyCoverAux H hV (insert x R)).1.ncard := Set.ncard_union_le _ _
      _ ≤ H.mightyDegeneracy +
          H.mightyDegeneracy * (greedyCoverAux H hV (insert x R)).2.length :=
        Nat.add_le_add hCx_card hncard_r
      _ = H.mightyDegeneracy * ((greedyCoverAux H hV (insert x R)).2.length + 1) := by
        rw [Nat.mul_succ, Nat.add_comm]
  · have hWemp : H.strongSubsetOf R = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨Set.empty_subset _, Set.finite_empty, List.nodup_nil,
      fun _ h ↦ absurd h (List.not_mem_nil), by simpa using hRind, by simpa using hWemp,
      by rw [hWemp]; exact Set.empty_subset _, by simp⟩

end GreedyHelpers

end Hypergraph

end

public section

namespace Hypergraph

open scoped Finset

section GreedyEdgeCoverAndDuality

variable {V : Type*}

/-- Greedy strong-subset peeling procedure on a hypergraph `H` with finite vertex set `V(H)`. -/
noncomputable def greedyEdgeCover (H : Hypergraph V) (hV : V(H).Finite) :
    Set (Set V) × Set V × List V :=
  let res := greedyCoverAux H hV ∅; (res.1, {v | v ∈ res.2}, res.2)

/-- Correctness and cardinality guarantees for `Hypergraph.greedyEdgeCover`. -/
theorem greedyEdgeCover_spec {H : Hypergraph V} (hV : V(H).Finite) (hcov : H.IsEdgeCovering) :
    let res := H.greedyEdgeCover hV
    let C := res.1
    let X := res.2.1
    let xs := res.2.2
    H.IsEdgeCover C ∧ C.Finite ∧ H.IsTwoIndepSet X ∧ X.Finite ∧
      xs.Nodup ∧ (∀ v, v ∈ xs ↔ v ∈ X) ∧ xs.length = X.ncard ∧ X.ncard ≤ V(H).ncard ∧
      C.ncard ≤ H.mightyDegeneracy * X.ncard := by
  classical
  have hspec := greedyCoverAux_spec H hV hcov (H.strongSubsetOf ∅).ncard ∅ rfl
    (Set.empty_subset _) (isTwoIndepSet_empty H)
  simp only [strongSubsetOf_empty, Set.empty_union] at hspec
  obtain ⟨hCsub, hCfin, hnodup, -, hind, -, hVcov, hcard⟩ := hspec
  dsimp only [greedyEdgeCover]
  have hXsub : {v | v ∈ (greedyCoverAux H hV ∅).2} ⊆ V(H) := (isTwoIndepSet_iff.mp hind).1
  have hXcard : (greedyCoverAux H hV ∅).2.length =
      ({v | v ∈ (greedyCoverAux H hV ∅).2} : Set V).ncard := by
    have hcoe : ({v | v ∈ (greedyCoverAux H hV ∅).2} : Set V) =
        ((greedyCoverAux H hV ∅).2.toFinset : Set V) := by ext v; simp
    rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]
  refine ⟨⟨hCsub, Set.Subset.antisymm ((Set.sUnion_subset_sUnion hCsub).trans
    H.sUnion_edgeSet_subset_vertexSet) hVcov⟩, hCfin, hind, hV.subset hXsub, hnodup,
    fun _ ↦ Iff.rfl, hXcard, Set.ncard_le_ncard hXsub hV, hXcard ▸ hcard⟩

/-- Existence of a finite edge cover `C` and `2`-independent set `X` bounded by
`H.mightyDegeneracy`. -/
theorem exists_isEdgeCover_isTwoIndepSet_ncard_le_mightyDegeneracy {H : Hypergraph V}
    (hV : V(H).Finite) (hcov : H.IsEdgeCovering) :
    ∃ C X, H.IsEdgeCover C ∧ C.Finite ∧ H.IsTwoIndepSet X ∧ X.Finite ∧
      C.ncard ≤ H.mightyDegeneracy * X.ncard := by
  obtain ⟨hC, hCfin, hX, hXfin, -, -, -, -, hcard⟩ := greedyEdgeCover_spec hV hcov
  exact ⟨_, _, hC, hCfin, hX, hXfin, hcard⟩

/-- Existence of a finite edge cover `C` and `2`-independent set `X` bounded by
`H.strongDegeneracy`. -/
theorem exists_isEdgeCover_isTwoIndepSet_ncard_le_strongDegeneracy {H : Hypergraph V}
    (hV : V(H).Finite) (hcov : H.IsEdgeCovering) :
    ∃ C X, H.IsEdgeCover C ∧ C.Finite ∧ H.IsTwoIndepSet X ∧ X.Finite ∧
      C.ncard ≤ H.strongDegeneracy * X.ncard := by
  obtain ⟨C, X, hC, hCfin, hX, hXfin, hle⟩ :=
    exists_isEdgeCover_isTwoIndepSet_ncard_le_mightyDegeneracy hV hcov
  exact ⟨C, X, hC, hCfin, hX, hXfin, hle.trans (Nat.mul_le_mul_right X.ncard
    (mightyDegeneracy_le_strongDegeneracy (H.finite_edgeSet_of_finite_vertexSet hV)))⟩

/-- Upper bound `H.edgeCoverNum ≤ (H.mightyDegeneracy : ℕ∞) * (H.twoIndepNum : ℕ∞)`. -/
theorem edgeCoverNum_le_mightyDegeneracy_mul_twoIndepNum {H : Hypergraph V}
    (hV : V(H).Finite) (hcov : H.IsEdgeCovering) :
    H.edgeCoverNum ≤ (H.mightyDegeneracy : ℕ∞) * (H.twoIndepNum : ℕ∞) := by
  obtain ⟨C, X, hC, hCfin, hX, -, hle⟩ :=
    exists_isEdgeCover_isTwoIndepSet_ncard_le_mightyDegeneracy hV hcov
  calc H.edgeCoverNum ≤ C.encard := hC.edgeCoverNum_le_encard
    _ = (C.ncard : ℕ∞) := hCfin.cast_ncard_eq.symm
    _ ≤ ((H.mightyDegeneracy * X.ncard : ℕ) : ℕ∞) := Nat.cast_le.mpr hle
    _ = (H.mightyDegeneracy : ℕ∞) * (X.ncard : ℕ∞) := Nat.cast_mul _ _
    _ ≤ (H.mightyDegeneracy : ℕ∞) * (H.twoIndepNum : ℕ∞) :=
      mul_le_mul_right (Nat.cast_le.mpr (hX.ncard_le_twoIndepNum hV)) _

/-- Upper bound `H.edgeCoverNum ≤ (H.strongDegeneracy : ℕ∞) * (H.twoIndepNum : ℕ∞)`. -/
theorem edgeCoverNum_le_strongDegeneracy_mul_twoIndepNum {H : Hypergraph V}
    (hV : V(H).Finite) (hcov : H.IsEdgeCovering) :
    H.edgeCoverNum ≤ (H.strongDegeneracy : ℕ∞) * (H.twoIndepNum : ℕ∞) :=
  (edgeCoverNum_le_mightyDegeneracy_mul_twoIndepNum hV hcov).trans
    (mul_le_mul_left (Nat.cast_le.mpr
      (mightyDegeneracy_le_strongDegeneracy (H.finite_edgeSet_of_finite_vertexSet hV))) _)

/-- Duality `H.dual.edgeCoverNum = H.vertexCoverNum` when `V(H)` is finite and `H` has nonempty
hyperedges. -/
theorem edgeCoverNum_dual_eq_vertexCoverNum {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) : H.dual.edgeCoverNum = H.vertexCoverNum := by
  classical
  refine le_antisymm ?_ ?_
  · rw [vertexCoverNum_def]; refine le_sInf ?_; rintro _ ⟨T, hT, rfl⟩
    let T' := T ∩ V(H)
    let f : V(H) → Set E(H) := fun v ↦ {e : E(H) | (v : V) ∈ (e : Set V)}
    let S : Set V(H) := {v : V(H) | (v : V) ∈ T'}
    have : Finite V(H) := hV.to_subtype; have hSfin : S.Finite := Set.toFinite S
    have hCcov : H.dual.IsEdgeCover (f '' S) := by
      rw [isEdgeCover_iff_forall_mem]
      refine ⟨by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩, fun e _ ↦ ?_⟩
      obtain ⟨x, hxe, hxT'⟩ := hT.inter_vertexSet e.1 e.2
      have hxV := H.mem_vertexSet_of_mem_edgeSet e.2 hxe
      exact ⟨f ⟨x, hxV⟩, ⟨⟨x, hxV⟩, hxT', rfl⟩, hxe⟩
    have himg : Subtype.val '' S = T' := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right, S]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨Set.inter_subset_right hx, hx⟩⟩
    calc H.dual.edgeCoverNum ≤ (f '' S).encard := hCcov.edgeCoverNum_le_encard
      _ = ((f '' S).ncard : ℕ∞) := (hSfin.image f).cast_ncard_eq.symm
      _ ≤ (T'.ncard : ℕ∞) := Nat.cast_le.mpr ((Set.ncard_image_le hSfin).trans
          (by rw [← himg, Set.ncard_image_of_injective S Subtype.val_injective]))
      _ = T'.encard := (hV.subset Set.inter_subset_right).cast_ncard_eq
      _ ≤ T.encard := Set.encard_le_encard Set.inter_subset_left
  · obtain ⟨C, hC, hCcard⟩ := exists_isEdgeCover_encard_eq_edgeCoverNum
      ((isEdgeCovering_iff H.dual).mp (H.isEdgeCovering_dual hne))
    let g : C → V := fun s ↦
      ((Classical.choose ((mem_dual_edgeSet_iff H).mp (hC.subset_edgeSet s.2)) : V(H)) : V)
    have hTcov : H.IsVertexCover (Set.range g) := fun e he ↦ by
      have heV : (⟨e, he⟩ : E(H)) ∈ V(H.dual) := trivial
      obtain ⟨s, hsC, hes⟩ := hC.exists_mem heV
      have hspec := Classical.choose_spec
        ((mem_dual_edgeSet_iff H).mp (hC.subset_edgeSet (⟨s, hsC⟩ : C).2))
      have hes' : (⟨e, he⟩ : E(H)) ∈ ((⟨s, hsC⟩ : C) : Set E(H)) := hes
      rw [← hspec] at hes'
      exact ⟨g ⟨s, hsC⟩, hes', ⟨⟨s, hsC⟩, rfl⟩⟩
    calc H.vertexCoverNum ≤ (Set.range g).encard := hTcov.vertexCoverNum_le_encard
      _ = (g '' Set.univ).encard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set C).encard := Set.encard_image_le g Set.univ
      _ = C.encard := by rw [Set.encard_univ, ENat.card_coe_set_eq]
      _ = H.dual.edgeCoverNum := hCcard

/-- Duality `(H.dual.twoIndepNum : ℕ∞) = H.matchingNum` when `V(H)` is finite. -/
theorem twoIndepNum_dual_eq_matchingNum {H : Hypergraph V} (hV : V(H).Finite) :
    (H.dual.twoIndepNum : ℕ∞) = H.matchingNum := by
  have hE := H.finite_edgeSet_of_finite_vertexSet hV; have hVdual := H.dual_finite_vertexSet hV
  refine le_antisymm ?_ ?_
  · obtain ⟨X, hX, hXfin, hXcard⟩ := exists_isTwoIndepSet_ncard_eq_twoIndepNum hVdual
    let M : Set (Set V) := Subtype.val '' X
    have hM : H.IsMatching M := ⟨by rintro _ ⟨e, _, rfl⟩; exact e.2, by
      rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
      rw [Set.disjoint_left]; intro v hv₁ hv₂
      exact (isTwoIndepSet_iff.mp hX).2 e₁ he₁ e₂ he₂ (fun h ↦ hne (congrArg Subtype.val h))
        {e : E(H) | v ∈ (e : Set V)} ⟨⟨v, H.mem_vertexSet_of_mem_edgeSet e₁.2 hv₁⟩, rfl⟩
        ⟨hv₁, hv₂⟩⟩
    calc (H.dual.twoIndepNum : ℕ∞) = (X.ncard : ℕ∞) := by rw [hXcard]
      _ = (M.ncard : ℕ∞) := by rw [Set.ncard_image_of_injective X Subtype.val_injective]
      _ = M.encard := (hXfin.image Subtype.val).cast_ncard_eq
      _ ≤ H.matchingNum := hM.encard_le_matchingNum
  · rw [matchingNum_def]; refine sSup_le ?_; rintro _ ⟨M, hM, rfl⟩
    let X : Set E(H) := {e : E(H) | (e : Set V) ∈ M}
    have hX : H.dual.IsTwoIndepSet X := by
      rw [isTwoIndepSet_iff]
      refine ⟨Set.subset_univ _, fun e₁ he₁ e₂ he₂ hne s ⟨v, hvs⟩ ⟨hv₁, hv₂⟩ ↦ ?_⟩
      subst hvs; exact Set.disjoint_left.mp (hM.2 he₁ he₂ (Subtype.coe_ne_coe.mpr hne)) hv₁ hv₂
    have himg : Subtype.val '' X = M := by
      ext e; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right, X]
      exact ⟨fun ⟨_, heM⟩ ↦ heM, fun heM ↦ ⟨hM.1 heM, heM⟩⟩
    calc M.encard = (M.ncard : ℕ∞) := (hE.subset hM.1).cast_ncard_eq.symm
      _ = (X.ncard : ℕ∞) := by rw [← himg, Set.ncard_image_of_injective X Subtype.val_injective]
      _ ≤ (H.dual.twoIndepNum : ℕ∞) := Nat.cast_le.mpr (hX.ncard_le_twoIndepNum hVdual)

/-- Dual transversal bound `H.vertexCoverNum ≤ (H.dual.mightyDegeneracy : ℕ∞) * H.matchingNum`. -/
theorem vertexCoverNum_le_mightyDegeneracy_dual_mul_matchingNum {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    H.vertexCoverNum ≤ (H.dual.mightyDegeneracy : ℕ∞) * H.matchingNum := by
  have h := edgeCoverNum_le_mightyDegeneracy_mul_twoIndepNum
    (H.dual_finite_vertexSet hV) (H.isEdgeCovering_dual hne)
  rwa [edgeCoverNum_dual_eq_vertexCoverNum hV hne, twoIndepNum_dual_eq_matchingNum hV] at h

end GreedyEdgeCoverAndDuality

end Hypergraph

end

@[expose] public section

namespace Hypergraph

open scoped Finset

section GreedyPeeling

variable {V : Type*}

/-- Suffix vertex set `{xs[i], xs[i+1], ..., xs[n-1]}` remaining at step `i`. -/
def peelSuffix (xs : List V) (i : Fin xs.length) : Set V :=
  {v | ∃ j : Fin xs.length, i ≤ j ∧ xs[j] = v}

/-- Definitional unfolding of `Hypergraph.peelSuffix`. -/
lemma peelSuffix_def (xs : List V) (i : Fin xs.length) :
    peelSuffix xs i = {v | ∃ j : Fin xs.length, i ≤ j ∧ xs[j] = v} := rfl

/-- Membership characterization for `Hypergraph.peelSuffix`. -/
@[simp] theorem mem_peelSuffix_iff {xs : List V} {i : Fin xs.length} {v : V} :
    v ∈ peelSuffix xs i ↔ ∃ j : Fin xs.length, i ≤ j ∧ xs[j] = v := Iff.rfl

/-- `xs[i]` belongs to `peelSuffix xs i`. -/
theorem getElem_mem_peelSuffix (xs : List V) (i : Fin xs.length) : xs[i] ∈ peelSuffix xs i :=
  ⟨i, le_rfl, rfl⟩

/-- Every peeling suffix is nonempty. -/
theorem peelSuffix_nonempty (xs : List V) (i : Fin xs.length) : (peelSuffix xs i).Nonempty :=
  ⟨xs[i], getElem_mem_peelSuffix xs i⟩

private lemma peelSuffix_cons_zero (x : V) (xs : List V) :
    peelSuffix (x :: xs) ⟨0, Nat.succ_pos _⟩ = {v | v ∈ x :: xs} := by
  ext v; simp only [mem_peelSuffix_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨j, _, h⟩ ↦ h ▸ List.getElem_mem j.2,
    fun hv ↦ by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv; exact ⟨⟨j, hj⟩, Fin.zero_le _, rfl⟩⟩

private lemma peelSuffix_cons_succ (x : V) (xs : List V) (i : Fin xs.length) :
    peelSuffix (x :: xs) i.succ = peelSuffix xs i := by
  ext v; simp only [mem_peelSuffix_iff]
  refine ⟨?_, fun ⟨j, hij, h⟩ ↦ ⟨j.succ, Fin.succ_le_succ_iff.mpr hij, h⟩⟩
  rintro ⟨⟨_ | m, hm⟩, hij, rfl⟩
  · exact absurd hij (Nat.not_succ_le_zero _)
  · exact ⟨⟨m, Nat.lt_of_succ_lt_succ hm⟩, Nat.le_of_succ_le_succ hij, rfl⟩

/-- `xs` is a peeling order of `H` if `xs.Nodup` and its elements are `V(H)`. -/
def IsPeelOrder (H : Hypergraph V) (xs : List V) : Prop := xs.Nodup ∧ ∀ v : V, v ∈ xs ↔ v ∈ V(H)

/-- Definitional unfolding of `Hypergraph.IsPeelOrder`. -/
lemma isPeelOrder_def (H : Hypergraph V) (xs : List V) :
    H.IsPeelOrder xs = (xs.Nodup ∧ ∀ v : V, v ∈ xs ↔ v ∈ V(H)) := rfl

/-- Characterization of `Hypergraph.IsPeelOrder`. -/
theorem isPeelOrder_iff {H : Hypergraph V} {xs : List V} :
    H.IsPeelOrder xs ↔ xs.Nodup ∧ ∀ v : V, v ∈ xs ↔ v ∈ V(H) := Iff.rfl

/-- Every peeling suffix of a peeling order is a subset of `V(H)`. -/
theorem IsPeelOrder.peelSuffix_subset_vertexSet {H : Hypergraph V} {xs : List V}
    (hxs : H.IsPeelOrder xs) (i : Fin xs.length) : peelSuffix xs i ⊆ V(H) := by
  rintro v ⟨j, -, rfl⟩; exact (hxs.2 _).mp (List.getElem_mem j.2)

/-- Length of any peeling order equals `V(H).ncard` when `V(H)` is finite. -/
theorem IsPeelOrder.length_eq_ncard {H : Hypergraph V} (hV : V(H).Finite) {xs : List V}
    (hxs : H.IsPeelOrder xs) : xs.length = V(H).ncard := by
  classical
  have hset : xs.toFinset = hV.toFinset := by
    ext v; simp only [List.mem_toFinset, Set.Finite.mem_toFinset]; exact hxs.2 v
  rw [← List.toFinset_card_of_nodup hxs.1, hset, Set.ncard_eq_toFinset_card V(H) hV]

/-- Peeling strong degree of `xs` in `H`. -/
noncomputable def peelStrongDeg (H : Hypergraph V) (xs : List V) : ℕ :=
  Finset.univ.sup fun i : Fin xs.length ↦ (H.trace (peelSuffix xs i)).strongDegree xs[i]

/-- Definitional unfolding of `Hypergraph.peelStrongDeg`. -/
lemma peelStrongDeg_def (H : Hypergraph V) (xs : List V) :
    H.peelStrongDeg xs =
      Finset.univ.sup fun i : Fin xs.length ↦ (H.trace (peelSuffix xs i)).strongDegree xs[i] :=
  rfl

/-- Each step's strong degree is at most `H.peelStrongDeg xs`. -/
theorem le_peelStrongDeg (H : Hypergraph V) (xs : List V) (i : Fin xs.length) :
    (H.trace (peelSuffix xs i)).strongDegree xs[i] ≤ H.peelStrongDeg xs :=
  Finset.le_sup (f := fun j : Fin xs.length ↦
    (H.trace (peelSuffix xs j)).strongDegree xs[j]) (Finset.mem_univ i)

/-- Universal upper-bound characterization of `H.peelStrongDeg xs`. -/
theorem peelStrongDeg_le_iff {H : Hypergraph V} {xs : List V} {k : ℕ} :
    H.peelStrongDeg xs ≤ k ↔
      ∀ i : Fin xs.length, (H.trace (peelSuffix xs i)).strongDegree xs[i] ≤ k :=
  ⟨fun h i ↦ (le_peelStrongDeg H xs i).trans h, fun h ↦ Finset.sup_le fun i _ ↦ h i⟩

/-- For any peeling order `xs` of `H`, `H.strongDegeneracy ≤ H.peelStrongDeg xs`. -/
theorem strongDegeneracy_le_peelStrongDeg {H : Hypergraph V} (hE : E(H).Finite) {xs : List V}
    (hxs : H.IsPeelOrder xs) : H.strongDegeneracy ≤ H.peelStrongDeg xs := by
  classical
  refine strongDegeneracy_le fun S hSV hSne ↦ ?_
  let A : Finset (Fin xs.length) := Finset.univ.filter fun i ↦ xs[i] ∈ S
  have hAne : A.Nonempty := by
    obtain ⟨w, hwS⟩ := hSne
    obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem ((hxs.2 w).mpr (hSV hwS))
    exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hkw] using hwS⟩⟩
  let j := A.min' hAne
  have hj_mem : xs[j] ∈ S := (Finset.mem_filter.mp (A.min'_mem hAne)).2
  have hSsub : S ⊆ peelSuffix xs j := fun w hwS ↦ by
    obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem ((hxs.2 w).mpr (hSV hwS))
    exact ⟨⟨k, hk⟩, A.min'_le ⟨k, hk⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hkw] using hwS⟩), hkw⟩
  exact (minStrongDegree_le_strongDegree (⟨hSV hj_mem, hj_mem⟩ : xs[j] ∈ V(H.trace S))).trans
    ((strongDegree_trace_le_of_subset hE hSsub hj_mem).trans (le_peelStrongDeg H xs j))

/-- `xs` is a greedy strong-degree sequence of `H` if `xs` is a peeling order and each `xs[i]`
attains `(H.trace (peelSuffix xs i)).minStrongDegree`. -/
def IsGreedyStrongDegSeq (H : Hypergraph V) (xs : List V) : Prop :=
  H.IsPeelOrder xs ∧
    ∀ i : Fin xs.length,
      (H.trace (peelSuffix xs i)).strongDegree xs[i] =
        (H.trace (peelSuffix xs i)).minStrongDegree

/-- Definitional unfolding of `Hypergraph.IsGreedyStrongDegSeq`. -/
lemma isGreedyStrongDegSeq_def (H : Hypergraph V) (xs : List V) :
    H.IsGreedyStrongDegSeq xs =
      (H.IsPeelOrder xs ∧
        ∀ i : Fin xs.length,
          (H.trace (peelSuffix xs i)).strongDegree xs[i] =
            (H.trace (peelSuffix xs i)).minStrongDegree) := rfl

/-- Characterization of `Hypergraph.IsGreedyStrongDegSeq`. -/
theorem isGreedyStrongDegSeq_iff {H : Hypergraph V} {xs : List V} :
    H.IsGreedyStrongDegSeq xs ↔
      H.IsPeelOrder xs ∧
        ∀ i : Fin xs.length,
          (H.trace (peelSuffix xs i)).strongDegree xs[i] =
            (H.trace (peelSuffix xs i)).minStrongDegree := Iff.rfl

/-- Every hypergraph `H` with finite vertex set `V(H)` admits a greedy strong-degree peeling
sequence. -/
theorem exists_isGreedyStrongDegSeq {H : Hypergraph V} (hV : V(H).Finite) :
    ∃ xs : List V, H.IsGreedyStrongDegSeq xs := by
  classical
  suffices h : ∀ (n : ℕ) (S : Set V), S.ncard = n → S ⊆ V(H) →
      ∃ xs : List V, xs.Nodup ∧ (∀ v, v ∈ xs ↔ v ∈ S) ∧
        ∀ i : Fin xs.length,
          (H.trace (peelSuffix xs i)).strongDegree xs[i] =
            (H.trace (peelSuffix xs i)).minStrongDegree from
    let ⟨xs, hnodup, hmem, hmin⟩ := h V(H).ncard V(H) rfl Set.Subset.rfl
    ⟨xs, ⟨hnodup, hmem⟩, hmin⟩
  intro n
  refine Nat.strong_induction_on n fun n ih S hcard hSV ↦ ?_
  by_cases hSne : S.Nonempty
  · have hV_S : V(H.trace S).Nonempty := by
      rw [trace_vertexSet, Set.inter_eq_right.mpr hSV]; exact hSne
    obtain ⟨x, hxV, hxs_deg⟩ := exists_mem_strongDegree_eq_minStrongDegree hV_S
    obtain ⟨rest, hnodup_r, hmem_r, hmin_r⟩ := ih (S \ {x}).ncard
      (hcard ▸ Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hxV.2) (hV.subset hSV))
      (S \ {x}) rfl (Set.sdiff_subset.trans hSV)
    have hmem : ∀ v, v ∈ x :: rest ↔ v ∈ S := fun v ↦ by
      rw [List.mem_cons, hmem_r v]
      refine ⟨?_, fun hvS ↦ if hvx : v = x then Or.inl hvx else Or.inr ⟨hvS, hvx⟩⟩
      rintro (rfl | ⟨hvS, _⟩)
      · exact hxV.2
      · exact hvS
    refine ⟨x :: rest, List.nodup_cons.mpr ⟨fun hm ↦ ((hmem_r x).mp hm).2 rfl, hnodup_r⟩,
      hmem, fun i ↦ ?_⟩
    rcases i with ⟨_ | k, hk⟩
    · rw [show (⟨0, hk⟩ : Fin (x :: rest).length) = ⟨0, Nat.succ_pos _⟩ from rfl,
        peelSuffix_cons_zero, show {v | v ∈ x :: rest} = S from Set.ext hmem]
      exact hxs_deg
    · have hk' : k < rest.length := by simp only [List.length_cons] at hk; omega
      rw [show (⟨k + 1, hk⟩ : Fin (x :: rest).length) = Fin.succ ⟨k, hk'⟩ from rfl,
        peelSuffix_cons_succ]
      exact hmin_r ⟨k, hk'⟩
  · have hSemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
    exact ⟨[], List.nodup_nil, fun v ↦ by simp [hSemp], fun i ↦ Fin.elim0 i⟩

/-- Every greedy strong-degree peeling sequence attains `H.strongDegeneracy`. -/
theorem IsGreedyStrongDegSeq.peelStrongDeg_eq_strongDegeneracy {H : Hypergraph V}
    (hE : E(H).Finite) {xs : List V} (hxs : H.IsGreedyStrongDegSeq xs) :
    H.peelStrongDeg xs = H.strongDegeneracy := by
  refine le_antisymm ?_ (strongDegeneracy_le_peelStrongDeg hE hxs.1)
  rw [peelStrongDeg_le_iff]; intro i; rw [hxs.2 i]
  exact minStrongDegree_trace_le_strongDegeneracy hE
    (hxs.1.peelSuffix_subset_vertexSet i) (peelSuffix_nonempty xs i)

end GreedyPeeling

section Witness

/-- Concrete witness on `Fin 2` where every degeneracy, `2`-independence, and edge-cover
parameter equals `1`. -/
theorem exists_nontrivial_strongDegeneracy_witnesses :
    ∃ H : Hypergraph (Fin 2), V(H) = Set.univ ∧ H.IsEdgeCovering ∧
      H.mightyDegeneracy = 1 ∧ H.strongDegeneracy = 1 ∧ H.degeneracy = 1 ∧
      H.twoIndepNum = 1 ∧ H.edgeCoverNum = 1 := by
  let H : Hypergraph (Fin 2) :=
    { vertexSet := Set.univ, edgeSet := {Set.univ},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hE_fin : E(H).Finite := Set.finite_singleton _
  have hcov : H.IsEdgeCovering :=
    (isEdgeCovering_iff H).mpr (by change ⋃₀ ({Set.univ} : Set (Set (Fin 2))) = Set.univ; simp)
  have hV_ne : V(H).Nonempty := ⟨0, trivial⟩
  have hmin_ge : 1 ≤ H.minStrongDegree :=
    le_minStrongDegree hV_ne fun x hx ↦ one_le_strongDegree_of_isEdgeCovering hE_fin hcov hx
  have hdeg_le : H.degeneracy ≤ 1 := by
    by_cases hne : {d : ℕ | ∃ S ⊆ V(H), S.Nonempty ∧ (H.trace S).minDegree = d}.Nonempty
    · refine csSup_le hne ?_; rintro d ⟨S, hSV, ⟨x, hxS⟩, rfl⟩
      calc (H.trace S).minDegree ≤ (H.trace S).degree x := minDegree_le_degree ⟨hSV hxS, hxS⟩
        _ = ((H.trace S).incEdges x).ncard := rfl
        _ ≤ E(H.trace S).ncard :=
          Set.ncard_le_ncard ((H.trace S).incEdges_subset_edgeSet x) (trace_finite_edgeSet hE_fin S)
        _ ≤ E(H).ncard := trace_edgeSet_ncard_le hE_fin S
        _ = 1 := Set.ncard_singleton _
    · simp [degeneracy_def, Set.not_nonempty_iff_eq_empty.mp hne]
  have hm_eq : H.mightyDegeneracy = 1 := le_antisymm
    ((mightyDegeneracy_le_strongDegeneracy hE_fin).trans
      ((strongDegeneracy_le_degeneracy hE_fin).trans hdeg_le))
    (hmin_ge.trans (minStrongDegree_le_mightyDegeneracy hE_fin hV_ne))
  have hs_eq : H.strongDegeneracy = 1 := le_antisymm
    ((strongDegeneracy_le_degeneracy hE_fin).trans hdeg_le)
    (hm_eq ▸ mightyDegeneracy_le_strongDegeneracy hE_fin)
  have hd_eq : H.degeneracy = 1 :=
    le_antisymm hdeg_le (hs_eq ▸ strongDegeneracy_le_degeneracy hE_fin)
  have hcovNum : H.edgeCoverNum = 1 := le_antisymm
    ((edgeCoverNum_le_encard_edgeSet
      (by change ⋃₀ ({Set.univ} : Set (Set (Fin 2))) = Set.univ; simp)).trans_eq
      (Set.encard_singleton _))
    (one_le_edgeCoverNum_iff.mpr hV_ne)
  have hindNum : H.twoIndepNum = 1 := le_antisymm
    (Nat.cast_le.mp (hcovNum ▸ twoIndepNum_le_edgeCoverNum (Set.toFinite _)))
    (by
      have h0 : H.IsTwoIndepSet ({0} : Set (Fin 2)) :=
        isTwoIndepSet_iff.mpr ⟨Set.subset_univ _, by simp⟩
      simpa using h0.ncard_le_twoIndepNum (Set.toFinite _))
  exact ⟨H, rfl, hcov, hm_eq, hs_eq, hd_eq, hindNum, hcovNum⟩

end Witness

end Hypergraph
