module

public import PaperLib.Combinatorics.SignedGraph.SignedSimple
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Data.Finset.Sort

/-!
# Chordal Signed Graphs, Positive Cliques, and Digraph Bridges

Theory of positive cliques, signed simplicial vertices, signed perfect elimination orderings,
and chordal signed graphs on `SignedSimpleGraph V`, building on
`PaperLib.Combinatorics.SignedGraph.SignedSimple` and reusing classical chordality and
elimination
orderings from `PaperLib.Combinatorics.SimpleGraph.Chordal`:

1. **Positive cliques, signed simpliciality, and signed elimination**:
   `SimpleGraph.SignedSimpleGraph.IsPositiveClique`,
   `SimpleGraph.SignedSimpleGraph.IsSignedSimplicial`,
   `SimpleGraph.SignedSimpleGraph.IsSignedPerfectElimination`, and
   `SimpleGraph.SignedSimpleGraph.IsChordalSigned`, with pairwise
   characterizations, tail-subgraph simpliciality equivalence, vacuous simpliciality at degree
   `≤ 1`, isomorphism invariance, and `SimpleGraph` projections.
2. **Vertex elimination and structural properties**:
   the three-way `List.TFAE` equivalence (`SimpleGraph.SignedSimpleGraph.tfae_isChordalSigned`,
   `SimpleGraph.SignedSimpleGraph.isChordalSigned_iff_exists_isSignedPerfectElimination`, and
   `[Fintype V]`
   variant), hereditary closure, sign-monotone strengthening along
   `SimpleGraph.SignedSimpleGraph.SignLE`, classical
   chordality and induced-cycle exclusion, `(allPos H).IsChordalSigned ↔ H.IsChordal` on finite
   vertex types, and sharpness witnesses on `Fin 3`.
3. **Correspondence with strict chordal digraphs**:
   `SimpleGraph.SignedSimpleGraph.ofDigraph` associating a signed graph to an irreflexive binary
   relation
   `r : V → V → Prop`, identifying signed simplicial vertices with
   `SimpleGraph.SignedSimpleGraph.IsStrictSimplicialVertex` and chordal signed graphs with
   `SimpleGraph.SignedSimpleGraph.IsStrictChordalDigraph`.

## Main declarations

- `SimpleGraph.SignedSimpleGraph.IsPositiveClique`,
  `SimpleGraph.SignedSimpleGraph.IsPositiveClique.isClique`,
  `SimpleGraph.SignedSimpleGraph.IsSignedSimplicial`,
  `SimpleGraph.SignedSimpleGraph.isSignedSimplicial_iff_forall`,
  `SimpleGraph.SignedSimpleGraph.IsSignedSimplicial.isSimplicial`,
  `SimpleGraph.SignedSimpleGraph.IsSignedSimplicial.of_degree_le_one`,
  `SimpleGraph.SignedSimpleGraph.IsSignedPerfectElimination`,
  `SimpleGraph.SignedSimpleGraph.isSignedPerfectElimination_iff_forall_isSignedSimplicial_induce`,
  `SimpleGraph.SignedSimpleGraph.IsSignedPerfectElimination.isPerfectElimination`,
  `SimpleGraph.SignedSimpleGraph.IsChordalSigned`,
  `SimpleGraph.SignedSimpleGraph.IsChordalSigned.exists_isSignedSimplicial`.
- `SimpleGraph.SignedSimpleGraph.tfae_isChordalSigned`,
  `SimpleGraph.SignedSimpleGraph.isChordalSigned_iff_exists_isSignedPerfectElimination`,
  `SimpleGraph.SignedSimpleGraph.isChordalSigned_iff_exists_isSignedPerfectElimination_fintype`,
  `SimpleGraph.SignedSimpleGraph.Embedding.isChordalSigned`,
  `SimpleGraph.SignedSimpleGraph.IsChordalSigned.induce`,
  `SimpleGraph.SignedSimpleGraph.Iso.isChordalSigned_iff`,
  `SimpleGraph.SignedSimpleGraph.SignLE.isSignedSimplicial`,
  `SimpleGraph.SignedSimpleGraph.SignLE.isSignedPerfectElimination`,
  `SimpleGraph.SignedSimpleGraph.SignLE.isChordalSigned`,
  `SimpleGraph.SignedSimpleGraph.IsChordalSigned.isChordal`,
  `SimpleGraph.SignedSimpleGraph.IsChordalSigned.isEmpty_cycleGraph_embedding`,
  `SimpleGraph.SignedSimpleGraph.isChordalSigned_allPos_iff`,
  `SimpleGraph.SignedSimpleGraph.allNeg_top_fin3_isChordal_not_isChordalSigned`,
  `SimpleGraph.SignedSimpleGraph.mixedTriangle_isChordalSigned_not_isPositive`.
- `SimpleGraph.SignedSimpleGraph.ofDigraph`,
  `SimpleGraph.SignedSimpleGraph.IsStrictSimplicialVertex`,
  `SimpleGraph.SignedSimpleGraph.IsStrictChordalDigraph`,
  `SimpleGraph.SignedSimpleGraph.isSignedSimplicial_ofDigraph_iff`,
  `SimpleGraph.SignedSimpleGraph.isChordalSigned_ofDigraph_iff`,
  `SimpleGraph.SignedSimpleGraph.not_isStrictChordalDigraph_directedCycle_fin3`.
-/

public section

namespace SimpleGraph.SignedSimpleGraph

/-! ### Positive cliques, signed simplicial vertices, and elimination orderings -/

section Definitions

variable {V : Type*}

/-- A vertex subset `C ⊆ V` is a positive clique in `G` if every pair of distinct vertices in
`C` is joined by a positive edge. -/
@[expose]
def IsPositiveClique (G : SignedSimpleGraph V) (C : Set V) : Prop := G.posGraph.IsClique C

/-- Definitional expansion of `SimpleGraph.SignedSimpleGraph.IsPositiveClique`. -/
theorem isPositiveClique_def (G : SignedSimpleGraph V) (C : Set V) :
    G.IsPositiveClique C = G.posGraph.IsClique C := rfl

-- `@[simp]` omitted so `isPositiveClique_empty` and `isPositiveClique_singleton` stay in `simpNF`.
/-- Logical characterization of `SimpleGraph.SignedSimpleGraph.IsPositiveClique`. -/
@[grind =] theorem isPositiveClique_iff {G : SignedSimpleGraph V} {C : Set V} :
    G.IsPositiveClique C ↔ G.posGraph.IsClique C := Iff.rfl

/-- Pairwise positive-adjacency characterization of
`SimpleGraph.SignedSimpleGraph.IsPositiveClique`. -/
theorem isPositiveClique_iff_pairwise {G : SignedSimpleGraph V} {C : Set V} :
    G.IsPositiveClique C ↔ C.Pairwise G.PosAdj := by
  rw [isPositiveClique_iff, SimpleGraph.isClique_iff]; rfl

/-- Every positive clique in `G` is a clique in the underlying simple graph `G.toSimpleGraph`. -/
theorem IsPositiveClique.isClique {G : SignedSimpleGraph V} {C : Set V} (h : G.IsPositiveClique C) :
    G.toSimpleGraph.IsClique C := h.mono G.posGraph_le

/-- Distinct elements of a positive clique are positively adjacent. -/
theorem IsPositiveClique.posAdj {G : SignedSimpleGraph V} {C : Set V} (h : G.IsPositiveClique C)
    {u w : V} (hu : u ∈ C) (hw : w ∈ C) (hne : u ≠ w) : G.PosAdj u w := h hu hw hne

/-- Any subset of a positive clique is a positive clique. -/
theorem IsPositiveClique.subset {G : SignedSimpleGraph V} {C D : Set V} (hDC : D ⊆ C)
    (h : G.IsPositiveClique C) : G.IsPositiveClique D := SimpleGraph.IsClique.subset hDC h

/-- Any subsingleton vertex set is vacuously a positive clique. -/
theorem IsPositiveClique.of_subsingleton {G : SignedSimpleGraph V} {C : Set V}
    (h : C.Subsingleton) :
    G.IsPositiveClique C := SimpleGraph.IsClique.of_subsingleton h

/-- The empty vertex set is a positive clique in every signed graph. -/
@[simp] theorem isPositiveClique_empty (G : SignedSimpleGraph V) : G.IsPositiveClique ∅ :=
  SimpleGraph.isClique_empty

/-- Every singleton vertex set is a positive clique in every signed graph. -/
@[simp] theorem isPositiveClique_singleton (G : SignedSimpleGraph V) (v : V) :
    G.IsPositiveClique {v} :=
  SimpleGraph.isClique_singleton v

/-- Induced positive-clique characterization. -/
theorem isPositiveClique_induce_iff {G : SignedSimpleGraph V} {s : Set V} {C : Set s} :
    (G.induce s).IsPositiveClique C ↔ G.IsPositiveClique (Subtype.val '' C) :=
  SimpleGraph.isClique_induce_iff

/-- A vertex `v : V` is signed simplicial in `G` if its open neighborhood `G.neighborSet v` is a
positive clique in `G` (edges incident to `v` may carry arbitrary signs). -/
@[expose]
def IsSignedSimplicial (G : SignedSimpleGraph V) (v : V) : Prop :=
  G.IsPositiveClique (G.neighborSet v)

/-- Definitional expansion of `SimpleGraph.SignedSimpleGraph.IsSignedSimplicial`. -/
theorem isSignedSimplicial_def (G : SignedSimpleGraph V) (v : V) :
    G.IsSignedSimplicial v = G.IsPositiveClique (G.neighborSet v) := rfl

-- `@[simp]` omitted so `isSignedSimplicial_bot` and `isSignedSimplicial_allPos_top` stay in
-- `simpNF`.
/-- Logical characterization of `SimpleGraph.SignedSimpleGraph.IsSignedSimplicial`. -/
@[grind =] theorem isSignedSimplicial_iff {G : SignedSimpleGraph V} {v : V} :
    G.IsSignedSimplicial v ↔ G.IsPositiveClique (G.neighborSet v) := Iff.rfl

/-- Pairwise characterization of signed simpliciality: every pair of distinct neighbors of `v` in
`G` is joined by a positive edge. -/
theorem isSignedSimplicial_iff_forall {G : SignedSimpleGraph V} {v : V} :
    G.IsSignedSimplicial v ↔
      ∀ ⦃u w : V⦄, G.Adj v u → G.Adj v w → u ≠ w → G.PosAdj u w := by
  rw [isSignedSimplicial_iff, isPositiveClique_iff_pairwise, Set.Pairwise]
  exact ⟨fun h u w hu hw hne ↦ h hu hw hne, fun h u hu w hw hne ↦ h hu hw hne⟩

/-- Every signed simplicial vertex of `G` is classically simplicial in `G.toSimpleGraph`. -/
theorem IsSignedSimplicial.isSimplicial {G : SignedSimpleGraph V} {v : V}
    (h : G.IsSignedSimplicial v) : G.toSimpleGraph.IsSimplicial v := by
  rw [SimpleGraph.isSimplicial_iff]; exact h.isClique

/-- Any vertex whose open neighborhood is a subsingleton is vacuously signed simplicial. -/
theorem IsSignedSimplicial.of_subsingleton {G : SignedSimpleGraph V} {v : V}
    (h : (G.neighborSet v).Subsingleton) : G.IsSignedSimplicial v :=
  IsPositiveClique.of_subsingleton h

/-- Any vertex of underlying degree at most `1` is vacuously signed simplicial. -/
theorem IsSignedSimplicial.of_degree_le_one {G : SignedSimpleGraph V} {v : V}
    [Fintype (G.toSimpleGraph.neighborSet v)] (h : G.toSimpleGraph.degree v ≤ 1) :
    G.IsSignedSimplicial v := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_le_one_iff_subsingleton] at h
  exact of_subsingleton fun x hx y hy ↦ congrArg Subtype.val (h.elim ⟨x, hx⟩ ⟨y, hy⟩)

/-- Every vertex of the edgeless signed graph `SimpleGraph.SignedSimpleGraph.bot` is signed
simplicial. -/
@[simp] theorem isSignedSimplicial_bot (v : V) :
    (bot : SignedSimpleGraph V).IsSignedSimplicial v := by
  rw [isSignedSimplicial_iff, bot_neighborSet]; exact isPositiveClique_empty _

/-- Every vertex of the all-positive complete signed graph `allPos ⊤` is signed simplicial. -/
@[simp] theorem isSignedSimplicial_allPos_top (v : V) :
    (allPos (⊤ : SimpleGraph V)).IsSignedSimplicial v := by
  rw [isSignedSimplicial_iff_forall]
  intro u _ _ _ hne; exact (allPos_posAdj _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hne)

/-- A vertex is signed simplicial in `allPos H` iff it is classically simplicial in `H`. -/
theorem isSignedSimplicial_allPos_iff {H : SimpleGraph V} {v : V} :
    (allPos H).IsSignedSimplicial v ↔ H.IsSimplicial v := by
  rw [isSignedSimplicial_iff, isPositiveClique_iff, allPos_posGraph,
    neighborSet_def, allPos_toSimpleGraph, SimpleGraph.isSimplicial_iff]

/-- Signed simpliciality is invariant under signed-graph isomorphism. -/
theorem Iso.isSignedSimplicial_iff {W : Type*} {H : SignedSimpleGraph W} {G : SignedSimpleGraph V}
    (e : H ≃sg G) (v : W) : G.IsSignedSimplicial (e v) ↔ H.IsSignedSimplicial v := by
  simp only [SignedSimpleGraph.isSignedSimplicial_iff_forall]
  refine ⟨fun h u w hu hw hne ↦ ?_, fun h u w hu hw hne ↦ ?_⟩
  · exact e.map_posAdj_iff.mp (h (e.map_adj_iff.mpr hu) (e.map_adj_iff.mpr hw)
      (e.injective.ne hne))
  · have hu' : H.Adj v (e.symm u) := by simpa using (e.symm.map_adj_iff (u := e v) (v := u)).mpr hu
    have hw' : H.Adj v (e.symm w) := by simpa using (e.symm.map_adj_iff (u := e v) (v := w)).mpr hw
    simpa using (e.map_posAdj_iff (u := e.symm u) (v := e.symm w)).mpr
      (h hu' hw' (e.symm.injective.ne hne))

/-- A bijection `σ : Fin n ≃ V` is a signed perfect elimination ordering of `G` if for every
index `i` and distinct later indices `j ≠ k` (`i < j`, `i < k`), adjacency of `σ i` to both
`σ j` and `σ k` forces positive adjacency between `σ j` and `σ k`. -/
@[expose]
def IsSignedPerfectElimination (G : SignedSimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → i < k → j ≠ k →
    G.Adj (σ i) (σ j) → G.Adj (σ i) (σ k) → G.PosAdj (σ j) (σ k)

/-- Definitional expansion of `SimpleGraph.SignedSimpleGraph.IsSignedPerfectElimination`. -/
theorem isSignedPerfectElimination_def (G : SignedSimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) :
    G.IsSignedPerfectElimination σ =
      ∀ ⦃i j k : Fin n⦄, i < j → i < k → j ≠ k →
        G.Adj (σ i) (σ j) → G.Adj (σ i) (σ k) → G.PosAdj (σ j) (σ k) := rfl

/-- Logical characterization of `SimpleGraph.SignedSimpleGraph.IsSignedPerfectElimination`. -/
@[grind =] theorem isSignedPerfectElimination_iff {G : SignedSimpleGraph V} {n : ℕ}
    {σ : Fin n ≃ V} :
    G.IsSignedPerfectElimination σ ↔
      ∀ ⦃i j k : Fin n⦄, i < j → i < k → j ≠ k →
        G.Adj (σ i) (σ j) → G.Adj (σ i) (σ k) → G.PosAdj (σ j) (σ k) := Iff.rfl

/-- A bijection `σ : Fin n ≃ V` is a signed perfect elimination ordering of `G` iff every `σ i`
is signed simplicial in the tail induced signed subgraph `G.induce (σ '' {j : Fin n | i ≤ j})`. -/
theorem isSignedPerfectElimination_iff_forall_isSignedSimplicial_induce {G : SignedSimpleGraph V}
    {n : ℕ} {σ : Fin n ≃ V} :
    G.IsSignedPerfectElimination σ ↔
      ∀ i : Fin n,
        (G.induce (σ '' {j : Fin n | i ≤ j})).IsSignedSimplicial
          ⟨σ i, i, (le_rfl : i ≤ i), rfl⟩ := by
  simp only [isSignedPerfectElimination_iff, isSignedSimplicial_iff_forall, induce_adj,
    induce_posAdj]
  refine ⟨fun h i u w hu hw hne ↦ ?_, fun h i j k hij hik hjk hadj_j hadj_k ↦ ?_⟩
  · rcases u with ⟨_, j, hj, rfl⟩; rcases w with ⟨_, k, hk, rfl⟩
    exact h (lt_of_le_of_ne hj fun heq ↦ hu.ne (congrArg σ heq))
      (lt_of_le_of_ne hk fun heq ↦ hw.ne (congrArg σ heq))
      (fun heq ↦ hne (Subtype.ext (congrArg σ heq))) hu hw
  · exact h i (u := ⟨σ j, ⟨j, hij.le, rfl⟩⟩) (w := ⟨σ k, ⟨k, hik.le, rfl⟩⟩) hadj_j hadj_k
      (fun heq ↦ hjk (σ.injective (Subtype.mk.inj heq)))

/-- Every signed perfect elimination ordering of `G` is a classical perfect elimination ordering
of the underlying simple graph `G.toSimpleGraph`. -/
theorem IsSignedPerfectElimination.isPerfectElimination {G : SignedSimpleGraph V} {n : ℕ}
    {σ : Fin n ≃ V} (h : G.IsSignedPerfectElimination σ) :
    G.toSimpleGraph.IsPerfectElimination σ := by
  rw [SimpleGraph.isPerfectElimination_iff]
  exact fun _ _ _ hij hik hjk hj hk ↦ (h hij hik hjk hj hk).adj

/-- A bijection `σ : Fin n ≃ V` is a signed perfect elimination ordering of `allPos H` iff it is
a classical perfect elimination ordering of `H`. -/
theorem isSignedPerfectElimination_allPos_iff {H : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V} :
    (allPos H).IsSignedPerfectElimination σ ↔ H.IsPerfectElimination σ := by
  simp only [isSignedPerfectElimination_iff, SimpleGraph.isPerfectElimination_iff, allPos_adj,
    allPos_posAdj]

/-- Signed perfect elimination orderings transport along signed-graph isomorphisms. -/
theorem Iso.isSignedPerfectElimination_iff {W : Type*} {H : SignedSimpleGraph W}
    {G : SignedSimpleGraph V}
    (e : H ≃sg G) {n : ℕ} (σ : Fin n ≃ W) :
    G.IsSignedPerfectElimination (σ.trans e.toIso.toEquiv) ↔ H.IsSignedPerfectElimination σ := by
  simp only [SignedSimpleGraph.isSignedPerfectElimination_iff, Equiv.trans_apply,
    RelIso.coe_fn_toEquiv, Iso.toIso_apply, e.map_adj_iff, e.map_posAdj_iff]

/-- A signed graph `G` is chordal signed if every nonempty induced signed subgraph `G.induce S`
possesses a signed simplicial vertex. -/
@[expose]
def IsChordalSigned (G : SignedSimpleGraph V) : Prop :=
  ∀ S : Set V, S.Nonempty → ∃ s : S, (G.induce S).IsSignedSimplicial s

/-- Definitional expansion of `SimpleGraph.SignedSimpleGraph.IsChordalSigned`. -/
theorem isChordalSigned_def (G : SignedSimpleGraph V) :
    G.IsChordalSigned =
      ∀ S : Set V, S.Nonempty → ∃ s : S, (G.induce S).IsSignedSimplicial s := rfl

-- `@[simp]` omitted so `isChordalSigned_bot` and `isChordalSigned_allPos_top` stay in `simpNF`.
/-- Logical characterization of `SimpleGraph.SignedSimpleGraph.IsChordalSigned`. -/
@[grind =] theorem isChordalSigned_iff {G : SignedSimpleGraph V} :
    G.IsChordalSigned ↔ ∀ S : Set V, S.Nonempty → ∃ s : S, (G.induce S).IsSignedSimplicial s :=
  Iff.rfl

/-- Every chordal signed graph on a nonempty vertex type has a signed simplicial vertex. -/
theorem IsChordalSigned.exists_isSignedSimplicial [Nonempty V] {G : SignedSimpleGraph V}
    (hG : G.IsChordalSigned) : ∃ v : V, G.IsSignedSimplicial v := by
  obtain ⟨⟨v, _⟩, hv⟩ := hG Set.univ Set.univ_nonempty
  refine ⟨v, isSignedSimplicial_iff_forall.mpr fun u w hu hw hne ↦ ?_⟩
  exact isSignedSimplicial_iff_forall.mp hv (u := ⟨u, trivial⟩) (w := ⟨w, trivial⟩)
    hu hw (Subtype.coe_ne_coe.mp hne)

/-- The edgeless signed graph `SimpleGraph.SignedSimpleGraph.bot` on any vertex type is chordal
signed. -/
@[simp] theorem isChordalSigned_bot : (bot : SignedSimpleGraph V).IsChordalSigned := by
  intro S ⟨s, hs⟩
  refine ⟨⟨s, hs⟩, isSignedSimplicial_iff_forall.mpr fun u _ hu _ _ ↦ ?_⟩
  exact ((bot_adj s u.1) ((induce_adj _ _ _ _).mp hu)).elim

/-- The all-positive complete signed graph `allPos ⊤` on any vertex type is chordal signed. -/
@[simp] theorem isChordalSigned_allPos_top : (allPos (⊤ : SimpleGraph V)).IsChordalSigned := by
  intro S ⟨s, hs⟩
  refine ⟨⟨s, hs⟩, isSignedSimplicial_iff_forall.mpr fun u w _ _ hne ↦ ?_⟩
  exact (induce_posAdj _ _ _ _).mpr ((allPos_posAdj _ _ _).mpr
    ((SimpleGraph.top_adj _ _).mpr (Subtype.coe_ne_coe.mpr hne)))

end Definitions

/-! ### Vertex elimination orderings, hereditary closure, sign monotonicity, and comparisons -/

section EliminationAndComparison

variable {V : Type*}

/-- Pulling back along an induced signed-graph embedding `H ↪sg G` preserves signed chordality. -/
theorem Embedding.isChordalSigned {W : Type*} {H : SignedSimpleGraph W} {G : SignedSimpleGraph V}
    (f : H ↪sg G) (hG : G.IsChordalSigned) : H.IsChordalSigned := by
  intro S ⟨s₀, hs₀⟩
  let fS : H.induce S ↪sg G := f.comp (Embedding.induce H S)
  let iso : H.induce S ≃sg G.induce (Set.range fS) := fS.isoInduceRange
  obtain ⟨v, hv⟩ := hG (Set.range fS) ⟨fS ⟨s₀, hs₀⟩, ⟨s₀, hs₀⟩, rfl⟩
  refine ⟨iso.symm v, (iso.isSignedSimplicial_iff (iso.symm v)).mp ?_⟩
  rwa [Iso.apply_symm_apply]

/-- Every induced signed subgraph `G.induce S` of a chordal signed graph `G` is chordal signed. -/
theorem IsChordalSigned.induce {G : SignedSimpleGraph V} (hG : G.IsChordalSigned) (S : Set V) :
    (G.induce S).IsChordalSigned := (Embedding.induce G S).isChordalSigned hG

/-- Signed chordality is invariant under signed-graph isomorphism. -/
theorem Iso.isChordalSigned_iff {W : Type*} {H : SignedSimpleGraph W} {G : SignedSimpleGraph V}
    (e : H ≃sg G) : H.IsChordalSigned ↔ G.IsChordalSigned :=
  ⟨e.symm.toEmbedding.isChordalSigned, e.toEmbedding.isChordalSigned⟩

/-- Positive cliques are preserved under sign strengthening. -/
theorem SignLE.isPositiveClique {G G' : SignedSimpleGraph V} (h : G.SignLE G') {C : Set V}
    (hC : G.IsPositiveClique C) : G'.IsPositiveClique C := hC.mono h.2

/-- Sign strengthening preserves signed simpliciality of vertices. -/
theorem SignLE.isSignedSimplicial {G G' : SignedSimpleGraph V} (h : G.SignLE G') {v : V}
    (hv : G.IsSignedSimplicial v) : G'.IsSignedSimplicial v := by
  rw [isSignedSimplicial_iff, neighborSet_def, ← h.1, ← neighborSet_def]
  exact h.isPositiveClique hv

/-- Sign strengthening preserves signed perfect elimination orderings. -/
theorem SignLE.isSignedPerfectElimination {G G' : SignedSimpleGraph V} (h : G.SignLE G') {n : ℕ}
    {σ : Fin n ≃ V} (hσ : G.IsSignedPerfectElimination σ) :
    G'.IsSignedPerfectElimination σ := by
  intro i j k hij hik hjk hadj_j hadj_k
  have hadj_j' : G.Adj (σ i) (σ j) := by rw [adj_def, h.1]; exact hadj_j
  have hadj_k' : G.Adj (σ i) (σ k) := by rw [adj_def, h.1]; exact hadj_k
  exact h.2 (hσ hij hik hjk hadj_j' hadj_k')

/-- Sign strengthening preserves signed chordality. -/
theorem SignLE.isChordalSigned {G G' : SignedSimpleGraph V} (h : G.SignLE G')
    (hG : G.IsChordalSigned) :
    G'.IsChordalSigned := fun S hS ↦
  let ⟨s, hs⟩ := hG S hS; ⟨s, (h.induce S).isSignedSimplicial hs⟩

private lemma exists_isSignedPerfectElimination_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (H : SignedSimpleGraph W),
      Fintype.card W = n → H.IsChordalSigned →
      ∃ σ : Fin n ≃ W, H.IsSignedPerfectElimination σ
  | 0, W, _, _, hn, _ =>
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
    ⟨Equiv.equivOfIsEmpty (Fin 0) W, fun i ↦ Fin.elim0 i⟩
  | m + 1, W, _, H, hn, hH => by
    classical
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hH.exists_isSignedSimplicial
    let U : Set W := {v₀}ᶜ
    have hcardU : Fintype.card U = m := by
      have h1 : Fintype.card U = Fintype.card W - 1 := by
        simpa [U] using Fintype.card_compl_set ({v₀} : Set W)
      omega
    obtain ⟨τ, hτ⟩ := exists_isSignedPerfectElimination_aux m (H.induce U) hcardU (hH.induce U)
    let eOpt : Option U ≃ W :=
      { toFun := fun o ↦ o.elim v₀ Subtype.val
        invFun := fun w ↦ if hw : w = v₀ then none else some ⟨w, hw⟩
        left_inv := fun | none => by simp | some u => by simp [show u.1 ≠ v₀ from u.2]
        right_inv := fun w ↦ by by_cases hw : w = v₀ <;> simp [hw] }
    let σ : Fin (m + 1) ≃ W := (finSuccEquiv m).trans ((Equiv.optionCongr τ).trans eOpt)
    refine ⟨σ, fun i j k hij hik hjk hadj_j hadj_k ↦ ?_⟩
    cases i using Fin.cases with
    | zero =>
      have hσ0 : σ 0 = v₀ := by simp [σ, eOpt]
      exact (isSignedSimplicial_iff_forall.mp hv₀) (hσ0 ▸ hadj_j) (hσ0 ▸ hadj_k)
        (σ.injective.ne hjk)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j' =>
        cases k using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hik).elim
        | succ k' =>
          have hσs (r : Fin m) : σ r.succ = (τ r).1 := by simp [σ, eOpt]
          rw [hσs] at hadj_j hadj_k ⊢
          exact hτ (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hik)
            (fun h ↦ hjk (congrArg Fin.succ h)) hadj_j hadj_k

private lemma isSignedPerfectElimination_induce {G : SignedSimpleGraph V} {n : ℕ} {σ : Fin n ≃ V}
    (hσ : G.IsSignedPerfectElimination σ) (S : Set V) :
    ∃ (m : ℕ) (τ : Fin m ≃ S), (G.induce S).IsSignedPerfectElimination τ := by
  classical
  let T : Finset (Fin n) := Finset.univ.filter (fun i ↦ σ i ∈ S)
  let eT : Fin T.card ≃o T := T.orderIsoOfFin rfl
  let eTS : T ≃ S :=
    { toFun := fun i ↦ ⟨σ i.1, (Finset.mem_filter.mp i.2).2⟩
      invFun := fun s ↦ ⟨σ.symm s.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact s.2⟩⟩
      left_inv := fun i ↦ Subtype.ext (σ.symm_apply_apply i.1)
      right_inv := fun s ↦ Subtype.ext (σ.apply_symm_apply s.1) }
  let τ : Fin T.card ≃ S := eT.toEquiv.trans eTS
  refine ⟨T.card, τ, fun i j k hij hik hjk hadj_j hadj_k ↦ ?_⟩
  exact (induce_posAdj G S (τ j) (τ k)).mpr
    (hσ (eT.strictMono hij) (eT.strictMono hik) (fun heq ↦ hjk (eT.injective (Subtype.ext heq)))
      ((induce_adj G S (τ i) (τ j)).mp hadj_j) ((induce_adj G S (τ i) (τ k)).mp hadj_k))

/-- Three-way equivalence characterizing signed chordality on a finite vertex type via signed
simplicial elimination orderings and hereditary signed elimination orderings. -/
theorem tfae_isChordalSigned [Finite V] (G : SignedSimpleGraph V) :
    List.TFAE [
      G.IsChordalSigned,
      ∃ (n : ℕ) (σ : Fin n ≃ V), G.IsSignedPerfectElimination σ,
      ∀ S : Set V, ∃ (m : ℕ) (σ : Fin m ≃ S), (G.induce S).IsSignedPerfectElimination σ] := by
  tfae_have 1 → 2 := by
    intro hG
    let _ : Fintype V := Fintype.ofFinite V
    exact ⟨Fintype.card V, exists_isSignedPerfectElimination_aux (Fintype.card V) G rfl hG⟩
  tfae_have 2 → 3 := fun ⟨_, _, hσ⟩ S ↦ isSignedPerfectElimination_induce hσ S
  tfae_have 3 → 1 := by
    intro h S ⟨s₀, hs₀⟩
    obtain ⟨m, σ, hσ⟩ := h S
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ σ.symm ⟨s₀, hs₀⟩)
    have : NeZero m := ⟨hm.ne'⟩
    refine ⟨σ ⟨0, hm⟩, isSignedSimplicial_iff_forall.mpr fun u w hu hw hne ↦ ?_⟩
    have hlt_u : ⟨0, hm⟩ < σ.symm u := lt_of_le_of_ne (Fin.zero_le _) fun heq ↦
      hu.ne ((congrArg σ heq).trans (Equiv.apply_symm_apply σ u))
    have hlt_w : ⟨0, hm⟩ < σ.symm w := lt_of_le_of_ne (Fin.zero_le _) fun heq ↦
      hw.ne ((congrArg σ heq).trans (Equiv.apply_symm_apply σ w))
    simpa only [Equiv.apply_symm_apply] using hσ hlt_u hlt_w
      (fun heq ↦ hne (σ.symm.injective heq))
      (by simpa only [Equiv.apply_symm_apply] using hu)
      (by simpa only [Equiv.apply_symm_apply] using hw)
  tfae_finish

/-- A signed graph on a finite vertex type is chordal signed iff it admits a signed perfect
elimination ordering `σ : Fin n ≃ V`. -/
theorem isChordalSigned_iff_exists_isSignedPerfectElimination [Finite V] {G : SignedSimpleGraph V} :
    G.IsChordalSigned ↔ ∃ (n : ℕ) (σ : Fin n ≃ V), G.IsSignedPerfectElimination σ :=
  (tfae_isChordalSigned G).out 1 2

/-- Fintype-indexed variant: a signed graph on a `Fintype` vertex type `V` is chordal signed iff
it admits a signed perfect elimination ordering `σ : Fin (Fintype.card V) ≃ V`. -/
theorem isChordalSigned_iff_exists_isSignedPerfectElimination_fintype [Fintype V]
    {G : SignedSimpleGraph V} :
    G.IsChordalSigned ↔ ∃ σ : Fin (Fintype.card V) ≃ V, G.IsSignedPerfectElimination σ :=
  ⟨fun hG ↦ exists_isSignedPerfectElimination_aux (Fintype.card V) G rfl hG,
    fun ⟨_, hσ⟩ ↦ isChordalSigned_iff_exists_isSignedPerfectElimination.mpr ⟨Fintype.card V, _, hσ⟩⟩

private lemma not_isChordal_cycleGraph {m : ℕ} (hm : 4 ≤ m) :
    ¬ (SimpleGraph.cycleGraph m).IsChordal := fun h ↦
  ((SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp h) m hm).false
    SimpleGraph.Embedding.refl

/-- Every chordal signed graph has a classically chordal underlying simple graph. -/
theorem IsChordalSigned.isChordal {G : SignedSimpleGraph V} (hG : G.IsChordalSigned) :
    G.toSimpleGraph.IsChordal := by
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm; refine ⟨fun f ↦ ?_⟩; classical
  have _ : Finite (Set.range f) := (Set.finite_range f).to_subtype
  let _ : Fintype (Set.range f) := Fintype.ofFinite _
  obtain ⟨σ, hσ⟩ := isChordalSigned_iff_exists_isSignedPerfectElimination_fintype.mp
    (hG.induce (Set.range f))
  exact not_isChordal_cycleGraph hm ((f.isoInduceRange.isChordal_iff).mpr
    (SimpleGraph.isChordal_iff_exists_isPerfectElimination.mpr ⟨σ, hσ.isPerfectElimination⟩))

/-- Every chordal signed graph has no induced cycle `SimpleGraph.cycleGraph m` of length `m ≥ 4`
in its underlying simple graph. -/
theorem IsChordalSigned.isEmpty_cycleGraph_embedding {G : SignedSimpleGraph V}
    (hG : G.IsChordalSigned)
    {m : ℕ} (hm : 4 ≤ m) : IsEmpty (SimpleGraph.cycleGraph m ↪g G.toSimpleGraph) :=
  SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG.isChordal m hm

/-- On a finite vertex type, the all-positive signed graph `allPos H` is chordal signed iff the
unsigned graph `H` is classically chordal. -/
theorem isChordalSigned_allPos_iff [Finite V] {H : SimpleGraph V} :
    (allPos H).IsChordalSigned ↔ H.IsChordal := by
  refine ⟨fun h ↦ by simpa only [allPos_toSimpleGraph] using h.isChordal, fun hH S hS ↦ ?_⟩
  have : Finite S := Subtype.finite
  have : Nonempty S := hS.to_subtype
  obtain ⟨s, hs⟩ := (hH.induce S).exists_isSimplicial
  refine ⟨s, ?_⟩
  rw [isSignedSimplicial_iff, isPositiveClique_iff, induce_posGraph, allPos_posGraph,
    neighborSet_def, induce_toSimpleGraph, allPos_toSimpleGraph]
  exact SimpleGraph.isSimplicial_iff.mp hs

/-- Sharpness witness on `Fin 3`: `allNeg ⊤` has chordal underlying graph `K₃`, yet possesses
no signed simplicial vertex and is not chordal signed. -/
theorem allNeg_top_fin3_isChordal_not_isChordalSigned :
    (allNeg (⊤ : SimpleGraph (Fin 3))).toSimpleGraph.IsChordal ∧
      (∀ v : Fin 3, ¬ (allNeg (⊤ : SimpleGraph (Fin 3))).IsSignedSimplicial v) ∧
      ¬ (allNeg (⊤ : SimpleGraph (Fin 3))).IsChordalSigned := by
  have hno : ∀ v : Fin 3, ¬ (allNeg (⊤ : SimpleGraph (Fin 3))).IsSignedSimplicial v := by
    have hadj : ∀ {a b : Fin 3}, a ≠ b → (allNeg (⊤ : SimpleGraph (Fin 3))).Adj a b :=
      fun hne ↦ (allNeg_adj _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hne)
    intro v hv; fin_cases v
    · exact allNeg_posAdj _ 1 2
        ((isSignedSimplicial_iff_forall.mp hv) (hadj (by decide)) (hadj (by decide)) (by decide))
    · exact allNeg_posAdj _ 0 2
        ((isSignedSimplicial_iff_forall.mp hv) (hadj (by decide)) (hadj (by decide)) (by decide))
    · exact allNeg_posAdj _ 0 1
        ((isSignedSimplicial_iff_forall.mp hv) (hadj (by decide)) (hadj (by decide)) (by decide))
  refine ⟨by rw [allNeg_toSimpleGraph]; exact SimpleGraph.isChordal_top, hno, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := h.exists_isSignedSimplicial
  exact hno v hv

/-- Mixed-sign chordal witness on `Fin 3`: flipping edge `{0, 1}` of `allPos ⊤` to negative
yields a non-positive signed graph that remains chordal signed (with `0` signed simplicial and
`2` not signed simplicial). -/
theorem mixedTriangle_isChordalSigned_not_isPositive :
    let G : SignedSimpleGraph (Fin 3) := (allPos (⊤ : SimpleGraph (Fin 3))).withEdge 0 1 false
    G.IsChordalSigned ∧ ¬ G.IsPositive ∧ G.IsSignedSimplicial 0 ∧ ¬ G.IsSignedSimplicial 2 := by
  let G : SignedSimpleGraph (Fin 3) := (allPos (⊤ : SimpleGraph (Fin 3))).withEdge 0 1 false
  have hpeo : G.IsSignedPerfectElimination (Equiv.refl (Fin 3)) := by
    intro i j k hij hik hjk _ _
    change G.PosAdj j k; rw [withEdge_posAdj_false]
    refine ⟨(allPos_posAdj _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hjk), fun heq ↦ ?_⟩
    have hij' : i.val < j.val := hij; have hik' : i.val < k.val := hik
    rcases Sym2.eq_iff.mp heq with ⟨hj0, _⟩ | ⟨_, hk0⟩
    · have : j.val = 0 := congrArg Fin.val hj0; omega
    · have : k.val = 0 := congrArg Fin.val hk0; omega
  have hchord : G.IsChordalSigned :=
    isChordalSigned_iff_exists_isSignedPerfectElimination.mpr ⟨3, Equiv.refl (Fin 3), hpeo⟩
  have hnotPos : ¬ G.IsPositive := fun hp ↦ by
    have hpos : G.PosAdj 0 1 :=
      hp.posAdj_of_adj ((withEdge_adj _ 0 1 false 0 1).mpr (.inl (by simp)))
    rw [withEdge_posAdj_false] at hpos; exact hpos.2 rfl
  have hs0 : G.IsSignedSimplicial 0 := by
    rw [isSignedSimplicial_iff_forall]
    intro u w hu hw hne
    have hu0 : u ≠ 0 := hu.ne.symm; have hw0 : w ≠ 0 := hw.ne.symm
    change G.PosAdj u w; rw [withEdge_posAdj_false]
    refine ⟨(allPos_posAdj _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hne), ?_⟩
    fin_cases u <;> fin_cases w <;>
      first | exact absurd rfl hu0 | exact absurd rfl hw0 | exact absurd rfl hne | decide
  have hns2 : ¬ G.IsSignedSimplicial 2 := fun h2 ↦ by
    have ha0 : G.Adj 2 0 := (withEdge_adj _ 0 1 false 2 0).mpr (.inl (by simp))
    have ha1 : G.Adj 2 1 := (withEdge_adj _ 0 1 false 2 1).mpr (.inl (by simp))
    have h01 : G.PosAdj 0 1 := (isSignedSimplicial_iff_forall.mp h2) ha0 ha1 (by decide)
    rw [withEdge_posAdj_false] at h01; exact h01.2 rfl
  exact ⟨hchord, hnotPos, hs0, hns2⟩

end EliminationAndComparison

/-! ### Correspondence with strict chordal digraphs -/

section DigraphBridge

variable {V : Type*}

/-- Signed graph associated to an irreflexive binary relation `r : V → V → Prop` (a simple
digraph on `V`): underlying edges join pairs with `r u v ∨ r v u`, positive edges are symmetric
arc pairs `r u v ∧ r v u`, and negative edges are one-way arcs. -/
@[expose]
def ofDigraph (r : V → V → Prop) (hr : Std.Irrefl r) : SignedSimpleGraph V where
  toSimpleGraph :=
    { Adj := fun u v ↦ r u v ∨ r v u
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun v h ↦ h.elim (hr.irrefl v) (hr.irrefl v)⟩ }
  posGraph :=
    { Adj := fun u v ↦ r u v ∧ r v u
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun v h ↦ hr.irrefl v h.1⟩ }
  posGraph_le := fun _ _ h ↦ .inl h.1

/-- The underlying simple graph of `ofDigraph r hr` is `SimpleGraph.fromRel r`. -/
theorem ofDigraph_toSimpleGraph (r : V → V → Prop) (hr : Std.Irrefl r) :
    (ofDigraph r hr).toSimpleGraph = SimpleGraph.fromRel r := by
  ext u v; rw [SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ ⟨fun heq ↦ h.elim (heq ▸ hr.irrefl v) (heq ▸ hr.irrefl v), h⟩, And.right⟩

/-- Adjacency in `ofDigraph r hr` holds iff `r u v ∨ r v u`. -/
@[simp, grind =] theorem ofDigraph_adj (r : V → V → Prop) (hr : Std.Irrefl r) (u v : V) :
    (ofDigraph r hr).Adj u v ↔ r u v ∨ r v u := Iff.rfl

/-- Positive adjacency in `ofDigraph r hr` holds iff `r u v ∧ r v u`. -/
@[simp, grind =] theorem ofDigraph_posAdj (r : V → V → Prop) (hr : Std.Irrefl r) (u v : V) :
    (ofDigraph r hr).PosAdj u v ↔ r u v ∧ r v u := Iff.rfl

/-- Negative adjacency in `ofDigraph r hr` holds iff `r` has a one-way arc between `u` and `v`. -/
@[simp, grind =] theorem ofDigraph_negAdj (r : V → V → Prop) (hr : Std.Irrefl r) (u v : V) :
    (ofDigraph r hr).NegAdj u v ↔ (r u v ∧ ¬ r v u) ∨ (r v u ∧ ¬ r u v) := by
  rw [negAdj_iff, ofDigraph_adj, ofDigraph_posAdj]; tauto

/-- The open neighborhood of `v` in `ofDigraph r hr` is `{u | r v u ∨ r u v}`. -/
@[simp] theorem ofDigraph_neighborSet (r : V → V → Prop) (hr : Std.Irrefl r) (v : V) :
    (ofDigraph r hr).neighborSet v = {u | r v u ∨ r u v} := rfl

/-- Inducing `ofDigraph r hr` on `S` commutes with restricting `r` to `S`. -/
@[simp] theorem ofDigraph_induce (r : V → V → Prop) (hr : Std.Irrefl r) (S : Set V) :
    (ofDigraph r hr).induce S = ofDigraph (fun u w : S ↦ r u.1 w.1) ⟨fun u ↦ hr.irrefl u.1⟩ :=
  rfl

/-- A vertex `v : V` is strict simplicial in a binary relation `r : V → V → Prop` if its open
neighborhood `{u | r v u ∨ r u v}` induces a symmetric clique: distinct neighbors `u ≠ w`
satisfy `r u w ∧ r w u`. -/
@[expose]
def IsStrictSimplicialVertex (r : V → V → Prop) (v : V) : Prop :=
  ∀ ⦃u w : V⦄, (r v u ∨ r u v) → (r v w ∨ r w v) → u ≠ w → r u w ∧ r w u

/-- Definitional expansion of `SimpleGraph.SignedSimpleGraph.IsStrictSimplicialVertex`. -/
theorem isStrictSimplicialVertex_def (r : V → V → Prop) (v : V) :
    IsStrictSimplicialVertex r v =
      ∀ ⦃u w : V⦄, (r v u ∨ r u v) → (r v w ∨ r w v) → u ≠ w → r u w ∧ r w u := rfl

/-- Logical characterization of `SimpleGraph.SignedSimpleGraph.IsStrictSimplicialVertex`. -/
@[grind =] theorem isStrictSimplicialVertex_iff {r : V → V → Prop} {v : V} :
    IsStrictSimplicialVertex r v ↔
      ∀ ⦃u w : V⦄, (r v u ∨ r u v) → (r v w ∨ r w v) → u ≠ w → r u w ∧ r w u := Iff.rfl

/-- A binary relation `r : V → V → Prop` is a strict chordal digraph (in the sense of Hell and
Hernández-Cruz) if every nonempty induced subdigraph possesses a strict simplicial vertex. -/
@[expose]
def IsStrictChordalDigraph (r : V → V → Prop) : Prop :=
  ∀ S : Set V, S.Nonempty → ∃ s : S, IsStrictSimplicialVertex (fun u w : S ↦ r u.1 w.1) s

/-- Definitional expansion of `SimpleGraph.SignedSimpleGraph.IsStrictChordalDigraph`. -/
theorem isStrictChordalDigraph_def (r : V → V → Prop) :
    IsStrictChordalDigraph r =
      ∀ S : Set V, S.Nonempty → ∃ s : S, IsStrictSimplicialVertex (fun u w : S ↦ r u.1 w.1) s :=
  rfl

/-- Logical characterization of `SimpleGraph.SignedSimpleGraph.IsStrictChordalDigraph`. -/
@[grind =] theorem isStrictChordalDigraph_iff {r : V → V → Prop} :
    IsStrictChordalDigraph r ↔
      ∀ S : Set V, S.Nonempty → ∃ s : S, IsStrictSimplicialVertex (fun u w : S ↦ r u.1 w.1) s :=
  Iff.rfl

/-- A vertex `v` is signed simplicial in `ofDigraph r hr` iff `v` is strict simplicial in `r`. -/
@[simp] theorem isSignedSimplicial_ofDigraph_iff (r : V → V → Prop) (hr : Std.Irrefl r) (v : V) :
    (ofDigraph r hr).IsSignedSimplicial v ↔ IsStrictSimplicialVertex r v := by
  rw [isSignedSimplicial_iff_forall, isStrictSimplicialVertex_iff]; rfl

/-- `ofDigraph r hr` is chordal signed iff `r` is a strict chordal digraph. -/
@[simp] theorem isChordalSigned_ofDigraph_iff (r : V → V → Prop) (hr : Std.Irrefl r) :
    (ofDigraph r hr).IsChordalSigned ↔ IsStrictChordalDigraph r := by
  simp only [isChordalSigned_iff, isStrictChordalDigraph_iff, ofDigraph_induce,
    isSignedSimplicial_ofDigraph_iff]

/-- The directed `3`-cycle on `Fin 3` corresponds via `ofDigraph` to `allNeg ⊤` and is therefore
not a strict chordal digraph, even though its underlying undirected graph `K₃` is chordal. -/
theorem not_isStrictChordalDigraph_directedCycle_fin3 :
    let r : Fin 3 → Fin 3 → Prop := fun i j ↦ j = i + 1
    (∃ hr : Std.Irrefl r, ofDigraph r hr = allNeg (⊤ : SimpleGraph (Fin 3))) ∧
      ¬ IsStrictChordalDigraph r := by
  let r : Fin 3 → Fin 3 → Prop := fun i j ↦ j = i + 1
  have hr : Std.Irrefl r := ⟨fun i h ↦ by fin_cases i <;> revert h <;> decide⟩
  have heq : ofDigraph r hr = allNeg (⊤ : SimpleGraph (Fin 3)) := by
    refine ext_adj (fun u v ↦ ?_) (fun u v ↦ ?_)
    · rw [ofDigraph_adj, allNeg_adj, SimpleGraph.top_adj]; fin_cases u <;> fin_cases v <;> decide
    · rw [ofDigraph_posAdj]; simp only [allNeg_posAdj, iff_false]
      fin_cases u <;> fin_cases v <;> decide
  refine ⟨⟨hr, heq⟩, fun h ↦ ?_⟩
  have hs : (allNeg (⊤ : SimpleGraph (Fin 3))).IsChordalSigned := by
    rw [← heq, isChordalSigned_ofDigraph_iff]; exact h
  exact allNeg_top_fin3_isChordal_not_isChordalSigned.2.2 hs

end DigraphBridge

end SimpleGraph.SignedSimpleGraph
