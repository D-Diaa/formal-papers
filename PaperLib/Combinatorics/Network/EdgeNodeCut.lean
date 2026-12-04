module

public import PaperLib.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Network.MinimumCut.Basic
public import TauCeti.Combinatorics.Network.ShortestAugmentation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Minimum Adjacent Node Cuts via Vertex Triplication

This module develops the triplicated-vertex network reduction of minimum-cardinality adjacent
edge-node cut pairs in finite directed graphs (`Digraph V` with `[Fintype V] [DecidableEq V]`)
to minimum terminal cuts and maximum flows in `TauCeti`:

1. **In-boundary, out-boundary, and adjacent node-cut pairs (`namespace Digraph`)**:
   - `Digraph.inBoundary`, `Digraph.outBoundary`: the inner and outer vertex boundaries of a
     subset `W : Finset V`, with membership, disjointness
     (`Digraph.disjoint_inBoundary_outBoundary`), converse complement dualities
     (`Digraph.inBoundary_compl_reverse`, `Digraph.outBoundary_compl_reverse`), and cardinality
     bounds.
   - `Digraph.IsSeparatingBoundaryPair`: boundary-pair separation between `D` and `T` via `W`.
   - `Digraph.IsAdjacentNodeCut`: adjacent edge-node cut pairs `(B, C)` hitting every directed
     walk from `D` to `T` at an arc `(u, v)` with `u ∈ C` and `v ∈ B`, together with the
     characterization `Digraph.isAdjacentNodeCut_iff_exists_isSeparatingBoundaryPair`, the
     minimum-cardinality predicate `Digraph.IsMinAdjacentNodeCut`, and automatic disjointness
     `Digraph.IsMinAdjacentNodeCut.disjoint`.
2. **Triplicated-vertex extended network (`Digraph.TriplicatedVertex`, `Digraph.TriplicatedHom`)**:
   - `Digraph.TriplicatedVertex`: five-sector vertex space (`orig`, `outCopy`, `inCopy`, `source`,
     `sink`) of cardinality `3 * Fintype.card V + 2` (`Digraph.card_triplicatedVertex`,
     `Digraph.triplicatedVertexFinEquiv`).
   - `Digraph.TriplicatedHom`: split input/output arcs, forward/backward structural arcs, and
     terminal arcs, with total arc count `Digraph.card_triplicatedHom` and 2-coloring walk parity
     (`Digraph.even_length_triplicatedHom_walk`, `Digraph.odd_length_vertices_triplicatedHom_walk`).
3. **Cut correspondence and max-flow / min-cut reduction**:
   - `Digraph.triplicatedCap` (`ℕ`-valued, `1` on split arcs and `M` on structural arcs) and
     `Digraph.triplicatedECap` (`ℕ∞`-valued, `1` on split arcs and `⊤` on structural arcs), plus
     cut-extraction operators `Digraph.triplicatedCutOut` and `Digraph.triplicatedCutIn`.
   - Exact cut-capacity decomposition (`Digraph.arrowSum_triplicatedWeight`), sub-threshold cut
     characterizations (`Digraph.isAdjacentNodeCut_of_arrowSum_triplicatedCap_lt`,
     `Digraph.isAdjacentNodeCut_of_arrowSum_triplicatedECap_lt_top`), converse cut construction
     (`Digraph.triplicatedCutOfSet`), minimum-cut reduction theorems
     (`Digraph.isMinAdjacentNodeCut_of_isMinimum_triplicatedCap`,
     `Digraph.isMinAdjacentNodeCut_of_isMinimum_triplicatedECap`), max-flow/min-cut attainment
     (`Digraph.exists_isMinAdjacentNodeCut_via_maxFlow`), and explicit witnesses on `Fin 3` and
     `Fin 4`.

## Main declarations

- `Digraph.inBoundary`, `Digraph.outBoundary`, `Digraph.mem_inBoundary_iff`,
  `Digraph.mem_outBoundary_iff`, `Digraph.disjoint_inBoundary_outBoundary`,
  `Digraph.inBoundary_compl_reverse`, `Digraph.outBoundary_compl_reverse`
- `Digraph.IsSeparatingBoundaryPair`, `Digraph.IsAdjacentNodeCut`,
  `Digraph.isAdjacentNodeCut_iff_exists_isSeparatingBoundaryPair`, `Digraph.IsMinAdjacentNodeCut`,
  `Digraph.IsMinAdjacentNodeCut.disjoint`
- `Digraph.TriplicatedVertex`, `Digraph.card_triplicatedVertex`,
  `Digraph.triplicatedVertexFinEquiv`, `Digraph.TriplicatedHom`, `Digraph.card_triplicatedHom`,
  `Digraph.even_length_triplicatedHom_walk`, `Digraph.odd_length_vertices_triplicatedHom_walk`
- `Digraph.triplicatedCap`, `Digraph.triplicatedECap`, `Digraph.triplicatedCutOut`,
  `Digraph.triplicatedCutIn`, `Digraph.triplicatedCutOfSet`,
  `Digraph.isAdjacentNodeCut_of_arrowSum_triplicatedCap_lt`,
  `Digraph.isAdjacentNodeCut_of_arrowSum_triplicatedECap_lt_top`,
  `Digraph.isMinAdjacentNodeCut_of_isMinimum_triplicatedCap`,
  `Digraph.isMinAdjacentNodeCut_of_isMinimum_triplicatedECap`,
  `Digraph.exists_isMinAdjacentNodeCut_via_maxFlow`
-/

@[expose] public section

open Finset TauCeti

namespace Digraph

/-! ### In-boundary, out-boundary, and adjacent node-cut pairs -/

section BoundariesAndCuts

section GeneralCuts

variable {V : Type*}

/-- The inner vertex boundary of `W` in `G`: vertices in `W` having at least one out-neighbor
outside `W`. -/
noncomputable def inBoundary (G : Digraph V) (W : Finset V) : Finset V :=
  @Finset.filter V (fun u ↦ ∃ v ∉ W, G.Adj u v) (Classical.decPred _) W

/-- Definitional unfolding of `Digraph.inBoundary`. -/
lemma inBoundary_def (G : Digraph V) (W : Finset V) :
    G.inBoundary W = @Finset.filter V (fun u ↦ ∃ v ∉ W, G.Adj u v) (Classical.decPred _) W :=
  rfl

/-- Membership characterization for `Digraph.inBoundary`. -/
@[simp, grind =]
theorem mem_inBoundary_iff {G : Digraph V} {W : Finset V} {u : V} :
    u ∈ G.inBoundary W ↔ u ∈ W ∧ ∃ v ∉ W, G.Adj u v := by
  classical
  rw [inBoundary_def, Finset.mem_filter]

/-- The inner boundary of `W` is contained in `W`. -/
theorem inBoundary_subset (G : Digraph V) (W : Finset V) : G.inBoundary W ⊆ W := by
  intro u hu
  exact (mem_inBoundary_iff.1 hu).1

/-- A pair `(B, C)` is an *adjacent node-cut pair* for `(D, T)` in `G` if every directed walk in
`G` from a vertex of `D` to a vertex of `T` traverses at least one arc `(u, v)` with `u ∈ C` and
`v ∈ B`. -/
def IsAdjacentNodeCut (G : Digraph V) (D T B C : Finset V) : Prop :=
  ∀ d ∈ D, ∀ t ∈ T, ∀ p : ArrowWalk G.AdjHom d t,
    ∃ a ∈ p.arrows, a.1 ∈ C ∧ a.2.1 ∈ B

/-- Definitional unfolding of `Digraph.IsAdjacentNodeCut`. -/
lemma isAdjacentNodeCut_def (G : Digraph V) (D T B C : Finset V) :
    G.IsAdjacentNodeCut D T B C ↔
      ∀ d ∈ D, ∀ t ∈ T, ∀ p : ArrowWalk G.AdjHom d t,
        ∃ a ∈ p.arrows, a.1 ∈ C ∧ a.2.1 ∈ B :=
  Iff.rfl

/-- Characterization of `Digraph.IsAdjacentNodeCut`. -/
@[simp, grind =]
theorem isAdjacentNodeCut_iff (G : Digraph V) (D T B C : Finset V) :
    G.IsAdjacentNodeCut D T B C ↔
      ∀ d ∈ D, ∀ t ∈ T, ∀ p : ArrowWalk G.AdjHom d t,
        ∃ a ∈ p.arrows, a.1 ∈ C ∧ a.2.1 ∈ B :=
  Iff.rfl

/-- An adjacent node-cut pair is equivalently characterized by hitting every simple directed path
from `D` to `T`. -/
theorem isAdjacentNodeCut_iff_forall_isPath (G : Digraph V) (D T B C : Finset V) :
    G.IsAdjacentNodeCut D T B C ↔
      ∀ d ∈ D, ∀ t ∈ T, ∀ p : ArrowWalk G.AdjHom d t, p.IsPath →
        ∃ a ∈ p.arrows, a.1 ∈ C ∧ a.2.1 ∈ B := by
  refine ⟨fun h d hd t ht p _ ↦ h d hd t ht p, fun h d hd t ht p ↦ ?_⟩
  obtain ⟨p', hp', hsub⟩ := p.exists_isPath_arrows_subset
  obtain ⟨a, ha, haCB⟩ := h d hd t ht p' hp'
  exact ⟨a, hsub ha, haCB⟩

/-- Any adjacent node-cut pair for `(D, T)` forces `D` and `T` to be disjoint. -/
theorem IsAdjacentNodeCut.disjoint_terminals {G : Digraph V} {D T B C : Finset V}
    (h : G.IsAdjacentNodeCut D T B C) : Disjoint D T := by
  rw [Finset.disjoint_left]
  intro x hxD hxT
  obtain ⟨_, ha, _⟩ := h x hxD x hxT (ArrowWalk.nil x)
  simp at ha

/-- A pair `(B, C)` is a *minimum adjacent node-cut pair* for `(D, T)` in `G` if it is an adjacent
node-cut pair minimizing `B.card + C.card`. -/
def IsMinAdjacentNodeCut (G : Digraph V) (D T B C : Finset V) : Prop :=
  G.IsAdjacentNodeCut D T B C ∧
    ∀ B' C', G.IsAdjacentNodeCut D T B' C' → B.card + C.card ≤ B'.card + C'.card

/-- Definitional unfolding of `Digraph.IsMinAdjacentNodeCut`. -/
lemma isMinAdjacentNodeCut_def (G : Digraph V) (D T B C : Finset V) :
    G.IsMinAdjacentNodeCut D T B C ↔
      G.IsAdjacentNodeCut D T B C ∧
        ∀ B' C', G.IsAdjacentNodeCut D T B' C' → B.card + C.card ≤ B'.card + C'.card :=
  Iff.rfl

/-- Characterization of `Digraph.IsMinAdjacentNodeCut`. -/
@[simp, grind =]
theorem isMinAdjacentNodeCut_iff (G : Digraph V) (D T B C : Finset V) :
    G.IsMinAdjacentNodeCut D T B C ↔
      G.IsAdjacentNodeCut D T B C ∧
        ∀ B' C', G.IsAdjacentNodeCut D T B' C' → B.card + C.card ≤ B'.card + C'.card :=
  Iff.rfl

/-- Any walk starting inside `W` and ending outside `W` traverses an arc from `W` to `Wᶜ`. -/
private theorem exists_arrow_crossing_of_mem_notMem {G : Digraph V} {W : Finset V} {d x : V}
    (hd : d ∈ W) (hx : x ∉ W) (p : ArrowWalk G.AdjHom d x) :
    ∃ a ∈ p.arrows, a.1 ∈ W ∧ a.2.1 ∉ W := by
  induction p with
  | nil => exact (hx hd).elim
  | @cons y z q e ih =>
    by_cases hy : y ∈ W
    · refine ⟨⟨y, z, e⟩, ?_, hy, hx⟩
      simp
    · obtain ⟨a, ha, ha1, ha2⟩ := ih hy
      refine ⟨a, ?_, ha1, ha2⟩
      simp [ha]

end GeneralCuts

section FintypeBoundaries

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The outer vertex boundary of `W` in `G`: vertices outside `W` having at least one in-neighbor
inside `W`. -/
noncomputable def outBoundary (G : Digraph V) (W : Finset V) : Finset V :=
  @Finset.filter V (fun v ↦ ∃ u ∈ W, G.Adj u v) (Classical.decPred _) Wᶜ

/-- Definitional unfolding of `Digraph.outBoundary`. -/
lemma outBoundary_def (G : Digraph V) (W : Finset V) :
    G.outBoundary W = @Finset.filter V (fun v ↦ ∃ u ∈ W, G.Adj u v) (Classical.decPred _) Wᶜ :=
  rfl

/-- Membership characterization for `Digraph.outBoundary`. -/
@[simp, grind =]
theorem mem_outBoundary_iff {G : Digraph V} {W : Finset V} {v : V} :
    v ∈ G.outBoundary W ↔ v ∉ W ∧ ∃ u ∈ W, G.Adj u v := by
  rw [outBoundary_def, @Finset.mem_filter V _ (Classical.decPred _), Finset.mem_compl]

/-- The outer boundary of `W` is contained in `Wᶜ`. -/
theorem outBoundary_subset_compl (G : Digraph V) (W : Finset V) : G.outBoundary W ⊆ Wᶜ := by
  intro v hv
  exact mem_compl.2 (mem_outBoundary_iff.1 hv).1

/-- The inner and outer boundaries of any vertex set `W` are disjoint. -/
theorem disjoint_inBoundary_outBoundary (G : Digraph V) (W : Finset V) :
    Disjoint (G.inBoundary W) (G.outBoundary W) := by
  rw [Finset.disjoint_left]
  intro x hxIn hxOut
  exact (mem_outBoundary_iff.1 hxOut).1 (mem_inBoundary_iff.1 hxIn).1

/-- The inner boundary of `Wᶜ` in the converse digraph `G.reverse` equals `G.outBoundary W`. -/
@[simp]
theorem inBoundary_compl_reverse (G : Digraph V) (W : Finset V) :
    G.reverse.inBoundary Wᶜ = G.outBoundary W := by
  ext x
  simp [reverse_adj]

/-- The outer boundary of `Wᶜ` in the converse digraph `G.reverse` equals `G.inBoundary W`. -/
@[simp]
theorem outBoundary_compl_reverse (G : Digraph V) (W : Finset V) :
    G.reverse.outBoundary Wᶜ = G.inBoundary W := by
  ext x
  simp [reverse_adj]

/-- The sum of the cardinalities of the inner and outer boundaries of `W` is at most
`Fintype.card V`. -/
theorem card_inBoundary_add_card_outBoundary_le (G : Digraph V) (W : Finset V) :
    (G.inBoundary W).card + (G.outBoundary W).card ≤ Fintype.card V := by
  rw [← Finset.card_union_of_disjoint (G.disjoint_inBoundary_outBoundary W)]
  exact Finset.card_le_univ _

/-- A vertex set `W` witnesses that `(B, C)` is a separating boundary pair for `(D, T)` in `G` when
`D ⊆ W`, `Disjoint W T`, `G.outBoundary W ⊆ B`, and `G.inBoundary W ⊆ C`. -/
def IsSeparatingBoundaryPair (G : Digraph V) (D T B C W : Finset V) : Prop :=
  D ⊆ W ∧ Disjoint W T ∧ G.outBoundary W ⊆ B ∧ G.inBoundary W ⊆ C

/-- Definitional unfolding of `Digraph.IsSeparatingBoundaryPair`. -/
lemma isSeparatingBoundaryPair_def (G : Digraph V) (D T B C W : Finset V) :
    G.IsSeparatingBoundaryPair D T B C W ↔
      D ⊆ W ∧ Disjoint W T ∧ G.outBoundary W ⊆ B ∧ G.inBoundary W ⊆ C :=
  Iff.rfl

/-- Characterization of `Digraph.IsSeparatingBoundaryPair`. -/
@[simp, grind =]
theorem isSeparatingBoundaryPair_iff (G : Digraph V) (D T B C W : Finset V) :
    G.IsSeparatingBoundaryPair D T B C W ↔
      D ⊆ W ∧ Disjoint W T ∧ G.outBoundary W ⊆ B ∧ G.inBoundary W ⊆ C :=
  Iff.rfl

/-- Every vertex set `W` with `D ⊆ W` and `Disjoint W T` forms a separating boundary pair with its
own outer and inner boundaries. -/
theorem isSeparatingBoundaryPair_self (G : Digraph V) {D T W : Finset V}
    (hDW : D ⊆ W) (hWT : Disjoint W T) :
    G.IsSeparatingBoundaryPair D T (G.outBoundary W) (G.inBoundary W) W :=
  ⟨hDW, hWT, Subset.rfl, Subset.rfl⟩

/-- **Boundary-Pair Characterization of Adjacent Node Cuts**: `(B, C)` is an adjacent node-cut
pair for `(D, T)` in `G` if and only if there exists a vertex set `W` with `D ⊆ W`, `Disjoint W T`,
`G.outBoundary W ⊆ B`, and `G.inBoundary W ⊆ C`. -/
theorem isAdjacentNodeCut_iff_exists_isSeparatingBoundaryPair (G : Digraph V)
    (D T B C : Finset V) :
    G.IsAdjacentNodeCut D T B C ↔ ∃ W, G.IsSeparatingBoundaryPair D T B C W := by
  classical
  constructor
  · intro hcut
    let F : Set (Σ u v, G.AdjHom u v) := {a | a.1 ∈ C ∧ a.2.1 ∈ B}
    let W : Finset V := univ.filter fun v ↦ ∃ d ∈ D, ReachableWithout F d v
    refine ⟨W, ?_, ?_, ?_, ?_⟩
    · intro d hd
      exact mem_filter.2 ⟨mem_univ d, d, hd, ReachableWithout.refl F d⟩
    · rw [Finset.disjoint_left]
      intro t htW htT
      obtain ⟨d, hd, hreach⟩ := (mem_filter.1 htW).2
      rw [reachableWithout_def] at hreach
      obtain ⟨p, hp⟩ := hreach
      obtain ⟨a, ha, haCB⟩ := hcut d hd t htT p
      exact hp a ha haCB
    · intro v hvOut
      obtain ⟨hvW, u, huW, huv⟩ := mem_outBoundary_iff.1 hvOut
      obtain ⟨d, hd, hreach⟩ := (mem_filter.1 huW).2
      rw [reachableWithout_def] at hreach
      obtain ⟨p, hp⟩ := hreach
      have hmemF : (⟨u, v, ⟨huv⟩⟩ : Σ x y, G.AdjHom x y) ∈ F := by
        by_contra hnotF
        have hreach' : ReachableWithout F d v := by
          rw [reachableWithout_def]
          refine ⟨p.cons ⟨huv⟩, fun a ha ↦ ?_⟩
          rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          exacts [hp a ha, hnotF]
        exact hvW (mem_filter.2 ⟨mem_univ v, d, hd, hreach'⟩)
      exact hmemF.2
    · intro u huIn
      obtain ⟨huW, v, hvW, huv⟩ := mem_inBoundary_iff.1 huIn
      obtain ⟨d, hd, hreach⟩ := (mem_filter.1 huW).2
      rw [reachableWithout_def] at hreach
      obtain ⟨p, hp⟩ := hreach
      have hmemF : (⟨u, v, ⟨huv⟩⟩ : Σ x y, G.AdjHom x y) ∈ F := by
        by_contra hnotF
        have hreach' : ReachableWithout F d v := by
          rw [reachableWithout_def]
          refine ⟨p.cons ⟨huv⟩, fun a ha ↦ ?_⟩
          rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          exacts [hp a ha, hnotF]
        exact hvW (mem_filter.2 ⟨mem_univ v, d, hd, hreach'⟩)
      exact hmemF.1
  · rintro ⟨W, hDW, hWT, hout, hin⟩ d hd t ht p
    have htW : t ∉ W := Finset.disjoint_right.1 hWT ht
    obtain ⟨a, ha, ha1, ha2⟩ := exists_arrow_crossing_of_mem_notMem (hDW hd) htW p
    refine ⟨a, ha, hin (mem_inBoundary_iff.2 ⟨ha1, a.2.1, ha2, a.2.2.down⟩),
      hout (mem_outBoundary_iff.2 ⟨ha2, a.1, ha1, a.2.2.down⟩)⟩

end FintypeBoundaries

section FiniteDisjoint

variable {V : Type*} [Finite V]

/-- Every minimum adjacent node-cut pair `(B, C)` on a finite vertex type is automatically disjoint
(`Disjoint B C`). -/
theorem IsMinAdjacentNodeCut.disjoint {G : Digraph V} {D T B C : Finset V}
    (hmin : G.IsMinAdjacentNodeCut D T B C) : Disjoint B C := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨W, hDW, hWT, hout, hin⟩ :=
    (G.isAdjacentNodeCut_iff_exists_isSeparatingBoundaryPair D T B C).1 hmin.1
  have hfeas : G.IsAdjacentNodeCut D T (G.outBoundary W) (G.inBoundary W) :=
    (G.isAdjacentNodeCut_iff_exists_isSeparatingBoundaryPair D T _ _).2
      ⟨W, G.isSeparatingBoundaryPair_self hDW hWT⟩
  have hle : B.card + C.card ≤ (G.outBoundary W).card + (G.inBoundary W).card :=
    hmin.2 (G.outBoundary W) (G.inBoundary W) hfeas
  have hB : G.outBoundary W = B :=
    Finset.eq_of_subset_of_card_le hout (by have := Finset.card_le_card hin; omega)
  have hC : G.inBoundary W = C :=
    Finset.eq_of_subset_of_card_le hin (by have := Finset.card_le_card hout; omega)
  rw [← hB, ← hC]
  exact (G.disjoint_inBoundary_outBoundary W).symm

/-- For any minimum adjacent node-cut pair `(B, C)` on a finite vertex type,
`B.card + C.card = (B ∪ C).card`. -/
theorem IsMinAdjacentNodeCut.card_add_card_eq_card_union [DecidableEq V] {G : Digraph V}
    {D T B C : Finset V} (hmin : G.IsMinAdjacentNodeCut D T B C) :
    B.card + C.card = (B ∪ C).card :=
  (Finset.card_union_of_disjoint hmin.disjoint).symm

end FiniteDisjoint

end BoundariesAndCuts

/-! ### Triplicated-vertex extended network -/

section TriplicatedNetwork

/-- The vertex type of the triplicated-vertex network associated with `V`, containing three copies
(`orig`, `outCopy`, `inCopy`) of each vertex in `V` together with super-terminals `source` and
`sink`. -/
inductive TriplicatedVertex (V : Type*)
  | orig (v : V)
  | outCopy (v : V)
  | inCopy (v : V)
  | source
  | sink
  deriving DecidableEq

/-- Canonical equivalence between `TriplicatedVertex V` and `(V ⊕ V ⊕ V) ⊕ Bool`. -/
def triplicatedVertexSumEquiv (V : Type*) :
    TriplicatedVertex V ≃ (V ⊕ V ⊕ V) ⊕ Bool where
  toFun
    | .orig v => .inl (.inl v)
    | .outCopy v => .inl (.inr (.inl v))
    | .inCopy v => .inl (.inr (.inr v))
    | .source => .inr false
    | .sink => .inr true
  invFun
    | .inl (.inl v) => .orig v
    | .inl (.inr (.inl v)) => .outCopy v
    | .inl (.inr (.inr v)) => .inCopy v
    | .inr false => .source
    | .inr true => .sink
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (v | v | v) | (_ | _) <;> rfl

instance instFintypeTriplicatedVertex (V : Type*) [Fintype V] :
    Fintype (TriplicatedVertex V) :=
  Fintype.ofEquiv _ (triplicatedVertexSumEquiv V).symm

/-- Total vertex count of `TriplicatedVertex V` for a finite vertex type `V`. -/
theorem card_triplicatedVertex (V : Type*) [Fintype V] :
    Fintype.card (TriplicatedVertex V) = 3 * Fintype.card V + 2 := by
  rw [Fintype.card_congr (triplicatedVertexSumEquiv V)]
  simp
  omega

/-- Explicit equivalence between `TriplicatedVertex (Fin n)` and `Fin (3 * n + 2)`. -/
def triplicatedVertexFinEquiv (n : ℕ) : TriplicatedVertex (Fin n) ≃ Fin (3 * n + 2) where
  toFun
    | .orig v => ⟨v.1, by omega⟩
    | .outCopy v => ⟨n + v.1, by omega⟩
    | .inCopy v => ⟨2 * n + v.1, by omega⟩
    | .source => ⟨3 * n, by omega⟩
    | .sink => ⟨3 * n + 1, by omega⟩
  invFun i :=
    if h1 : i.1 < n then .orig ⟨i.1, h1⟩
    else if h2 : i.1 < 2 * n then .outCopy ⟨i.1 - n, by omega⟩
    else if h3 : i.1 < 3 * n then .inCopy ⟨i.1 - 2 * n, by omega⟩
    else if i.1 = 3 * n then .source
    else .sink
  left_inv x := by
    cases x with
    | orig v => simp [v.isLt]
    | outCopy v =>
      have h1 : ¬ (n + v.1 < n) := by omega
      have h2 : n + v.1 < 2 * n := by omega
      simp only [h1, ↓reduceDIte, h2]
      congr 1
      ext
      dsimp only
      omega
    | inCopy v =>
      have h1 : ¬ (2 * n + v.1 < n) := by omega
      have h2 : ¬ (2 * n + v.1 < 2 * n) := by omega
      have h3 : 2 * n + v.1 < 3 * n := by omega
      simp only [h1, ↓reduceDIte, h2, h3]
      congr 1
      ext
      dsimp only
      omega
    | source =>
      have h1 : ¬ (3 * n < n) := by omega
      have h2 : ¬ (3 * n < 2 * n) := by omega
      have h3 : ¬ (3 * n < 3 * n) := by omega
      simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
    | sink =>
      have h1 : ¬ (3 * n + 1 < n) := by omega
      have h2 : ¬ (3 * n + 1 < 2 * n) := by omega
      have h3 : ¬ (3 * n + 1 < 3 * n) := by omega
      have h4 : 3 * n + 1 ≠ 3 * n := by omega
      simp only [h1, ↓reduceDIte, h2, h3, h4, ↓reduceIte]
  right_inv i := by
    have hi : i.1 < 3 * n + 2 := i.isLt
    dsimp only
    split_ifs <;> ext <;> dsimp only <;> omega

/-- Summation decomposition over `TriplicatedVertex V` across its five sectors. -/
private theorem sum_triplicatedVertex {V M : Type*} [Fintype V] [AddCommMonoid M]
    (f : TriplicatedVertex V → M) :
    ∑ x : TriplicatedVertex V, f x =
      (∑ v : V, f (.orig v)) + (∑ v : V, f (.outCopy v)) +
        (∑ v : V, f (.inCopy v)) + f .source + f .sink := by
  rw [Fintype.sum_equiv (triplicatedVertexSumEquiv V) f
    (fun y ↦ f ((triplicatedVertexSumEquiv V).symm y))
    (fun x ↦ congrArg f ((triplicatedVertexSumEquiv V).left_inv x).symm)]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, triplicatedVertexSumEquiv,
    Equiv.coe_fn_symm_mk]
  abel

/-- The arrow family of the triplicated-vertex extended network for `(G, D, T)`:
- split input arcs `.inCopy v → .orig v`,
- split output arcs `.orig v → .outCopy v`,
- forward structural arcs `.orig u → .inCopy v` for `G.Adj u v`,
- backward structural arcs `.outCopy u → .orig v` for `G.Adj u v`,
- source arcs `.source → .orig d` for `d ∈ D`,
- sink arcs `.orig t → .sink` for `t ∈ T`. -/
abbrev TriplicatedHom {V : Type*} (G : Digraph V) (D T : Finset V) :
    TriplicatedVertex V → TriplicatedVertex V → Type
  | .inCopy v, .orig w => {_u : PUnit.{1} // v = w}
  | .orig v, .outCopy w => {_u : PUnit.{1} // v = w}
  | .orig u, .inCopy v => {_u : PUnit.{1} // G.Adj u v}
  | .outCopy u, .orig v => {_u : PUnit.{1} // G.Adj u v}
  | .source, .orig d => {_u : PUnit.{1} // d ∈ D}
  | .orig t, .sink => {_u : PUnit.{1} // t ∈ T}
  | _, _ => PEmpty.{1}

instance instSubsingletonTriplicatedHom {V : Type*} (G : Digraph V) (D T : Finset V) :
    ∀ x y, Subsingleton (G.TriplicatedHom D T x y)
  | .inCopy _, .orig _ => inferInstanceAs (Subsingleton {_u : PUnit.{1} // _})
  | .orig _, .outCopy _ => inferInstanceAs (Subsingleton {_u : PUnit.{1} // _})
  | .orig _, .inCopy _ => inferInstanceAs (Subsingleton {_u : PUnit.{1} // _})
  | .outCopy _, .orig _ => inferInstanceAs (Subsingleton {_u : PUnit.{1} // _})
  | .source, .orig _ => inferInstanceAs (Subsingleton {_u : PUnit.{1} // _})
  | .orig _, .sink => inferInstanceAs (Subsingleton {_u : PUnit.{1} // _})
  | .orig _, .orig _ => inferInstanceAs (Subsingleton PEmpty.{1})
  | .orig _, .source => inferInstanceAs (Subsingleton PEmpty.{1})
  | .outCopy _, .outCopy _ => inferInstanceAs (Subsingleton PEmpty.{1})
  | .outCopy _, .inCopy _ => inferInstanceAs (Subsingleton PEmpty.{1})
  | .outCopy _, .source => inferInstanceAs (Subsingleton PEmpty.{1})
  | .outCopy _, .sink => inferInstanceAs (Subsingleton PEmpty.{1})
  | .inCopy _, .outCopy _ => inferInstanceAs (Subsingleton PEmpty.{1})
  | .inCopy _, .inCopy _ => inferInstanceAs (Subsingleton PEmpty.{1})
  | .inCopy _, .source => inferInstanceAs (Subsingleton PEmpty.{1})
  | .inCopy _, .sink => inferInstanceAs (Subsingleton PEmpty.{1})
  | .source, .outCopy _ => inferInstanceAs (Subsingleton PEmpty.{1})
  | .source, .inCopy _ => inferInstanceAs (Subsingleton PEmpty.{1})
  | .source, .source => inferInstanceAs (Subsingleton PEmpty.{1})
  | .source, .sink => inferInstanceAs (Subsingleton PEmpty.{1})
  | .sink, _ => inferInstanceAs (Subsingleton PEmpty.{1})

noncomputable instance instFintypeTriplicatedHom {V : Type*} (G : Digraph V) [DecidableEq V]
    (D T : Finset V) : ∀ x y, Fintype (G.TriplicatedHom D T x y)
  | .inCopy v, .orig w => inferInstanceAs (Fintype {_u : PUnit.{1} // v = w})
  | .orig v, .outCopy w => inferInstanceAs (Fintype {_u : PUnit.{1} // v = w})
  | .orig u, .inCopy v => by
    classical exact inferInstanceAs (Fintype {_u : PUnit.{1} // G.Adj u v})
  | .outCopy u, .orig v => by
    classical exact inferInstanceAs (Fintype {_u : PUnit.{1} // G.Adj u v})
  | .source, .orig d => inferInstanceAs (Fintype {_u : PUnit.{1} // d ∈ D})
  | .orig t, .sink => inferInstanceAs (Fintype {_u : PUnit.{1} // t ∈ T})
  | .orig _, .orig _ => inferInstanceAs (Fintype PEmpty.{1})
  | .orig _, .source => inferInstanceAs (Fintype PEmpty.{1})
  | .outCopy _, .outCopy _ => inferInstanceAs (Fintype PEmpty.{1})
  | .outCopy _, .inCopy _ => inferInstanceAs (Fintype PEmpty.{1})
  | .outCopy _, .source => inferInstanceAs (Fintype PEmpty.{1})
  | .outCopy _, .sink => inferInstanceAs (Fintype PEmpty.{1})
  | .inCopy _, .outCopy _ => inferInstanceAs (Fintype PEmpty.{1})
  | .inCopy _, .inCopy _ => inferInstanceAs (Fintype PEmpty.{1})
  | .inCopy _, .source => inferInstanceAs (Fintype PEmpty.{1})
  | .inCopy _, .sink => inferInstanceAs (Fintype PEmpty.{1})
  | .source, .outCopy _ => inferInstanceAs (Fintype PEmpty.{1})
  | .source, .inCopy _ => inferInstanceAs (Fintype PEmpty.{1})
  | .source, .source => inferInstanceAs (Fintype PEmpty.{1})
  | .source, .sink => inferInstanceAs (Fintype PEmpty.{1})
  | .sink, _ => inferInstanceAs (Fintype PEmpty.{1})

/-- Cardinality of a subtype `{_u : PUnit.{1} // P}` as an indicator `if P then 1 else 0`. -/
private theorem card_punit_subtype_eq_ite (P : Prop) [Decidable P]
    [Fintype {_u : PUnit.{1} // P}] :
    Fintype.card {_u : PUnit.{1} // P} = if P then 1 else 0 := by
  by_cases h : P
  · simp [h]
  · have hEmpty : IsEmpty {_u : PUnit.{1} // P} := ⟨fun x ↦ h x.2⟩
    simp [h]

/-- Helper equating `∑ x, if P x then 1 else 0` with `#{x | P x}`. -/
private theorem sum_ite_one_zero_eq_card {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    (∑ x : α, if P x then 1 else 0) = #{x : α | P x} := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

/-- Total number of directed arcs in `G.TriplicatedHom D T`. -/
theorem card_triplicatedHom {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (D T : Finset V) :
    ∑ x : TriplicatedVertex V, ∑ y : TriplicatedVertex V,
      Fintype.card (G.TriplicatedHom D T x y) =
      2 * (Fintype.card V + #{e : V × V | G.Adj e.1 e.2}) + #D + #T := by
  classical
  simp_rw [sum_triplicatedVertex]
  dsimp only [TriplicatedHom]
  simp only [Fintype.card_eq_zero, Finset.sum_add_distrib, Finset.sum_const_zero, add_zero,
    zero_add]
  simp_rw [card_punit_subtype_eq_ite]
  have hSplitSum : (∑ v : V, ∑ w : V, if v = w then 1 else 0) = Fintype.card V := by
    simp
  have hAdjSum : (∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0) =
      #{e : V × V | G.Adj e.1 e.2} := by
    rw [← Fintype.sum_prod_type']
    exact sum_ite_one_zero_eq_card (fun e : V × V ↦ G.Adj e.1 e.2)
  have hSrcSum : (∑ d : V, if d ∈ D then 1 else 0) = #D := by
    rw [sum_ite_one_zero_eq_card]
    simp
  have hSnkSum : (∑ t : V, if t ∈ T then 1 else 0) = #T := by
    rw [sum_ite_one_zero_eq_card]
    simp
  rw [hSplitSum, hAdjSum, hSrcSum, hSnkSum]
  omega

/-- Bipartite 2-coloring of `TriplicatedVertex V`: `orig _` gets `false`, and `outCopy _`,
`inCopy _`, `source`, `sink` get `true`. -/
def triplicatedColor {V : Type*} : TriplicatedVertex V → Bool
  | .orig _ => false
  | .outCopy _ => true
  | .inCopy _ => true
  | .source => true
  | .sink => true

@[simp]
theorem triplicatedColor_orig {V : Type*} (v : V) :
    triplicatedColor (TriplicatedVertex.orig v) = false := rfl

@[simp]
theorem triplicatedColor_outCopy {V : Type*} (v : V) :
    triplicatedColor (TriplicatedVertex.outCopy v) = true := rfl

@[simp]
theorem triplicatedColor_inCopy {V : Type*} (v : V) :
    triplicatedColor (TriplicatedVertex.inCopy v) = true := rfl

@[simp]
theorem triplicatedColor_source {V : Type*} :
    triplicatedColor (TriplicatedVertex.source : TriplicatedVertex V) = true := rfl

@[simp]
theorem triplicatedColor_sink {V : Type*} :
    triplicatedColor (TriplicatedVertex.sink : TriplicatedVertex V) = true := rfl

/-- Every arc in `G.TriplicatedHom D T` reverses `triplicatedColor`. -/
theorem triplicatedColor_ne_of_hom {V : Type*} {G : Digraph V} {D T : Finset V}
    {x y : TriplicatedVertex V} (e : G.TriplicatedHom D T x y) :
    triplicatedColor x ≠ triplicatedColor y := by
  cases x <;> cases y <;>
    simp only [triplicatedColor_orig, triplicatedColor_outCopy, triplicatedColor_inCopy,
      triplicatedColor_source, triplicatedColor_sink, ne_eq, Bool.false_eq_true,
      Bool.true_eq_false, not_false_eq_true, not_true_eq_false] <;>
    exact PEmpty.elim e

/-- A walk in `G.TriplicatedHom D T` has even length if and only if its endpoints share the same
`triplicatedColor`. -/
theorem even_length_iff_triplicatedColor_eq {V : Type*} {G : Digraph V} {D T : Finset V}
    {x y : TriplicatedVertex V} (p : ArrowWalk (G.TriplicatedHom D T) x y) :
    Even p.length ↔ triplicatedColor x = triplicatedColor y := by
  induction p with
  | nil => simp
  | @cons z w q e ih =>
    have hne : triplicatedColor z ≠ triplicatedColor w := triplicatedColor_ne_of_hom e
    dsimp only [ArrowWalk.length, Quiver.Path.length]
    erw [Nat.even_add_one, ih]
    cases hx : triplicatedColor x <;> cases hz : triplicatedColor z <;>
      cases hw : triplicatedColor w <;> simp_all

/-- Every directed walk from `.source` to `.sink` in `G.TriplicatedHom D T` has even length. -/
theorem even_length_triplicatedHom_walk {V : Type*} {G : Digraph V} {D T : Finset V}
    (p : ArrowWalk (G.TriplicatedHom D T) .source .sink) :
    Even p.length :=
  (even_length_iff_triplicatedColor_eq p).2 rfl

/-- Number of vertices of any `ArrowWalk` equals its length plus one. -/
private theorem arrowWalk_length_vertices {V : Type*} {Q : V → V → Type*} {x y : V}
    (p : ArrowWalk Q x y) : p.vertices.length = p.length + 1 := by
  let _ : Quiver V := ⟨Q⟩
  induction p with
  | nil => simp
  | cons q e ih =>
    change (Quiver.Path.cons q e).vertices.length = (Quiver.Path.cons q e).length + 1
    rw [Quiver.Path.vertices_cons, List.length_concat]
    exact congrArg Nat.succ ih

/-- Every directed walk from `.source` to `.sink` in `G.TriplicatedHom D T` visits an odd number
of vertices (with multiplicity). -/
theorem odd_length_vertices_triplicatedHom_walk {V : Type*} {G : Digraph V} {D T : Finset V}
    (p : ArrowWalk (G.TriplicatedHom D T) .source .sink) :
    Odd p.vertices.length := by
  rw [arrowWalk_length_vertices p]
  exact (even_length_triplicatedHom_walk p).add_one

/-- Every simple directed path from `.source` to `.sink` in `G.TriplicatedHom D T` visits an odd
number of distinct vertices. -/
theorem odd_card_vertices_triplicatedHom_path {V : Type*} [DecidableEq V] {G : Digraph V}
    {D T : Finset V} {p : ArrowWalk (G.TriplicatedHom D T) .source .sink} (hp : p.IsPath) :
    Odd p.vertices.toFinset.card := by
  rw [List.toFinset_card_of_nodup ((ArrowWalk.isPath_def p).1 hp)]
  exact odd_length_vertices_triplicatedHom_walk p

end TriplicatedNetwork

/-! ### Cut correspondence and max-flow / min-cut reduction -/

section CutReduction

variable {V : Type*}

/-- Generic two-weight capacity assignment on `G.TriplicatedHom D T`, placing `unitCap` on split
input/output arcs and `structCap` on structural and terminal arcs. -/
def triplicatedWeight (G : Digraph V) (D T : Finset V) {K : Type*}
    (unitCap structCap : K) : Assignment (G.TriplicatedHom D T) K
  | .inCopy _, .orig _, _ => unitCap
  | .orig _, .outCopy _, _ => unitCap
  | .orig _, .inCopy _, _ => structCap
  | .outCopy _, .orig _, _ => structCap
  | .source, .orig _, _ => structCap
  | .orig _, .sink, _ => structCap
  | .orig _, .orig _, e => PEmpty.elim e
  | .orig _, .source, e => PEmpty.elim e
  | .outCopy _, .outCopy _, e => PEmpty.elim e
  | .outCopy _, .inCopy _, e => PEmpty.elim e
  | .outCopy _, .source, e => PEmpty.elim e
  | .outCopy _, .sink, e => PEmpty.elim e
  | .inCopy _, .outCopy _, e => PEmpty.elim e
  | .inCopy _, .inCopy _, e => PEmpty.elim e
  | .inCopy _, .source, e => PEmpty.elim e
  | .inCopy _, .sink, e => PEmpty.elim e
  | .source, .outCopy _, e => PEmpty.elim e
  | .source, .inCopy _, e => PEmpty.elim e
  | .source, .source, e => PEmpty.elim e
  | .source, .sink, e => PEmpty.elim e
  | .sink, _, e => PEmpty.elim e

@[simp]
theorem triplicatedWeight_inCopy_orig (G : Digraph V) (D T : Finset V) {K : Type*}
    (unitCap structCap : K) {v w : V} (e : G.TriplicatedHom D T (.inCopy v) (.orig w)) :
    G.triplicatedWeight D T unitCap structCap e = unitCap := rfl

@[simp]
theorem triplicatedWeight_orig_outCopy (G : Digraph V) (D T : Finset V) {K : Type*}
    (unitCap structCap : K) {v w : V} (e : G.TriplicatedHom D T (.orig v) (.outCopy w)) :
    G.triplicatedWeight D T unitCap structCap e = unitCap := rfl

@[simp]
theorem triplicatedWeight_orig_inCopy (G : Digraph V) (D T : Finset V) {K : Type*}
    (unitCap structCap : K) {u v : V} (e : G.TriplicatedHom D T (.orig u) (.inCopy v)) :
    G.triplicatedWeight D T unitCap structCap e = structCap := rfl

@[simp]
theorem triplicatedWeight_outCopy_orig (G : Digraph V) (D T : Finset V) {K : Type*}
    (unitCap structCap : K) {u v : V} (e : G.TriplicatedHom D T (.outCopy u) (.orig v)) :
    G.triplicatedWeight D T unitCap structCap e = structCap := rfl

@[simp]
theorem triplicatedWeight_source_orig (G : Digraph V) (D T : Finset V) {K : Type*}
    (unitCap structCap : K) {d : V} (e : G.TriplicatedHom D T .source (.orig d)) :
    G.triplicatedWeight D T unitCap structCap e = structCap := rfl

@[simp]
theorem triplicatedWeight_orig_sink (G : Digraph V) (D T : Finset V) {K : Type*}
    (unitCap structCap : K) {t : V} (e : G.TriplicatedHom D T (.orig t) .sink) :
    G.triplicatedWeight D T unitCap structCap e = structCap := rfl

/-- Natural-number capacity assignment on `G.TriplicatedHom D T`: weight `1` on split arcs and `M`
on structural and terminal arcs. -/
def triplicatedCap (G : Digraph V) (D T : Finset V) (M : ℕ) :
    Assignment (G.TriplicatedHom D T) ℕ :=
  G.triplicatedWeight D T 1 M

/-- Definitional unfolding of `Digraph.triplicatedCap`. -/
lemma triplicatedCap_def (G : Digraph V) (D T : Finset V) (M : ℕ) :
    G.triplicatedCap D T M = G.triplicatedWeight D T 1 M := rfl

/-- Extended-natural capacity assignment on `G.TriplicatedHom D T`: weight `1` on split arcs and
`⊤` on structural and terminal arcs. -/
def triplicatedECap (G : Digraph V) (D T : Finset V) :
    Assignment (G.TriplicatedHom D T) ℕ∞ :=
  G.triplicatedWeight D T 1 ⊤

/-- Definitional unfolding of `Digraph.triplicatedECap`. -/
lemma triplicatedECap_def (G : Digraph V) (D T : Finset V) :
    G.triplicatedECap D T = G.triplicatedWeight D T 1 ⊤ := rfl

/-- Characterization of admissibility for `{.source}` and `{.sink}`. -/
theorem isAdmissible_source_sink_iff (S : Finset (TriplicatedVertex V)) :
    TerminalCut.IsAdmissible ({TriplicatedVertex.source} : Finset (TriplicatedVertex V))
      {TriplicatedVertex.sink} S ↔
      TriplicatedVertex.source ∈ S ∧ TriplicatedVertex.sink ∉ S := by
  rw [TerminalCut.isAdmissible_iff, Finset.singleton_subset_iff, Finset.disjoint_singleton_right]

section CutOps

variable [Fintype V] [DecidableEq V]

/-- Cut-extraction operator giving the out-boundary component `C` from a cut `S` in
`TriplicatedVertex V`: vertices `v` whose split output arc `.orig v → .outCopy v` crosses `S`. -/
def triplicatedCutOut (S : Finset (TriplicatedVertex V)) : Finset V :=
  univ.filter fun v ↦ .orig v ∈ S ∧ .outCopy v ∉ S

/-- Definitional unfolding of `Digraph.triplicatedCutOut`. -/
lemma triplicatedCutOut_def (S : Finset (TriplicatedVertex V)) :
    triplicatedCutOut S = univ.filter fun v ↦ .orig v ∈ S ∧ .outCopy v ∉ S := rfl

/-- Membership characterization for `Digraph.triplicatedCutOut`. -/
@[simp, grind =]
theorem mem_triplicatedCutOut_iff (S : Finset (TriplicatedVertex V)) (v : V) :
    v ∈ triplicatedCutOut S ↔ TriplicatedVertex.orig v ∈ S ∧ TriplicatedVertex.outCopy v ∉ S := by
  simp [triplicatedCutOut_def]

/-- Cut-extraction operator giving the in-boundary component `B` from a cut `S` in
`TriplicatedVertex V`: vertices `v` whose split input arc `.inCopy v → .orig v` crosses `S`. -/
def triplicatedCutIn (S : Finset (TriplicatedVertex V)) : Finset V :=
  univ.filter fun v ↦ .inCopy v ∈ S ∧ .orig v ∉ S

/-- Definitional unfolding of `Digraph.triplicatedCutIn`. -/
lemma triplicatedCutIn_def (S : Finset (TriplicatedVertex V)) :
    triplicatedCutIn S = univ.filter fun v ↦ .inCopy v ∈ S ∧ .orig v ∉ S := rfl

/-- Membership characterization for `Digraph.triplicatedCutIn`. -/
@[simp, grind =]
theorem mem_triplicatedCutIn_iff (S : Finset (TriplicatedVertex V)) (v : V) :
    v ∈ triplicatedCutIn S ↔ TriplicatedVertex.inCopy v ∈ S ∧ TriplicatedVertex.orig v ∉ S := by
  simp [triplicatedCutIn_def]

/-- Number of structural and terminal arcs crossing from `S` to `Sᶜ` when `.source ∈ S` and
`.sink ∉ S`. -/
noncomputable def structuralCrossingCount (G : Digraph V) (D T : Finset V)
    (S : Finset (TriplicatedVertex V)) : ℕ := by
  classical
  exact
    #{e : V × V | G.Adj e.1 e.2 ∧ .orig e.1 ∈ S ∧ .inCopy e.2 ∉ S} +
    #{e : V × V | G.Adj e.1 e.2 ∧ .outCopy e.1 ∈ S ∧ .orig e.2 ∉ S} +
    #{d : V | d ∈ D ∧ .orig d ∉ S} +
    #{t : V | t ∈ T ∧ .orig t ∈ S}

/-- Explicit formula for `structuralCrossingCount` when `DecidableRel G.Adj` is available. -/
private theorem structuralCrossingCount_eq_sum (G : Digraph V) (D T : Finset V)
    [DecidableRel G.Adj] (S : Finset (TriplicatedVertex V)) :
    G.structuralCrossingCount D T S =
      #{e : V × V | G.Adj e.1 e.2 ∧ .orig e.1 ∈ S ∧ .inCopy e.2 ∉ S} +
      #{e : V × V | G.Adj e.1 e.2 ∧ .outCopy e.1 ∈ S ∧ .orig e.2 ∉ S} +
      #{d : V | d ∈ D ∧ .orig d ∉ S} +
      #{t : V | t ∈ T ∧ .orig t ∈ S} := by
  classical
  dsimp only [structuralCrossingCount]
  congr!

/-- Vanishing of `structuralCrossingCount` characterizes cuts crossed by zero structural or
terminal arcs. -/
theorem structuralCrossingCount_eq_zero_iff (G : Digraph V) (D T : Finset V)
    (S : Finset (TriplicatedVertex V)) :
    G.structuralCrossingCount D T S = 0 ↔
      (∀ u v, G.Adj u v → TriplicatedVertex.orig u ∈ S → TriplicatedVertex.inCopy v ∈ S) ∧
      (∀ u v, G.Adj u v → TriplicatedVertex.orig v ∉ S → TriplicatedVertex.outCopy u ∉ S) ∧
      (∀ d ∈ D, TriplicatedVertex.orig d ∈ S) ∧
      (∀ t ∈ T, TriplicatedVertex.orig t ∉ S) := by
  classical
  rw [G.structuralCrossingCount_eq_sum D T S]
  simp only [Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun u v huv hu ↦ ?_, fun u v huv hv ↦ ?_, fun d hd ↦ ?_, fun t ht htS ↦ ?_⟩
    · by_contra hv
      exact @h1 (u, v) ⟨huv, hu, hv⟩
    · by_contra hu
      exact @h2 (u, v) ⟨huv, hu, hv⟩
    · by_contra hdS
      exact h3 ⟨hd, hdS⟩
    · exact h4 ⟨ht, htS⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨fun ⟨u, v⟩ ⟨huv, hu, hv⟩ ↦ hv (h1 u v huv hu),
      fun ⟨u, v⟩ ⟨huv, hu, hv⟩ ↦ h2 u v huv hv hu⟩,
      fun d ⟨hd, hdS⟩ ↦ hdS (h3 d hd)⟩,
      fun t ⟨ht, htS⟩ ↦ h4 t ht htS⟩

/-- Sum of an indicator `if Q then c else 0` over `{_u : PUnit.{1} // P}`. -/
private theorem sum_punit_subtype_ite {K : Type*} [AddCommMonoid K]
    (P Q : Prop) [Fintype {_u : PUnit.{1} // P}] [Decidable P] [Decidable Q] (c : K) :
    (∑ _e : {_u : PUnit.{1} // P}, if Q then c else 0) = if P ∧ Q then c else 0 := by
  by_cases hP : P
  · have hsum : (∑ _e : {_u : PUnit.{1} // P}, if Q then c else 0) = if Q then c else 0 :=
      Fintype.sum_subsingleton (fun _ ↦ if Q then c else 0) ⟨(), hP⟩
    rw [hsum]
    by_cases hQ : Q <;> simp [hP, hQ]
  · have hEmpty : IsEmpty {_u : PUnit.{1} // P} := ⟨fun e ↦ hP e.2⟩
    rw [Fintype.sum_empty]
    simp [hP]

/-- Sum of `if P x then c else 0` over `Fintype α` equals `#{x | P x} • c`. -/
private theorem sum_ite_const_eq_card_nsmul {α K : Type*} [Fintype α] [AddCommMonoid K]
    (P : α → Prop) [DecidablePred P] (c : K) :
    (∑ x : α, if P x then c else 0) = #{x : α | P x} • c := by
  rw [← Finset.sum_filter, Finset.sum_const]

/-- Diagonal sum over `{_u : PUnit.{1} // v = w}` collapses to `#{v | P v v} • c`. -/
private theorem sum_triplicated_diag_ite {K : Type*} [AddCommMonoid K]
    (P : V → V → Prop) [∀ v w, Decidable (P v w)] (c : K) :
    (∑ v : V, ∑ w : V, ∑ _e : {_u : PUnit.{1} // v = w}, if P v w then c else 0) =
      #{v : V | P v v} • c := by
  have h1 : ∀ v w : V,
      (∑ _e : {_u : PUnit.{1} // v = w}, if P v w then c else 0) =
        if v = w ∧ P v w then c else 0 :=
    fun v w ↦ sum_punit_subtype_ite _ _ _
  simp_rw [h1]
  have h2 : ∀ v : V,
      (∑ w : V, if v = w ∧ P v w then c else 0) = if P v v then c else 0 := by
    intro v
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hwv
      simp [hwv.symm]
    · intro hv
      exact (hv (mem_univ v)).elim
  simp_rw [h2]
  exact sum_ite_const_eq_card_nsmul (fun v ↦ P v v) c

omit [DecidableEq V] in
/-- Product sum over `{_u : PUnit.{1} // R u v}` collapses to
`#{e : V × V | R e.1 e.2 ∧ P e.1 e.2} • c`. -/
private theorem sum_triplicated_prod_ite {K : Type*} [AddCommMonoid K]
    (R P : V → V → Prop) [∀ u v, Fintype {_u : PUnit.{1} // R u v}]
    [∀ u v, Decidable (R u v)] [∀ u v, Decidable (P u v)] (c : K) :
    (∑ u : V, ∑ v : V, ∑ _e : {_u : PUnit.{1} // R u v}, if P u v then c else 0) =
      #{e : V × V | R e.1 e.2 ∧ P e.1 e.2} • c := by
  have h1 : ∀ u v : V,
      (∑ _e : {_u : PUnit.{1} // R u v}, if P u v then c else 0) =
        if R u v ∧ P u v then c else 0 :=
    fun u v ↦ sum_punit_subtype_ite _ _ _
  simp_rw [h1, ← Fintype.sum_prod_type']
  exact sum_ite_const_eq_card_nsmul (fun e : V × V ↦ R e.1 e.2 ∧ P e.1 e.2) c

/-- **Cut-Capacity Decomposition**: for any `.source`–`.sink` cut `S`, the capacity of `S` under
`G.triplicatedWeight D T unitCap structCap` decomposes into `(triplicatedCutIn S).card +
(triplicatedCutOut S).card` copies of `unitCap` plus `G.structuralCrossingCount D T S` copies of
`structCap`. -/
theorem arrowSum_triplicatedWeight {K : Type*} [AddCommMonoid K]
    (G : Digraph V) (D T : Finset V) (unitCap structCap : K)
    {S : Finset (TriplicatedVertex V)}
    (hS : TerminalCut.IsAdmissible {TriplicatedVertex.source} {TriplicatedVertex.sink} S) :
    arrowSum (G.triplicatedWeight D T unitCap structCap) S Sᶜ =
      ((triplicatedCutIn S).card + (triplicatedCutOut S).card) • unitCap +
        G.structuralCrossingCount D T S • structCap := by
  classical
  obtain ⟨hSrcS, hSnkS⟩ := (isAdmissible_source_sink_iff S).1 hS
  rw [arrowSum_eq_sum_ite]
  simp_rw [sum_triplicatedVertex]
  dsimp only [TriplicatedHom]
  simp only [triplicatedWeight_inCopy_orig, triplicatedWeight_orig_outCopy,
    triplicatedWeight_orig_inCopy, triplicatedWeight_outCopy_orig, triplicatedWeight_source_orig,
    triplicatedWeight_orig_sink, Fintype.sum_empty, Finset.sum_add_distrib, Finset.sum_const_zero,
    add_zero, zero_add, mem_compl]
  have hIn : (∑ v : V, ∑ w : V, ∑ _e : {_u : PUnit.{1} // v = w},
      if TriplicatedVertex.inCopy v ∈ S ∧ TriplicatedVertex.orig w ∉ S then unitCap else 0) =
      (triplicatedCutIn S).card • unitCap := by
    rw [sum_triplicated_diag_ite, triplicatedCutIn_def]
  have hOut : (∑ v : V, ∑ w : V, ∑ _e : {_u : PUnit.{1} // v = w},
      if TriplicatedVertex.orig v ∈ S ∧ TriplicatedVertex.outCopy w ∉ S then unitCap else 0) =
      (triplicatedCutOut S).card • unitCap := by
    rw [sum_triplicated_diag_ite, triplicatedCutOut_def]
  have hFwd : (∑ u : V, ∑ v : V, ∑ _e : {_u : PUnit.{1} // G.Adj u v},
      if TriplicatedVertex.orig u ∈ S ∧ TriplicatedVertex.inCopy v ∉ S then structCap else 0) =
      #{e : V × V | G.Adj e.1 e.2 ∧ .orig e.1 ∈ S ∧ .inCopy e.2 ∉ S} • structCap :=
    sum_triplicated_prod_ite G.Adj
      (fun u v ↦ TriplicatedVertex.orig u ∈ S ∧ TriplicatedVertex.inCopy v ∉ S) structCap
  have hBwd : (∑ u : V, ∑ v : V, ∑ _e : {_u : PUnit.{1} // G.Adj u v},
      if TriplicatedVertex.outCopy u ∈ S ∧ TriplicatedVertex.orig v ∉ S then structCap else 0) =
      #{e : V × V | G.Adj e.1 e.2 ∧ .outCopy e.1 ∈ S ∧ .orig e.2 ∉ S} • structCap :=
    sum_triplicated_prod_ite G.Adj
      (fun u v ↦ TriplicatedVertex.outCopy u ∈ S ∧ TriplicatedVertex.orig v ∉ S) structCap
  have hSrc : (∑ d : V, ∑ _e : {_u : PUnit.{1} // d ∈ D},
      if TriplicatedVertex.source ∈ S ∧ TriplicatedVertex.orig d ∉ S then structCap else 0) =
      #{d : V | d ∈ D ∧ .orig d ∉ S} • structCap := by
    have h1 : ∀ d : V, (∑ _e : {_u : PUnit.{1} // d ∈ D},
        if TriplicatedVertex.source ∈ S ∧ TriplicatedVertex.orig d ∉ S then structCap else 0) =
        if d ∈ D ∧ TriplicatedVertex.orig d ∉ S then structCap else 0 := by
      intro d
      rw [sum_punit_subtype_ite]
      simp [hSrcS]
    simp_rw [h1]
    rw [sum_ite_const_eq_card_nsmul]
  have hSnk : (∑ t : V, ∑ _e : {_u : PUnit.{1} // t ∈ T},
      if TriplicatedVertex.orig t ∈ S ∧ TriplicatedVertex.sink ∉ S then structCap else 0) =
      #{t : V | t ∈ T ∧ .orig t ∈ S} • structCap := by
    have h1 : ∀ t : V, (∑ _e : {_u : PUnit.{1} // t ∈ T},
        if TriplicatedVertex.orig t ∈ S ∧ TriplicatedVertex.sink ∉ S then structCap else 0) =
        if t ∈ T ∧ TriplicatedVertex.orig t ∈ S then structCap else 0 := by
      intro t
      rw [sum_punit_subtype_ite]
      simp [hSnkS]
    simp_rw [h1]
    rw [sum_ite_const_eq_card_nsmul]
  rw [hIn, hOut, hFwd, hBwd, hSrc, hSnk, G.structuralCrossingCount_eq_sum D T S]
  simp only [add_nsmul]
  abel

/-- Any `.source`–`.sink` cut `S` with zero structural crossings yields an adjacent node-cut pair
`(triplicatedCutIn S, triplicatedCutOut S)` witnessed by `W = {v | .orig v ∈ S}`. -/
private theorem isSeparatingBoundaryPair_of_structuralCrossingCount_eq_zero
    (G : Digraph V) (D T : Finset V) (S : Finset (TriplicatedVertex V))
    (hZero : G.structuralCrossingCount D T S = 0) :
    G.IsSeparatingBoundaryPair D T (triplicatedCutIn S) (triplicatedCutOut S)
      (univ.filter fun v ↦ TriplicatedVertex.orig v ∈ S) := by
  obtain ⟨hFwd, hBwd, hSrc, hSnk⟩ := (G.structuralCrossingCount_eq_zero_iff D T S).1 hZero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    exact mem_filter.2 ⟨mem_univ d, hSrc d hd⟩
  · rw [Finset.disjoint_left]
    intro t htW htT
    exact hSnk t htT (mem_filter.1 htW).2
  · intro v hvOut
    obtain ⟨hvW, u, huW, huv⟩ := mem_outBoundary_iff.1 hvOut
    have hvOrig : TriplicatedVertex.orig v ∉ S := fun h ↦ hvW (mem_filter.2 ⟨mem_univ v, h⟩)
    have huOrig : TriplicatedVertex.orig u ∈ S := (mem_filter.1 huW).2
    exact (mem_triplicatedCutIn_iff S v).2 ⟨hFwd u v huv huOrig, hvOrig⟩
  · intro u huIn
    obtain ⟨huW, v, hvW, huv⟩ := mem_inBoundary_iff.1 huIn
    have hvOrig : TriplicatedVertex.orig v ∉ S := fun h ↦ hvW (mem_filter.2 ⟨mem_univ v, h⟩)
    have huOrig : TriplicatedVertex.orig u ∈ S := (mem_filter.1 huW).2
    exact (mem_triplicatedCutOut_iff S u).2 ⟨huOrig, hBwd u v huv hvOrig⟩

/-- **Sub-Threshold Cut Theorem (`ℕ` capacities)**: any admissible `.source`–`.sink` cut `S` with
`arrowSum (G.triplicatedCap D T M) S Sᶜ < M` has zero structural crossings, cut value
`(triplicatedCutIn S).card + (triplicatedCutOut S).card`, and induces an adjacent node-cut pair
`(triplicatedCutIn S, triplicatedCutOut S)`. -/
theorem isAdjacentNodeCut_of_arrowSum_triplicatedCap_lt (G : Digraph V) (D T : Finset V)
    (M : ℕ) {S : Finset (TriplicatedVertex V)}
    (hS : TerminalCut.IsAdmissible {TriplicatedVertex.source} {TriplicatedVertex.sink} S)
    (hlt : arrowSum (G.triplicatedCap D T M) S Sᶜ < M) :
    G.structuralCrossingCount D T S = 0 ∧
      arrowSum (G.triplicatedCap D T M) S Sᶜ =
        (triplicatedCutIn S).card + (triplicatedCutOut S).card ∧
      G.IsAdjacentNodeCut D T (triplicatedCutIn S) (triplicatedCutOut S) := by
  have hsum : arrowSum (G.triplicatedCap D T M) S Sᶜ =
      (triplicatedCutIn S).card + (triplicatedCutOut S).card +
        G.structuralCrossingCount D T S * M := by
    rw [triplicatedCap_def, arrowSum_triplicatedWeight G D T 1 M hS]
    simp [smul_eq_mul]
  have hZero : G.structuralCrossingCount D T S = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [hsum, hk, Nat.succ_mul] at hlt
    omega
  refine ⟨hZero, ?_, ?_⟩
  · rw [hsum, hZero, Nat.zero_mul, add_zero]
  · exact (G.isAdjacentNodeCut_iff_exists_isSeparatingBoundaryPair D T _ _).2
      ⟨_, G.isSeparatingBoundaryPair_of_structuralCrossingCount_eq_zero D T S hZero⟩

/-- **Sub-Threshold Cut Theorem (`ℕ∞` capacities)**: any admissible `.source`–`.sink` cut `S`
with finite capacity under `G.triplicatedECap D T` has zero structural crossings, cut value
`((triplicatedCutIn S).card + (triplicatedCutOut S).card : ℕ)`, and induces an adjacent node-cut
pair `(triplicatedCutIn S, triplicatedCutOut S)`. -/
theorem isAdjacentNodeCut_of_arrowSum_triplicatedECap_lt_top (G : Digraph V) (D T : Finset V)
    {S : Finset (TriplicatedVertex V)}
    (hS : TerminalCut.IsAdmissible {TriplicatedVertex.source} {TriplicatedVertex.sink} S)
    (hlt : arrowSum (G.triplicatedECap D T) S Sᶜ < ⊤) :
    G.structuralCrossingCount D T S = 0 ∧
      arrowSum (G.triplicatedECap D T) S Sᶜ =
        (((triplicatedCutIn S).card + (triplicatedCutOut S).card : ℕ) : ℕ∞) ∧
      G.IsAdjacentNodeCut D T (triplicatedCutIn S) (triplicatedCutOut S) := by
  have hsum : arrowSum (G.triplicatedECap D T) S Sᶜ =
      (((triplicatedCutIn S).card + (triplicatedCutOut S).card : ℕ) : ℕ∞) +
        G.structuralCrossingCount D T S • (⊤ : ℕ∞) := by
    rw [triplicatedECap_def, arrowSum_triplicatedWeight G D T 1 ⊤ hS]
    simp
  have hZero : G.structuralCrossingCount D T S = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [hsum, hk, succ_nsmul', top_add, add_top] at hlt
    exact (lt_irrefl ⊤ hlt)
  refine ⟨hZero, ?_, ?_⟩
  · rw [hsum, hZero, zero_nsmul, add_zero]
  · exact (G.isAdjacentNodeCut_iff_exists_isSeparatingBoundaryPair D T _ _).2
      ⟨_, G.isSeparatingBoundaryPair_of_structuralCrossingCount_eq_zero D T S hZero⟩

/-- Canonical `.source`–`.sink` cut in `TriplicatedVertex V` associated with a separating vertex
set `W : Finset V`. -/
noncomputable def triplicatedCutOfSet (G : Digraph V) (W : Finset V) :
    Finset (TriplicatedVertex V) := by
  classical
  exact univ.filter fun x ↦ match x with
    | .orig v => v ∈ W
    | .inCopy v => v ∈ W ∨ v ∈ G.outBoundary W
    | .outCopy u => u ∈ W ∧ u ∉ G.inBoundary W
    | .source => True
    | .sink => False

/-- Definitional unfolding of `Digraph.triplicatedCutOfSet`. -/
lemma triplicatedCutOfSet_def (G : Digraph V) (W : Finset V) :
    G.triplicatedCutOfSet W = @Finset.filter (TriplicatedVertex V) (fun x ↦ match x with
      | .orig v => v ∈ W
      | .inCopy v => v ∈ W ∨ v ∈ G.outBoundary W
      | .outCopy u => u ∈ W ∧ u ∉ G.inBoundary W
      | .source => True
      | .sink => False) (Classical.decPred _) univ :=
  rfl

@[simp]
theorem orig_mem_triplicatedCutOfSet_iff (G : Digraph V) (W : Finset V) (v : V) :
    TriplicatedVertex.orig v ∈ G.triplicatedCutOfSet W ↔ v ∈ W := by
  classical
  rw [triplicatedCutOfSet_def]
  simp

@[simp]
theorem inCopy_mem_triplicatedCutOfSet_iff (G : Digraph V) (W : Finset V) (v : V) :
    TriplicatedVertex.inCopy v ∈ G.triplicatedCutOfSet W ↔ v ∈ W ∨ v ∈ G.outBoundary W := by
  classical
  rw [triplicatedCutOfSet_def]
  simp

@[simp]
theorem outCopy_mem_triplicatedCutOfSet_iff (G : Digraph V) (W : Finset V) (u : V) :
    TriplicatedVertex.outCopy u ∈ G.triplicatedCutOfSet W ↔ u ∈ W ∧ u ∉ G.inBoundary W := by
  classical
  rw [triplicatedCutOfSet_def]
  simp

@[simp]
theorem source_mem_triplicatedCutOfSet (G : Digraph V) (W : Finset V) :
    TriplicatedVertex.source ∈ G.triplicatedCutOfSet W := by
  classical
  rw [triplicatedCutOfSet_def]
  simp

@[simp]
theorem sink_notMem_triplicatedCutOfSet (G : Digraph V) (W : Finset V) :
    TriplicatedVertex.sink ∉ G.triplicatedCutOfSet W := by
  classical
  rw [triplicatedCutOfSet_def]
  simp

/-- When `D ⊆ W` and `Disjoint W T`, `G.triplicatedCutOfSet W` is an admissible `.source`–`.sink`
cut recovering `(G.outBoundary W, G.inBoundary W)` with zero structural crossings and capacity
`(G.outBoundary W).card + (G.inBoundary W).card`. -/
theorem triplicatedCutOfSet_spec (G : Digraph V) {D T W : Finset V}
    (hDW : D ⊆ W) (hWT : Disjoint W T) (M : ℕ) :
    TerminalCut.IsAdmissible {TriplicatedVertex.source} {TriplicatedVertex.sink}
        (G.triplicatedCutOfSet W) ∧
      triplicatedCutIn (G.triplicatedCutOfSet W) = G.outBoundary W ∧
      triplicatedCutOut (G.triplicatedCutOfSet W) = G.inBoundary W ∧
      G.structuralCrossingCount D T (G.triplicatedCutOfSet W) = 0 ∧
      arrowSum (G.triplicatedCap D T M) (G.triplicatedCutOfSet W) (G.triplicatedCutOfSet W)ᶜ =
        (G.outBoundary W).card + (G.inBoundary W).card ∧
      arrowSum (G.triplicatedECap D T) (G.triplicatedCutOfSet W) (G.triplicatedCutOfSet W)ᶜ =
        (((G.outBoundary W).card + (G.inBoundary W).card : ℕ) : ℕ∞) := by
  have hAdm : TerminalCut.IsAdmissible {TriplicatedVertex.source} {TriplicatedVertex.sink}
      (G.triplicatedCutOfSet W) :=
    (isAdmissible_source_sink_iff _).2
      ⟨G.source_mem_triplicatedCutOfSet W, G.sink_notMem_triplicatedCutOfSet W⟩
  have hIn : triplicatedCutIn (G.triplicatedCutOfSet W) = G.outBoundary W := by
    ext v
    simp only [mem_triplicatedCutIn_iff, inCopy_mem_triplicatedCutOfSet_iff,
      orig_mem_triplicatedCutOfSet_iff]
    exact ⟨fun ⟨h, hvW⟩ ↦ h.resolve_left hvW, fun hvOut ↦
      ⟨.inr hvOut, (mem_outBoundary_iff.1 hvOut).1⟩⟩
  have hOut : triplicatedCutOut (G.triplicatedCutOfSet W) = G.inBoundary W := by
    ext u
    simp only [mem_triplicatedCutOut_iff, orig_mem_triplicatedCutOfSet_iff,
      outCopy_mem_triplicatedCutOfSet_iff]
    exact ⟨fun ⟨huW, hnot⟩ ↦ by_contra fun huIn ↦ hnot ⟨huW, huIn⟩,
      fun huIn ↦ ⟨G.inBoundary_subset W huIn, fun ⟨_, huNotIn⟩ ↦ huNotIn huIn⟩⟩
  have hZero : G.structuralCrossingCount D T (G.triplicatedCutOfSet W) = 0 := by
    rw [G.structuralCrossingCount_eq_zero_iff]
    refine ⟨fun u v huv hu ↦ ?_, fun u v huv hv ↦ ?_, fun d hd ↦ ?_, fun t ht ↦ ?_⟩
    · rw [orig_mem_triplicatedCutOfSet_iff] at hu
      rw [inCopy_mem_triplicatedCutOfSet_iff]
      by_cases hvW : v ∈ W
      · exact .inl hvW
      · exact .inr (mem_outBoundary_iff.2 ⟨hvW, u, hu, huv⟩)
    · rw [orig_mem_triplicatedCutOfSet_iff] at hv
      rw [outCopy_mem_triplicatedCutOfSet_iff]
      rintro ⟨huW, huNotIn⟩
      exact huNotIn (mem_inBoundary_iff.2 ⟨huW, v, hv, huv⟩)
    · exact (G.orig_mem_triplicatedCutOfSet_iff W d).2 (hDW hd)
    · exact (G.orig_mem_triplicatedCutOfSet_iff W t).not.2 (Finset.disjoint_right.1 hWT ht)
  have hCap : arrowSum (G.triplicatedCap D T M)
      (G.triplicatedCutOfSet W) (G.triplicatedCutOfSet W)ᶜ =
      (G.outBoundary W).card + (G.inBoundary W).card := by
    rw [triplicatedCap_def, G.arrowSum_triplicatedWeight D T 1 M hAdm, hIn, hOut, hZero]
    simp [smul_eq_mul]
  have hECap : arrowSum (G.triplicatedECap D T)
      (G.triplicatedCutOfSet W) (G.triplicatedCutOfSet W)ᶜ =
      (((G.outBoundary W).card + (G.inBoundary W).card : ℕ) : ℕ∞) := by
    rw [triplicatedECap_def, G.arrowSum_triplicatedWeight D T 1 ⊤ hAdm, hIn, hOut, hZero]
    simp
  exact ⟨hAdm, hIn, hOut, hZero, hCap, hECap⟩

/-- **Converse Cut Bound**: whenever `Disjoint D T`, for every `W` with `D ⊆ W` and `Disjoint W T`,
there exists an admissible `.source`–`.sink` cut `S` of capacity `(G.outBoundary W).card +
(G.inBoundary W).card ≤ Fintype.card V < Fintype.card V + 1`. -/
theorem exists_admissible_cut_of_separating_set (G : Digraph V) {D T W : Finset V}
    (hDW : D ⊆ W) (hWT : Disjoint W T) (M : ℕ) :
    ∃ S : Finset (TriplicatedVertex V),
      TerminalCut.IsAdmissible {TriplicatedVertex.source} {TriplicatedVertex.sink} S ∧
      arrowSum (G.triplicatedCap D T M) S Sᶜ = (G.outBoundary W).card + (G.inBoundary W).card ∧
      (G.outBoundary W).card + (G.inBoundary W).card ≤ Fintype.card V ∧
      (G.outBoundary W).card + (G.inBoundary W).card < Fintype.card V + 1 := by
  obtain ⟨hAdm, _, _, _, hCap, _⟩ := G.triplicatedCutOfSet_spec hDW hWT M
  have hle : (G.outBoundary W).card + (G.inBoundary W).card ≤ Fintype.card V := by
    rw [Nat.add_comm]
    exact G.card_inBoundary_add_card_outBoundary_le W
  exact ⟨G.triplicatedCutOfSet W, hAdm, hCap, hle, Nat.lt_succ_of_le hle⟩

/-- **Main Reduction Theorem (`ℕ` capacities)**: when `Disjoint D T` and
`Fintype.card V + 1 ≤ M`, if `S` is a minimum `.source`–`.sink` cut for `G.triplicatedCap D T M`,
then `(triplicatedCutIn S, triplicatedCutOut S)` is a minimum adjacent node-cut pair for `(D, T)`
in `G`, and the minimum cut capacity equals
`(triplicatedCutIn S).card + (triplicatedCutOut S).card`. -/
theorem isMinAdjacentNodeCut_of_isMinimum_triplicatedCap (G : Digraph V) {D T : Finset V}
    (hDT : Disjoint D T) {M : ℕ} (hM : Fintype.card V + 1 ≤ M)
    {S : Finset (TriplicatedVertex V)}
    (hS : TerminalCut.IsMinimum
      (fun U ↦ arrowSum (G.triplicatedCap D T M) U Uᶜ)
      {TriplicatedVertex.source} {TriplicatedVertex.sink} S) :
    G.IsMinAdjacentNodeCut D T (triplicatedCutIn S) (triplicatedCutOut S) ∧
      arrowSum (G.triplicatedCap D T M) S Sᶜ =
        (triplicatedCutIn S).card + (triplicatedCutOut S).card := by
  obtain ⟨S₀, hS₀Adm, hS₀Cap, _, hS₀Lt⟩ :=
    G.exists_admissible_cut_of_separating_set Subset.rfl hDT M
  have hlt : arrowSum (G.triplicatedCap D T M) S Sᶜ < M := by
    calc
      arrowSum (G.triplicatedCap D T M) S Sᶜ
          ≤ arrowSum (G.triplicatedCap D T M) S₀ S₀ᶜ := hS.le hS₀Adm
      _ = (G.outBoundary D).card + (G.inBoundary D).card := hS₀Cap
      _ < Fintype.card V + 1 := hS₀Lt
      _ ≤ M := hM
  obtain ⟨_, hSCap, hCut⟩ :=
    G.isAdjacentNodeCut_of_arrowSum_triplicatedCap_lt D T M hS.admissible hlt
  refine ⟨⟨hCut, fun B' C' hB'C' ↦ ?_⟩, hSCap⟩
  obtain ⟨W', hDW', hW'T, hout', hin'⟩ :=
    (G.isAdjacentNodeCut_iff_exists_isSeparatingBoundaryPair D T B' C').1 hB'C'
  obtain ⟨S', hS'Adm, hS'Cap, _, _⟩ := G.exists_admissible_cut_of_separating_set hDW' hW'T M
  calc
    (triplicatedCutIn S).card + (triplicatedCutOut S).card
        = arrowSum (G.triplicatedCap D T M) S Sᶜ := hSCap.symm
    _ ≤ arrowSum (G.triplicatedCap D T M) S' S'ᶜ := hS.le hS'Adm
    _ = (G.outBoundary W').card + (G.inBoundary W').card := hS'Cap
    _ ≤ B'.card + C'.card :=
        Nat.add_le_add (Finset.card_le_card hout') (Finset.card_le_card hin')

/-- **Main Reduction Theorem (`ℕ∞` capacities)**: when `Disjoint D T`, if `S` is a minimum
`.source`–`.sink` cut for `G.triplicatedECap D T`, then
`(triplicatedCutIn S, triplicatedCutOut S)` is a minimum adjacent node-cut pair for `(D, T)` in
`G`, and the minimum cut capacity equals
`(((triplicatedCutIn S).card + (triplicatedCutOut S).card : ℕ) : ℕ∞)`. -/
theorem isMinAdjacentNodeCut_of_isMinimum_triplicatedECap (G : Digraph V) {D T : Finset V}
    (hDT : Disjoint D T) {S : Finset (TriplicatedVertex V)}
    (hS : TerminalCut.IsMinimum
      (fun U ↦ arrowSum (G.triplicatedECap D T) U Uᶜ)
      {TriplicatedVertex.source} {TriplicatedVertex.sink} S) :
    G.IsMinAdjacentNodeCut D T (triplicatedCutIn S) (triplicatedCutOut S) ∧
      arrowSum (G.triplicatedECap D T) S Sᶜ =
        (((triplicatedCutIn S).card + (triplicatedCutOut S).card : ℕ) : ℕ∞) := by
  obtain ⟨hS₀Adm, _, _, _, _, hS₀ECap⟩ := G.triplicatedCutOfSet_spec Subset.rfl hDT 1
  have hlt : arrowSum (G.triplicatedECap D T) S Sᶜ < ⊤ := by
    calc
      arrowSum (G.triplicatedECap D T) S Sᶜ
          ≤ arrowSum (G.triplicatedECap D T)
            (G.triplicatedCutOfSet D) (G.triplicatedCutOfSet D)ᶜ := hS.le hS₀Adm
      _ = (((G.outBoundary D).card + (G.inBoundary D).card : ℕ) : ℕ∞) := hS₀ECap
      _ < ⊤ := WithTop.natCast_lt_top _
  obtain ⟨_, hSCap, hCut⟩ :=
    G.isAdjacentNodeCut_of_arrowSum_triplicatedECap_lt_top D T hS.admissible hlt
  refine ⟨⟨hCut, fun B' C' hB'C' ↦ ?_⟩, hSCap⟩
  obtain ⟨W', hDW', hW'T, hout', hin'⟩ :=
    (G.isAdjacentNodeCut_iff_exists_isSeparatingBoundaryPair D T B' C').1 hB'C'
  obtain ⟨hS'Adm, _, _, _, _, hS'ECap⟩ := G.triplicatedCutOfSet_spec hDW' hW'T 1
  have hleENat :
      (((triplicatedCutIn S).card + (triplicatedCutOut S).card : ℕ) : ℕ∞) ≤
        ((B'.card + C'.card : ℕ) : ℕ∞) := by
    calc
      (((triplicatedCutIn S).card + (triplicatedCutOut S).card : ℕ) : ℕ∞)
          = arrowSum (G.triplicatedECap D T) S Sᶜ := hSCap.symm
      _ ≤ arrowSum (G.triplicatedECap D T)
            (G.triplicatedCutOfSet W') (G.triplicatedCutOfSet W')ᶜ := hS.le hS'Adm
      _ = (((G.outBoundary W').card + (G.inBoundary W').card : ℕ) : ℕ∞) := hS'ECap
      _ ≤ ((B'.card + C'.card : ℕ) : ℕ∞) :=
          Nat.cast_le.2
            (Nat.add_le_add (Finset.card_le_card hout') (Finset.card_le_card hin'))
  exact Nat.cast_le.1 hleENat

/-- **Max-Flow / Min-Cut Reduction for Minimum Adjacent Node Cuts**: when `Disjoint D T`, there
exist a maximum `.source`–`.sink` flow `f` in `G.TriplicatedHom D T` with capacities
`(G.triplicatedCap D T (Fintype.card V + 1)).map (Nat.cast : ℕ → ℤ)` and a minimum
`.source`–`.sink` cut `S` such that `f.val = ((triplicatedCutIn S).card + (triplicatedCutOut S).card
: ℕ)` and `G.IsMinAdjacentNodeCut D T (triplicatedCutIn S) (triplicatedCutOut S)`. -/
theorem exists_isMinAdjacentNodeCut_via_maxFlow (G : Digraph V) {D T : Finset V}
    (hDT : Disjoint D T) :
    ∃ (f : Flow ((G.triplicatedCap D T (Fintype.card V + 1)).map (Nat.cast : ℕ → ℤ))
        TriplicatedVertex.source TriplicatedVertex.sink)
      (S : Finset (TriplicatedVertex V)),
      f.IsMaximum ∧
      TerminalCut.IsMinimum
        (fun U ↦ arrowSum (G.triplicatedCap D T (Fintype.card V + 1)) U Uᶜ)
        {TriplicatedVertex.source} {TriplicatedVertex.sink} S ∧
      f.val = (((triplicatedCutIn S).card + (triplicatedCutOut S).card : ℕ) : ℤ) ∧
      G.IsMinAdjacentNodeCut D T (triplicatedCutIn S) (triplicatedCutOut S) := by
  let capN := G.triplicatedCap D T (Fintype.card V + 1)
  let capZ : Assignment (G.TriplicatedHom D T) ℤ := capN.map (Nat.cast : ℕ → ℤ)
  have hst : (TriplicatedVertex.source : TriplicatedVertex V) ≠ .sink := by
    intro h
    cases h
  have hcap : 0 ≤ capZ := fun _ _ e ↦ Nat.cast_nonneg (capN e)
  obtain ⟨f, S, hSrcS, hSnkS, hfval⟩ := Flow.exists_val_eq_arrowSum hst hcap
  have hfMax : f.IsMaximum :=
    Flow.isMaximum_iff.2 fun g ↦ hfval ▸ g.val_le_arrowSum hSrcS hSnkS
  have hSAdm : TerminalCut.IsAdmissible {TriplicatedVertex.source} {TriplicatedVertex.sink} S :=
    (isAdmissible_source_sink_iff S).2 ⟨hSrcS, hSnkS⟩
  have hSMin : TerminalCut.IsMinimum (fun U ↦ arrowSum capN U Uᶜ)
      {TriplicatedVertex.source} {TriplicatedVertex.sink} S := by
    rw [TerminalCut.isMinimum_iff]
    refine ⟨hSAdm, fun U hU ↦ ?_⟩
    obtain ⟨hSrcU, hSnkU⟩ := (isAdmissible_source_sink_iff U).1 hU
    have hleZ : arrowSum capZ S Sᶜ ≤ arrowSum capZ U Uᶜ := by
      rw [← hfval]
      exact f.val_le_arrowSum hSrcU hSnkU
    have hmapS : ((arrowSum capN S Sᶜ : ℕ) : ℤ) = arrowSum capZ S Sᶜ :=
      map_arrowSum (Nat.castAddMonoidHom ℤ) capN S Sᶜ
    have hmapU : ((arrowSum capN U Uᶜ : ℕ) : ℤ) = arrowSum capZ U Uᶜ :=
      map_arrowSum (Nat.castAddMonoidHom ℤ) capN U Uᶜ
    rw [← hmapS, ← hmapU, Nat.cast_le] at hleZ
    exact hleZ
  obtain ⟨hMinCut, hSCap⟩ :=
    G.isMinAdjacentNodeCut_of_isMinimum_triplicatedCap hDT le_rfl hSMin
  have hmapS : ((arrowSum capN S Sᶜ : ℕ) : ℤ) = arrowSum capZ S Sᶜ :=
    map_arrowSum (Nat.castAddMonoidHom ℤ) capN S Sᶜ
  refine ⟨f, S, hfMax, hSMin, ?_, hMinCut⟩
  rw [hfval, ← hmapS, hSCap]

end CutOps

end CutReduction

/-! ### Concrete witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- Sample directed path digraph on `Fin 3` with arcs `0 → 1` and `1 → 2`. -/
private def pathDigraphFinThree : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

private instance : DecidableRel pathDigraphFinThree.Adj :=
  inferInstanceAs <| DecidableRel fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Positive and negative witness on `Fin 3`: there exists a digraph `G` on `Fin 3` where
`({1}, {0})` is a minimum adjacent node-cut pair of total size `2`, `({2}, {0})` fails to cut
`0 → 1 → 2`, and the triplicated network has `11` vertices and `12` arcs. -/
theorem exists_fin_three_edgeNodeCut_witness :
    ∃ G : Digraph (Fin 3),
      G.IsMinAdjacentNodeCut {0} {2} {1} {0} ∧
      ¬ G.IsAdjacentNodeCut {0} {2} {2} {0} ∧
      Fintype.card (TriplicatedVertex (Fin 3)) = 11 ∧
      (∑ x : TriplicatedVertex (Fin 3), ∑ y : TriplicatedVertex (Fin 3),
        Fintype.card (G.TriplicatedHom {0} {2} x y)) = 12 := by
  have hCut : pathDigraphFinThree.IsAdjacentNodeCut {0} {2} {1} {0} := by
    rw [pathDigraphFinThree.isAdjacentNodeCut_iff_exists_isSeparatingBoundaryPair]
    refine ⟨{0}, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro v hv
      obtain ⟨hv0, u, hu0, huv⟩ := mem_outBoundary_iff.1 hv
      have hu : u = 0 := by simpa using hu0
      subst hu
      rcases huv with ⟨_, rfl⟩ | ⟨h01, _⟩
      · simp
      · exact absurd h01 (by decide)
    · intro u hu
      exact mem_singleton.2 (mem_singleton.1 (inBoundary_subset pathDigraphFinThree {0} hu))
  have hMin : pathDigraphFinThree.IsMinAdjacentNodeCut {0} {2} {1} {0} := by
    refine ⟨hCut, fun B' C' hB'C' ↦ ?_⟩
    have e01 : pathDigraphFinThree.AdjHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
    have e12 : pathDigraphFinThree.AdjHom 1 2 := ⟨Or.inr ⟨rfl, rfl⟩⟩
    let p : ArrowWalk pathDigraphFinThree.AdjHom 0 2 :=
      ((ArrowWalk.nil 0).cons e01).cons e12
    obtain ⟨_, _, haC', haB'⟩ := hB'C' 0 (by simp) 2 (by simp) p
    have hB'pos : 0 < B'.card := Finset.card_pos.2 ⟨_, haB'⟩
    have hC'pos : 0 < C'.card := Finset.card_pos.2 ⟨_, haC'⟩
    simp only [Finset.card_singleton]
    omega
  have hNotCut : ¬ pathDigraphFinThree.IsAdjacentNodeCut {0} {2} {2} {0} := by
    intro h
    have e01 : pathDigraphFinThree.AdjHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
    have e12 : pathDigraphFinThree.AdjHom 1 2 := ⟨Or.inr ⟨rfl, rfl⟩⟩
    let p : ArrowWalk pathDigraphFinThree.AdjHom 0 2 :=
      ((ArrowWalk.nil 0).cons e01).cons e12
    obtain ⟨a, ha, haC, haB⟩ := h 0 (by simp) 2 (by simp) p
    have ha' : a = ⟨0, 1, e01⟩ ∨ a = ⟨1, 2, e12⟩ := by
      simpa [p, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil] using ha
    rcases ha' with rfl | rfl
    · simp at haB
    · simp at haC
  have hCardV : Fintype.card (TriplicatedVertex (Fin 3)) = 11 := by
    rw [card_triplicatedVertex]
    simp
  have hCardE : (∑ x : TriplicatedVertex (Fin 3), ∑ y : TriplicatedVertex (Fin 3),
      Fintype.card (pathDigraphFinThree.TriplicatedHom {0} {2} x y)) = 12 := by
    rw [card_triplicatedHom]
    have hAdjCard : #{e : Fin 3 × Fin 3 | pathDigraphFinThree.Adj e.1 e.2} = 2 := by
      decide
    rw [hAdjCard]
    simp
  exact ⟨pathDigraphFinThree, hMin, hNotCut, hCardV, hCardE⟩

/-- Sample funnel digraph on `Fin 4` with arcs `0 → 2`, `1 → 2`, and `2 → 3`, terminals
`D = {0, 1}` and `T = {3}`. Here the source-side boundary pair `({2}, {0, 1})` has size `3`,
whereas the minimum adjacent node-cut pair `({3}, {2})` has size `2`. -/
private def funnelDigraphFinFour : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)

private instance : DecidableRel funnelDigraphFinFour.Adj :=
  inferInstanceAs <| DecidableRel fun u v : Fin 4 ↦
    (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)

/-- Positive witness on `Fin 4` exercising `exists_isMinAdjacentNodeCut_via_maxFlow` and
`even_length_triplicatedHom_walk`: there exists a digraph `G` on `Fin 4` with `D = {0, 1}` and
`T = {3}` admitting a maximum `.source`–`.sink` flow `f` and minimum cut `S` whose extracted pair
`(triplicatedCutIn S, triplicatedCutOut S)` is a minimum adjacent node-cut pair of size `2`
(strictly smaller than `({2}, {0, 1})` of size `3`), and every `.source`–`.sink` walk has even
length. -/
theorem exists_fin_four_maxFlow_edgeNodeCut_witness :
    ∃ (G : Digraph (Fin 4))
      (f : Flow ((G.triplicatedCap {0, 1} {3} 5).map (Nat.cast : ℕ → ℤ))
        TriplicatedVertex.source TriplicatedVertex.sink)
      (S : Finset (TriplicatedVertex (Fin 4))),
      f.IsMaximum ∧
      f.val = 2 ∧
      (triplicatedCutIn S).card + (triplicatedCutOut S).card = 2 ∧
      G.IsMinAdjacentNodeCut {0, 1} {3} (triplicatedCutIn S) (triplicatedCutOut S) ∧
      (∀ p : ArrowWalk (G.TriplicatedHom {0, 1} {3})
        TriplicatedVertex.source TriplicatedVertex.sink, Even p.length) := by
  have hDT : Disjoint ({0, 1} : Finset (Fin 4)) {3} := by decide
  obtain ⟨f, S, hfMax, _, hfval, hMin⟩ :=
    funnelDigraphFinFour.exists_isMinAdjacentNodeCut_via_maxFlow hDT
  have hMin32 : funnelDigraphFinFour.IsMinAdjacentNodeCut {0, 1} {3} {3} {2} := by
    have hCut32 : funnelDigraphFinFour.IsAdjacentNodeCut {0, 1} {3} {3} {2} := by
      rw [funnelDigraphFinFour.isAdjacentNodeCut_iff_exists_isSeparatingBoundaryPair]
      refine ⟨{0, 1, 2}, ?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · intro v hv
        obtain ⟨hvW, u, huW, huv⟩ := mem_outBoundary_iff.1 hv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (by decide : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))) hvW
        · exact absurd (by decide : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))) hvW
        · simp
      · intro u hu
        obtain ⟨huW, v, hvW, huv⟩ := mem_inBoundary_iff.1 hu
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (by decide : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))) hvW
        · exact absurd (by decide : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))) hvW
        · simp
    refine ⟨hCut32, fun B' C' hB'C' ↦ ?_⟩
    have e02 : funnelDigraphFinFour.AdjHom 0 2 := ⟨Or.inl ⟨rfl, rfl⟩⟩
    have e23 : funnelDigraphFinFour.AdjHom 2 3 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    let p : ArrowWalk funnelDigraphFinFour.AdjHom 0 3 :=
      ((ArrowWalk.nil 0).cons e02).cons e23
    obtain ⟨_, _, haC', haB'⟩ := hB'C' 0 (by decide) 3 (by decide) p
    have hB'pos : 0 < B'.card := Finset.card_pos.2 ⟨_, haB'⟩
    have hC'pos : 0 < C'.card := Finset.card_pos.2 ⟨_, haC'⟩
    simp only [Finset.card_singleton]
    omega
  have hCardEq : (triplicatedCutIn S).card + (triplicatedCutOut S).card = 2 := by
    have h1 := hMin.2 {3} {2} hMin32.1
    have h2 := hMin32.2 (triplicatedCutIn S) (triplicatedCutOut S) hMin.1
    simp only [Finset.card_singleton] at h1 h2
    omega
  have hf2 : f.val = 2 := by
    simpa [hCardEq] using hfval
  exact ⟨funnelDigraphFinFour, f, S, hfMax, hf2, hCardEq, hMin,
    fun p ↦ even_length_triplicatedHom_walk p⟩

end Witnesses

end Digraph
