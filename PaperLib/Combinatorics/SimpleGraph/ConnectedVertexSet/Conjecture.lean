module

public import PaperLib.Combinatorics.SimpleGraph.ConnectedVertexSet.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Vince's Minimum-Degree-Three Connected Vertex Set Density Conjecture

This module formalizes Vince's open minimum-degree-three connected vertex set density conjecture
following the standard open-conjecture `Prop` predicate pattern under standard Lean axioms (never
`megatheorem` or `axiom`), together with its equivalent rational and integer formulations,
isomorphism invariance, universe-polymorphic finite-type equivalence, unconditional verifications
on complete graphs `K_n` and the utility graph `K_{3, 3}`, sharpness counterexamples for the
minimum-degree threshold (`B_{3, 3}`) and connectedness (`K_4 ⊔ K_4`), and asymptotic sharpness of
the constant `1 / 2`.

## Main declarations

- **Canonical open conjecture statements**:
  `PaperLib.SimpleGraph.MinimumDegreeThreeDensityFor`,
  `PaperLib.SimpleGraph.MinimumDegreeThreeDensityConjecture`, with `_def`, `_iff`,
  `degree`/`minDegree` equivalences, conditional instantiation lemmas
  (`PaperLib.SimpleGraph.MinimumDegreeThreeDensityConjecture.minimumDegreeThreeDensityFor`,
  `PaperLib.SimpleGraph.MinimumDegreeThreeDensityConjecture.le_connectedSetDensity`,
  `PaperLib.SimpleGraph.MinimumDegreeThreeDensityConjecture.le_connectedSetDensity_of_degree`),
  and the order lower bound
  `PaperLib.SimpleGraph.four_le_card_of_connected_of_three_le_ncard_neighborSet`.
- **Equivalent formulations & canonical indexing**:
  `PaperLib.SimpleGraph.one_half_le_connectedSetDensity_tfae`,
  `PaperLib.SimpleGraph.Iso.minimumDegreeThreeDensityFor_iff`,
  `PaperLib.SimpleGraph.minimumDegreeThreeDensityConjecture_iff_forall_fintype`,
  `PaperLib.SimpleGraph.minimumDegreeThreeDensityConjecture_iff_forall_fintype_degree`.
- **Positive families (`K_n` and `K_{3, 3}`)**:
  `PaperLib.SimpleGraph.minimumDegreeThreeDensityFor_top`,
  `PaperLib.SimpleGraph.three_le_ncard_neighborSet_top_of_four_le_card`,
  `PaperLib.SimpleGraph.connected_completeBipartiteGraph_fin_three`,
  `PaperLib.SimpleGraph.ncard_neighborSet_completeBipartiteGraph_fin_three`,
  `PaperLib.SimpleGraph.connectedSetCount_completeBipartiteGraph_fin_three`,
  `PaperLib.SimpleGraph.connectedSetSizeSum_completeBipartiteGraph_fin_three`,
  `PaperLib.SimpleGraph.averageConnectedSetSize_completeBipartiteGraph_fin_three`,
  `PaperLib.SimpleGraph.connectedSetDensity_completeBipartiteGraph_fin_three`,
  `PaperLib.SimpleGraph.one_half_lt_connectedSetDensity_completeBipartiteGraph_fin_three`,
  `PaperLib.SimpleGraph.minimumDegreeThreeDensityFor_completeBipartiteGraph_fin_three`.
- **Sharpness of minimum degree `3` (`B_{3, 3}`)**:
  `PaperLib.SimpleGraph.triangleBarbellGraph`,
  `PaperLib.SimpleGraph.connected_triangleBarbellGraph`,
  `PaperLib.SimpleGraph.two_le_ncard_neighborSet_triangleBarbellGraph`,
  `PaperLib.SimpleGraph.exists_ncard_neighborSet_triangleBarbellGraph_eq_two`,
  `PaperLib.SimpleGraph.connectedSetCount_triangleBarbellGraph`,
  `PaperLib.SimpleGraph.connectedSetSizeSum_triangleBarbellGraph`,
  `PaperLib.SimpleGraph.averageConnectedSetSize_triangleBarbellGraph`,
  `PaperLib.SimpleGraph.connectedSetDensity_triangleBarbellGraph`,
  `PaperLib.SimpleGraph.connectedSetDensity_triangleBarbellGraph_lt_one_half`.
- **Sharpness of connectedness (`K_4 ⊔ K_4`)**:
  `PaperLib.SimpleGraph.not_connected_sum_top_fin_four`,
  `PaperLib.SimpleGraph.ncard_neighborSet_sum_top_fin_four`,
  `PaperLib.SimpleGraph.connectedSetCount_sum_top_fin_four`,
  `PaperLib.SimpleGraph.connectedSetSizeSum_sum_top_fin_four`,
  `PaperLib.SimpleGraph.averageConnectedSetSize_sum_top_fin_four`,
  `PaperLib.SimpleGraph.connectedSetDensity_sum_top_fin_four`,
  `PaperLib.SimpleGraph.connectedSetDensity_sum_top_fin_four_lt_one_half`.
- **Asymptotic sharpness of `1 / 2`**:
  `PaperLib.SimpleGraph.tendsto_connectedSetDensity_top_fin`,
  `PaperLib.SimpleGraph.exists_connected_three_le_ncard_neighborSet_density_lt`.

## References

- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2025,
  DOI `10.1007/978-3-662-70107-2`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
- R. E. Jamison, *On the average number of nodes in a subtree of a tree*, J. Combin. Theory Ser. B
  35 (1983), 207–223, DOI `10.1016/0095-8956(83)90049-7`.
- J. Haslegrave, *Extremal results on average subtree density of series-reduced trees*, J. Combin.
  Theory Ser. B 107 (2014), 26–41, DOI `10.1016/j.jctb.2014.02.003`.
- A. Vince, *The average size of a connected vertex set of a graph—explicit formulas and open
  problems*, J. Graph Theory 97 (2021), 82–103 (online 2020).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Canonical Open Conjecture Statements -/

section ConjectureDefs

/-- Object-wise statement of Vince's minimum-degree-three connected vertex set density conjecture
for a finite simple graph `G`: if `G` is connected and every vertex has at least `3` neighbors,
then `D(G) ≥ 1 / 2`. -/
def MinimumDegreeThreeDensityFor {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected → (∀ v : V, 3 ≤ (G.neighborSet v).ncard) → (1 / 2 : ℝ) ≤ connectedSetDensity G

theorem minimumDegreeThreeDensityFor_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    MinimumDegreeThreeDensityFor G =
      (G.Connected → (∀ v : V, 3 ≤ (G.neighborSet v).ncard) →
        (1 / 2 : ℝ) ≤ connectedSetDensity G) := by rfl

@[grind =]
theorem minimumDegreeThreeDensityFor_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    MinimumDegreeThreeDensityFor G ↔
      (G.Connected → (∀ v : V, 3 ≤ (G.neighborSet v).ncard) →
        (1 / 2 : ℝ) ≤ connectedSetDensity G) := by rfl

/-- Characterization of `PaperLib.SimpleGraph.MinimumDegreeThreeDensityFor` using
`SimpleGraph.degree`. -/
theorem minimumDegreeThreeDensityFor_iff_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    MinimumDegreeThreeDensityFor G ↔
      (G.Connected → (∀ v : V, 3 ≤ G.degree v) → (1 / 2 : ℝ) ≤ connectedSetDensity G) := by
  simp only [minimumDegreeThreeDensityFor_iff, ncard_neighborSet]

/-- Characterization of `PaperLib.SimpleGraph.MinimumDegreeThreeDensityFor` using
`SimpleGraph.minDegree`. -/
theorem minimumDegreeThreeDensityFor_iff_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    MinimumDegreeThreeDensityFor G ↔
      (G.Connected → 3 ≤ G.minDegree → (1 / 2 : ℝ) ≤ connectedSetDensity G) := by
  rw [minimumDegreeThreeDensityFor_iff_degree]
  refine forall_congr' fun hconn ↦ ?_
  have : Nonempty V := hconn.nonempty
  refine imp_congr_left ?_
  exact ⟨fun h ↦ G.le_minDegree_of_forall_le_degree 3 h,
    fun h v ↦ h.trans (G.minDegree_le_degree v)⟩

/-- **Vince's Minimum-Degree-Three Density Conjecture (2020)**: every finite connected simple graph
on `Fin n` in which every vertex has degree at least `3` has connected vertex set density at least
`1 / 2`. See `PaperLib.SimpleGraph.minimumDegreeThreeDensityConjecture_iff_forall_fintype` for
equivalence with arbitrary `Fintype` vertex types in any universe. -/
def MinimumDegreeThreeDensityConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), MinimumDegreeThreeDensityFor G

theorem minimumDegreeThreeDensityConjecture_def :
    MinimumDegreeThreeDensityConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), MinimumDegreeThreeDensityFor G := by rfl

@[grind =]
theorem minimumDegreeThreeDensityConjecture_iff :
    MinimumDegreeThreeDensityConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), MinimumDegreeThreeDensityFor G := by rfl

private lemma ncard_neighborSet_iso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (φ : G ≃g G') (v : V) :
    (G'.neighborSet (φ v)).ncard = (G.neighborSet v).ncard := by
  have himg : φ '' G.neighborSet v = G'.neighborSet (φ v) := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩; exact φ.map_adj_iff.mpr hu
    · intro hw
      refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
      exact φ.map_adj_iff.mp (by simpa [φ.apply_symm_apply] using hw)
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

/-- `PaperLib.SimpleGraph.MinimumDegreeThreeDensityFor` is invariant under graph isomorphism. -/
theorem Iso.minimumDegreeThreeDensityFor_iff {V V' : Type*} [Fintype V] [Fintype V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : G ≃g G') :
    MinimumDegreeThreeDensityFor G' ↔ MinimumDegreeThreeDensityFor G := by
  have hdeg : (∀ w : V', 3 ≤ (G'.neighborSet w).ncard) ↔ ∀ v : V, 3 ≤ (G.neighborSet v).ncard := by
    refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
    · rw [← ncard_neighborSet_iso φ v]; exact h (φ v)
    · rw [← φ.apply_symm_apply w, ncard_neighborSet_iso φ (φ.symm w)]; exact h (φ.symm w)
  simp only [PaperLib.SimpleGraph.minimumDegreeThreeDensityFor_iff, φ.connected_iff, hdeg,
    Iso.connectedSetDensity_eq φ]

/-- Universe-polymorphic characterization of
`PaperLib.SimpleGraph.MinimumDegreeThreeDensityConjecture` over arbitrary `Fintype` vertex
types. -/
theorem minimumDegreeThreeDensityConjecture_iff_forall_fintype.{u} :
    MinimumDegreeThreeDensityConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.Connected → (∀ v : V, 3 ≤ (G.neighborSet v).ncard) →
          (1 / 2 : ℝ) ≤ connectedSetDensity G := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := _root_.SimpleGraph.Iso.comap e.symm G
    exact minimumDegreeThreeDensityFor_iff.mp
      ((Iso.minimumDegreeThreeDensityFor_iff iso).mpr (h (Fintype.card V) (G.comap e.symm)))
  · let iso : G.comap Equiv.ulift.{u} ≃g G := _root_.SimpleGraph.Iso.comap Equiv.ulift.{u} G
    exact (Iso.minimumDegreeThreeDensityFor_iff iso).mpr
      (minimumDegreeThreeDensityFor_iff.mpr (h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u})))

/-- Universe-polymorphic characterization of
`PaperLib.SimpleGraph.MinimumDegreeThreeDensityConjecture` using `SimpleGraph.degree` over
arbitrary `Fintype` vertex types with decidable adjacency. -/
theorem minimumDegreeThreeDensityConjecture_iff_forall_fintype_degree.{u} :
    MinimumDegreeThreeDensityConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → (∀ v : V, 3 ≤ G.degree v) → (1 / 2 : ℝ) ≤ connectedSetDensity G := by
  rw [minimumDegreeThreeDensityConjecture_iff_forall_fintype.{u}]
  refine ⟨fun h V _ G _ hconn hdeg ↦
      h V G hconn (fun v ↦ by simpa [ncard_neighborSet] using hdeg v),
    fun h V _ G hconn hdeg ↦ ?_⟩
  classical
  exact h V G hconn (fun v ↦ by simpa [ncard_neighborSet] using hdeg v)

/-- Conditional instantiation of `PaperLib.SimpleGraph.MinimumDegreeThreeDensityConjecture` to any
finite simple graph `G`. -/
theorem MinimumDegreeThreeDensityConjecture.minimumDegreeThreeDensityFor {V : Type*} [Fintype V]
    (h : MinimumDegreeThreeDensityConjecture) (G : SimpleGraph V) :
    MinimumDegreeThreeDensityFor G :=
  minimumDegreeThreeDensityFor_iff.mpr
    (minimumDegreeThreeDensityConjecture_iff_forall_fintype.mp h V G)

/-- Conditional density lower bound `1 / 2 ≤ D(G)` for any finite connected graph with at least `3`
neighbors at every vertex. -/
theorem MinimumDegreeThreeDensityConjecture.le_connectedSetDensity {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : MinimumDegreeThreeDensityConjecture) (hconn : G.Connected)
    (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard) :
    (1 / 2 : ℝ) ≤ connectedSetDensity G :=
  minimumDegreeThreeDensityFor_iff.mp (h.minimumDegreeThreeDensityFor G) hconn hdeg

/-- Conditional density lower bound `1 / 2 ≤ D(G)` stated using `SimpleGraph.degree`. -/
theorem MinimumDegreeThreeDensityConjecture.le_connectedSetDensity_of_degree {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : MinimumDegreeThreeDensityConjecture) (hconn : G.Connected)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    (1 / 2 : ℝ) ≤ connectedSetDensity G :=
  h.le_connectedSetDensity hconn fun v ↦ by simpa [ncard_neighborSet] using hdeg v

/-- Any finite connected simple graph in which every vertex has at least `3` neighbors has at least
`4` vertices. -/
theorem four_le_card_of_connected_of_three_le_ncard_neighborSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard) :
    4 ≤ Fintype.card V := by
  classical
  obtain ⟨v⟩ := hconn.nonempty
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  have hv : 3 ≤ G.degree v := by simpa [ncard_neighborSet] using hdeg v
  omega

end ConjectureDefs

/-! ### 2. Equivalent Rational and Integer Formulations -/

section Equivalences

/-- For any nonempty finite simple graph `G`, the density inequality `1 / 2 ≤ D(G)` is equivalent to
the average-size inequality `|V| / 2 ≤ A(G)`. -/
theorem one_half_le_connectedSetDensity_iff_averageConnectedSetSize {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} :
    (1 / 2 : ℝ) ≤ connectedSetDensity G ↔
      (Fintype.card V : ℝ) / 2 ≤ averageConnectedSetSize G := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [connectedSetDensity_def, le_div_iff₀ hcard]
  ring_nf

/-- For any nonempty finite simple graph `G`, the average-size inequality `|V| / 2 ≤ A(G)` is
equivalent to the integer inequality `|V| * N(G) ≤ 2 * S(G)`. -/
theorem card_div_two_le_averageConnectedSetSize_iff_nat {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} :
    (Fintype.card V : ℝ) / 2 ≤ averageConnectedSetSize G ↔
      Fintype.card V * connectedSetCount G ≤ 2 * connectedSetSizeSum G := by
  rw [le_averageConnectedSetSize_iff]
  constructor
  · intro h
    have hmul : ((Fintype.card V * connectedSetCount G : ℕ) : ℝ) ≤
        ((2 * connectedSetSizeSum G : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hmul
  · intro h
    have hmul : ((Fintype.card V * connectedSetCount G : ℕ) : ℝ) ≤
        ((2 * connectedSetSizeSum G : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hmul
    linarith

/-- For any nonempty finite simple graph `G`, the three inequalities `1 / 2 ≤ D(G)`,
`|V| / 2 ≤ A(G)`, and `|V| * N(G) ≤ 2 * S(G)` are pairwise equivalent. -/
theorem one_half_le_connectedSetDensity_tfae {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    List.TFAE
      [ (1 / 2 : ℝ) ≤ connectedSetDensity G,
        (Fintype.card V : ℝ) / 2 ≤ averageConnectedSetSize G,
        Fintype.card V * connectedSetCount G ≤ 2 * connectedSetSizeSum G ] := by
  tfae_have 1 ↔ 2 := one_half_le_connectedSetDensity_iff_averageConnectedSetSize
  tfae_have 2 ↔ 3 := card_div_two_le_averageConnectedSetSize_iff_nat
  tfae_finish

end Equivalences

/-! ### 3. Positive Families: Complete Graphs `K_n` and Utility Graph `K_{3, 3}` -/

section PositiveFamilies

/-- Every finite complete graph `⊤ : SimpleGraph V` satisfies Vince's minimum-degree-three density
predicate unconditionally. -/
theorem minimumDegreeThreeDensityFor_top {V : Type*} [Fintype V] :
    MinimumDegreeThreeDensityFor (⊤ : SimpleGraph V) := by
  rw [minimumDegreeThreeDensityFor_iff]
  intro hconn _
  have : Nonempty V := hconn.nonempty
  exact (one_half_lt_connectedSetDensity_top (V := V)).le

/-- In the complete graph on at least `4` vertices, every vertex has at least `3` neighbors. -/
theorem three_le_ncard_neighborSet_top_of_four_le_card {V : Type*} [Fintype V]
    (hcard : 4 ≤ Fintype.card V) (v : V) :
    3 ≤ ((⊤ : SimpleGraph V).neighborSet v).ncard := by
  classical
  rw [ncard_neighborSet, (IsRegularOfDegree.top (V := V)).degree_eq]
  omega

/-- Every complete graph `⊤ : SimpleGraph (Fin n)` with `4 ≤ n` satisfies both hypotheses of
Vince's conjecture together with the strict density bound `1 / 2 < D(K_n)`. -/
theorem top_fin_satisfies_hypotheses_and_strict_density {n : ℕ} (hn : 4 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).Connected ∧
      (∀ v : Fin n, 3 ≤ ((⊤ : SimpleGraph (Fin n)).neighborSet v).ncard) ∧
      (1 / 2 : ℝ) < connectedSetDensity (⊤ : SimpleGraph (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨connected_top,
    three_le_ncard_neighborSet_top_of_four_le_card (by simpa using hn),
    one_half_lt_connectedSetDensity_top⟩

/-! #### Utility Graph `K_{3, 3}` (`completeBipartiteGraph (Fin 3) (Fin 3)`) -/

/-- The utility graph `K_{3, 3}` is connected. -/
theorem connected_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl 0, fun v ↦ ?_⟩
  cases v with
  | inl x =>
      have h1 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 0) :=
        Or.inl ⟨rfl, rfl⟩
      have h2 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr 0) (Sum.inl x) :=
        Or.inr ⟨rfl, rfl⟩
      exact h1.reachable.trans h2.reachable
  | inr y =>
      exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)

/-- Every vertex of `K_{3, 3}` has exactly `3` neighbors. -/
theorem ncard_neighborSet_completeBipartiteGraph_fin_three (v : Fin 3 ⊕ Fin 3) :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet v).ncard = 3 := by
  cases v with
  | inl x =>
      have hset : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (Sum.inl x) =
          Set.range (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3) := by
        ext (a | b) <;> simp
      rw [hset, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  | inr y =>
      have hset : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (Sum.inr y) =
          Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) := by
        ext (a | b) <;> simp
      rw [hset, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

private def bichromaticFinset (p : Finset (Fin 3) × Finset (Fin 3)) :
    Finset (Fin 3 ⊕ Fin 3) :=
  p.1.map .inl ∪ p.2.map .inr

private lemma card_bichromaticFinset (p : Finset (Fin 3) × Finset (Fin 3)) :
    (bichromaticFinset p).card = p.1.card + p.2.card := by
  have hdisj : Disjoint (p.1.map .inl) (p.2.map .inr) := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hz1
    simp at hz2
  rw [bichromaticFinset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma bichromaticFinset_injective : Function.Injective bichromaticFinset := by
  intro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h
  have hA : A₁ = A₂ := by
    ext x
    have hx := Finset.ext_iff.mp h (Sum.inl x)
    simpa [bichromaticFinset] using hx
  have hB : B₁ = B₂ := by
    ext y
    have hy := Finset.ext_iff.mp h (Sum.inr y)
    simpa [bichromaticFinset] using hy
  exact Prod.ext hA hB

private def nonemptyFin3Subsets : Finset (Finset (Fin 3)) :=
  (Finset.univ : Finset (Finset (Fin 3))).erase ∅

private def k33BichromaticSets : Finset (Finset (Fin 3 ⊕ Fin 3)) :=
  (nonemptyFin3Subsets ×ˢ nonemptyFin3Subsets).map
    ⟨bichromaticFinset, bichromaticFinset_injective⟩

private def k33SingletonSets : Finset (Finset (Fin 3 ⊕ Fin 3)) :=
  (Finset.univ : Finset (Fin 3 ⊕ Fin 3)).map
    ⟨fun v ↦ ({v} : Finset (Fin 3 ⊕ Fin 3)), Finset.singleton_injective⟩

private lemma mem_connectedSets_k33_of_bichromatic {A B : Finset (Fin 3)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    bichromaticFinset (A, B) ∈ connectedSets (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  rw [mem_connectedSets, connected_iff_exists_forall_reachable]
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have ha₀' : Sum.inl a₀ ∈ (bichromaticFinset (A, B) : Set (Fin 3 ⊕ Fin 3)) := by
    simp [bichromaticFinset, ha₀]
  have hb₀' : Sum.inr b₀ ∈ (bichromaticFinset (A, B) : Set (Fin 3 ⊕ Fin 3)) := by
    simp [bichromaticFinset, hb₀]
  refine ⟨⟨Sum.inl a₀, ha₀'⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  cases z with
  | inl a =>
      have h1 : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce
          (bichromaticFinset (A, B) : Set (Fin 3 ⊕ Fin 3))).Adj
            ⟨Sum.inl a₀, ha₀'⟩ ⟨Sum.inr b₀, hb₀'⟩ := Or.inl ⟨rfl, rfl⟩
      have h2 : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce
          (bichromaticFinset (A, B) : Set (Fin 3 ⊕ Fin 3))).Adj
            ⟨Sum.inr b₀, hb₀'⟩ ⟨Sum.inl a, hz⟩ := Or.inr ⟨rfl, rfl⟩
      exact h1.reachable.trans h2.reachable
  | inr b =>
      exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)

private lemma connectedSets_k33_disjUnion :
    ∃ hdisj : Disjoint k33BichromaticSets k33SingletonSets,
      connectedSets (completeBipartiteGraph (Fin 3) (Fin 3)) =
        k33BichromaticSets.disjUnion k33SingletonSets hdisj := by
  refine ⟨Finset.disjoint_left.mpr fun U hbi hsing ↦ ?_, Finset.ext fun U ↦ ?_⟩
  · obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_map.mp hbi
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
    have hAne : A.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1
    have hBne : B.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hB).1
    obtain ⟨v, -, hv⟩ := Finset.mem_map.mp hsing
    have hcard : (bichromaticFinset (A, B)).card = 1 := by
      dsimp at hv; rw [← hv, Finset.card_singleton]
    rw [card_bichromaticFinset] at hcard
    dsimp only at hcard
    have h1 := hAne.card_pos
    have h2 := hBne.card_pos
    omega
  · rw [Finset.mem_disjUnion]
    refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
    · let A : Finset (Fin 3) := Finset.univ.filter (fun x ↦ Sum.inl x ∈ U)
      let B : Finset (Fin 3) := Finset.univ.filter (fun y ↦ Sum.inr y ∈ U)
      have hUeq : bichromaticFinset (A, B) = U := by
        ext (x | y) <;> simp [bichromaticFinset, A, B]
      by_cases hA : A.Nonempty
      · by_cases hB : B.Nonempty
        · refine Or.inl (Finset.mem_map.mpr ⟨(A, B), ?_, hUeq⟩)
          exact Finset.mem_product.mpr
            ⟨Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hA, Finset.mem_univ _⟩,
             Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hB, Finset.mem_univ _⟩⟩
        · have hBempty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
          have hbot :
              (completeBipartiteGraph (Fin 3) (Fin 3)).induce (U : Set (Fin 3 ⊕ Fin 3)) = ⊥ := by
            ext ⟨u, hu⟩ ⟨v, hv⟩
            have hu' : ∀ y, u ≠ Sum.inr y := fun y hy ↦ by
              have : y ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy ▸ hu⟩
              rw [hBempty] at this; exact Finset.notMem_empty _ this
            have hv' : ∀ y, v ≠ Sum.inr y := fun y hy ↦ by
              have : y ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy ▸ hv⟩
              rw [hBempty] at this; exact Finset.notMem_empty _ this
            cases u with
            | inr y => exact (hu' y rfl).elim
            | inl x =>
              cases v with
              | inr y => exact (hv' y rfl).elim
              | inl x' => simp
          have hUbot : U ∈ connectedSets (⊥ : SimpleGraph (Fin 3 ⊕ Fin 3)) := by
            rw [mem_connectedSets, induce_bot, ← hbot]; exact mem_connectedSets.mp hU
          obtain ⟨v, rfl⟩ := mem_connectedSets_bot_iff.mp hUbot
          exact Or.inr (Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      · have hAempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        have hbot :
            (completeBipartiteGraph (Fin 3) (Fin 3)).induce (U : Set (Fin 3 ⊕ Fin 3)) = ⊥ := by
          ext ⟨u, hu⟩ ⟨v, hv⟩
          have hu' : ∀ x, u ≠ Sum.inl x := fun x hx ↦ by
            have : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ hu⟩
            rw [hAempty] at this; exact Finset.notMem_empty _ this
          have hv' : ∀ x, v ≠ Sum.inl x := fun x hx ↦ by
            have : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ hv⟩
            rw [hAempty] at this; exact Finset.notMem_empty _ this
          cases u with
          | inl x => exact (hu' x rfl).elim
          | inr y =>
            cases v with
            | inl x => exact (hv' x rfl).elim
            | inr y' => simp
        have hUbot : U ∈ connectedSets (⊥ : SimpleGraph (Fin 3 ⊕ Fin 3)) := by
          rw [mem_connectedSets, induce_bot, ← hbot]; exact mem_connectedSets.mp hU
        obtain ⟨v, rfl⟩ := mem_connectedSets_bot_iff.mp hUbot
        exact Or.inr (Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩)
    · rcases hU with hbi | hsing
      · obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_map.mp hbi
        obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
        exact mem_connectedSets_k33_of_bichromatic
          (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1)
          (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hB).1)
      · obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hsing
        exact singleton_mem_connectedSets _ v

private lemma card_nonemptyFin3Subsets : nonemptyFin3Subsets.card = 7 := by
  rw [nonemptyFin3Subsets, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]
  norm_num

private lemma sum_card_nonemptyFin3Subsets :
    ∑ A ∈ nonemptyFin3Subsets, A.card = 12 := by
  have heq : nonemptyFin3Subsets = connectedSets (⊤ : SimpleGraph (Fin 3)) := by
    ext U; rw [nonemptyFin3Subsets, Finset.mem_erase, mem_connectedSets_top_iff,
      Finset.nonempty_iff_ne_empty]; simp
  rw [heq, ← connectedSetSizeSum_def, connectedSetSizeSum_top, Fintype.card_fin]
  norm_num

/-- The utility graph `K_{3, 3}` has `N(K_{3, 3}) = 55` connected vertex sets. -/
theorem connectedSetCount_completeBipartiteGraph_fin_three :
    connectedSetCount (completeBipartiteGraph (Fin 3) (Fin 3)) = 55 := by
  obtain ⟨hdisj, heq⟩ := connectedSets_k33_disjUnion
  rw [connectedSetCount_def, heq, Finset.card_disjUnion, k33BichromaticSets, k33SingletonSets,
    Finset.card_map, Finset.card_map, Finset.card_product, card_nonemptyFin3Subsets,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin]

/-- The utility graph `K_{3, 3}` has total connected vertex set size `S(K_{3, 3}) = 174`. -/
theorem connectedSetSizeSum_completeBipartiteGraph_fin_three :
    connectedSetSizeSum (completeBipartiteGraph (Fin 3) (Fin 3)) = 174 := by
  obtain ⟨hdisj, heq⟩ := connectedSets_k33_disjUnion
  rw [connectedSetSizeSum_def, heq, Finset.sum_disjUnion, k33BichromaticSets, k33SingletonSets,
    Finset.sum_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, card_bichromaticFinset, Finset.card_singleton,
    Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [Finset.sum_product]
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_nonemptyFin3Subsets,
    ← Finset.mul_sum, sum_card_nonemptyFin3Subsets]
  norm_num

/-- The utility graph `K_{3, 3}` has average connected vertex set size `A(K_{3, 3}) = 174 / 55`. -/
theorem averageConnectedSetSize_completeBipartiteGraph_fin_three :
    averageConnectedSetSize (completeBipartiteGraph (Fin 3) (Fin 3)) = 174 / 55 := by
  rw [averageConnectedSetSize_def, connectedSetSizeSum_completeBipartiteGraph_fin_three,
    connectedSetCount_completeBipartiteGraph_fin_three]
  norm_num

/-- The utility graph `K_{3, 3}` has connected vertex set density `D(K_{3, 3}) = 29 / 55`. -/
theorem connectedSetDensity_completeBipartiteGraph_fin_three :
    connectedSetDensity (completeBipartiteGraph (Fin 3) (Fin 3)) = 29 / 55 := by
  rw [connectedSetDensity_def, averageConnectedSetSize_completeBipartiteGraph_fin_three,
    Fintype.card_sum, Fintype.card_fin]
  norm_num

/-- The utility graph `K_{3, 3}` satisfies the strict density bound `1 / 2 < D(K_{3, 3})`. -/
theorem one_half_lt_connectedSetDensity_completeBipartiteGraph_fin_three :
    (1 / 2 : ℝ) < connectedSetDensity (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  rw [connectedSetDensity_completeBipartiteGraph_fin_three]; norm_num

/-- The utility graph `K_{3, 3}` satisfies `PaperLib.SimpleGraph.MinimumDegreeThreeDensityFor`. -/
theorem minimumDegreeThreeDensityFor_completeBipartiteGraph_fin_three :
    MinimumDegreeThreeDensityFor (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  minimumDegreeThreeDensityFor_iff.mpr fun _ _ ↦
    one_half_lt_connectedSetDensity_completeBipartiteGraph_fin_three.le

end PositiveFamilies

/-! ### 4. Sharpness of Minimum Degree `3`: Triangle-Barbell Graph `B_{3, 3}` -/

section TriangleBarbell

/-- The `6`-vertex triangle-barbell graph `B_{3, 3}` on `Fin 6`, formed by two disjoint triangles
`{0, 1, 2}` and `{3, 4, 5}` joined by the single bridge edge `2–3`. -/
def triangleBarbellGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =]
theorem triangleBarbellGraph_adj (u v : Fin 6) :
    triangleBarbellGraph.Adj u v ↔
      u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) := by rfl

instance : DecidableRel triangleBarbellGraph.Adj := fun u v ↦ by
  rw [triangleBarbellGraph_adj]; infer_instance

/-- The triangle-barbell graph `B_{3, 3}` is connected. -/
theorem connected_triangleBarbellGraph : triangleBarbellGraph.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨2, fun v ↦ ?_⟩
  have h23 : triangleBarbellGraph.Adj 2 3 := by decide
  fin_cases v
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Reachable.rfl
  · exact h23.reachable
  · exact h23.reachable.trans (Adj.reachable (by decide))
  · exact h23.reachable.trans (Adj.reachable (by decide))

/-- Every vertex of `B_{3, 3}` has at least `2` neighbors. -/
theorem two_le_ncard_neighborSet_triangleBarbellGraph (v : Fin 6) :
    2 ≤ (triangleBarbellGraph.neighborSet v).ncard := by
  rw [ncard_neighborSet]
  fin_cases v <;> decide

/-- The triangle-barbell graph `B_{3, 3}` has a vertex (for instance `0`) of degree `2`. -/
theorem exists_ncard_neighborSet_triangleBarbellGraph_eq_two :
    ∃ v : Fin 6, (triangleBarbellGraph.neighborSet v).ncard = 2 :=
  ⟨0, by rw [ncard_neighborSet]; decide⟩

private def barbellLeftTriangle : Finset (Fin 6) := {0, 1, 2}

private def barbellRightTriangle : Finset (Fin 6) := {3, 4, 5}

private def barbellOuterVertices : Finset (Fin 6) := {0, 1, 4, 5}

private def barbellLeftSets : Finset (Finset (Fin 6)) :=
  barbellLeftTriangle.powerset.erase ∅

private def barbellRightSets : Finset (Finset (Fin 6)) :=
  barbellRightTriangle.powerset.erase ∅

private def barbellBridgeSets : Finset (Finset (Fin 6)) :=
  barbellOuterVertices.powerset.image (fun W ↦ insert 2 (insert 3 W))

private lemma barbellLeft_mem_connectedSets {U : Finset (Fin 6)} (hU : U ∈ barbellLeftSets) :
    U ∈ connectedSets triangleBarbellGraph := by
  obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hU
  have hsub' := Finset.mem_powerset.mp hsub
  obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  rw [mem_connectedSets, connected_iff_exists_forall_reachable]
  refine ⟨⟨u₀, hu₀⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  by_cases huv : u₀ = v
  · subst huv; exact Reachable.rfl
  · have hu0_lt : u₀.val < 3 := by
      have := hsub' hu₀; fin_cases u₀ <;> simp [barbellLeftTriangle] at this ⊢
    have hv_lt : v.val < 3 := by
      have := hsub' hv; fin_cases v <;> simp [barbellLeftTriangle] at this ⊢
    exact Adj.reachable ⟨huv, Or.inl ⟨hu0_lt, hv_lt⟩⟩

private lemma barbellRight_mem_connectedSets {U : Finset (Fin 6)} (hU : U ∈ barbellRightSets) :
    U ∈ connectedSets triangleBarbellGraph := by
  obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hU
  have hsub' := Finset.mem_powerset.mp hsub
  obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  rw [mem_connectedSets, connected_iff_exists_forall_reachable]
  refine ⟨⟨u₀, hu₀⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  by_cases huv : u₀ = v
  · subst huv; exact Reachable.rfl
  · have hu0_ge : 3 ≤ u₀.val := by
      have := hsub' hu₀; fin_cases u₀ <;> simp [barbellRightTriangle] at this ⊢
    have hv_ge : 3 ≤ v.val := by
      have := hsub' hv; fin_cases v <;> simp [barbellRightTriangle] at this ⊢
    exact Adj.reachable ⟨huv, Or.inr (Or.inl ⟨hu0_ge, hv_ge⟩)⟩

private lemma barbellBridge_mem_connectedSets {U : Finset (Fin 6)} (hU : U ∈ barbellBridgeSets) :
    U ∈ connectedSets triangleBarbellGraph := by
  obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hU
  have h2 : (2 : Fin 6) ∈ ((insert (2 : Fin 6) (insert 3 W) : Finset (Fin 6)) : Set (Fin 6)) :=
    Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  have h3 : (3 : Fin 6) ∈ ((insert (2 : Fin 6) (insert 3 W) : Finset (Fin 6)) : Set (Fin 6)) :=
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  rw [mem_connectedSets, connected_iff_exists_forall_reachable]
  refine ⟨⟨2, h2⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  have h23 : (triangleBarbellGraph.induce
      ((insert (2 : Fin 6) (insert 3 W) : Finset (Fin 6)) : Set (Fin 6))).Adj ⟨2, h2⟩ ⟨3, h3⟩ := by
    change triangleBarbellGraph.Adj 2 3; decide
  fin_cases v
  · exact Adj.reachable (by change triangleBarbellGraph.Adj 2 0; decide)
  · exact Adj.reachable (by change triangleBarbellGraph.Adj 2 1; decide)
  · exact Reachable.rfl
  · exact h23.reachable
  · exact h23.reachable.trans (Adj.reachable (by change triangleBarbellGraph.Adj 3 4; decide))
  · exact h23.reachable.trans (Adj.reachable (by change triangleBarbellGraph.Adj 3 5; decide))

private lemma walk_cross_barbell {u v : Fin 6}
    (w : triangleBarbellGraph.Walk u v) (hu : u.val < 3) (hv : 3 ≤ v.val) :
    (2 : Fin 6) ∈ w.support ∧ (3 : Fin 6) ∈ w.support := by
  induction w with
  | nil => omega
  | @cons a b c hadj w' ih =>
      by_cases hb : b.val < 3
      · obtain ⟨h2, h3⟩ := ih hb hv
        exact ⟨List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3⟩
      · have hb3 : 3 ≤ b.val := by omega
        have hab : a = 2 ∧ b = 3 := by
          rcases (triangleBarbellGraph_adj a b).mp hadj with ⟨_, h⟩
          rcases h with ⟨_, hlt⟩ | ⟨hge, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · omega
          · exact ⟨rfl, rfl⟩
          · exact absurd hu (by decide)
        rcases hab with ⟨rfl, rfl⟩
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ w'.start_mem_support⟩

private lemma connectedSets_triangleBarbellGraph_eq :
    connectedSets triangleBarbellGraph =
      (barbellLeftSets ∪ barbellRightSets) ∪ barbellBridgeSets := by
  ext U
  simp only [Finset.mem_union]
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · by_cases hL : ∃ x ∈ U, x.val < 3
    · by_cases hR : ∃ y ∈ U, 3 ≤ y.val
      · obtain ⟨x, hx, hxlt⟩ := hL
        obtain ⟨y, hy, hyge⟩ := hR
        obtain ⟨w⟩ := (mem_connectedSets.mp hU) ⟨x, hx⟩ ⟨y, hy⟩
        have hcross := walk_cross_barbell (w.map (Embedding.induce _).toHom) hxlt hyge
        have h2U : (2 : Fin 6) ∈ U := by
          rw [Walk.support_map] at hcross
          obtain ⟨u, -, hu2⟩ := List.mem_map.mp hcross.1
          exact hu2 ▸ u.2
        have h3U : (3 : Fin 6) ∈ U := by
          rw [Walk.support_map] at hcross
          obtain ⟨u, -, hu3⟩ := List.mem_map.mp hcross.2
          exact hu3 ▸ u.2
        refine Or.inr (Finset.mem_image.mpr ⟨U ∩ barbellOuterVertices,
          Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩)
        ext v
        fin_cases v <;> simp [barbellOuterVertices, h2U, h3U]
      · refine Or.inl (Or.inl (Finset.mem_erase.mpr
          ⟨Finset.nonempty_iff_ne_empty.mp (nonempty_of_mem_connectedSets hU),
            Finset.mem_powerset.mpr fun v hv ↦ ?_⟩))
        have hvlt : v.val < 3 := by
          by_contra hge
          exact hR ⟨v, hv, by omega⟩
        fin_cases v <;> simp [barbellLeftTriangle] at hvlt ⊢
    · refine Or.inl (Or.inr (Finset.mem_erase.mpr
        ⟨Finset.nonempty_iff_ne_empty.mp (nonempty_of_mem_connectedSets hU),
          Finset.mem_powerset.mpr fun v hv ↦ ?_⟩))
      have hvge : 3 ≤ v.val := by
        by_contra hlt
        exact hL ⟨v, hv, by omega⟩
      fin_cases v <;> simp [barbellRightTriangle] at hvge ⊢
  · rcases hU with (hL | hR) | hB
    · exact barbellLeft_mem_connectedSets hL
    · exact barbellRight_mem_connectedSets hR
    · exact barbellBridge_mem_connectedSets hB

/-- The triangle-barbell graph `B_{3, 3}` has `N(B_{3, 3}) = 30` connected vertex sets. -/
theorem connectedSetCount_triangleBarbellGraph :
    connectedSetCount triangleBarbellGraph = 30 := by
  rw [connectedSetCount_def, connectedSets_triangleBarbellGraph_eq]
  decide

/-- The triangle-barbell graph `B_{3, 3}` has total connected vertex set size
`S(B_{3, 3}) = 88`. -/
theorem connectedSetSizeSum_triangleBarbellGraph :
    connectedSetSizeSum triangleBarbellGraph = 88 := by
  rw [connectedSetSizeSum_def, connectedSets_triangleBarbellGraph_eq]
  decide

/-- The triangle-barbell graph `B_{3, 3}` has average connected vertex set size
`A(B_{3, 3}) = 44 / 15`. -/
theorem averageConnectedSetSize_triangleBarbellGraph :
    averageConnectedSetSize triangleBarbellGraph = 44 / 15 := by
  rw [averageConnectedSetSize_def, connectedSetSizeSum_triangleBarbellGraph,
    connectedSetCount_triangleBarbellGraph]
  norm_num

/-- The triangle-barbell graph `B_{3, 3}` has connected vertex set density
`D(B_{3, 3}) = 22 / 45`. -/
theorem connectedSetDensity_triangleBarbellGraph :
    connectedSetDensity triangleBarbellGraph = 22 / 45 := by
  rw [connectedSetDensity_def, averageConnectedSetSize_triangleBarbellGraph, Fintype.card_fin]
  norm_num

/-- The triangle-barbell graph `B_{3, 3}` has connected vertex set density strictly less than
`1 / 2`, showing the sharpness of the minimum-degree threshold `3`. -/
theorem connectedSetDensity_triangleBarbellGraph_lt_one_half :
    connectedSetDensity triangleBarbellGraph < (1 / 2 : ℝ) := by
  rw [connectedSetDensity_triangleBarbellGraph]; norm_num

end TriangleBarbell

/-! ### 5. Sharpness of Connectedness: Disjoint Union `K_4 ⊔ K_4` -/

section DisjointUnionSharpness

/-- The disjoint union `K_4 ⊔ K_4` is not connected. -/
theorem not_connected_sum_top_fin_four :
    ¬ ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))).Connected := by
  intro hconn
  exact not_reachable_sum_inl_inr (0 : Fin 4) (0 : Fin 4) (hconn (Sum.inl 0) (Sum.inr 0))

/-- Every vertex of `K_4 ⊔ K_4` has exactly `3` neighbors. -/
theorem ncard_neighborSet_sum_top_fin_four (v : Fin 4 ⊕ Fin 4) :
    (((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))).neighborSet v).ncard = 3 := by
  cases v with
  | inl x =>
      have hset : ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))).neighborSet
          (Sum.inl x) = Sum.inl '' (⊤ : SimpleGraph (Fin 4)).neighborSet x := by
        ext (a | b) <;> simp [ne_comm]
      rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, ncard_neighborSet,
        (IsRegularOfDegree.top (V := Fin 4)).degree_eq, Fintype.card_fin]
  | inr y =>
      have hset : ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))).neighborSet
          (Sum.inr y) = Sum.inr '' (⊤ : SimpleGraph (Fin 4)).neighborSet y := by
        ext (a | b) <;> simp [ne_comm]
      rw [hset, Set.ncard_image_of_injective _ Sum.inr_injective, ncard_neighborSet,
        (IsRegularOfDegree.top (V := Fin 4)).degree_eq, Fintype.card_fin]

/-- The disjoint union `K_4 ⊔ K_4` has `N(K_4 ⊔ K_4) = 30` connected vertex sets. -/
theorem connectedSetCount_sum_top_fin_four :
    connectedSetCount ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))) = 30 := by
  rw [connectedSetCount_sum, connectedSetCount_top, Fintype.card_fin]; norm_num

/-- The disjoint union `K_4 ⊔ K_4` has total connected vertex set size `S(K_4 ⊔ K_4) = 64`. -/
theorem connectedSetSizeSum_sum_top_fin_four :
    connectedSetSizeSum ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))) = 64 := by
  rw [connectedSetSizeSum_sum, connectedSetSizeSum_top, Fintype.card_fin]; norm_num

/-- The disjoint union `K_4 ⊔ K_4` has average connected vertex set size
`A(K_4 ⊔ K_4) = 32 / 15`. -/
theorem averageConnectedSetSize_sum_top_fin_four :
    averageConnectedSetSize ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))) =
      32 / 15 := by
  rw [averageConnectedSetSize_def, connectedSetSizeSum_sum_top_fin_four,
    connectedSetCount_sum_top_fin_four]
  norm_num

/-- The disjoint union `K_4 ⊔ K_4` has connected vertex set density `D(K_4 ⊔ K_4) = 4 / 15`. -/
theorem connectedSetDensity_sum_top_fin_four :
    connectedSetDensity ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))) = 4 / 15 := by
  rw [connectedSetDensity_def, averageConnectedSetSize_sum_top_fin_four, Fintype.card_sum,
    Fintype.card_fin]
  norm_num

/-- The disjoint union `K_4 ⊔ K_4` has connected vertex set density strictly less than `1 / 2`,
showing the sharpness of the connectedness hypothesis. -/
theorem connectedSetDensity_sum_top_fin_four_lt_one_half :
    connectedSetDensity ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))) <
      (1 / 2 : ℝ) := by
  rw [connectedSetDensity_sum_top_fin_four]; norm_num

end DisjointUnionSharpness

/-! ### 6. Asymptotic Sharpness of the Constant `1 / 2` -/

section AsymptoticSharpness

/-- As `n → ∞`, the connected vertex set density of the complete graph `K_{n + 4}` converges to
`1 / 2`. -/
theorem tendsto_connectedSetDensity_top_fin :
    Filter.Tendsto
      (fun n : ℕ ↦ connectedSetDensity (⊤ : SimpleGraph (Fin (n + 4))))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have heq : (fun n : ℕ ↦ connectedSetDensity (⊤ : SimpleGraph (Fin (n + 4)))) =
      fun n : ℕ ↦ (1 : ℝ) / (2 - (1 / 2 : ℝ) ^ (n + 3)) := by
    ext n
    rw [connectedSetDensity_top, Fintype.card_fin]
    have hpow : (2 : ℝ) ^ (n + 3) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsub : n + 4 - 1 = n + 3 := by omega
    rw [hsub]
    have h1 : (2 : ℝ) ^ (n + 4) = 2 * (2 : ℝ) ^ (n + 3) := by rw [pow_succ']
    rw [h1, one_div_pow]
    field_simp [hpow]
  rw [heq]
  have hpow0 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 3)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 3)
  have hden : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) - (1 / 2 : ℝ) ^ (n + 3)) Filter.atTop
      (nhds (2 - 0)) := tendsto_const_nhds.sub hpow0
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((2 : ℝ) - (1 / 2 : ℝ) ^ (n + 3)))
      Filter.atTop (nhds ((1 : ℝ) / (2 - 0))) :=
    tendsto_const_nhds.div hden (by norm_num)
  simpa using hdiv

/-- No constant `c > 1 / 2` can replace `1 / 2` in Vince's minimum-degree-three density
conjecture: for every `c > 1 / 2`, there exists a finite connected graph of minimum degree at least
`3` with connected vertex set density strictly less than `c`. -/
theorem exists_connected_three_le_ncard_neighborSet_density_lt {c : ℝ} (hc : (1 / 2 : ℝ) < c) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧ (∀ v : Fin n, 3 ≤ (G.neighborSet v).ncard) ∧ connectedSetDensity G < c := by
  obtain ⟨n, hn⟩ := (tendsto_connectedSetDensity_top_fin.eventually (gt_mem_nhds hc)).exists
  have htop := top_fin_satisfies_hypotheses_and_strict_density (n := n + 4) (by omega)
  exact ⟨n + 4, (⊤ : SimpleGraph (Fin (n + 4))), htop.1, htop.2.1, hn⟩

end AsymptoticSharpness

end PaperLib.SimpleGraph
