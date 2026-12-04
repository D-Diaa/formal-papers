module

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Twin Covers of Simple Graphs

This module develops *twin edges*, the *non-twin subgraph*, *twin covers*, and the *twin cover
number* on universe-polymorphic simple graphs `G : SimpleGraph V` under standard Lean axioms,
following Ganian (2011, 2015).

An edge `{u, v}` of `G` is a *twin edge* if `u` and `v` have the same closed neighborhood
(`G.IsTrueTwin u v`). A subset `T : Set V` is a *twin cover* of `G` if every edge of `G` is either
a twin edge or has at least one endpoint in `T` — equivalently, `T` is a vertex cover of the
spanning subgraph `nonTwinGraph G` formed by the non-twin edges of `G`. Deleting a twin cover `T`
leaves a cluster graph whose connected components are cliques of pairwise true twins in `G`, each
having uniform adjacency toward `T`.

## Main definitions

* `PaperLib.SimpleGraph.nonTwinGraph`: spanning subgraph retaining edges `{u, v}` of `G` such that
  `¬ G.IsTrueTwin u v`.
* `PaperLib.SimpleGraph.IsTwinCover`: vertex subsets covering all non-twin edges of `G`.
* `PaperLib.SimpleGraph.HasTwinCover`: existence of a finite twin cover of cardinality at most `k`.
* `PaperLib.SimpleGraph.twinCoverNum`: minimum cardinality (`ℕ` on finite graphs) of a twin cover.

## Main results

* `PaperLib.SimpleGraph.isTwinCover_iff_isVertexCover_nonTwinGraph`: `T` is a twin cover of `G` iff
  `T` is a vertex cover of `nonTwinGraph G`.
* `PaperLib.SimpleGraph.IsTwinCover.isTrueTwin_of_adj_compl`: every edge in `G \ T` is a true-twin
  edge in the full graph `G` (so connected components of `G \ T` are cliques homogeneous toward
  `T`).
* `PaperLib.SimpleGraph.IsTwinCover.adj_mem_iff_of_reachable_compl`: vertices in the same connected
  component of `G.induce Tᶜ` are true twins in `G` (if distinct) and share identical neighbors in
  `T`.
* `PaperLib.SimpleGraph.twinCoverNum_le_vertexCoverNum`: every vertex cover is a twin cover.

## References

* R. Ganian, *Twin-cover: Beyond vertex cover in parameterized algorithmics*, in *Parameterized
  and Exact Computation (IPEC 2011)*, LNCS 7112, Springer, 2011, pp. 259–271,
  `doi:10.1007/978-3-642-28050-4_21`.
* R. Ganian, *Improving vertex cover as a graph parameter*, Discrete Math. Theor. Comput. Sci.
  17(2):77–100, 2015.
-/

public section

namespace PaperLib.SimpleGraph

section TwinCover

variable {V W : Type*}

/-- The spanning subgraph of `G` consisting of edges `{u, v}` that are *not* true-twin edges in
`G`. -/
def nonTwinGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ G.IsTrueTwin u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ht ↦ h.2 ht.symm⟩⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

@[simp]
theorem nonTwinGraph_adj {G : SimpleGraph V} {u v : V} :
    (nonTwinGraph G).Adj u v ↔ G.Adj u v ∧ ¬ G.IsTrueTwin u v :=
  Iff.rfl

/-- `nonTwinGraph G` is a spanning subgraph of `G`. -/
theorem nonTwinGraph_le (G : SimpleGraph V) : nonTwinGraph G ≤ G :=
  fun _ _ h ↦ h.1

/-- Decidability of adjacency in `nonTwinGraph G` on finite decidable graphs. -/
instance instDecidableRelNonTwinGraphAdj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (nonTwinGraph G).Adj := fun u v ↦
  inferInstanceAs (Decidable (G.Adj u v ∧ ¬ G.IsTrueTwin u v))

/-- A vertex subset `T : Set V` is a *twin cover* of `G` if every edge `{u, v}` of `G` either has
`u ∈ T`, has `v ∈ T`, or satisfies `G.IsTrueTwin u v`. -/
def IsTwinCover (G : SimpleGraph V) (T : Set V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → u ∈ T ∨ v ∈ T ∨ G.IsTrueTwin u v

/-- Unfolding equivalence for `IsTwinCover`. -/
theorem isTwinCover_iff {G : SimpleGraph V} {T : Set V} :
    IsTwinCover G T ↔ ∀ ⦃u v : V⦄, G.Adj u v → u ∈ T ∨ v ∈ T ∨ G.IsTrueTwin u v :=
  Iff.rfl

/-- `T` is a twin cover of `G` if and only if `T` is a vertex cover of `nonTwinGraph G`. -/
theorem isTwinCover_iff_isVertexCover_nonTwinGraph {G : SimpleGraph V} {T : Set V} :
    IsTwinCover G T ↔ (nonTwinGraph G).IsVertexCover T := by
  change (∀ ⦃u v : V⦄, G.Adj u v → u ∈ T ∨ v ∈ T ∨ G.IsTrueTwin u v) ↔
    ∀ ⦃u v : V⦄, (nonTwinGraph G).Adj u v → u ∈ T ∨ v ∈ T
  refine ⟨fun h u v hadj ↦ ?_, fun h u v hadj ↦ ?_⟩
  · rcases h hadj.1 with hu | hv | htw
    · exact Or.inl hu
    · exact Or.inr hv
    · exact (hadj.2 htw).elim
  · by_cases htw : G.IsTrueTwin u v
    · exact Or.inr (Or.inr htw)
    · rcases h ⟨hadj, htw⟩ with hu | hv
      · exact Or.inl hu
      · exact Or.inr (Or.inl hv)

/-- Every vertex cover of `G` is a twin cover of `G`. -/
theorem isTwinCover_of_isVertexCover {G : SimpleGraph V} {T : Set V}
    (hT : G.IsVertexCover T) : IsTwinCover G T :=
  fun _ _ hadj ↦ (hT hadj).elim Or.inl (Or.inr ∘ Or.inl)

/-- The full vertex set `Set.univ` is a twin cover of any simple graph. -/
@[simp]
theorem isTwinCover_univ (G : SimpleGraph V) : IsTwinCover G Set.univ :=
  fun _ _ _ ↦ Or.inl trivial

/-- Upward closure of `IsTwinCover` under set inclusion. -/
theorem IsTwinCover.mono {G : SimpleGraph V} {T₁ T₂ : Set V} (hT : IsTwinCover G T₁)
    (hsub : T₁ ⊆ T₂) : IsTwinCover G T₂ :=
  fun _ _ hadj ↦ (hT hadj).imp (@hsub _) (Or.imp_left (@hsub _))

/-- On a complete graph `⊤`, the empty set is a twin cover because all distinct vertices are true
twins. -/
@[simp]
theorem isTwinCover_top_empty : IsTwinCover (⊤ : SimpleGraph V) ∅ := by
  intro u v hadj
  refine Or.inr (Or.inr ?_)
  rw [SimpleGraph.isTrueTwin_iff]
  exact ⟨hadj, fun w hwu hwv ↦ ⟨fun _ ↦ hwv.symm, fun _ ↦ hwu.symm⟩⟩

/-- Every edge of `G` with both endpoints outside a twin cover `T` is a true-twin edge in `G`. -/
theorem IsTwinCover.isTrueTwin_of_adj_compl {G : SimpleGraph V} {T : Set V}
    (hT : IsTwinCover G T) {u v : V} (hu : u ∉ T) (hv : v ∉ T) (hadj : G.Adj u v) :
    G.IsTrueTwin u v := by
  rcases hT hadj with huT | hvT | htw
  · exact (hu huT).elim
  · exact (hv hvT).elim
  · exact htw

/-- Transitivity of `u = v ∨ G.IsTrueTwin u v`: closed-neighborhood equality is an equivalence
relation on `V`. -/
theorem eq_or_isTrueTwin_trans {G : SimpleGraph V} {u v w : V}
    (huv : u = v ∨ G.IsTrueTwin u v) (hvw : v = w ∨ G.IsTrueTwin v w) :
    u = w ∨ G.IsTrueTwin u w := by
  rcases huv with rfl | huv
  · exact hvw
  · rcases hvw with rfl | hvw
    · exact Or.inr huv
    · by_cases huw : u = w
      · exact Or.inl huw
      · refine Or.inr (SimpleGraph.isTrueTwin_iff_insert_neighborSet_eq.mpr ⟨huw, ?_⟩)
        exact (SimpleGraph.isTrueTwin_iff_insert_neighborSet_eq.mp huv).2.trans
          (SimpleGraph.isTrueTwin_iff_insert_neighborSet_eq.mp hvw).2

/-- Any two vertices in the same connected component of `G.induce Tᶜ` are equal or true twins in
the full graph `G`; in particular, every connected component of `G \ T` is a clique in `G` whose
vertices have identical closed neighborhoods in `G`. -/
theorem IsTwinCover.eq_or_isTrueTwin_of_reachable_compl {G : SimpleGraph V} {T : Set V}
    (hT : IsTwinCover G T) {x y : (Tᶜ : Set V)}
    (hreach : (G.induce (Tᶜ : Set V)).Reachable x y) :
    x.1 = y.1 ∨ G.IsTrueTwin x.1 y.1 := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact Or.inl rfl
  | @cons a b c hadj _ ih =>
      exact eq_or_isTrueTwin_trans
        (Or.inr (hT.isTrueTwin_of_adj_compl a.2 b.2 hadj)) ih

/-- Any two distinct vertices in the same connected component of `G.induce Tᶜ` are adjacent in
`G.induce Tᶜ` (so `G.induce Tᶜ` is a disjoint union of cliques). -/
theorem IsTwinCover.adj_of_reachable_compl {G : SimpleGraph V} {T : Set V}
    (hT : IsTwinCover G T) {x y : (Tᶜ : Set V)} (hne : x ≠ y)
    (hreach : (G.induce (Tᶜ : Set V)).Reachable x y) :
    (G.induce (Tᶜ : Set V)).Adj x y := by
  rcases hT.eq_or_isTrueTwin_of_reachable_compl hreach with heq | htw
  · exact (hne (Subtype.ext heq)).elim
  · exact htw.adj

/-- Vertices in the same connected component of `G.induce Tᶜ` have the exact same neighbors in
`T`. -/
theorem IsTwinCover.adj_mem_iff_of_reachable_compl {G : SimpleGraph V} {T : Set V}
    (hT : IsTwinCover G T) {x y : (Tᶜ : Set V)}
    (hreach : (G.induce (Tᶜ : Set V)).Reachable x y) {z : V} (hz : z ∈ T) :
    G.Adj x.1 z ↔ G.Adj y.1 z := by
  rcases hT.eq_or_isTrueTwin_of_reachable_compl hreach with heq | htw
  · rw [heq]
  · have hxz : z ≠ x.1 := fun h ↦ x.2 (h ▸ hz)
    have hyz : z ≠ y.1 := fun h ↦ y.2 (h ▸ hz)
    have hset := (SimpleGraph.isTrueTwin_iff_insert_neighborSet_eq.mp htw).2
    have hmem := Set.ext_iff.mp hset z
    simpa [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, hxz, hyz] using hmem

/-- Graph isomorphisms preserve `IsTwinCover`. -/
theorem isTwinCover_preimage_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T : Set W} (hT : IsTwinCover H T) : IsTwinCover G (e ⁻¹' T) := by
  intro u v hadj
  rcases hT (e.map_rel_iff.mpr hadj) with hu | hv | htw
  · exact Or.inl hu
  · exact Or.inr (Or.inl hv)
  · refine Or.inr (Or.inr ?_)
    rw [SimpleGraph.isTrueTwin_iff] at htw ⊢
    refine ⟨hadj, fun w hwu hwv ↦ ?_⟩
    have h := htw.2 (e w) (e.injective.ne hwu) (e.injective.ne hwv)
    simpa only [e.map_rel_iff] using h

/-- `G` has a twin cover of cardinality at most `k` if some finite `T : Set V` with `T.ncard ≤ k`
is a twin cover of `G`. -/
def HasTwinCover (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ T : Set V, T.Finite ∧ T.ncard ≤ k ∧ IsTwinCover G T

/-- Monotonicity of `HasTwinCover` in the bound `k`. -/
theorem HasTwinCover.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasTwinCover G k₁) : HasTwinCover G k₂ :=
  let ⟨T, hfin, hle, hT⟩ := h
  ⟨T, hfin, hle.trans hk, hT⟩

/-- Every finite graph `G` satisfies `HasTwinCover G (Fintype.card V)`. -/
theorem hasTwinCover_card [Fintype V] (G : SimpleGraph V) :
    HasTwinCover G (Fintype.card V) :=
  ⟨Set.univ, Set.finite_univ, by simp [Set.ncard_univ], isTwinCover_univ G⟩

/-- The *twin cover number* of a simple graph `G`: the infimum of `k : ℕ` such that
`HasTwinCover G k`. -/
noncomputable def twinCoverNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasTwinCover G k}

/-- On a finite vertex type, `G` admits a twin cover of cardinality `twinCoverNum G`. -/
theorem hasTwinCover_twinCoverNum [Finite V] (G : SimpleGraph V) :
    HasTwinCover G (twinCoverNum G) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hne : ({k : ℕ | HasTwinCover G k}).Nonempty := ⟨Fintype.card V, hasTwinCover_card G⟩
  exact Nat.sInf_mem hne

/-- Threshold characterization on finite graphs: `twinCoverNum G ≤ k ↔ HasTwinCover G k`. -/
theorem twinCoverNum_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    twinCoverNum G ≤ k ↔ HasTwinCover G k :=
  ⟨fun h ↦ (hasTwinCover_twinCoverNum G).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Characterization of `HasTwinCover` via `Finset V`. -/
theorem hasTwinCover_iff_exists_finset {G : SimpleGraph V} {k : ℕ} :
    HasTwinCover G k ↔ ∃ T : Finset V, T.card ≤ k ∧ IsTwinCover G (T : Set V) := by
  refine ⟨fun ⟨T, hfin, hle, hT⟩ ↦ ⟨hfin.toFinset, ?_, ?_⟩,
    fun ⟨T, hle, hT⟩ ↦ ⟨(T : Set V), T.finite_toSet, ?_, hT⟩⟩
  · rwa [Set.ncard_eq_toFinset_card T hfin] at hle
  · simpa using hT
  · simpa [Set.ncard_coe_finset] using hle

/-- `twinCoverNum G` is at most `Fintype.card V` on any finite graph. -/
theorem twinCoverNum_le_card [Fintype V] (G : SimpleGraph V) :
    twinCoverNum G ≤ Fintype.card V :=
  twinCoverNum_le_iff.mpr (hasTwinCover_card G)

/-- Every finite complete graph has twin cover number `0`. -/
@[simp]
theorem twinCoverNum_top [Finite V] : twinCoverNum (⊤ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero (twinCoverNum_le_iff.mpr ⟨∅, Set.finite_empty, by simp,
    isTwinCover_top_empty⟩)

/-- The twin cover number is at most the vertex cover number on any finite simple graph. -/
theorem twinCoverNum_le_vertexCoverNum [Finite V] (G : SimpleGraph V) :
    (twinCoverNum G : ℕ∞) ≤ G.vertexCoverNum := by
  refine le_iInf₂ fun C hC ↦ ?_
  have hfin : C.Finite := Set.toFinite C
  rw [← hfin.cast_ncard_eq]
  exact WithTop.coe_le_coe.mpr
    (twinCoverNum_le_iff.mpr ⟨C, hfin, le_rfl, isTwinCover_of_isVertexCover hC⟩)

/-- Graph isomorphisms preserve `twinCoverNum` on finite graphs. -/
theorem twinCoverNum_congr [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : twinCoverNum G = twinCoverNum H := by
  apply le_antisymm
  · rw [twinCoverNum_le_iff]
    obtain ⟨T, _, hle, hT⟩ := hasTwinCover_twinCoverNum H
    refine ⟨e ⁻¹' T, Set.toFinite _, ?_, isTwinCover_preimage_iso e hT⟩
    have himg : e '' (e ⁻¹' T) = T := Equiv.image_preimage e.toEquiv T
    rw [← himg, Set.ncard_image_of_injective _ e.injective] at hle
    exact hle
  · rw [twinCoverNum_le_iff]
    obtain ⟨T, _, hle, hT⟩ := hasTwinCover_twinCoverNum G
    refine ⟨e.symm ⁻¹' T, Set.toFinite _, ?_, isTwinCover_preimage_iso e.symm hT⟩
    have himg : e.symm '' (e.symm ⁻¹' T) = T := Equiv.image_preimage e.symm.toEquiv T
    rw [← himg, Set.ncard_image_of_injective _ e.symm.injective] at hle
    exact hle

-- Non-vacuity and separation example: `⊤` on `Fin 4` has `twinCoverNum = 0` while `P_4` has no
-- true twins so `twinCoverNum > 0`.
example : twinCoverNum (⊤ : SimpleGraph (Fin 4)) = 0 ∧
    0 < twinCoverNum (SimpleGraph.fromRel fun i j : Fin 4 ↦ i.val + 1 = j.val) := by
  refine ⟨twinCoverNum_top, Nat.pos_of_ne_zero fun h0 ↦ ?_⟩
  obtain ⟨T, hfin, hle, hT⟩ := twinCoverNum_le_iff.mp h0.le
  have hempty : T = ∅ := (Set.ncard_eq_zero (hs := hfin)).mp (Nat.le_zero.mp hle)
  subst hempty
  let G4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j : Fin 4 ↦ i.val + 1 = j.val
  have hadj01 : G4.Adj 0 1 := ⟨by decide, Or.inl rfl⟩
  have htw : G4.IsTrueTwin 0 1 := hT.isTrueTwin_of_adj_compl (Set.notMem_empty 0)
    (Set.notMem_empty 1) hadj01
  have hadj12 : G4.Adj 1 2 := ⟨by decide, Or.inl rfl⟩
  have hadj02 : G4.Adj 0 2 :=
    ((SimpleGraph.isTrueTwin_iff.mp htw).2 2 (by decide) (by decide)).mpr hadj12
  rcases hadj02.2 with h | h <;> omega

end TwinCover

end PaperLib.SimpleGraph
