module

public import PaperLib.Combinatorics.EdgeConnectivity.RainbowExtremal
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Blocks
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
import PaperLib.Topology.Path.Arc

/-!
# Topological Outerplanarity, Chartrand–Harary Characterization, and Two-Degeneracy

Develops topological outerplanarity on `SimpleGraph V` and bridges it with the canonical
forbidden-minor outerplanarity predicate `SimpleGraph.IsOuterplanar`
(`PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Apex-graph functoriality (`PaperLib.SimpleGraph.Iso.coneGraph`), edge count, and join
   isomorphism (`PaperLib.SimpleGraph.coneGraphIsoJoinBot`).
2. Topological outerplanar drawings (`PaperLib.SimpleGraph.IsOuterplanarDrawing`) and topological
   outerplanarity (`PaperLib.SimpleGraph.IsTopologicallyOuterplanar`), with topological-minor and
   subgraph permanence APIs.
3. Non-outerplanarity of $K_4$ and $K_{2,3}$, the Chartrand–Harary equivalence (including apex
   cone-graph planarity), and the outerplanar edge bound $|E(G)| + 3 \le 2|V(G)|$.
4. Root-avoiding vertices of degree at most $2$, $2$-subgraph-degeneracy, $2$-degeneracy,
   $3$-colorability, and concrete positive and separating witnesses on $C_n$, $P_n$, $K_3$, $K_4$,
   and $K_{2,3}$.

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main definitions

- `PaperLib.SimpleGraph.Iso.coneGraph`, `PaperLib.SimpleGraph.coneGraphIsoJoinBot`:
  functorial lift of graph isomorphisms to apex cone graphs and canonical isomorphism with
  `G.join (⊥ : SimpleGraph Unit)`.
- `PaperLib.SimpleGraph.IsOuterplanarDrawing`,
  `PaperLib.SimpleGraph.IsTopologicallyOuterplanar`: planar drawings with all vertices on the
  boundary of an unbounded complementary component, and existence of such drawings.

## Main results

- `PaperLib.SimpleGraph.ncard_edgeSet_coneGraph_of_finite`,
  `PaperLib.SimpleGraph.IsTopologicalMinorModel.isTopologicallyOuterplanar`,
  `PaperLib.SimpleGraph.IsTopologicallyOuterplanar.of_isTopologicalMinor`,
  `PaperLib.SimpleGraph.IsTopologicallyOuterplanar.mono`,
  `PaperLib.SimpleGraph.IsTopologicallyOuterplanar.induce`,
  `PaperLib.SimpleGraph.Iso.isTopologicallyOuterplanar_iff`: cone-graph edge counts and
  permanence under topological minors, subgraphs, induced subgraphs, and isomorphisms.
- `PaperLib.SimpleGraph.coneGraph_isWagnerPlanar_iff_isOuterplanar`,
  `PaperLib.SimpleGraph.not_isTopologicallyOuterplanar_completeGraph_fin4`,
  `PaperLib.SimpleGraph.not_isTopologicallyOuterplanar_completeBipartiteGraph_fin2_fin3`,
  `PaperLib.SimpleGraph.IsTopologicallyOuterplanar.isOuterplanar`,
  `PaperLib.SimpleGraph.tfae_isTopologicallyOuterplanar`,
  `PaperLib.SimpleGraph.isTopologicallyOuterplanar_iff_isOuterplanar`,
  `PaperLib.SimpleGraph.isTopologicallyOuterplanar_iff_coneGraph_isTopologicallyPlanar`,
  `PaperLib.SimpleGraph.coneGraph_isTopologicallyPlanar_iff_isOuterplanar`,
  `PaperLib.SimpleGraph.IsTopologicallyOuterplanar.ncard_edgeSet_add_three_le`,
  `PaperLib.SimpleGraph.IsOuterplanar.ncard_edgeSet_add_three_le_of_finite`: Chartrand–Harary
  characterization and the sharp outerplanar edge bound.
- `PaperLib.SimpleGraph.IsOuterplanar.exists_degree_le_two_avoiding_edge`,
  `PaperLib.SimpleGraph.IsOuterplanar.exists_degree_le_two_avoiding`,
  `PaperLib.SimpleGraph.IsTopologicallyOuterplanar.exists_degree_le_two_avoiding`,
  `PaperLib.SimpleGraph.IsOuterplanar.isSubgraphDegenerate_two`,
  `PaperLib.SimpleGraph.IsOuterplanar.isDegenerate_two`,
  `PaperLib.SimpleGraph.IsOuterplanar.degeneracy_le_two`,
  `PaperLib.SimpleGraph.IsOuterplanar.colorable_three`,
  `PaperLib.SimpleGraph.IsTopologicallyOuterplanar.isSubgraphDegenerate_two`,
  `PaperLib.SimpleGraph.IsTopologicallyOuterplanar.isDegenerate_two`,
  `PaperLib.SimpleGraph.IsTopologicallyOuterplanar.degeneracy_le_two`,
  `PaperLib.SimpleGraph.IsTopologicallyOuterplanar.colorable_three`: root-avoiding vertices of
  degree at most $2$, $2$-degeneracy, and $3$-colorability.
- `PaperLib.SimpleGraph.isTopologicallyOuterplanar_cycleGraph`,
  `PaperLib.SimpleGraph.isTopologicallyOuterplanar_pathGraph`,
  `PaperLib.SimpleGraph.isTopologicallyOuterplanar_completeGraph_fin3`,
  `PaperLib.SimpleGraph.ncard_edgeSet_add_three_completeGraph_fin3`,
  `PaperLib.SimpleGraph.outerplanar_witness_completeGraph_fin3`,
  `PaperLib.SimpleGraph.outerplanar_separation_completeGraph_fin4`,
  `PaperLib.SimpleGraph.outerplanar_separation_completeBipartiteGraph_fin2_fin3`: concrete
  outerplanar witnesses and separation examples.

## References

* G. Chartrand and F. Harary (1967), *Planar permutation graphs*, Annales de l'Institut Henri
  Poincaré, Section B **3**, no. 4, 433–438.
* M. M. Sysło (1979), *Characterizations of outerplanar graphs*, Discrete Mathematics **26**,
  no. 1, 47–53, doi:10.1016/0012-365x(79)90060-8.
* J. A. Bondy and U. S. R. Murty (2007), *Graph Theory*, Graduate Texts in Mathematics **244**,
  Springer, doi:10.1007/978-1-84628-970-5.
* R. Diestel (2017), *Graph Theory*, 5th ed., Graduate Texts in Mathematics **173**, Springer,
  doi:10.1007/978-3-662-53622-3.

## Tags

simple graph, outerplanar graph, topological outerplanarity, Chartrand–Harary theorem, degeneracy
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open Complex Function Metric Set

/-! ### 1. Cone-Graph Extensions, Outerplanar Definitions, and Permanence -/

section DefinitionsAndPermanence
variable {V W : Type*}

/-- Functorial lift of a graph isomorphism `e : G ≃g H` to `G.coneGraph ≃g H.coneGraph`. -/
@[expose] def Iso.coneGraph {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.coneGraph ≃g H.coneGraph :=
  ⟨Equiv.optionCongr e.toEquiv, by rintro (_ | _) (_ | _) <;> simp [e.map_adj_iff]⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.Iso.coneGraph`. -/
theorem Iso.coneGraph_def {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (Iso.coneGraph e).toEquiv = Equiv.optionCongr e.toEquiv := rfl

@[simp, grind =] theorem Iso.coneGraph_apply_none {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Iso.coneGraph e none = none := rfl

@[simp, grind =] theorem Iso.coneGraph_apply_some {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : Iso.coneGraph e (some v) = some (e v) := rfl

@[simp] theorem Iso.coneGraph_symm {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (Iso.coneGraph e).symm = Iso.coneGraph e.symm := by ext (_ | _) <;> rfl

/-- On a finite vertex type `V`, `G.coneGraph` has `G.edgeSet.ncard + Nat.card V` edges. -/
theorem ncard_edgeSet_coneGraph_of_finite [Finite V] (G : SimpleGraph V) :
    G.coneGraph.edgeSet.ncard = G.edgeSet.ncard + Nat.card V := by
  have : Fintype V := Fintype.ofFinite V
  rw [ncard_edgeSet_coneGraph, Nat.card_eq_fintype_card]

/-- Canonical graph isomorphism between `G.coneGraph` (on `Option V`) and
`G.join (⊥ : SimpleGraph Unit)` (on `V ⊕ Unit`). -/
@[expose] def coneGraphIsoJoinBot (G : SimpleGraph V) :
    G.coneGraph ≃g G.join (⊥ : SimpleGraph Unit) where
  toFun := fun x ↦ Option.elim x (Sum.inr ()) Sum.inl
  invFun := Sum.elim some (fun _ ↦ none)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟩) <;> rfl
  map_rel_iff' := by
    rintro (_ | _) (_ | _) <;> simp [coneGraph_adj]

@[simp] theorem coneGraphIsoJoinBot_apply_none (G : SimpleGraph V) :
    coneGraphIsoJoinBot G none = Sum.inr () := rfl

@[simp] theorem coneGraphIsoJoinBot_apply_some (G : SimpleGraph V) (v : V) :
    coneGraphIsoJoinBot G (some v) = Sum.inl v := rfl

@[simp] theorem coneGraphIsoJoinBot_symm_apply_inl (G : SimpleGraph V) (v : V) :
    (coneGraphIsoJoinBot G).symm (Sum.inl v) = some v := rfl

@[simp] theorem coneGraphIsoJoinBot_symm_apply_inr (G : SimpleGraph V) (u : Unit) :
    (coneGraphIsoJoinBot G).symm (Sum.inr u) = none := rfl

/-- A planar drawing `(ν, γ)` of `G` in `ℂ` is an **outerplanar drawing** if some unbounded
connected component of `(planarDrawingSet G ν γ)ᶜ` contains every `ν v` in its closure. -/
def IsOuterplanarDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  G.IsPlanarDrawing ν γ ∧ ∃ z₀ ∉ planarDrawingSet G ν γ,
    ¬ Bornology.IsBounded (connectedComponentIn (planarDrawingSet G ν γ)ᶜ z₀) ∧
      ∀ v : V, ν v ∈ closure (connectedComponentIn (planarDrawingSet G ν γ)ᶜ z₀)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsOuterplanarDrawing`. -/
theorem isOuterplanarDrawing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    IsOuterplanarDrawing G ν γ ↔ G.IsPlanarDrawing ν γ ∧ ∃ z₀ ∉ planarDrawingSet G ν γ,
      ¬ Bornology.IsBounded (connectedComponentIn (planarDrawingSet G ν γ)ᶜ z₀) ∧
        ∀ v : V, ν v ∈ closure (connectedComponentIn (planarDrawingSet G ν γ)ᶜ z₀) := Iff.rfl

@[grind =] theorem isOuterplanarDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    IsOuterplanarDrawing G ν γ ↔ G.IsPlanarDrawing ν γ ∧ ∃ z₀ ∉ planarDrawingSet G ν γ,
      ¬ Bornology.IsBounded (connectedComponentIn (planarDrawingSet G ν γ)ᶜ z₀) ∧
        ∀ v : V, ν v ∈ closure (connectedComponentIn (planarDrawingSet G ν γ)ᶜ z₀) := Iff.rfl

/-- Underlying planar drawing of an outerplanar drawing. -/
theorem IsOuterplanarDrawing.isPlanarDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOuterplanarDrawing G ν γ) :
    G.IsPlanarDrawing ν γ := hD.1

/-- A simple graph `G` is **topologically outerplanar** if it admits an outerplanar drawing. -/
def IsTopologicallyOuterplanar (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    IsOuterplanarDrawing G ν γ

/-- Definitional expansion of `PaperLib.SimpleGraph.IsTopologicallyOuterplanar`. -/
theorem isTopologicallyOuterplanar_def (G : SimpleGraph V) : IsTopologicallyOuterplanar G ↔
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      IsOuterplanarDrawing G ν γ := Iff.rfl

@[grind =] theorem isTopologicallyOuterplanar_iff {G : SimpleGraph V} :
    IsTopologicallyOuterplanar G ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsOuterplanarDrawing G ν γ := Iff.rfl

/-- Every outerplanar drawing witnesses topological outerplanarity. -/
theorem IsOuterplanarDrawing.isTopologicallyOuterplanar {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOuterplanarDrawing G ν γ) :
    IsTopologicallyOuterplanar G := ⟨ν, γ, hD⟩

/-- Every topologically outerplanar simple graph is topologically planar. -/
theorem IsTopologicallyOuterplanar.isTopologicallyPlanar {G : SimpleGraph V}
    (hG : IsTopologicallyOuterplanar G) : G.IsTopologicallyPlanar :=
  let ⟨_, _, hD⟩ := hG; hD.1.isTopologicallyPlanar

private lemma range_walkPath_subset_drawingSet {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    ∀ {u v : V} (p : G.Walk u v), range (walkPath γ p) ⊆ planarDrawingSet G ν γ
  | u, _, .nil => by
    rw [walkPath_nil, _root_.Path.refl_range]
    rintro _ rfl; exact mem_planarDrawingSet_iff.mpr (Or.inl ⟨u, rfl⟩)
  | u, v, .cons h .nil => by
    rw [walkPath_cons_nil]; exact fun _ hz ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, h, hz⟩)
  | u, _, .cons h (.cons h' q) => by
    rw [walkPath_cons_cons, _root_.Path.trans_range]
    exact union_subset (fun _ hz ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, _, h, hz⟩))
      (range_walkPath_subset_drawingSet (.cons h' q))

/-- **Topological-minor permanence (model form)**: if `f : W → V` extends to a topological minor
model of `H` in `G` and `G` is topologically outerplanar, then `H` is topologically outerplanar. -/
theorem IsTopologicalMinorModel.isTopologicallyOuterplanar {H : SimpleGraph W}
    {G : SimpleGraph V} {f : W → V} (hf : IsTopologicalMinorModel H G f)
    (hG : IsTopologicallyOuterplanar G) : IsTopologicallyOuterplanar H := by
  classical
  rcases hf with ⟨hf_inj, P, _, hP_path, hP_avoid, hP_disj⟩
  rcases hG with ⟨ν, γ, hD, z₀, hz₀, hunbdd, hcl⟩
  let raw : ∀ ⦃u v : W⦄, H.Adj u v → _root_.Path (ν (f u)) (ν (f v)) := fun _ _ h ↦ walkPath γ (P h)
  have hraw_inj : ∀ ⦃u v : W⦄ (h : H.Adj u v), Injective (raw h) :=
    fun _ _ h ↦ hD.injective_walkPath (hP_path h) (hf_inj.ne h.ne)
  let δ : ∀ ⦃u v : W⦄, H.Adj u v → _root_.Path (ν (f u)) (ν (f v)) := fun u v h ↦
    if (Quot.out s(u, v)).1 = u then raw h else (raw h.symm).symm
  have hδ_or : ∀ ⦃u v : W⦄ (h : H.Adj u v), δ h = raw h ∨ δ h = (raw h.symm).symm := fun u v h ↦ by
    dsimp [δ]; split_ifs <;> simp
  have hδ_ioo : ∀ ⦃u v : W⦄ (h : H.Adj u v),
      δ h '' Ioo (0 : unitInterval) 1 = raw h '' Ioo (0 : unitInterval) 1 ∨
        δ h '' Ioo (0 : unitInterval) 1 = raw h.symm '' Ioo (0 : unitInterval) 1 := fun u v h ↦
    (hδ_or h).elim (fun e ↦ Or.inl (by rw [e])) fun e ↦ Or.inr <| by
      have hα := hraw_inj h.symm; have hαs := (_root_.Path.injective_symm_iff _).mpr hα
      rw [e, ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hαs,
        ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα, _root_.Path.symm_range, pair_comm]
  have havoid_raw : ∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W),
      ν (f w) ∉ raw h '' Ioo (0 : unitInterval) 1 := fun _ _ h w hz ↦ by
    rcases (hD.mem_walkPath_image_Ioo_iff (hP_path h) (hf_inj.ne h.ne)).mp hz with
      ⟨x, hx, hxa, hxb, heq⟩ | ⟨p, q, hpq, _, hioo⟩
    · obtain rfl := hD.injective_vertex heq.symm
      exact (hP_avoid h w hx).elim (fun e ↦ hxa (congrArg f e)) (fun e ↦ hxb (congrArg f e))
    · exact hD.vertex_notMem_image_Ioo hpq (f w) hioo
  have hdisj_raw : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (raw h₁ '' Ioo (0 : unitInterval) 1) (raw h₂ '' Ioo (0 : unitInterval) 1) :=
    fun _ _ _ _ h₁ h₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      rcases (hD.mem_walkPath_image_Ioo_iff (hP_path h₁) (hf_inj.ne h₁.ne)).mp hz₁ with
        ⟨x₁, hx₁, hx₁a, hx₁b, rfl⟩ | ⟨p₁, q₁, hpq₁, he₁, hioo₁⟩ <;>
      rcases (hD.mem_walkPath_image_Ioo_iff (hP_path h₂) (hf_inj.ne h₂.ne)).mp hz₂ with
        ⟨x₂, hx₂, _, _, heq⟩ | ⟨p₂, q₂, hpq₂, he₂, hioo₂⟩
      · obtain rfl := hD.injective_vertex heq
        exact (hP_disj h₁ h₂ hne x₁ hx₁ hx₂).1.elim hx₁a hx₁b
      · exact hD.vertex_notMem_image_Ioo hpq₂ x₁ hioo₂
      · exact hD.vertex_notMem_image_Ioo hpq₁ x₂ (heq ▸ hioo₁)
      · by_cases heq_e : s(p₁, q₁) = s(p₂, q₂)
        · have he₂' : s(p₁, q₁) ∈ (P h₂).edges := heq_e ▸ he₂
          obtain ⟨hp1, hp2⟩ := hP_disj h₁ h₂ hne p₁
            ((P h₁).fst_mem_support_of_mem_edges he₁) ((P h₂).fst_mem_support_of_mem_edges he₂')
          obtain ⟨hq1, hq2⟩ := hP_disj h₁ h₂ hne q₁
            ((P h₁).snd_mem_support_of_mem_edges he₁) ((P h₂).snd_mem_support_of_mem_edges he₂')
          have hpair : ∀ {x y : V}, (p₁ = x ∨ p₁ = y) → (q₁ = x ∨ q₁ = y) → s(p₁, q₁) = s(x, y) :=
            fun ha hb ↦ by rcases ha with rfl | rfl <;> rcases hb with h | h <;>
              first | exact (hpq₁.ne h.symm).elim | exact h ▸ rfl | exact h ▸ Sym2.eq_swap
          rcases Sym2.eq_iff.mp ((hpair hp1 hq1).symm.trans (hpair hp2 hq2)) with
            ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> [exact hne (by rw [hf_inj e1, hf_inj e2]);
              exact hne (by rw [hf_inj e1, hf_inj e2, Sym2.eq_swap])]
        · exact Set.disjoint_left.mp (hD.disjoint_image_Ioo hpq₁ hpq₂ heq_e) hioo₁ hioo₂
  have hPH : H.IsPlanarDrawing (ν ∘ f) δ := isPlanarDrawing_iff.mpr
    ⟨hD.injective_vertex.comp hf_inj,
      fun _ _ h ↦ (hδ_or h).elim (fun e ↦ e ▸ hraw_inj h)
        fun e ↦ e ▸ (_root_.Path.injective_symm_iff _).mpr (hraw_inj h.symm),
      fun u v h ↦ by
        dsimp [δ]; rw [Sym2.eq_swap (a := v)]
        rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(u, v)) with h1 | h2 <;>
          [rw [ite_eq_left h1, ite_eq_right (h1.trans_ne h.ne), _root_.Path.symm_range];
           rw [ite_eq_left h2, ite_eq_right (h2.trans_ne h.ne.symm), _root_.Path.symm_range]],
      fun _ _ h w ↦ (hδ_ioo h).elim (fun e ↦ e ▸ havoid_raw h w) (fun e ↦ e ▸ havoid_raw h.symm w),
      fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦ by
        rcases hδ_ioo h₁ with e1 | e1 <;> rcases hδ_ioo h₂ with e2 | e2 <;> rw [e1, e2]
        · exact hdisj_raw h₁ h₂ hne
        · exact hdisj_raw h₁ h₂.symm (by rwa [Sym2.eq_swap (a := v₂)])
        · exact hdisj_raw h₁.symm h₂ (by rwa [Sym2.eq_swap (a := v₁)])
        · exact hdisj_raw h₁.symm h₂.symm (by rwa [Sym2.eq_swap (a := v₁), Sym2.eq_swap (a := v₂)])⟩
  have hsub : planarDrawingSet H (ν ∘ f) δ ⊆ planarDrawingSet G ν γ := fun z hz ↦ by
    rcases mem_planarDrawingSet_iff.mp hz with ⟨w, hw⟩ | ⟨_, _, h, hz⟩
    · exact mem_planarDrawingSet_iff.mpr (Or.inl ⟨f w, hw⟩)
    · rcases hδ_or h with e | e
      · rw [e] at hz; exact range_walkPath_subset_drawingSet (P h) hz
      · rw [e, _root_.Path.symm_range] at hz; exact range_walkPath_subset_drawingSet (P h.symm) hz
  have hU_sub := connectedComponentIn_mono z₀ (compl_subset_compl.mpr hsub)
  exact ⟨ν ∘ f, δ, hPH, z₀, fun h ↦ hz₀ (hsub h), fun hb ↦ hunbdd (hb.subset hU_sub),
    fun w ↦ closure_mono hU_sub (hcl (f w))⟩

/-- **Topological-minor permanence**: every topological minor of a topologically outerplanar graph
is topologically outerplanar. -/
theorem IsTopologicallyOuterplanar.of_isTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (hG : IsTopologicallyOuterplanar G) (hHG : IsTopologicalMinor H G) :
    IsTopologicallyOuterplanar H :=
  let ⟨_, hf⟩ := hHG; IsTopologicalMinorModel.isTopologicallyOuterplanar hf hG

/-- Topological outerplanarity is preserved under spanning subgraphs `H ≤ G`. -/
theorem IsTopologicallyOuterplanar.mono {H G : SimpleGraph V} (hle : H ≤ G)
    (hG : IsTopologicallyOuterplanar G) : IsTopologicallyOuterplanar H :=
  hG.of_isTopologicalMinor (Copy.ofLE H G hle).isTopologicalMinor

/-- Every induced subgraph `G.induce s` of a topologically outerplanar graph is topologically
outerplanar. -/
theorem IsTopologicallyOuterplanar.induce {G : SimpleGraph V}
    (hG : IsTopologicallyOuterplanar G) (s : Set V) : IsTopologicallyOuterplanar (G.induce s) :=
  hG.of_isTopologicalMinor (Copy.induce G s).isTopologicalMinor

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsTopologicallyOuterplanar`. -/
theorem Iso.isTopologicallyOuterplanar_iff {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) : IsTopologicallyOuterplanar H ↔ IsTopologicallyOuterplanar G :=
  ⟨fun h ↦ h.of_isTopologicalMinor e.symm.toCopy.isTopologicalMinor,
    fun h ↦ h.of_isTopologicalMinor e.toCopy.isTopologicalMinor⟩

end DefinitionsAndPermanence

/-! ### 2. Wagner Reduction of the Apex Graph on Arbitrary Vertex Types -/

section WagnerApexReduction
variable {V : Type*}

/-- **Wagner reduction of the apex graph**: for an arbitrary vertex type `V`, `G.coneGraph` is
Wagner-planar if and only if `G` is outerplanar (`SimpleGraph.IsOuterplanar`). -/
theorem coneGraph_isWagnerPlanar_iff_isOuterplanar {G : SimpleGraph V} :
    G.coneGraph.IsWagnerPlanar ↔ G.IsOuterplanar :=
  (coneGraphIsoJoinBot G).isWagnerPlanar_iff.trans
    (isOuterplanar_iff_isWagnerPlanar_join_bot G).symm
end WagnerApexReduction

/-! ### 3. Non-Outerplanarity of $K_4$ and $K_{2,3}$ -/

section ForbiddenMinors
variable {V : Type*}

private lemma exists_hamiltonian_isOuterCycleDrawing [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h2 : G.IsVertexConnected 2) (hO : IsOuterplanarDrawing G ν γ) :
    ∃ C : List V, ChenYuPlanar.IsOuterCycleDrawing G ν γ C ∧ ∀ x : V, x ∈ C := by
  obtain ⟨C, hC⟩ := ChenYuPlanar.exists_isOuterCycleDrawing h2 hO.1
  refine ⟨C, hC, fun x ↦ by_contra fun hx ↦ ?_⟩
  obtain ⟨_, z₀, _, hunbdd, hcl⟩ := hO
  set Γ : Set ℂ := ChenYuPlanar.cycleCurve ν γ C
  set U : Set ℂ := connectedComponentIn (planarDrawingSet G ν γ)ᶜ z₀
  have hJ : TauCeti.IsJordanCurve Γ := hC.isJordanCurve
  have hΓ_sub : Γ ⊆ planarDrawingSet G ν γ := fun z hz ↦
    let ⟨u, v, huv, _, hz⟩ := ChenYuPlanar.mem_cycleCurve_iff.mp hz
    mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, huv, hz⟩)
  have hU_disj_Γ : Disjoint U Γ :=
    Set.disjoint_left.mpr fun _ hzU hzΓ ↦ connectedComponentIn_subset _ _ hzU (hΓ_sub hzΓ)
  have hU_out : U ⊆ TauCeti.jordanOutside Γ :=
    (hJ.subset_jordanInside_or_jordanOutside isPreconnected_connectedComponentIn
      hU_disj_Γ).resolve_left fun hU_in ↦ hunbdd (hJ.isBounded_jordanInside.subset hU_in)
  have hdisj_cl := ((TauCeti.disjoint_jordanInside_jordanOutside Γ).symm.mono_left
    hU_out).closure_left hJ.isOpen_jordanInside
  exact Set.disjoint_left.mp hdisj_cl (hcl x) (hC.vertex_mem_jordanInside_of_notMem hx)

private lemma isVertexConnected_two_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff_card]; refine ⟨by decide, fun v ↦ (connected_iff _).mpr
    ⟨fun a b ↦ if hab : a = b then hab ▸ .refl _ else Adj.reachable fun e ↦ hab (Subtype.ext e),
      ⟨if hv : (1 : Fin 4) ≠ v then ⟨1, hv⟩ else ⟨0, fun h0 ↦ hv (by rw [← h0]; decide)⟩⟩⟩⟩

private lemma isVertexConnected_two_completeBipartiteGraph_fin2_fin3 :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff_card]; refine ⟨by decide, fun v ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, (Sum.inl i₀ : Fin 2 ⊕ Fin 3) ≠ v := by
    rcases v with i | _; · exact ⟨i + 1, fun h ↦ by have := Sum.inl.inj h; fin_cases i <;> simp_all⟩
    · exact ⟨0, Sum.inl_ne_inr⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, (Sum.inr j₀ : Fin 2 ⊕ Fin 3) ≠ v := by
    rcases v with _ | j; · exact ⟨0, Sum.inr_ne_inl⟩
    · exact ⟨j + 1, fun h ↦ by have := Sum.inr.inj h; fin_cases j <;> simp_all⟩
  let base : ({v}ᶜ : Set (Fin 2 ⊕ Fin 3)) := ⟨Sum.inl i₀, hi₀⟩
  let mid : ({v}ᶜ : Set (Fin 2 ⊕ Fin 3)) := ⟨Sum.inr j₀, hj₀⟩
  have hreach : ∀ u : ({v}ᶜ : Set (Fin 2 ⊕ Fin 3)),
      ((completeBipartiteGraph (Fin 2) (Fin 3)).induce ({v}ᶜ : Set (Fin 2 ⊕ Fin 3))).Reachable
        base u := fun ⟨w, hw⟩ ↦ by
    rcases w with i | _
    · exact (Adj.reachable (u := base) (v := mid) (Or.inl ⟨rfl, rfl⟩)).trans
        (Adj.reachable (u := mid) (v := ⟨Sum.inl i, hw⟩) (Or.inr ⟨rfl, rfl⟩))
    · exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)
  exact (connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨base⟩⟩

/-- **Non-outerplanarity of $K_4$**: `completeGraph (Fin 4)` is not topologically outerplanar. -/
theorem not_isTopologicallyOuterplanar_completeGraph_fin4 :
    ¬ IsTopologicallyOuterplanar (completeGraph (Fin 4)) := by
  rintro ⟨ν, γ, hO⟩
  obtain ⟨C, hC, hmem⟩ :=
    exists_hamiltonian_isOuterCycleDrawing isVertexConnected_two_completeGraph_fin4 hO
  have hnodup : C.Nodup := hC.cycle.1
  have hlen : C.length = 4 := by
    have hcard : C.toFinset = (Finset.univ : Finset (Fin 4)) := by ext x; simp [hmem x]
    rw [← List.toFinset_card_of_nodup hnodup, hcard]; decide
  have hne : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length), i ≠ j → C[i] ≠ C[j] :=
    fun _ _ hij heq ↦ hij (Fin.val_eq_of_eq ((List.nodup_iff_injective_get.mp hnodup) heq))
  obtain ⟨x, hx1, hx2⟩ := hC.exists_mem_support_of_alternating
    (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide) (by omega)
    (Walk.cons (hne (by omega) (by omega) (by decide)) Walk.nil)
    (Walk.cons (hne (by omega) (by omega) (by decide)) Walk.nil)
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with heq | heq <;>
    exact hne (by omega) (by omega) (by decide) heq

/-- **Non-outerplanarity of $K_{2,3}$**: `completeBipartiteGraph (Fin 2) (Fin 3)` is not
topologically outerplanar. -/
theorem not_isTopologicallyOuterplanar_completeBipartiteGraph_fin2_fin3 :
    ¬ IsTopologicallyOuterplanar (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  have hflip : ∀ {u v : Fin 2 ⊕ Fin 3},
      (completeBipartiteGraph (Fin 2) (Fin 3)).Adj u v → Sum.isLeft u ≠ Sum.isLeft v := by
    rintro (_ | _) (_ | _) (⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩) <;> simp
  rintro ⟨ν, γ, hO⟩
  obtain ⟨C, hC, hmem⟩ := exists_hamiltonian_isOuterCycleDrawing
    isVertexConnected_two_completeBipartiteGraph_fin2_fin3 hO
  have hlen : C.length = 5 := by
    have hcard : C.toFinset = (Finset.univ : Finset (Fin 2 ⊕ Fin 3)) := by ext x; simp [hmem x]
    rw [← List.toFinset_card_of_nodup hC.cycle.1, hcard]; decide
  match C, hlen, hC.cycle.2.2 with
  | [v₀, v₁, v₂, v₃, v₄], _, hadj =>
    have h01 : v₀.isLeft ≠ v₁.isLeft := hflip (hadj 0 (by simp))
    have h12 : v₁.isLeft ≠ v₂.isLeft := hflip (hadj 1 (by simp))
    have h23 : v₂.isLeft ≠ v₃.isLeft := hflip (hadj 2 (by simp))
    have h34 : v₃.isLeft ≠ v₄.isLeft := hflip (hadj 3 (by simp))
    have h40 : v₄.isLeft ≠ v₀.isLeft := hflip (by simpa using hadj 4 (by simp))
    revert h01 h12 h23 h34 h40
    generalize v₀.isLeft = b₀; generalize v₁.isLeft = b₁
    generalize v₂.isLeft = b₂; generalize v₃.isLeft = b₃; generalize v₄.isLeft = b₄
    cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide

/-- Every topologically outerplanar simple graph is outerplanar (`SimpleGraph.IsOuterplanar`). -/
theorem IsTopologicallyOuterplanar.isOuterplanar {G : SimpleGraph V}
    (hG : IsTopologicallyOuterplanar G) : G.IsOuterplanar :=
  (isOuterplanar_iff_not_isTopologicalMinor G).mpr
    ⟨fun h4 ↦ not_isTopologicallyOuterplanar_completeGraph_fin4 (hG.of_isTopologicalMinor h4),
      fun h23 ↦ not_isTopologicallyOuterplanar_completeBipartiteGraph_fin2_fin3
        (hG.of_isTopologicalMinor h23)⟩
end ForbiddenMinors

/-! ### 4. Chartrand–Harary Characterization and Outerplanar Edge Bound -/

section ChartrandHarary
variable {V : Type*}

private lemma isTopologicallyOuterplanar_of_coneGraph_isTopologicallyPlanar [Finite V]
    {G : SimpleGraph V} (hA : G.coneGraph.IsTopologicallyPlanar) :
    IsTopologicallyOuterplanar G := by
  obtain ⟨ν', γ', hD'⟩ := isTopologicallyPlanar_iff.mp hA
  let z_inf : ℂ := ν' none; let Φ : ℂ → ℂ := fun z ↦ (z - z_inf)⁻¹
  have hΦ_inj : InjOn Φ {z : ℂ | z ≠ z_inf} := fun _ _ _ _ heq ↦ sub_left_injective (inv_inj.mp heq)
  have hν'_ne : ∀ v : V, ν' (some v) ≠ z_inf :=
    fun v ↦ hD'.injective_vertex.ne (Option.some_ne_none v)
  have hc : ∀ {u v : V}, G.Adj u v → G.coneGraph.Adj (some u) (some v) := fun h ↦ h
  have hγ'_ne : ∀ {u v : V} (h : G.Adj u v) (t : unitInterval), γ' (hc h) t ≠ z_inf :=
    fun h t heq ↦ hD'.vertex_notMem_range (hc h)
      (Option.some_ne_none _).symm (Option.some_ne_none _).symm ⟨t, heq⟩
  let ν : V → ℂ := fun v ↦ Φ (ν' (some v))
  let γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v) := fun u v h ↦
    ⟨⟨fun t ↦ Φ (γ' (hc h) t), ((γ' (hc h)).continuous.sub continuous_const).inv₀
        fun t ↦ sub_ne_zero.mpr (hγ'_ne h t)⟩,
      by change Φ (γ' (hc h) 0) = Φ (ν' (some u)); rw [(γ' (hc h)).source],
      by change Φ (γ' (hc h) 1) = Φ (ν' (some v)); rw [(γ' (hc h)).target]⟩
  have hD : G.IsPlanarDrawing ν γ := isPlanarDrawing_iff.mpr
    ⟨fun u v huv ↦ Option.some.inj (hD'.injective_vertex (hΦ_inj (hν'_ne u) (hν'_ne v) huv)),
      fun _ _ h s t hst ↦ hD'.injective_arc (hc h) (hΦ_inj (hγ'_ne h s) (hγ'_ne h t) hst),
      fun _ _ h ↦ by
        change range (Φ ∘ γ' (hc h).symm) = range (Φ ∘ γ' (hc h))
        rw [range_comp, range_comp, hD'.range_symm (hc h)],
      fun _ _ h w ⟨t, ht, htw⟩ ↦ hD'.vertex_notMem_image_Ioo (hc h) (some w)
        ⟨t, ht, hΦ_inj (hγ'_ne h t) (hν'_ne w) htw⟩,
      fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦ Set.disjoint_left.mpr fun _ ⟨s, hs, hzs⟩ ⟨t, ht, hzt⟩ ↦ by
        have hne' : s((some u₁ : Option V), some v₁) ≠ s(some u₂, some v₂) := fun heq ↦ hne <| by
          rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
            [rw [Option.some.inj e1, Option.some.inj e2];
             rw [Option.some.inj e1, Option.some.inj e2, Sym2.eq_swap]]
        exact Set.disjoint_left.mp (hD'.disjoint_image_Ioo (hc h₁) (hc h₂) hne')
          ⟨s, hs, rfl⟩ ⟨t, ht, (hΦ_inj (hγ'_ne h₁ s) (hγ'_ne h₂ t) (hzs.trans hzt.symm)).symm⟩⟩
  let K : Set ℂ := planarDrawingSet G ν γ
  obtain ⟨R₀, hR₀⟩ := (isCompact_planarDrawingSet (G := G) (ν := ν) (γ := γ)).isBounded
    |>.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hK_le : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦
    (mem_closedBall_zero_iff.mp (hR₀ hz)).trans (le_max_left R₀ 1)
  let z₀ : ℂ := ((R + 1 : ℝ) : ℂ)
  have hz₀_gt : R < ‖z₀‖ := by
    dsimp [z₀]; rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  let U : Set ℂ := connectedComponentIn Kᶜ z₀
  have hJsph := TauCeti.isJordanCurve_sphere 0 hR_pos
  have hmem_ext : ∀ {w : ℂ}, R < ‖w‖ → w ∈ TauCeti.jordanOutside (sphere (0 : ℂ) R) :=
    fun hw ↦ (TauCeti.mem_jordanOutside_sphere_iff hR_pos.le).mpr (by simpa using hw)
  have hE_compl : TauCeti.jordanOutside (sphere (0 : ℂ) R) ⊆ Kᶜ := fun w hw hwK ↦ by
    have hw' := (TauCeti.mem_jordanOutside_sphere_iff hR_pos.le).mp hw
    rw [sub_zero] at hw'; exact not_lt_of_ge (hK_le w hwK) hw'
  have hE_sub : TauCeti.jordanOutside (sphere (0 : ℂ) R) ⊆ U :=
    hJsph.isConnected_jordanOutside.isPreconnected.subset_connectedComponentIn
      (hmem_ext hz₀_gt) hE_compl
  refine ⟨ν, γ, hD, z₀, fun hzK ↦ not_lt_of_ge (hK_le z₀ hzK) hz₀_gt,
    fun hbdd ↦ hJsph.not_isBounded_jordanOutside (hbdd.subset hE_sub), fun v ↦ ?_⟩
  let hv : G.coneGraph.Adj none (some v) := coneGraph_adj_none_some G v
  let α : _root_.Path z_inf (ν' (some v)) := γ' hv
  have hα_ne : ∀ {t : unitInterval}, (0 : ℝ) < (t : ℝ) → α t ≠ z_inf := fun ht0 heq ↦
    ht0.ne' (congrArg Subtype.val (hD'.injective_arc hv (heq.trans α.source.symm)))
  have hΦα_notK : ∀ {t : unitInterval}, t ∈ Ioo (0 : unitInterval) 1 → Φ (α t) ∉ K := by
    intro t ht hzK; rcases mem_planarDrawingSet_iff.mp hzK with ⟨w, hw⟩ | ⟨a, b, hab, s, hs⟩
    · exact hD'.vertex_notMem_image_Ioo hv (some w) ⟨t, ht, hΦ_inj (hα_ne ht.1) (hν'_ne w) hw.symm⟩
    · have hne_e : s((none : Option V), some v) ≠ s(some a, some b) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨e1, _⟩ | ⟨e1, _⟩ <;> cases e1
      exact Set.disjoint_left.mp (hD'.disjoint_image_Ioo_range_of_ne hv (hc hab) hne_e)
        ⟨t, ht, rfl⟩ ⟨s, (hΦ_inj (hα_ne ht.1) (hγ'_ne hab s) hs.symm).symm⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (α.continuous.continuousAt (x := 0))
    (R + 1)⁻¹ (inv_pos.mpr (by linarith))
  let r₀ : ℝ := min (δ / 2) (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ_pos) (by norm_num)
  have hr₀_lt1 : r₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let t₀ : unitInterval := ⟨r₀, hr₀_pos.le, hr₀_lt1.le⟩
  have ht₀_dist : Dist.dist t₀ (0 : unitInterval) < δ := by
    change |r₀ - 0| < δ; rw [sub_zero, abs_of_pos hr₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hα_t₀_lt : ‖α t₀ - z_inf‖ < (R + 1)⁻¹ := by simpa [α.source, dist_eq_norm] using hδ ht₀_dist
  have hΦ_t₀_U : Φ (α t₀) ∈ U := hE_sub <| hmem_ext <| by
    change R < ‖(α t₀ - z_inf)⁻¹‖; rw [norm_inv]
    have hgt := (lt_inv_comm₀ (by linarith)
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hα_ne hr₀_pos)))).mpr hα_t₀_lt
    linarith
  have hIco_U : ∀ {t : unitInterval}, t₀ ≤ t → (t : ℝ) < 1 → Φ (α t) ∈ U := fun {t} ht₀t ht1 ↦ by
    have hcont_on : ContinuousOn (Φ ∘ α) (Icc t₀ t) :=
      ContinuousOn.inv₀ ((α.continuous.sub continuous_const).continuousOn)
        fun s hs ↦ sub_ne_zero.mpr (hα_ne (lt_of_lt_of_le hr₀_pos hs.1))
    have hsub_K : (Φ ∘ α) '' Icc t₀ t ⊆ Kᶜ := by
      rintro _ ⟨s, hs, rfl⟩; exact hΦα_notK ⟨lt_of_lt_of_le hr₀_pos hs.1, lt_of_le_of_lt hs.2 ht1⟩
    have hmem_cc := (isPreconnected_Icc.image (Φ ∘ α) hcont_on).subset_connectedComponentIn
      ⟨t₀, ⟨le_rfl, ht₀t⟩, rfl⟩ hsub_K ⟨t, ⟨ht₀t, le_rfl⟩, rfl⟩
    change Φ (α t) ∈ connectedComponentIn Kᶜ (Φ (α t₀)) at hmem_cc
    rwa [← connectedComponentIn_eq hΦ_t₀_U] at hmem_cc
  have hcont_one : ContinuousAt (Φ ∘ α) 1 :=
    ContinuousAt.comp ((continuousAt_id.sub continuousAt_const).inv₀
      (sub_ne_zero.mpr (by rw [α.target]; exact hν'_ne v))) α.continuous.continuousAt
  rw [Metric.mem_closure_iff]; intro ε hε'
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_one ε hε'
  let s_val : ℝ := max r₀ (1 - min (η / 2) (1 / 2))
  have hm_pos : 0 < min (η / 2) (1 / 2 : ℝ) := lt_min (half_pos hη_pos) (by norm_num)
  have hs1_lt : s_val < 1 := max_lt hr₀_lt1 (by linarith)
  let s : unitInterval := ⟨s_val, le_trans hr₀_pos.le (le_max_left _ _), hs1_lt.le⟩
  have hs_dist : Dist.dist s (1 : unitInterval) < η := by
    change |s_val - 1| < η; rw [abs_of_neg (by linarith)]
    linarith [le_max_right r₀ (1 - min (η / 2) (1 / 2)), min_le_left (η / 2) (1 / 2)]
  refine ⟨Φ (α s), hIco_U (show r₀ ≤ s_val from le_max_left _ _) hs1_lt, ?_⟩
  rw [_root_.dist_comm]; have htarget : (Φ ∘ α) 1 = ν v := by change Φ (α 1) = ν v; rw [α.target]
  simpa [htarget] using hη hs_dist

/-- **Chartrand–Harary theorem**: for finite `G`, topological outerplanarity, topological
planarity of `G.coneGraph`, Wagner planarity of `G.coneGraph`, and outerplanarity
(`SimpleGraph.IsOuterplanar`) are equivalent. -/
theorem tfae_isTopologicallyOuterplanar [Finite V] (G : SimpleGraph V) :
    List.TFAE [IsTopologicallyOuterplanar G, G.coneGraph.IsTopologicallyPlanar,
      G.coneGraph.IsWagnerPlanar, G.IsOuterplanar] := by
  tfae_have 1 → 4 := IsTopologicallyOuterplanar.isOuterplanar
  tfae_have 3 ↔ 4 := coneGraph_isWagnerPlanar_iff_isOuterplanar
  tfae_have 2 ↔ 3 := isTopologicallyPlanar_iff_isWagnerPlanar G.coneGraph
  tfae_have 2 → 1 := isTopologicallyOuterplanar_of_coneGraph_isTopologicallyPlanar
  tfae_finish

/-- For finite simple graphs, topological outerplanarity is equivalent to
`SimpleGraph.IsOuterplanar`. -/
theorem isTopologicallyOuterplanar_iff_isOuterplanar [Finite V] {G : SimpleGraph V} :
    IsTopologicallyOuterplanar G ↔ G.IsOuterplanar :=
  (tfae_isTopologicallyOuterplanar G).out 1 4

/-- For finite simple graphs, topological outerplanarity is equivalent to topological planarity
of `G.coneGraph`. -/
theorem isTopologicallyOuterplanar_iff_coneGraph_isTopologicallyPlanar [Finite V]
    {G : SimpleGraph V} : IsTopologicallyOuterplanar G ↔ G.coneGraph.IsTopologicallyPlanar :=
  (tfae_isTopologicallyOuterplanar G).out 1 2

/-- For finite simple graphs, topological planarity of `G.coneGraph` is equivalent to
`SimpleGraph.IsOuterplanar`. -/
theorem coneGraph_isTopologicallyPlanar_iff_isOuterplanar [Finite V] {G : SimpleGraph V} :
    G.coneGraph.IsTopologicallyPlanar ↔ G.IsOuterplanar :=
  (tfae_isTopologicallyOuterplanar G).out 2 4

/-- **Outerplanar edge bound**: every finite topologically outerplanar simple graph `G` on at least
`2` vertices satisfies `G.edgeSet.ncard + 3 ≤ 2 * Nat.card V`. -/
theorem IsTopologicallyOuterplanar.ncard_edgeSet_add_three_le [Finite V] {G : SimpleGraph V}
    (hG : IsTopologicallyOuterplanar G) (hV : 2 ≤ Nat.card V) :
    G.edgeSet.ncard + 3 ≤ 2 * Nat.card V := by
  have : Fintype V := Fintype.ofFinite V
  have hA : G.coneGraph.IsTopologicallyPlanar :=
    isTopologicallyOuterplanar_iff_coneGraph_isTopologicallyPlanar.mp hG
  have hcard : Nat.card (Option V) = Nat.card V + 1 := by simp [Nat.card_eq_fintype_card]
  have hle := hA.ncard_edgeSet_add_six_le (by omega)
  rw [ncard_edgeSet_coneGraph_of_finite, hcard] at hle; omega

/-- **Outerplanar edge bound (forbidden-minor form)**: every finite outerplanar simple graph
`G` on at least `2` vertices satisfies `G.edgeSet.ncard + 3 ≤ 2 * Nat.card V`. -/
theorem IsOuterplanar.ncard_edgeSet_add_three_le_of_finite [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hV : 2 ≤ Nat.card V) : G.edgeSet.ncard + 3 ≤ 2 * Nat.card V :=
  (isTopologicallyOuterplanar_iff_isOuterplanar.mpr hG).ncard_edgeSet_add_three_le hV
end ChartrandHarary

/-! ### 5. Root-Avoiding Degree-Two Vertices and Two-Degeneracy -/

section TwoDegeneracy
universe u

private lemma ncard_neighborSet_le_two_of_hamiltonian_arc {V : Type u} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {C : List V} (hC : ChenYuPlanar.IsOuterCycleDrawing G ν γ C) (hmem : ∀ v : V, v ∈ C)
    {m : ℕ} (hm2 : 2 ≤ m) (hmn : m < C.length) (h0m : G.Adj (C[0]'(by omega)) (C[m]'hmn)) :
    ∃ a : V, a ≠ C[0]'(by omega) ∧ a ≠ C[m]'hmn ∧ (G.neighborSet a).ncard ≤ 2 := by
  classical
  have hnodup : C.Nodup := hC.cycle.1
  have hne : ∀ {r s : ℕ} (hr : r < C.length) (hs : s < C.length), r ≠ s → C[r] ≠ C[s] :=
    fun _ _ hrs heq ↦ hrs (Fin.val_eq_of_eq ((List.nodup_iff_injective_get.mp hnodup) heq))
  let S : Finset (Fin C.length × Fin C.length) := Finset.univ.filter fun p ↦
    p.1.val + 2 ≤ p.2.val ∧ p.2.val ≤ m ∧ G.Adj C[p.1.val] C[p.2.val]
  obtain ⟨⟨i, k⟩, hikS, hmin⟩ := S.exists_min_image (fun p ↦ p.2.val - p.1.val)
    ⟨(⟨0, by omega⟩, ⟨m, hmn⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, le_rfl, h0m⟩⟩
  obtain ⟨_, hik2, hkm, hadj_ik⟩ := Finset.mem_filter.mp hikS
  dsimp only at hik2 hkm hadj_ik
  have hi1_lt : i.val + 1 < C.length := by omega
  have hi2_lt : i.val + 2 < C.length := by omega
  let a : V := C[i.val + 1]'hi1_lt
  refine ⟨a, hne hi1_lt (by omega) (by omega), hne hi1_lt hmn (by omega), ?_⟩
  have hsub : G.neighborSet a ⊆ {C[i.val], C[i.val + 2]'hi2_lt} := by
    intro z hz; obtain ⟨l, hl_lt, rfl⟩ := List.getElem_of_mem (hmem z)
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]; by_contra hnot; push Not at hnot
    have hl_ne_i : l ≠ i.val := fun e ↦ hnot.1 (by congr 1)
    have hl_ne_i1 : l ≠ i.val + 1 := fun e ↦ hz.ne' (by congr 1)
    have hl_ne_i2 : l ≠ i.val + 2 := fun e ↦ hnot.2 (by congr 1)
    have hno_cross : ∀ {r₁ r₂ r₃ r₄ : ℕ} (h12 : r₁ < r₂) (h23 : r₂ < r₃) (h34 : r₃ < r₄)
        (h4 : r₄ < C.length), G.Adj (C[r₁]'(by omega)) (C[r₃]'(by omega)) →
        G.Adj (C[r₂]'(by omega)) (C[r₄]'h4) → False := fun h12 h23 h34 h4 ha₁ ha₂ ↦ by
      obtain ⟨w, hw1, hw2⟩ := hC.exists_mem_support_of_alternating h12 h23 h34 h4
        (Walk.cons ha₁ Walk.nil) (Walk.cons ha₂ Walk.nil)
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with heq | heq <;>
        exact hne (by omega) (by omega) (by omega) heq
    by_cases hli : l < i.val
    · exact hno_cross hli (by omega) (by omega) k.isLt hz.symm hadj_ik
    · by_cases hkl : k.val < l
      · exact hno_cross (by omega) (by omega) hkl hl_lt hadj_ik hz
      · have hle_span := hmin (⟨i.val + 1, hi1_lt⟩, ⟨l, hl_lt⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, hz⟩)
        dsimp only at hle_span; omega
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))

private lemma exists_ncard_neighborSet_le_two_avoiding_edge {V : Type u} [Finite V]
    {G : SimpleGraph V} (hG : G.IsOuterplanar) (h2 : G.IsVertexConnected 2) {x y : V}
    (hxy : G.Adj x y) : ∃ a : V, a ≠ x ∧ a ≠ y ∧ (G.neighborSet a).ncard ≤ 2 := by
  obtain ⟨ν, γ, hO⟩ := isTopologicallyOuterplanar_iff_isOuterplanar.mpr hG
  obtain ⟨C₀, hC₀, hmem₀⟩ := exists_hamiltonian_isOuterCycleDrawing h2 hO
  obtain ⟨idx, hidx, hx_eq⟩ := List.getElem_of_mem (hmem₀ x)
  let C₁ := C₀.rotate idx
  have hC₁ : ChenYuPlanar.IsOuterCycleDrawing G ν γ C₁ := hC₀.rotate idx
  have hmem₁ : ∀ v : V, v ∈ C₁ := fun v ↦ List.mem_rotate.mpr (hmem₀ v)
  have hlen₁ : 3 ≤ C₁.length := hC₁.cycle.2.1
  have hC₁_0 : C₁[0]'(by omega) = x := by
    simp only [C₁, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hidx, hx_eq]
  obtain ⟨m, hm_lt, hy_eq⟩ := List.getElem_of_mem (hmem₁ y)
  have hm_ne0 : m ≠ 0 := fun e ↦ hxy.ne (hC₁_0 ▸ e ▸ hy_eq)
  by_cases hm2 : 2 ≤ m
  · obtain ⟨a, ha0, ham, hdeg⟩ := ncard_neighborSet_le_two_of_hamiltonian_arc hC₁ hmem₁ hm2 hm_lt
      (by rwa [hC₁_0, hy_eq])
    exact ⟨a, hC₁_0 ▸ ha0, hy_eq ▸ ham, hdeg⟩
  · have hm1 : m = 1 := by omega
    let C₂ := C₁.rotate 1
    have hC₂ : ChenYuPlanar.IsOuterCycleDrawing G ν γ C₂ := hC₁.rotate 1
    have hlen₂ : C₂.length = C₁.length := List.length_rotate C₁ 1
    have hC₂_0 : C₂[0]'(by omega) = y := by
      simp only [C₂, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt (by omega : 1 < C₁.length)]
      exact hm1 ▸ hy_eq
    have hC₂_last : C₂[C₂.length - 1]'(by omega) = x := by
      simp only [C₂, List.getElem_rotate, hlen₂, show C₁.length - 1 + 1 = C₁.length by omega,
        Nat.mod_self, hC₁_0]
    obtain ⟨a, ha0, ham, hdeg⟩ := ncard_neighborSet_le_two_of_hamiltonian_arc hC₂
      (fun v ↦ List.mem_rotate.mpr (hmem₁ v)) (m := C₂.length - 1) (by omega) (by omega)
      (by rw [hC₂_0, hC₂_last]; exact hxy.symm)
    exact ⟨a, hC₂_last ▸ ham, hC₂_0 ▸ ha0, hdeg⟩

private lemma exists_ncard_neighborSet_le_two_avoiding {V : Type u} [Finite V]
    {G : SimpleGraph V} (hG : G.IsOuterplanar) (hV : 2 ≤ Nat.card V) (c : V) :
    ∃ a : V, a ≠ c ∧ (G.neighborSet a).ncard ≤ 2 := by
  suffices h : ∀ (n : ℕ) (W : Type u) [Finite W] (H : SimpleGraph W),
      Nat.card W = n → 2 ≤ n → H.IsOuterplanar → ∀ c : W,
      ∃ a : W, a ≠ c ∧ (H.neighborSet a).ncard ≤ 2 from h (Nat.card V) V G rfl hV hG c
  intro n; refine Nat.strongRecOn n fun n ih W _ H hn h2n hWH c ↦ ?_
  have : Fintype W := Fintype.ofFinite W; classical
  have hcard_eq : Fintype.card W = n := by rw [← Nat.card_eq_fintype_card, hn]
  have hind_step : ∀ {S : Set W} {p q z : W}, p ∈ S → q ∈ S → p ≠ q → z ∉ S →
      (∀ w ∈ S, w ≠ p → w ≠ c ∧ H.neighborSet w ⊆ S) →
      ∃ a : W, a ≠ c ∧ (H.neighborSet a).ncard ≤ 2 := fun {S p q z} hp hq hpq hz hcl ↦ by
    have hge : 2 ≤ Nat.card S := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_pair hpq]
      exact Set.ncard_le_ncard (pair_subset hp hq) (Set.toFinite S)
    have hlt : Nat.card S < n := by
      rw [Nat.card_coe_set_eq, ← hn, ← Set.ncard_univ]
      exact Set.ncard_lt_ncard (ssubset_univ_iff.mpr fun e ↦ hz (e ▸ mem_univ z)) (Set.toFinite _)
    obtain ⟨a', ha'p, hdegS⟩ :=
      ih _ hlt S (H.induce S) rfl hge (hWH.of_isMinor (isMinor_induce H S)) ⟨p, hp⟩
    obtain ⟨ha'c, hnb⟩ := hcl a'.1 a'.2 fun e ↦ ha'p (Subtype.ext e)
    have hsub_nb : H.neighborSet a'.1 ⊆ Subtype.val '' (H.induce S).neighborSet a' :=
      fun w hw ↦ ⟨⟨w, hnb hw⟩, hw, rfl⟩
    exact ⟨a'.1, ha'c, ((Set.ncard_le_ncard hsub_nb (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite _))).trans hdegS⟩
  by_cases hn2 : n = 2
  · obtain ⟨a, hac⟩ := Fintype.exists_ne_of_one_lt_card (by omega) c
    have hlt := H.degree_lt_card_verts a
    exact ⟨a, hac, by rw [ncard_neighborSet]; omega⟩
  · by_cases hconn : H.Connected
    · by_cases h2H : H.IsVertexConnected 2
      · have hdeg2 : 2 ≤ H.degree c := h2H.two_le_degree_of_two c
        obtain ⟨x, hcx⟩ := Finset.card_pos.mp (by change 0 < H.degree c; omega)
        obtain ⟨a, hac, _, hdeg⟩ := exists_ncard_neighborSet_le_two_avoiding_edge hWH h2H
          ((mem_neighborFinset _ _ _).mp hcx)
        exact ⟨a, hac, hdeg⟩
      · rw [isVertexConnected_two_iff_card] at h2H; push Not at h2H
        obtain ⟨v, hdisc⟩ := h2H (by omega)
        let U : Set W := ({v}ᶜ : Set W)
        obtain ⟨z₀, hzv⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
        have hnot_pre : ¬ (H.induce U).Preconnected := fun hpre ↦
          hdisc ((connected_iff _).mpr ⟨hpre, ⟨⟨z₀, hzv⟩⟩⟩)
        simp only [Preconnected, not_forall] at hnot_pre; obtain ⟨u₁, u₂, hnr⟩ := hnot_pre
        let comp : U → Set W := fun u ↦ {w : W | ∃ hw : w ∈ U, (H.induce U).Reachable u ⟨w, hw⟩}
        have hdisj : Disjoint (comp u₁) (comp u₂) :=
          Set.disjoint_left.mpr fun _ ⟨_, hr₁⟩ ⟨_, hr₂⟩ ↦ hnr (hr₁.trans hr₂.symm)
        obtain ⟨u₀, u₀', hdisj', hcA⟩ : ∃ u₀ u₀' : U, Disjoint (comp u₀) (comp u₀') ∧
            c ∉ comp u₀ :=
          if hc₁ : c ∈ comp u₁ then
            ⟨u₂, u₁, hdisj.symm, fun hc₂ ↦ Set.disjoint_left.mp hdisj hc₁ hc₂⟩
          else ⟨u₁, u₂, hdisj, hc₁⟩
        exact hind_step (S := insert v (comp u₀)) (Set.mem_insert v _)
          (Set.mem_insert_of_mem v ⟨u₀.2, .refl _⟩) (Ne.symm u₀.2)
          (z := u₀'.1) (fun hm ↦ hm.elim u₀'.2
            fun huA ↦ Set.disjoint_left.mp hdisj' huA ⟨u₀'.2, .refl _⟩)
          fun w hw hwv ↦
            have hwA : w ∈ comp u₀ := hw.resolve_left hwv
            ⟨fun e ↦ hcA (e ▸ hwA), fun z hz ↦
              if hzv : z = v then by rw [hzv]; exact Set.mem_insert v (comp u₀)
              else Set.mem_insert_of_mem v
                ⟨hzv, hwA.2.trans (Adj.reachable (G := H.induce U) hz)⟩⟩
    · have hnot_pre : ¬ H.Preconnected := fun hpre ↦ hconn ((connected_iff _).mpr ⟨hpre, ⟨c⟩⟩)
      simp only [Preconnected, not_forall] at hnot_pre; obtain ⟨w₁, w₂, hnr⟩ := hnot_pre
      obtain ⟨u, hcu⟩ : ∃ u : W, ¬ H.Reachable c u :=
        if hcw₁ : H.Reachable c w₁ then ⟨w₂, fun hcw₂ ↦ hnr (hcw₁.symm.trans hcw₂)⟩ else ⟨w₁, hcw₁⟩
      let K : Set W := {w : W | H.Reachable u w}
      have huK : u ∈ K := Reachable.refl u
      have hcK : c ∉ K := fun huc ↦ hcu huc.symm
      by_cases hsing : ∀ w ∈ K, w = u
      · have hempty : H.neighborSet u = ∅ := eq_empty_iff_forall_notMem.mpr
          fun z hz ↦ hz.ne' (hsing z hz.reachable)
        exact ⟨u, fun e ↦ hcK (e ▸ huK), by simp [hempty]⟩
      · push Not at hsing; obtain ⟨v, hvK, hvu⟩ := hsing
        exact hind_step huK hvK hvu.symm hcK
          fun w hw _ ↦ ⟨fun e ↦ hcK (e ▸ hw), fun z hz ↦ hw.trans hz.reachable⟩

/-- **Root-avoiding degree-two vertex (edge form)**: in any finite `2`-vertex-connected
outerplanar simple graph `G`, for every `G.Adj x y`, there exists `a ∉ {x, y}` with
`G.degree a ≤ 2`. -/
theorem IsOuterplanar.exists_degree_le_two_avoiding_edge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsOuterplanar)
    (h2 : G.IsVertexConnected 2) {x y : V} (hxy : G.Adj x y) :
    ∃ a : V, a ≠ x ∧ a ≠ y ∧ G.degree a ≤ 2 :=
  let ⟨a, hx, hy, hd⟩ := exists_ncard_neighborSet_le_two_avoiding_edge hG h2 hxy
  ⟨a, hx, hy, ncard_neighborSet G a ▸ hd⟩

/-- **Root-avoiding degree-two vertex**: for every finite outerplanar simple graph `G` with
`2 ≤ Nat.card V` and every `c : V`, there exists `a ≠ c` with `G.degree a ≤ 2`. -/
theorem IsOuterplanar.exists_degree_le_two_avoiding {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsOuterplanar)
    (hV : 2 ≤ Nat.card V) (c : V) : ∃ a : V, a ≠ c ∧ G.degree a ≤ 2 :=
  let ⟨a, hc, hd⟩ := exists_ncard_neighborSet_le_two_avoiding hG hV c
  ⟨a, hc, ncard_neighborSet G a ▸ hd⟩

/-- **Root-avoiding degree-two vertex (topological form)**: for every finite topologically
outerplanar `G` with `2 ≤ Nat.card V` and `c : V`, there exists `a ≠ c` with `G.degree a ≤ 2`. -/
theorem IsTopologicallyOuterplanar.exists_degree_le_two_avoiding {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTopologicallyOuterplanar G)
    (hV : 2 ≤ Nat.card V) (c : V) : ∃ a : V, a ≠ c ∧ G.degree a ≤ 2 :=
  IsOuterplanar.exists_degree_le_two_avoiding hG.isOuterplanar hV c

/-- **Two-subgraph-degeneracy of outerplanar graphs**: every outerplanar simple graph
(on an arbitrary vertex type `V`) is `2`-subgraph-degenerate. -/
theorem IsOuterplanar.isSubgraphDegenerate_two {V : Type*} {G : SimpleGraph V}
    (hG : G.IsOuterplanar) : G.IsSubgraphDegenerate 2 := by
  intro S hSfin ⟨c, hc⟩; have : Finite S := hSfin
  by_cases hcard : 2 ≤ Nat.card S
  · obtain ⟨a, _, hdeg⟩ :=
      exists_ncard_neighborSet_le_two_avoiding (hG.of_isMinor (isMinor_induce G S)) hcard ⟨c, hc⟩
    have himg : Subtype.val '' (G.induce S).neighborSet a = {w ∈ S | G.Adj a.1 w} := by
      ext w; exact ⟨fun ⟨⟨_, hw⟩, h, rfl⟩ ↦ ⟨hw, h⟩, fun ⟨hw, h⟩ ↦ ⟨⟨w, hw⟩, h, rfl⟩⟩
    exact ⟨a.1, a.2, by rwa [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]⟩
  · have : Fintype S := hSfin.fintype
    have hsub : Subsingleton S :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    have hempty : {w ∈ S | G.Adj c w} = ∅ := eq_empty_iff_forall_notMem.mpr
      fun w ⟨hwS, hadj⟩ ↦ hadj.ne (congrArg Subtype.val (hsub.elim ⟨c, hc⟩ ⟨w, hwS⟩))
    exact ⟨c, hc, by simp [hempty]⟩

/-- Every finite outerplanar simple graph is `2`-degenerate. -/
theorem IsOuterplanar.isDegenerate_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) : G.IsDegenerate 2 :=
  (IsOuterplanar.isSubgraphDegenerate_two hG).isDegenerate

/-- Every outerplanar simple graph has degeneracy at most `2`. -/
theorem IsOuterplanar.degeneracy_le_two {V : Type*} {G : SimpleGraph V}
    (hG : G.IsOuterplanar) : G.degeneracy ≤ 2 :=
  (IsOuterplanar.isSubgraphDegenerate_two hG).degeneracy_le

/-- Every finite outerplanar simple graph is `3`-colorable. -/
theorem IsOuterplanar.colorable_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsOuterplanar) : G.Colorable 3 :=
  (IsOuterplanar.isDegenerate_two hG).colorable_of_finite

/-- Every topologically outerplanar simple graph is `2`-subgraph-degenerate. -/
theorem IsTopologicallyOuterplanar.isSubgraphDegenerate_two {V : Type*} {G : SimpleGraph V}
    (hG : IsTopologicallyOuterplanar G) : G.IsSubgraphDegenerate 2 :=
  IsOuterplanar.isSubgraphDegenerate_two hG.isOuterplanar

/-- Every finite topologically outerplanar simple graph is `2`-degenerate. -/
theorem IsTopologicallyOuterplanar.isDegenerate_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsTopologicallyOuterplanar G) : G.IsDegenerate 2 :=
  hG.isSubgraphDegenerate_two.isDegenerate

/-- Every topologically outerplanar simple graph has degeneracy at most `2`. -/
theorem IsTopologicallyOuterplanar.degeneracy_le_two {V : Type*} {G : SimpleGraph V}
    (hG : IsTopologicallyOuterplanar G) : G.degeneracy ≤ 2 :=
  hG.isSubgraphDegenerate_two.degeneracy_le

/-- Every finite topologically outerplanar simple graph is `3`-colorable. -/
theorem IsTopologicallyOuterplanar.colorable_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsTopologicallyOuterplanar G) : G.Colorable 3 := hG.isDegenerate_two.colorable_of_finite
end TwoDegeneracy

/-! ### 6. Positive and Separating Witnesses for Outerplanarity -/

section Witnesses
variable {V : Type*}

/-- Every cycle graph `cycleGraph n` ($C_n$) is topologically outerplanar. -/
theorem isTopologicallyOuterplanar_cycleGraph (n : ℕ) :
    IsTopologicallyOuterplanar (cycleGraph n) :=
  isTopologicallyOuterplanar_iff_isOuterplanar.mpr (isOuterplanar_cycleGraph n)

/-- Every path graph `pathGraph n` ($P_n$) is topologically outerplanar. -/
theorem isTopologicallyOuterplanar_pathGraph (n : ℕ) :
    IsTopologicallyOuterplanar (pathGraph n) :=
  isTopologicallyOuterplanar_iff_isOuterplanar.mpr (isAcyclic_pathGraph n).isOuterplanar

/-- The complete graph $K_3$ (`completeGraph (Fin 3)`) is topologically outerplanar. -/
theorem isTopologicallyOuterplanar_completeGraph_fin3 :
    IsTopologicallyOuterplanar (completeGraph (Fin 3)) :=
  isTopologicallyOuterplanar_iff_isOuterplanar.mpr
    (isOuterplanar_of_card_le_three _ (by simp))

/-- $K_3$ attains the outerplanar edge bound $|E| + 3 = 2|V|$ (`3 + 3 = 2 * 3`). -/
theorem ncard_edgeSet_add_three_completeGraph_fin3 :
    (completeGraph (Fin 3)).edgeSet.ncard + 3 = 2 * Nat.card (Fin 3) := by
  rw [← (completeGraph (Fin 3)).coe_edgeFinset, Set.ncard_coe_finset, Nat.card_fin]; decide

/-- Positive `[Nontrivial]` witness on $K_3$: `completeGraph (Fin 3)` is topologically outerplanar,
`2`-degenerate, `3`-colorable, and attains $|E(K_3)| + 3 = 2|V(K_3)|$. -/
theorem outerplanar_witness_completeGraph_fin3 :
    IsTopologicallyOuterplanar (completeGraph (Fin 3)) ∧
    (completeGraph (Fin 3)).IsDegenerate 2 ∧ (completeGraph (Fin 3)).Colorable 3 ∧
    (completeGraph (Fin 3)).edgeSet.ncard + 3 = 2 * Nat.card (Fin 3) :=
  ⟨isTopologicallyOuterplanar_completeGraph_fin3,
    isTopologicallyOuterplanar_completeGraph_fin3.isDegenerate_two,
    isTopologicallyOuterplanar_completeGraph_fin3.colorable_three,
    ncard_edgeSet_add_three_completeGraph_fin3⟩

/-- Separating witness on $K_4$: `completeGraph (Fin 4)` is topologically planar, yet fails
topological outerplanarity, `2`-degeneracy, and the outerplanar edge bound. -/
theorem outerplanar_separation_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsTopologicallyPlanar ∧
    ¬ IsTopologicallyOuterplanar (completeGraph (Fin 4)) ∧
    ¬ (completeGraph (Fin 4)).IsDegenerate 2 ∧
    2 * Nat.card (Fin 4) < (completeGraph (Fin 4)).edgeSet.ncard + 3 := by
  refine ⟨isTopologicallyPlanar_completeGraph_fin4,
    not_isTopologicallyOuterplanar_completeGraph_fin4,
    degeneracy_witness_completeGraph_fin_four.2.2.1, ?_⟩
  rw [← (completeGraph (Fin 4)).coe_edgeFinset, Set.ncard_coe_finset, Nat.card_fin]; decide

/-- Separating witness on $K_{2,3}$: `completeBipartiteGraph (Fin 2) (Fin 3)` is topologically
planar, `2`-degenerate, and satisfies $|E| + 3 \le 2|V|$, yet is not topologically outerplanar. -/
theorem outerplanar_separation_completeBipartiteGraph_fin2_fin3 :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsTopologicallyPlanar ∧
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsDegenerate 2 ∧
    (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet.ncard + 3 ≤ 2 * Nat.card (Fin 2 ⊕ Fin 3) ∧
    ¬ IsTopologicallyOuterplanar (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  let : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj := fun a b ↦ by
    rcases a with _ | _ <;> rcases b with _ | _ <;>
      dsimp [completeBipartiteGraph] <;> infer_instance
  refine ⟨(isTopologicallyPlanar_iff_isWagnerPlanar _).mpr ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩, ?_, ?_,
    not_isTopologicallyOuterplanar_completeBipartiteGraph_fin2_fin3⟩
  · have hle := h5.ncard_edgeSet_le
    rw [← (completeGraph (Fin 5)).coe_edgeFinset, Set.ncard_coe_finset,
      ← (completeBipartiteGraph (Fin 2) (Fin 3)).coe_edgeFinset, Set.ncard_coe_finset] at hle
    exact absurd hle (by decide)
  · have hle := h33.card_le; have hc1 : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
    have hc2 : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by decide
    omega
  · rw [isDegenerate_iff_exists_equiv_fin]; refine ⟨5, (finSumFinEquiv (m := 2) (n := 3)).symm, ?_⟩
    rw [isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]; intro i; fin_cases i <;> decide
  · rw [← (completeBipartiteGraph (Fin 2) (Fin 3)).coe_edgeFinset, Set.ncard_coe_finset,
      Nat.card_eq_fintype_card]; decide
end Witnesses
end PaperLib.SimpleGraph
end
