module

public import PaperLib.Topology.Constructions.Quotient.GeometricQuotient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Isomorphism

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Multigraph Automorphisms, Orbit-Induced Components, and Bipartite Orbit Expansion

This module develops the automorphism group `PaperLib.Graph.Aut G` of a multigraph `G : Graph α β`,
transport of subgraphs along multigraph isomorphisms (`PaperLib.Graph.Iso.mapSubgraph`,
`PaperLib.Graph.Iso.restrictSubgraph`), the natural actions of `PaperLib.Graph.Aut G` on `V(G)`
and `E(G)`, bridges between multigraph and simple-graph automorphisms, restriction and lifting of
`(PaperLib.Graph.Aut G)`-invariant vertex subsets across induced and vertex-deleted multigraphs,
vertex-transitivity (`PaperLib.Graph.IsVertexTransitive`), structural uniformity of connected
components of orbit-induced subgraphs, bipartite neighborhood expansion between finite
`(PaperLib.Graph.Aut G)`-orbits, and concrete positive and negative witnesses.

## Main definitions

* `PaperLib.Graph.Iso.mapSubgraph`, `PaperLib.Graph.Iso.restrictSubgraph`,
  `PaperLib.Graph.Iso.copyRight`: transport of a subgraph `K ≤ G` along a multigraph isomorphism
  `f : G.Iso H`, canonical isomorphism `K.Iso (PaperLib.Graph.Iso.mapSubgraph f K hK)`, and
  codomain reindexing along graph equalities.
* `PaperLib.Graph.Aut`, `PaperLib.Graph.instGroupAut`,
  `PaperLib.Graph.instMulActionAutVertexSet`, `PaperLib.Graph.instMulActionAutEdgeSet`:
  automorphism group of a multigraph `G` (with composition order `(φ * ψ) • x = φ • (ψ • x)`) and
  its actions on actual vertices and edges.
* `PaperLib.Graph.Aut.toSimpleGraphIso`, `PaperLib.Graph.Iso.ofSimpleGraphIso`,
  `PaperLib.Graph.Iso.toSimpleGraphIsoOfSimple`: automorphism and isomorphism bridges between
  `Graph` and `SimpleGraph`.
* `PaperLib.Graph.Aut.restrictInduce`, `PaperLib.Graph.Aut.restrictDeleteVerts`: restriction of
  automorphisms to `(PaperLib.Graph.Aut G)`-invariant vertex sets and their complements.
* `PaperLib.Graph.IsVertexTransitive`, `PaperLib.Graph.Iso.conjAut`: vertex-transitivity of
  multigraphs and conjugation of automorphism groups along isomorphisms.

## Main results

* `PaperLib.Graph.Iso.mapSubgraph_le`, `PaperLib.Graph.Iso.mapSubgraph_mono`,
  `PaperLib.Graph.Iso.symm_mapSubgraph_mapSubgraph`,
  `PaperLib.Graph.Iso.mapSubgraph_isClosedSubgraph`,
  `PaperLib.Graph.Iso.mapSubgraph_isConnectedComponentOf`: structural properties of transported
  subgraphs.
* `PaperLib.Graph.Aut.preimage_coe_vertexSet_mapSubgraph`,
  `PaperLib.Graph.Aut.isInvariantSet_liftDeleteVerts`: pointwise equivariance of transported
  subgraph vertex sets and lifting of invariant sets from vertex-deleted multigraphs.
* `PaperLib.Graph.isVertexTransitive_iff_isPretransitive`,
  `PaperLib.Graph.Iso.isVertexTransitive_iff`,
  `PaperLib.Graph.IsVertexTransitive.exists_simpleGraph_aut`,
  `PaperLib.Graph.ofSimpleGraph_isVertexTransitive_iff`: invariance and simple-graph
  characterizations of multigraph vertex-transitivity.
* `PaperLib.Graph.IsVertexTransitive.nonempty_iso_of_isConnectedComponentOf`,
  `PaperLib.Graph.IsVertexTransitive.of_isConnectedComponentOf`,
  `PaperLib.Graph.nonempty_iso_of_isConnectedComponentOf_induce_orbit`,
  `PaperLib.Graph.isVertexTransitive_of_isConnectedComponentOf_induce_orbit`: pairwise isomorphism
  and vertex-transitivity of connected components of vertex-transitive and orbit-induced graphs.
* `PaperLib.Graph.ncard_mul_le_ncard_orbit_neighbors`,
  `PaperLib.Graph.div_le_ncard_orbit_neighbors_rat`,
  `PaperLib.Graph.div_le_ncard_orbit_neighbors_real`: bipartite neighborhood expansion between
  finite `(PaperLib.Graph.Aut G)`-orbits joined by at least one edge.
* `PaperLib.Graph.isVertexTransitive_banana_fin_two`, `PaperLib.Graph.not_simple_banana_fin_two`,
  `PaperLib.Graph.not_isVertexTransitive_ofSimpleGraph_pathGraph_three`: concrete positive and
  negative multigraph vertex-transitivity witnesses.

## References

* B. Bollobás, *Modern Graph Theory*, Springer, 1998 (DOI 10.1007/978-1-4612-0619-4).
* S. Jukna, *Extremal Combinatorics*, 2nd ed., Springer, 2011 (DOI 10.1007/978-3-642-17364-6).
* L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009
  (DOI 10.1090/chel/367).
* B. H. Neumann, *Groups covered by permutable subsets*, J. London Math. Soc. s1-29 (1954), no. 2,
  236–248 (DOI 10.1112/jlms/s1-29.2.236).
* M. Katchalski and A. Liu, *Symmetric twins and common transversals*, Pacific J. Math. 86 (1980),
  no. 2, 513–515 (DOI 10.2140/pjm.1980.86.513).
-/

public section

open Set
open scoped Graph Pointwise Sym2

universe u v u' v'

namespace PaperLib.Graph

open _root_.Graph

/-! ### 1. Subgraph Transport Along Multigraph Isomorphisms -/

section SubgraphTransport

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- Transport a subgraph `K ≤ G` forward along a multigraph isomorphism `f : G.Iso H`, producing a
subgraph of `H` with vertex set `f.mapVertexSet V(K)` and edge set `f.mapEdgeSet E(K)`. -/
@[expose]
def Iso.mapSubgraph (f : G.Iso H) (K : Graph α β) (hK : K ≤ G) : Graph α' β' where
  vertexSet := f.mapVertexSet V(K)
  edgeSet := f.mapEdgeSet E(K)
  IsLink e x y := H.IsLink e x y ∧ e ∈ f.mapEdgeSet E(K)
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := h₁.1.left_eq_or_eq h₂.1
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦
      let ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet (f.mapEdgeSet_subset_edgeSet E(K) he)
      ⟨x, y, hxy, he⟩,
     fun ⟨_, _, _, he⟩ ↦ he⟩
  left_mem_of_isLink _ _ _ h := by
    let e' : E(H) := ⟨_, h.1.edge_mem⟩
    let x' : V(H) := ⟨_, h.1.left_mem⟩
    let y' : V(H) := ⟨_, h.1.right_mem⟩
    have heK : (f.edgeEquiv.symm e' : β) ∈ E(K) := (f.mem_mapEdgeSet_iff E(K) e').mp h.2
    have hlinkG : G.IsLink (f.edgeEquiv.symm e') (f.vertexEquiv.symm x')
        (f.vertexEquiv.symm y') := by simpa [e', x', y'] using f.symm.map_isLink h.1
    exact (f.mem_mapVertexSet_iff V(K) x').mpr ((hK.isLink_iff heK).mpr hlinkG).left_mem

/-- The vertex set of `Iso.mapSubgraph f K hK` is `f.mapVertexSet V(K)`. -/
@[simp, grind =]
theorem Iso.vertexSet_mapSubgraph (f : G.Iso H) (K : Graph α β) (hK : K ≤ G) :
    V(Iso.mapSubgraph f K hK) = f.mapVertexSet V(K) := (rfl)

/-- The edge set of `Iso.mapSubgraph f K hK` is `f.mapEdgeSet E(K)`. -/
@[simp, grind =]
theorem Iso.edgeSet_mapSubgraph (f : G.Iso H) (K : Graph α β) (hK : K ≤ G) :
    E(Iso.mapSubgraph f K hK) = f.mapEdgeSet E(K) := (rfl)

/-- Links in `Iso.mapSubgraph f K hK` are links of `H` whose edge lies in `f.mapEdgeSet E(K)`. -/
@[grind =]
theorem Iso.mapSubgraph_isLink (f : G.Iso H) (K : Graph α β) (hK : K ≤ G) (e : β') (x y : α') :
    (Iso.mapSubgraph f K hK).IsLink e x y ↔ H.IsLink e x y ∧ e ∈ f.mapEdgeSet E(K) := Iff.rfl

/-- Transporting a subgraph `K ≤ G` along `f : G.Iso H` yields a subgraph of `H`. -/
theorem Iso.mapSubgraph_le (f : G.Iso H) {K : Graph α β} (hK : K ≤ G) :
    Iso.mapSubgraph f K hK ≤ H :=
  ⟨f.mapVertexSet_subset_vertexSet V(K), fun _ _ _ h ↦ h.1⟩

/-- Restrict a multigraph isomorphism `f : G.Iso H` to a canonical isomorphism from any subgraph
`K ≤ G` onto its transported image `Iso.mapSubgraph f K hK`. -/
@[expose]
def Iso.restrictSubgraph (f : G.Iso H) {K : Graph α β} (hK : K ≤ G) :
    K.Iso (Iso.mapSubgraph f K hK) where
  vertexEquiv :=
    { toFun := fun x ↦
        ⟨(f.vertexEquiv ⟨x.1, hK.vertexSet_mono x.2⟩).1,
          (f.mem_mapVertexSet_iff V(K) (f.vertexEquiv ⟨x.1, hK.vertexSet_mono x.2⟩)).mpr (by simp)⟩
      invFun := fun y ↦
        ⟨(f.vertexEquiv.symm ⟨y.1, (Iso.mapSubgraph_le f hK).vertexSet_mono y.2⟩).1,
          (f.mem_mapVertexSet_iff V(K) ⟨y.1, (Iso.mapSubgraph_le f hK).vertexSet_mono y.2⟩).mp
            y.2⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp) }
  edgeEquiv :=
    { toFun := fun e ↦
        ⟨(f.edgeEquiv ⟨e.1, hK.edgeSet_mono e.2⟩).1,
          (f.mem_mapEdgeSet_iff E(K) (f.edgeEquiv ⟨e.1, hK.edgeSet_mono e.2⟩)).mpr (by simp)⟩
      invFun := fun e' ↦
        ⟨(f.edgeEquiv.symm ⟨e'.1, (Iso.mapSubgraph_le f hK).edgeSet_mono e'.2⟩).1,
          (f.mem_mapEdgeSet_iff E(K) ⟨e'.1, (Iso.mapSubgraph_le f hK).edgeSet_mono e'.2⟩).mp
            e'.2⟩
      left_inv := fun e ↦ Subtype.ext (by simp)
      right_inv := fun e' ↦ Subtype.ext (by simp) }
  map_isLink_iff e x y := by
    simp only [mapSubgraph_isLink, Equiv.coe_fn_mk]
    have he' : ((f.edgeEquiv ⟨e.1, hK.edgeSet_mono e.2⟩ : E(H)) : β') ∈ f.mapEdgeSet E(K) :=
      (f.mem_mapEdgeSet_iff E(K) (f.edgeEquiv ⟨e.1, hK.edgeSet_mono e.2⟩)).mpr (by simp)
    rw [and_iff_left he', f.map_isLink_iff, ← hK.isLink_iff e.2]

/-- The restricted isomorphism agrees with `f.vertexEquiv` on actual subgraph vertices. -/
@[simp, grind =]
theorem Iso.coe_restrictSubgraph_vertexEquiv_apply (f : G.Iso H) {K : Graph α β} (hK : K ≤ G)
    (x : V(K)) :
    ((Iso.restrictSubgraph f hK).vertexEquiv x : α') =
      (f.vertexEquiv ⟨x.1, hK.vertexSet_mono x.2⟩ : α') := rfl

/-- The inverse of `Iso.restrictSubgraph f hK` agrees with `f.vertexEquiv.symm` on vertices. -/
@[simp, grind =]
theorem Iso.coe_restrictSubgraph_vertexEquiv_symm_apply (f : G.Iso H) {K : Graph α β} (hK : K ≤ G)
    (y : V(Iso.mapSubgraph f K hK)) :
    ((Iso.restrictSubgraph f hK).vertexEquiv.symm y : α) =
      (f.vertexEquiv.symm ⟨y.1, (Iso.mapSubgraph_le f hK).vertexSet_mono y.2⟩ : α) := rfl

/-- The restricted isomorphism agrees with `f.edgeEquiv` on actual subgraph edges. -/
@[simp, grind =]
theorem Iso.coe_restrictSubgraph_edgeEquiv_apply (f : G.Iso H) {K : Graph α β} (hK : K ≤ G)
    (e : E(K)) :
    ((Iso.restrictSubgraph f hK).edgeEquiv e : β') =
      (f.edgeEquiv ⟨e.1, hK.edgeSet_mono e.2⟩ : β') := rfl

/-- The inverse of `Iso.restrictSubgraph f hK` agrees with `f.edgeEquiv.symm` on edges. -/
@[simp, grind =]
theorem Iso.coe_restrictSubgraph_edgeEquiv_symm_apply (f : G.Iso H) {K : Graph α β} (hK : K ≤ G)
    (e' : E(Iso.mapSubgraph f K hK)) :
    ((Iso.restrictSubgraph f hK).edgeEquiv.symm e' : β) =
      (f.edgeEquiv.symm ⟨e'.1, (Iso.mapSubgraph_le f hK).edgeSet_mono e'.2⟩ : β) := rfl

/-- Subgraph transport along an isomorphism is monotone with respect to `≤`. -/
theorem Iso.mapSubgraph_mono (f : G.Iso H) {K₁ K₂ : Graph α β} (h₁₂ : K₁ ≤ K₂) (h₂ : K₂ ≤ G) :
    Iso.mapSubgraph f K₁ (h₁₂.trans h₂) ≤ Iso.mapSubgraph f K₂ h₂ :=
  (Compatible.of_le_le (Iso.mapSubgraph_le f (h₁₂.trans h₂)) (Iso.mapSubgraph_le f h₂)).le_iff.mpr
    ⟨f.mapVertexSet_mono h₁₂.vertexSet_mono, f.mapEdgeSet_mono h₁₂.edgeSet_mono⟩

/-- Transporting a subgraph `K ≤ G` forward along `f` and back along `f.symm` recovers `K`. -/
@[simp]
theorem Iso.symm_mapSubgraph_mapSubgraph (f : G.Iso H) {K : Graph α β} (hK : K ≤ G) :
    Iso.mapSubgraph f.symm (Iso.mapSubgraph f K hK) (Iso.mapSubgraph_le f hK) = K :=
  (Compatible.of_le_le (Iso.mapSubgraph_le f.symm (Iso.mapSubgraph_le f hK)) hK).ext
    (by simp [f.symm_mapVertexSet_mapVertexSet hK.vertexSet_mono])
    (by simp [f.symm_mapEdgeSet_mapEdgeSet hK.edgeSet_mono])

/-- Transporting a closed subgraph along `f : G.Iso H` yields a closed subgraph of `H`. -/
theorem Iso.mapSubgraph_isClosedSubgraph (f : G.Iso H) {K : Graph α β} (hK : K ≤c G) :
    Iso.mapSubgraph f K hK.le ≤c H := by
  refine IsClosedSubgraph.mk' (Iso.mapSubgraph_le f hK.le) fun e x hinc hx ↦ ?_
  let e' : E(H) := ⟨e, hinc.edge_mem⟩
  let x' : V(H) := ⟨x, hinc.vertex_mem⟩
  have hxK : (f.vertexEquiv.symm x' : α) ∈ V(K) := (f.mem_mapVertexSet_iff V(K) x').mp hx
  have hincG : G.Inc (f.edgeEquiv.symm e') (f.vertexEquiv.symm x') := by
    simpa using (f.symm.map_inc_iff e' x').mpr hinc
  exact (f.mem_mapEdgeSet_iff E(K) e').mpr (hK.closed hincG hxK)

/-- Transporting a connected component of `G` along `f : G.Iso H` yields a connected component of
`H`. -/
theorem Iso.mapSubgraph_isConnectedComponentOf (f : G.Iso H) {C : Graph α β}
    (hC : C.IsConnectedComponentOf G) :
    (Iso.mapSubgraph f C hC.le).IsConnectedComponentOf H := by
  obtain ⟨x, hxC⟩ := hC.nonempty
  have hne : V(Iso.mapSubgraph f C hC.le).Nonempty :=
    ⟨(f.vertexEquiv ⟨x, hC.le.vertexSet_mono hxC⟩).1,
      (f.mem_mapVertexSet_iff V(C) (f.vertexEquiv ⟨x, hC.le.vertexSet_mono hxC⟩)).mpr
        (by simpa using hxC)⟩
  rw [isConnectedComponentOf_iff]
  refine ⟨Iso.mapSubgraph_isClosedSubgraph f hC.isClosedSubgraph, hne, fun L hLH hLne hLC ↦ ?_⟩
  obtain ⟨y, hyL⟩ := hLne
  have hprene : V(Iso.mapSubgraph f.symm L hLH.le).Nonempty :=
    ⟨(f.symm.vertexEquiv ⟨y, hLH.le.vertexSet_mono hyL⟩).1,
      (f.symm.mem_mapVertexSet_iff V(L)
        (f.symm.vertexEquiv ⟨y, hLH.le.vertexSet_mono hyL⟩)).mpr
        (by rw [Equiv.symm_apply_apply]; exact hyL)⟩
  have hprele : Iso.mapSubgraph f.symm L hLH.le ≤ C := by
    simpa [Iso.symm_mapSubgraph_mapSubgraph f hC.le] using
      Iso.mapSubgraph_mono f.symm hLC (Iso.mapSubgraph_le f hC.le)
  have hpre_eq : Iso.mapSubgraph f.symm L hLH.le = C :=
    (isConnectedComponentOf_iff.mp hC).2.2 (Iso.mapSubgraph_isClosedSubgraph f.symm hLH)
      hprene hprele
  have hround := Iso.symm_mapSubgraph_mapSubgraph f.symm hLH.le
  rw [_root_.Graph.Iso.symm_symm] at hround
  have hCL : Iso.mapSubgraph f C hC.le ≤ L := by
    simpa [hround] using Iso.mapSubgraph_mono f hpre_eq.symm.le (Iso.mapSubgraph_le f.symm hLH.le)
  exact le_antisymm hLC hCL

/-- Reindex the codomain of a multigraph isomorphism along a propositional equality of target
multigraphs without changing the underlying ambient vertex or edge images. -/
@[expose]
def Iso.copyRight {H₁ H₂ : Graph α' β'} (f : G.Iso H₁) (h : H₁ = H₂) : G.Iso H₂ where
  vertexEquiv := f.vertexEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [h])
  edgeEquiv := f.edgeEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [h])
  map_isLink_iff e x y := by subst h; exact f.map_isLink_iff e x y

/-- `Iso.copyRight` preserves ambient vertex images. -/
@[simp, grind =]
theorem Iso.coe_copyRight_vertexEquiv_apply {H₁ H₂ : Graph α' β'} (f : G.Iso H₁) (h : H₁ = H₂)
    (x : V(G)) : ((Iso.copyRight f h).vertexEquiv x : α') = (f.vertexEquiv x : α') := rfl

/-- `Iso.copyRight` preserves ambient edge images. -/
@[simp, grind =]
theorem Iso.coe_copyRight_edgeEquiv_apply {H₁ H₂ : Graph α' β'} (f : G.Iso H₁) (h : H₁ = H₂)
    (e : E(G)) : ((Iso.copyRight f h).edgeEquiv e : β') = (f.edgeEquiv e : β') := rfl

end SubgraphTransport

/-! ### 2. Automorphism Group, Actions, and Simple-Graph Bridges -/

section AutomorphismGroup

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- The automorphism group of a multigraph `G`, defined as the type `G.Iso G` of self-isomorphisms
preserving actual vertices, actual edge identities, and the link relation. -/
abbrev Aut (G : Graph α β) : Type (max u v) := G.Iso G

/-- Group structure on `Aut G`, with `1 := _root_.Graph.Iso.refl G`,
`(φ * ψ) • x = φ • (ψ • x)` via `φ * ψ := _root_.Graph.Iso.trans ψ φ`, and
`φ⁻¹ := _root_.Graph.Iso.symm φ`. -/
scoped instance instGroupAut (G : Graph α β) : Group (Aut G) where
  one := _root_.Graph.Iso.refl G
  mul φ ψ := _root_.Graph.Iso.trans ψ φ
  inv φ := _root_.Graph.Iso.symm φ
  mul_assoc φ ψ χ := (_root_.Graph.Iso.trans_assoc χ ψ φ).symm
  one_mul φ := _root_.Graph.Iso.trans_refl φ
  mul_one φ := _root_.Graph.Iso.refl_trans φ
  inv_mul_cancel φ := _root_.Graph.Iso.self_trans_symm φ

/-- Left action of `Aut G` on the actual vertex carrier `V(G)` via
`φ • x := (_root_.Graph.Iso.vertexEquiv φ) x`. -/
scoped instance instMulActionAutVertexSet (G : Graph α β) : MulAction (Aut G) V(G) where
  smul φ x := (φ : G.Iso G).vertexEquiv x
  one_smul x := DFunLike.congr_fun (_root_.Graph.Iso.refl_vertexEquiv G) x
  mul_smul φ ψ x := DFunLike.congr_fun (_root_.Graph.Iso.trans_vertexEquiv ψ φ) x

/-- Left action of `Aut G` on the actual edge carrier `E(G)` via
`φ • e := (_root_.Graph.Iso.edgeEquiv φ) e`. -/
scoped instance instMulActionAutEdgeSet (G : Graph α β) : MulAction (Aut G) E(G) where
  smul φ e := (φ : G.Iso G).edgeEquiv e
  one_smul e := DFunLike.congr_fun (_root_.Graph.Iso.refl_edgeEquiv G) e
  mul_smul φ ψ e := DFunLike.congr_fun (_root_.Graph.Iso.trans_edgeEquiv ψ φ) e

namespace Aut

/-- The identity automorphism fixes every actual vertex. -/
@[simp, grind =]
theorem one_vertexEquiv_apply (x : V(G)) : ((1 : Aut G) : G.Iso G).vertexEquiv x = x :=
  DFunLike.congr_fun (_root_.Graph.Iso.refl_vertexEquiv G) x

/-- Group multiplication on `Aut G` composes vertex equivalences in left-action order. -/
@[simp, grind =]
theorem mul_vertexEquiv_apply (φ ψ : Aut G) (x : V(G)) :
    ((φ * ψ : Aut G) : G.Iso G).vertexEquiv x =
      (φ : G.Iso G).vertexEquiv ((ψ : G.Iso G).vertexEquiv x) :=
  DFunLike.congr_fun (_root_.Graph.Iso.trans_vertexEquiv ψ φ) x

/-- Group inversion on `Aut G` inverts the vertex equivalence. -/
@[simp, grind =]
theorem inv_vertexEquiv_apply (φ : Aut G) (x : V(G)) :
    ((φ⁻¹ : Aut G) : G.Iso G).vertexEquiv x = (φ : G.Iso G).vertexEquiv.symm x :=
  DFunLike.congr_fun (_root_.Graph.Iso.symm_vertexEquiv φ) x

/-- The identity automorphism fixes every actual edge. -/
@[simp, grind =]
theorem one_edgeEquiv_apply (e : E(G)) : ((1 : Aut G) : G.Iso G).edgeEquiv e = e :=
  DFunLike.congr_fun (_root_.Graph.Iso.refl_edgeEquiv G) e

/-- Group multiplication on `Aut G` composes edge equivalences in left-action order. -/
@[simp, grind =]
theorem mul_edgeEquiv_apply (φ ψ : Aut G) (e : E(G)) :
    ((φ * ψ : Aut G) : G.Iso G).edgeEquiv e =
      (φ : G.Iso G).edgeEquiv ((ψ : G.Iso G).edgeEquiv e) :=
  DFunLike.congr_fun (_root_.Graph.Iso.trans_edgeEquiv ψ φ) e

/-- Group inversion on `Aut G` inverts the edge equivalence. -/
@[simp, grind =]
theorem inv_edgeEquiv_apply (φ : Aut G) (e : E(G)) :
    ((φ⁻¹ : Aut G) : G.Iso G).edgeEquiv e = (φ : G.Iso G).edgeEquiv.symm e :=
  DFunLike.congr_fun (_root_.Graph.Iso.symm_edgeEquiv φ) e

/-- Explicit unfolding of the `Aut G` scalar action on actual vertices `V(G)`. -/
theorem smul_vertex_def (φ : Aut G) (x : V(G)) : φ • x = (φ : G.Iso G).vertexEquiv x := rfl

/-- Explicit unfolding of the `Aut G` scalar action on actual edges `E(G)`. -/
theorem smul_edge_def (φ : Aut G) (e : E(G)) : φ • e = (φ : G.Iso G).edgeEquiv e := rfl

/-- Multigraph automorphisms preserve and reflect adjacency on `V(G)`. -/
@[simp, grind =]
theorem adj_smul_iff (φ : Aut G) (x y : V(G)) :
    G.Adj (φ • x : V(G)) (φ • y : V(G)) ↔ G.Adj x y :=
  _root_.Graph.Iso.map_adj_iff φ x y

/-- Multigraph automorphisms preserve and reflect the link relation on `E(G)` and `V(G)`. -/
@[simp, grind =]
theorem isLink_smul_iff (φ : Aut G) (e : E(G)) (x y : V(G)) :
    G.IsLink (φ • e : E(G)) (φ • x : V(G)) (φ • y : V(G)) ↔ G.IsLink e x y :=
  _root_.Graph.Iso.map_isLink_iff φ e x y

/-- Pointwise equivariance of subgraph vertex sets under `φ : Aut G`: pulling
`V(Iso.mapSubgraph φ K hK)` back to `Set V(G)` equals translating the pullback of `V(K)` by `φ`. -/
theorem preimage_coe_vertexSet_mapSubgraph (φ : Aut G) {K : Graph α β} (hK : K ≤ G) :
    ((↑) : V(G) → α) ⁻¹' V(Iso.mapSubgraph φ K hK) = φ • (((↑) : V(G) → α) ⁻¹' V(K)) := by
  ext y
  simp only [Set.mem_preimage, Iso.vertexSet_mapSubgraph, Set.mem_smul_set_iff_inv_smul_mem,
    _root_.Graph.Iso.mem_mapVertexSet_iff, smul_vertex_def, inv_vertexEquiv_apply]

/-- Underlying simple-graph automorphism `G.toSimpleGraph ≃g G.toSimpleGraph` induced by a
multigraph automorphism `φ : Aut G` (forgetting loops and edge multiplicities). -/
@[expose]
def toSimpleGraphIso (φ : Aut G) : G.toSimpleGraph ≃g G.toSimpleGraph where
  toEquiv := (φ : G.Iso G).vertexEquiv
  map_rel_iff' := by
    intro x y
    simp only [toSimpleGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq,
      _root_.Graph.Iso.map_adj_iff]

/-- Evaluating `φ.toSimpleGraphIso` on an actual vertex agrees with `φ • x`. -/
@[simp, grind =]
theorem toSimpleGraphIso_apply (φ : Aut G) (x : V(G)) : φ.toSimpleGraphIso x = φ • x := rfl

/-- Evaluating `(φ.toSimpleGraphIso).symm` on an actual vertex agrees with `φ⁻¹ • x`. -/
@[simp, grind =]
theorem toSimpleGraphIso_symm_apply (φ : Aut G) (x : V(G)) :
    φ.toSimpleGraphIso.symm x = φ⁻¹ • x := by
  simp [toSimpleGraphIso, smul_vertex_def]

end Aut

private theorem sym2_map_mem_edgeSet {S : SimpleGraph α} {T : SimpleGraph α'} (e : S ≃g T)
    {p : Sym2 α} (hp : p ∈ S.edgeSet) : Sym2.map e p ∈ T.edgeSet := by
  induction p using Sym2.ind with
  | _ u v =>
    change s(e u, e v) ∈ T.edgeSet
    rw [SimpleGraph.mem_edgeSet, e.map_rel_iff]
    simpa [SimpleGraph.mem_edgeSet] using hp

private theorem sym2_map_symm_map (e : α ≃ α') (p : Sym2 α) :
    Sym2.map e.symm (Sym2.map e p) = p := by
  induction p using Sym2.ind with | _ u v => simp

/-- Lift a simple-graph isomorphism `e : S ≃g T` to an isomorphism of the associated multigraphs
`(_root_.Graph.ofSimpleGraph S).Iso (_root_.Graph.ofSimpleGraph T)`. -/
@[expose]
def Iso.ofSimpleGraphIso {S : SimpleGraph α} {T : SimpleGraph α'} (e : S ≃g T) :
    (_root_.Graph.ofSimpleGraph S).Iso (_root_.Graph.ofSimpleGraph T) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨e x.1, trivial⟩
      invFun := fun y ↦ ⟨e.symm y.1, trivial⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  edgeEquiv :=
    { toFun := fun p ↦ ⟨Sym2.map e p.1, by exact sym2_map_mem_edgeSet e p.2⟩
      invFun := fun q ↦ ⟨Sym2.map e.symm q.1, by exact sym2_map_mem_edgeSet e.symm q.2⟩
      left_inv := fun p ↦ by exact Subtype.ext (sym2_map_symm_map e.toEquiv p.1)
      right_inv := fun q ↦ by exact Subtype.ext (sym2_map_symm_map e.symm.toEquiv q.1) }
  map_isLink_iff p x y := by
    simp only [Equiv.coe_fn_mk, ofSimpleGraph_isLink]
    have hpS : p.1 ∈ S.edgeSet := p.2
    rw [and_iff_left (sym2_map_mem_edgeSet e p.2), and_iff_left hpS]
    change Sym2.map e p.1 = Sym2.map e s(x.1, y.1) ↔ p.1 = s(x.1, y.1)
    exact (Sym2.map.injective e.injective).eq_iff

/-- `Iso.ofSimpleGraphIso` acts on vertices via `e`. -/
@[simp, grind =]
theorem Iso.coe_ofSimpleGraphIso_vertexEquiv_apply {S : SimpleGraph α} {T : SimpleGraph α'}
    (e : S ≃g T) (x : V(_root_.Graph.ofSimpleGraph S)) :
    ((Iso.ofSimpleGraphIso e).vertexEquiv x : α') = e x.1 := rfl

/-- `Iso.ofSimpleGraphIso` acts on unordered-pair edges via `Sym2.map e`. -/
@[simp, grind =]
theorem Iso.coe_ofSimpleGraphIso_edgeEquiv_apply {S : SimpleGraph α} {T : SimpleGraph α'}
    (e : S ≃g T) (p : E(_root_.Graph.ofSimpleGraph S)) :
    ((Iso.ofSimpleGraphIso e).edgeEquiv p : Sym2 α') = Sym2.map e p.1 := rfl

/-- Extract the underlying simple-graph isomorphism `S ≃g T` from a multigraph isomorphism
`f : (_root_.Graph.ofSimpleGraph S).Iso (_root_.Graph.ofSimpleGraph T)`. -/
@[expose]
def Iso.toSimpleGraphIsoOfSimple {S : SimpleGraph α} {T : SimpleGraph α'}
    (f : (_root_.Graph.ofSimpleGraph S).Iso (_root_.Graph.ofSimpleGraph T)) : S ≃g T where
  toEquiv :=
    { toFun := fun u ↦ (f.vertexEquiv ⟨u, trivial⟩).1
      invFun := fun v ↦ (f.vertexEquiv.symm ⟨v, trivial⟩).1
      left_inv := fun u ↦ congrArg Subtype.val (f.vertexEquiv.symm_apply_apply ⟨u, trivial⟩)
      right_inv := fun v ↦ congrArg Subtype.val (f.vertexEquiv.apply_symm_apply ⟨v, trivial⟩) }
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, ← ofSimpleGraph_adj_iff]
    exact f.map_adj_iff ⟨a, trivial⟩ ⟨b, trivial⟩

/-- Evaluating `Iso.toSimpleGraphIsoOfSimple f` on `u` applies `f.vertexEquiv` to `⟨u, trivial⟩`. -/
@[simp, grind =]
theorem Iso.toSimpleGraphIsoOfSimple_apply {S : SimpleGraph α} {T : SimpleGraph α'}
    (f : (_root_.Graph.ofSimpleGraph S).Iso (_root_.Graph.ofSimpleGraph T)) (u : α) :
    Iso.toSimpleGraphIsoOfSimple f u = (f.vertexEquiv ⟨u, trivial⟩ : α') := rfl

/-- Evaluating `(Iso.toSimpleGraphIsoOfSimple f).symm` applies `f.vertexEquiv.symm`. -/
@[simp, grind =]
theorem Iso.toSimpleGraphIsoOfSimple_symm_apply {S : SimpleGraph α} {T : SimpleGraph α'}
    (f : (_root_.Graph.ofSimpleGraph S).Iso (_root_.Graph.ofSimpleGraph T)) (v : α') :
    (Iso.toSimpleGraphIsoOfSimple f).symm v = (f.vertexEquiv.symm ⟨v, trivial⟩ : α) := rfl

/-- Lifting a simple-graph isomorphism to `_root_.Graph.ofSimpleGraph` and extracting recovers it.
-/
@[simp]
theorem Iso.toSimpleGraphIsoOfSimple_ofSimpleGraphIso {S : SimpleGraph α} {T : SimpleGraph α'}
    (e : S ≃g T) : Iso.toSimpleGraphIsoOfSimple (Iso.ofSimpleGraphIso e) = e := by
  ext u; rfl

end AutomorphismGroup

/-! ### 3. Restriction and Lifting Along `Aut G`-Invariant Vertex Sets -/

section InvariantRestriction

variable {α : Type u} {β : Type v} {G : Graph α β}

namespace Aut

private theorem smul_val_mem_image_of_isInvariantSet (φ : Aut G) {S : Set V(G)}
    (hS : PaperLib.MulAction.IsInvariantSet (Aut G) S) {x : α} (hx : x ∈ Subtype.val '' S) :
    ((φ • (⟨x, Subtype.coe_image_subset V(G) S hx⟩ : V(G)) : V(G)) : α) ∈ Subtype.val '' S := by
  obtain ⟨u, huS, rfl⟩ := hx
  exact ⟨φ • u, hS φ huS, rfl⟩

private theorem edge_smul_mem_induce_of_isInvariantSet (φ : Aut G) {S : Set V(G)}
    (hS : PaperLib.MulAction.IsInvariantSet (Aut G) S) {e : β}
    (he : e ∈ E(G.induce (Subtype.val '' S))) :
    ((φ • (⟨e, (G.induce_le (Subtype.coe_image_subset V(G) S)).edgeSet_mono he⟩ : E(G)) : E(G)) :
        β) ∈ E(G.induce (Subtype.val '' S)) := by
  obtain ⟨x, y, hlink, hxS, hyS⟩ := he
  exact ⟨(φ • ⟨x, hlink.left_mem⟩ : V(G)), (φ • ⟨y, hlink.right_mem⟩ : V(G)),
    _root_.Graph.Iso.map_isLink φ hlink, smul_val_mem_image_of_isInvariantSet φ hS hxS,
    smul_val_mem_image_of_isInvariantSet φ hS hyS⟩

/-- Restrict an automorphism `φ : Aut G` to the induced multigraph `G.induce (Subtype.val '' S)`
on an `Aut G`-invariant subset `S ⊆ V(G)`. -/
@[expose]
def restrictInduce (φ : Aut G) {S : Set V(G)}
    (hS : PaperLib.MulAction.IsInvariantSet (Aut G) S) :
    Aut (G.induce (Subtype.val '' S)) where
  vertexEquiv :=
    { toFun := fun u ↦
        ⟨((φ • (⟨u.1, Subtype.coe_image_subset V(G) S u.2⟩ : V(G)) : V(G)) : α),
          by exact smul_val_mem_image_of_isInvariantSet φ hS u.2⟩
      invFun := fun u ↦
        ⟨((φ⁻¹ • (⟨u.1, Subtype.coe_image_subset V(G) S u.2⟩ : V(G)) : V(G)) : α),
          by exact smul_val_mem_image_of_isInvariantSet φ⁻¹ hS u.2⟩
      left_inv := fun u ↦ by apply Subtype.ext; simp [smul_vertex_def]
      right_inv := fun u ↦ by apply Subtype.ext; simp [smul_vertex_def] }
  edgeEquiv :=
    { toFun := fun e ↦
        ⟨((φ • (⟨e.1, (G.induce_le (Subtype.coe_image_subset V(G) S)).edgeSet_mono e.2⟩ : E(G)) :
            E(G)) : β),
          by exact edge_smul_mem_induce_of_isInvariantSet φ hS e.2⟩
      invFun := fun e ↦
        ⟨((φ⁻¹ • (⟨e.1, (G.induce_le (Subtype.coe_image_subset V(G) S)).edgeSet_mono e.2⟩ : E(G)) :
            E(G)) : β),
          by exact edge_smul_mem_induce_of_isInvariantSet φ⁻¹ hS e.2⟩
      left_inv := fun e ↦ by apply Subtype.ext; simp [smul_edge_def]
      right_inv := fun e ↦ by apply Subtype.ext; simp [smul_edge_def] }
  map_isLink_iff e x y := by
    simp only [Equiv.coe_fn_mk, induce_isLink]
    rw [and_iff_left ⟨smul_val_mem_image_of_isInvariantSet φ hS x.2,
      smul_val_mem_image_of_isInvariantSet φ hS y.2⟩, and_iff_left ⟨x.2, y.2⟩]
    exact φ.isLink_smul_iff
      ⟨e.1, (G.induce_le (Subtype.coe_image_subset V(G) S)).edgeSet_mono e.2⟩
      ⟨x.1, Subtype.coe_image_subset V(G) S x.2⟩ ⟨y.1, Subtype.coe_image_subset V(G) S y.2⟩

/-- Ambient vertex action of `φ.restrictInduce hS` via `vertexEquiv`. -/
@[simp, grind =]
theorem coe_restrictInduce_vertexEquiv_apply (φ : Aut G) {S : Set V(G)}
    (hS : PaperLib.MulAction.IsInvariantSet (Aut G) S) (u : V(G.induce (Subtype.val '' S))) :
    (((φ.restrictInduce hS : (G.induce (Subtype.val '' S)).Iso _).vertexEquiv u) : α) =
      ((φ • (⟨u.1, Subtype.coe_image_subset V(G) S u.2⟩ : V(G)) : V(G)) : α) := rfl

/-- Ambient vertex action of `φ.restrictInduce hS` via `•`. -/
@[simp, grind =]
theorem coe_smul_restrictInduce (φ : Aut G) {S : Set V(G)}
    (hS : PaperLib.MulAction.IsInvariantSet (Aut G) S) (u : V(G.induce (Subtype.val '' S))) :
    ((φ.restrictInduce hS • u : V(G.induce (Subtype.val '' S))) : α) =
      ((φ • (⟨u.1, Subtype.coe_image_subset V(G) S u.2⟩ : V(G)) : V(G)) : α) := rfl

private theorem notMem_of_mem_vertexSet_deleteVerts {X : Set α} {x : α}
    (hx : x ∈ V(G.deleteVerts X)) : x ∉ X := by
  rw [vertexSet_deleteVerts] at hx; exact hx.2

private theorem smul_val_mem_deleteVerts_of_isInvariantSet (φ : Aut G) {S : Set V(G)}
    (hS : PaperLib.MulAction.IsInvariantSet (Aut G) S) {x : α}
    (hx : x ∈ V(G.deleteVerts (Subtype.val '' S))) :
    ((φ • (⟨x, deleteVerts_le.vertexSet_mono hx⟩ : V(G)) : V(G)) : α) ∈
      V(G.deleteVerts (Subtype.val '' S)) := by
  have hx_not : x ∉ Subtype.val '' S := notMem_of_mem_vertexSet_deleteVerts hx
  rw [vertexSet_deleteVerts, Set.mem_sdiff]
  refine ⟨(φ • (⟨x, deleteVerts_le.vertexSet_mono hx⟩ : V(G))).2, ?_⟩
  rintro ⟨u, huS, hu_eq⟩
  have hmem : φ • (⟨x, deleteVerts_le.vertexSet_mono hx⟩ : V(G)) ∈ S :=
    Subtype.ext hu_eq.symm ▸ huS
  exact hx_not ⟨⟨x, deleteVerts_le.vertexSet_mono hx⟩, (hS.smul_mem_iff φ).mp hmem, rfl⟩

private theorem edge_smul_mem_deleteVerts_of_isInvariantSet (φ : Aut G) {S : Set V(G)}
    (hS : PaperLib.MulAction.IsInvariantSet (Aut G) S) {e : β}
    (he : e ∈ E(G.deleteVerts (Subtype.val '' S))) :
    ((φ • (⟨e, deleteVerts_le.edgeSet_mono he⟩ : E(G)) : E(G)) : β) ∈
      E(G.deleteVerts (Subtype.val '' S)) := by
  rw [edgeSet_deleteVerts] at he ⊢
  obtain ⟨x, y, hlink, hx, hy⟩ := he
  have hxD : x ∈ V(G.deleteVerts (Subtype.val '' S)) := by
    rw [vertexSet_deleteVerts]; exact ⟨hlink.left_mem, hx⟩
  have hyD : y ∈ V(G.deleteVerts (Subtype.val '' S)) := by
    rw [vertexSet_deleteVerts]; exact ⟨hlink.right_mem, hy⟩
  exact ⟨(φ • ⟨x, hlink.left_mem⟩ : V(G)), (φ • ⟨y, hlink.right_mem⟩ : V(G)),
    _root_.Graph.Iso.map_isLink φ hlink,
    notMem_of_mem_vertexSet_deleteVerts (smul_val_mem_deleteVerts_of_isInvariantSet φ hS hxD),
    notMem_of_mem_vertexSet_deleteVerts (smul_val_mem_deleteVerts_of_isInvariantSet φ hS hyD)⟩

/-- Restrict an automorphism `φ : Aut G` to the vertex-deleted multigraph
`G.deleteVerts (Subtype.val '' S)` for any `Aut G`-invariant subset `S ⊆ V(G)`. -/
@[expose]
def restrictDeleteVerts (φ : Aut G) {S : Set V(G)}
    (hS : PaperLib.MulAction.IsInvariantSet (Aut G) S) :
    Aut (G.deleteVerts (Subtype.val '' S)) where
  vertexEquiv :=
    { toFun := fun u ↦
        ⟨((φ • (⟨u.1, deleteVerts_le.vertexSet_mono u.2⟩ : V(G)) : V(G)) : α),
          by exact smul_val_mem_deleteVerts_of_isInvariantSet φ hS u.2⟩
      invFun := fun u ↦
        ⟨((φ⁻¹ • (⟨u.1, deleteVerts_le.vertexSet_mono u.2⟩ : V(G)) : V(G)) : α),
          by exact smul_val_mem_deleteVerts_of_isInvariantSet φ⁻¹ hS u.2⟩
      left_inv := fun u ↦ by apply Subtype.ext; simp [smul_vertex_def]
      right_inv := fun u ↦ by apply Subtype.ext; simp [smul_vertex_def] }
  edgeEquiv :=
    { toFun := fun e ↦
        ⟨((φ • (⟨e.1, deleteVerts_le.edgeSet_mono e.2⟩ : E(G)) : E(G)) : β),
          by exact edge_smul_mem_deleteVerts_of_isInvariantSet φ hS e.2⟩
      invFun := fun e ↦
        ⟨((φ⁻¹ • (⟨e.1, deleteVerts_le.edgeSet_mono e.2⟩ : E(G)) : E(G)) : β),
          by exact edge_smul_mem_deleteVerts_of_isInvariantSet φ⁻¹ hS e.2⟩
      left_inv := fun e ↦ by apply Subtype.ext; simp [smul_edge_def]
      right_inv := fun e ↦ by apply Subtype.ext; simp [smul_edge_def] }
  map_isLink_iff e x y := by
    simp only [Equiv.coe_fn_mk, deleteVerts_isLink]
    have hx' :=
      notMem_of_mem_vertexSet_deleteVerts (smul_val_mem_deleteVerts_of_isInvariantSet φ hS x.2)
    have hy' :=
      notMem_of_mem_vertexSet_deleteVerts (smul_val_mem_deleteVerts_of_isInvariantSet φ hS y.2)
    rw [and_iff_left ⟨hx', hy'⟩,
      and_iff_left ⟨notMem_of_mem_vertexSet_deleteVerts x.2,
        notMem_of_mem_vertexSet_deleteVerts y.2⟩]
    exact φ.isLink_smul_iff ⟨e.1, deleteVerts_le.edgeSet_mono e.2⟩
      ⟨x.1, deleteVerts_le.vertexSet_mono x.2⟩ ⟨y.1, deleteVerts_le.vertexSet_mono y.2⟩

/-- Ambient vertex action of `φ.restrictDeleteVerts hS` via `vertexEquiv`. -/
@[simp, grind =]
theorem coe_restrictDeleteVerts_vertexEquiv_apply (φ : Aut G) {S : Set V(G)}
    (hS : PaperLib.MulAction.IsInvariantSet (Aut G) S)
    (u : V(G.deleteVerts (Subtype.val '' S))) :
    (((φ.restrictDeleteVerts hS : (G.deleteVerts (Subtype.val '' S)).Iso _).vertexEquiv u) : α) =
      ((φ • (⟨u.1, deleteVerts_le.vertexSet_mono u.2⟩ : V(G)) : V(G)) : α) := rfl

/-- Ambient vertex action of `φ.restrictDeleteVerts hS` via `•`. -/
@[simp, grind =]
theorem coe_smul_restrictDeleteVerts (φ : Aut G) {S : Set V(G)}
    (hS : PaperLib.MulAction.IsInvariantSet (Aut G) S)
    (u : V(G.deleteVerts (Subtype.val '' S))) :
    ((φ.restrictDeleteVerts hS • u : V(G.deleteVerts (Subtype.val '' S))) : α) =
      ((φ • (⟨u.1, deleteVerts_le.vertexSet_mono u.2⟩ : V(G)) : V(G)) : α) := rfl

/-- Equivariance of `Graph.toSimpleGraphDeleteVertsIso` with respect to `Aut.restrictDeleteVerts`
and the ambient `Aut G`-action on `V(G)`. -/
theorem coe_toSimpleGraphDeleteVertsIso_smul_restrictDeleteVerts (φ : Aut G) {S : Set V(G)}
    (hS : PaperLib.MulAction.IsInvariantSet (Aut G) S)
    (u : V(G.deleteVerts (Subtype.val '' S))) :
    ((G.toSimpleGraphDeleteVertsIso (Subtype.val '' S)
      (φ.restrictDeleteVerts hS • u)).val : V(G)) =
      φ • (G.toSimpleGraphDeleteVertsIso (Subtype.val '' S) u).val := by
  apply Subtype.ext
  rw [G.coe_toSimpleGraphDeleteVertsIso_apply, coe_smul_restrictDeleteVerts]
  congr 2
  exact Subtype.ext (G.coe_toSimpleGraphDeleteVertsIso_apply (Subtype.val '' S) u).symm

private theorem liftDeleteVerts_eq_image (S : Set V(G))
    (Z : Set V(G.deleteVerts (Subtype.val '' S))) :
    {v : V(G) | ∃ hv : (v : α) ∈ V(G.deleteVerts (Subtype.val '' S)),
      (⟨(v : α), hv⟩ : V(G.deleteVerts (Subtype.val '' S))) ∈ Z} =
      (fun u ↦ (G.toSimpleGraphDeleteVertsIso (Subtype.val '' S) u).val) '' Z := by
  ext v
  constructor
  · rintro ⟨hv, hZ⟩
    exact ⟨⟨(v : α), hv⟩, hZ, Subtype.ext (by simp)⟩
  · rintro ⟨u, huZ, rfl⟩
    have hval := G.coe_toSimpleGraphDeleteVertsIso_apply (Subtype.val '' S) u
    refine ⟨hval.symm ▸ u.2, ?_⟩
    convert huZ using 1
    exact Subtype.ext hval

private theorem injective_liftDeleteVerts_embed (S : Set V(G)) :
    Function.Injective
      (fun u : V(G.deleteVerts (Subtype.val '' S)) ↦
        ((G.toSimpleGraphDeleteVertsIso (Subtype.val '' S) u).val : V(G))) :=
  Subtype.val_injective.comp (G.toSimpleGraphDeleteVertsIso (Subtype.val '' S)).injective

/-- Lifting an `Aut (G.deleteVerts (Subtype.val '' S))`-invariant vertex subset `Z` back to
`V(G)` for an `Aut G`-invariant subset `S` yields an `Aut G`-invariant subset of `V(G)`, disjoint
from `S`, with the same `ncard` and `encard` as `Z`. -/
theorem isInvariantSet_liftDeleteVerts {S : Set V(G)}
    (hS : PaperLib.MulAction.IsInvariantSet (Aut G) S)
    {Z : Set V(G.deleteVerts (Subtype.val '' S))}
    (hZ : PaperLib.MulAction.IsInvariantSet (Aut (G.deleteVerts (Subtype.val '' S))) Z) :
    PaperLib.MulAction.IsInvariantSet (Aut G)
      {v : V(G) | ∃ hv : (v : α) ∈ V(G.deleteVerts (Subtype.val '' S)),
        (⟨(v : α), hv⟩ : V(G.deleteVerts (Subtype.val '' S))) ∈ Z} ∧
      Disjoint
        {v : V(G) | ∃ hv : (v : α) ∈ V(G.deleteVerts (Subtype.val '' S)),
          (⟨(v : α), hv⟩ : V(G.deleteVerts (Subtype.val '' S))) ∈ Z} S ∧
      {v : V(G) | ∃ hv : (v : α) ∈ V(G.deleteVerts (Subtype.val '' S)),
        (⟨(v : α), hv⟩ : V(G.deleteVerts (Subtype.val '' S))) ∈ Z}.ncard = Z.ncard ∧
      {v : V(G) | ∃ hv : (v : α) ∈ V(G.deleteVerts (Subtype.val '' S)),
        (⟨(v : α), hv⟩ : V(G.deleteVerts (Subtype.val '' S))) ∈ Z}.encard = Z.encard := by
  rw [liftDeleteVerts_eq_image S Z]
  refine ⟨?_, Set.disjoint_left.mpr ?_,
    Set.ncard_image_of_injective Z (injective_liftDeleteVerts_embed S),
    (injective_liftDeleteVerts_embed S).encard_image Z⟩
  · rintro φ _ ⟨u, huZ, rfl⟩
    exact ⟨φ.restrictDeleteVerts hS • u, hZ (φ.restrictDeleteVerts hS) huZ,
      coe_toSimpleGraphDeleteVertsIso_smul_restrictDeleteVerts φ hS u⟩
  · rintro _ ⟨u, -, rfl⟩ hvS
    exact notMem_of_mem_vertexSet_deleteVerts u.2
      ⟨(G.toSimpleGraphDeleteVertsIso (Subtype.val '' S) u).val, hvS,
        G.coe_toSimpleGraphDeleteVertsIso_apply (Subtype.val '' S) u⟩

end Aut

end InvariantRestriction

/-! ### 4. Vertex-Transitive Multigraphs -/

section VertexTransitive

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- A multigraph `G` is vertex-transitive if for every pair of actual vertices `u, v : V(G)` there
exists an automorphism `φ : Aut G` sending `u` to `v`. -/
@[expose]
def IsVertexTransitive (G : Graph α β) : Prop := ∀ u v : V(G), ∃ φ : Aut G, φ • u = v

/-- Definitional unfolding of `PaperLib.Graph.IsVertexTransitive`. -/
theorem isVertexTransitive_def (G : Graph α β) :
    IsVertexTransitive G = ∀ u v : V(G), ∃ φ : Aut G, φ • u = v := rfl

/-- Logical characterization of `PaperLib.Graph.IsVertexTransitive`. -/
@[grind =]
theorem isVertexTransitive_iff :
    IsVertexTransitive G ↔ ∀ u v : V(G), ∃ φ : Aut G, φ • u = v := Iff.rfl

/-- A multigraph `G` is vertex-transitive if and only if the action of `Aut G` on `V(G)` is
pretransitive (`MulAction.IsPretransitive (Aut G) V(G)`). -/
theorem isVertexTransitive_iff_isPretransitive :
    IsVertexTransitive G ↔ MulAction.IsPretransitive (Aut G) V(G) :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.exists_smul_eq⟩

/-- Conjugation isomorphism `Aut G ≃* Aut H` induced by a multigraph isomorphism `f : G.Iso H`. -/
@[expose]
def Iso.conjAut (f : G.Iso H) : Aut G ≃* Aut H where
  toFun φ := f.symm.trans (_root_.Graph.Iso.trans φ f)
  invFun ψ := f.trans (_root_.Graph.Iso.trans ψ f.symm)
  left_inv φ := by ext <;> simp
  right_inv ψ := by ext <;> simp
  map_mul' φ₁ φ₂ := by ext <;> simp

/-- Action of a conjugated automorphism `Iso.conjAut f φ` on actual vertices of `H`. -/
@[simp, grind =]
theorem Iso.conjAut_apply_vertexEquiv_apply (f : G.Iso H) (φ : Aut G) (x : V(H)) :
    ((Iso.conjAut f φ : H.Iso H).vertexEquiv x) =
      f.vertexEquiv ((φ : G.Iso G).vertexEquiv (f.vertexEquiv.symm x)) := by
  simp [Iso.conjAut]

/-- Transport vertex-transitivity forward along a multigraph isomorphism. -/
theorem Iso.isVertexTransitive (f : G.Iso H) (hG : IsVertexTransitive G) :
    IsVertexTransitive H := by
  intro u v
  obtain ⟨φ, hφ⟩ := hG (f.vertexEquiv.symm u) (f.vertexEquiv.symm v)
  refine ⟨Iso.conjAut f φ, ?_⟩
  rw [Aut.smul_vertex_def, Iso.conjAut_apply_vertexEquiv_apply, ← Aut.smul_vertex_def, hφ,
    Equiv.apply_symm_apply]

/-- Vertex-transitivity is invariant under multigraph isomorphism. -/
theorem Iso.isVertexTransitive_iff (f : G.Iso H) :
    IsVertexTransitive G ↔ IsVertexTransitive H :=
  ⟨Iso.isVertexTransitive f, Iso.isVertexTransitive f.symm⟩

/-- Every vertex-transitive multigraph has a vertex-transitive underlying simple graph: for all
`u, v : V(G)`, there exists `φ : G.toSimpleGraph ≃g G.toSimpleGraph` sending `u` to `v`. -/
theorem IsVertexTransitive.exists_simpleGraph_aut (hG : IsVertexTransitive G) (u v : V(G)) :
    ∃ φ : G.toSimpleGraph ≃g G.toSimpleGraph, φ u = v := by
  obtain ⟨φ, hφ⟩ := hG u v
  exact ⟨φ.toSimpleGraphIso, by simp [hφ]⟩

/-- The multigraph `_root_.Graph.ofSimpleGraph S` associated to a simple graph `S : SimpleGraph α`
is vertex-transitive if and only if `S` acts transitively on `α` by simple-graph automorphisms. -/
theorem ofSimpleGraph_isVertexTransitive_iff {S : SimpleGraph α} :
    IsVertexTransitive (_root_.Graph.ofSimpleGraph S) ↔ ∀ u v : α, ∃ φ : S ≃g S, φ u = v := by
  constructor
  · intro h u v
    obtain ⟨φ, hφ⟩ := h ⟨u, trivial⟩ ⟨v, trivial⟩
    exact ⟨Iso.toSimpleGraphIsoOfSimple φ,
      by simpa [Aut.smul_vertex_def] using congrArg Subtype.val hφ⟩
  · intro h u v
    obtain ⟨e, he⟩ := h u.1 v.1
    exact ⟨Iso.ofSimpleGraphIso e, Subtype.ext (by simpa [Aut.smul_vertex_def] using he)⟩

end VertexTransitive

/-! ### 5. Orbit-Induced Connected Components -/

section OrbitComponents

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Any two connected components of a vertex-transitive multigraph are isomorphic. -/
theorem IsVertexTransitive.nonempty_iso_of_isConnectedComponentOf (hG : IsVertexTransitive G)
    {C₁ C₂ : Graph α β} (hC₁ : C₁.IsConnectedComponentOf G)
    (hC₂ : C₂.IsConnectedComponentOf G) : Nonempty (C₁.Iso C₂) := by
  obtain ⟨x₁, hx₁⟩ := hC₁.nonempty
  obtain ⟨x₂, hx₂⟩ := hC₂.nonempty
  let u₁ : V(G) := ⟨x₁, hC₁.le.vertexSet_mono hx₁⟩
  let u₂ : V(G) := ⟨x₂, hC₂.le.vertexSet_mono hx₂⟩
  obtain ⟨φ, hφ⟩ := hG u₁ u₂
  have hx₂_map : x₂ ∈ V(Iso.mapSubgraph φ C₁ hC₁.le) := by
    change (u₂ : α) ∈ _root_.Graph.Iso.mapVertexSet φ V(C₁)
    rw [_root_.Graph.Iso.mem_mapVertexSet_iff φ V(C₁) u₂, ← hφ, Aut.smul_vertex_def,
      Equiv.symm_apply_apply]
    exact hx₁
  have hEq : Iso.mapSubgraph φ C₁ hC₁.le = C₂ :=
    (Iso.mapSubgraph_isConnectedComponentOf φ hC₁).eq_of_mem_of_mem hC₂ hx₂_map hx₂
  exact ⟨Iso.copyRight (Iso.restrictSubgraph φ hC₁.le) hEq⟩

/-- Every connected component of a vertex-transitive multigraph is itself vertex-transitive. -/
theorem IsVertexTransitive.of_isConnectedComponentOf (hG : IsVertexTransitive G) {C : Graph α β}
    (hC : C.IsConnectedComponentOf G) : IsVertexTransitive C := by
  intro u v
  let u' : V(G) := ⟨u.1, hC.le.vertexSet_mono u.2⟩
  let v' : V(G) := ⟨v.1, hC.le.vertexSet_mono v.2⟩
  obtain ⟨φ, hφ⟩ := hG u' v'
  have hv_map : v.1 ∈ V(Iso.mapSubgraph φ C hC.le) := by
    change (v' : α) ∈ _root_.Graph.Iso.mapVertexSet φ V(C)
    rw [_root_.Graph.Iso.mem_mapVertexSet_iff φ V(C) v', ← hφ, Aut.smul_vertex_def,
      Equiv.symm_apply_apply]
    exact u.2
  have hEq : Iso.mapSubgraph φ C hC.le = C :=
    (Iso.mapSubgraph_isConnectedComponentOf φ hC).eq_of_mem_of_mem hC hv_map v.2
  refine ⟨Iso.copyRight (Iso.restrictSubgraph φ hC.le) hEq, Subtype.ext ?_⟩
  rw [Aut.smul_vertex_def, Iso.coe_copyRight_vertexEquiv_apply,
    Iso.coe_restrictSubgraph_vertexEquiv_apply, ← Aut.smul_vertex_def]
  exact congrArg Subtype.val hφ

/-- The multigraph `G.induce (Subtype.val '' A)` induced on a single `Aut G`-orbit `A ⊆ V(G)` is
vertex-transitive. -/
theorem isVertexTransitive_induce_orbit {A : Set V(G)}
    (hA : ∃ v₀ : V(G), A = MulAction.orbit (Aut G) v₀) :
    IsVertexTransitive (G.induce (Subtype.val '' A)) := by
  obtain ⟨v₀, rfl⟩ := hA
  have hInv : PaperLib.MulAction.IsInvariantSet (Aut G) (MulAction.orbit (Aut G) v₀) :=
    PaperLib.MulAction.isInvariantSet_orbit v₀
  intro u v
  obtain ⟨u₀, ⟨g₁, rfl⟩, hu₀⟩ := u.2
  obtain ⟨v₀', ⟨g₂, rfl⟩, hv₀'⟩ := v.2
  refine ⟨(g₂ * g₁⁻¹).restrictInduce hInv, Subtype.ext ?_⟩
  have hu_sub : (⟨u.1, Subtype.coe_image_subset V(G) _ u.2⟩ : V(G)) = g₁ • v₀ :=
    Subtype.ext hu₀.symm
  rw [Aut.coe_smul_restrictInduce, hu_sub, mul_smul, inv_smul_smul]
  exact hv₀'

/-- Any two connected components of the subgraph `G.induce (Subtype.val '' A)` induced on a single
`Aut G`-orbit `A` are isomorphic as multigraphs. -/
theorem nonempty_iso_of_isConnectedComponentOf_induce_orbit {A : Set V(G)}
    (hA : ∃ v₀ : V(G), A = MulAction.orbit (Aut G) v₀) {C₁ C₂ : Graph α β}
    (hC₁ : C₁.IsConnectedComponentOf (G.induce (Subtype.val '' A)))
    (hC₂ : C₂.IsConnectedComponentOf (G.induce (Subtype.val '' A))) :
    Nonempty (C₁.Iso C₂) :=
  IsVertexTransitive.nonempty_iso_of_isConnectedComponentOf
    (isVertexTransitive_induce_orbit hA) hC₁ hC₂

/-- Every connected component of the subgraph `G.induce (Subtype.val '' A)` induced on a single
`Aut G`-orbit `A` is vertex-transitive. -/
theorem isVertexTransitive_of_isConnectedComponentOf_induce_orbit {A : Set V(G)}
    (hA : ∃ v₀ : V(G), A = MulAction.orbit (Aut G) v₀) {C : Graph α β}
    (hC : C.IsConnectedComponentOf (G.induce (Subtype.val '' A))) :
    IsVertexTransitive C :=
  IsVertexTransitive.of_isConnectedComponentOf (isVertexTransitive_induce_orbit hA) hC

end OrbitComponents

/-! ### 6. Orbit Bipartite Neighborhood Expansion -/

section OrbitBipartiteExpansion

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem ncard_orbit_neighbor_eq_of_mem_orbit {u w : V(G)} {a₁ a₂ : V(G)}
    (ha₁ : a₁ ∈ MulAction.orbit (Aut G) u) (ha₂ : a₂ ∈ MulAction.orbit (Aut G) u) :
    {b ∈ MulAction.orbit (Aut G) w | G.Adj (a₁ : α) (b : α)}.ncard =
      {b ∈ MulAction.orbit (Aut G) w | G.Adj (a₂ : α) (b : α)}.ncard := by
  obtain ⟨g₁, rfl⟩ := ha₁
  obtain ⟨g₂, rfl⟩ := ha₂
  let φ : Aut G := g₂ * g₁⁻¹
  have hφa : φ • (g₁ • u) = g₂ • u := by simp [φ, mul_smul]
  have hInvW : PaperLib.MulAction.IsInvariantSet (Aut G) (MulAction.orbit (Aut G) w) :=
    PaperLib.MulAction.isInvariantSet_orbit w
  have himg :
      (fun b : V(G) ↦ φ • b) ''
          {b ∈ MulAction.orbit (Aut G) w | G.Adj ((g₁ • u : V(G)) : α) (b : α)} =
        {b ∈ MulAction.orbit (Aut G) w | G.Adj ((g₂ • u : V(G)) : α) (b : α)} := by
    ext b
    constructor
    · rintro ⟨b', ⟨hb'W, hadj⟩, rfl⟩
      exact ⟨hInvW φ hb'W, hφa ▸ (Aut.adj_smul_iff φ (g₁ • u) b').mpr hadj⟩
    · rintro ⟨hbW, hadj⟩
      refine ⟨φ⁻¹ • b, ⟨hInvW φ⁻¹ hbW, (Aut.adj_smul_iff φ (g₁ • u) (φ⁻¹ • b)).mp ?_⟩,
        smul_inv_smul φ b⟩
      rwa [hφa, smul_inv_smul]
  have hinj : Function.Injective (fun b : V(G) ↦ φ • b) := fun x y h ↦ by
    simpa using congrArg (φ⁻¹ • ·) h
  rw [← himg]
  exact (Set.ncard_image_of_injective _ hinj).symm

/-- **Orbit Bipartite Neighborhood Expansion (natural-number form)**: if `A, B ⊆ V(G)` are finite
`Aut G`-orbits joined by at least one edge of `G`, and `S₁ ⊆ A` has `B`-neighborhood
`S₂ = {b ∈ B | ∃ a ∈ S₁, G.Adj a b}`, then `S₁.ncard * B.ncard ≤ S₂.ncard * A.ncard`. -/
theorem ncard_mul_le_ncard_orbit_neighbors {A B S₁ : Set V(G)}
    (hA_orb : ∃ u : V(G), A = MulAction.orbit (Aut G) u)
    (hB_orb : ∃ w : V(G), B = MulAction.orbit (Aut G) w)
    (hA : A.Finite) (hB : B.Finite)
    (hedg : ∃ a ∈ A, ∃ b ∈ B, G.Adj (a : α) (b : α))
    (hS₁ : S₁ ⊆ A) :
    S₁.ncard * B.ncard ≤ {b ∈ B | ∃ a ∈ S₁, G.Adj (a : α) (b : α)}.ncard * A.ncard := by
  classical
  obtain ⟨u, rfl⟩ := hA_orb
  obtain ⟨w, rfl⟩ := hB_orb
  obtain ⟨a₀, ha₀, b₀, hb₀, hadj₀⟩ := hedg
  let S₂ : Set V(G) := {b ∈ MulAction.orbit (Aut G) w | ∃ a ∈ S₁, G.Adj (a : α) (b : α)}
  have hS₁_fin : S₁.Finite := hA.subset hS₁
  have hS₂_fin : S₂.Finite := hB.subset fun _ hb ↦ hb.1
  let FA : Finset V(G) := hA.toFinset
  let FB : Finset V(G) := hB.toFinset
  let FS₁ : Finset V(G) := hS₁_fin.toFinset
  let FS₂ : Finset V(G) := hS₂_fin.toFinset
  let dA : ℕ := {b ∈ MulAction.orbit (Aut G) w | G.Adj (a₀ : α) (b : α)}.ncard
  let dB : ℕ := {a ∈ MulAction.orbit (Aut G) u | G.Adj (a : α) (b₀ : α)}.ncard
  have hcard_NB : ∀ a ∈ MulAction.orbit (Aut G) u,
      (FB.filter (fun b : V(G) ↦ G.Adj (a : α) (b : α))).card = dA := by
    intro a ha
    have hset : ((FB.filter (fun b : V(G) ↦ G.Adj (a : α) (b : α)) : Finset V(G)) : Set V(G)) =
        {b ∈ MulAction.orbit (Aut G) w | G.Adj (a : α) (b : α)} := by ext b; simp [FB]
    rw [← Set.ncard_coe_finset, hset]
    exact ncard_orbit_neighbor_eq_of_mem_orbit ha ha₀
  have hcard_NA : ∀ b ∈ MulAction.orbit (Aut G) w,
      (FA.filter (fun a : V(G) ↦ G.Adj (a : α) (b : α))).card = dB := by
    intro b hb
    have hset : ((FA.filter (fun a : V(G) ↦ G.Adj (a : α) (b : α)) : Finset V(G)) : Set V(G)) =
        {a ∈ MulAction.orbit (Aut G) u | G.Adj (b : α) (a : α)} := by
      ext a; simp [FA, _root_.Graph.adj_comm]
    have hset₀ : {a ∈ MulAction.orbit (Aut G) u | G.Adj (a : α) (b₀ : α)} =
        {a ∈ MulAction.orbit (Aut G) u | G.Adj (b₀ : α) (a : α)} := by
      ext a; simp [_root_.Graph.adj_comm]
    rw [← Set.ncard_coe_finset, hset]
    exact (ncard_orbit_neighbor_eq_of_mem_orbit hb hb₀).trans (congrArg Set.ncard hset₀.symm)
  have h_bireg :
      (MulAction.orbit (Aut G) u).ncard * dA = (MulAction.orbit (Aut G) w).ncard * dB := by
    have hsum : ∑ a ∈ FA, (FB.filter (fun b : V(G) ↦ G.Adj (a : α) (b : α))).card =
        ∑ b ∈ FB, (FA.filter (fun a : V(G) ↦ G.Adj (a : α) (b : α))).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have hLHS : ∑ a ∈ FA, (FB.filter (fun b : V(G) ↦ G.Adj (a : α) (b : α))).card =
        (MulAction.orbit (Aut G) u).ncard * dA := by
      rw [Finset.sum_congr rfl fun a ha ↦ hcard_NB a (hA.mem_toFinset.mp ha),
        Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hRHS : ∑ b ∈ FB, (FA.filter (fun a : V(G) ↦ G.Adj (a : α) (b : α))).card =
        (MulAction.orbit (Aut G) w).ncard * dB := by
      rw [Finset.sum_congr rfl fun b hb ↦ hcard_NA b (hB.mem_toFinset.mp hb),
        Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hLHS.symm.trans (hsum.trans hRHS)
  have hM_eq :
      ∑ a ∈ FS₁, (FS₂.filter (fun b : V(G) ↦ G.Adj (a : α) (b : α))).card = S₁.ncard * dA := by
    have hrow : ∀ a ∈ FS₁,
        (FS₂.filter (fun b : V(G) ↦ G.Adj (a : α) (b : α))).card = dA := by
      intro a haFS₁
      have haS₁ : a ∈ S₁ := hS₁_fin.mem_toFinset.mp haFS₁
      have hfeq : FS₂.filter (fun b : V(G) ↦ G.Adj (a : α) (b : α)) =
          FB.filter (fun b : V(G) ↦ G.Adj (a : α) (b : α)) := by
        ext b
        simp only [Finset.mem_filter, FS₂, FB, Set.Finite.mem_toFinset]
        exact ⟨fun ⟨hb, hadj⟩ ↦ ⟨hb.1, hadj⟩, fun ⟨hb, hadj⟩ ↦ ⟨⟨hb, a, haS₁, hadj⟩, hadj⟩⟩
      rw [hfeq]
      exact hcard_NB a (hS₁ haS₁)
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset,
      Set.Finite.coe_toFinset]
  have hM_le :
      ∑ a ∈ FS₁, (FS₂.filter (fun b : V(G) ↦ G.Adj (a : α) (b : α))).card ≤ S₂.ncard * dB := by
    have hswap : ∑ a ∈ FS₁, (FS₂.filter (fun b : V(G) ↦ G.Adj (a : α) (b : α))).card =
        ∑ b ∈ FS₂, (FS₁.filter (fun a : V(G) ↦ G.Adj (a : α) (b : α))).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    have hcol : ∀ b ∈ FS₂,
        (FS₁.filter (fun a : V(G) ↦ G.Adj (a : α) (b : α))).card ≤ dB := by
      intro b hbFS₂
      have hbS₂ : b ∈ S₂ := hS₂_fin.mem_toFinset.mp hbFS₂
      have hsub : FS₁.filter (fun a : V(G) ↦ G.Adj (a : α) (b : α)) ⊆
          FA.filter (fun a : V(G) ↦ G.Adj (a : α) (b : α)) := by
        intro a ha
        simp only [Finset.mem_filter, FS₁, FA, Set.Finite.mem_toFinset] at ha ⊢
        exact ⟨hS₁ ha.1, ha.2⟩
      exact (Finset.card_le_card hsub).trans_eq (hcard_NA b hbS₂.1)
    calc
      ∑ b ∈ FS₂, (FS₁.filter (fun a : V(G) ↦ G.Adj (a : α) (b : α))).card
          ≤ ∑ _b ∈ FS₂, dB := Finset.sum_le_sum hcol
      _ = S₂.ncard * dB := by
        rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hdB_sub :
      {a ∈ MulAction.orbit (Aut G) u | G.Adj (a : α) (b₀ : α)} ⊆ MulAction.orbit (Aut G) u :=
    fun _ ha ↦ ha.1
  have hdB_pos : 0 < dB := (Set.ncard_pos (hA.subset hdB_sub)).mpr ⟨a₀, ha₀, hadj₀⟩
  apply Nat.le_of_mul_le_mul_right _ hdB_pos
  calc
    S₁.ncard * (MulAction.orbit (Aut G) w).ncard * dB
        = S₁.ncard * ((MulAction.orbit (Aut G) w).ncard * dB) := Nat.mul_assoc _ _ _
    _ = S₁.ncard * ((MulAction.orbit (Aut G) u).ncard * dA) := by rw [← h_bireg]
    _ = (S₁.ncard * dA) * (MulAction.orbit (Aut G) u).ncard := by ring
    _ ≤ (S₂.ncard * dB) * (MulAction.orbit (Aut G) u).ncard :=
      Nat.mul_le_mul_right _ (hM_eq ▸ hM_le)
    _ = S₂.ncard * (MulAction.orbit (Aut G) u).ncard * dB := by ring

/-- **Orbit Bipartite Neighborhood Expansion (rational ratio form)**: for finite `Aut G`-orbits
`A, B ⊆ V(G)` joined by at least one edge and `S₁ ⊆ A`,
`(S₁.ncard : ℚ) * ((B.ncard : ℚ) / (A.ncard : ℚ)) ≤ (S₂.ncard : ℚ)`. -/
theorem div_le_ncard_orbit_neighbors_rat {A B S₁ : Set V(G)}
    (hA_orb : ∃ u : V(G), A = MulAction.orbit (Aut G) u)
    (hB_orb : ∃ w : V(G), B = MulAction.orbit (Aut G) w)
    (hA : A.Finite) (hB : B.Finite)
    (hedg : ∃ a ∈ A, ∃ b ∈ B, G.Adj (a : α) (b : α))
    (hS₁ : S₁ ⊆ A) :
    (S₁.ncard : ℚ) * ((B.ncard : ℚ) / (A.ncard : ℚ)) ≤
      ({b ∈ B | ∃ a ∈ S₁, G.Adj (a : α) (b : α)}.ncard : ℚ) := by
  have ⟨a₀, ha₀, _⟩ := hedg
  have hA_pos : (0 : ℚ) < (A.ncard : ℚ) := Nat.cast_pos.mpr ((Set.ncard_pos hA).mpr ⟨a₀, ha₀⟩)
  have hmul : (S₁.ncard : ℚ) * (B.ncard : ℚ) ≤
      ({b ∈ B | ∃ a ∈ S₁, G.Adj (a : α) (b : α)}.ncard : ℚ) * (A.ncard : ℚ) := by
    exact_mod_cast ncard_mul_le_ncard_orbit_neighbors hA_orb hB_orb hA hB hedg hS₁
  rwa [← mul_div_assoc, div_le_iff₀ hA_pos]

/-- **Orbit Bipartite Neighborhood Expansion (real ratio form)**: for finite `Aut G`-orbits
`A, B ⊆ V(G)` joined by at least one edge and `S₁ ⊆ A`,
`(S₁.ncard : ℝ) * ((B.ncard : ℝ) / (A.ncard : ℝ)) ≤ (S₂.ncard : ℝ)`. -/
theorem div_le_ncard_orbit_neighbors_real {A B S₁ : Set V(G)}
    (hA_orb : ∃ u : V(G), A = MulAction.orbit (Aut G) u)
    (hB_orb : ∃ w : V(G), B = MulAction.orbit (Aut G) w)
    (hA : A.Finite) (hB : B.Finite)
    (hedg : ∃ a ∈ A, ∃ b ∈ B, G.Adj (a : α) (b : α))
    (hS₁ : S₁ ⊆ A) :
    (S₁.ncard : ℝ) * ((B.ncard : ℝ) / (A.ncard : ℝ)) ≤
      ({b ∈ B | ∃ a ∈ S₁, G.Adj (a : α) (b : α)}.ncard : ℝ) := by
  have ⟨a₀, ha₀, _⟩ := hedg
  have hA_pos : (0 : ℝ) < (A.ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hA).mpr ⟨a₀, ha₀⟩)
  have hmul : (S₁.ncard : ℝ) * (B.ncard : ℝ) ≤
      ({b ∈ B | ∃ a ∈ S₁, G.Adj (a : α) (b : α)}.ncard : ℝ) * (A.ncard : ℝ) := by
    exact_mod_cast ncard_mul_le_ncard_orbit_neighbors hA_orb hB_orb hA hB hedg hS₁
  rwa [← mul_div_assoc, div_le_iff₀ hA_pos]

end OrbitBipartiteExpansion

/-! ### 7. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Every two-vertex multigraph `_root_.Graph.banana u v F` (with arbitrary edge set `F`) is
vertex-transitive. -/
theorem isVertexTransitive_banana {α : Type u} {β : Type v} (u v : α) (F : Set β) :
    IsVertexTransitive (_root_.Graph.banana u v F) := by
  classical
  let u' : V(_root_.Graph.banana u v F) := ⟨u, by simp⟩
  let v' : V(_root_.Graph.banana u v F) := ⟨v, by simp⟩
  have hmem : ∀ z : V(_root_.Graph.banana u v F), z = u' ∨ z = v' := fun z ↦ by
    rcases z.2 with hz | hz
    · exact Or.inl (Subtype.ext hz)
    · exact Or.inr (Subtype.ext hz)
  by_cases huv : u' = v'
  · intro x y
    rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl <;> exact ⟨1, by simp [huv]⟩
  · have huv_val : u ≠ v := fun h ↦ huv (Subtype.ext h)
    let σ : Aut (_root_.Graph.banana u v F) :=
      { vertexEquiv := Equiv.swap u' v'
        edgeEquiv := Equiv.refl E(_root_.Graph.banana u v F)
        map_isLink_iff := fun e a b ↦ by
          rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl <;>
            simp [u', v', Equiv.swap_apply_left, Equiv.swap_apply_right,
              huv_val, huv_val.symm, or_comm] }
    intro x y
    rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨σ, Equiv.swap_apply_left u' v'⟩
    · exact ⟨σ, Equiv.swap_apply_right u' v'⟩
    · exact ⟨1, one_smul _ _⟩

/-- Concrete positive witness: the loopless two-edge multigraph
`_root_.Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))` on `Fin 2` is vertex-transitive. -/
theorem isVertexTransitive_banana_fin_two :
    IsVertexTransitive (_root_.Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))) :=
  isVertexTransitive_banana 0 1 {0, 1}

/-- The positive witness `_root_.Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))` has two
distinct parallel edges between `0` and `1`, so it is genuinely non-simple. -/
theorem not_simple_banana_fin_two :
    ¬ (_root_.Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))).Simple := by
  intro hS
  have h0 : (_root_.Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))).IsLink 0 0 1 := by simp
  have h1 : (_root_.Graph.banana (0 : Fin 2) 1 ({0, 1} : Set (Fin 2))).IsLink 1 0 1 := by simp
  exact absurd (h0.eq h1) (by decide)

/-- Concrete negative witness: the three-vertex path multigraph
`_root_.Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)` is not vertex-transitive. -/
theorem not_isVertexTransitive_ofSimpleGraph_pathGraph_three :
    ¬ IsVertexTransitive (_root_.Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) := by
  rw [ofSimpleGraph_isVertexTransitive_iff]
  intro h
  obtain ⟨φ, hφ⟩ := h 1 0
  have hadj0 : (SimpleGraph.pathGraph 3).Adj (φ 1) (φ 0) :=
    φ.map_rel_iff.mpr (by simp [SimpleGraph.pathGraph_adj])
  have hadj2 : (SimpleGraph.pathGraph 3).Adj (φ 1) (φ 2) :=
    φ.map_rel_iff.mpr (by simp [SimpleGraph.pathGraph_adj])
  rw [hφ, SimpleGraph.pathGraph_adj] at hadj0 hadj2
  have h0_eq : φ 0 = 1 := Fin.ext (by omega)
  have h2_eq : φ 2 = 1 := Fin.ext (by omega)
  exact absurd (φ.injective (h0_eq.trans h2_eq.symm)) (by decide)

end Witnesses

end PaperLib.Graph
