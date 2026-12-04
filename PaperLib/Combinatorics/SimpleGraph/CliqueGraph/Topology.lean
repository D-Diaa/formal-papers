module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import PaperLib.Combinatorics.SimpleGraph.CliqueGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.OneComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import PaperLib.AlgebraicTopology.Sphere.DimensionInvariance
import PaperLib.Combinatorics.SimpleGraph.OneComplex.FundamentalGroup
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
import TauCeti.Geometry.Sphere.Circle

/-!
# Topological Clique Complexes of Triangle-Free and Octahedral Graphs

This module connects Whitney clique complexes `G.cliqueComplex`, topological `1`-complexes
`G.OneComplex`, and maximal-clique graphs `PaperLib.SimpleGraph.maxCliqueGraph G` to homotopy
types of sphere wedges and Euclidean spheres under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Simplicial isomorphism invariance and triangle-free `1`-complexes**:
   Every graph isomorphism `G ≃g H` induces a canonical homeomorphism on geometric realizations of
   Whitney clique complexes (`PaperLib.SimpleGraph.Iso.cliqueComplexRealizationHomeomorph`).
   Whenever `G` is triangle-free (`G.CliqueFree 3`), `Realization G.cliqueComplex` is canonically
   homeomorphic to `G.OneComplex`
   (`PaperLib.SimpleGraph.cliqueComplexRealizationHomeomorphOneComplex`), and for finite connected
   triangle-free graphs it is homotopy equivalent to a finite wedge of circles / `1`-spheres.
2. **Octahedral clique complexes and spheres**:
   For every `n ≥ 1`, the geometric realization of `(octahedralGraph n).cliqueComplex` is
   homeomorphic to `TopCat.sphere.{0} (n - 1)`
   (`PaperLib.SimpleGraph.octahedralGraphRealizationHomeomorphSphere`). In particular,
   `|O_3| ≃ₜ S^2` is homotopy equivalent to the single-summand sphere wedge `⋁_{Fin 1} S^2`.
3. **Iterated clique-graph witnesses and non-`K`-invariance**:
   For every `n ≥ 1`, `maxCliqueGraph (octahedralGraph n) ≃g octahedralGraph (2 ^ (n - 1))`
   (`PaperLib.SimpleGraph.octahedralGraphMaxCliqueGraphIso`). For `n = 3`, `K(O_3) ≃g O_4`, so
   `|O_3| ≃ₜ S^2` and `|K(O_3)| ≃ₜ S^3` are not homotopy equivalent
   (`PaperLib.SimpleGraph.not_isHomotopyKInvariant_octahedralGraph_three`), whereas for `C_4` the
   clique complex has the homotopy type of a single circle
   (`PaperLib.SimpleGraph.exists_homotopyEquiv_wedgeCircle_cycleGraph_four`).

## Main definitions

- **Graph isomorphism functoriality & triangle-free `1`-complexes**:
  `PaperLib.SimpleGraph.Iso.cliqueComplexRealizationHomeomorph`,
  `PaperLib.SimpleGraph.cliqueComplexRealizationHomeomorphOneComplex`,
  `PaperLib.SimpleGraph.wedgeCircleHomeomorphSphereWedge`.
- **Octahedral sphere homeomorphism & single-summand sphere wedges**:
  `PaperLib.SimpleGraph.sphereHomeomorphSphereWedgeOfUnique`,
  `PaperLib.SimpleGraph.sphereHomeomorphSphereWedgeSingle`,
  `PaperLib.SimpleGraph.octahedralGraphRealizationHomeomorphSphere`.
- **Concrete octahedral clique-graph isomorphisms**:
  `PaperLib.SimpleGraph.octahedralGraphMaxCliqueGraphIso`,
  `PaperLib.SimpleGraph.octahedralGraphThreeMaxCliqueGraphIso`.

## Main results

- **Triangle-free `1`-complexes & circle wedges**:
  `PaperLib.SimpleGraph.card_support_le_two_of_cliqueFree_three`,
  `PaperLib.SimpleGraph.Connected.nonempty_homotopyEquiv_wedgeCircle_of_cliqueFree_three`,
  `PaperLib.SimpleGraph.Connected.exists_homotopyEquiv_wedgeCircle_of_cliqueFree_three`,
  `PaperLib.SimpleGraph.Connected.exists_homotopyEquiv_sphereWedge_of_cliqueFree_three`.
- **Octahedral sphere wedges**:
  `PaperLib.SimpleGraph.octahedralGraph_three_realization_homotopyEquiv_sphereWedge`.
- **Concrete octahedral and `4`-cycle witnesses**:
  `PaperLib.SimpleGraph.octahedralGraph_maxCliqueGraph_iso_octahedralGraph_pow`,
  `PaperLib.SimpleGraph.not_nonempty_realization_homotopyEquiv_maxCliqueGraph_octahedralGraph`,
  `PaperLib.SimpleGraph.not_isHomotopyKInvariant_octahedralGraph_three`,
  `PaperLib.SimpleGraph.exists_homotopyEquiv_wedgeCircle_cycleGraph_four`.

## References

- M. E. Frías-Armenta, V. Neumann-Lara, and M. A. Pizaña, "Dismantlings and iterated clique
  graphs," *Discrete Math.* **282** (2004), no. 1–3, 263–265,
  `doi:10.1016/j.disc.2003.12.011`.
- D. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics **21**,
  Springer, 2007, `doi:10.1007/978-3-540-71962-5`.
- F. Larrión, V. Neumann-Lara, and M. A. Pizaña, "Whitney triangulations, local girth and
  iterated clique graphs," *Discrete Math.* (2002), `doi:10.1016/s0012-365x(02)00266-2`.
- J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics **212**, Springer,
  2002, `doi:10.1007/978-1-4613-0039-7`.
- E. Prisner, "Convergence of iterated clique graphs," *Discrete Math.* **103** (1992), no. 2,
  199–207, `doi:10.1016/0012-365x(92)90270-p`.
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

noncomputable section

open Metric
open scoped ContinuousMap

/-! ### 1. Graph Isomorphism Functoriality on Clique Complex Realizations -/

section IsoRealization

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph isomorphism `e : G ≃g H` induces a canonical homeomorphism between the geometric
realizations of the Whitney clique complexes `G.cliqueComplex` and `H.cliqueComplex`. -/
def Iso.cliqueComplexRealizationHomeomorph (e : G ≃g H) :
    AbstractSimplicialComplex.Realization G.cliqueComplex ≃ₜ
      AbstractSimplicialComplex.Realization H.cliqueComplex := by
  classical
  refine PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    e.toHom.cliqueComplexMap e.symm.toHom.cliqueComplexMap ?_ ?_
  · apply DFunLike.ext; intro v; simp
  · apply DFunLike.ext; intro w; simp

@[simp, grind =]
theorem Iso.cliqueComplexRealizationHomeomorph_apply_val (e : G ≃g H)
    (x : AbstractSimplicialComplex.Realization G.cliqueComplex) :
    (Iso.cliqueComplexRealizationHomeomorph e x : W →₀ ℝ) = Finsupp.mapDomain e x.1 := by
  classical simp [Iso.cliqueComplexRealizationHomeomorph]

@[simp, grind =]
theorem Iso.cliqueComplexRealizationHomeomorph_vertex (e : G ≃g H) (v : V) :
    Iso.cliqueComplexRealizationHomeomorph e
        (AbstractSimplicialComplex.vertex G.cliqueComplex v) =
      AbstractSimplicialComplex.vertex H.cliqueComplex (e v) := by
  apply Subtype.ext; simp

@[simp, grind =]
theorem Iso.cliqueComplexRealizationHomeomorph_symm (e : G ≃g H) :
    (Iso.cliqueComplexRealizationHomeomorph e).symm =
      Iso.cliqueComplexRealizationHomeomorph e.symm := by
  ext x : 1; apply Subtype.ext
  rw [Iso.cliqueComplexRealizationHomeomorph_apply_val]
  classical simp [Iso.cliqueComplexRealizationHomeomorph]

end IsoRealization

/-! ### 2. Triangle-Free Clique Complexes and 1-Complexes -/

section TriangleFreeOneComplex

variable {V : Type*}

/-- In the geometric realization of the clique complex of a triangle-free graph `G`, the
barycentric support of every point has cardinality at most `2`. -/
theorem card_support_le_two_of_cliqueFree_three {G : SimpleGraph V} (hfree : G.CliqueFree 3)
    (x : AbstractSimplicialComplex.Realization G.cliqueComplex) : x.1.support.card ≤ 2 := by
  by_contra! hgt
  have hcl : G.IsClique (x.1.support : Set V) :=
    (mem_cliqueComplex_iff.mp (AbstractSimplicialComplex.support_mem G.cliqueComplex x)).2
  obtain ⟨τ, hτσ, hτcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ x.1.support.card)
  exact hfree τ ⟨hcl.subset (Finset.coe_subset.mpr hτσ), hτcard⟩

private def edgeCliqueFace (G : SimpleGraph V) (e : G.edgeSet) :
    TauCeti.SetLike.Face G.cliqueComplex := by
  classical
  refine ⟨{G.defaultOrientation.src e, G.defaultOrientation.dst e}, ?_⟩
  rw [mem_cliqueComplex_iff, Finset.coe_insert, Finset.coe_singleton, isClique_pair]
  exact ⟨Finset.insert_nonempty _ _, fun _ ↦ G.defaultOrientation.adj_src_dst e⟩

private def edgeStandardSegment (G : SimpleGraph V) (e : G.edgeSet) (t : unitInterval) :
    AbstractSimplicialComplex.StandardSimplex (edgeCliqueFace G e).1 := by
  classical
  let u := G.defaultOrientation.src e; let v := G.defaultOrientation.dst e
  have hface : (edgeCliqueFace G e).1 = {u, v} := by simp [edgeCliqueFace, u, v]
  let b₀ : AbstractSimplicialComplex.StandardSimplex (edgeCliqueFace G e).1 :=
    ⟨Finsupp.single u 1, subset_convexHull ℝ _ <| Finset.mem_coe.mpr <|
      Finset.mem_image.mpr ⟨u, hface ▸ Finset.mem_insert_self u {v}, rfl⟩⟩
  let b₁ : AbstractSimplicialComplex.StandardSimplex (edgeCliqueFace G e).1 :=
    ⟨Finsupp.single v 1, subset_convexHull ℝ _ <| Finset.mem_coe.mpr <|
      Finset.mem_image.mpr ⟨v, hface ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v), rfl⟩⟩
  exact AbstractSimplicialComplex.StandardSimplex.lineMap b₀ b₁ t

private lemma edgeStandardSegment_val (G : SimpleGraph V) (e : G.edgeSet) (t : unitInterval) :
    (edgeStandardSegment G e t : V →₀ ℝ) =
      (1 - (t : ℝ)) • Finsupp.single (G.defaultOrientation.src e) 1 +
        (t : ℝ) • Finsupp.single (G.defaultOrientation.dst e) 1 := by
  rw [edgeStandardSegment, AbstractSimplicialComplex.StandardSimplex.coe_lineMap,
    AffineMap.lineMap_apply_module]

private lemma continuous_edgeStandardSegment (G : SimpleGraph V) (e : G.edgeSet) :
    Continuous (edgeStandardSegment G e) := by
  refine continuous_induced_rng.mpr (continuous_pi fun w ↦ Continuous.congr
    (f := fun t : unitInterval ↦
      (1 - (t : ℝ)) * (Finsupp.single (G.defaultOrientation.src e) (1 : ℝ) w) +
        (t : ℝ) * (Finsupp.single (G.defaultOrientation.dst e) (1 : ℝ) w))
    (by fun_prop) fun t ↦ ?_)
  change _ = (edgeStandardSegment G e t : V →₀ ℝ) w
  rw [edgeStandardSegment_val]; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

private def oneComplexToCliqueRealization (G : SimpleGraph V) :
    G.OneComplex → AbstractSimplicialComplex.Realization G.cliqueComplex :=
  G.descend (AbstractSimplicialComplex.vertex G.cliqueComplex)
    (fun e t ↦ AbstractSimplicialComplex.faceInclusion G.cliqueComplex (edgeCliqueFace G e)
      (edgeStandardSegment G e t))
    (fun e ↦ Subtype.ext <| by
      rw [AbstractSimplicialComplex.faceInclusion_val, edgeStandardSegment_val]; simp)
    (fun e ↦ Subtype.ext <| by
      rw [AbstractSimplicialComplex.faceInclusion_val, edgeStandardSegment_val]; simp)

private lemma continuous_oneComplexToCliqueRealization (G : SimpleGraph V) :
    Continuous (oneComplexToCliqueRealization G) :=
  G.continuous_descend _ _ _ _ fun e ↦
    (AbstractSimplicialComplex.continuous_faceInclusion G.cliqueComplex (edgeCliqueFace G e)).comp
      (continuous_edgeStandardSegment G e)

private def cliqueRealizationToOneComplex {G : SimpleGraph V} (hfree : G.CliqueFree 3)
    (x : AbstractSimplicialComplex.Realization G.cliqueComplex) : G.OneComplex := by
  classical
  exact if h1 : x.1.support.card = 1 then G.vertexMap (Finset.card_eq_one.mp h1).choose
  else
    let hmem := mem_cliqueComplex_iff.mp (AbstractSimplicialComplex.support_mem G.cliqueComplex x)
    let h2 : x.1.support.card = 2 := by
      have := Finset.card_pos.mpr hmem.1; have := card_support_le_two_of_cliqueFree_three hfree x
      omega
    let hp := Finset.card_eq_two.mp h2
    let u := hp.choose; let v := hp.choose_spec.choose
    let huv : u ≠ v := hp.choose_spec.choose_spec.1
    let hsupp : x.1.support = {u, v} := hp.choose_spec.choose_spec.2
    let hadj : G.Adj u v := hmem.2 (hsupp ▸ Finset.mem_insert_self u {v})
      (hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
    G.edgeMap e ⟨x.1 (G.defaultOrientation.dst e),
      AbstractSimplicialComplex.Realization.nonneg G.cliqueComplex x _,
      AbstractSimplicialComplex.Realization.le_one G.cliqueComplex x _⟩

private lemma cliqueRealizationToOneComplex_of_support_eq_singleton {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) {x : AbstractSimplicialComplex.Realization G.cliqueComplex} {w : V}
    (hx : x.1.support = {w}) : cliqueRealizationToOneComplex hfree x = G.vertexMap w := by
  classical
  have h1 : x.1.support.card = 1 := by rw [hx, Finset.card_singleton]
  dsimp only [cliqueRealizationToOneComplex]; rw [dite_eq_left h1]
  exact congrArg G.vertexMap
    (Finset.singleton_injective ((Finset.card_eq_one.mp h1).choose_spec.symm.trans hx))

private lemma sum_src_dst_eq_one_of_support_subset_edge {G : SimpleGraph V}
    {x : AbstractSimplicialComplex.Realization G.cliqueComplex} {e₀ : G.edgeSet}
    (hsub : ∀ w ∈ x.1.support, w ∈ e₀.1) :
    x.1 (G.defaultOrientation.src e₀) + x.1 (G.defaultOrientation.dst e₀) = 1 := by
  classical
  have hsupp_sub : x.1.support ⊆
      ({G.defaultOrientation.src e₀, G.defaultOrientation.dst e₀} : Finset V) := fun w hw ↦
    (G.defaultOrientation.mem_iff.mp (hsub w hw)).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _)
      fun h ↦ h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hsum := AbstractSimplicialComplex.Realization.sum_eq_one G.cliqueComplex x
  rwa [Finsupp.sum_of_support_subset x.1 hsupp_sub (fun _ r ↦ r) (fun _ _ ↦ rfl),
    Finset.sum_pair (G.defaultOrientation.src_ne_dst e₀)] at hsum

private lemma cliqueRealizationToOneComplex_of_support_subset_edge {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) {x : AbstractSimplicialComplex.Realization G.cliqueComplex}
    {e₀ : G.edgeSet} (hsub : ∀ w ∈ x.1.support, w ∈ e₀.1) :
    cliqueRealizationToOneComplex hfree x =
      G.edgeMap e₀ ⟨x.1 (G.defaultOrientation.dst e₀),
        AbstractSimplicialComplex.Realization.nonneg G.cliqueComplex x _,
        AbstractSimplicialComplex.Realization.le_one G.cliqueComplex x _⟩ := by
  classical
  let u₀ := G.defaultOrientation.src e₀; let v₀ := G.defaultOrientation.dst e₀
  let t₀ : unitInterval := ⟨x.1 v₀,
    AbstractSimplicialComplex.Realization.nonneg G.cliqueComplex x v₀,
    AbstractSimplicialComplex.Realization.le_one G.cliqueComplex x v₀⟩
  have hsum := sum_src_dst_eq_one_of_support_subset_edge hsub
  by_cases h1 : x.1.support.card = 1
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    rw [cliqueRealizationToOneComplex_of_support_eq_singleton hfree hw]
    rcases G.defaultOrientation.mem_iff.mp (hsub w (hw ▸ Finset.mem_singleton_self w)) with
      rfl | rfl
    · have hv0 : x.1 v₀ = 0 := Finsupp.notMem_support_iff.mp <| by
        rw [hw, Finset.mem_singleton]; exact (G.defaultOrientation.src_ne_dst e₀).symm
      change G.vertexMap u₀ = G.edgeMap e₀ t₀
      rw [show t₀ = 0 from Subtype.ext hv0, G.edgeMap_zero]
    · have hu0 : x.1 u₀ = 0 := Finsupp.notMem_support_iff.mp <| by
        rw [hw, Finset.mem_singleton]; exact G.defaultOrientation.src_ne_dst e₀
      have hv1 : x.1 v₀ = 1 := by change x.1 u₀ + x.1 v₀ = 1 at hsum; linarith
      change G.vertexMap v₀ = G.edgeMap e₀ t₀
      rw [show t₀ = 1 from Subtype.ext hv1, G.edgeMap_one]
  · dsimp only [cliqueRealizationToOneComplex]; rw [dite_eq_right h1]
    set hmem := mem_cliqueComplex_iff.mp (AbstractSimplicialComplex.support_mem G.cliqueComplex x)
    set h2 : x.1.support.card = 2 := by
      have := Finset.card_pos.mpr hmem.1; have := card_support_le_two_of_cliqueFree_three hfree x
      omega
    set hp := Finset.card_eq_two.mp h2; set u := hp.choose; set v := hp.choose_spec.choose
    have huv : u ≠ v := hp.choose_spec.choose_spec.1
    have hsupp : x.1.support = {u, v} := hp.choose_spec.choose_spec.2
    have hu_mem : u ∈ e₀.1 := hsub u (hsupp ▸ Finset.mem_insert_self u {v})
    have hv_mem : v ∈ e₀.1 :=
      hsub v (hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have hsym : s(u, v) = e₀.1 := by
      rw [← G.defaultOrientation.mk_eq e₀, Sym2.eq_iff]
      rcases G.defaultOrientation.mem_iff.mp hu_mem with hu | hu <;>
        rcases G.defaultOrientation.mem_iff.mp hv_mem with hv | hv
      · exact absurd (hu.trans hv.symm) huv
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
      · exact absurd (hu.trans hv.symm) huv
    have hedge_eq : (⟨s(u, v), G.mem_edgeSet.mpr (hmem.2 (hsupp ▸ Finset.mem_insert_self u {v})
        (hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv)⟩ :
          G.edgeSet) = e₀ := Subtype.ext hsym
    rcases hedge_eq with rfl; rfl

private lemma continuous_cliqueRealizationToOneComplex {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) : Continuous (cliqueRealizationToOneComplex hfree) := by
  classical
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]; intro σ
  have hmem := mem_cliqueComplex_iff.mp σ.2
  have hpos : 0 < σ.1.card := Finset.card_pos.mpr hmem.1
  have hle2 : σ.1.card ≤ 2 := by
    by_contra! hgt
    obtain ⟨τ, hτσ, hτcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ σ.1.card)
    exact hfree τ ⟨hmem.2.subset (Finset.coe_subset.mpr hτσ), hτcard⟩
  rcases (by omega : σ.1.card = 1 ∨ σ.1.card = 2) with h1 | h2
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have hconst : cliqueRealizationToOneComplex hfree ∘
        AbstractSimplicialComplex.faceInclusion G.cliqueComplex σ = fun _ ↦ G.vertexMap w := by
      ext y
      have hsub : y.1.support ⊆ {w} := fun z hz ↦
        hw ▸ AbstractSimplicialComplex.StandardSimplex.support_subset y hz
      have hne : (AbstractSimplicialComplex.faceInclusion G.cliqueComplex σ y).1.support.Nonempty :=
        (mem_cliqueComplex_iff.mp (AbstractSimplicialComplex.support_mem G.cliqueComplex _)).1
      rw [AbstractSimplicialComplex.faceInclusion_val] at hne
      have hsupp : (AbstractSimplicialComplex.faceInclusion G.cliqueComplex σ y).1.support =
          {w} := by
        rw [AbstractSimplicialComplex.faceInclusion_val]
        exact (Finset.subset_singleton_iff.mp hsub).resolve_left hne.ne_empty
      exact cliqueRealizationToOneComplex_of_support_eq_singleton hfree hsupp
    rw [hconst]; exact continuous_const
  · obtain ⟨u, v, huv, hσ⟩ := Finset.card_eq_two.mp h2
    let e₀ : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr (hmem.2
      (hσ ▸ Finset.mem_insert_self u {v})
      (hσ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv)⟩
    have hfun : cliqueRealizationToOneComplex hfree ∘
        AbstractSimplicialComplex.faceInclusion G.cliqueComplex σ =
        fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
          G.edgeMap e₀ ⟨y.1 (G.defaultOrientation.dst e₀),
            AbstractSimplicialComplex.StandardSimplex.nonneg y _,
            by simpa [AbstractSimplicialComplex.faceInclusion_val] using
              AbstractSimplicialComplex.Realization.le_one G.cliqueComplex
                (AbstractSimplicialComplex.faceInclusion G.cliqueComplex σ y)
                (G.defaultOrientation.dst e₀)⟩ := by
      ext y; simp only [Function.comp_apply]
      rw [cliqueRealizationToOneComplex_of_support_subset_edge (e₀ := e₀) hfree]
      · exact congrArg (G.edgeMap e₀) (Subtype.ext (congrArg
          (fun f : V →₀ ℝ ↦ f (G.defaultOrientation.dst e₀))
          (AbstractSimplicialComplex.faceInclusion_val G.cliqueComplex σ y)))
      · intro w hw; rw [AbstractSimplicialComplex.faceInclusion_val] at hw
        have hwσ := AbstractSimplicialComplex.StandardSimplex.support_subset y hw
        rw [hσ, Finset.mem_insert, Finset.mem_singleton] at hwσ; exact Sym2.mem_iff.mpr hwσ
    rw [hfun]
    have hcoord : Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
        (y.1 : V → ℝ)) := continuous_induced_dom
    exact (G.continuous_edgeMap e₀).comp
      (Continuous.subtype_mk ((continuous_apply (G.defaultOrientation.dst e₀)).comp hcoord) _)

/-- For any triangle-free simple graph `G`, the geometric realization of its Whitney clique complex
`G.cliqueComplex` is canonically homeomorphic to its topological `1`-complex `G.OneComplex`. -/
def cliqueComplexRealizationHomeomorphOneComplex {G : SimpleGraph V} (hfree : G.CliqueFree 3) :
    AbstractSimplicialComplex.Realization G.cliqueComplex ≃ₜ G.OneComplex where
  toFun := cliqueRealizationToOneComplex hfree
  invFun := oneComplexToCliqueRealization G
  left_inv x := by
    classical
    have hmem := mem_cliqueComplex_iff.mp (AbstractSimplicialComplex.support_mem G.cliqueComplex x)
    have hpos : 0 < x.1.support.card := Finset.card_pos.mpr hmem.1
    have hle2 := card_support_le_two_of_cliqueFree_three hfree x
    rcases (by omega : x.1.support.card = 1 ∨ x.1.support.card = 2) with h1 | h2
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      rw [cliqueRealizationToOneComplex_of_support_eq_singleton hfree hw]
      exact (AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq G.cliqueComplex x
        hw).symm
    · obtain ⟨u, v, huv, hsupp⟩ := Finset.card_eq_two.mp h2
      let e₀ : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr (hmem.2
        (hsupp ▸ Finset.mem_insert_self u {v})
        (hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv)⟩
      have hsub : ∀ w ∈ x.1.support, w ∈ e₀.1 := fun w hw ↦ by
        rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hw; exact Sym2.mem_iff.mpr hw
      rw [cliqueRealizationToOneComplex_of_support_subset_edge hfree hsub]
      apply Subtype.ext; dsimp only [oneComplexToCliqueRealization]
      rw [G.descend_edgeMap, AbstractSimplicialComplex.faceInclusion_val, edgeStandardSegment_val]
      have hsum := sum_src_dst_eq_one_of_support_subset_edge hsub
      have hsrc_ne_dst := G.defaultOrientation.src_ne_dst e₀
      ext w; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      by_cases hw_src : w = G.defaultOrientation.src e₀
      · subst hw_src; simp [Ne.symm hsrc_ne_dst, eq_sub_of_add_eq hsum]
      · by_cases hw_dst : w = G.defaultOrientation.dst e₀
        · subst hw_dst; simp [hsrc_ne_dst]
        · rw [Finsupp.notMem_support_iff.mp fun hw ↦
            (G.defaultOrientation.mem_iff.mp (hsub w hw)).elim hw_src hw_dst]
          simp [Ne.symm hw_src, Ne.symm hw_dst]
  right_inv z := by
    induction z using G.oneComplex_ind with
    | hv v =>
      exact cliqueRealizationToOneComplex_of_support_eq_singleton hfree
        (AbstractSimplicialComplex.support_vertex G.cliqueComplex v)
    | he e t _ =>
      let x := oneComplexToCliqueRealization G (G.edgeMap e t)
      have hx_val : (x : V →₀ ℝ) =
          (1 - (t : ℝ)) • Finsupp.single (G.defaultOrientation.src e) 1 +
            (t : ℝ) • Finsupp.single (G.defaultOrientation.dst e) 1 := by
        dsimp only [x, oneComplexToCliqueRealization]
        rw [G.descend_edgeMap, AbstractSimplicialComplex.faceInclusion_val,
          edgeStandardSegment_val]
      have hsub : ∀ w ∈ x.1.support, w ∈ e.1 := fun w hw ↦ by
        by_contra hnot
        rcases not_or.mp (mt G.defaultOrientation.mem_iff.mpr hnot) with ⟨hnsrc, hndst⟩
        apply Finsupp.mem_support_iff.mp hw
        change (x : V →₀ ℝ) w = 0; rw [hx_val]; simp [Ne.symm hnsrc, Ne.symm hndst]
      change cliqueRealizationToOneComplex hfree x = G.edgeMap e t
      rw [cliqueRealizationToOneComplex_of_support_subset_edge hfree hsub]
      refine congrArg (G.edgeMap e) (Subtype.ext ?_)
      change (x : V →₀ ℝ) (G.defaultOrientation.dst e) = (t : ℝ)
      rw [hx_val]; simp [G.defaultOrientation.src_ne_dst e]
  continuous_toFun := continuous_cliqueRealizationToOneComplex hfree
  continuous_invFun := continuous_oneComplexToCliqueRealization G

@[simp, grind =]
theorem cliqueComplexRealizationHomeomorphOneComplex_vertex {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) (v : V) :
    cliqueComplexRealizationHomeomorphOneComplex hfree
      (AbstractSimplicialComplex.vertex G.cliqueComplex v) = G.vertexMap v := by
  exact cliqueRealizationToOneComplex_of_support_eq_singleton hfree
    (AbstractSimplicialComplex.support_vertex G.cliqueComplex v)

@[simp, grind =]
theorem cliqueComplexRealizationHomeomorphOneComplex_symm_vertexMap {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) (v : V) :
    (cliqueComplexRealizationHomeomorphOneComplex hfree).symm (G.vertexMap v) =
      AbstractSimplicialComplex.vertex G.cliqueComplex v := by rfl

@[simp, grind =]
theorem cliqueComplexRealizationHomeomorphOneComplex_symm_edgeMap_val {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) (e : G.edgeSet) (t : unitInterval) :
    (((cliqueComplexRealizationHomeomorphOneComplex hfree).symm (G.edgeMap e t)).1 : V →₀ ℝ) =
      (1 - (t : ℝ)) • Finsupp.single (G.defaultOrientation.src e) 1 +
        (t : ℝ) • Finsupp.single (G.defaultOrientation.dst e) 1 := by
  change (oneComplexToCliqueRealization G (G.edgeMap e t) : V →₀ ℝ) = _
  dsimp only [oneComplexToCliqueRealization]
  rw [G.descend_edgeMap, AbstractSimplicialComplex.faceInclusion_val, edgeStandardSegment_val]

end TriangleFreeOneComplex

/-! ### 3. Wedges of Circles, Sphere Wedges, and Triangle-Free Homotopy Type -/

section TriangleFreeWedge

private lemma sphereOneHomeomorphCircle_sphereBasepoint.{u} :
    (TauCeti.sphereOneHomeomorphCircle.{u}.trans Homeomorph.ulift)
      (TopCat.sphereBasepoint.{u} 1) = (1 : Circle) := by
  have hsymm : TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (1 : Circle) =
      (TopCat.sphereBasepoint.{u} 1).down := by
    apply Subtype.ext
    have hexp := TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp 0
    rw [Circle.exp_zero] at hexp; rw [hexp, TopCat.sphereBasepoint_down_val]
    ext j; fin_cases j <;> simp
  change (TauCeti.sphereOneHomeomorphCircle.{u} (TopCat.sphereBasepoint.{u} 1)).down = 1
  rw [TauCeti.sphereOneHomeomorphCircle_apply_down, ← hsymm, Homeomorph.apply_symm_apply]

/-- Canonical homeomorphism between the wedge sum of copies of `Circle` (based at `1 : Circle`)
indexed by `ι` and the `1`-sphere wedge `TopCat.sphereWedge (fun _ : ι ↦ 1)`. -/
def wedgeCircleHomeomorphSphereWedge.{u} (ι : Type u) :
    TauCeti.WedgeSum (fun _ : ι ↦ (1 : Circle)) ≃ₜ TopCat.sphereWedge.{u} (fun _ : ι ↦ 1) :=
  let φ : Circle ≃ₜ TopCat.sphere.{u} 1 :=
    (TauCeti.sphereOneHomeomorphCircle.{u}.trans Homeomorph.ulift).symm
  have hφ1 : φ 1 = TopCat.sphereBasepoint.{u} 1 :=
    (TauCeti.sphereOneHomeomorphCircle.{u}.trans Homeomorph.ulift).symm_apply_eq.mpr
      sphereOneHomeomorphCircle_sphereBasepoint.symm
  have hφ_symm : φ.symm (TopCat.sphereBasepoint.{u} 1) = 1 :=
    sphereOneHomeomorphCircle_sphereBasepoint
  let fwd : C(TauCeti.WedgeSum (fun _ : ι ↦ (1 : Circle)),
      TauCeti.WedgeSum (fun _ : ι ↦ TopCat.sphereBasepoint.{u} 1)) :=
    TauCeti.WedgeSum.lift
      (fun i ↦ (TauCeti.WedgeSum.incl (fun _ : ι ↦ TopCat.sphereBasepoint.{u} 1) i).comp
        ⟨φ, φ.continuous⟩)
      (TauCeti.WedgeSum.base (fun _ : ι ↦ TopCat.sphereBasepoint.{u} 1)) fun i ↦ by
        change TauCeti.WedgeSum.incl (fun _ : ι ↦ TopCat.sphereBasepoint.{u} 1) i (φ 1) = _
        rw [hφ1]; exact TauCeti.WedgeSum.incl_apply_self i
  let bwd : C(TauCeti.WedgeSum (fun _ : ι ↦ TopCat.sphereBasepoint.{u} 1),
      TauCeti.WedgeSum (fun _ : ι ↦ (1 : Circle))) :=
    TauCeti.WedgeSum.lift
      (fun i ↦ (TauCeti.WedgeSum.incl (fun _ : ι ↦ (1 : Circle)) i).comp
        ⟨φ.symm, φ.symm.continuous⟩)
      (TauCeti.WedgeSum.base (fun _ : ι ↦ (1 : Circle))) fun i ↦ by
        change TauCeti.WedgeSum.incl (fun _ : ι ↦ (1 : Circle)) i
          (φ.symm (TopCat.sphereBasepoint.{u} 1)) = _
        rw [hφ_symm]; exact TauCeti.WedgeSum.incl_apply_self i
  { toFun := fwd, invFun := bwd
    left_inv w := by
      induction w using TauCeti.WedgeSum.ind with
      | base => dsimp only [fwd, bwd]; rw [TauCeti.WedgeSum.lift_base, TauCeti.WedgeSum.lift_base]
      | incl i z =>
        dsimp only [fwd, bwd]
        rw [TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply, TauCeti.WedgeSum.lift_incl,
          ContinuousMap.comp_apply]
        exact congrArg (TauCeti.WedgeSum.incl _ i) (φ.symm_apply_apply z)
    right_inv w := by
      induction w using TauCeti.WedgeSum.ind with
      | base => dsimp only [fwd, bwd]; rw [TauCeti.WedgeSum.lift_base, TauCeti.WedgeSum.lift_base]
      | incl i z =>
        dsimp only [fwd, bwd]
        rw [TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply, TauCeti.WedgeSum.lift_incl,
          ContinuousMap.comp_apply]
        exact congrArg (TauCeti.WedgeSum.incl _ i) (φ.apply_symm_apply z)
    continuous_toFun := fwd.continuous, continuous_invFun := bwd.continuous }

@[simp, grind =]
theorem wedgeCircleHomeomorphSphereWedge_base.{u} (ι : Type u) :
    wedgeCircleHomeomorphSphereWedge ι (TauCeti.WedgeSum.base _) =
      TauCeti.WedgeSum.base (fun _ : ι ↦ TopCat.sphereBasepoint.{u} 1) := by
  dsimp only [wedgeCircleHomeomorphSphereWedge]; exact TauCeti.WedgeSum.lift_base _ _ _

private def wedgeSumReindexHomeomorph {ι κ X : Type*} [TopologicalSpace X] (e : ι ≃ κ) (x₀ : X) :
    TauCeti.WedgeSum (fun _ : ι ↦ x₀) ≃ₜ TauCeti.WedgeSum (fun _ : κ ↦ x₀) :=
  let fwd : C(TauCeti.WedgeSum (fun _ : ι ↦ x₀), TauCeti.WedgeSum (fun _ : κ ↦ x₀)) :=
    TauCeti.WedgeSum.lift (fun i ↦ TauCeti.WedgeSum.incl (fun _ : κ ↦ x₀) (e i))
      (TauCeti.WedgeSum.base (fun _ : κ ↦ x₀)) (fun i ↦ TauCeti.WedgeSum.incl_apply_self (e i))
  let bwd : C(TauCeti.WedgeSum (fun _ : κ ↦ x₀), TauCeti.WedgeSum (fun _ : ι ↦ x₀)) :=
    TauCeti.WedgeSum.lift (fun j ↦ TauCeti.WedgeSum.incl (fun _ : ι ↦ x₀) (e.symm j))
      (TauCeti.WedgeSum.base (fun _ : ι ↦ x₀))
      (fun j ↦ TauCeti.WedgeSum.incl_apply_self (e.symm j))
  { toFun := fwd, invFun := bwd
    left_inv w := by
      induction w using TauCeti.WedgeSum.ind with
      | base => dsimp only [fwd, bwd]; rw [TauCeti.WedgeSum.lift_base, TauCeti.WedgeSum.lift_base]
      | incl i y =>
        dsimp only [fwd, bwd]
        rw [TauCeti.WedgeSum.lift_incl, TauCeti.WedgeSum.lift_incl, e.symm_apply_apply]
    right_inv w := by
      induction w using TauCeti.WedgeSum.ind with
      | base => dsimp only [fwd, bwd]; rw [TauCeti.WedgeSum.lift_base, TauCeti.WedgeSum.lift_base]
      | incl j y =>
        dsimp only [fwd, bwd]
        rw [TauCeti.WedgeSum.lift_incl, TauCeti.WedgeSum.lift_incl, e.apply_symm_apply]
    continuous_toFun := fwd.continuous, continuous_invFun := bwd.continuous }

/-- For a finite connected triangle-free graph `G` with decidable adjacency, the geometric
realization of `G.cliqueComplex` is homotopy equivalent to the wedge of
`G.edgeFinset.card + 1 - Fintype.card V` circles. -/
theorem Connected.nonempty_homotopyEquiv_wedgeCircle_of_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hfree : G.CliqueFree 3) :
    Nonempty (AbstractSimplicialComplex.Realization G.cliqueComplex ≃ₕ
      TauCeti.WedgeSum
        (fun _ : Fin (G.edgeFinset.card + 1 - Fintype.card V) ↦ (1 : Circle))) := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_spanning_tree
  have : Fintype (G.coTree T).edgeSet := inferInstance
  have hcard : Fintype.card (G.coTree T).edgeSet = G.edgeFinset.card + 1 - Fintype.card V := by
    have h := card_edgeFinset_coTree_add_card_verts hTG hT; rw [edgeFinset_card] at h; omega
  exact ⟨(cliqueComplexRealizationHomeomorphOneComplex hfree).toHomotopyEquiv.trans
    ((oneComplexHomotopyEquivWedgeCircle hTG hT).trans
      (wedgeSumReindexHomeomorph (Fintype.equivFinOfCardEq hcard) (1 : Circle)).toHomotopyEquiv)⟩

/-- Every finite connected triangle-free graph has Whitney clique complex homotopy equivalent to a
finite wedge of circles `⋁_{Fin k} S^1`. -/
theorem Connected.exists_homotopyEquiv_wedgeCircle_of_cliqueFree_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hfree : G.CliqueFree 3) :
    ∃ k : ℕ, Nonempty (AbstractSimplicialComplex.Realization G.cliqueComplex ≃ₕ
      TauCeti.WedgeSum (fun _ : Fin k ↦ (1 : Circle))) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact ⟨G.edgeFinset.card + 1 - Fintype.card V,
    Connected.nonempty_homotopyEquiv_wedgeCircle_of_cliqueFree_three hG hfree⟩

/-- Every finite connected triangle-free graph has Whitney clique complex homotopy equivalent to a
finite sphere wedge `TopCat.sphereWedge.{0} (fun _ : Fin k ↦ 1)`. -/
theorem Connected.exists_homotopyEquiv_sphereWedge_of_cliqueFree_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hfree : G.CliqueFree 3) :
    ∃ k : ℕ, Nonempty (AbstractSimplicialComplex.Realization G.cliqueComplex ≃ₕ
      TopCat.sphereWedge.{0} (fun _ : Fin k ↦ 1)) := by
  obtain ⟨k, ⟨e⟩⟩ := Connected.exists_homotopyEquiv_wedgeCircle_of_cliqueFree_three hG hfree
  exact ⟨k, ⟨e.trans (wedgeCircleHomeomorphSphereWedge (Fin k)).toHomotopyEquiv⟩⟩

end TriangleFreeWedge

/-! ### 4. Octahedral Sphere Homeomorphism and Single-Summand Sphere Wedges -/

section OctahedralSphere

/-- A sphere wedge indexed by a `Unique` index type is canonically homeomorphic to the single
sphere `TopCat.sphere d`. -/
def sphereHomeomorphSphereWedgeOfUnique.{w} {ι : Type w} [Unique ι] (d : ℕ) :
    TopCat.sphere.{w} d ≃ₜ TopCat.sphereWedge.{w} (fun _ : ι ↦ d) :=
  let b : ι → TopCat.sphere.{w} d := fun _ ↦ TopCat.sphereBasepoint.{w} d
  { toFun := TauCeti.WedgeSum.incl b default, invFun := TauCeti.WedgeSum.proj b default
    left_inv x := TauCeti.WedgeSum.proj_incl_self (x := b) default x
    right_inv w := by
      induction w using TauCeti.WedgeSum.ind with
      | base => rw [TauCeti.WedgeSum.proj_base]; exact TauCeti.WedgeSum.incl_apply_self default
      | incl i y => rw [Unique.eq_default i, TauCeti.WedgeSum.proj_incl_self]
    continuous_toFun := (TauCeti.WedgeSum.incl b default).continuous
    continuous_invFun := (TauCeti.WedgeSum.proj b default).continuous }

@[simp, grind =]
theorem sphereHomeomorphSphereWedgeOfUnique_apply.{w} {ι : Type w} [Unique ι] (d : ℕ)
    (x : TopCat.sphere.{w} d) :
    sphereHomeomorphSphereWedgeOfUnique (ι := ι) d x =
      TauCeti.WedgeSum.incl (fun _ : ι ↦ TopCat.sphereBasepoint.{w} d) default x := by rfl

@[simp, grind =]
theorem sphereHomeomorphSphereWedgeOfUnique_symm_apply.{w} {ι : Type w} [Unique ι] (d : ℕ)
    (w : TopCat.sphereWedge.{w} (fun _ : ι ↦ d)) :
    (sphereHomeomorphSphereWedgeOfUnique (ι := ι) d).symm w =
      TauCeti.WedgeSum.proj (fun _ : ι ↦ TopCat.sphereBasepoint.{w} d) default w := by rfl

/-- Canonical homeomorphism between `TopCat.sphere.{0} d` and the `1`-summand sphere wedge
`TopCat.sphereWedge.{0} (fun _ : Fin 1 ↦ d)`. -/
def sphereHomeomorphSphereWedgeSingle (d : ℕ) :
    TopCat.sphere.{0} d ≃ₜ TopCat.sphereWedge.{0} (fun _ : Fin 1 ↦ d) :=
  sphereHomeomorphSphereWedgeOfUnique (ι := Fin 1) d

@[simp, grind =]
theorem sphereHomeomorphSphereWedgeSingle_apply (d : ℕ) (x : TopCat.sphere.{0} d) :
    sphereHomeomorphSphereWedgeSingle d x =
      TauCeti.WedgeSum.incl (fun _ : Fin 1 ↦ TopCat.sphereBasepoint.{0} d) 0 x := by rfl

@[simp, grind =]
theorem sphereHomeomorphSphereWedgeSingle_symm_apply (d : ℕ)
    (w : TopCat.sphereWedge.{0} (fun _ : Fin 1 ↦ d)) :
    (sphereHomeomorphSphereWedgeSingle d).symm w =
      TauCeti.WedgeSum.proj (fun _ : Fin 1 ↦ TopCat.sphereBasepoint.{0} d) 0 w := by rfl

private def octahedralRawVec (m : ℕ)
    (x : AbstractSimplicialComplex.Realization (octahedralGraph (m + 1)).cliqueComplex) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun i : Fin (m + 1) ↦ x.1 (i, 0) - x.1 (i, 1)

private lemma continuous_octahedralRawVec (m : ℕ) : Continuous (octahedralRawVec m) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hcoe := AbstractSimplicialComplex.continuous_realization_coe
    (octahedralGraph (m + 1)).cliqueComplex
  exact ((continuous_apply (i, (0 : Fin 2))).comp hcoe).sub
    ((continuous_apply (i, (1 : Fin 2))).comp hcoe)

private lemma octahedral_coord_zero_or_one_eq_zero {m : ℕ}
    (x : AbstractSimplicialComplex.Realization (octahedralGraph (m + 1)).cliqueComplex)
    (i : Fin (m + 1)) : x.1 (i, 0) = 0 ∨ x.1 (i, 1) = 0 := by
  by_contra! hboth
  have hcl : (octahedralGraph (m + 1)).IsClique (x.1.support : Set (Fin (m + 1) × Fin 2)) :=
    (mem_cliqueComplex_iff.mp
      (AbstractSimplicialComplex.support_mem (octahedralGraph (m + 1)).cliqueComplex x)).2
  exact (octahedralGraph_adj (m + 1) (i, 0) (i, 1)).mp
    (hcl (Finsupp.mem_support_iff.mpr hboth.1) (Finsupp.mem_support_iff.mpr hboth.2)
      (fun h ↦ zero_ne_one (Prod.mk.inj h).2)) rfl

private lemma octahedral_coord_reconstruct {m : ℕ}
    (x : AbstractSimplicialComplex.Realization (octahedralGraph (m + 1)).cliqueComplex)
    (i : Fin (m + 1)) :
    max ((octahedralRawVec m x).ofLp i) 0 = x.1 (i, 0) ∧
      max (-(octahedralRawVec m x).ofLp i) 0 = x.1 (i, 1) ∧
      |(octahedralRawVec m x).ofLp i| = x.1 (i, 0) + x.1 (i, 1) := by
  have h0 := AbstractSimplicialComplex.Realization.nonneg
    (octahedralGraph (m + 1)).cliqueComplex x (i, 0)
  have h1 := AbstractSimplicialComplex.Realization.nonneg
    (octahedralGraph (m + 1)).cliqueComplex x (i, 1)
  change max (x.1 (i, 0) - x.1 (i, 1)) 0 = x.1 (i, 0) ∧
    max (-(x.1 (i, 0) - x.1 (i, 1))) 0 = x.1 (i, 1) ∧
    |x.1 (i, 0) - x.1 (i, 1)| = x.1 (i, 0) + x.1 (i, 1)
  rcases octahedral_coord_zero_or_one_eq_zero x i with hz0 | hz1
  · rw [hz0, zero_sub, neg_neg, zero_add, abs_neg, abs_of_nonneg h1,
      max_eq_right (neg_nonpos.mpr h1), max_eq_left h1]; exact ⟨rfl, rfl, rfl⟩
  · rw [hz1, sub_zero, add_zero, abs_of_nonneg h0, max_eq_left h0,
      max_eq_right (neg_nonpos.mpr h0)]; exact ⟨rfl, rfl, rfl⟩

private lemma sum_abs_octahedralRawVec (m : ℕ)
    (x : AbstractSimplicialComplex.Realization (octahedralGraph (m + 1)).cliqueComplex) :
    (∑ i : Fin (m + 1), |(octahedralRawVec m x).ofLp i|) = 1 := by
  have hsum := AbstractSimplicialComplex.Realization.sum_eq_one
    (octahedralGraph (m + 1)).cliqueComplex x
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_prod_type] at hsum
  exact (Finset.sum_congr rfl fun i _ ↦ ((octahedral_coord_reconstruct x i).2.2).trans
    (Fin.sum_univ_two (fun j : Fin 2 ↦ x.1 (i, j))).symm).trans hsum

private lemma octahedralRawVec_ne_zero (m : ℕ)
    (x : AbstractSimplicialComplex.Realization (octahedralGraph (m + 1)).cliqueComplex) :
    octahedralRawVec m x ≠ 0 := fun h0 ↦ by
  have hsum := sum_abs_octahedralRawVec m x; rw [h0] at hsum; simp at hsum

private lemma fin2_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

private def octahedralSuccHomeomorphSphere (m : ℕ) :
    AbstractSimplicialComplex.Realization (octahedralGraph (m + 1)).cliqueComplex ≃ₜ
      TopCat.sphere.{0} m := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let φ : C(AbstractSimplicialComplex.Realization (octahedralGraph (m + 1)).cliqueComplex,
      sphere (0 : E) 1) :=
    TauCeti.normalizeToSphere (octahedralRawVec m) (continuous_octahedralRawVec m)
      (octahedralRawVec_ne_zero m)
  have hinj : Function.Injective φ := fun x y hxy ↦ by
    have hnorm_eq : NormedSpace.normalize (octahedralRawVec m x) =
        NormedSpace.normalize (octahedralRawVec m y) := by simpa [φ] using congrArg Subtype.val hxy
    have hpos_x : 0 < ‖octahedralRawVec m x‖ := norm_pos_iff.mpr (octahedralRawVec_ne_zero m x)
    have hpos_y : 0 < ‖octahedralRawVec m y‖ := norm_pos_iff.mpr (octahedralRawVec_ne_zero m y)
    let c : ℝ := ‖octahedralRawVec m x‖ / ‖octahedralRawVec m y‖
    have hc_pos : 0 < c := div_pos hpos_x hpos_y
    have hscale : octahedralRawVec m x = c • octahedralRawVec m y := by
      rw [← NormedSpace.norm_smul_normalize (octahedralRawVec m x), hnorm_eq,
        ← NormedSpace.norm_smul_normalize (octahedralRawVec m y), smul_smul,
        div_mul_cancel₀ _ hpos_y.ne', NormedSpace.norm_smul_normalize]
    have hc1 : c = 1 := by
      have h1 := sum_abs_octahedralRawVec m x; rw [hscale] at h1
      have h2 : (∑ i : Fin (m + 1), |(c • octahedralRawVec m y).ofLp i|) = c := by
        rw [show (∑ i : Fin (m + 1), |(c • octahedralRawVec m y).ofLp i|) =
            ∑ i : Fin (m + 1), c * |(octahedralRawVec m y).ofLp i| from
          Finset.sum_congr rfl fun i _ ↦ by
            change |c * (octahedralRawVec m y).ofLp i| = _; rw [abs_mul, abs_of_pos hc_pos],
          ← Finset.mul_sum, sum_abs_octahedralRawVec m y, mul_one]
      exact h2.symm.trans h1
    rw [hc1, one_smul] at hscale; apply Subtype.ext; ext ⟨i, j⟩
    rcases fin2_eq_zero_or_one j with rfl | rfl
    · rw [← (octahedral_coord_reconstruct x i).1, ← (octahedral_coord_reconstruct y i).1, hscale]
    · rw [← (octahedral_coord_reconstruct x i).2.1, ← (octahedral_coord_reconstruct y i).2.1,
        hscale]
  have hsurj : Function.Surjective φ := fun s ↦ by
    have hs_norm : ‖(s : E)‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
    have hs_ne : (s : E) ≠ 0 := fun h0 ↦ by simp [h0] at hs_norm
    let S : ℝ := ∑ i : Fin (m + 1), |(s : E).ofLp i|
    have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Ne.symm fun hS0 ↦ hs_ne <| by
        ext i; exact abs_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hS0 i (Finset.mem_univ i)))
    let z : Fin (m + 1) × Fin 2 → ℝ := fun ⟨i, j⟩ ↦
      if j = 0 then S⁻¹ * max ((s : E).ofLp i) 0 else S⁻¹ * max (-(s : E).ofLp i) 0
    let x₀ : Fin (m + 1) × Fin 2 →₀ ℝ := Finsupp.equivFunOnFinite.symm z
    have hmax_add : ∀ r : ℝ, max r 0 + max (-r) 0 = |r| := fun r ↦ (le_total 0 r).elim
      (fun hr ↦ by
        rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), add_zero, abs_of_nonneg hr])
      fun hr ↦ by rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr), zero_add, abs_of_nonpos hr]
    have hmax_sub : ∀ r : ℝ, max r 0 - max (-r) 0 = r := fun r ↦ (le_total 0 r).elim
      (fun hr ↦ by rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), sub_zero])
      fun hr ↦ by rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr), zero_sub, neg_neg]
    have hx₀_sum : x₀.sum (fun _ r ↦ r) = 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      have hpair : ∀ i : Fin (m + 1), (∑ j : Fin 2, x₀ (i, j)) = S⁻¹ * |(s : E).ofLp i| :=
        fun i ↦ by
          rw [Fin.sum_univ_two]
          change S⁻¹ * max ((s : E).ofLp i) 0 + S⁻¹ * max (-(s : E).ofLp i) 0 = _
          rw [← mul_add, hmax_add]
      simp_rw [hpair, ← Finset.mul_sum]; exact inv_mul_cancel₀ hS_pos.ne'
    have hx₀_mem : x₀ ∈ (AbstractSimplicialComplex.standardGeometricComplex
        (octahedralGraph (m + 1)).cliqueComplex).space := by
      rw [TauCeti.mem_standardGeometricComplex_space_iff]
      refine ⟨fun ⟨i, j⟩ ↦ by change 0 ≤ z (i, j); dsimp only [z]; split_ifs <;> positivity,
        hx₀_sum, mem_cliqueComplex_iff.mpr
          ⟨Finsupp.support_nonempty_iff.mpr fun h0 ↦ by simp [h0] at hx₀_sum, ?_⟩⟩
      intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hne; rw [octahedralGraph_adj]; intro hi; subst hi
      have hj : j₁ ≠ j₂ := fun hj ↦ hne (Prod.ext rfl hj)
      have hz0_ne : z (i₁, 0) ≠ 0 ∧ z (i₁, 1) ≠ 0 := by
        rcases fin2_eq_zero_or_one j₁ with rfl | rfl <;>
          rcases fin2_eq_zero_or_one j₂ with rfl | rfl
        · exact absurd rfl hj
        · exact ⟨Finsupp.mem_support_iff.mp h₁, Finsupp.mem_support_iff.mp h₂⟩
        · exact ⟨Finsupp.mem_support_iff.mp h₂, Finsupp.mem_support_iff.mp h₁⟩
        · exact absurd rfl hj
      rcases le_total 0 ((s : E).ofLp i₁) with hr | hr
      · apply hz0_ne.2; dsimp only [z]
        rw [ite_eq_right one_ne_zero, max_eq_right (neg_nonpos.mpr hr), mul_zero]
      · apply hz0_ne.1; dsimp only [z]
        rw [ite_eq_left rfl, max_eq_right hr, mul_zero]
    let x : AbstractSimplicialComplex.Realization (octahedralGraph (m + 1)).cliqueComplex :=
      ⟨x₀, hx₀_mem⟩
    refine ⟨x, Subtype.ext ?_⟩; rw [TauCeti.coe_normalizeToSphere_apply]
    have hraw_eq : octahedralRawVec m x = S⁻¹ • (s : E) := by
      ext i; change z (i, 0) - z (i, 1) = S⁻¹ * (s : E).ofLp i; dsimp only [z]
      rw [ite_eq_left rfl, ite_eq_right one_ne_zero, ← mul_sub, hmax_sub]
    rw [hraw_eq, NormedSpace.normalize_smul_of_pos (inv_pos.mpr hS_pos),
      NormedSpace.normalize_eq_self_of_norm_eq_one hs_norm]
  exact (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩) φ.continuous).trans Homeomorph.ulift.symm

/-- For every `n ≥ 1`, the geometric realization of the Whitney clique complex of the octahedral
graph `octahedralGraph n` is homeomorphic to `TopCat.sphere.{0} (n - 1)`. -/
def octahedralGraphRealizationHomeomorphSphere :
    ∀ (n : ℕ), 1 ≤ n →
      AbstractSimplicialComplex.Realization (octahedralGraph n).cliqueComplex ≃ₜ
        TopCat.sphere.{0} (n - 1)
  | 0, hn => absurd hn (by omega)
  | m + 1, _ => octahedralSuccHomeomorphSphere m

/-- The geometric realization of `(octahedralGraph 3).cliqueComplex` is homotopy equivalent to the
single-summand `2`-sphere wedge `TopCat.sphereWedge.{0} (fun _ : Fin 1 ↦ 2)`. -/
theorem octahedralGraph_three_realization_homotopyEquiv_sphereWedge :
    Nonempty (AbstractSimplicialComplex.Realization (octahedralGraph 3).cliqueComplex ≃ₕ
      TopCat.sphereWedge.{0} (fun _ : Fin 1 ↦ 2)) :=
  ⟨((octahedralGraphRealizationHomeomorphSphere 3 (by decide)).trans
    (sphereHomeomorphSphereWedgeSingle 2)).toHomotopyEquiv⟩

end OctahedralSphere

/-! ### 5. Concrete Octahedral and 4-Cycle Witnesses -/

section Witnesses

private def octahedralChoiceFinset {m : ℕ} (f : Fin (m + 1) → Fin 2) :
    Finset (Fin (m + 1) × Fin 2) :=
  Finset.univ.image fun i : Fin (m + 1) ↦ (i, f i)

private lemma mem_octahedralChoiceFinset {m : ℕ} {f : Fin (m + 1) → Fin 2}
    {p : Fin (m + 1) × Fin 2} : p ∈ octahedralChoiceFinset f ↔ p.2 = f p.1 := by
  rcases p with ⟨i, j⟩
  simp only [octahedralChoiceFinset, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨i', hi', hj'⟩ ↦ hi' ▸ hj'.symm, fun hj ↦ ⟨i, rfl, hj.symm⟩⟩

private lemma isMaximalClique_octahedralChoiceFinset {m : ℕ} (f : Fin (m + 1) → Fin 2) :
    IsMaximalClique (octahedralGraph (m + 1)) (octahedralChoiceFinset f) := by
  rw [IsMaximalClique.iff]
  refine ⟨⟨(0, f 0), mem_octahedralChoiceFinset.mpr rfl⟩, ?_, fun s hs hsub ↦ ?_⟩
  · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hne
    rw [Finset.mem_coe, mem_octahedralChoiceFinset] at h₁ h₂
    exact fun hi ↦ hne (Prod.ext hi (h₁.trans (hi ▸ h₂.symm)))
  · refine Finset.Subset.antisymm (fun ⟨i, j⟩ hij ↦ mem_octahedralChoiceFinset.mpr ?_) hsub
    by_contra hj
    have hadj := hs hij (hsub (mem_octahedralChoiceFinset.mpr rfl)) (fun h ↦ hj (Prod.mk.inj h).2)
    exact (octahedralGraph_adj (m + 1) (i, j) (i, f i)).mp hadj rfl

private lemma octahedral_maxClique_part_unique {m : ℕ}
    (q : MaxCliqueVertex (octahedralGraph (m + 1))) (i : Fin (m + 1)) :
    (i, 0) ∈ q.1 ↔ (i, 1) ∉ q.1 := by
  refine ⟨fun h0 h1 ↦ (octahedralGraph_adj (m + 1) (i, 0) (i, 1)).mp
      (q.isClique h0 h1 (fun h ↦ zero_ne_one (Prod.mk.inj h).2)) rfl, fun hn1 ↦ ?_⟩
  by_contra hn0
  obtain ⟨⟨k, b⟩, hkb, hnadj⟩ := q.2.exists_not_adj_of_notMem hn0
  rw [octahedralGraph_adj, not_not] at hnadj; subst hnadj
  exact (fin2_eq_zero_or_one b).elim (fun hb ↦ hn0 (hb ▸ hkb)) fun hb ↦ hn1 (hb ▸ hkb)

private def octahedralChoiceEquivMaxClique (m : ℕ) :
    (Fin (m + 1) → Fin 2) ≃ MaxCliqueVertex (octahedralGraph (m + 1)) where
  toFun f := ⟨octahedralChoiceFinset f, isMaximalClique_octahedralChoiceFinset f⟩
  invFun q i := if (i, 0) ∈ q.1 then 0 else 1
  left_inv f := by
    ext i
    have hmem : ((i, 0) ∈ octahedralChoiceFinset f) ↔ (0 : Fin 2) = f i :=
      mem_octahedralChoiceFinset
    rcases fin2_eq_zero_or_one (f i) with h | h <;> simp [hmem, h]
  right_inv q := by
    apply MaxCliqueVertex.ext; ext ⟨i, j⟩; rw [mem_octahedralChoiceFinset]
    have huniq := octahedral_maxClique_part_unique q i
    rcases fin2_eq_zero_or_one j with rfl | rfl
    · by_cases h0 : (i, 0) ∈ q.1 <;> simp [h0]
    · by_cases h0 : (i, 0) ∈ q.1
      · simp [h0, huniq.mp h0]
      · have h1 : (i, 1) ∈ q.1 := by tauto
        simp [h0, h1]

private lemma fin2_add_self_cancel (a b : Fin 2) : a + b + b = a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin2_eq_or_eq_add_one (a b : Fin 2) : b = a ∨ b = a + 1 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin2_ne_iff_eq_add_one (a b : Fin 2) : a ≠ b ↔ b = a + 1 := by
  fin_cases a <;> fin_cases b <;> decide

private def octahedralPairChoiceEquiv (m : ℕ) :
    ((Fin m → Fin 2) × Fin 2) ≃ (Fin (m + 1) → Fin 2) where
  toFun p := Fin.cons p.2 (fun i : Fin m ↦ p.1 i + p.2)
  invFun f := (fun i : Fin m ↦ f i.succ + f 0, f 0)
  left_inv p := Prod.ext (funext fun i ↦ fin2_add_self_cancel (p.1 i) p.2) rfl
  right_inv f := funext fun j ↦
    Fin.cases rfl (fun i ↦ by simp [fin2_add_self_cancel (f i.succ) (f 0)]) j

private def octahedralSuccMaxCliqueGraphIso (m : ℕ) :
    maxCliqueGraph (octahedralGraph (m + 1)) ≃g octahedralGraph (2 ^ m) := by
  let α : (Fin m → Fin 2) ≃ Fin (2 ^ m) := Fintype.equivFinOfCardEq (by simp)
  let e : MaxCliqueVertex (octahedralGraph (m + 1)) ≃ (Fin (2 ^ m) × Fin 2) :=
    (octahedralChoiceEquivMaxClique m).symm.trans
      ((octahedralPairChoiceEquiv m).symm.trans (α.prodCongr (Equiv.refl (Fin 2))))
  refine { toEquiv := e, map_rel_iff' := fun {q₁ q₂} ↦ ?_ }
  obtain ⟨⟨t₁, b₁⟩, rfl⟩ :=
    ((octahedralPairChoiceEquiv m).trans (octahedralChoiceEquivMaxClique m)).surjective q₁
  obtain ⟨⟨t₂, b₂⟩, rfl⟩ :=
    ((octahedralPairChoiceEquiv m).trans (octahedralChoiceEquivMaxClique m)).surjective q₂
  let f₁ := octahedralPairChoiceEquiv m (t₁, b₁); let f₂ := octahedralPairChoiceEquiv m (t₂, b₂)
  simp only [Equiv.trans_apply]
  change (octahedralGraph (2 ^ m)).Adj (e (octahedralChoiceEquivMaxClique m f₁))
      (e (octahedralChoiceEquivMaxClique m f₂)) ↔
    (maxCliqueGraph (octahedralGraph (m + 1))).Adj
      (octahedralChoiceEquivMaxClique m f₁) (octahedralChoiceEquivMaxClique m f₂)
  have he₁ : e (octahedralChoiceEquivMaxClique m f₁) = (α t₁, b₁) := by simp [e, f₁]
  have he₂ : e (octahedralChoiceEquivMaxClique m f₂) = (α t₂, b₂) := by simp [e, f₂]
  rw [he₁, he₂, octahedralGraph_adj, ne_eq, α.apply_eq_iff_eq, maxCliqueGraph_adj, ne_eq,
    (octahedralChoiceEquivMaxClique m).apply_eq_iff_eq]
  have hex_inter : (∃ v ∈ (octahedralChoiceEquivMaxClique m f₁).1,
      v ∈ (octahedralChoiceEquivMaxClique m f₂).1) ↔ ∃ i : Fin (m + 1), f₁ i = f₂ i := by
    refine ⟨fun ⟨⟨i, j⟩, h₁, h₂⟩ ↦ ?_, fun ⟨i, hi⟩ ↦
      ⟨(i, f₁ i), mem_octahedralChoiceFinset.mpr rfl, mem_octahedralChoiceFinset.mpr hi⟩⟩
    change (i, j) ∈ octahedralChoiceFinset f₁ at h₁
    change (i, j) ∈ octahedralChoiceFinset f₂ at h₂
    rw [mem_octahedralChoiceFinset] at h₁ h₂; exact ⟨i, h₁.symm.trans h₂⟩
  have hflip : f₂ = (fun i ↦ f₁ i + 1) ↔ t₂ = t₁ ∧ b₂ = b₁ + 1 := by
    refine ⟨fun hf ↦ ?_, fun ⟨ht, hb⟩ ↦ ?_⟩
    · have h0 : b₂ = b₁ + 1 := congrFun hf 0
      refine ⟨funext fun i ↦ ?_, h0⟩
      have hi : t₂ i + b₂ = (t₁ i + b₁) + 1 := congrFun hf i.succ
      rw [h0, ← add_assoc] at hi
      simpa [fin2_add_self_cancel] using congrArg (· + (b₁ + 1)) hi
    · refine funext fun j ↦ Fin.cases hb (fun i ↦ ?_) j
      change t₂ i + b₂ = (t₁ i + b₁) + 1; rw [ht, hb, add_assoc]
  have hex_iff : (∃ i : Fin (m + 1), f₁ i = f₂ i) ↔ ¬ (t₂ = t₁ ∧ b₂ = b₁ + 1) := by
    rw [← hflip]
    refine ⟨fun ⟨i, hi⟩ hf ↦ ?_, fun hnot ↦ ?_⟩
    · have hi' : f₂ i = f₁ i + 1 := congrFun hf i; rw [← hi] at hi'
      rcases fin2_eq_zero_or_one (f₁ i) with h | h <;> rw [h] at hi' <;> revert hi' <;> decide
    · by_contra! hall
      exact hnot (funext fun i ↦ (fin2_ne_iff_eq_add_one (f₁ i) (f₂ i)).mp (hall i))
  have hf_eq : (f₁ = f₂) ↔ (t₁ = t₂ ∧ b₁ = b₂) := by simp [f₁, f₂, Prod.ext_iff]
  rw [hex_inter, hex_iff, hf_eq]
  refine ⟨fun h ↦ ⟨fun ⟨ht, _⟩ ↦ h ht, fun ⟨ht, _⟩ ↦ h ht.symm⟩, fun ⟨hneq, hnotflip⟩ ht ↦ ?_⟩
  subst ht
  exact (fin2_eq_or_eq_add_one b₁ b₂).elim (fun h ↦ hneq ⟨rfl, h.symm⟩) fun h ↦ hnotflip ⟨rfl, h⟩

/-- For every `n ≥ 1`, the clique graph `maxCliqueGraph (octahedralGraph n)` is isomorphic to the
octahedral graph `octahedralGraph (2 ^ (n - 1))`. -/
def octahedralGraphMaxCliqueGraphIso :
    ∀ (n : ℕ), 1 ≤ n →
      maxCliqueGraph (octahedralGraph n) ≃g octahedralGraph (2 ^ (n - 1))
  | 0, hn => absurd hn (by omega)
  | m + 1, _ => octahedralSuccMaxCliqueGraphIso m

/-- Concrete isomorphism `maxCliqueGraph (octahedralGraph 3) ≃g octahedralGraph 4` identifying
the clique graph of the `3`-octahedron with the `4`-octahedron. -/
def octahedralGraphThreeMaxCliqueGraphIso :
    maxCliqueGraph (octahedralGraph 3) ≃g octahedralGraph 4 :=
  octahedralGraphMaxCliqueGraphIso 3 (by decide)

/-- Existence form of `PaperLib.SimpleGraph.octahedralGraphMaxCliqueGraphIso` for every
`n ≥ 1`. -/
theorem octahedralGraph_maxCliqueGraph_iso_octahedralGraph_pow (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (maxCliqueGraph (octahedralGraph n) ≃g octahedralGraph (2 ^ (n - 1))) :=
  ⟨octahedralGraphMaxCliqueGraphIso n hn⟩

private lemma lt_two_pow_sub_one_of_three_le : ∀ {n : ℕ}, 3 ≤ n → n < 2 ^ (n - 1)
  | 3, _ => by decide
  | m + 4, _ => by
    have ih := lt_two_pow_sub_one_of_three_le (n := m + 3) (by omega)
    change m + 3 < 2 ^ (m + 2) at ih
    change m + 4 < 2 ^ (m + 3); rw [Nat.pow_succ]; omega

/-- For every `n ≥ 3`, the geometric realizations of `(octahedralGraph n).cliqueComplex` and
`(maxCliqueGraph (octahedralGraph n)).cliqueComplex` are not homotopy equivalent. -/
theorem not_nonempty_realization_homotopyEquiv_maxCliqueGraph_octahedralGraph {n : ℕ}
    (hn : 3 ≤ n) :
    ¬ Nonempty
      (AbstractSimplicialComplex.Realization (octahedralGraph n).cliqueComplex ≃ₕ
        AbstractSimplicialComplex.Realization
          (maxCliqueGraph (octahedralGraph n)).cliqueComplex) := by
  rintro ⟨h⟩
  have hn1 : 1 ≤ n := by omega
  have hlt : n < 2 ^ (n - 1) := lt_two_pow_sub_one_of_three_le hn
  have hpow1 : 1 ≤ 2 ^ (n - 1) := by omega
  let e₁ : AbstractSimplicialComplex.Realization (octahedralGraph n).cliqueComplex ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n - 1 + 1))) 1 :=
    (octahedralGraphRealizationHomeomorphSphere n hn1).trans Homeomorph.ulift
  let e₂ : AbstractSimplicialComplex.Realization
      (maxCliqueGraph (octahedralGraph n)).cliqueComplex ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (2 ^ (n - 1) - 1 + 1))) 1 :=
    ((Iso.cliqueComplexRealizationHomeomorph (octahedralGraphMaxCliqueGraphIso n hn1)).trans
      (octahedralGraphRealizationHomeomorphSphere (2 ^ (n - 1)) hpow1)).trans Homeomorph.ulift
  have hsp : Nonempty
      (sphere (0 : EuclideanSpace ℝ (Fin (n - 1 + 1))) 1 ≃ₕ
        sphere (0 : EuclideanSpace ℝ (Fin (2 ^ (n - 1) - 1 + 1))) 1) :=
    ⟨e₁.symm.toHomotopyEquiv.trans (h.trans e₂.toHomotopyEquiv)⟩
  rw [TauCeti.nonempty_homotopyEquiv_sphere_iff, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at hsp
  omega

/-- The `3`-octahedron `octahedralGraph 3` is not clique-homotopy invariant:
`|O_3| ≃ₜ S^2` is not homotopy equivalent to `|K(O_3)| ≃ₜ |O_4| ≃ₜ S^3`. -/
theorem not_isHomotopyKInvariant_octahedralGraph_three :
    ¬ Nonempty
      (AbstractSimplicialComplex.Realization (octahedralGraph 3).cliqueComplex ≃ₕ
        AbstractSimplicialComplex.Realization
          (maxCliqueGraph (octahedralGraph 3)).cliqueComplex) :=
  not_nonempty_realization_homotopyEquiv_maxCliqueGraph_octahedralGraph (by decide : 3 ≤ 3)

/-- The geometric realization of the Whitney clique complex of the `4`-cycle `cycleGraph 4` is
homotopy equivalent to a single circle `TauCeti.WedgeSum (fun _ : Fin 1 ↦ (1 : Circle))`. -/
theorem exists_homotopyEquiv_wedgeCircle_cycleGraph_four :
    Nonempty (AbstractSimplicialComplex.Realization (cycleGraph 4).cliqueComplex ≃ₕ
      TauCeti.WedgeSum (fun _ : Fin 1 ↦ (1 : Circle))) := by
  have hfree : (cycleGraph 4).CliqueFree 3 := fun σ hσ ↦ by
    have hcard : σ.card = 3 := hσ.card_eq
    have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
    have hle := card_le_two_of_mem_cliqueComplex_cycleGraph_four
      (mem_cliqueComplex_iff.mpr ⟨hne, hσ.isClique⟩)
    omega
  have hcard : (cycleGraph 4).edgeFinset.card + 1 - Fintype.card (Fin 4) = 1 := by decide
  rw [← hcard]
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  exact Connected.nonempty_homotopyEquiv_wedgeCircle_of_cliqueFree_three hconn hfree

end Witnesses

end

end PaperLib.SimpleGraph
