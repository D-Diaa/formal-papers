module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SubdivisionBetti
public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import PaperLib.AlgebraicTopology.SimplicialComplex.MayerVietoris
import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional

/-!
# Closed Homology-Sphere Combinatorial Manifolds and Mayer--Vietoris Complement Acyclicity

Strong ridge connectivity (`IsPseudomanifold`) of combinatorial balls and connected combinatorial
manifolds, boundarylessness (`IsClosedWeakPseudomanifold`) and spherical vertex links for finite
$\mathbb{Z}_2$-homology `k`-sphere combinatorial `k`-manifolds (`2 ≤ k`), nonemptiness of
facet-complement vertex restrictions, and the Mayer--Vietoris $\mathbb{Z}_2$-acyclicity theorem for
sphere-minus-ball decompositions `M = A ⊔ B` along combinatorial `(k - 1)`-spheres.

## Main results

- `PreAbstractSimplicialComplex.orderFreeReducedBetti_point`,
  `PreAbstractSimplicialComplex.orderFreeTotalReducedBetti_point`:
  `@[simp]` vanishing of order-free reduced Betti numbers on `point v`.
- `PreAbstractSimplicialComplex.IsCombinatorialBall.isPseudomanifold`,
  `PreAbstractSimplicialComplex.IsCombinatorialManifold.isPseudomanifold_of_reachable`,
  `PreAbstractSimplicialComplex.IsCombinatorialManifold.isPseudomanifold_of_two_le`:
  strong ridge-gallery connectivity for combinatorial balls and connected combinatorial manifolds.
- `AbstractSimplicialComplex.isPseudomanifold_of_isCombinatorialManifold_of_isZMod2HomologySphere`,
  `isClosedWeakPseudomanifold_of_isCombinatorialManifold_of_isZMod2HomologySphere`,
  `link_singleton_isCombinatorialSphere_of_isCombinatorialManifold_of_isZMod2HomologySphere`,
  `AbstractSimplicialComplex.exists_facet_and_complement_restrict_ne_bot`:
  closed weak pseudomanifold structure, spherical vertex links, and nonempty facet-complement
  vertex restrictions for `k ≥ 2` $\mathbb{Z}_2$-homology-sphere combinatorial manifolds.
- `orderFreeTotalReducedBetti_right_eq_zero_of_union_zmod2HomologySphere`,
  `PreAbstractSimplicialComplex.totalReducedBetti_right_eq_zero_of_union_zmod2HomologySphere`,
  `PreAbstractSimplicialComplex.complementAcyclic_tetrahedronBoundary_witness`:
  Mayer--Vietoris $\mathbb{Z}_2$-acyclicity of `B` in `M = A ⊔ B` when `A` is $\mathbb{Z}_2$-acyclic
  and `A ⊓ B` is a combinatorial `(k - 1)`-sphere (`2 ≤ k`), together with a concrete witness on
  `Fin 4`.

## References

* B. Bagchi and B. Datta, *Combinatorial triangulations of homology spheres* (2005), Discrete
  Mathematics, doi:10.1016/j.disc.2005.06.026, Zbl 1085.57019.
* U. Brehm and W. Kühnel, *Combinatorial manifolds with few vertices* (1987), Topology,
  doi:10.1016/0040-9383(87)90042-5.
* J. R. Munkres, *Elements of Algebraic Topology* (1984), Addison-Wesley Publishing Company, Menlo
  Park, CA, ISBN 0-201-04586-9, Zbl 0673.55001.

## Tags

simplicial complex, pseudomanifold, homology sphere, Mayer--Vietoris
-/

public section

noncomputable section

open CategoryTheory Finset Limits TauCeti
open PaperLib.PreAbstractSimplicialComplex
  (orderFreeReducedBetti orderFreeReducedBetti_def orderFreeTotalReducedBetti
    orderFreeTotalReducedBetti_def orderFreeReducedBetti_eq_zero_of_bound
    orderFreeTotalReducedBetti_eq_add_sum orderFreeReducedBetti_toPreAbstractSimplicialComplex
    reducedBettiNumber_eq_orderFreeReducedBetti totalReducedBetti_eq_orderFreeTotalReducedBetti)
open PaperLib.PreAbstractSimplicialComplex.StellarEquivalentUpToRelabeling
  (orderFreeReducedBetti_eq)

universe u v

/-! ### 1. Strong Ridge Connectivity of Combinatorial Balls and Connected Manifolds -/

namespace PreAbstractSimplicialComplex

section RidgeConnectivity

private lemma activeComplex_eq_toActiveComplex' {ι : Type u}
    (K : PreAbstractSimplicialComplex ι) :
    PaperLib.PreAbstractSimplicialComplex.activeComplex K = K.toActiveComplex :=
  AbstractSimplicialComplex.ext (Set.ext fun _ ↦ Iff.rfl)

private lemma finite_activeVertex_of_finite_faces' {ι : Type u}
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    Finite K.ActiveVertex := by
  have : Finite K.faces := hK.to_subtype
  exact Finite.of_injective
    (fun v : K.ActiveVertex ↦ (⟨{v.1}, v.2⟩ : K.faces))
    fun _ _ h ↦ Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))

private lemma nonempty_activeVertex_of_ne_bot' {ι : Type u}
    {K : PreAbstractSimplicialComplex ι} (hK : K ≠ ⊥) :
    Nonempty K.ActiveVertex := by
  obtain ⟨σ, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hK)
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  exact ⟨⟨v, singleton_mem_of_mem hσ hv⟩⟩

/-- Every nonnegative order-free reduced Betti number of `point v` vanishes. -/
@[simp]
theorem orderFreeReducedBetti_point {ι : Type u} (v : ι) (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    orderFreeReducedBetti (point v) 𝔽 q = 0 := by
  classical
  have hcone : IsCone (point v) v :=
    ⟨mem_point.mpr rfl, fun σ hσ ↦ by
      rw [mem_point.mp hσ, Finset.insert_eq_of_mem (Finset.mem_singleton_self v)]
      exact mem_point.mpr rfl⟩
  exact PaperLib.PreAbstractSimplicialComplex.IsCone.orderFreeReducedBetti_eq_zero hcone 𝔽 q

/-- The single-vertex precomplex `point v` has order-free total reduced Betti number `0`. -/
@[simp]
theorem orderFreeTotalReducedBetti_point {ι : Type u} (v : ι) (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeTotalReducedBetti (point v) 𝔽 = 0 := by
  rw [orderFreeTotalReducedBetti_def, reducedBettiMinusOne_point]
  simp only [orderFreeReducedBetti_point, finsum_zero, add_zero]

private lemma gallery_of_link_isPseudomanifold {ι : Type*} [DecidableEq ι]
    {M : PreAbstractSimplicialComplex ι} {m : ℕ} {v : ι}
    (hlink : (link M {v}).IsPseudomanifold m)
    (σ₁ σ₂ : {σ : Finset ι // σ ∈ M ∧ σ.card = m + 1 + 1})
    (hv₁ : v ∈ σ₁.1) (hv₂ : v ∈ σ₂.1) :
    Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent (m + 1) τ₁.1 τ₂.1) σ₁ σ₂ := by
  let mkLinkFacet : ∀ σ : {σ : Finset ι // σ ∈ M ∧ σ.card = m + 1 + 1}, v ∈ σ.1 →
      {τ : Finset ι // τ ∈ link M {v} ∧ τ.card = m + 1} := fun σ hvσ ↦
    ⟨σ.1.erase v, mem_link_nonempty.mpr
      ⟨Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hvσ, σ.2.2]
          omega),
        Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v σ.1),
        by
          rw [Finset.union_singleton, Finset.insert_erase hvσ]
          exact σ.2.1⟩,
      by rw [Finset.card_erase_of_mem hvσ, σ.2.2, Nat.add_sub_cancel]⟩
  let unLinkFacet : {τ : Finset ι // τ ∈ link M {v} ∧ τ.card = m + 1} →
      {σ : Finset ι // σ ∈ M ∧ σ.card = m + 1 + 1} := fun τ ↦
    have hvτ : v ∉ τ.1 := Finset.disjoint_singleton_right.mp (mem_link_nonempty.mp τ.2.1).2.1
    ⟨insert v τ.1, by
      rw [← Finset.union_singleton]
      exact (mem_link_nonempty.mp τ.2.1).2.2,
      by rw [Finset.card_insert_of_notMem hvτ, τ.2.2]⟩
  have hwalk : ∀ a b : {τ : Finset ι // τ ∈ link M {v} ∧ τ.card = m + 1},
      Relation.ReflTransGen (fun x y ↦ RidgeAdjacent m x.1 y.1) a b →
      Relation.ReflTransGen (fun x y ↦ RidgeAdjacent (m + 1) x.1 y.1)
        (unLinkFacet a) (unLinkFacet b) := by
    intro a b hw
    induction hw with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      refine ih.tail (ridgeAdjacent_iff_card_inter.mpr ?_)
      obtain ⟨hne, hc⟩ := ridgeAdjacent_iff_card_inter.mp hxy
      have hvx : v ∉ x.1 := Finset.disjoint_singleton_right.mp (mem_link_nonempty.mp x.2.1).2.1
      have hvy : v ∉ y.1 := Finset.disjoint_singleton_right.mp (mem_link_nonempty.mp y.2.1).2.1
      refine ⟨fun heq ↦ hne (by
        rw [← Finset.erase_insert hvx, show insert v x.1 = insert v y.1 from heq,
          Finset.erase_insert hvy]), ?_⟩
      change (insert v x.1 ∩ insert v y.1).card = m + 1
      have hinter : insert v x.1 ∩ insert v y.1 = insert v (x.1 ∩ y.1) := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert]
        tauto
      rw [hinter, Finset.card_insert_of_notMem (fun h ↦ hvx (Finset.mem_inter.mp h).1), hc]
  have h1 : unLinkFacet (mkLinkFacet σ₁ hv₁) = σ₁ :=
    Subtype.ext (Finset.insert_erase hv₁)
  have h2 : unLinkFacet (mkLinkFacet σ₂ hv₂) = σ₂ :=
    Subtype.ext (Finset.insert_erase hv₂)
  rw [← h1, ← h2]
  exact hwalk _ _ ((isPseudomanifold_iff.mp hlink).2 (mkLinkFacet σ₁ hv₁) (mkLinkFacet σ₂ hv₂))

private lemma isPseudomanifold_of_links_of_reachable {ι : Type*} [DecidableEq ι]
    {M : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hweak : M.IsWeakPseudomanifold (m + 1))
    (hlinks : ∀ v : ι, ({v} : Finset ι) ∈ M → (link M {v}).IsPseudomanifold m)
    (hconn : ∀ u ∈ M.vertices, ∀ w ∈ M.vertices, M.oneSkeleton.Reachable u w) :
    M.IsPseudomanifold (m + 1) := by
  refine isPseudomanifold_iff.mpr ⟨hweak, fun σ₁ σ₂ ↦ ?_⟩
  obtain ⟨u, hu₁⟩ := Finset.card_pos.mp (by
    rw [σ₁.2.2]
    omega)
  obtain ⟨w, hw₂⟩ := Finset.card_pos.mp (by
    rw [σ₂.2.2]
    omega)
  have huV : u ∈ M.vertices := mem_vertices.mpr (singleton_mem_of_mem σ₁.2.1 hu₁)
  have hwV : w ∈ M.vertices := mem_vertices.mpr (singleton_mem_of_mem σ₂.2.1 hw₂)
  have hrt := (SimpleGraph.reachable_iff_reflTransGen u w).mp (hconn u huV w hwV)
  suffices ∀ z : ι, Relation.ReflTransGen M.oneSkeleton.Adj u z →
      ∀ τ : {σ : Finset ι // σ ∈ M ∧ σ.card = m + 1 + 1}, z ∈ τ.1 →
      Relation.ReflTransGen (fun a b ↦ RidgeAdjacent (m + 1) a.1 b.1) σ₁ τ from
    this w hrt σ₂ hw₂
  intro z hrz
  induction hrz with
  | refl =>
    intro τ huτ
    exact gallery_of_link_isPseudomanifold
      (hlinks u (singleton_mem_of_mem σ₁.2.1 hu₁)) σ₁ τ hu₁ huτ
  | @tail b c _ hbc ih =>
    intro τ hcτ
    have hbcM : ({b, c} : Finset ι) ∈ M := (M.oneSkeleton_adj.mp hbc).2
    obtain ⟨η, hηM, hbcη, hηc⟩ := hweak.isPure.exists_coface hbcM
    have hbη : b ∈ η := hbcη (Finset.mem_insert_self b {c})
    have hcη : c ∈ η := hbcη (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    exact (ih ⟨η, hηM, hηc⟩ hbη).trans
      (gallery_of_link_isPseudomanifold (hlinks c (singleton_mem_of_mem hηM hcη))
        ⟨η, hηM, hηc⟩ τ hcη hcτ)

private lemma reachable_oneSkeleton_of_orderFreeReducedBetti_zero {ι : Type u}
    {M : PreAbstractSimplicialComplex ι} (hfin : M.faces.Finite) (hne : M ≠ ⊥)
    {𝔽 : Type v} [DivisionRing 𝔽] (hb0 : orderFreeReducedBetti M 𝔽 0 = 0) :
    ∀ u ∈ M.vertices, ∀ w ∈ M.vertices, M.oneSkeleton.Reachable u w := by
  classical
  intro u hu w hw
  have : Finite M.ActiveVertex := finite_activeVertex_of_finite_faces' hfin
  have : Nonempty M.ActiveVertex := nonempty_activeVertex_of_ne_bot' hne
  have hcc : Nat.card M.toActiveComplex.oneSkeleton.ConnectedComponent = 1 := by
    rw [PaperLib.AbstractSimplicialComplex.natCard_connectedComponent_oneSkeleton_eq
        M.toActiveComplex 𝔽,
      ← orderFreeReducedBetti_def, hb0]
  have hsub : Subsingleton M.toActiveComplex.oneSkeleton.ConnectedComponent :=
    (Nat.card_eq_one_iff_unique.mp hcc).1
  let u' : M.ActiveVertex := ⟨u, mem_vertices.mp hu⟩
  let w' : M.ActiveVertex := ⟨w, mem_vertices.mp hw⟩
  have hreachA : M.toActiveComplex.oneSkeleton.Reachable u' w' :=
    SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
  obtain ⟨p⟩ := hreachA
  suffices ∀ {x y : M.ActiveVertex}, M.toActiveComplex.oneSkeleton.Walk x y →
      M.oneSkeleton.Reachable x.1 y.1 from this p
  intro x y pw
  induction pw with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b _ hab _ ih =>
    obtain ⟨hab_ne, hab_mem⟩ := M.toActiveComplex.oneSkeleton_adj.mp hab
    have habM : ({a.1, b.1} : Finset ι) ∈ M := by
      have hm := mem_toActiveComplex_iff.mp hab_mem
      simpa using hm
    have hadjM : M.oneSkeleton.Adj a.1 b.1 :=
      M.oneSkeleton_adj.mpr ⟨fun h ↦ hab_ne (Subtype.ext h), habM⟩
    exact hadjM.reachable.trans ih

/-- Every combinatorial `m`-ball is a (strong) `m`-pseudomanifold (`IsPseudomanifold`). -/
theorem IsCombinatorialBall.isPseudomanifold {ι : Type u} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {m : ℕ} (h : IsCombinatorialBall K m) :
    K.IsPseudomanifold m := by
  induction m generalizing K with
  | zero =>
    obtain ⟨u, rfl⟩ := isCombinatorialBall_zero_iff.mp h
    exact isPseudomanifold_simplex (Finset.card_singleton u)
  | succ n ih =>
    obtain ⟨V, hV, he⟩ := isCombinatorialBall_iff.mp h
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by
      rw [hV]
      omega)
    have hcone : IsCone (simplex V) v₀ :=
      ⟨mem_simplex.mpr ⟨Finset.singleton_nonempty v₀, Finset.singleton_subset_iff.mpr hv₀⟩,
        fun σ hσ ↦ mem_simplex.mpr ⟨Finset.insert_nonempty v₀ σ,
          Finset.insert_subset hv₀ (mem_simplex.mp hσ).2⟩⟩
    have hfin : K.faces.Finite := he.finite_faces_iff.mpr (finite_faces_simplex V)
    have hb0 : orderFreeReducedBetti K (ZMod 2) 0 = 0 := by
      rw [orderFreeReducedBetti_eq he hfin (ZMod 2) 0]
      exact PaperLib.PreAbstractSimplicialComplex.IsCone.orderFreeReducedBetti_eq_zero
        hcone (ZMod 2) 0
    have hman : K.IsCombinatorialManifold (n + 1) :=
      PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialManifold h
    refine isPseudomanifold_of_links_of_reachable
      (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isWeakPseudomanifold h)
      (fun v hv ↦ ?_)
      (reachable_oneSkeleton_of_orderFreeReducedBetti_zero hfin h.ne_bot hb0)
    exact (isCombinatorialManifold_succ_iff.mp hman hv).elim
      IsCombinatorialSphere.isPseudomanifold ih

/-- Any combinatorial `k`-manifold (`1 ≤ k`) whose `1`-skeleton is connected on active vertices is a
(strong) `k`-pseudomanifold (`IsPseudomanifold`). -/
theorem IsCombinatorialManifold.isPseudomanifold_of_reachable {ι : Type u} [DecidableEq ι]
    {M : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    (hM : M.IsCombinatorialManifold k)
    (hconn : ∀ u ∈ M.vertices, ∀ v ∈ M.vertices, M.oneSkeleton.Reachable u v) :
    M.IsPseudomanifold k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine isPseudomanifold_of_links_of_reachable
    (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialManifold.isWeakPseudomanifold hM)
    (fun v hv ↦ ?_) hconn
  exact (isCombinatorialManifold_succ_iff.mp hM hv).elim
    IsCombinatorialSphere.isPseudomanifold IsCombinatorialBall.isPseudomanifold

/-- Every finite nonempty combinatorial `k`-manifold (`2 ≤ k`) with vanishing zeroth order-free
reduced Betti number over a division ring `𝔽` is a (strong) `k`-pseudomanifold. -/
theorem IsCombinatorialManifold.isPseudomanifold_of_two_le {ι : Type u} [DecidableEq ι]
    {M : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 2 ≤ k)
    (hfin : M.faces.Finite) (hne : M ≠ ⊥) (hM : M.IsCombinatorialManifold k)
    {𝔽 : Type v} [DivisionRing 𝔽] (hb0 : orderFreeReducedBetti M 𝔽 0 = 0) :
    M.IsPseudomanifold k :=
  hM.isPseudomanifold_of_reachable (Nat.le_of_succ_le hk)
    (reachable_oneSkeleton_of_orderFreeReducedBetti_zero hfin hne hb0)

private lemma zmod2_boundaryCell_eq_one_of_subset {α : Type*} [LinearOrder α]
    {K : AbstractSimplicialComplex α} {m : ℕ} (c : K.RealizationCell (m + 1))
    (r : K.RealizationCell m) (hsub : r.1.1 ⊆ c.1.1) :
    TauCeti.OrderedSimplicialChain.boundaryCell (ZMod 2) c r = 1 := by
  obtain ⟨j, hj⟩ := (c.exists_face_eq_iff_subset r).mpr hsub
  rw [← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [hneg, one_pow]

private lemma constant_of_mem_ker_boundary_of_isPseudomanifold {α : Type*} [LinearOrder α]
    {K : AbstractSimplicialComplex α} {m : ℕ}
    (hP : K.toPreAbstractSimplicialComplex.IsPseudomanifold (m + 1))
    {z : TauCeti.OrderedSimplicialChain K (ZMod 2) (m + 1)}
    (hz : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) m z = 0)
    (c₁ c₂ : K.RealizationCell (m + 1)) :
    z c₁ = z c₂ := by
  have hstep : ∀ a b : K.RealizationCell (m + 1),
      RidgeAdjacent (m + 1) a.1.1 b.1.1 → z a = z b := fun a b hab ↦ by
    obtain ⟨hab_ne, hc⟩ := ridgeAdjacent_iff_card_inter.mp hab
    let ρ := a.1.1 ∩ b.1.1
    have hρK : ρ ∈ K := (K.isRelLowerSet_faces a.1.2).2 Finset.inter_subset_left
      (Finset.card_pos.mp (by
        dsimp only [ρ]
        rw [hc]
        omega))
    let r : K.RealizationCell m := ⟨⟨ρ, hρK⟩, hc⟩
    have hrid : K.toPreAbstractSimplicialComplex.IsRidge (m + 1) ρ :=
      isRidge_iff.mpr ⟨hρK, hc⟩
    have ha_inc : a.1.1 ∈ K.toPreAbstractSimplicialComplex.incidentFacets (m + 1) ρ :=
      mem_incidentFacets_iff.mpr ⟨a.1.2, Finset.inter_subset_left, a.2⟩
    have hb_inc : b.1.1 ∈ K.toPreAbstractSimplicialComplex.incidentFacets (m + 1) ρ :=
      mem_incidentFacets_iff.mpr ⟨b.1.2, Finset.inter_subset_right, b.2⟩
    have henc_le := (isWeakPseudomanifold_iff.mp (isPseudomanifold_iff.mp hP).1).2 hrid
    have hno_other : ∀ c : K.RealizationCell (m + 1), c ≠ a ∧ c ≠ b → ¬ ρ ⊆ c.1.1 := by
      intro c ⟨hca, hcb⟩ hsub
      have hc_inc : c.1.1 ∈ K.toPreAbstractSimplicialComplex.incidentFacets (m + 1) ρ :=
        mem_incidentFacets_iff.mpr ⟨c.1.2, hsub, c.2⟩
      have hnot_ab : c.1.1 ∉ ({a.1.1, b.1.1} : Set (Finset α)) := by
        rintro (heq | heq)
        · exact hca (AbstractSimplicialComplex.RealizationCell.ext heq)
        · exact hcb (AbstractSimplicialComplex.RealizationCell.ext heq)
      have h3sub : ({c.1.1, a.1.1, b.1.1} : Set (Finset α)) ⊆
          K.toPreAbstractSimplicialComplex.incidentFacets (m + 1) ρ := by
        rintro η (rfl | rfl | rfl)
        · exact hc_inc
        · exact ha_inc
        · exact hb_inc
      have h3card : ({c.1.1, a.1.1, b.1.1} : Set (Finset α)).encard = 3 := by
        rw [Set.encard_insert_of_notMem hnot_ab, Set.encard_pair hab_ne]
        norm_num
      have hle2 := (Set.encard_mono h3sub).trans henc_le
      rw [h3card] at hle2
      exact absurd hle2 (by decide)
    have h0 : (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) m
        (∑ c ∈ insert a (insert b z.support),
          z c • Finsupp.single c (1 : ZMod 2))) r = 0 := by
      simp_rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have hsum_eq : (∑ c ∈ insert a (insert b z.support), Finsupp.single c (z c)) = z := by
        refine Eq.trans ?_ (Finsupp.sum_single z)
        exact (Finset.sum_subset
          ((Finset.subset_insert b z.support).trans (Finset.subset_insert a _))
          fun c _ hc ↦ by rw [Finsupp.notMem_support_iff.mp hc, Finsupp.single_zero]).symm
      rw [hsum_eq, hz]
      rfl
    have hab_cell_ne : a ≠ b := fun h ↦ hab_ne (congrArg (·.1.1) h)
    rw [map_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_add a b hab_cell_ne
        (fun c _ hne ↦ by
          rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
            smul_eq_mul, TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset
              _ _ _ (hno_other c hne), mul_zero])
        (fun h ↦ absurd (Finset.mem_insert_self a _) h)
        (fun h ↦ absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)) h)] at h0
    rw [map_smul, map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one,
      TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul,
      zmod2_boundaryCell_eq_one_of_subset a r Finset.inter_subset_left,
      zmod2_boundaryCell_eq_one_of_subset b r Finset.inter_subset_right,
      mul_one, mul_one] at h0
    exact CharTwo.add_eq_zero.mp h0
  let toFacet : K.RealizationCell (m + 1) →
      {σ : Finset α // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = m + 1 + 1} :=
    fun c ↦ ⟨c.1.1, c.1.2, c.2⟩
  let ofFacet : {σ : Finset α // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = m + 1 + 1} →
      K.RealizationCell (m + 1) :=
    fun σ ↦ ⟨⟨σ.1, σ.2.1⟩, σ.2.2⟩
  have hwalk : ∀ x y,
      Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent (m + 1) τ₁.1 τ₂.1) x y →
      z (ofFacet x) = z (ofFacet y) := by
    intro x y hw
    induction hw with
    | refl => rfl
    | tail _ hxy ih => exact ih.trans (hstep _ _ hxy)
  exact hwalk (toFacet c₁) (toFacet c₂)
    ((isPseudomanifold_iff.mp hP).2 (toFacet c₁) (toFacet c₂))

end RidgeConnectivity

end PreAbstractSimplicialComplex

/-! ### 2. Closed Weak Pseudomanifold Structure and Nonempty Facet Complements -/

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex

section ClosedHomologySphereManifold

/-- Every finite combinatorial `k`-manifold (`2 ≤ k`) that is a $\mathbb{Z}_2$-homology `k`-sphere
is a (strong) `k`-pseudomanifold (`IsPseudomanifold`). -/
theorem isPseudomanifold_of_isCombinatorialManifold_of_isZMod2HomologySphere
    {α : Type u} [LinearOrder α] [Finite α] {L : AbstractSimplicialComplex α} {k : ℕ}
    (hk : 2 ≤ k) (hLman : L.toPreAbstractSimplicialComplex.IsCombinatorialManifold k)
    (hLhom : PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere L k) :
    L.toPreAbstractSimplicialComplex.IsPseudomanifold k := by
  have hb0 : L.bettiNumber (ZMod 2) 0 = 1 := by
    have h0 :=
      (PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff_bettiNumber.mp hLhom) 0
    have hk0 : (0 : ℕ) ≠ k := by omega
    simpa [hk0] using h0
  have hcc : Nat.card L.oneSkeleton.ConnectedComponent = 1 := by
    rwa [← PaperLib.AbstractSimplicialComplex.bettiNumber_zero_eq_natCard_connectedComponent
      L (ZMod 2)]
  have hsub : Subsingleton L.oneSkeleton.ConnectedComponent :=
    (Nat.card_eq_one_iff_unique.mp hcc).1
  refine hLman.isPseudomanifold_of_reachable (Nat.le_of_succ_le hk) fun u _ w _ ↦ ?_
  have hreachL : L.oneSkeleton.Reachable u w :=
    SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
  obtain ⟨p⟩ := hreachL
  suffices ∀ {x y : α}, L.oneSkeleton.Walk x y →
      L.toPreAbstractSimplicialComplex.oneSkeleton.Reachable x y from this p
  intro x y pw
  induction pw with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hab _ ih =>
    have hadjP : L.toPreAbstractSimplicialComplex.oneSkeleton.Adj _ _ :=
      L.toPreAbstractSimplicialComplex.oneSkeleton_adj.mpr (L.oneSkeleton_adj.mp hab)
    exact hadjP.reachable.trans ih

/-- **Closedness of `k ≥ 2` homology-sphere combinatorial manifolds**: every finite combinatorial
`k`-manifold `L` (`2 ≤ k`) that is a $\mathbb{Z}_2$-homology `k`-sphere is a closed weak
`k`-pseudomanifold (`L.toPreAbstractSimplicialComplex.pseudomanifoldBoundary k = ⊥`). -/
theorem isClosedWeakPseudomanifold_of_isCombinatorialManifold_of_isZMod2HomologySphere
    {α : Type u} [LinearOrder α] [Finite α] {L : AbstractSimplicialComplex α} {k : ℕ}
    (hk : 2 ≤ k) (hLman : L.toPreAbstractSimplicialComplex.IsCombinatorialManifold k)
    (hLhom : PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere L k) :
    L.toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold k := by
  have hP := isPseudomanifold_of_isCombinatorialManifold_of_isZMod2HomologySphere hk hLman hLhom
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hbetti : L.bettiNumber (ZMod 2) (m + 1) = 1 := by
    have hm :=
      (PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff_bettiNumber.mp hLhom) (m + 1)
    have hne0 : m + 1 ≠ 0 := by omega
    simpa [hne0] using hm
  obtain ⟨z, hz_ker, hz_ne⟩ : ∃ z : TauCeti.OrderedSimplicialChain L (ZMod 2) (m + 1),
      TauCeti.OrderedSimplicialChain.boundary (ZMod 2) m z = 0 ∧ z ≠ 0 := by
    by_contra hall
    push Not at hall
    have : Subsingleton (LinearMap.ker (L.orderedOutBoundary (ZMod 2) (m + 1))) :=
      ⟨fun a b ↦ Subtype.ext (by
        rw [hall a.1 (LinearMap.mem_ker.mp a.2), hall b.1 (LinearMap.mem_ker.mp b.2)])⟩
    have : Subsingleton (L.SimplicialHomology (ZMod 2) (m + 1)) := inferInstance
    rw [bettiNumber_def, Module.finrank_zero_of_subsingleton] at hbetti
    exact absurd hbetti (by decide)
  obtain ⟨c₀, hc₀⟩ := Finsupp.ne_iff.mp hz_ne
  refine PreAbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mpr
    ⟨hP.isWeakPseudomanifold, pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ ↦ ?_⟩
  obtain ⟨hρrid, σ, hσ_inc, hσ_uniq⟩ := isBoundaryRidge_iff_existsUnique.mp hρ
  obtain ⟨hρL, hρc⟩ := isRidge_iff.mp hρrid
  obtain ⟨hσL, hρσ, hσc⟩ := mem_incidentFacets_iff.mp hσ_inc
  let cσ : L.RealizationCell (m + 1) := ⟨⟨σ, hσL⟩, hσc⟩
  let rρ : L.RealizationCell m := ⟨⟨ρ, hρL⟩, hρc⟩
  have hzcσ : z cσ ≠ 0 := by
    rw [constant_of_mem_ker_boundary_of_isPseudomanifold hP hz_ker cσ c₀]
    exact hc₀
  have h0 : (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) m
      (∑ c ∈ z.support, z c • Finsupp.single c (1 : ZMod 2))) rρ = 0 := by
    simp_rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [show (∑ c ∈ z.support, Finsupp.single c (z c)) = z from Finsupp.sum_single z, hz_ker]
    rfl
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single cσ] at h0
  · rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
      smul_eq_mul, zmod2_boundaryCell_eq_one_of_subset cσ rρ hρσ, mul_one] at h0
    exact hzcσ h0
  · intro c' _ hne
    have hnot : ¬ ρ ⊆ c'.1.1 := fun hsub ↦
      hne (RealizationCell.ext (hσ_uniq c'.1.1 (mem_incidentFacets_iff.mpr ⟨c'.1.2, hsub, c'.2⟩)))
    rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
      smul_eq_mul, TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset
        _ _ _ hnot, mul_zero]
  · exact fun h ↦ absurd (Finsupp.mem_support_iff.mpr hzcσ) h

/-- In a finite combinatorial `k`-manifold `L` (`2 ≤ k`) that is a $\mathbb{Z}_2$-homology
`k`-sphere, every vertex link `link L {v}` is a combinatorial `(k - 1)`-sphere. -/
theorem link_singleton_isCombinatorialSphere_of_isCombinatorialManifold_of_isZMod2HomologySphere
    {α : Type u} [LinearOrder α] [Finite α] {L : AbstractSimplicialComplex α} {k : ℕ}
    (hk : 2 ≤ k) (hLman : L.toPreAbstractSimplicialComplex.IsCombinatorialManifold k)
    (hLhom : PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere L k) (v : α) :
    (L.toPreAbstractSimplicialComplex.link {v}).IsCombinatorialSphere (k - 1) := by
  have hclosed :=
    isClosedWeakPseudomanifold_of_isCombinatorialManifold_of_isZMod2HomologySphere hk hLman hLhom
  have hbot : L.toPreAbstractSimplicialComplex.pseudomanifoldBoundary k = ⊥ :=
    (PreAbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp hclosed).2
  have hnot : ({v} : Finset α) ∉ L.toPreAbstractSimplicialComplex.pseudomanifoldBoundary k := by
    rw [hbot]
    exact fun h ↦ h
  open PaperLib.PreAbstractSimplicialComplex.IsCombinatorialManifold
    (notMem_pseudomanifoldBoundary_iff_isCombinatorialSphere_link) in
  have hs := (notMem_pseudomanifoldBoundary_iff_isCombinatorialSphere_link hLman
    (Nat.le_of_succ_le hk) (L.singleton_mem v) (by
      rw [Finset.card_singleton]
      omega)).mp hnot
  simpa using hs

/-- **Existence of a `k`-facet with nonempty small-vertex complement restriction**: in any finite
combinatorial `k`-manifold `L` (`2 ≤ k`) with `Fintype.card α - (k + 1) ≤ p` that is a
$\mathbb{Z}_2$-homology `k`-sphere, there exists a `k`-facet `σ₀ ∈ L` (`σ₀.card = k + 1`) such
that `((σ₀ : Set α)ᶜ).ncard ≤ p` and
`L.toPreAbstractSimplicialComplex.induceOn ((σ₀ : Set α)ᶜ) ≠ ⊥`. -/
theorem exists_facet_and_complement_restrict_ne_bot
    {α : Type u} [LinearOrder α] [Fintype α] {L : AbstractSimplicialComplex α} {k p : ℕ}
    (hk : 2 ≤ k) (hpic : Fintype.card α - (k + 1) ≤ p)
    (hLman : L.toPreAbstractSimplicialComplex.IsCombinatorialManifold k)
    (hLhom : PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere L k) :
    ∃ σ₀ ∈ L, σ₀.card = k + 1 ∧ ((σ₀ : Set α)ᶜ).ncard ≤ p ∧
      L.toPreAbstractSimplicialComplex.induceOn ((σ₀ : Set α)ᶜ) ≠ ⊥ := by
  have hclosed :=
    isClosedWeakPseudomanifold_of_isCombinatorialManifold_of_isZMod2HomologySphere hk hLman hLhom
  have hneα : Nonempty α := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : IsEmpty (RealizationCell L 0) :=
      ⟨fun c ↦ (L.isRelLowerSet_faces c.1.2).1.elim fun x _ ↦ hemp.false x⟩
    have : Subsingleton (TauCeti.OrderedSimplicialChain L (ZMod 2) 0) := inferInstance
    have : Subsingleton (L.SimplicialHomology (ZMod 2) 0) := inferInstance
    have hb0 :=
      (PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff_bettiNumber.mp hLhom) 0
    rw [bettiNumber_def, Module.finrank_zero_of_subsingleton] at hb0
    have hk0 : (0 : ℕ) ≠ k := by omega
    simp [hk0] at hb0
  obtain ⟨v₀⟩ := hneα
  obtain ⟨σ₀, hσ₀L, hv₀σ₀, hσ₀c⟩ := hLman.isPure.exists_coface (L.singleton_mem v₀)
  have hcompl_card : ((σ₀ : Set α)ᶜ).ncard ≤ p := by
    rw [← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl, hσ₀c]
    exact hpic
  obtain ⟨x, hx_not, -⟩ := hclosed.exists_other_facet (Nat.le_of_succ_le hk) hσ₀L hσ₀c
    (hv₀σ₀ (Finset.mem_singleton_self v₀))
  refine ⟨σ₀, hσ₀L, hσ₀c, hcompl_card, fun hbot ↦ ?_⟩
  have hx_mem : ({x} : Finset α) ∈ L.toPreAbstractSimplicialComplex.induceOn ((σ₀ : Set α)ᶜ) :=
    PreAbstractSimplicialComplex.mem_induceOn_iff.mpr
      ⟨L.singleton_mem x, Finset.coe_singleton x ▸ Set.singleton_subset_iff.mpr hx_not⟩
  rw [hbot] at hx_mem
  exact hx_mem

end ClosedHomologySphereManifold

end AbstractSimplicialComplex

/-! ### 3. Mayer--Vietoris Complement Acyclicity over $\mathbb{Z}_2$ and Concrete Witness -/

namespace PreAbstractSimplicialComplex

section MayerVietorisComplementAcyclic

private lemma isPseudomanifold_of_map {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {f : ι → κ} (hf : Function.Injective f)
    (h : (K.map f).IsPseudomanifold d) : K.IsPseudomanifold d := by
  classical
  have hadj : ∀ {σ₁ σ₂ : Finset ι},
      RidgeAdjacent d (σ₁.image f) (σ₂.image f) ↔ RidgeAdjacent d σ₁ σ₂ := fun {σ₁ σ₂} ↦ by
    rw [ridgeAdjacent_iff_card_inter, ridgeAdjacent_iff_card_inter, ← Finset.image_inter _ _ hf,
      Finset.card_image_of_injective _ hf, (Finset.image_injective hf).ne_iff]
  obtain ⟨hweak, hconn⟩ := isPseudomanifold_iff.mp h
  have hpure : K.IsPure d := (isPure_map_iff f hf).mp hweak.isPure
  refine isPseudomanifold_iff.mpr ⟨isWeakPseudomanifold_iff.mpr ⟨hpure, fun ρ hρ ↦ ?_⟩,
    fun σ₁ σ₂ ↦ ?_⟩
  · obtain ⟨hρK, hρc⟩ := isRidge_iff.mp hρ
    have hρ'rid : (K.map f).IsRidge d (ρ.image f) := isRidge_iff.mpr
      ⟨mem_map_iff.mpr ⟨ρ, hρK, rfl⟩, by rw [Finset.card_image_of_injective _ hf, hρc]⟩
    have hsub : (fun η : Finset ι ↦ η.image f) '' K.incidentFacets d ρ ⊆
        (K.map f).incidentFacets d (ρ.image f) := by
      rintro _ ⟨η, hη, rfl⟩
      obtain ⟨hηK, hρη, hηc⟩ := mem_incidentFacets_iff.mp hη
      exact mem_incidentFacets_iff.mpr ⟨mem_map_iff.mpr ⟨η, hηK, rfl⟩,
        Finset.image_subset_image hρη, by rw [Finset.card_image_of_injective _ hf, hηc]⟩
    rw [← (Finset.image_injective hf).injOn.encard_image]
    exact (Set.encard_mono hsub).trans ((isWeakPseudomanifold_iff.mp hweak).2 hρ'rid)
  · let g : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1} →
        {τ : Finset κ // τ ∈ K.map f ∧ τ.card = d + 1} :=
      fun σ ↦ ⟨σ.1.image f, mem_map_iff.mpr ⟨σ.1, σ.2.1, rfl⟩,
        by rw [Finset.card_image_of_injective _ hf, σ.2.2]⟩
    suffices ∀ a b : {τ : Finset κ // τ ∈ K.map f ∧ τ.card = d + 1},
        Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent d τ₁.1 τ₂.1) a b →
        ∀ u v : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1}, g u = a → g v = b →
        Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent d τ₁.1 τ₂.1) u v from
      this (g σ₁) (g σ₂) (hconn (g σ₁) (g σ₂)) σ₁ σ₂ rfl rfl
    intro a b hr
    induction hr with
    | refl =>
      intro u v hu hv
      exact Subtype.ext (Finset.image_injective hf
        ((congrArg Subtype.val hu).trans (congrArg Subtype.val hv).symm)) ▸ .refl
    | @tail b c _ hbc ih =>
      intro u v hu hv
      obtain ⟨w, hwK, hwb⟩ := mem_map_iff.mp b.2.1
      let w' : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1} :=
        ⟨w, hwK, by rw [← Finset.card_image_of_injective w hf, hwb, b.2.2]⟩
      have hvc : v.1.image f = c.1 := congrArg Subtype.val hv
      refine (ih u w' hu (Subtype.ext hwb)).tail (hadj.mp ?_)
      rw [hwb, hvc]
      exact hbc

private lemma module_finite_augmented_homology {α : Type u} [LinearOrder α] [Finite α]
    (K : AbstractSimplicialComplex α) (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    Module.Finite 𝔽
      ((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        K 𝔽).homology n) := by
  let C := PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex K 𝔽
  let i := n + 1
  let k := n - 1
  have hi : (ComplexShape.down ℕ).prev n = i := by simp [i]
  have hk : (ComplexShape.down ℕ).next n = k := by
    cases n with
    | zero => simp [k]
    | succ m => simp [k]
  let S' := C.sc' i n k
  let e : C.homology n ≅ S'.moduleCatLeftHomologyData.H :=
    ShortComplex.homologyMapIso (C.isoSc' i n k hi hk) ≪≫ S'.moduleCatHomologyIso
  have hfinCell : Finite (PaperLib.AbstractSimplicialComplex.AugmentedCell K n) := by
    cases n with
    | zero => exact inferInstanceAs (Finite PUnit)
    | succ m => exact K.finite_realizationCell_of_finite (Set.toFinite _)
  have : Module.Finite 𝔽 (PaperLib.AbstractSimplicialComplex.AugmentedCell K n →₀ 𝔽) :=
    inferInstance
  have : Module.Finite 𝔽 S'.X₂ := by
    change Module.Finite 𝔽 (C.X n)
    rw [PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex_X K 𝔽 n]
    exact inferInstanceAs
      (Module.Finite 𝔽 (PaperLib.AbstractSimplicialComplex.AugmentedCell K n →₀ 𝔽))
  have : Module.Finite 𝔽 (LinearMap.ker S'.g.hom) := inferInstance
  have : Module.Finite 𝔽 S'.moduleCatLeftHomologyData.H :=
    inferInstanceAs (Module.Finite 𝔽
      (LinearMap.ker S'.g.hom ⧸ LinearMap.range S'.moduleCatToCycles))
  exact Module.Finite.equiv e.symm.toLinearEquiv

private def additiveMapBiprodLocal {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (X Y : C) [Limits.HasBinaryBiproduct X Y] [Limits.HasBinaryBiproduct (F.obj X) (F.obj Y)] :
    F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y where
  hom := Limits.biprod.lift (F.map Limits.biprod.fst) (F.map Limits.biprod.snd)
  inv := Limits.biprod.desc (F.map Limits.biprod.inl) (F.map Limits.biprod.inr)
  hom_inv_id := by
    rw [Limits.biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, Limits.biprod.total,
      F.map_id]
  inv_hom_id := by
    apply Limits.biprod.hom_ext'
    · apply Limits.biprod.hom_ext
      · simp [← F.map_comp]
      · simp [← F.map_comp]
    · apply Limits.biprod.hom_ext
      · simp [← F.map_comp]
      · simp [← F.map_comp]

private def biprodSndIsoOfIsZeroLeft {C : Type*} [Category* C] [Preadditive C]
    {X Y : C} [Limits.HasBinaryBiproduct X Y] (hX : Limits.IsZero X) :
    X ⊞ Y ≅ Y where
  hom := Limits.biprod.snd
  inv := Limits.biprod.inr
  hom_inv_id := by
    have hfst0 : (Limits.biprod.fst : X ⊞ Y ⟶ X) = 0 := hX.eq_of_tgt _ _
    rw [← Limits.biprod.total, hfst0, Limits.zero_comp, zero_add]
  inv_hom_id := Limits.biprod.inr_snd

private lemma isZero_augmented_zero_of_ne_bot {ι : Type u} [LinearOrder ι]
    {P : PreAbstractSimplicialComplex ι} (hP : P ≠ ⊥) (R : Type v) [Ring R] :
    Limits.IsZero
      ((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        P.toActiveComplex R).homology 0) := by
  obtain ⟨v₀⟩ := nonempty_activeVertex_of_ne_bot' hP
  let C := PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
    P.toActiveComplex R
  have hsurj : Function.Surjective (C.d 1 0).hom := fun z ↦ by
    let c : P.toActiveComplex.RealizationCell 0 :=
      AbstractSimplicialComplex.RealizationCell.vertex P.toActiveComplex v₀
    let z' : PaperLib.AbstractSimplicialComplex.AugmentedChain P.toActiveComplex R 0 := z
    refine ⟨Finsupp.single c (z' PUnit.unit), ?_⟩
    change PaperLib.AbstractSimplicialComplex.augmentedChainBoundary P.toActiveComplex R 0
      (Finsupp.single c (z' PUnit.unit)) = z'
    rw [PaperLib.AbstractSimplicialComplex.augmentedChainBoundary_zero,
      Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.ext fun p ↦ by
      cases p
      exact Finsupp.single_eq_same
  have : Epi (C.d 1 0) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  have : IsIso (C.iCycles 0) :=
    (HomologicalComplex.iCyclesIso C 0 0 (by simp) (by simp)).isIso_hom
  have : Epi (C.toCycles 1 0) := by
    rw [show C.toCycles 1 0 = C.d 1 0 ≫ inv (C.iCycles 0) by
      rw [IsIso.eq_comp_inv, HomologicalComplex.toCycles_i]]
    infer_instance
  have hpi_zero : C.homologyπ 0 = 0 := by
    rw [← cancel_epi (C.toCycles 1 0), HomologicalComplex.toCycles_comp_homologyπ,
      CategoryTheory.Limits.comp_zero]
  exact (Limits.IsZero.iff_id_eq_zero (C.homology 0)).mpr (by
    rw [← cancel_epi (C.homologyπ 0), hpi_zero, CategoryTheory.Limits.zero_comp,
      CategoryTheory.Limits.comp_zero])

private lemma top_orderFreeReducedBetti_zero_of_proper_facets {ι : Type u}
    {M B : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    (hBM : B ≤ M) (hM_ps : M.IsPseudomanifold k)
    (hproper : ∃ σ ∈ M, σ.card = k + 1 ∧ σ ∉ B) :
    orderFreeReducedBetti B (ZMod 2) k = 0 := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [orderFreeReducedBetti_def,
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
    PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ B.toActiveComplex (ZMod 2) m]
  obtain ⟨σ₀, hσ₀M, hσ₀c, hσ₀notB⟩ := hproper
  have hmap : M.toActiveComplex.toPreAbstractSimplicialComplex.map Subtype.val = M := by
    rw [← activeComplex_eq_toActiveComplex']
    exact PaperLib.PreAbstractSimplicialComplex.map_val_activeComplex M
  have hMap_ps : M.toActiveComplex.toPreAbstractSimplicialComplex.IsPseudomanifold (m + 1) :=
    isPseudomanifold_of_map Subtype.val_injective (by rwa [hmap])
  let _ : DecidableEq B.ActiveVertex := LinearOrder.toDecidableEq
  let _ : DecidableEq M.ActiveVertex := LinearOrder.toDecidableEq
  let σA : Finset M.ActiveVertex :=
    σ₀.attach.map ⟨fun x : {x // x ∈ σ₀} ↦
        (⟨x.1, singleton_mem_of_mem hσ₀M x.2⟩ : M.ActiveVertex),
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : M.ActiveVertex → ι) h)⟩
  have hσA_map : σA.map ⟨Subtype.val, Subtype.val_injective⟩ = σ₀ := by
    ext y
    simp only [σA, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact z.2
    · intro hy
      exact ⟨⟨y, singleton_mem_of_mem hσ₀M hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  let c₀ : M.toActiveComplex.RealizationCell (m + 1) :=
    ⟨⟨σA, mem_toActiveComplex_iff.mpr (hσA_map.symm ▸ hσ₀M)⟩,
      by rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hσA_map, hσ₀c]⟩
  let jB := activeComplexInclusion hBM
  have hjB_strict : StrictMono jB := fun _ _ h ↦ h
  let fCell : B.toActiveComplex.RealizationCell (m + 1) →
      M.toActiveComplex.RealizationCell (m + 1) :=
    fun c ↦ c.map jB hjB_strict.injective.injOn
  have hfCell_inj : Function.Injective fCell := fun c₁ c₂ h ↦ by
    apply AbstractSimplicialComplex.RealizationCell.ext
    have h1 : (fCell c₁).1.1 = (fCell c₂).1.1 := congrArg (·.1.1) h
    dsimp only [fCell] at h1
    rw [AbstractSimplicialComplex.RealizationCell.map_face,
      AbstractSimplicialComplex.RealizationCell.map_face,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply] at h1
    exact Finset.image_injective hjB_strict.injective h1
  have hc₀_not_range : ∀ c : B.toActiveComplex.RealizationCell (m + 1), fCell c ≠ c₀ := by
    intro c hc
    apply hσ₀notB
    have hface : (fCell c).1.1 = Finset.image jB c.1.1 := by
      dsimp only [fCell]
      rw [AbstractSimplicialComplex.RealizationCell.map_face,
        TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
    have hval := congrArg (fun d ↦ d.1.1.map ⟨Subtype.val, Subtype.val_injective⟩) hc
    change (fCell c).1.1.map ⟨Subtype.val, Subtype.val_injective⟩ =
      σA.map ⟨Subtype.val, Subtype.val_injective⟩ at hval
    rw [hσA_map, hface] at hval
    have heqB : (Finset.image jB c.1.1).map ⟨Subtype.val, Subtype.val_injective⟩ =
        c.1.1.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext y
      simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, huy⟩
        rw [activeComplexInclusion_apply_coe] at huy
        exact ⟨u, hu, huy⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨jB u, ⟨u, hu, rfl⟩, activeComplexInclusion_apply_coe hBM u⟩
    rw [heqB] at hval
    exact hval ▸ mem_toActiveComplex_iff.mp c.1.2
  have hmap_eq : ∀ y : TauCeti.OrderedSimplicialChain B.toActiveComplex (ZMod 2) (m + 1),
      TauCeti.OrderedSimplicialChain.map (ZMod 2) jB (m + 1) y = Finsupp.mapDomain fCell y := by
    have hlin : TauCeti.OrderedSimplicialChain.map (ZMod 2) jB (m + 1) =
        Finsupp.lmapDomain (ZMod 2) (ZMod 2) fCell := by
      refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
      rw [LinearMap.comp_apply, Finsupp.lsingle_apply,
        TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn jB c
          (hjB_strict.strictMonoOn _) 1,
        LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
    exact LinearMap.congr_fun hlin
  have hker_zero : ∀ y : TauCeti.OrderedSimplicialChain B.toActiveComplex (ZMod 2) (m + 1),
      TauCeti.OrderedSimplicialChain.boundary (ZMod 2) m y = 0 → y = 0 := by
    intro y hy
    let z := TauCeti.OrderedSimplicialChain.map (ZMod 2) jB (m + 1) y
    have hz_bd : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) m z = 0 := by
      have hcomm := LinearMap.congr_fun
        (TauCeti.OrderedSimplicialChain.boundary_comp_map (R := ZMod 2) jB m) y
      dsimp only [LinearMap.comp_apply] at hcomm
      rw [hcomm, hy, map_zero]
    have hzc₀ : z c₀ = 0 := by
      change (TauCeti.OrderedSimplicialChain.map (ZMod 2) jB (m + 1) y) c₀ = 0
      rw [hmap_eq]
      exact Finsupp.mapDomain_of_notMem_range y c₀ fun ⟨c, hc⟩ ↦ hc₀_not_range c hc
    have hz0 : z = 0 := by
      ext c
      rw [Finsupp.zero_apply, ← hzc₀]
      exact constant_of_mem_ker_boundary_of_isPseudomanifold hMap_ps hz_bd c c₀
    apply Finsupp.mapDomain_injective hfCell_inj
    rw [← hmap_eq y, show TauCeti.OrderedSimplicialChain.map (ZMod 2) jB (m + 1) y = 0 from hz0,
      Finsupp.mapDomain_zero]
  have : Subsingleton (LinearMap.ker (B.toActiveComplex.orderedOutBoundary (ZMod 2) (m + 1))) :=
    ⟨fun a b ↦ Subtype.ext (by
      rw [hker_zero a.1 (LinearMap.mem_ker.mp a.2), hker_zero b.1 (LinearMap.mem_ker.mp b.2)])⟩
  have : Subsingleton (B.toActiveComplex.SimplicialHomology (ZMod 2) (m + 1)) := inferInstance
  rw [AbstractSimplicialComplex.bettiNumber_def]
  exact Module.finrank_zero_of_subsingleton

/-- **Mayer--Vietoris Complement Acyclicity Lemma (order-free form)**: let `M = A ⊔ B` be a finite
combinatorial `k`-manifold (`2 ≤ k`) with `A ≠ ⊥` and `B ≠ ⊥`. If `M` has the order-free
$\mathbb{Z}_2$ reduced Betti numbers of a `k`-sphere, `A` is $\mathbb{Z}_2$-acyclic
(`A.orderFreeTotalReducedBetti (ZMod 2) = 0`), and `A ⊓ B` is a combinatorial `(k - 1)`-sphere,
then `B` is $\mathbb{Z}_2$-acyclic (`B.orderFreeTotalReducedBetti (ZMod 2) = 0`). -/
theorem orderFreeTotalReducedBetti_right_eq_zero_of_union_zmod2HomologySphere
    {ι : Type u} [DecidableEq ι] {M A B : PreAbstractSimplicialComplex ι} {k : ℕ}
    (hk : 2 ≤ k) (hM_fin : M.faces.Finite) (hM_man : M.IsCombinatorialManifold k)
    (hM_union : M = A ⊔ B) (hA_ne : A ≠ ⊥) (hB_ne : B ≠ ⊥)
    (hM_top : orderFreeReducedBetti M (ZMod 2) k = 1)
    (hM_other : ∀ q : ℕ, q ≠ k → orderFreeReducedBetti M (ZMod 2) q = 0)
    (hA_acyc : orderFreeTotalReducedBetti A (ZMod 2) = 0)
    (hAB_sphere : (A ⊓ B).IsCombinatorialSphere (k - 1)) :
    orderFreeTotalReducedBetti B (ZMod 2) = 0 := by
  have hAM : A ≤ M := hM_union.symm ▸ le_sup_left
  have hBM : B ≤ M := hM_union.symm ▸ le_sup_right
  have hM_ne : M ≠ ⊥ := fun hbot ↦ hA_ne (le_bot_iff.mp (hAM.trans hbot.le))
  have hM_ps : M.IsPseudomanifold k :=
    hM_man.isPseudomanifold_of_two_le hk hM_fin hM_ne (hM_other 0 (by omega))
  have hA_fin : A.faces.Finite := hM_fin.subset hAM
  have hB_fin : B.faces.Finite := hM_fin.subset hBM
  have hAB_fin : (A ⊓ B).faces.Finite := hA_fin.subset inf_le_left
  have hdM : ∀ σ ∈ M, σ.card ≤ k + 1 := fun σ hσ ↦ hM_man.isPure.card_le hσ
  have hdA : ∀ σ ∈ A, σ.card ≤ k + 1 := fun σ hσ ↦ hdM σ (hAM hσ)
  have hA_zero : ∀ q : ℕ, orderFreeReducedBetti A (ZMod 2) q = 0 := fun q ↦ by
    by_cases hq : q < k + 1
    · have hsum := orderFreeTotalReducedBetti_eq_add_sum (K := A) (ZMod 2) hdA
      rw [hA_acyc, reducedBettiMinusOne_of_ne_bot hA_ne, zero_add] at hsum
      exact (Finset.sum_eq_zero_iff.mp hsum.symm) q (Finset.mem_range.mpr hq)
    · exact orderFreeReducedBetti_eq_zero_of_bound (K := A) (ZMod 2) hdA (Nat.le_of_not_lt hq)
  have hAB_betti : ∀ q : ℕ,
      orderFreeReducedBetti (A ⊓ B) (ZMod 2) q = if q = k - 1 then 1 else 0 := by
    let : LinearOrder (A ⊓ B).ActiveVertex := IsWellOrder.linearOrder WellOrderingRel
    have hAsph : (A ⊓ B).toActiveComplex.toPreAbstractSimplicialComplex.IsCombinatorialSphere
        (k - 1) := by
      have hmap : (A ⊓ B).toActiveComplex.toPreAbstractSimplicialComplex.map Subtype.val =
          A ⊓ B := by
        rw [← activeComplex_eq_toActiveComplex']
        exact PaperLib.PreAbstractSimplicialComplex.map_val_activeComplex (A ⊓ B)
      exact IsCombinatorialSphere.of_map Subtype.val_injective (by rwa [hmap])
    have hhom : PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere (A ⊓ B).toActiveComplex
        (k - 1) := by
      apply PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_of_isCombinatorialSphere
      convert hAsph
    intro q
    rw [orderFreeReducedBetti_def,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber]
    cases q with
    | zero =>
      have : Finite (A ⊓ B).ActiveVertex := finite_activeVertex_of_finite_faces' hAB_fin
      have : Nonempty (A ⊓ B).ActiveVertex := nonempty_activeVertex_of_ne_bot' hAB_sphere.ne_bot
      have h0 := PaperLib.AbstractSimplicialComplex.reducedBettiNumber_zero_add_one
        (A ⊓ B).toActiveComplex (ZMod 2)
      have hb0 :=
        (PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff_bettiNumber.mp hhom) 0
      have hk1 : (0 : ℕ) ≠ k - 1 := by omega
      simp only [hk1, ↓reduceIte] at hb0 ⊢
      omega
    | succ m =>
      rw [PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ
        (A ⊓ B).toActiveComplex (ZMod 2) m]
      have hbm :=
        (PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff_bettiNumber.mp hhom) (m + 1)
      have hne0 : m + 1 ≠ 0 := by omega
      simpa [hne0] using hbm
  have hproper : ∃ σ ∈ M, σ.card = k + 1 ∧ σ ∉ B := by
    by_contra hall
    push Not at hall
    have hMB : M ≤ B := fun τ hτ ↦ by
      obtain ⟨σ, hσM, hτσ, hσc⟩ := hM_man.isPure.exists_coface hτ
      exact (B.isRelLowerSet_faces (hall σ hσM hσc)).2 hτσ (M.isRelLowerSet_faces hτ).1
    have hAB_eq : A ⊓ B = A := inf_eq_left.mpr ((le_sup_left : A ≤ A ⊔ B).trans (hM_union ▸ hMB))
    have h1 := hAB_betti (k - 1)
    rw [hAB_eq, hA_zero (k - 1)] at h1
    simp only [↓reduceIte] at h1
    exact absurd h1 (by decide)
  have hBk_zero : orderFreeReducedBetti B (ZMod 2) k = 0 :=
    top_orderFreeReducedBetti_zero_of_proper_facets (Nat.le_of_succ_le hk)
      hBM hM_ps hproper
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let S := mayerVietorisShortComplex A B (ZMod 2)
  have hS : S.ShortExact := mayerVietorisShortComplex_shortExact A B (ZMod 2)
  have : Finite (A ⊓ B).ActiveVertex := finite_activeVertex_of_finite_faces' hAB_fin
  have : Finite A.ActiveVertex := finite_activeVertex_of_finite_faces' hA_fin
  have : Finite B.ActiveVertex := finite_activeVertex_of_finite_faces' hB_fin
  have : Finite (A ⊔ B).ActiveVertex := finite_activeVertex_of_finite_faces' (hM_union ▸ hM_fin)
  have hfinX₁ : ∀ n, Module.Finite (ZMod 2) (S.X₁.homology n) := fun n ↦ by
    dsimp only [S]
    rw [mayerVietorisShortComplex_X₁]
    exact module_finite_augmented_homology (A ⊓ B).toActiveComplex (ZMod 2) n
  have hfinX₃ : ∀ n, Module.Finite (ZMod 2) (S.X₃.homology n) := fun n ↦ by
    dsimp only [S]
    rw [mayerVietorisShortComplex_X₃]
    exact module_finite_augmented_homology (A ⊔ B).toActiveComplex (ZMod 2) n
  have hX₂_iso : ∀ q : ℕ, Nonempty
      (S.X₂.homology (q + 1) ≅
        (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
          B.toActiveComplex (ZMod 2)).homology (q + 1)) := by
    intro q
    dsimp only [S]
    rw [mayerVietorisShortComplex_X₂]
    let F := HomologicalComplex.homologyFunctor (ModuleCat.{u} (ZMod 2))
      (ComplexShape.down ℕ) (q + 1)
    have hfinA : Module.Finite (ZMod 2)
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
          A.toActiveComplex (ZMod 2) q) :=
      module_finite_augmented_homology A.toActiveComplex (ZMod 2) (q + 1)
    have hfrA : Module.finrank (ZMod 2)
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
          A.toActiveComplex (ZMod 2) q) = 0 := by
      rw [← PaperLib.AbstractSimplicialComplex.reducedBettiNumber_def,
        ← PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
        ← orderFreeReducedBetti_def]
      exact hA_zero q
    have hsubA : Subsingleton
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
          A.toActiveComplex (ZMod 2) q) :=
      Module.finrank_zero_iff.mp hfrA
    have hzA : Limits.IsZero
        (F.obj (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
          A.toActiveComplex (ZMod 2))) :=
      (ModuleCat.isZero_iff_subsingleton.mpr hsubA).of_iso
        (LinearEquiv.refl (ZMod 2) _).toModuleIso
    exact ⟨additiveMapBiprodLocal F
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        A.toActiveComplex (ZMod 2))
      (PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
        B.toActiveComplex (ZMod 2)) ≪≫
      biprodSndIsoOfIsZeroLeft hzA⟩
  have hfinX₂ : ∀ q, Module.Finite (ZMod 2) (S.X₂.homology (q + 1)) := fun q ↦ by
    obtain ⟨e₂⟩ := hX₂_iso q
    have : Module.Finite (ZMod 2)
        ((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
          B.toActiveComplex (ZMod 2)).homology (q + 1)) :=
      module_finite_augmented_homology B.toActiveComplex (ZMod 2) (q + 1)
    exact Module.Finite.equiv e₂.symm.toLinearEquiv
  have hfrX₂ : ∀ q,
      Module.finrank (ZMod 2) (S.X₂.homology (q + 1)) = orderFreeReducedBetti B (ZMod 2) q := by
    intro q
    obtain ⟨e₂⟩ := hX₂_iso q
    rw [e₂.toLinearEquiv.finrank_eq, orderFreeReducedBetti_def,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
      PaperLib.AbstractSimplicialComplex.reducedBettiNumber_def]
  have hfrX₁ : ∀ n, Module.finrank (ZMod 2) (S.X₁.homology n) = if n = k then 1 else 0 := by
    intro n
    dsimp only [S]
    rw [mayerVietorisShortComplex_X₁]
    cases n with
    | zero =>
      have hz0 := isZero_augmented_zero_of_ne_bot hAB_sphere.ne_bot (ZMod 2)
      have : Subsingleton
          ((PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex
            (A ⊓ B).toActiveComplex (ZMod 2)).homology 0) :=
        ModuleCat.isZero_iff_subsingleton.mp
          (hz0.of_iso (LinearEquiv.refl (ZMod 2) _).toModuleIso.symm)
      have hk0 : (0 : ℕ) ≠ k := by omega
      simp only [hk0, ↓reduceIte]
      exact Module.finrank_zero_of_subsingleton
    | succ q =>
      change Module.finrank (ZMod 2)
        (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
          (A ⊓ B).toActiveComplex (ZMod 2) q) = _
      rw [← PaperLib.AbstractSimplicialComplex.reducedBettiNumber_def,
        ← PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
        ← orderFreeReducedBetti_def, hAB_betti q]
      have hiff : q = k - 1 ↔ q + 1 = k := by omega
      by_cases hqk : q = k - 1
      · subst hqk
        have hk_eq : k - 1 + 1 = k := by omega
        simp only [hk_eq, ↓reduceIte]
      · have hqk' : q + 1 ≠ k := mt hiff.mpr hqk
        simp only [hqk, hqk', ↓reduceIte]
  have hfrX₃ : ∀ q,
      Module.finrank (ZMod 2) (S.X₃.homology (q + 1)) = if q = k then 1 else 0 := by
    intro q
    dsimp only [S]
    rw [mayerVietorisShortComplex_X₃, ← hM_union]
    change Module.finrank (ZMod 2)
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        M.toActiveComplex (ZMod 2) q) = _
    rw [← PaperLib.AbstractSimplicialComplex.reducedBettiNumber_def,
      ← PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
      ← orderFreeReducedBetti_def]
    by_cases hqk : q = k
    · subst hqk
      simp [hM_top]
    · simp [hqk, hM_other q hqk]
  have hB_all : ∀ q : ℕ, orderFreeReducedBetti B (ZMod 2) q = 0 := by
    intro q
    by_cases hqk : q = k
    · exact hqk ▸ hBk_zero
    · by_cases hqk1 : q = k - 1
      · subst hqk1
        have hk_eq : k - 1 + 1 = k := by omega
        let g1 := HomologicalComplex.homologyMap S.g (k + 1)
        let δk := hS.δ (k + 1) k rfl
        let fk := HomologicalComplex.homologyMap S.f k
        let gk := HomologicalComplex.homologyMap S.g k
        have hex3 := (hS.homology_exact₃ (k + 1) k rfl).moduleCat_range_eq_ker
        have hex1 := (hS.homology_exact₁ (k + 1) k rfl).moduleCat_range_eq_ker
        have hex2 := (hS.homology_exact₂ k).moduleCat_range_eq_ker
        change LinearMap.range g1.hom = LinearMap.ker δk.hom at hex3
        change LinearMap.range δk.hom = LinearMap.ker fk.hom at hex1
        change LinearMap.range fk.hom = LinearMap.ker gk.hom at hex2
        have : Module.Finite (ZMod 2) (S.X₃.homology (k + 1)) := hfinX₃ (k + 1)
        have : Module.Finite (ZMod 2) (S.X₁.homology k) := hfinX₁ k
        have : Module.Finite (ZMod 2) (S.X₂.homology k) := hk_eq ▸ hfinX₂ (k - 1)
        have : Module.Finite (ZMod 2) (S.X₃.homology k) := hfinX₃ k
        have hle_g1 : Module.finrank (ZMod 2) (LinearMap.range g1.hom) ≤ 0 := by
          have h := LinearMap.finrank_range_le g1.hom
          rwa [hfrX₂ k, hBk_zero] at h
        have hrn_δ : Module.finrank (ZMod 2) (LinearMap.range δk.hom) +
            Module.finrank (ZMod 2) (LinearMap.ker δk.hom) = 1 := by
          have h := LinearMap.finrank_range_add_finrank_ker δk.hom
          rw [hfrX₃ k] at h
          simpa using h
        have hrn_f : Module.finrank (ZMod 2) (LinearMap.range fk.hom) +
            Module.finrank (ZMod 2) (LinearMap.ker fk.hom) = 1 := by
          have h := LinearMap.finrank_range_add_finrank_ker fk.hom
          rw [hfrX₁ k] at h
          simpa using h
        have hrn_g : Module.finrank (ZMod 2) (LinearMap.range gk.hom) +
            Module.finrank (ZMod 2) (LinearMap.ker gk.hom) =
            orderFreeReducedBetti B (ZMod 2) (k - 1) := by
          have h := LinearMap.finrank_range_add_finrank_ker gk.hom
          have h2k : Module.finrank (ZMod 2) (S.X₂.homology k) =
              orderFreeReducedBetti B (ZMod 2) (k - 1) :=
            (congrArg (fun n ↦ Module.finrank (ZMod 2) (S.X₂.homology n)) hk_eq.symm).trans
              (hfrX₂ (k - 1))
          rwa [h2k] at h
        have hle_gk : Module.finrank (ZMod 2) (LinearMap.range gk.hom) ≤ 0 := by
          have h := Submodule.finrank_le (LinearMap.range gk.hom)
          have hk1ne : k - 1 ≠ k := by omega
          have h3 : Module.finrank (ZMod 2) (S.X₃.homology k) = 0 :=
            (congrArg (fun n ↦ Module.finrank (ZMod 2) (S.X₃.homology n)) hk_eq.symm).trans
              (by
                rw [hfrX₃ (k - 1)]
                simp [hk1ne])
          rwa [h3] at h
        rw [hex3] at hle_g1
        rw [hex1] at hrn_δ
        rw [hex2] at hrn_f
        omega
      · let fq := HomologicalComplex.homologyMap S.f (q + 1)
        let gq := HomologicalComplex.homologyMap S.g (q + 1)
        have hex2 := (hS.homology_exact₂ (q + 1)).moduleCat_range_eq_ker
        change LinearMap.range fq.hom = LinearMap.ker gq.hom at hex2
        have : Module.Finite (ZMod 2) (S.X₂.homology (q + 1)) := hfinX₂ q
        have : Module.Finite (ZMod 2) (S.X₃.homology (q + 1)) := hfinX₃ (q + 1)
        have hrn := LinearMap.finrank_range_add_finrank_ker gq.hom
        rw [hfrX₂ q, ← hex2] at hrn
        have hle_f : Module.finrank (ZMod 2) (LinearMap.range fq.hom) ≤ 0 := by
          have h := LinearMap.finrank_range_le fq.hom
          have hq1ne : q + 1 ≠ k := by omega
          rw [hfrX₁ (q + 1)] at h
          simpa [hq1ne] using h
        have hle_g : Module.finrank (ZMod 2) (LinearMap.range gq.hom) ≤ 0 := by
          have h := Submodule.finrank_le (LinearMap.range gq.hom)
          rw [hfrX₃ q] at h
          simpa [hqk] using h
        omega
  rw [orderFreeTotalReducedBetti_def, reducedBettiMinusOne_of_ne_bot hB_ne]
  simp only [hB_all, finsum_zero, add_zero]

/-- **Mayer--Vietoris Complement Acyclicity Lemma (`totalReducedBetti` form)**: for a finite
combinatorial `k`-manifold `M = A ⊔ B` (`2 ≤ k`) over a linearly ordered vertex type with `A ≠ ⊥`
and `B ≠ ⊥`, if `M` has the $\mathbb{Z}_2$ reduced Betti numbers of a `k`-sphere, `A` is
$\mathbb{Z}_2$-acyclic (`A.totalReducedBetti (ZMod 2) = 0`), and `A ⊓ B` is a combinatorial
`(k - 1)`-sphere, then `B.totalReducedBetti (ZMod 2) = 0`. -/
theorem totalReducedBetti_right_eq_zero_of_union_zmod2HomologySphere
    {ι : Type u} [LinearOrder ι] [DecidableEq ι] {M A B : PreAbstractSimplicialComplex ι} {k : ℕ}
    (hk : 2 ≤ k) (hM_fin : M.faces.Finite) (hM_man : M.IsCombinatorialManifold k)
    (hM_union : M = A ⊔ B) (hA_ne : A ≠ ⊥) (hB_ne : B ≠ ⊥)
    (hM_top : M.reducedBettiNumber (ZMod 2) k = 1)
    (hM_other : ∀ q : ℕ, q ≠ k → M.reducedBettiNumber (ZMod 2) q = 0)
    (hA_acyc : A.totalReducedBetti (ZMod 2) = 0)
    (hAB_sphere : (A ⊓ B).IsCombinatorialSphere (k - 1)) :
    B.totalReducedBetti (ZMod 2) = 0 := by
  have hA_fin : A.faces.Finite := hM_fin.subset (hM_union ▸ le_sup_left)
  have hB_fin : B.faces.Finite := hM_fin.subset (hM_union ▸ le_sup_right)
  rw [totalReducedBetti_eq_orderFreeTotalReducedBetti hB_fin (ZMod 2)]
  refine orderFreeTotalReducedBetti_right_eq_zero_of_union_zmod2HomologySphere hk hM_fin hM_man
    hM_union hA_ne hB_ne ?_ ?_ ?_ hAB_sphere
  · rwa [← reducedBettiNumber_eq_orderFreeReducedBetti hM_fin (ZMod 2) k]
  · intro q hq
    rw [← reducedBettiNumber_eq_orderFreeReducedBetti hM_fin (ZMod 2) q]
    exact hM_other q hq
  · rwa [← totalReducedBetti_eq_orderFreeTotalReducedBetti hA_fin (ZMod 2)]

/-- **Concrete `∂Δ^3` Complement-Acyclicity Witness (`Fin 4`)**: decomposing the boundary of the
`3`-simplex `M = simplexBoundary univ` (`k = 2`) into the `2`-simplex `A = simplex {0, 1, 2}` and
the opposite vertex star `B = closedStar M {3}` meets along the hollow triangle
`A ⊓ B = simplexBoundary {0, 1, 2}` (`1`-sphere) and yields `B.totalReducedBetti (ZMod 2) = 0`. -/
theorem complementAcyclic_tetrahedronBoundary_witness :
    let M : PreAbstractSimplicialComplex (Fin 4) := simplexBoundary Finset.univ
    let A : PreAbstractSimplicialComplex (Fin 4) := simplex ({0, 1, 2} : Finset (Fin 4))
    let B : PreAbstractSimplicialComplex (Fin 4) := closedStar M {3}
    M = A ⊔ B ∧
      A ⊓ B = simplexBoundary ({0, 1, 2} : Finset (Fin 4)) ∧
      (A ⊓ B).IsCombinatorialSphere 1 ∧
      B.totalReducedBetti (ZMod 2) = 0 := by
  intro M A B
  have hM_sph : M.IsCombinatorialSphere 2 :=
    isCombinatorialSphere_simplexBoundary (by decide)
  have hM_fin : M.faces.Finite := finite_faces_simplexBoundary Finset.univ
  have hA_fin : A.faces.Finite := finite_faces_simplex _
  have hunion : M = A ⊔ B := by
    refine SetLike.ext fun σ ↦ ?_
    simp only [M, A, B, mem_sup, mem_simplex, mem_closedStar, mem_simplexBoundary]
    decide +revert
  have hinter : A ⊓ B = simplexBoundary ({0, 1, 2} : Finset (Fin 4)) := by
    refine SetLike.ext fun σ ↦ ?_
    simp only [M, A, B, mem_inf, mem_simplex, mem_closedStar, mem_simplexBoundary]
    decide +revert
  have hAB_sph : (A ⊓ B).IsCombinatorialSphere 1 := by
    rw [hinter]
    exact isCombinatorialSphere_simplexBoundary (by decide)
  have hA_cone : IsCone A (0 : Fin 4) :=
    ⟨mem_simplex.mpr ⟨Finset.singleton_nonempty _, by decide⟩, fun σ hσ ↦
      mem_simplex.mpr ⟨Finset.insert_nonempty _ _,
        Finset.insert_subset (by decide) (mem_simplex.mp hσ).2⟩⟩
  have hA_acyc : A.totalReducedBetti (ZMod 2) = 0 := by
    rw [totalReducedBetti_eq_orderFreeTotalReducedBetti hA_fin (ZMod 2)]
    exact PaperLib.PreAbstractSimplicialComplex.IsCone.orderFreeTotalReducedBetti_eq_zero
      hA_cone (ZMod 2)
  have hA_ne : A ≠ ⊥ := fun h ↦ by
    have hm : ({0} : Finset (Fin 4)) ∈ A := hA_cone.apex_mem
    rw [h] at hm
    exact hm
  have hB_ne : B ≠ ⊥ := fun h ↦ by
    have hm : ({3} : Finset (Fin 4)) ∈ B := by
      simp only [B, M, mem_closedStar, mem_simplexBoundary]
      decide
    rw [h] at hm
    exact hm
  let L : AbstractSimplicialComplex (Fin 4) :=
    AbstractSimplicialComplex.standardSuccSimplexBoundary 2
  have hLM : L.toPreAbstractSimplicialComplex = M := by
    refine SetLike.ext fun σ ↦ ?_
    change σ ∈ AbstractSimplicialComplex.standardSuccSimplexBoundary 2 ↔
      σ ∈ simplexBoundary (Finset.univ : Finset (Fin 4))
    rw [AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff, mem_simplexBoundary]
  have hLhom : PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere L 2 :=
    PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_of_isCombinatorialSphere
      (hLM ▸ hM_sph)
  have hM_betti : ∀ q : ℕ, M.reducedBettiNumber (ZMod 2) q = if q = 2 then 1 else 0 := by
    intro q
    rw [reducedBettiNumber_eq_orderFreeReducedBetti hM_fin (ZMod 2) q, ← hLM,
      orderFreeReducedBetti_toPreAbstractSimplicialComplex,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber]
    cases q with
    | zero =>
      have h0 := PaperLib.AbstractSimplicialComplex.reducedBettiNumber_zero_add_one L (ZMod 2)
      have hb0 :=
        (PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff_bettiNumber.mp hLhom) 0
      simp only [↓reduceIte, Nat.reduceEqDiff] at hb0 ⊢
      omega
    | succ m =>
      rw [PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ L (ZMod 2) m]
      have hbm :=
        (PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff_bettiNumber.mp hLhom) (m + 1)
      have hne0 : m + 1 ≠ 0 := by omega
      simpa [hne0] using hbm
  refine ⟨hunion, hinter, hAB_sph, ?_⟩
  exact totalReducedBetti_right_eq_zero_of_union_zmod2HomologySphere
    (by decide : 2 ≤ 2) hM_fin hM_sph.isCombinatorialManifold hunion hA_ne hB_ne
    (by simpa using hM_betti 2) (fun q hq ↦ by simpa [hq] using hM_betti q) hA_acyc hAB_sph

end MayerVietorisComplementAcyclic

end PreAbstractSimplicialComplex

end
