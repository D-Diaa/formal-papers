/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.BiasedDerived
public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedBetti
public import PaperLib.AlgebraicTopology.SimplicialComplex.SubcomplexNerve

import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Homeomorph

/-!
# Reduced Betti and Combinatorial-Sphere Invariance under Stellar and Barycentric Subdivisions

Order-free and linearly ordered reduced Betti numbers on simplicial precomplexes, homeomorphism
invariance of order-free reduced Betti numbers across geometric realizations, invariance of reduced
Betti numbers and total reduced Betti numbers under forward stellar subdivisions, stellar
equivalences, intrinsic stellar equivalences, biased derived subdivisions, and barycentric
subdivisions, and combinatorial-sphere reflection and preservation under barycentric subdivision.
All definitions and theorems live in `namespace PaperLib` and are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeTotalReducedBetti`:
  order-free degreewise and total reduced Betti numbers on simplicial precomplexes.

## Main results

- `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_zero_of_isEmpty_vertex`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_homeomorph_realization`:
  vanishing on empty vertex types and homeomorphism invariance of order-free reduced Betti numbers
  across geometric realizations.
- `PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_def`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeTotalReducedBetti_def`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_bot`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeTotalReducedBetti_bot`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_toPreAbstractSimplicialComplex`,
  `PaperLib.PreAbstractSimplicialComplex.reducedBettiNumber_eq_orderFreeReducedBetti`,
  `PaperLib.PreAbstractSimplicialComplex.totalReducedBetti_eq_orderFreeTotalReducedBetti`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_eq_zero_of_bound`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeTotalReducedBetti_eq_add_sum`,
  `PaperLib.PreAbstractSimplicialComplex.IsCone.orderFreeReducedBetti_eq_zero`,
  `PaperLib.PreAbstractSimplicialComplex.IsCone.orderFreeTotalReducedBetti_eq_zero`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_map`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeTotalReducedBetti_map`:
  bridges to `AbstractSimplicialComplex.orderFreeReducedBetti` and
  `PreAbstractSimplicialComplex.reducedBettiNumber`, dimension bounds, cone vanishing, and
  injective relabeling invariance.
- `PaperLib.PreAbstractSimplicialComplex.StellarEquivalentUpToRelabeling.orderFreeReducedBetti_eq`,
  `PaperLib.PreAbstractSimplicialComplex.StellarEquivalentUpToRelabeling`
  `.orderFreeTotalReducedBetti_eq`,
  `PaperLib.PreAbstractSimplicialComplex.StellarEquivalent.orderFreeReducedBetti_eq`,
  `PaperLib.PreAbstractSimplicialComplex.StellarEquivalent.orderFreeTotalReducedBetti_eq`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_stellarSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeTotalReducedBetti_stellarSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.reducedBettiNumber_stellarSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.totalReducedBetti_stellarSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.StellarEquivalent.reducedBettiNumber_eq`,
  `PaperLib.PreAbstractSimplicialComplex.StellarEquivalent.totalReducedBetti_eq`,
  `PaperLib.PreAbstractSimplicialComplex.StellarEquivalentUpToRelabeling.reducedBettiNumber_eq`,
  `PaperLib.PreAbstractSimplicialComplex.StellarEquivalentUpToRelabeling.totalReducedBetti_eq`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_biasedDerivedSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeTotalReducedBetti_biasedDerivedSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_barycentricSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.orderFreeTotalReducedBetti_barycentricSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.reducedBettiNumber_barycentricSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.totalReducedBetti_barycentricSubdivision`:
  reduced Betti invariance across stellar, biased derived, and barycentric subdivisions.
- `PaperLib.PreAbstractSimplicialComplex.isCombinatorialSphere_of_barycentricSubdivision`,
  `PaperLib.PreAbstractSimplicialComplex.isCombinatorialSphere_barycentricSubdivision_iff`:
  combinatorial-sphere reflection and equivalence under barycentric subdivision.

## References

* J. W. Alexander, *The Combinatorial Theory of Complexes* (1930), Annals of Mathematics 31(2),
  292--320, doi:10.2307/1968099.
* J. R. Munkres, *Elements of Algebraic Topology* (1984), Addison-Wesley Publishing Company, Menlo
  Park, CA, Chapter 2, §§13--18, ISBN 0-201-04586-9, Zbl 0673.55001.
* W. B. R. Lickorish, *Simplicial moves on complexes and manifolds* (1999), Geometry & Topology
  Monographs 2, 299--320, doi:10.2140/gtm.1999.2.299, Zbl 0963.57013.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Chapter 2, Section 2.1, Theorem 2.27, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

simplicial complex, reduced Betti number, stellar subdivision, barycentric subdivision,
combinatorial sphere
-/

public section

noncomputable section

open CategoryTheory Finset TauCeti

universe u v w

/-! ### 1. Homeomorphism Invariance of Order-Free Reduced Betti Numbers -/

namespace PaperLib.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

section HomeomorphBetti

private lemma isEmpty_iff_of_homeomorph_realization {α : Type u} {β : Type w}
    {A : _root_.AbstractSimplicialComplex α} {B : _root_.AbstractSimplicialComplex β}
    (r : Realization A ≃ₜ Realization B) : IsEmpty α ↔ IsEmpty β := by
  constructor
  · intro hα
    refine ⟨fun b ↦ ?_⟩
    let x : Realization A := r.symm (B.vertex b)
    obtain ⟨a, -⟩ := (A.isRelLowerSet_faces (support_mem A x)).1
    exact hα.false a
  · intro hβ
    refine ⟨fun a ↦ ?_⟩
    let y : Realization B := r (A.vertex a)
    obtain ⟨b, -⟩ := (B.isRelLowerSet_faces (support_mem B y)).1
    exact hβ.false b

/-- Every order-free reduced Betti number of an abstract simplicial complex on an empty vertex type
vanishes. -/
theorem orderFreeReducedBetti_eq_zero_of_isEmpty_vertex {α : Type u} [IsEmpty α]
    (A : _root_.AbstractSimplicialComplex α) (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti A 𝔽 q = 0 := by
  let : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  rw [orderFreeReducedBetti_eq_reducedBettiNumber, reducedBettiNumber_def]
  have : IsEmpty (A.RealizationCell q) :=
    ⟨fun c ↦ (A.isRelLowerSet_faces c.1.2).1.elim fun v _ ↦ isEmptyElim v⟩
  have : Subsingleton (PaperLib.AbstractSimplicialComplex.AugmentedChain A 𝔽 (q + 1)) :=
    inferInstance
  have : Subsingleton
      (LinearMap.ker (PaperLib.AbstractSimplicialComplex.augmentedChainBoundary A 𝔽 q)) :=
    inferInstance
  have : Subsingleton (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology A 𝔽 q) :=
    (PaperLib.AbstractSimplicialComplex.reducedSimplicialHomologyEquivQuotient
      A 𝔽 q).toEquiv.subsingleton
  exact Module.finrank_zero_of_subsingleton

private def pushEquivComplex {α : Type*} {κ : Type*} (A : _root_.AbstractSimplicialComplex α)
    (e : α ≃ κ) : _root_.AbstractSimplicialComplex κ where
  faces := {σ : Finset κ | σ.map e.symm.toEmbedding ∈ A}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨Finset.map_nonempty.mp (A.isRelLowerSet_faces hσ).1, fun {_} hτσ hτ ↦
      (A.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hτσ) hτ.map⟩
  singleton_mem x := by
    change ({x} : Finset κ).map e.symm.toEmbedding ∈ A
    rw [Finset.map_singleton]
    exact A.singleton_mem (e.symm x)

private def pushEquivRealizationHomeomorph {α : Type*} {κ : Type*}
    (A : _root_.AbstractSimplicialComplex α) (e : α ≃ κ) :
    Realization A ≃ₜ Realization (pushEquivComplex A e) := by
  classical
  let L := pushEquivComplex A e
  have hmap : A.toPreAbstractSimplicialComplex.map e.toEmbedding =
      L.toPreAbstractSimplicialComplex := by
    refine _root_.PreAbstractSimplicialComplex.ext (Set.ext fun τ ↦ ?_)
    change (∃ σ ∈ A, σ.image e = τ) ↔ τ.map e.symm.toEmbedding ∈ A
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      have heq : (σ.image e).map e.symm.toEmbedding = σ := by
        ext x
        simp
      rwa [heq]
    · intro hτ
      refine ⟨τ.map e.symm.toEmbedding, hτ, ?_⟩
      rw [Finset.map_eq_image, Equiv.coe_toEmbedding, Finset.image_image]
      ext y
      simp
  let r₀ := _root_.PreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (P := A.toPreAbstractSimplicialComplex) (L := L)
    (R := L.toPreAbstractSimplicialComplex) e.toEmbedding hmap rfl le_rfl
  exact r₀.trans ((Homeomorph.setCongr
    (s := {y : Realization L | y.1.support ∈ L.toPreAbstractSimplicialComplex})
    (t := Set.univ)
    (Set.eq_univ_of_forall fun y ↦ support_mem L y)).trans
    (Homeomorph.Set.univ (Realization L)))

private lemma orderFreeReducedBetti_pushEquivComplex {α : Type*} {κ : Type*}
    (A : _root_.AbstractSimplicialComplex α) (e : α ≃ κ) (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti A 𝔽 q =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti (pushEquivComplex A e) 𝔽 q :=
  PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_equiv e (fun σ ↦ by
    change (σ.map e.toEmbedding).map e.symm.toEmbedding ∈ A ↔ σ ∈ A
    rw [Finset.map_map]
    simp) 𝔽 q

/-- Finite abstract simplicial complexes with homeomorphic geometric realizations have equal
order-free reduced Betti numbers over any division ring `𝔽` in every degree `q`. -/
theorem orderFreeReducedBetti_eq_of_homeomorph_realization {α : Type u} {β : Type w}
    [Finite α] [Finite β]
    {A : _root_.AbstractSimplicialComplex α} {B : _root_.AbstractSimplicialComplex β}
    (r : Realization A ≃ₜ Realization B) (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti A 𝔽 q =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti B 𝔽 q := by
  have hemp := isEmpty_iff_of_homeomorph_realization r
  rcases isEmpty_or_nonempty α with hα | hα
  · have : IsEmpty β := hemp.mp hα
    rw [orderFreeReducedBetti_eq_zero_of_isEmpty_vertex A 𝔽 q,
      orderFreeReducedBetti_eq_zero_of_isEmpty_vertex B 𝔽 q]
  · have hβ : Nonempty β := not_isEmpty_iff.mp (mt hemp.mpr (not_isEmpty_iff.mpr hα))
    let : Fintype α := Fintype.ofFinite α
    let : Fintype β := Fintype.ofFinite β
    let m := Fintype.card α
    let n := Fintype.card β
    let eA : α ≃ ULift.{v} (Fin m) := (Fintype.equivFin α).trans Equiv.ulift.symm
    let eB : β ≃ ULift.{v} (Fin n) := (Fintype.equivFin β).trans Equiv.ulift.symm
    let A' := pushEquivComplex A eA
    let B' := pushEquivComplex B eB
    rw [show PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti A 𝔽 q =
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti A' 𝔽 q from
        orderFreeReducedBetti_pushEquivComplex A eA 𝔽 q,
      show PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti B 𝔽 q =
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti B' 𝔽 q from
        orderFreeReducedBetti_pushEquivComplex B eB 𝔽 q]
    let : LinearOrder (ULift.{v} (Fin m)) := LinearOrder.lift' ULift.down ULift.down_injective
    let : LinearOrder (ULift.{v} (Fin n)) := LinearOrder.lift' ULift.down ULift.down_injective
    rw [orderFreeReducedBetti_eq_reducedBettiNumber, orderFreeReducedBetti_eq_reducedBettiNumber]
    let r' : Realization A' ≃ₜ Realization B' :=
      (pushEquivRealizationHomeomorph A eA).symm.trans
        (r.trans (pushEquivRealizationHomeomorph B eB))
    have hbetti : ∀ k : ℕ, A'.bettiNumber 𝔽 k = B'.bettiNumber 𝔽 k := fun k ↦ by
      let F := (_root_.AlgebraicTopology.singularHomologyFunctor.{v} (ModuleCat.{v} 𝔽) k).obj
        (ModuleCat.of 𝔽 𝔽)
      rw [← A'.finrank_orderedSimplicialChainComplex_homology 𝔽 k,
        ← B'.finrank_orderedSimplicialChainComplex_homology 𝔽 k]
      exact ((TauCeti.orderedSimplicialHomologyIsoSingularHomology A' 𝔽 k) ≪≫
        F.mapIso (TopCat.isoOfHomeo (X := TopCat.of A'.Realization)
          (Y := TopCat.of B'.Realization) r') ≪≫
        (TauCeti.orderedSimplicialHomologyIsoSingularHomology B' 𝔽 k).symm).toLinearEquiv.finrank_eq
    cases q with
    | zero =>
      have : Nonempty (ULift.{v} (Fin m)) := ⟨eA (Classical.arbitrary α)⟩
      have : Nonempty (ULift.{v} (Fin n)) := ⟨eB (Classical.arbitrary β)⟩
      have hA0 := PaperLib.AbstractSimplicialComplex.reducedBettiNumber_zero_add_one A' 𝔽
      have hB0 := PaperLib.AbstractSimplicialComplex.reducedBettiNumber_zero_add_one B' 𝔽
      have hb0 := hbetti 0
      omega
    | succ d =>
      rw [PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ A' 𝔽 d,
        PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ B' 𝔽 d, hbetti (d + 1)]

end HomeomorphBetti

end PaperLib.AbstractSimplicialComplex

/-! ### 2. Precomplex Order-Free Reduced Betti Numbers and Subdivision Invariance -/

namespace PaperLib.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section OrderFreeBetti

/-- Order-free `q`-th reduced simplicial Betti number of a simplicial precomplex `K` over a
division ring `𝔽`, defined as
`PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K.toActiveComplex 𝔽 q`. -/
def orderFreeReducedBetti {ι : Type u} (K : _root_.PreAbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) : ℕ :=
  PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K.toActiveComplex 𝔽 q

/-- Definitional equation for `PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti`. -/
theorem orderFreeReducedBetti_def {ι : Type u} (K : _root_.PreAbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    orderFreeReducedBetti K 𝔽 q =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K.toActiveComplex 𝔽 q := by
  rfl

/-- Order-free total reduced Betti number
`K.reducedBettiMinusOne + ∑ᶠ q, orderFreeReducedBetti K 𝔽 q` of a simplicial precomplex `K` over
`𝔽`. -/
def orderFreeTotalReducedBetti {ι : Type u} (K : _root_.PreAbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] : ℕ :=
  K.reducedBettiMinusOne + ∑ᶠ q : ℕ, orderFreeReducedBetti K 𝔽 q

/-- Definitional equation for
`PaperLib.PreAbstractSimplicialComplex.orderFreeTotalReducedBetti`. -/
theorem orderFreeTotalReducedBetti_def {ι : Type u} (K : _root_.PreAbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeTotalReducedBetti K 𝔽 =
      K.reducedBettiMinusOne + ∑ᶠ q : ℕ, orderFreeReducedBetti K 𝔽 q := by
  rfl

/-- Every nonnegative order-free reduced Betti number of `⊥` vanishes. -/
@[simp]
theorem orderFreeReducedBetti_bot {ι : Type u} (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    orderFreeReducedBetti (⊥ : _root_.PreAbstractSimplicialComplex ι) 𝔽 q = 0 := by
  rw [orderFreeReducedBetti_def]
  have : IsEmpty (⊥ : _root_.PreAbstractSimplicialComplex ι).ActiveVertex := ⟨fun v ↦ v.2⟩
  exact PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_zero_of_isEmpty_vertex _ 𝔽 q

/-- The void precomplex `⊥` has order-free total reduced Betti number `1`. -/
@[simp]
theorem orderFreeTotalReducedBetti_bot {ι : Type u} (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeTotalReducedBetti (⊥ : _root_.PreAbstractSimplicialComplex ι) 𝔽 = 1 := by
  rw [orderFreeTotalReducedBetti_def, reducedBettiMinusOne_bot]
  simp only [orderFreeReducedBetti_bot, finsum_zero, add_zero]

/-- On the underlying precomplex of an `AbstractSimplicialComplex`, `orderFreeReducedBetti` agrees
with `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti`. -/
@[simp]
theorem orderFreeReducedBetti_toPreAbstractSimplicialComplex {ι : Type u}
    (L : _root_.AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    orderFreeReducedBetti L.toPreAbstractSimplicialComplex 𝔽 q =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti L 𝔽 q := by
  rw [orderFreeReducedBetti_def,
    toActiveComplex_orderFreeReducedBetti_eq_of_isAbstract L.toPreAbstractSimplicialComplex
      L.singleton_mem 𝔽 q]
  congr 1

private lemma activeComplex_eq_toActiveComplex {ι : Type u}
    (K : _root_.PreAbstractSimplicialComplex ι) :
    activeComplex K = K.toActiveComplex :=
  _root_.AbstractSimplicialComplex.ext (Set.ext fun _ ↦ Iff.rfl)

private lemma finite_activeVertex_of_finite_faces {ι : Type u}
    {K : _root_.PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) : Finite K.ActiveVertex := by
  have : Finite K.faces := hK.to_subtype
  exact Finite.of_injective
    (fun v : K.ActiveVertex ↦ (⟨{v.1}, v.2⟩ : K.faces))
    fun _ _ h ↦ Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))

private lemma nonempty_activeVertex_of_ne_bot {ι : Type u}
    {K : _root_.PreAbstractSimplicialComplex ι} (hK : K ≠ ⊥) : Nonempty K.ActiveVertex := by
  obtain ⟨σ, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hK)
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  exact ⟨⟨v, singleton_mem_of_mem hσ hv⟩⟩

/-- On any finite-face precomplex over a linearly ordered vertex type, `reducedBettiNumber` agrees
with `orderFreeReducedBetti` in every degree `q`. -/
theorem reducedBettiNumber_eq_orderFreeReducedBetti {ι : Type u} [LinearOrder ι]
    {K : _root_.PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    K.reducedBettiNumber 𝔽 q = orderFreeReducedBetti K 𝔽 q := by
  by_cases hbot : K = ⊥
  · subst hbot
    rw [reducedBettiNumber_bot, orderFreeReducedBetti_bot]
  · rw [orderFreeReducedBetti_def,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber]
    cases q with
    | zero =>
      have : Finite K.ActiveVertex := finite_activeVertex_of_finite_faces hK
      have : Nonempty K.ActiveVertex := nonempty_activeVertex_of_ne_bot hbot
      have h0 := PaperLib.AbstractSimplicialComplex.reducedBettiNumber_zero_add_one
        K.toActiveComplex 𝔽
      rw [reducedBettiNumber_zero, activeComplex_eq_toActiveComplex]
      simp only [hbot, ↓reduceIte]
      omega
    | succ m =>
      rw [reducedBettiNumber_succ, activeComplex_eq_toActiveComplex,
        PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ K.toActiveComplex 𝔽 m]

/-- On any finite-face precomplex over a linearly ordered vertex type, `totalReducedBetti` agrees
with `orderFreeTotalReducedBetti`. -/
theorem totalReducedBetti_eq_orderFreeTotalReducedBetti {ι : Type u} [LinearOrder ι]
    {K : _root_.PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    K.totalReducedBetti 𝔽 = orderFreeTotalReducedBetti K 𝔽 := by
  rw [totalReducedBetti_def, orderFreeTotalReducedBetti_def]
  congr 1
  exact finsum_congr fun q ↦ reducedBettiNumber_eq_orderFreeReducedBetti hK 𝔽 q

/-- If every face of `K` has cardinality at most `d`, then `orderFreeReducedBetti K 𝔽 q = 0` for
all `d ≤ q`. -/
theorem orderFreeReducedBetti_eq_zero_of_bound {ι : Type u}
    {K : _root_.PreAbstractSimplicialComplex ι} (𝔽 : Type v) [DivisionRing 𝔽] {d q : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) (hq : d ≤ q) :
    orderFreeReducedBetti K 𝔽 q = 0 := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  cases q with
  | zero =>
    have hbot : K = ⊥ := eq_bot_iff.mpr fun σ hσ ↦ by
      have := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ).1
      have := hd σ hσ
      omega
    rw [hbot, orderFreeReducedBetti_bot]
  | succ m =>
    rw [orderFreeReducedBetti_def,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
      PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ K.toActiveComplex 𝔽 m]
    refine K.toActiveComplex.bettiNumber_eq_zero_of_bound 𝔽 (d := d) (fun σ hσ ↦ ?_) hq
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    exact hd _ (mem_toActiveComplex_iff.mp hσ)

/-- Bounded sum formula for `orderFreeTotalReducedBetti` when every face of `K` has cardinality at
most `d`. -/
theorem orderFreeTotalReducedBetti_eq_add_sum {ι : Type u}
    {K : _root_.PreAbstractSimplicialComplex ι} (𝔽 : Type v) [DivisionRing 𝔽] {d : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) :
    orderFreeTotalReducedBetti K 𝔽 =
      K.reducedBettiMinusOne + ∑ q ∈ Finset.range d, orderFreeReducedBetti K 𝔽 q := by
  rw [orderFreeTotalReducedBetti_def, finsum_eq_sum_of_support_subset _ (s := Finset.range d)]
  intro q hq
  rw [Function.mem_support] at hq
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hqd
  exact hq (orderFreeReducedBetti_eq_zero_of_bound 𝔽 hd (Nat.le_of_not_lt hqd))

/-- Every order-free reduced Betti number of a simplicial cone vanishes. -/
theorem IsCone.orderFreeReducedBetti_eq_zero {ι : Type u} [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι} {v₀ : ι} (h : IsCone K v₀)
    (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    orderFreeReducedBetti K 𝔽 q = 0 := by
  rw [orderFreeReducedBetti_def]
  exact PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_zero_of_cone
    K.toActiveComplex 𝔽
    (fun σ hσ ↦ mem_toActiveComplex_insert_of_isCone h inferInstance σ hσ) q

/-- The order-free total reduced Betti number of any simplicial cone vanishes. -/
theorem IsCone.orderFreeTotalReducedBetti_eq_zero {ι : Type u} [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι} {v₀ : ι} (h : IsCone K v₀)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeTotalReducedBetti K 𝔽 = 0 := by
  rw [orderFreeTotalReducedBetti_def, reducedBettiMinusOne_of_ne_bot h.ne_bot]
  simp only [IsCone.orderFreeReducedBetti_eq_zero h 𝔽, finsum_zero, add_zero]

/-- Injective vertex relabeling preserves `orderFreeReducedBetti` in every degree `q`. -/
theorem orderFreeReducedBetti_map {ι : Type u} {κ : Type w} [DecidableEq κ]
    (K : _root_.PreAbstractSimplicialComplex ι) {f : ι → κ} (hf : Function.Injective f)
    (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    orderFreeReducedBetti (K.map f) 𝔽 q = orderFreeReducedBetti K 𝔽 q := by
  let eFun : K.ActiveVertex → (K.map f).ActiveVertex :=
    fun v ↦ ⟨f v.1, mem_map_iff.mpr ⟨{v.1}, v.2, Finset.image_singleton f v.1⟩⟩
  have he_bij : Function.Bijective eFun :=
    ⟨fun _ _ h ↦ Subtype.ext (hf (Subtype.ext_iff.mp h)), fun w ↦ by
      obtain ⟨τ, hτK, hτf⟩ := mem_map_iff.mp w.2
      obtain ⟨x, hxτ, hfx⟩ := Finset.mem_image.mp (hτf ▸ Finset.mem_singleton_self w.1)
      exact ⟨⟨x, singleton_mem_of_mem hτK hxτ⟩, Subtype.ext hfx⟩⟩
  let e : K.ActiveVertex ≃ (K.map f).ActiveVertex := Equiv.ofBijective eFun he_bij
  refine (PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_equiv e
    (fun σ ↦ ?_) 𝔽 q).symm
  have himg : (σ.map e.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (σ.map ⟨Subtype.val, Subtype.val_injective⟩).image f := by
    ext y
    simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨e v, ⟨v, hv, rfl⟩, rfl⟩
  rw [mem_toActiveComplex_iff, mem_toActiveComplex_iff, himg, mem_map_iff]
  constructor
  · rintro ⟨τ, hτK, hEq⟩
    rwa [Finset.image_injective hf hEq.symm]
  · intro hσ
    exact ⟨_, hσ, rfl⟩

/-- Injective vertex relabeling preserves `orderFreeTotalReducedBetti`. -/
theorem orderFreeTotalReducedBetti_map {ι : Type u} {κ : Type w} [DecidableEq κ]
    (K : _root_.PreAbstractSimplicialComplex ι) {f : ι → κ} (hf : Function.Injective f)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeTotalReducedBetti (K.map f) 𝔽 = orderFreeTotalReducedBetti K 𝔽 := by
  rw [orderFreeTotalReducedBetti_def, orderFreeTotalReducedBetti_def,
    reducedBettiMinusOne_def, reducedBettiMinusOne_def,
    _root_.PreAbstractSimplicialComplex.map_eq_bot_iff]
  congr 1
  exact finsum_congr fun q ↦ orderFreeReducedBetti_map K hf 𝔽 q

end OrderFreeBetti

section SubdivisionBettiAndSphere

private def toActiveComplexPolyhedronHomeomorph {ι : Type u}
    (P : _root_.PreAbstractSimplicialComplex ι) :
    _root_.AbstractSimplicialComplex.Realization P.toActiveComplex ≃ₜ
      {y : _root_.AbstractSimplicialComplex.Realization (⊤ : _root_.AbstractSimplicialComplex ι) //
        y.1.support ∈ P} := by
  classical
  let f : P.ActiveVertex ↪ ↑P.vertices :=
    ⟨fun v ↦ ⟨v.1, v.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.ext_iff.mp h)⟩
  have hmap : P.toActiveComplex.toPreAbstractSimplicialComplex.map f =
      P.vertexComplex.toPreAbstractSimplicialComplex := by
    refine _root_.PreAbstractSimplicialComplex.ext (Set.ext fun τ ↦ ?_)
    change (∃ σ ∈ P.toActiveComplex, σ.image f = τ) ↔ τ.image Subtype.val ∈ P
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      have heq : (σ.image f).image Subtype.val =
          σ.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        rw [Finset.image_image, Finset.map_eq_image]
        rfl
      rwa [heq]
    · intro hτ
      let σ : Finset P.ActiveVertex := τ.attach.map
        ⟨fun v ↦ ⟨v.1.1, v.1.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext_iff.mp h))⟩
      have hσ_map : σ.map ⟨Subtype.val, Subtype.val_injective⟩ = τ.image Subtype.val := by
        ext x
        simp only [σ, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and,
          Finset.mem_image]
        exact ⟨fun ⟨_, ⟨⟨v, hv⟩, rfl⟩, hax⟩ ↦ ⟨v, hv, hax⟩,
          fun ⟨v, hv, hvx⟩ ↦ ⟨⟨v.1, v.2⟩, ⟨⟨v, hv⟩, rfl⟩, hvx⟩⟩
      have hσ_img : σ.image f = τ := by
        ext ⟨x, hx⟩
        simp only [σ, f, Finset.mem_image, Finset.mem_map, Finset.mem_attach, true_and]
        refine ⟨fun ⟨_, ⟨⟨⟨_, _⟩, hv⟩, rfl⟩, hEq⟩ ↦ ?_,
          fun h ↦ ⟨⟨x, hx⟩, ⟨⟨⟨x, hx⟩, h⟩, rfl⟩, rfl⟩⟩
        cases hEq
        exact hv
      exact ⟨σ, mem_toActiveComplex_iff.mpr (hσ_map.symm ▸ hτ), hσ_img⟩
  let e0 := _root_.PreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    P.toActiveComplex.toPreAbstractSimplicialComplex f hmap rfl le_rfl
  let e1 : _root_.AbstractSimplicialComplex.Realization P.toActiveComplex ≃ₜ
      _root_.AbstractSimplicialComplex.Realization P.vertexComplex :=
    e0.trans ((Homeomorph.setCongr
      (s := {y : _root_.AbstractSimplicialComplex.Realization P.vertexComplex |
        y.1.support ∈ P.vertexComplex.toPreAbstractSimplicialComplex})
      (t := Set.univ)
      (Set.eq_univ_of_forall fun y ↦
        _root_.AbstractSimplicialComplex.support_mem P.vertexComplex y)).trans
      (Homeomorph.Set.univ (_root_.AbstractSimplicialComplex.Realization P.vertexComplex)))
  exact e1.trans (_root_.AbstractSimplicialComplex.subcomplexPolyhedronHomeomorph
    (_root_.PreAbstractSimplicialComplex.le_top P))

/-- Intrinsically stellar equivalent finite precomplexes have equal order-free reduced Betti
numbers over any division ring `𝔽` in every degree `q`. -/
theorem StellarEquivalentUpToRelabeling.orderFreeReducedBetti_eq {ι : Type u} [DecidableEq ι]
    {K L : _root_.PreAbstractSimplicialComplex ι} (h : StellarEquivalentUpToRelabeling K L)
    (hK : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    orderFreeReducedBetti K 𝔽 q = orderFreeReducedBetti L 𝔽 q := by
  have hL : L.faces.Finite := h.finite_faces_iff.mp hK
  have : Finite K.ActiveVertex := finite_activeVertex_of_finite_faces hK
  have : Finite L.ActiveVertex := finite_activeVertex_of_finite_faces hL
  obtain ⟨ePoly⟩ := h.nonempty_homeomorph
  let r : _root_.AbstractSimplicialComplex.Realization K.toActiveComplex ≃ₜ
      _root_.AbstractSimplicialComplex.Realization L.toActiveComplex :=
    (toActiveComplexPolyhedronHomeomorph K).trans
      (ePoly.trans (toActiveComplexPolyhedronHomeomorph L).symm)
  exact PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_homeomorph_realization r 𝔽 q

/-- Intrinsically stellar equivalent finite precomplexes have equal order-free total reduced Betti
numbers over any division ring `𝔽`. -/
theorem StellarEquivalentUpToRelabeling.orderFreeTotalReducedBetti_eq {ι : Type u} [DecidableEq ι]
    {K L : _root_.PreAbstractSimplicialComplex ι} (h : StellarEquivalentUpToRelabeling K L)
    (hK : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeTotalReducedBetti K 𝔽 = orderFreeTotalReducedBetti L 𝔽 := by
  have hbot : K = ⊥ ↔ L = ⊥ := not_iff_not.mp h.ne_bot_iff
  by_cases hKbot : K = ⊥
  · rw [hKbot, hbot.mp hKbot]
  · rw [orderFreeTotalReducedBetti_def, orderFreeTotalReducedBetti_def,
      reducedBettiMinusOne_of_ne_bot hKbot, reducedBettiMinusOne_of_ne_bot (mt hbot.mpr hKbot)]
    congr 1
    exact finsum_congr fun q ↦ StellarEquivalentUpToRelabeling.orderFreeReducedBetti_eq h hK 𝔽 q

/-- Stellar equivalent finite precomplexes have equal order-free reduced Betti numbers in every
degree `q`. -/
theorem StellarEquivalent.orderFreeReducedBetti_eq {ι : Type u} [DecidableEq ι]
    {K L : _root_.PreAbstractSimplicialComplex ι} (h : StellarEquivalent K L)
    (hK : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    orderFreeReducedBetti K 𝔽 q = orderFreeReducedBetti L 𝔽 q :=
  StellarEquivalentUpToRelabeling.orderFreeReducedBetti_eq h.stellarEquivalentUpToRelabeling hK 𝔽 q

/-- Stellar equivalent finite precomplexes have equal order-free total reduced Betti numbers. -/
theorem StellarEquivalent.orderFreeTotalReducedBetti_eq {ι : Type u} [DecidableEq ι]
    {K L : _root_.PreAbstractSimplicialComplex ι} (h : StellarEquivalent K L)
    (hK : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeTotalReducedBetti K 𝔽 = orderFreeTotalReducedBetti L 𝔽 :=
  StellarEquivalentUpToRelabeling.orderFreeTotalReducedBetti_eq
    h.stellarEquivalentUpToRelabeling hK 𝔽

/-- Forward stellar subdivision of a finite precomplex `K` at a face `σ ∈ K` with fresh vertex
`{v} ∉ K` preserves `orderFreeReducedBetti` in every degree `q`. -/
theorem orderFreeReducedBetti_stellarSubdivision {ι : Type u} [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι} {σ : Finset ι} {v : ι}
    (hK : K.faces.Finite) (hσ : σ ∈ K) (hv : ({v} : Finset ι) ∉ K)
    (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    orderFreeReducedBetti (stellarSubdivision K σ v) 𝔽 q = orderFreeReducedBetti K 𝔽 q :=
  (StellarEquivalent.orderFreeReducedBetti_eq (stellarEquivalent_stellarSubdivision hσ hv)
    hK 𝔽 q).symm

/-- Forward stellar subdivision of a finite precomplex `K` at a face `σ ∈ K` with fresh vertex
`{v} ∉ K` preserves `orderFreeTotalReducedBetti`. -/
theorem orderFreeTotalReducedBetti_stellarSubdivision {ι : Type u} [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι} {σ : Finset ι} {v : ι}
    (hK : K.faces.Finite) (hσ : σ ∈ K) (hv : ({v} : Finset ι) ∉ K)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeTotalReducedBetti (stellarSubdivision K σ v) 𝔽 = orderFreeTotalReducedBetti K 𝔽 :=
  (StellarEquivalent.orderFreeTotalReducedBetti_eq (stellarEquivalent_stellarSubdivision hσ hv)
    hK 𝔽).symm

/-- Forward stellar subdivision of a finite precomplex `K` over a linearly ordered vertex type
preserves `reducedBettiNumber` in every degree `q`. -/
theorem reducedBettiNumber_stellarSubdivision {ι : Type u} [LinearOrder ι] [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι} {σ : Finset ι} {v : ι}
    (hK : K.faces.Finite) (hσ : σ ∈ K) (hv : ({v} : Finset ι) ∉ K)
    (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    (stellarSubdivision K σ v).reducedBettiNumber 𝔽 q = K.reducedBettiNumber 𝔽 q := by
  rw [reducedBettiNumber_eq_orderFreeReducedBetti (finite_faces_stellarSubdivision hK) 𝔽 q,
    reducedBettiNumber_eq_orderFreeReducedBetti hK 𝔽 q,
    orderFreeReducedBetti_stellarSubdivision hK hσ hv 𝔽 q]

/-- Forward stellar subdivision of a finite precomplex `K` over a linearly ordered vertex type
preserves `totalReducedBetti`. -/
theorem totalReducedBetti_stellarSubdivision {ι : Type u} [LinearOrder ι] [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι} {σ : Finset ι} {v : ι}
    (hK : K.faces.Finite) (hσ : σ ∈ K) (hv : ({v} : Finset ι) ∉ K)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    (stellarSubdivision K σ v).totalReducedBetti 𝔽 = K.totalReducedBetti 𝔽 := by
  rw [totalReducedBetti_eq_orderFreeTotalReducedBetti (finite_faces_stellarSubdivision hK) 𝔽,
    totalReducedBetti_eq_orderFreeTotalReducedBetti hK 𝔽,
    orderFreeTotalReducedBetti_stellarSubdivision hK hσ hv 𝔽]

/-- Intrinsically stellar equivalent finite precomplexes over a linearly ordered vertex type have
equal `reducedBettiNumber` in every degree `q`. -/
theorem StellarEquivalentUpToRelabeling.reducedBettiNumber_eq {ι : Type u}
    [LinearOrder ι] [DecidableEq ι] {K L : _root_.PreAbstractSimplicialComplex ι}
    (h : StellarEquivalentUpToRelabeling K L)
    (hK : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    K.reducedBettiNumber 𝔽 q = L.reducedBettiNumber 𝔽 q := by
  rw [reducedBettiNumber_eq_orderFreeReducedBetti hK 𝔽 q,
    reducedBettiNumber_eq_orderFreeReducedBetti (h.finite_faces_iff.mp hK) 𝔽 q,
    StellarEquivalentUpToRelabeling.orderFreeReducedBetti_eq h hK 𝔽 q]

/-- Intrinsically stellar equivalent finite precomplexes over a linearly ordered vertex type have
equal `totalReducedBetti`. -/
theorem StellarEquivalentUpToRelabeling.totalReducedBetti_eq {ι : Type u}
    [LinearOrder ι] [DecidableEq ι] {K L : _root_.PreAbstractSimplicialComplex ι}
    (h : StellarEquivalentUpToRelabeling K L)
    (hK : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] :
    K.totalReducedBetti 𝔽 = L.totalReducedBetti 𝔽 := by
  rw [totalReducedBetti_eq_orderFreeTotalReducedBetti hK 𝔽,
    totalReducedBetti_eq_orderFreeTotalReducedBetti (h.finite_faces_iff.mp hK) 𝔽,
    StellarEquivalentUpToRelabeling.orderFreeTotalReducedBetti_eq h hK 𝔽]

/-- Stellar equivalent finite precomplexes over a linearly ordered vertex type have equal
`reducedBettiNumber` in every degree `q`. -/
theorem StellarEquivalent.reducedBettiNumber_eq {ι : Type u} [LinearOrder ι] [DecidableEq ι]
    {K L : _root_.PreAbstractSimplicialComplex ι} (h : StellarEquivalent K L)
    (hK : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    K.reducedBettiNumber 𝔽 q = L.reducedBettiNumber 𝔽 q :=
  StellarEquivalentUpToRelabeling.reducedBettiNumber_eq h.stellarEquivalentUpToRelabeling hK 𝔽 q

/-- Stellar equivalent finite precomplexes over a linearly ordered vertex type have equal
`totalReducedBetti`. -/
theorem StellarEquivalent.totalReducedBetti_eq {ι : Type u} [LinearOrder ι] [DecidableEq ι]
    {K L : _root_.PreAbstractSimplicialComplex ι} (h : StellarEquivalent K L)
    (hK : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] :
    K.totalReducedBetti 𝔽 = L.totalReducedBetti 𝔽 :=
  StellarEquivalentUpToRelabeling.totalReducedBetti_eq h.stellarEquivalentUpToRelabeling hK 𝔽

/-- Biased derived subdivision of any finite pair `Γ ≤ Δ` preserves `orderFreeReducedBetti` in
every degree `q`. -/
theorem orderFreeReducedBetti_biasedDerivedSubdivision {ι : Type u}
    {Γ Δ : _root_.PreAbstractSimplicialComplex ι} (h : Γ ≤ Δ) (hΔ : Δ.faces.Finite)
    (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    orderFreeReducedBetti (biasedDerivedSubdivision Γ Δ) 𝔽 q = orderFreeReducedBetti Δ 𝔽 q := by
  classical
  have hse := stellarEquivalent_biasedDerivedSubdivision h hΔ
  have hmap : (Δ.map (Sum.inl : ι → ι ⊕ Finset ι)).faces.Finite :=
    (finite_faces_map_iff_of_injective Sum.inl Sum.inl_injective).mpr hΔ
  rw [← StellarEquivalent.orderFreeReducedBetti_eq hse hmap 𝔽 q,
    orderFreeReducedBetti_map Δ Sum.inl_injective 𝔽 q]

/-- Biased derived subdivision of any finite pair `Γ ≤ Δ` preserves `orderFreeTotalReducedBetti`. -/
theorem orderFreeTotalReducedBetti_biasedDerivedSubdivision {ι : Type u}
    {Γ Δ : _root_.PreAbstractSimplicialComplex ι} (h : Γ ≤ Δ) (hΔ : Δ.faces.Finite)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeTotalReducedBetti (biasedDerivedSubdivision Γ Δ) 𝔽 =
      orderFreeTotalReducedBetti Δ 𝔽 := by
  classical
  have hse := stellarEquivalent_biasedDerivedSubdivision h hΔ
  have hmap : (Δ.map (Sum.inl : ι → ι ⊕ Finset ι)).faces.Finite :=
    (finite_faces_map_iff_of_injective Sum.inl Sum.inl_injective).mpr hΔ
  rw [← StellarEquivalent.orderFreeTotalReducedBetti_eq hse hmap 𝔽,
    orderFreeTotalReducedBetti_map Δ Sum.inl_injective 𝔽]

private def barycentricInr {ι : Type u} (K : _root_.PreAbstractSimplicialComplex ι) :
    TauCeti.SetLike.Face K ↪ ι ⊕ Finset ι :=
  ⟨fun σ ↦ Sum.inr σ.1, fun _ _ h ↦ Subtype.ext (Sum.inr.inj h)⟩

/-- Barycentric subdivision of any finite precomplex `K` preserves `orderFreeReducedBetti` in every
degree `q`. -/
theorem orderFreeReducedBetti_barycentricSubdivision {ι : Type u}
    {K : _root_.PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) 𝔽 q =
      orderFreeReducedBetti K 𝔽 q := by
  classical
  rw [← orderFreeReducedBetti_toPreAbstractSimplicialComplex,
    ← orderFreeReducedBetti_map _ (barycentricInr K).injective 𝔽 q,
    show ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex.map (barycentricInr K)) =
      biasedDerivedSubdivision ⊥ K from
        map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot K,
    orderFreeReducedBetti_biasedDerivedSubdivision bot_le hK 𝔽 q]

/-- Barycentric subdivision of any finite precomplex `K` preserves `orderFreeTotalReducedBetti`. -/
theorem orderFreeTotalReducedBetti_barycentricSubdivision {ι : Type u}
    {K : _root_.PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeTotalReducedBetti (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex 𝔽 =
      orderFreeTotalReducedBetti K 𝔽 := by
  classical
  rw [← orderFreeTotalReducedBetti_map _ (barycentricInr K).injective 𝔽,
    show ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex.map (barycentricInr K)) =
      biasedDerivedSubdivision ⊥ K from
        map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot K,
    orderFreeTotalReducedBetti_biasedDerivedSubdivision bot_le hK 𝔽]

private lemma finite_faces_barycentricSubdivision_of_finite {ι : Type u}
    {K : _root_.PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.faces.Finite := by
  have : Finite (TauCeti.SetLike.Face K) := hK.to_subtype
  exact Set.toFinite _

/-- Barycentric subdivision of a finite precomplex `K` preserves `reducedBettiNumber` under any
linear orders on `ι` and `TauCeti.SetLike.Face K`. -/
theorem reducedBettiNumber_barycentricSubdivision {ι : Type u} [LinearOrder ι]
    {K : _root_.PreAbstractSimplicialComplex ι} [LinearOrder (TauCeti.SetLike.Face K)]
    (hK : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] (q : ℕ) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.reducedBettiNumber 𝔽 q =
      K.reducedBettiNumber 𝔽 q := by
  rw [reducedBettiNumber_eq_orderFreeReducedBetti
      (finite_faces_barycentricSubdivision_of_finite hK) 𝔽 q,
    orderFreeReducedBetti_toPreAbstractSimplicialComplex,
    orderFreeReducedBetti_barycentricSubdivision hK 𝔽 q,
    reducedBettiNumber_eq_orderFreeReducedBetti hK 𝔽 q]

/-- Barycentric subdivision of a finite precomplex `K` preserves `totalReducedBetti` under any
linear orders on `ι` and `TauCeti.SetLike.Face K`. -/
theorem totalReducedBetti_barycentricSubdivision {ι : Type u} [LinearOrder ι]
    {K : _root_.PreAbstractSimplicialComplex ι} [LinearOrder (TauCeti.SetLike.Face K)]
    (hK : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.totalReducedBetti 𝔽 =
      K.totalReducedBetti 𝔽 := by
  rw [totalReducedBetti_eq_orderFreeTotalReducedBetti
      (finite_faces_barycentricSubdivision_of_finite hK) 𝔽,
    orderFreeTotalReducedBetti_barycentricSubdivision hK 𝔽,
    totalReducedBetti_eq_orderFreeTotalReducedBetti hK 𝔽]

/-- **Combinatorial-sphere reflection under barycentric subdivision**: if `K` has finitely many
faces and its barycentric subdivision is a combinatorial `k`-sphere, then `K` is a combinatorial
`k`-sphere. -/
theorem isCombinatorialSphere_of_barycentricSubdivision {ι : Type u} [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι} {k : ℕ} (hK : K.faces.Finite)
    (hsph : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.IsCombinatorialSphere k) :
    K.IsCombinatorialSphere k := by
  have hbiased : (biasedDerivedSubdivision ⊥ K).IsCombinatorialSphere k := by
    rw [← map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot K]
    exact hsph.map (barycentricInr K) (barycentricInr K).injective
  have hse := (stellarEquivalent_biasedDerivedSubdivision
    (bot_le : ⊥ ≤ K) hK).stellarEquivalentUpToRelabeling
  exact (IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling hse hbiased).of_map
    Sum.inl_injective

/-- For any finite precomplex `K`, `barycentricSubdivision K` is a combinatorial `k`-sphere if and
only if `K` is a combinatorial `k`-sphere. -/
theorem isCombinatorialSphere_barycentricSubdivision_iff {ι : Type u} [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι} {k : ℕ} (hK : K.faces.Finite) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.IsCombinatorialSphere k ↔
      K.IsCombinatorialSphere k := by
  refine ⟨isCombinatorialSphere_of_barycentricSubdivision hK, fun hKsph ↦ ?_⟩
  have hse := (stellarEquivalent_biasedDerivedSubdivision
    (bot_le : ⊥ ≤ K) hK).symm.stellarEquivalentUpToRelabeling
  have hbiased : (biasedDerivedSubdivision ⊥ K).IsCombinatorialSphere k :=
    IsCombinatorialSphere.of_stellarEquivalentUpToRelabeling hse
      (hKsph.map Sum.inl Sum.inl_injective)
  rw [← map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot K] at hbiased
  exact hbiased.of_map (barycentricInr K).injective

private theorem barycentricSubdivision_simplexBoundary_fin_three_witness :
    let K : _root_.PreAbstractSimplicialComplex (Fin 3) := simplexBoundary Finset.univ
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.IsCombinatorialSphere 1 ∧
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) (ZMod 2) 1 = 1 ∧
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) (ZMod 2) 0 = 0 := by
  intro K
  have hK_sph : K.IsCombinatorialSphere 1 :=
    isCombinatorialSphere_simplexBoundary (by decide)
  have hK_fin : K.faces.Finite := finite_faces_simplexBoundary Finset.univ
  let L : _root_.AbstractSimplicialComplex (Fin 3) :=
    _root_.AbstractSimplicialComplex.standardSuccSimplexBoundary 1
  have hLK : L.toPreAbstractSimplicialComplex = K := by
    refine SetLike.ext fun σ ↦ ?_
    change σ ∈ _root_.AbstractSimplicialComplex.standardSuccSimplexBoundary 1 ↔
      σ ∈ simplexBoundary (Finset.univ : Finset (Fin 3))
    rw [_root_.AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff, mem_simplexBoundary]
  refine ⟨(isCombinatorialSphere_barycentricSubdivision_iff hK_fin).mpr hK_sph, ?_, ?_⟩
  · rw [orderFreeReducedBetti_barycentricSubdivision hK_fin (ZMod 2) 1, ← hLK,
      orderFreeReducedBetti_toPreAbstractSimplicialComplex]
    exact
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_standardSuccSimplexBoundary_one_one
        (ZMod 2)
  · rw [orderFreeReducedBetti_barycentricSubdivision hK_fin (ZMod 2) 0, ← hLK,
      orderFreeReducedBetti_toPreAbstractSimplicialComplex]
    exact
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_standardSuccSimplexBoundary_one_zero
        (ZMod 2)

example :
    let K : _root_.PreAbstractSimplicialComplex (Fin 3) := simplexBoundary Finset.univ
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.IsCombinatorialSphere 1 ∧
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) (ZMod 2) 1 = 1 ∧
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K) (ZMod 2) 0 = 0 :=
  barycentricSubdivision_simplexBoundary_fin_three_witness

end SubdivisionBettiAndSphere

end PaperLib.PreAbstractSimplicialComplex

end
