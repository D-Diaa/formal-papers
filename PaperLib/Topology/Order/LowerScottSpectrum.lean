/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Domain.Algebraic
public import PaperLib.Order.Frame.Point
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.Order.Lattice.PrimeLattice.Basic

/-!
# Spatial Frames, Scott Sobriety Permanence, and Countable Open-Set Frames

This module characterizes spatial complete lattices (`Order.IsSpatial`) via order isomorphisms to
open-set lattices `TopologicalSpace.Opens X`, proves closure of `Order.IsSpatial` under order
isomorphisms, binary products, and indexed products, characterizes
`QuasiSober (Topology.WithScott P)` via unique generic points for nonempty irreducible closed
sets, establishes the criterion deducing Scott sobriety of a complete lattice from joint continuity
of binary join, proves universe-polymorphic permanence of Scott sobriety under Scott-continuous
retracts and order isomorphisms (plus compactly generated complete lattices), and shows that for
every countable topological space `X₀`, `TopologicalSpace.Opens (ULift.{u, v} X₀)` is a spatial
frame of cardinality at most `Cardinal.continuum` order-isomorphic to `TopologicalSpace.Opens X₀`
and preserving Scott sobriety.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.Order.IsSpatial.of_orderIso`, `PaperLib.Order.isSpatial_iff_exists_orderIso_opens`,
  `PaperLib.Order.IsSpatial.instProd`, `PaperLib.Order.IsSpatial.instPi`: open-set lattice
  characterization and permanence of `Order.IsSpatial` under order isomorphisms, binary products,
  and indexed products.
- `PaperLib.Topology.WithScott.quasiSober_iff_existsUnique_closure_singleton`: equivalence of
  `QuasiSober (Topology.WithScott P)` with unique generic points on partial orders.
- `PaperLib.Topology.IsScott.quasiSober_of_continuous_sup`,
  `PaperLib.Topology.IsScott.quasiSober_of_scott_prod_eq`,
  `PaperLib.Topology.WithScott.quasiSober_of_isScottRetract`,
  `PaperLib.Topology.WithScott.quasiSober_of_orderIso`,
  `PaperLib.Topology.WithScott.quasiSober_of_isCompactlyGenerated`: Scott sobriety from jointly
  continuous binary join and binary Scott-product topology equality, universe-polymorphic permanence
  under Scott-continuous retracts and order isomorphisms, and Scott sobriety of algebraic complete
  lattices.
- `PaperLib.TopologicalSpace.Opens.orderIsoOfHomeomorph`,
  `PaperLib.TopologicalSpace.Opens.cardinalMk_le_continuum`,
  `PaperLib.TopologicalSpace.Opens.ulift_isSpatial_and_cardinalMk_le_continuum`,
  `PaperLib.Topology.WithScott.quasiSober_opens_ulift_iff`: homeomorphism-induced order
  isomorphisms on open-set frames, the continuum cardinality bound for countable spaces, and
  universe-polymorphic lifting of countable open-set frames preserving spatiality, the continuum
  bound, and Scott sobriety.

## References

- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980,
  `doi:10.1007/978-3-642-67678-9`, `ISBN 3-540-10111-X`.
- J. Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*, New Mathematical Monographs,
  Cambridge University Press, 2013, `doi:10.1017/cbo9781139524438`.
- S. Vickers, *Topology via Logic*, Cambridge University Press, 1989, `ISBN 0-521-57651-2`.
-/

open Set TopologicalSpace Topology
open _root_.Order

namespace PaperLib

universe u v

namespace Order

open PaperLib.Order
  (HasEnoughInfPrimes hasEnoughInfPrimes_iff_no_max isSpatial_iff_hasEnoughInfPrimes)

/-- Spatiality (`Order.IsSpatial`) is preserved under order isomorphisms of complete lattices. -/
public theorem IsSpatial.of_orderIso {K L : Type*} [CompleteLattice K] [CompleteLattice L]
    [_root_.Order.IsSpatial K] (e : K ≃o L) : _root_.Order.IsSpatial L := by
  have : HasEnoughInfPrimes K := isSpatial_iff_hasEnoughInfPrimes.mp inferInstance
  have : HasEnoughInfPrimes L := HasEnoughInfPrimes.of_orderIso e
  exact isSpatial_iff_hasEnoughInfPrimes.mpr inferInstance

/-- A complete lattice `K : Type u` is spatial (`Order.IsSpatial K`) if and only if it is
order-isomorphic to `TopologicalSpace.Opens X` for some topological space `X : Type u`. -/
public theorem isSpatial_iff_exists_orderIso_opens (K : Type u) [CompleteLattice K] :
    _root_.Order.IsSpatial K ↔
      ∃ (X : Type u) (_ : TopologicalSpace X), Nonempty (K ≃o Opens X) := by
  constructor
  · intro _
    exact ⟨Locale.PT K, inferInstance, ⟨Locale.spatialOpenOrderIso K⟩⟩
  · rintro ⟨X, tX, ⟨e⟩⟩
    exact IsSpatial.of_orderIso e.symm

/-- Binary products of spatial complete lattices are spatial. -/
public instance IsSpatial.instProd {K L : Type*} [CompleteLattice K] [CompleteLattice L]
    [_root_.Order.IsSpatial K] [_root_.Order.IsSpatial L] : _root_.Order.IsSpatial (K × L) := by
  have hK : HasEnoughInfPrimes K := isSpatial_iff_hasEnoughInfPrimes.mp inferInstance
  have hL : HasEnoughInfPrimes L := isSpatial_iff_hasEnoughInfPrimes.mp inferInstance
  refine isSpatial_iff_hasEnoughInfPrimes.mpr (hasEnoughInfPrimes_iff_no_max.mpr ?_)
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hnot
  rw [Prod.le_def, not_and_or] at hnot
  rcases hnot with h1 | h2
  · obtain ⟨q, hq, hb₁q, ha₁q⟩ := (hasEnoughInfPrimes_iff_no_max.mp hK) h1
    refine ⟨(q, ⊤), ?_, ⟨hb₁q, le_top⟩, fun h ↦ ha₁q h.1⟩
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hinf
    rcases hq hinf.1 with hx | hx
    · exact Or.inl ⟨hx, le_top⟩
    · exact Or.inr ⟨hx, le_top⟩
  · obtain ⟨q, hq, hb₂q, ha₂q⟩ := (hasEnoughInfPrimes_iff_no_max.mp hL) h2
    refine ⟨(⊤, q), ?_, ⟨le_top, hb₂q⟩, fun h ↦ ha₂q h.2⟩
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hinf
    rcases hq hinf.2 with hy | hy
    · exact Or.inl ⟨le_top, hy⟩
    · exact Or.inr ⟨le_top, hy⟩

/-- Arbitrary indexed products of spatial complete lattices are spatial. -/
public instance IsSpatial.instPi {ι : Type*} {K : ι → Type*} [∀ i, CompleteLattice (K i)]
    [∀ i, _root_.Order.IsSpatial (K i)] : _root_.Order.IsSpatial (∀ i, K i) := by
  have : ∀ i, HasEnoughInfPrimes (K i) :=
    fun i ↦ isSpatial_iff_hasEnoughInfPrimes.mp inferInstance
  exact isSpatial_iff_hasEnoughInfPrimes.mpr inferInstance

end Order

namespace Topology

namespace WithScott

/-- On any partial order `P`, `QuasiSober (Topology.WithScott P)` holds if and only if every
nonempty irreducible closed subset of `Topology.WithScott P` is the closure of a unique point. -/
public theorem quasiSober_iff_existsUnique_closure_singleton (P : Type*) [PartialOrder P] :
    QuasiSober (_root_.Topology.WithScott P) ↔
      ∀ ⦃A : Set (_root_.Topology.WithScott P)⦄, IsIrreducible A → IsClosed A →
        ∃! q : _root_.Topology.WithScott P, A = closure {q} := by
  constructor
  · intro hQS A hAirr hAcl
    obtain ⟨q, hq⟩ := hQS.sober hAirr hAcl
    refine ⟨q, hq.symm, fun q' hq' ↦ ?_⟩
    have hclq : closure ({q} : Set (_root_.Topology.WithScott P)) = A := hq
    have heq :
        closure ({q'} : Set (_root_.Topology.WithScott P)) =
          closure ({q} : Set (_root_.Topology.WithScott P)) :=
      hq'.symm.trans hclq.symm
    rw [_root_.Topology.IsScott.closure_singleton,
      _root_.Topology.IsScott.closure_singleton] at heq
    have h1 : q' ≤ q := by
      have hm : q' ∈ Set.Iic q' := le_rfl
      rwa [heq] at hm
    have h2 : q ≤ q' := by
      have hm : q ∈ Set.Iic q := le_rfl
      rwa [← heq] at hm
    exact le_antisymm h1 h2
  · intro huniq
    refine ⟨fun {A} hAirr hAcl ↦ ?_⟩
    obtain ⟨q, hq, _⟩ := huniq hAirr hAcl
    exact ⟨q, hq.symm⟩

end WithScott

namespace IsScott

/-- If binary join is jointly continuous in the product of the Scott topology with itself, then the
Scott space `Topology.WithScott L` is quasi-sober. -/
public theorem quasiSober_of_continuous_sup {L : Type*} [CompleteLattice L]
    (hsup : Continuous (fun p : _root_.Topology.WithScott L × _root_.Topology.WithScott L ↦
      _root_.Topology.WithScott.toScott
        (_root_.Topology.WithScott.ofScott p.1 ⊔ _root_.Topology.WithScott.ofScott p.2))) :
    QuasiSober (_root_.Topology.WithScott L) := by
  refine ⟨fun {A} hAirr hAcl ↦ ?_⟩
  have hA_dir : DirectedOn (· ≤ ·) A := by
    intro x hxA y hyA
    have hxyA : _root_.Topology.WithScott.toScott
        (_root_.Topology.WithScott.ofScott x ⊔ _root_.Topology.WithScott.ofScott y) ∈ A := by
      by_contra hnot
      have hopen : IsOpen ((fun p :
          _root_.Topology.WithScott L × _root_.Topology.WithScott L ↦
          _root_.Topology.WithScott.toScott
            (_root_.Topology.WithScott.ofScott p.1 ⊔ _root_.Topology.WithScott.ofScott p.2)) ⁻¹'
          Aᶜ) :=
        hAcl.isOpen_compl.preimage hsup
      obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
        isOpen_prod_iff.mp hopen x y hnot
      obtain ⟨z, hz⟩ := hAirr.isPreirreducible U V hU hV ⟨x, hxA, hxU⟩ ⟨y, hyA, hyV⟩
      have hzz : _root_.Topology.WithScott.toScott
          (_root_.Topology.WithScott.ofScott z ⊔ _root_.Topology.WithScott.ofScott z) = z := by
        simp
      have hmem : _root_.Topology.WithScott.toScott
          (_root_.Topology.WithScott.ofScott z ⊔ _root_.Topology.WithScott.ofScott z) ∉ A :=
        hUV (Set.mk_mem_prod hz.2.1 hz.2.2)
      rw [hzz] at hmem
      exact hmem hz.1
    exact ⟨_root_.Topology.WithScott.toScott
      (_root_.Topology.WithScott.ofScott x ⊔ _root_.Topology.WithScott.ofScott y), hxyA,
      (le_sup_left :
        _root_.Topology.WithScott.ofScott x ≤
          _root_.Topology.WithScott.ofScott x ⊔ _root_.Topology.WithScott.ofScott y),
      (le_sup_right :
        _root_.Topology.WithScott.ofScott y ≤
          _root_.Topology.WithScott.ofScott x ⊔ _root_.Topology.WithScott.ofScott y)⟩
  let A₀ : Set L := _root_.Topology.WithScott.ofScott '' A
  have hLUB : IsLUB A (_root_.Topology.WithScott.toScott (sSup A₀)) :=
    ⟨fun a haA ↦ le_sSup (Set.mem_image_of_mem _root_.Topology.WithScott.ofScott haA),
     fun b hb ↦ (sSup_le fun y hy ↦ by
       obtain ⟨a, haA, rfl⟩ := hy
       exact hb haA : sSup A₀ ≤ _root_.Topology.WithScott.ofScott b)⟩
  have hsupA : _root_.Topology.WithScott.toScott (sSup A₀) ∈ A :=
    (_root_.Topology.IsScott.dirSupClosed_of_isClosed hAcl)
      (subset_refl A) hAirr.nonempty hA_dir hLUB
  refine ⟨_root_.Topology.WithScott.toScott (sSup A₀),
    le_antisymm (hAcl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hsupA)) ?_⟩
  rw [_root_.Topology.IsScott.closure_singleton]
  intro a haA
  change _root_.Topology.WithScott.ofScott a ≤ sSup A₀
  exact le_sSup ⟨a, haA, rfl⟩

/-- If the Scott topology on `L × L` agrees with the product of the Scott topologies on `L`,
then `Topology.WithScott L` is quasi-sober. -/
public theorem quasiSober_of_scott_prod_eq {L : Type*} [CompleteLattice L]
    (hprod : scott (L × L) univ =
      @instTopologicalSpaceProd L L (scott L univ) (scott L univ)) :
    QuasiSober (_root_.Topology.WithScott L) := by
  refine quasiSober_of_continuous_sup ?_
  have hsc : ScottContinuous (fun p : L × L ↦ p.1 ⊔ p.2) := by
    intro D _ _ u hu
    refine ⟨fun x hx ↦ ?_, fun b hb ↦ ?_⟩
    · rcases hx with ⟨p, hpD, rfl⟩
      exact sup_le_sup (hu.1 hpD).1 (hu.1 hpD).2
    · have hub : (b, b) ∈ upperBounds D := fun p hpD ↦
        ⟨le_trans le_sup_left (hb ⟨p, hpD, rfl⟩), le_trans le_sup_right (hb ⟨p, hpD, rfl⟩)⟩
      have hule := hu.2 hub
      exact sup_le hule.1 hule.2
  let tProd : TopologicalSpace (L × L) := scott (L × L) univ
  let tCod : TopologicalSpace L := scott L univ
  have : _root_.Topology.IsScott (L × L) univ := ⟨rfl⟩
  have : _root_.Topology.IsScott L univ := ⟨rfl⟩
  have hcont : Continuous (fun p : L × L ↦ p.1 ⊔ p.2) :=
    (_root_.Topology.IsScott.scottContinuousOn_iff_continuous (fun _ _ _ ↦ trivial)).mp
      (scottContinuousOn_univ.mpr hsc)
  rw [continuous_def] at hcont ⊢
  intro U hU
  have hopen := hcont U hU
  change tProd.IsOpen ((fun p : L × L ↦ p.1 ⊔ p.2) ⁻¹' U) at hopen
  change (@instTopologicalSpaceProd L L (scott L univ) (scott L univ)).IsOpen
    ((fun p : L × L ↦ p.1 ⊔ p.2) ⁻¹' U)
  rwa [← hprod]

end IsScott

namespace WithScott

/-- If `Q` is a Scott-continuous retract of `P` (across arbitrary universes) and
`Topology.WithScott P` is quasi-sober, then `Topology.WithScott Q` is quasi-sober. -/
public theorem quasiSober_of_isScottRetract {Q : Type*} {P : Type*}
    [PartialOrder Q] [PartialOrder P]
    (hret : _root_.Order.IsScottRetract Q P) (hP : QuasiSober (_root_.Topology.WithScott P)) :
    QuasiSober (_root_.Topology.WithScott Q) := by
  obtain ⟨f, g, hfg⟩ :=
    _root_.Topology.IsScott.isScottRetract_iff_exists_continuousMap_withScott.mp hret
  refine ⟨fun {A} hAirr hAcl ↦ ?_⟩
  have hgA_irr : IsIrreducible (g '' A) := hAirr.image g g.continuous.continuousOn
  have hcl_irr : IsIrreducible (closure (g '' A)) := hgA_irr.closure
  obtain ⟨p, hp⟩ := hP.sober hcl_irr isClosed_closure
  refine ⟨f p, le_antisymm ?_ ?_⟩
  · refine hAcl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ?_)
    have hpre : IsClosed (f ⁻¹' A) := hAcl.preimage f.continuous
    have hsub : g '' A ⊆ f ⁻¹' A := by
      rintro _ ⟨a, haA, rfl⟩
      have hfa :
          f (g a) = a :=
        congrArg
          (fun k : C(_root_.Topology.WithScott Q, _root_.Topology.WithScott Q) ↦ k a) hfg
      simpa only [Set.mem_preimage, hfa] using haA
    have hp_mem : p ∈ f ⁻¹' A :=
      (hpre.closure_subset_iff.mpr hsub) (hp ▸ subset_closure (Set.mem_singleton p))
    exact hp_mem
  · intro a haA
    have hga : g a ∈ closure ({p} : Set (_root_.Topology.WithScott P)) :=
      hp ▸ subset_closure (Set.mem_image_of_mem g haA)
    have hfga : f (g a) ∈ closure ({f p} : Set (_root_.Topology.WithScott Q)) := by
      have himg :=
        image_closure_subset_closure_image f.continuous
          (s := ({p} : Set (_root_.Topology.WithScott P)))
      simpa only [Set.image_singleton] using himg (Set.mem_image_of_mem f hga)
    have hfa :
        f (g a) = a :=
      congrArg
        (fun k : C(_root_.Topology.WithScott Q, _root_.Topology.WithScott Q) ↦ k a) hfg
    rwa [hfa] at hfga

/-- Order-isomorphic partial orders (across arbitrary universes) transfer Scott quasi-sobriety. -/
public theorem quasiSober_of_orderIso {P : Type*} {Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (hP : QuasiSober (_root_.Topology.WithScott P)) :
    QuasiSober (_root_.Topology.WithScott Q) := by
  refine quasiSober_of_isScottRetract ⟨e, e.symm, ?_, ?_, funext e.apply_symm_apply⟩ hP
  · intro D _ _ u hu
    exact e.isLUB_image'.mpr hu
  · intro D _ _ u hu
    exact e.symm.isLUB_image'.mpr hu

/-- Every algebraic (compactly generated) complete lattice has a sober Scott space. -/
public theorem quasiSober_of_isCompactlyGenerated {L : Type*} [CompleteLattice L]
    [IsCompactlyGenerated L] : QuasiSober (_root_.Topology.WithScott L) := by
  have : IsAlgebraicPreorder L := isAlgebraicPreorder_of_isCompactlyGenerated
  have : IsContinuousPreorder L := IsAlgebraicPreorder.isContinuousPreorder
  let e : L ≃o _root_.Topology.WithScott L :=
    { toEquiv := _root_.Topology.WithScott.toScott
      map_rel_iff' := Iff.rfl }
  have : IsDirectedComplete (_root_.Topology.WithScott L) := IsDirectedComplete.of_orderIso e
  have h_alg : IsAlgebraicPreorder (_root_.Topology.WithScott L) :=
    IsAlgebraicPreorder.of_orderIso e
  have : IsContinuousPreorder (_root_.Topology.WithScott L) := h_alg.isContinuousPreorder
  exact _root_.Topology.IsScott.quasiSober (_root_.Topology.WithScott L)

end WithScott

end Topology

namespace TopologicalSpace

namespace Opens

/-- A homeomorphism `h : X ≃ₜ Y` induces an order isomorphism `Opens X ≃o Opens Y` on the
open-set frames. -/
@[expose] public def orderIsoOfHomeomorph {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) : Opens X ≃o Opens Y where
  toFun U := ⟨h.symm ⁻¹' U.1, U.2.preimage h.symm.continuous⟩
  invFun V := ⟨h ⁻¹' V.1, V.2.preimage h.continuous⟩
  left_inv U := by
    ext x
    simp
  right_inv V := by
    ext y
    simp
  map_rel_iff' {U₁ U₂} := by
    constructor
    · intro hle x hx
      have hx' : h.symm (h x) ∈ U₂ := hle (by simpa using hx)
      simpa using hx'
    · intro hle y hy
      exact hle hy

/-- Forward evaluation formula for `PaperLib.TopologicalSpace.Opens.orderIsoOfHomeomorph`. -/
@[simp]
public lemma orderIsoOfHomeomorph_apply {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (U : Opens X) :
    orderIsoOfHomeomorph h U = ⟨h.symm ⁻¹' U.1, U.2.preimage h.symm.continuous⟩ :=
  rfl

/-- Inverse evaluation formula for `PaperLib.TopologicalSpace.Opens.orderIsoOfHomeomorph`. -/
@[simp]
public lemma orderIsoOfHomeomorph_symm_apply {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (V : Opens Y) :
    (orderIsoOfHomeomorph h).symm V = ⟨h ⁻¹' V.1, V.2.preimage h.continuous⟩ :=
  rfl

/-- For any countable topological space `X : Type u`, the open-set frame `Opens X` has cardinality
at most `Cardinal.continuum.{u}`. -/
public theorem cardinalMk_le_continuum (X : Type u) [TopologicalSpace X] [Countable X] :
    Cardinal.mk (Opens X) ≤ Cardinal.continuum.{u} := by
  have hinj : Function.Injective (SetLike.coe : Opens X → Set X) := SetLike.coe_injective
  calc
    Cardinal.mk (Opens X) ≤ Cardinal.mk (Set X) := Cardinal.mk_le_of_injective hinj
    _ = (2 : Cardinal.{u}) ^ Cardinal.mk X := Cardinal.mk_set
    _ ≤ (2 : Cardinal.{u}) ^ Cardinal.aleph0 :=
      Cardinal.power_le_power_left (by norm_num) Cardinal.mk_le_aleph0
    _ = Cardinal.continuum.{u} := Cardinal.two_power_aleph0

/-- For any countable topological space `X₀ : Type v`, lifting to `ULift.{u, v} X₀` produces a
spatial frame `Opens (ULift.{u, v} X₀)` of cardinality at most `Cardinal.continuum.{max u v}` that
is order-isomorphic to `Opens X₀`. -/
public theorem ulift_isSpatial_and_cardinalMk_le_continuum (X₀ : Type v)
    [TopologicalSpace X₀] [Countable X₀] :
    _root_.Order.IsSpatial (Opens (ULift.{u, v} X₀)) ∧
      Cardinal.mk (Opens (ULift.{u, v} X₀)) ≤ Cardinal.continuum.{max u v} ∧
      Nonempty (Opens (ULift.{u, v} X₀) ≃o Opens X₀) := by
  have hXcount : Countable (ULift.{u, v} X₀) := Equiv.ulift.injective.countable
  refine ⟨inferInstance, cardinalMk_le_continuum (ULift.{u, v} X₀), ?_⟩
  exact ⟨orderIsoOfHomeomorph Homeomorph.ulift⟩

end Opens

end TopologicalSpace

namespace Topology.WithScott

/-- Lifting a topological space `X₀ : Type v` along `ULift.{u, v}` preserves and reflects
quasi-sobriety of the Scott space of `TopologicalSpace.Opens`. -/
public theorem quasiSober_opens_ulift_iff (X₀ : Type v) [TopologicalSpace X₀] :
    QuasiSober (_root_.Topology.WithScott (Opens (ULift.{u, v} X₀))) ↔
      QuasiSober (_root_.Topology.WithScott (Opens X₀)) :=
  ⟨fun h ↦ quasiSober_of_orderIso
      (PaperLib.TopologicalSpace.Opens.orderIsoOfHomeomorph Homeomorph.ulift) h,
   fun h ↦ quasiSober_of_orderIso
      (PaperLib.TopologicalSpace.Opens.orderIsoOfHomeomorph Homeomorph.ulift).symm h⟩

end Topology.WithScott

section Witness

-- Non-vacuity witness on the countable discrete space `ℕ`: `Opens (ULift.{u} ℕ)` is spatial,
-- has cardinality at most `Cardinal.continuum.{u}`, and is order-isomorphic to `Opens ℕ`.
example :
    _root_.Order.IsSpatial (Opens (ULift.{u} ℕ)) ∧
      Cardinal.mk (Opens (ULift.{u} ℕ)) ≤ Cardinal.continuum.{u} ∧
      Nonempty (Opens (ULift.{u} ℕ) ≃o Opens ℕ) :=
  PaperLib.TopologicalSpace.Opens.ulift_isSpatial_and_cardinalMk_le_continuum.{u, 0} ℕ

end Witness

end PaperLib
