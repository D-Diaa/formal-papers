module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Inverse-Limit Characterization of Profinite Groups

This module characterizes profinite topological groups as cofiltered (equivalently, small)
inverse limits of finite discrete groups in `ProfiniteGrp` (Ribes–Zalesskii, *Profinite Groups*,
2nd ed., Springer, 2010, Theorem 1.1.12; Wilson, *Profinite Groups*, 1998, Theorem 1.2.3):

1. **Inverse-limit predicates**: `ProfiniteGrp.IsCofilteredInverseLimit` (topological group
   isomorphism `≃ₜ*` to `ProfiniteGrp.limit` of a contravariant diagram `F : Iᵒᵖ ⥤ FiniteGrp`
   over a nonempty directed poset `I`) and `ProfiniteGrp.IsSmallInverseLimit` (topological group
   isomorphism to `ProfiniteGrp.limit` of an arbitrary small diagram `F : J ⥤ FiniteGrp`), with
   unfolding `_def` and `_iff` lemmas.
2. **Topological–categorical equivalence (`ProfiniteGrp.tfae_isProfinite`)**: for any topological
   group `G`, the following are equivalent:
   - `CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G` (profinite topological group),
   - `ProfiniteGrp.IsCofilteredInverseLimit G`,
   - `ProfiniteGrp.IsSmallInverseLimit G`.
   The forward implication identifies the inverse limit over
   `(OpenNormalSubgroup (ProfiniteGrp.of G))ᵒᵈ` with
   `ProfiniteGrp.limit (ProfiniteGrp.diagram (ProfiniteGrp.of G))` via category equivalence and
   invokes `ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor`; the converse transports
   compactness, Hausdorff separation, and total disconnectedness from `ProfiniteGrp.limit`.
3. **Invariance under topological group isomorphism**:
   `ContinuousMulEquiv.isCofilteredInverseLimit_iff` and
   `ContinuousMulEquiv.isSmallInverseLimit_iff` across arbitrary universes.
4. **Examples and counterexamples**: every `ProfiniteGrp`, `PUnit.{u + 1}`, and every finite
   discrete group (`ProfiniteGrp.ofFiniteGrp` as well as `[DiscreteTopology G] [Finite G]`)
   is a cofiltered inverse limit of finite groups, whereas discrete `Multiplicative ℤ` fails
   compactness and the circle group `Circle` fails total disconnectedness.

## Main declarations

* `ProfiniteGrp.IsCofilteredInverseLimit`, `ProfiniteGrp.isCofilteredInverseLimit_def`,
  `ProfiniteGrp.isCofilteredInverseLimit_iff`
* `ProfiniteGrp.IsSmallInverseLimit`, `ProfiniteGrp.isSmallInverseLimit_def`,
  `ProfiniteGrp.isSmallInverseLimit_iff`,
  `ProfiniteGrp.IsCofilteredInverseLimit.isSmallInverseLimit`
* `ProfiniteGrp.tfae_isProfinite`,
  `ProfiniteGrp.isCofilteredInverseLimit_iff_compact_t2_totallyDisconnected`,
  `ProfiniteGrp.isSmallInverseLimit_iff_compact_t2_totallyDisconnected`
* `ContinuousMulEquiv.isCofilteredInverseLimit_iff`,
  `ContinuousMulEquiv.isSmallInverseLimit_iff`
* `ProfiniteGrp.isCofilteredInverseLimit_of_profiniteGrp`,
  `ProfiniteGrp.isCofilteredInverseLimit_punit`,
  `ProfiniteGrp.isCofilteredInverseLimit_of_finite`,
  `ProfiniteGrp.isCofilteredInverseLimit_of_discrete_finite`,
  `ProfiniteGrp.not_isCofilteredInverseLimit_multiplicative_int`,
  `ProfiniteGrp.not_isCofilteredInverseLimit_circle`
-/

open CategoryTheory Topology

universe u v

namespace ProfiniteGrp

/-! ### 1. Cofiltered and Small Inverse-Limit Predicates -/

section Predicates

/-- A topological group `G` is a **cofiltered inverse limit of finite discrete groups** if `G` is
topologically isomorphic (`≃ₜ*`) to `ProfiniteGrp.limit (F ⋙ forget₂ FiniteGrp ProfiniteGrp)` for
some contravariant functor `F : Iᵒᵖ ⥤ FiniteGrp` indexed by a nonempty directed poset `(I, ≤)`. -/
@[expose]
public def IsCofilteredInverseLimit (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (I : Type u) (_ : PartialOrder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
    (F : Iᵒᵖ ⥤ FiniteGrp.{u}),
    Nonempty (G ≃ₜ* ProfiniteGrp.limit (F ⋙ forget₂ FiniteGrp ProfiniteGrp))

/-- Propositional equality unfolding `ProfiniteGrp.IsCofilteredInverseLimit`. -/
public theorem isCofilteredInverseLimit_def (G : Type u) [Group G] [TopologicalSpace G] :
    IsCofilteredInverseLimit G =
      (∃ (I : Type u) (_ : PartialOrder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
        (F : Iᵒᵖ ⥤ FiniteGrp.{u}),
        Nonempty (G ≃ₜ* ProfiniteGrp.limit (F ⋙ forget₂ FiniteGrp ProfiniteGrp))) :=
  rfl

/-- Equivalence characterization of `ProfiniteGrp.IsCofilteredInverseLimit`. -/
public theorem isCofilteredInverseLimit_iff (G : Type u) [Group G] [TopologicalSpace G] :
    IsCofilteredInverseLimit G ↔
      ∃ (I : Type u) (_ : PartialOrder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
        (F : Iᵒᵖ ⥤ FiniteGrp.{u}),
        Nonempty (G ≃ₜ* ProfiniteGrp.limit (F ⋙ forget₂ FiniteGrp ProfiniteGrp)) :=
  Iff.rfl

/-- A topological group `G` is a **small inverse limit of finite discrete groups** if `G` is
topologically isomorphic (`≃ₜ*`) to `ProfiniteGrp.limit (F ⋙ forget₂ FiniteGrp ProfiniteGrp)` for
some functor `F : J ⥤ FiniteGrp` indexed by a small category `J`. -/
@[expose]
public def IsSmallInverseLimit (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (F : J ⥤ FiniteGrp.{u}),
    Nonempty (G ≃ₜ* ProfiniteGrp.limit (F ⋙ forget₂ FiniteGrp ProfiniteGrp))

/-- Propositional equality unfolding `ProfiniteGrp.IsSmallInverseLimit`. -/
public theorem isSmallInverseLimit_def (G : Type u) [Group G] [TopologicalSpace G] :
    IsSmallInverseLimit G =
      (∃ (J : Type u) (_ : SmallCategory J) (F : J ⥤ FiniteGrp.{u}),
        Nonempty (G ≃ₜ* ProfiniteGrp.limit (F ⋙ forget₂ FiniteGrp ProfiniteGrp))) :=
  rfl

/-- Equivalence characterization of `ProfiniteGrp.IsSmallInverseLimit`. -/
public theorem isSmallInverseLimit_iff (G : Type u) [Group G] [TopologicalSpace G] :
    IsSmallInverseLimit G ↔
      ∃ (J : Type u) (_ : SmallCategory J) (F : J ⥤ FiniteGrp.{u}),
        Nonempty (G ≃ₜ* ProfiniteGrp.limit (F ⋙ forget₂ FiniteGrp ProfiniteGrp)) :=
  Iff.rfl

/-- Every cofiltered inverse limit of finite discrete groups is in particular a small inverse limit
of finite discrete groups. -/
public theorem IsCofilteredInverseLimit.isSmallInverseLimit {G : Type u} [Group G]
    [TopologicalSpace G] (h : IsCofilteredInverseLimit G) : IsSmallInverseLimit G := by
  obtain ⟨I, _, _, _, F, ⟨e⟩⟩ := h
  exact ⟨Iᵒᵖ, inferInstance, F, ⟨e⟩⟩

end Predicates

/-! ### 2. Inverse-Limit Characterization of Profinite Groups -/

section Characterization

private noncomputable def limitEquivOfEquivalence {J K : Type u} [SmallCategory J]
    [SmallCategory K] (E : J ≌ K) (D : K ⥤ ProfiniteGrp.{u}) :
    ProfiniteGrp.limit (E.functor ⋙ D) ≃ₜ* ProfiniteGrp.limit D :=
  let iso : ProfiniteGrp.limit (E.functor ⋙ D) ≅ ProfiniteGrp.limit D :=
    (ProfiniteGrp.limitConeIsLimit (E.functor ⋙ D)).conePointUniqueUpToIso
      ((ProfiniteGrp.limitConeIsLimit D).whiskerEquivalence E)
  { toMulEquiv :=
      { toFun := iso.hom
        invFun := iso.inv
        left_inv := fun x ↦ by
          change (iso.hom ≫ iso.inv) x = x
          simp
        right_inv := fun y ↦ by
          change (iso.inv ≫ iso.hom) y = y
          simp
        map_mul' := iso.hom.hom.map_mul' }
    continuous_toFun := iso.hom.hom.continuous_toFun
    continuous_invFun := iso.inv.hom.continuous_toFun }

/-- **Inverse-limit characterization of profinite groups**: for a topological group `G`, the
following are equivalent:
1. `G` is compact, Hausdorff, and totally disconnected (`CompactSpace G ∧ T2Space G ∧
   TotallyDisconnectedSpace G`);
2. `G` is a cofiltered inverse limit of finite discrete groups (`IsCofilteredInverseLimit G`);
3. `G` is a small inverse limit of finite discrete groups (`IsSmallInverseLimit G`). -/
public theorem tfae_isProfinite (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    List.TFAE
      [CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G,
       IsCofilteredInverseLimit G,
       IsSmallInverseLimit G] := by
  tfae_have 1 → 2 := by
    rintro ⟨hcomp, _, htd⟩
    have : CompactSpace G := hcomp
    have : TotallyDisconnectedSpace G := htd
    let P : ProfiniteGrp.{u} := ProfiniteGrp.of G
    let I : Type u := (OpenNormalSubgroup P)ᵒᵈ
    have hdir : IsDirected I (· ≤ ·) := ⟨fun a b ↦ ⟨a ⊔ b, le_sup_left, le_sup_right⟩⟩
    have hne : Nonempty I := ⟨OrderDual.toDual ⟨⊤, Subgroup.normal_top⟩⟩
    let E : Iᵒᵖ ≌ OpenNormalSubgroup P :=
      (orderDualEquivalence (OpenNormalSubgroup P)).op.trans
        (opOpEquivalence (OpenNormalSubgroup P))
    let F : Iᵒᵖ ⥤ FiniteGrp.{u} := E.functor ⋙ ProfiniteGrp.toFiniteQuotientFunctor P
    let e : G ≃ₜ* ProfiniteGrp.limit (F ⋙ forget₂ FiniteGrp ProfiniteGrp) :=
      (ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor P).trans
        (limitEquivOfEquivalence E (ProfiniteGrp.diagram P)).symm
    exact ⟨I, inferInstance, hdir, hne, F, ⟨e⟩⟩
  tfae_have 2 → 3 := IsCofilteredInverseLimit.isSmallInverseLimit
  tfae_have 3 → 1 := by
    rintro ⟨J, _, F, ⟨e⟩⟩
    exact ⟨e.symm.toHomeomorph.compactSpace, e.symm.toHomeomorph.t2Space,
      e.symm.toHomeomorph.totallyDisconnectedSpace⟩
  tfae_finish

/-- A topological group is a cofiltered inverse limit of finite discrete groups if and only if it
is compact, Hausdorff, and totally disconnected. -/
public theorem isCofilteredInverseLimit_iff_compact_t2_totallyDisconnected
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    IsCofilteredInverseLimit G ↔
      CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G :=
  (tfae_isProfinite G).out 2 1

/-- A topological group is a small inverse limit of finite discrete groups if and only if it is
compact, Hausdorff, and totally disconnected. -/
public theorem isSmallInverseLimit_iff_compact_t2_totallyDisconnected
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    IsSmallInverseLimit G ↔
      CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G :=
  (tfae_isProfinite G).out 3 1

end Characterization

/-! ### 3. Invariance under Topological Group Isomorphisms -/

section Invariance

private theorem isTopologicalGroup_of_isSmallInverseLimit {G : Type u} [Group G]
    [TopologicalSpace G] (h : IsSmallInverseLimit G) : IsTopologicalGroup G := by
  obtain ⟨J, _, F, ⟨φ⟩⟩ := h
  exact φ.toHomeomorph.isInducing.isTopologicalGroup φ

private theorem isSmallInverseLimit_of_continuousMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) (hG : IsSmallInverseLimit G) : IsSmallInverseLimit H := by
  have : IsTopologicalGroup G := isTopologicalGroup_of_isSmallInverseLimit hG
  have : IsTopologicalGroup H := e.symm.toHomeomorph.isInducing.isTopologicalGroup e.symm
  obtain ⟨hcomp, ht2, htd⟩ :=
    (isSmallInverseLimit_iff_compact_t2_totallyDisconnected G).mp hG
  have : CompactSpace G := hcomp
  have : T2Space G := ht2
  have : TotallyDisconnectedSpace G := htd
  exact (isSmallInverseLimit_iff_compact_t2_totallyDisconnected H).mpr
    ⟨e.toHomeomorph.compactSpace, e.toHomeomorph.t2Space,
      e.toHomeomorph.totallyDisconnectedSpace⟩

private theorem isCofilteredInverseLimit_of_continuousMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) (hG : IsCofilteredInverseLimit G) : IsCofilteredInverseLimit H := by
  have hsmall : IsSmallInverseLimit H :=
    isSmallInverseLimit_of_continuousMulEquiv e hG.isSmallInverseLimit
  have : IsTopologicalGroup H := isTopologicalGroup_of_isSmallInverseLimit hsmall
  exact ((tfae_isProfinite H).out 3 2).mp hsmall

end Invariance

end ProfiniteGrp

namespace ContinuousMulEquiv

open ProfiniteGrp

/-- `ProfiniteGrp.IsCofilteredInverseLimit` is invariant under topological group isomorphism across
arbitrary universes. -/
public theorem isCofilteredInverseLimit_iff {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    IsCofilteredInverseLimit G ↔ IsCofilteredInverseLimit H :=
  ⟨isCofilteredInverseLimit_of_continuousMulEquiv e,
    isCofilteredInverseLimit_of_continuousMulEquiv e.symm⟩

/-- `ProfiniteGrp.IsSmallInverseLimit` is invariant under topological group isomorphism across
arbitrary universes. -/
public theorem isSmallInverseLimit_iff {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    IsSmallInverseLimit G ↔ IsSmallInverseLimit H :=
  ⟨isSmallInverseLimit_of_continuousMulEquiv e,
    isSmallInverseLimit_of_continuousMulEquiv e.symm⟩

end ContinuousMulEquiv

namespace ProfiniteGrp

/-! ### 4. Examples and Counterexamples -/

section Examples

/-- Every bundled profinite group `P : ProfiniteGrp` is a cofiltered inverse limit of finite
discrete groups. -/
public theorem isCofilteredInverseLimit_of_profiniteGrp (P : ProfiniteGrp.{u}) :
    IsCofilteredInverseLimit P :=
  (isCofilteredInverseLimit_iff_compact_t2_totallyDisconnected P).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- The trivial topological group `PUnit.{u + 1}` is a cofiltered inverse limit of finite discrete
groups. -/
public theorem isCofilteredInverseLimit_punit : IsCofilteredInverseLimit PUnit.{u + 1} :=
  (isCofilteredInverseLimit_iff_compact_t2_totallyDisconnected PUnit.{u + 1}).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- Every finite group equipped with the discrete topology via `ProfiniteGrp.ofFiniteGrp` is a
cofiltered inverse limit of finite discrete groups. -/
public theorem isCofilteredInverseLimit_of_finite (G : FiniteGrp.{u}) :
    IsCofilteredInverseLimit (ofFiniteGrp G) :=
  isCofilteredInverseLimit_of_profiniteGrp (ofFiniteGrp G)

/-- Every finite discrete topological group is a cofiltered inverse limit of finite discrete
groups. -/
public theorem isCofilteredInverseLimit_of_discrete_finite (G : Type u) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [Finite G] :
    IsCofilteredInverseLimit G :=
  (isCofilteredInverseLimit_iff_compact_t2_totallyDisconnected G).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- `Multiplicative ℤ` with the discrete topology is a Hausdorff, totally disconnected topological
group that is not a cofiltered inverse limit of finite groups because it fails compactness. -/
public theorem not_isCofilteredInverseLimit_multiplicative_int :
    ¬ IsCofilteredInverseLimit (Multiplicative ℤ) := by
  intro h
  obtain ⟨hcomp, -, -⟩ :=
    (isCofilteredInverseLimit_iff_compact_t2_totallyDisconnected (Multiplicative ℤ)).mp h
  have : CompactSpace (Multiplicative ℤ) := hcomp
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  exact not_finite (Multiplicative ℤ)

/-- The circle group `Circle` is a compact Hausdorff topological group that is not a cofiltered
inverse limit of finite groups because it is connected (and nontrivial) rather than totally
disconnected. -/
public theorem not_isCofilteredInverseLimit_circle :
    ¬ IsCofilteredInverseLimit Circle := by
  intro h
  obtain ⟨-, -, htd⟩ :=
    (isCofilteredInverseLimit_iff_compact_t2_totallyDisconnected Circle).mp h
  have : TotallyDisconnectedSpace Circle := htd
  have : Subsingleton Circle := subsingleton_of_preconnected_totallyDisconnected
  exact Circle.neg_ne_self 1 (Subsingleton.elim (-1) 1)

end Examples

end ProfiniteGrp
