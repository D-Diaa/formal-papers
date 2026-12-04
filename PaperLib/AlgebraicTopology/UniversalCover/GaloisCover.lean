module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.Quotient
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.DeckGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.SubgroupQuotient
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.ActingGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Regular.Basic
public import TauCeti.Geometry.Manifold.LocallyContractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Action
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Existence
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed
import TauCeti.AlgebraicTopology.UniversalCover.Classification.RecoveredSubgroup
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Regular
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Conjugation
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Covering
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Quotient

/-!
# Galois Covers and Their Galois Groups

This module develops the theory of **Galois covers** (regular connected covering spaces) and
their Galois (deck transformation) groups over a topological space `X`, built directly on top of
the universal cover and deck transformation API in `TauCeti.AlgebraicTopology.UniversalCover`.

## Main definitions

* `AlgebraicTopology.IsGaloisCover`: predicate asserting that a map `p : E → X` is a Galois cover,
  meaning `E` is connected, `p` is a covering map, and `p` is regular (surjective with deck
  transformations acting transitively on every fiber).
* `AlgebraicTopology.GaloisCover`: a bundled Galois cover over a base space `X`, together with its
  carrier `AlgebraicTopology.GaloisCover.Carrier` and Galois group
  `AlgebraicTopology.GaloisCover.galoisGroup`.
* `AlgebraicTopology.GaloisCover.Equiv`, `AlgebraicTopology.GaloisCover.setoid`,
  `AlgebraicTopology.GaloisCover.IsoClass`: equivalences of Galois covers over `X`, the induced
  equivalence relation, and isomorphism classes of Galois covers.
* `AlgebraicTopology.GaloisCover.trivial`, `AlgebraicTopology.GaloisCover.universal`: the trivial
  and universal Galois covers.
* `AlgebraicTopology.GaloisCover.ofNormalSubgroup`, `AlgebraicTopology.GaloisCover.ofHom`: the
  Galois cover associated to a normal subgroup `K ◁ π₁(X, x₀)` and to the kernel of a group
  homomorphism `φ : π₁(X, x₀) →* G`.

## Main results

* `AlgebraicTopology.GaloisCover.Equiv.galoisGroupMulEquiv`: an equivalence of Galois covers
  induces an isomorphism of their Galois groups, functorially in `refl`, `symm`, and `trans`.
* `AlgebraicTopology.GaloisCover.universalGaloisGroupMulEquiv`: the Galois group of the
  universal cover is isomorphic to `π₁(X, x₀)`.
* `AlgebraicTopology.GaloisCover.ofNormalSubgroupGaloisGroupMulEquiv`: the Galois group of the
  cover attached to a normal subgroup `K ◁ π₁(X, x₀)` is isomorphic to `π₁(X, x₀) ⧸ K`.
* `AlgebraicTopology.GaloisCover.ofHomGaloisGroupMulEquiv`: the Galois group of the cover
  attached to `φ : π₁(X, x₀) →* G` is isomorphic to `φ.range`.
* `AlgebraicTopology.GaloisCover.isoClassEquivNormalSubgroup`: the Galois correspondence
  identifying isomorphism classes of Galois covers of `X` with normal subgroups of `π₁(X, x₀)`.
* `AlgebraicTopology.GaloisCover.nonempty_equiv_trivial_of_simplyConnectedSpace`: over a locally
  path-connected simply connected space, every Galois cover is equivalent to the trivial cover.
* Concrete witnesses over `ℝ` and `Circle` showing trivial, infinite nontrivial (`≃* ℤ`), and
  inequivalent Galois covers.

All results are proved under standard Lean axioms.
-/

public section

universe u v w

namespace AlgebraicTopology

open TauCeti

/-! ### Unbundled predicate `IsGaloisCover` -/

/-- A map `p : E → X` is a **Galois cover** (or regular connected covering space) if its total
space `E` is connected, `p` is a covering map, and `p` is regular (surjective with deck
transformations acting transitively on every fiber). -/
structure IsGaloisCover {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) : Prop where
  /-- The total space is connected. -/
  connected : ConnectedSpace E
  /-- The projection is a covering map. -/
  isCoveringMap : IsCoveringMap p
  /-- The covering is regular. -/
  isRegular : TauCeti.Deck.IsRegular p

namespace IsGaloisCover

section

variable {E : Type u} {F : Type w} {X : Type v}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]

/-- The Galois (deck transformation) group of an unbundled Galois cover `p : E → X`. -/
abbrev galoisGroup {p : E → X} (_ : IsGaloisCover p) : Type u :=
  deck p

/-- The projection of a Galois cover is surjective. -/
theorem surjective {p : E → X} (h : IsGaloisCover p) : Function.Surjective p :=
  (TauCeti.Deck.isRegular_iff.1 h.isRegular).1

/-- Every fiber of a Galois cover is nonempty. -/
theorem nonempty_fiber {p : E → X} (h : IsGaloisCover p) (x : X) : Nonempty (p ⁻¹' {x}) :=
  h.isRegular.nonempty_fiber x

/-- The Galois group acts transitively on every fiber of a Galois cover. -/
theorem exists_deck_apply_eq {p : E → X} (h : IsGaloisCover p) {e e' : E} (heq : p e = p e') :
    ∃ φ : deck p, φ.1 e = e' :=
  h.isRegular.exists_apply_eq heq

/-- Any fiber of a Galois cover is in bijection with its Galois group. -/
noncomputable def deckEquivFiber {p : E → X} (h : IsGaloisCover p) {x : X} (e : p ⁻¹' {x}) :
    deck p ≃ p ⁻¹' {x} :=
  have := h.connected
  TauCeti.Deck.deckEquivFiber h.isCoveringMap h.isRegular e

/-- Evaluation of `IsGaloisCover.deckEquivFiber`. -/
@[simp]
theorem deckEquivFiber_apply {p : E → X} (h : IsGaloisCover p) {x : X} (e : p ⁻¹' {x})
    (φ : deck p) : h.deckEquivFiber e φ = φ • e := by
  have := h.connected
  exact TauCeti.Deck.deckEquivFiber_apply h.isCoveringMap h.isRegular e φ

/-- A Galois cover is a quotient covering map for the action of its deck group. -/
theorem isQuotientCoveringMap {p : E → X} (h : IsGaloisCover p) :
    IsQuotientCoveringMap p (deck p) := by
  have := h.connected
  exact h.isRegular.isQuotientCoveringMap h.isCoveringMap

/-- A quotient covering map with connected total space is a Galois cover. -/
theorem of_isQuotientCoveringMap {G : Type*} [Group G] [MulAction G E] [ConnectedSpace E]
    {p : E → X} (h : IsQuotientCoveringMap p G) : IsGaloisCover p where
  connected := inferInstance
  isCoveringMap := h.isCoveringMap
  isRegular := h.isRegular

/-- Transporting a Galois cover along a homeomorphism of total spaces yields a Galois cover. -/
theorem conj {p : E → X} {q : F → X} (h : IsGaloisCover p) (e : E ≃ₜ F)
    (hpq : ∀ x, q (e x) = p x) : IsGaloisCover q where
  connected := by
    have := h.connected
    exact connectedSpace_iff_univ.2 (by
      rw [← Set.image_univ_of_surjective e.surjective]
      exact isConnected_univ.image e e.continuous.continuousOn)
  isCoveringMap := by
    have hcomp : p ∘ e.symm = q := by
      funext y
      exact (hpq (e.symm y)).symm.trans (by simp)
    rw [← hcomp]
    exact h.isCoveringMap.comp_homeomorph e.symm
  isRegular := h.isRegular.conj e hpq

/-- Being a Galois cover is invariant under homeomorphism over the base space. -/
theorem conj_iff {p : E → X} {q : F → X} (e : E ≃ₜ F) (hpq : ∀ x, q (e x) = p x) :
    IsGaloisCover q ↔ IsGaloisCover p :=
  ⟨fun hq ↦ hq.conj e.symm (TauCeti.Deck.map_symm_eq_of_map_eq e hpq), fun hp ↦ hp.conj e hpq⟩

/-- A covering map from a path-connected, locally path-connected space onto a path-connected base
is a Galois cover if and only if the induced subgroup of the fundamental group is normal. -/
theorem iff_normal_range [PathConnectedSpace E] [LocallyPathConnectedSpace E] [PathConnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) :
    IsGaloisCover p ↔ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range.Normal := by
  rw [← IsCoveringMap.isRegular_iff_normal_range hp e]
  exact ⟨fun h ↦ h.isRegular, fun hreg ↦ ⟨inferInstance, hp, hreg⟩⟩

end

/-- The identity map on a connected space is a Galois cover. -/
theorem id (X : Type u) [TopologicalSpace X] [ConnectedSpace X] : IsGaloisCover (@id X) where
  connected := inferInstance
  isCoveringMap := IsCoveringMap.id
  isRegular := by
    rw [TauCeti.Deck.isRegular_iff_exists_apply_eq]
    refine ⟨Function.surjective_id, fun {e e'} h ↦ ?_⟩
    exact ⟨1, h⟩

end IsGaloisCover

/-- The deck transformation group of the identity map is trivial. -/
theorem subsingleton_deck_id (X : Type u) [TopologicalSpace X] : Subsingleton (deck (@id X)) := by
  refine ⟨fun φ ψ ↦ ?_⟩
  ext x
  have hφ : φ.1 x = x := congrFun (deck.comp_eq φ) x
  have hψ : ψ.1 x = x := congrFun (deck.comp_eq ψ) x
  exact hφ.trans hψ.symm

/-! ### Bundled `GaloisCover`, its carrier, and its Galois group -/

/-- A bundled **Galois cover** (regular connected covering space) over a topological space `X`. -/
structure GaloisCover (X : Type u) [TopologicalSpace X] where
  /-- The total space of the Galois covering. -/
  TotalSpace : Type u
  /-- The topology on the total space. -/
  top : TopologicalSpace TotalSpace
  /-- The covering projection to the base space. -/
  proj : TotalSpace → X
  /-- Witness that `proj` is a Galois cover. -/
  isGaloisCover : @IsGaloisCover TotalSpace X top _ proj

namespace GaloisCover

section

variable {X : Type u} [TopologicalSpace X]

/-- Wrapper equipping the total space of a `GaloisCover` with its canonical `TopologicalSpace`
and `ConnectedSpace` instances without projection-head typeclass diamonds. -/
@[ext]
structure Carrier (C : GaloisCover X) : Type u where
  /-- The underlying point of `C.TotalSpace`. -/
  val : C.TotalSpace

/-- The canonical topology on `C.Carrier`, induced from `C.top`. -/
instance instTopologicalSpaceCarrier (C : GaloisCover X) : TopologicalSpace C.Carrier :=
  TopologicalSpace.induced Carrier.val C.top

/-- The projection from `C.Carrier` to the base space `X`. -/
def projCarrier (C : GaloisCover X) : C.Carrier → X :=
  fun e ↦ C.proj e.val

/-- Evaluation of `GaloisCover.projCarrier`. -/
@[simp]
theorem projCarrier_apply (C : GaloisCover X) (e : C.Carrier) :
    C.projCarrier e = C.proj e.val := by
  rfl

/-- The canonical homeomorphism between `C.Carrier` and `C.TotalSpace` (equipped with `C.top`). -/
def carrierHomeomorph (C : GaloisCover X) : @Homeomorph C.Carrier C.TotalSpace _ C.top :=
  let _ : TopologicalSpace C.TotalSpace := C.top
  { toFun := Carrier.val
    invFun := Carrier.mk
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.2 continuous_id }

/-- Evaluation of `GaloisCover.carrierHomeomorph`. -/
@[simp]
theorem carrierHomeomorph_apply (C : GaloisCover X) (e : C.Carrier) :
    C.carrierHomeomorph e = e.val := by
  rfl

/-- Evaluation of `GaloisCover.carrierHomeomorph.symm`. -/
theorem carrierHomeomorph_symm_apply (C : GaloisCover X) (e : C.TotalSpace) :
    (@Homeomorph.symm C.Carrier C.TotalSpace _ C.top C.carrierHomeomorph) e = ⟨e⟩ := by
  rfl

/-- The projection `C.projCarrier : C.Carrier → X` is a Galois cover. -/
theorem isGaloisCover_projCarrier (C : GaloisCover X) : IsGaloisCover C.projCarrier := by
  let _ : TopologicalSpace C.TotalSpace := C.top
  exact C.isGaloisCover.conj C.carrierHomeomorph.symm (fun _ ↦ rfl)

/-- The carrier of a Galois cover is connected. -/
instance instConnectedSpaceCarrier (C : GaloisCover X) : ConnectedSpace C.Carrier :=
  C.isGaloisCover_projCarrier.connected

/-- The projection `C.projCarrier` is a covering map. -/
theorem isCoveringMap_projCarrier (C : GaloisCover X) : IsCoveringMap C.projCarrier :=
  C.isGaloisCover_projCarrier.isCoveringMap

/-- The projection `C.projCarrier` is regular. -/
theorem isRegular_projCarrier (C : GaloisCover X) : TauCeti.Deck.IsRegular C.projCarrier :=
  C.isGaloisCover_projCarrier.isRegular

/-- The projection `C.projCarrier` is surjective. -/
theorem projCarrier_surjective (C : GaloisCover X) : Function.Surjective C.projCarrier :=
  C.isGaloisCover_projCarrier.surjective

/-- The Galois (deck transformation) group of a Galois cover `C`. -/
abbrev galoisGroup (C : GaloisCover X) : Type u :=
  deck C.projCarrier

/-- Build a `GaloisCover` from an unbundled `IsGaloisCover` witness. -/
@[expose]
def ofIsGaloisCover {E : Type u} [TopologicalSpace E] {p : E → X} (hp : IsGaloisCover p) :
    GaloisCover X where
  TotalSpace := E
  top := ‹TopologicalSpace E›
  proj := p
  isGaloisCover := hp

/-- Projection of `GaloisCover.ofIsGaloisCover`. -/
@[simp]
theorem ofIsGaloisCover_proj {E : Type u} [TopologicalSpace E] {p : E → X}
    (hp : IsGaloisCover p) : (ofIsGaloisCover hp).proj = p := by
  rfl

/-- The carrier of `ofIsGaloisCover hp` is canonically homeomorphic to `E`. -/
@[expose]
def ofIsGaloisCoverCarrierHomeomorph {E : Type u} [TopologicalSpace E] {p : E → X}
    (hp : IsGaloisCover p) : (ofIsGaloisCover hp).Carrier ≃ₜ E :=
  (ofIsGaloisCover hp).carrierHomeomorph

/-- Evaluation of `GaloisCover.ofIsGaloisCoverCarrierHomeomorph`. -/
@[simp]
theorem ofIsGaloisCoverCarrierHomeomorph_apply {E : Type u} [TopologicalSpace E] {p : E → X}
    (hp : IsGaloisCover p) (e : (ofIsGaloisCover hp).Carrier) :
    ofIsGaloisCoverCarrierHomeomorph hp e = e.val := by
  rfl

/-- Evaluation of `(GaloisCover.ofIsGaloisCoverCarrierHomeomorph hp).symm`. -/
@[simp]
theorem ofIsGaloisCoverCarrierHomeomorph_symm_apply {E : Type u} [TopologicalSpace E]
    {p : E → X} (hp : IsGaloisCover p) (e : E) :
    (ofIsGaloisCoverCarrierHomeomorph hp).symm e = ⟨e⟩ := by
  rfl

/-- Projection compatibility of `GaloisCover.ofIsGaloisCoverCarrierHomeomorph`. -/
theorem proj_ofIsGaloisCoverCarrierHomeomorph {E : Type u} [TopologicalSpace E] {p : E → X}
    (hp : IsGaloisCover p) (e : (ofIsGaloisCover hp).Carrier) :
    p (ofIsGaloisCoverCarrierHomeomorph hp e) = (ofIsGaloisCover hp).projCarrier e := by
  rfl

/-- The Galois group of `ofIsGaloisCover hp` is canonically isomorphic to `deck p`. -/
def ofIsGaloisCoverGaloisGroupMulEquiv {E : Type u} [TopologicalSpace E] {p : E → X}
    (hp : IsGaloisCover p) : (ofIsGaloisCover hp).galoisGroup ≃* deck p :=
  TauCeti.Deck.conjMulEquiv (ofIsGaloisCoverCarrierHomeomorph hp)
    (proj_ofIsGaloisCoverCarrierHomeomorph hp)

/-- Action formula for `GaloisCover.ofIsGaloisCoverGaloisGroupMulEquiv`. -/
@[simp]
theorem ofIsGaloisCoverGaloisGroupMulEquiv_apply_coe {E : Type u} [TopologicalSpace E]
    {p : E → X} (hp : IsGaloisCover p) (φ : (ofIsGaloisCover hp).galoisGroup) (e : E) :
    (ofIsGaloisCoverGaloisGroupMulEquiv hp φ).1 e =
      ofIsGaloisCoverCarrierHomeomorph hp
        (φ.1 ((ofIsGaloisCoverCarrierHomeomorph hp).symm e)) :=
  TauCeti.Deck.conjMulEquiv_apply_coe (ofIsGaloisCoverCarrierHomeomorph hp)
    (proj_ofIsGaloisCoverCarrierHomeomorph hp) φ e

/-- Inverse action formula for `GaloisCover.ofIsGaloisCoverGaloisGroupMulEquiv`. -/
@[simp]
theorem ofIsGaloisCoverGaloisGroupMulEquiv_symm_apply_coe {E : Type u} [TopologicalSpace E]
    {p : E → X} (hp : IsGaloisCover p) (ψ : deck p) (e : (ofIsGaloisCover hp).Carrier) :
    ((ofIsGaloisCoverGaloisGroupMulEquiv hp).symm ψ).1 e =
      (ofIsGaloisCoverCarrierHomeomorph hp).symm
        (ψ.1 (ofIsGaloisCoverCarrierHomeomorph hp e)) :=
  TauCeti.Deck.conjMulEquiv_symm_apply_coe (ofIsGaloisCoverCarrierHomeomorph hp)
    (proj_ofIsGaloisCoverCarrierHomeomorph hp) ψ e

/-! ### Equivalences and isomorphism classes of Galois covers -/

/-- An equivalence (isomorphism) of Galois covers over `X`: a homeomorphism of carriers commuting
with the covering projections. -/
structure Equiv (C₁ C₂ : GaloisCover X) where
  /-- The underlying homeomorphism between carriers. -/
  toHomeomorph : C₁.Carrier ≃ₜ C₂.Carrier
  /-- Compatibility with the covering projections. -/
  proj_comp : ∀ e : C₁.Carrier, C₂.projCarrier (toHomeomorph e) = C₁.projCarrier e

namespace Equiv

variable {C₁ C₂ C₃ : GaloisCover X}

/-- Extensionality for equivalences of Galois covers. -/
@[ext]
theorem ext {e₁ e₂ : Equiv C₁ C₂} (h : ∀ x : C₁.Carrier, e₁.toHomeomorph x = e₂.toHomeomorph x) :
    e₁ = e₂ := by
  cases e₁
  cases e₂
  congr 1
  exact Homeomorph.ext h

/-- The identity equivalence on a Galois cover. -/
def refl (C : GaloisCover X) : Equiv C C where
  toHomeomorph := Homeomorph.refl C.Carrier
  proj_comp _ := rfl

/-- Underlying homeomorphism of `Equiv.refl`. -/
@[simp]
theorem refl_toHomeomorph (C : GaloisCover X) :
    (refl C).toHomeomorph = Homeomorph.refl C.Carrier := by
  rfl

/-- The inverse of an equivalence of Galois covers. -/
def symm (e : Equiv C₁ C₂) : Equiv C₂ C₁ where
  toHomeomorph := e.toHomeomorph.symm
  proj_comp y := by
    have := e.proj_comp (e.toHomeomorph.symm y)
    simpa using this.symm

/-- Underlying homeomorphism of `Equiv.symm`. -/
@[simp]
theorem symm_toHomeomorph (e : Equiv C₁ C₂) : e.symm.toHomeomorph = e.toHomeomorph.symm := by
  rfl

/-- Involution law for `Equiv.symm`. -/
@[simp]
theorem symm_symm (e : Equiv C₁ C₂) : e.symm.symm = e := by
  apply Equiv.ext
  intro x
  rfl

/-- Composition of equivalences of Galois covers. -/
def trans (e₁ : Equiv C₁ C₂) (e₂ : Equiv C₂ C₃) : Equiv C₁ C₃ where
  toHomeomorph := e₁.toHomeomorph.trans e₂.toHomeomorph
  proj_comp x := by
    change C₃.projCarrier (e₂.toHomeomorph (e₁.toHomeomorph x)) = C₁.projCarrier x
    rw [e₂.proj_comp, e₁.proj_comp]

/-- Underlying homeomorphism of `Equiv.trans`. -/
@[simp]
theorem trans_toHomeomorph (e₁ : Equiv C₁ C₂) (e₂ : Equiv C₂ C₃) :
    (e₁.trans e₂).toHomeomorph = e₁.toHomeomorph.trans e₂.toHomeomorph := by
  rfl

/-- Left identity law for `Equiv.trans`. -/
@[simp]
theorem refl_trans (e : Equiv C₁ C₂) : (refl C₁).trans e = e := by
  apply Equiv.ext
  intro x
  rfl

/-- Right identity law for `Equiv.trans`. -/
@[simp]
theorem trans_refl (e : Equiv C₁ C₂) : e.trans (refl C₂) = e := by
  apply Equiv.ext
  intro x
  rfl

/-- Right inverse law for `Equiv.trans`. -/
@[simp]
theorem trans_symm (e : Equiv C₁ C₂) : e.trans e.symm = refl C₁ := by
  apply Equiv.ext
  intro x
  exact e.toHomeomorph.symm_apply_apply x

/-- Left inverse law for `Equiv.trans`. -/
@[simp]
theorem symm_trans (e : Equiv C₁ C₂) : e.symm.trans e = refl C₂ := by
  apply Equiv.ext
  intro x
  exact e.toHomeomorph.apply_symm_apply x

/-- An equivalence of Galois covers induces a group isomorphism between their Galois groups via
conjugation of deck transformations. -/
def galoisGroupMulEquiv (e : Equiv C₁ C₂) : C₁.galoisGroup ≃* C₂.galoisGroup :=
  TauCeti.Deck.conjMulEquiv e.toHomeomorph e.proj_comp

/-- Action formula for `Equiv.galoisGroupMulEquiv`. -/
@[simp]
theorem galoisGroupMulEquiv_apply_coe (e : Equiv C₁ C₂) (φ : C₁.galoisGroup) (y : C₂.Carrier) :
    (e.galoisGroupMulEquiv φ).1 y = e.toHomeomorph (φ.1 (e.toHomeomorph.symm y)) :=
  TauCeti.Deck.conjMulEquiv_apply_coe e.toHomeomorph e.proj_comp φ y

/-- Inverse action formula for `Equiv.galoisGroupMulEquiv`. -/
@[simp]
theorem galoisGroupMulEquiv_symm_apply_coe (e : Equiv C₁ C₂) (ψ : C₂.galoisGroup)
    (x : C₁.Carrier) :
    ((e.galoisGroupMulEquiv.symm ψ).1 x) = e.toHomeomorph.symm (ψ.1 (e.toHomeomorph x)) :=
  TauCeti.Deck.conjMulEquiv_symm_apply_coe e.toHomeomorph e.proj_comp ψ x

/-- `Equiv.galoisGroupMulEquiv` preserves identity equivalences. -/
@[simp]
theorem galoisGroupMulEquiv_refl (C : GaloisCover X) :
    (refl C).galoisGroupMulEquiv = MulEquiv.refl C.galoisGroup :=
  TauCeti.Deck.conjMulEquiv_refl

/-- `Equiv.galoisGroupMulEquiv` preserves composition. -/
@[simp]
theorem galoisGroupMulEquiv_trans (e₁ : Equiv C₁ C₂) (e₂ : Equiv C₂ C₃) :
    (e₁.trans e₂).galoisGroupMulEquiv =
      e₁.galoisGroupMulEquiv.trans e₂.galoisGroupMulEquiv :=
  TauCeti.Deck.conjMulEquiv_trans e₁.toHomeomorph e₂.toHomeomorph e₁.proj_comp e₂.proj_comp

/-- `Equiv.galoisGroupMulEquiv` preserves inverses. -/
@[simp]
theorem galoisGroupMulEquiv_symm (e : Equiv C₁ C₂) :
    e.symm.galoisGroupMulEquiv = e.galoisGroupMulEquiv.symm := by
  ext ψ x
  simp

end Equiv

/-- Construct an equivalence between `ofIsGaloisCover` covers from a homeomorphism commuting with
the projections. -/
def equivOfHomeomorph {E₁ E₂ : Type u} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {p₁ : E₁ → X} {p₂ : E₂ → X} (h₁ : IsGaloisCover p₁) (h₂ : IsGaloisCover p₂)
    (e : E₁ ≃ₜ E₂) (he : ∀ x, p₂ (e x) = p₁ x) :
    Equiv (ofIsGaloisCover h₁) (ofIsGaloisCover h₂) where
  toHomeomorph :=
    (ofIsGaloisCoverCarrierHomeomorph h₁).trans
      (e.trans (ofIsGaloisCoverCarrierHomeomorph h₂).symm)
  proj_comp x := by
    change p₂ (e (ofIsGaloisCoverCarrierHomeomorph h₁ x)) = p₁ x.val
    exact he x.val

/-- Underlying homeomorphism of `GaloisCover.equivOfHomeomorph`. -/
theorem equivOfHomeomorph_toHomeomorph {E₁ E₂ : Type u} [TopologicalSpace E₁]
    [TopologicalSpace E₂] {p₁ : E₁ → X} {p₂ : E₂ → X} (h₁ : IsGaloisCover p₁)
    (h₂ : IsGaloisCover p₂) (e : E₁ ≃ₜ E₂) (he : ∀ x, p₂ (e x) = p₁ x) :
    (equivOfHomeomorph h₁ h₂ e he).toHomeomorph =
      (ofIsGaloisCoverCarrierHomeomorph h₁).trans
        (e.trans (ofIsGaloisCoverCarrierHomeomorph h₂).symm) := by
  rfl

/-- Evaluation of `(GaloisCover.equivOfHomeomorph h₁ h₂ e he).toHomeomorph`. -/
@[simp]
theorem equivOfHomeomorph_toHomeomorph_apply {E₁ E₂ : Type u} [TopologicalSpace E₁]
    [TopologicalSpace E₂] {p₁ : E₁ → X} {p₂ : E₂ → X} (h₁ : IsGaloisCover p₁)
    (h₂ : IsGaloisCover p₂) (e : E₁ ≃ₜ E₂) (he : ∀ x, p₂ (e x) = p₁ x)
    (x : (ofIsGaloisCover h₁).Carrier) :
    (equivOfHomeomorph h₁ h₂ e he).toHomeomorph x = ⟨e x.val⟩ := by
  rfl

/-- Evaluation of `(GaloisCover.equivOfHomeomorph h₁ h₂ e he).toHomeomorph.symm`. -/
@[simp]
theorem equivOfHomeomorph_toHomeomorph_symm_apply {E₁ E₂ : Type u} [TopologicalSpace E₁]
    [TopologicalSpace E₂] {p₁ : E₁ → X} {p₂ : E₂ → X} (h₁ : IsGaloisCover p₁)
    (h₂ : IsGaloisCover p₂) (e : E₁ ≃ₜ E₂) (he : ∀ x, p₂ (e x) = p₁ x)
    (y : (ofIsGaloisCover h₂).Carrier) :
    (equivOfHomeomorph h₁ h₂ e he).toHomeomorph.symm y = ⟨e.symm y.val⟩ := by
  rfl

end

/-- The setoid on `GaloisCover X` identifying equivalent Galois covers over `X`. -/
def setoid (X : Type u) [TopologicalSpace X] : Setoid (GaloisCover X) where
  r C₁ C₂ := Nonempty (Equiv C₁ C₂)
  iseqv :=
    ⟨fun C ↦ ⟨Equiv.refl C⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of Galois covers over `X`. -/
abbrev IsoClass (X : Type u) [TopologicalSpace X] : Type (u + 1) :=
  Quotient (setoid X)

section

variable {X : Type u} [TopologicalSpace X]

/-- Characterization of the equivalence relation in `GaloisCover.setoid`. -/
@[simp]
theorem setoid_r_iff (C₁ C₂ : GaloisCover X) :
    (setoid X).r C₁ C₂ ↔ Nonempty (Equiv C₁ C₂) :=
  Iff.rfl

/-- The isomorphism class of a Galois cover `C`. -/
def isoClass (C : GaloisCover X) : IsoClass X :=
  Quotient.mk (setoid X) C

/-- Unapplied definition of `GaloisCover.isoClass`. -/
theorem isoClass_def (C : GaloisCover X) : C.isoClass = Quotient.mk (setoid X) C := by
  rfl

/-- Two Galois covers have equal isomorphism classes iff they are equivalent. -/
@[simp]
theorem isoClass_eq_iff (C₁ C₂ : GaloisCover X) :
    C₁.isoClass = C₂.isoClass ↔ Nonempty (Equiv C₁ C₂) :=
  Quotient.eq (r := setoid X)

/-- Equivalent Galois covers (and hence equal isomorphism classes) have isomorphic Galois
groups. -/
theorem nonempty_galoisGroupMulEquiv_of_isoClass_eq {C₁ C₂ : GaloisCover X}
    (h : C₁.isoClass = C₂.isoClass) : Nonempty (C₁.galoisGroup ≃* C₂.galoisGroup) := by
  obtain ⟨e⟩ := (isoClass_eq_iff C₁ C₂).1 h
  exact ⟨e.galoisGroupMulEquiv⟩

end

/-! ### Trivial and universal Galois covers -/

/-- The **trivial Galois cover** `id : X → X` of a connected topological space `X`. -/
@[expose]
def trivial (X : Type u) [TopologicalSpace X] [ConnectedSpace X] : GaloisCover X :=
  ofIsGaloisCover (IsGaloisCover.id X)

/-- Unapplied definition of `GaloisCover.trivial`. -/
theorem trivial_def (X : Type u) [TopologicalSpace X] [ConnectedSpace X] :
    trivial X = ofIsGaloisCover (IsGaloisCover.id X) := by
  rfl

/-- Projection of `GaloisCover.trivial`. -/
@[simp]
theorem trivial_proj (X : Type u) [TopologicalSpace X] [ConnectedSpace X] :
    (trivial X).proj = id := by
  rfl

/-- The Galois group of the trivial Galois cover is trivial. -/
theorem subsingleton_galoisGroup_trivial (X : Type u) [TopologicalSpace X] [ConnectedSpace X] :
    Subsingleton (trivial X).galoisGroup :=
  have := subsingleton_deck_id X
  (ofIsGaloisCoverGaloisGroupMulEquiv (IsGaloisCover.id X)).injective.subsingleton

section

variable {X : Type u} [TopologicalSpace X]

/-- The universal covering projection `TauCeti.UniversalCover.proj` is a Galois cover. -/
theorem isGaloisCover_universalCover_proj [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    IsGaloisCover (TauCeti.UniversalCover.proj (x₀ := x₀)) :=
  IsGaloisCover.of_isQuotientCoveringMap (TauCeti.UniversalCover.isQuotientCoveringMap (x₀ := x₀))

/-- The **universal Galois cover** of a path-connected, locally path-connected, semilocally simply
connected space `X` based at `x₀ : X`. -/
@[expose]
noncomputable def universal [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) : GaloisCover X :=
  ofIsGaloisCover (isGaloisCover_universalCover_proj x₀)

/-- Unapplied definition of `GaloisCover.universal`. -/
theorem universal_def [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    universal x₀ = ofIsGaloisCover (isGaloisCover_universalCover_proj x₀) := by
  rfl

/-- Projection of `GaloisCover.universal`. -/
@[simp]
theorem universal_proj [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    (universal x₀).proj = TauCeti.UniversalCover.proj (x₀ := x₀) := by
  rfl

/-- The Galois group of the universal Galois cover is canonically isomorphic to `π₁(X, x₀)`. -/
noncomputable def universalGaloisGroupMulEquiv [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    (universal x₀).galoisGroup ≃* FundamentalGroup X x₀ :=
  (ofIsGaloisCoverGaloisGroupMulEquiv (isGaloisCover_universalCover_proj x₀)).trans
    (IsQuotientCoveringMap.deckMulEquiv
      (TauCeti.UniversalCover.isQuotientCoveringMap (x₀ := x₀))).symm

/-- Evaluation of `GaloisCover.universalGaloisGroupMulEquiv`. -/
@[simp]
theorem universalGaloisGroupMulEquiv_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (φ : (universal x₀).galoisGroup) :
    universalGaloisGroupMulEquiv x₀ φ =
      (IsQuotientCoveringMap.deckMulEquiv
        (TauCeti.UniversalCover.isQuotientCoveringMap (x₀ := x₀))).symm
        (ofIsGaloisCoverGaloisGroupMulEquiv (isGaloisCover_universalCover_proj x₀) φ) := by
  rfl

/-- Action of `universalGaloisGroupMulEquiv x₀ φ` on `TauCeti.UniversalCover x₀`. -/
theorem universalGaloisGroupMulEquiv_apply_smul [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (φ : (universal x₀).galoisGroup) (u : TauCeti.UniversalCover x₀) :
    universalGaloisGroupMulEquiv x₀ φ • u = (φ.1 ⟨u⟩).val := by
  rw [universalGaloisGroupMulEquiv_apply,
    IsQuotientCoveringMap.deckMulEquiv_symm_apply]
  exact ofIsGaloisCoverGaloisGroupMulEquiv_apply_coe
    (isGaloisCover_universalCover_proj x₀) φ u

/-- Inverse action formula for `GaloisCover.universalGaloisGroupMulEquiv`. -/
@[simp]
theorem universalGaloisGroupMulEquiv_symm_apply_coe [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (g : FundamentalGroup X x₀) (e : (universal x₀).Carrier) :
    ((universalGaloisGroupMulEquiv x₀).symm g).1 e =
      ⟨g • (show TauCeti.UniversalCover x₀ from e.val)⟩ := by
  refine congrArg (Carrier.mk (C := universal x₀)) ?_
  have h1 := congrArg (Carrier.val (C := universal x₀))
    (ofIsGaloisCoverGaloisGroupMulEquiv_symm_apply_coe
      (isGaloisCover_universalCover_proj x₀)
      (IsQuotientCoveringMap.deckMulEquiv
        (TauCeti.UniversalCover.isQuotientCoveringMap (x₀ := x₀)) g) e)
  exact h1.trans (IsQuotientCoveringMap.deckMulEquiv_apply
    (TauCeti.UniversalCover.isQuotientCoveringMap (x₀ := x₀)) g
    (show TauCeti.UniversalCover x₀ from e.val))

/-- Inverse action of `GaloisCover.universalGaloisGroupMulEquiv` on a cover point. -/
theorem universalGaloisGroupMulEquiv_symm_apply_mk [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (g : FundamentalGroup X x₀) (u : TauCeti.UniversalCover x₀) :
    ((universalGaloisGroupMulEquiv x₀).symm g).1 ⟨u⟩ = ⟨g • u⟩ := by
  simp

/-! ### Galois covers attached to normal subgroups and homomorphisms -/

/-- For a normal subgroup `K ◁ π₁(X, x₀)`, the quotient covering projection
`TauCeti.UniversalCover.subgroupQuotientProj x₀ K` is a Galois cover. -/
theorem isGaloisCover_subgroupQuotientProj [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (K : Subgroup (FundamentalGroup X x₀)) [K.Normal] :
    IsGaloisCover (TauCeti.UniversalCover.subgroupQuotientProj x₀ K) where
  connected := by
    have hsurj : Function.Surjective (TauCeti.UniversalCover.subgroupQuotientMap x₀ K) :=
      fun q ↦ Quotient.inductionOn' q fun e ↦
        ⟨e, TauCeti.UniversalCover.subgroupQuotientMap_apply x₀ K e⟩
    have hcont : Continuous (TauCeti.UniversalCover.subgroupQuotientMap x₀ K) :=
      (TauCeti.UniversalCover.isQuotientCoveringMap_subgroupQuotientMap x₀ K).isCoveringMap
        |>.continuous
    have : PathConnectedSpace (TauCeti.UniversalCover.SubgroupQuotient x₀ K) :=
      hsurj.pathConnectedSpace hcont
    exact inferInstance
  isCoveringMap := TauCeti.UniversalCover.isCoveringMap_subgroupQuotientProj x₀ K
  isRegular := by
    rw [TauCeti.Deck.isRegular_iff_exists_apply_eq]
    refine ⟨TauCeti.UniversalCover.subgroupQuotientProj_surjective x₀ K, ?_⟩
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂' q₁ q₂ (fun e₁ e₂ h ↦ ?_) hq
    have hp : TauCeti.UniversalCover.proj e₂ = TauCeti.UniversalCover.proj e₁ := by
      simpa [TauCeti.UniversalCover.subgroupQuotientProj_mk] using h.symm
    obtain ⟨g, hg⟩ := TauCeti.UniversalCover.proj_eq_iff_mem_orbit.1 hp
    refine ⟨TauCeti.UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ K
      (QuotientGroup.mk g), ?_⟩
    rw [TauCeti.UniversalCover.deckSubgroupQuotientProjEquivOfNormal_mk_apply]
    exact congrArg Quotient.mk'' hg

/-- The **Galois cover associated to a normal subgroup** `K ◁ π₁(X, x₀)`. -/
@[expose]
noncomputable def ofNormalSubgroup [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (K : Subgroup (FundamentalGroup X x₀)) [K.Normal] : GaloisCover X :=
  ofIsGaloisCover (isGaloisCover_subgroupQuotientProj x₀ K)

/-- Unapplied definition of `GaloisCover.ofNormalSubgroup`. -/
theorem ofNormalSubgroup_def [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (K : Subgroup (FundamentalGroup X x₀)) [K.Normal] :
    ofNormalSubgroup x₀ K = ofIsGaloisCover (isGaloisCover_subgroupQuotientProj x₀ K) := by
  rfl

/-- Projection of `GaloisCover.ofNormalSubgroup`. -/
@[simp]
theorem ofNormalSubgroup_proj [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (K : Subgroup (FundamentalGroup X x₀)) [K.Normal] :
    (ofNormalSubgroup x₀ K).proj = TauCeti.UniversalCover.subgroupQuotientProj x₀ K := by
  rfl

/-- The Galois group of `ofNormalSubgroup x₀ K` is canonically isomorphic to `π₁(X, x₀) ⧸ K`. -/
noncomputable def ofNormalSubgroupGaloisGroupMulEquiv [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (K : Subgroup (FundamentalGroup X x₀)) [K.Normal] :
    (ofNormalSubgroup x₀ K).galoisGroup ≃* (FundamentalGroup X x₀ ⧸ K) :=
  (ofIsGaloisCoverGaloisGroupMulEquiv (isGaloisCover_subgroupQuotientProj x₀ K)).trans
    (TauCeti.UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ K).symm

/-- Evaluation of `GaloisCover.ofNormalSubgroupGaloisGroupMulEquiv`. -/
@[simp]
theorem ofNormalSubgroupGaloisGroupMulEquiv_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (K : Subgroup (FundamentalGroup X x₀)) [K.Normal]
    (φ : (ofNormalSubgroup x₀ K).galoisGroup) :
    ofNormalSubgroupGaloisGroupMulEquiv x₀ K φ =
      (TauCeti.UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ K).symm
        (ofIsGaloisCoverGaloisGroupMulEquiv (isGaloisCover_subgroupQuotientProj x₀ K) φ) := by
  rfl

/-- Inverse action formula for `GaloisCover.ofNormalSubgroupGaloisGroupMulEquiv`. -/
@[simp]
theorem ofNormalSubgroupGaloisGroupMulEquiv_symm_apply_coe [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (K : Subgroup (FundamentalGroup X x₀)) [K.Normal]
    (q : FundamentalGroup X x₀ ⧸ K) (e : (ofNormalSubgroup x₀ K).Carrier) :
    ((ofNormalSubgroupGaloisGroupMulEquiv x₀ K).symm q).1 e =
      ⟨(TauCeti.UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ K q).1 e.val⟩ := by
  exact ofIsGaloisCoverGaloisGroupMulEquiv_symm_apply_coe
    (isGaloisCover_subgroupQuotientProj x₀ K)
    (TauCeti.UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ K q) e

/-- Inverse action of `GaloisCover.ofNormalSubgroupGaloisGroupMulEquiv` on a coset. -/
theorem ofNormalSubgroupGaloisGroupMulEquiv_symm_mk_apply_coe [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (K : Subgroup (FundamentalGroup X x₀)) [K.Normal]
    (g : FundamentalGroup X x₀) (u : TauCeti.UniversalCover x₀) :
    ((ofNormalSubgroupGaloisGroupMulEquiv x₀ K).symm (QuotientGroup.mk g)).1
        ⟨Quotient.mk'' u⟩ =
      ⟨Quotient.mk'' (g • u)⟩ := by
  simp

/-- Equal normal subgroups yield equivalent Galois covers. -/
noncomputable def ofNormalSubgroupEquivOfEq [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X)
    {K₁ K₂ : Subgroup (FundamentalGroup X x₀)} [K₁.Normal] [K₂.Normal] (h : K₁ = K₂) :
    Equiv (ofNormalSubgroup x₀ K₁) (ofNormalSubgroup x₀ K₂) := by
  subst h
  exact Equiv.refl _

/-- Reflexivity simplification for `GaloisCover.ofNormalSubgroupEquivOfEq`. -/
@[simp]
theorem ofNormalSubgroupEquivOfEq_rfl [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (K : Subgroup (FundamentalGroup X x₀)) [K.Normal] :
    ofNormalSubgroupEquivOfEq x₀ (rfl : K = K) = Equiv.refl (ofNormalSubgroup x₀ K) := by
  rfl

/-- Evaluation of `ofNormalSubgroupEquivOfEq` on a quotient class. -/
@[simp]
theorem ofNormalSubgroupEquivOfEq_toHomeomorph_mk [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    {K₁ K₂ : Subgroup (FundamentalGroup X x₀)} [K₁.Normal] [K₂.Normal] (h : K₁ = K₂)
    (u : TauCeti.UniversalCover x₀) :
    (ofNormalSubgroupEquivOfEq x₀ h).toHomeomorph ⟨Quotient.mk'' u⟩ = ⟨Quotient.mk'' u⟩ := by
  subst h
  rfl

/-- Inverse evaluation of `ofNormalSubgroupEquivOfEq` on a quotient class. -/
@[simp]
theorem ofNormalSubgroupEquivOfEq_toHomeomorph_symm_mk [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    {K₁ K₂ : Subgroup (FundamentalGroup X x₀)} [K₁.Normal] [K₂.Normal] (h : K₁ = K₂)
    (u : TauCeti.UniversalCover x₀) :
    (ofNormalSubgroupEquivOfEq x₀ h).toHomeomorph.symm ⟨Quotient.mk'' u⟩ = ⟨Quotient.mk'' u⟩ := by
  subst h
  rfl

/-- Pointwise evaluation of `(GaloisCover.ofNormalSubgroupEquivOfEq x₀ h).toHomeomorph`. -/
theorem ofNormalSubgroupEquivOfEq_toHomeomorph_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    {K₁ K₂ : Subgroup (FundamentalGroup X x₀)} [K₁.Normal] [K₂.Normal] (h : K₁ = K₂)
    (e : (ofNormalSubgroup x₀ K₁).Carrier) :
    (ofNormalSubgroupEquivOfEq x₀ h).toHomeomorph e =
      ⟨Quotient.liftOn e.val (fun u ↦ Quotient.mk'' u)
        (fun _ _ hu ↦ Quotient.sound' (h ▸ hu))⟩ := by
  subst h
  cases e with
  | mk q => exact Quotient.inductionOn' q fun _ ↦ rfl

/-- Inverse evaluation of `(GaloisCover.ofNormalSubgroupEquivOfEq x₀ h).toHomeomorph`. -/
theorem ofNormalSubgroupEquivOfEq_toHomeomorph_symm_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    {K₁ K₂ : Subgroup (FundamentalGroup X x₀)} [K₁.Normal] [K₂.Normal] (h : K₁ = K₂)
    (e : (ofNormalSubgroup x₀ K₂).Carrier) :
    (ofNormalSubgroupEquivOfEq x₀ h).toHomeomorph.symm e =
      ⟨Quotient.liftOn e.val (fun u ↦ Quotient.mk'' u)
        (fun _ _ hu ↦ Quotient.sound' (h ▸ hu))⟩ := by
  subst h
  cases e with
  | mk q => exact Quotient.inductionOn' q fun _ ↦ rfl

/-- The Galois cover attached to the top subgroup `⊤ ≤ π₁(X, x₀)` is equivalent to the trivial
Galois cover. -/
noncomputable def ofNormalSubgroupTopEquivTrivial [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    Equiv (ofNormalSubgroup x₀ (⊤ : Subgroup (FundamentalGroup X x₀))) (trivial X) :=
  equivOfHomeomorph (isGaloisCover_subgroupQuotientProj x₀ ⊤) (IsGaloisCover.id X)
    (TauCeti.UniversalCover.subgroupQuotientTopHomeomorph x₀) fun e ↦
      congrFun (TauCeti.UniversalCover.coe_subgroupQuotientTopHomeomorph x₀) e

/-- Underlying homeomorphism of `GaloisCover.ofNormalSubgroupTopEquivTrivial`. -/
theorem ofNormalSubgroupTopEquivTrivial_toHomeomorph [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    (ofNormalSubgroupTopEquivTrivial x₀).toHomeomorph =
      (ofIsGaloisCoverCarrierHomeomorph (isGaloisCover_subgroupQuotientProj x₀ ⊤)).trans
        ((TauCeti.UniversalCover.subgroupQuotientTopHomeomorph x₀).trans
          (ofIsGaloisCoverCarrierHomeomorph (IsGaloisCover.id X)).symm) := by
  rfl

/-- Evaluation of `(GaloisCover.ofNormalSubgroupTopEquivTrivial x₀).toHomeomorph`. -/
@[simp]
theorem ofNormalSubgroupTopEquivTrivial_toHomeomorph_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (e : (ofNormalSubgroup x₀ (⊤ : Subgroup (FundamentalGroup X x₀))).Carrier) :
    (ofNormalSubgroupTopEquivTrivial x₀).toHomeomorph e =
      ⟨TauCeti.UniversalCover.subgroupQuotientTopHomeomorph x₀ e.val⟩ := by
  rfl

/-- Evaluation of `ofNormalSubgroupTopEquivTrivial` on a quotient class. -/
theorem ofNormalSubgroupTopEquivTrivial_toHomeomorph_mk [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (u : TauCeti.UniversalCover x₀) :
    (ofNormalSubgroupTopEquivTrivial x₀).toHomeomorph ⟨Quotient.mk'' u⟩ =
      ⟨(TauCeti.UniversalCover.proj u : X)⟩ := by
  have h : TauCeti.UniversalCover.subgroupQuotientTopHomeomorph x₀ (Quotient.mk'' u) =
      TauCeti.UniversalCover.proj u :=
    (congrFun (TauCeti.UniversalCover.coe_subgroupQuotientTopHomeomorph x₀)
      (Quotient.mk'' u)).trans (TauCeti.UniversalCover.subgroupQuotientProj_mk x₀ ⊤ u)
  exact congrArg Carrier.mk h

/-- Inverse evaluation of `(GaloisCover.ofNormalSubgroupTopEquivTrivial x₀).toHomeomorph`. -/
@[simp]
theorem ofNormalSubgroupTopEquivTrivial_toHomeomorph_symm_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (x : (trivial X).Carrier) :
    (ofNormalSubgroupTopEquivTrivial x₀).toHomeomorph.symm x =
      ⟨(TauCeti.UniversalCover.subgroupQuotientTopHomeomorph x₀).symm x.val⟩ := by
  rfl

/-- The Galois cover attached to the bottom subgroup `⊥ ≤ π₁(X, x₀)` is equivalent to the
universal Galois cover. -/
noncomputable def ofNormalSubgroupBotEquivUniversal [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    Equiv (ofNormalSubgroup x₀ (⊥ : Subgroup (FundamentalGroup X x₀))) (universal x₀) :=
  equivOfHomeomorph (isGaloisCover_subgroupQuotientProj x₀ ⊥)
    (isGaloisCover_universalCover_proj x₀)
    (TauCeti.UniversalCover.subgroupQuotientBotHomeomorph x₀).symm fun q ↦ by
      let h := TauCeti.UniversalCover.subgroupQuotientBotHomeomorph x₀
      have hproj : ∀ e : TauCeti.UniversalCover x₀,
          TauCeti.UniversalCover.subgroupQuotientProj x₀ ⊥ (h e) =
            TauCeti.UniversalCover.proj e := by
        intro e
        have hcoe : h e = TauCeti.UniversalCover.subgroupQuotientMap x₀ ⊥ e :=
          congrFun (TauCeti.UniversalCover.coe_subgroupQuotientBotHomeomorph x₀) e
        rw [hcoe]
        exact congrFun
          (TauCeti.UniversalCover.subgroupQuotientProj_comp_subgroupQuotientMap x₀ ⊥) e
      have := hproj (h.symm q)
      rw [h.apply_symm_apply] at this
      exact this.symm

/-- Underlying homeomorphism of `GaloisCover.ofNormalSubgroupBotEquivUniversal`. -/
theorem ofNormalSubgroupBotEquivUniversal_toHomeomorph [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    (ofNormalSubgroupBotEquivUniversal x₀).toHomeomorph =
      (ofIsGaloisCoverCarrierHomeomorph (isGaloisCover_subgroupQuotientProj x₀ ⊥)).trans
        ((TauCeti.UniversalCover.subgroupQuotientBotHomeomorph x₀).symm.trans
          (ofIsGaloisCoverCarrierHomeomorph (isGaloisCover_universalCover_proj x₀)).symm) := by
  rfl

/-- Evaluation of `(GaloisCover.ofNormalSubgroupBotEquivUniversal x₀).toHomeomorph`. -/
@[simp]
theorem ofNormalSubgroupBotEquivUniversal_toHomeomorph_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (e : (ofNormalSubgroup x₀ (⊥ : Subgroup (FundamentalGroup X x₀))).Carrier) :
    (ofNormalSubgroupBotEquivUniversal x₀).toHomeomorph e =
      ⟨(TauCeti.UniversalCover.subgroupQuotientBotHomeomorph x₀).symm e.val⟩ := by
  rfl

/-- Evaluation of `ofNormalSubgroupBotEquivUniversal` on a quotient class. -/
theorem ofNormalSubgroupBotEquivUniversal_toHomeomorph_mk [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (u : TauCeti.UniversalCover x₀) :
    (ofNormalSubgroupBotEquivUniversal x₀).toHomeomorph ⟨Quotient.mk'' u⟩ = ⟨u⟩ := by
  refine congrArg (Carrier.mk (C := universal x₀)) ?_
  exact (TauCeti.UniversalCover.subgroupQuotientBotHomeomorph x₀).symm_apply_eq.2
    ((congrFun (TauCeti.UniversalCover.coe_subgroupQuotientBotHomeomorph x₀) u).trans
      (TauCeti.UniversalCover.subgroupQuotientMap_apply x₀ ⊥ u)).symm

/-- Inverse evaluation of `(GaloisCover.ofNormalSubgroupBotEquivUniversal x₀).toHomeomorph`. -/
@[simp]
theorem ofNormalSubgroupBotEquivUniversal_toHomeomorph_symm_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (e : (universal x₀).Carrier) :
    (ofNormalSubgroupBotEquivUniversal x₀).toHomeomorph.symm e =
      ⟨Quotient.mk'' (e.val : TauCeti.UniversalCover x₀)⟩ := by
  refine congrArg (Carrier.mk (C := ofNormalSubgroup x₀ ⊥)) ?_
  exact (congrFun (TauCeti.UniversalCover.coe_subgroupQuotientBotHomeomorph x₀) e.val).trans
    (TauCeti.UniversalCover.subgroupQuotientMap_apply x₀ ⊥ e.val)

/-- The **Galois cover associated to a group homomorphism** `φ : π₁(X, x₀) →* G`, defined as the
Galois cover attached to `φ.ker ◁ π₁(X, x₀)`. -/
@[expose]
noncomputable def ofHom [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) {G : Type w} [Group G]
    (φ : FundamentalGroup X x₀ →* G) : GaloisCover X :=
  ofNormalSubgroup x₀ φ.ker

/-- Unapplied definition of `GaloisCover.ofHom`. -/
theorem ofHom_def [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) {G : Type w} [Group G]
    (φ : FundamentalGroup X x₀ →* G) :
    ofHom x₀ φ = ofNormalSubgroup x₀ φ.ker := by
  rfl

/-- Projection of `GaloisCover.ofHom`. -/
@[simp]
theorem ofHom_proj [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) {G : Type w} [Group G]
    (φ : FundamentalGroup X x₀ →* G) :
    (ofHom x₀ φ).proj = TauCeti.UniversalCover.subgroupQuotientProj x₀ φ.ker := by
  rfl

/-- The Galois group of the Galois cover attached to `φ : π₁(X, x₀) →* G` is canonically
isomorphic to the image `φ.range`. -/
noncomputable def ofHomGaloisGroupMulEquiv [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) {G : Type w} [Group G]
    (φ : FundamentalGroup X x₀ →* G) :
    (ofHom x₀ φ).galoisGroup ≃* φ.range :=
  (ofNormalSubgroupGaloisGroupMulEquiv x₀ φ.ker).trans (QuotientGroup.quotientKerEquivRange φ)

/-- Evaluation of `GaloisCover.ofHomGaloisGroupMulEquiv`. -/
@[simp]
theorem ofHomGaloisGroupMulEquiv_apply [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) {G : Type w} [Group G]
    (φ : FundamentalGroup X x₀ →* G) (ψ : (ofHom x₀ φ).galoisGroup) :
    ofHomGaloisGroupMulEquiv x₀ φ ψ =
      QuotientGroup.quotientKerEquivRange φ
        (ofNormalSubgroupGaloisGroupMulEquiv x₀ φ.ker ψ) := by
  rfl

/-- Inverse action formula for `GaloisCover.ofHomGaloisGroupMulEquiv`. -/
@[simp]
theorem ofHomGaloisGroupMulEquiv_symm_apply_coe [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    {G : Type w} [Group G] (φ : FundamentalGroup X x₀ →* G)
    (y : φ.range) (e : (ofHom x₀ φ).Carrier) :
    ((ofHomGaloisGroupMulEquiv x₀ φ).symm y).1 e =
      ⟨(TauCeti.UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ φ.ker
        ((QuotientGroup.quotientKerEquivRange φ).symm y)).1 e.val⟩ := by
  exact ofNormalSubgroupGaloisGroupMulEquiv_symm_apply_coe x₀ φ.ker
    ((QuotientGroup.quotientKerEquivRange φ).symm y) e

/-- If `φ : π₁(X, x₀) →* G` is surjective, the Galois group of `ofHom x₀ φ` is isomorphic to
`G`. -/
noncomputable def ofHomGaloisGroupMulEquivOfSurjective [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X) {G : Type w}
    [Group G] (φ : FundamentalGroup X x₀ →* G) (hφ : Function.Surjective φ) :
    (ofHom x₀ φ).galoisGroup ≃* G :=
  (ofNormalSubgroupGaloisGroupMulEquiv x₀ φ.ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ)

/-- Evaluation of `GaloisCover.ofHomGaloisGroupMulEquivOfSurjective`. -/
@[simp]
theorem ofHomGaloisGroupMulEquivOfSurjective_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    {G : Type w} [Group G] (φ : FundamentalGroup X x₀ →* G)
    (hφ : Function.Surjective φ) (ψ : (ofHom x₀ φ).galoisGroup) :
    ofHomGaloisGroupMulEquivOfSurjective x₀ φ hφ ψ =
      QuotientGroup.quotientKerEquivOfSurjective φ hφ
        (ofNormalSubgroupGaloisGroupMulEquiv x₀ φ.ker ψ) := by
  rfl

/-- Inverse action formula for `GaloisCover.ofHomGaloisGroupMulEquivOfSurjective`. -/
@[simp]
theorem ofHomGaloisGroupMulEquivOfSurjective_symm_apply_coe [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    {G : Type w} [Group G] (φ : FundamentalGroup X x₀ →* G)
    (hφ : Function.Surjective φ) (g : G) (e : (ofHom x₀ φ).Carrier) :
    ((ofHomGaloisGroupMulEquivOfSurjective x₀ φ hφ).symm g).1 e =
      ⟨(TauCeti.UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ φ.ker
        ((QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm g)).1 e.val⟩ := by
  exact ofNormalSubgroupGaloisGroupMulEquiv_symm_apply_coe x₀ φ.ker
    ((QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm g) e

/-- The Galois cover attached to the trivial homomorphism `1 : π₁(X, x₀) →* G` is equivalent to
the trivial Galois cover. -/
noncomputable def ofHomOneEquivTrivial [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) (G : Type w) [Group G] :
    Equiv (ofHom x₀ (1 : FundamentalGroup X x₀ →* G)) (trivial X) :=
  (ofNormalSubgroupEquivOfEq x₀ (MonoidHom.ker_one :
      (1 : FundamentalGroup X x₀ →* G).ker = ⊤)).trans
    (ofNormalSubgroupTopEquivTrivial x₀)

/-- Underlying homeomorphism of `GaloisCover.ofHomOneEquivTrivial`. -/
theorem ofHomOneEquivTrivial_toHomeomorph [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) (G : Type w) [Group G] :
    (ofHomOneEquivTrivial x₀ G).toHomeomorph =
      (ofNormalSubgroupEquivOfEq x₀ (MonoidHom.ker_one :
        (1 : FundamentalGroup X x₀ →* G).ker = ⊤)).toHomeomorph.trans
        (ofNormalSubgroupTopEquivTrivial x₀).toHomeomorph := by
  rfl

/-- Evaluation of `(GaloisCover.ofHomOneEquivTrivial x₀ G).toHomeomorph`. -/
@[simp]
theorem ofHomOneEquivTrivial_toHomeomorph_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (G : Type w) [Group G] (e : (ofHom x₀ (1 : FundamentalGroup X x₀ →* G)).Carrier) :
    (ofHomOneEquivTrivial x₀ G).toHomeomorph e =
      ⟨TauCeti.UniversalCover.subgroupQuotientTopHomeomorph x₀
        ((ofNormalSubgroupEquivOfEq x₀ (MonoidHom.ker_one :
          (1 : FundamentalGroup X x₀ →* G).ker = ⊤)).toHomeomorph e).val⟩ := by
  rfl

/-- Evaluation of `ofHomOneEquivTrivial` on a quotient class. -/
theorem ofHomOneEquivTrivial_toHomeomorph_mk [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (G : Type w) [Group G] (u : TauCeti.UniversalCover x₀) :
    (ofHomOneEquivTrivial x₀ G).toHomeomorph ⟨Quotient.mk'' u⟩ =
      ⟨(TauCeti.UniversalCover.proj u : X)⟩ := by
  have h1 := congrArg (Carrier.val (C := ofNormalSubgroup x₀ ⊤))
    (ofNormalSubgroupEquivOfEq_toHomeomorph_mk x₀ (MonoidHom.ker_one :
      (1 : FundamentalGroup X x₀ →* G).ker = ⊤) u)
  have h2 : TauCeti.UniversalCover.subgroupQuotientTopHomeomorph x₀
      ((ofNormalSubgroupEquivOfEq x₀ (MonoidHom.ker_one :
        (1 : FundamentalGroup X x₀ →* G).ker = ⊤)).toHomeomorph ⟨Quotient.mk'' u⟩).val =
      TauCeti.UniversalCover.proj u :=
    (congrArg (TauCeti.UniversalCover.subgroupQuotientTopHomeomorph x₀) h1).trans
      ((congrFun (TauCeti.UniversalCover.coe_subgroupQuotientTopHomeomorph x₀)
        (Quotient.mk'' u)).trans (TauCeti.UniversalCover.subgroupQuotientProj_mk x₀ ⊤ u))
  exact congrArg Carrier.mk h2

/-- Inverse evaluation of `(GaloisCover.ofHomOneEquivTrivial x₀ G).toHomeomorph`. -/
@[simp]
theorem ofHomOneEquivTrivial_toHomeomorph_symm_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (G : Type w) [Group G] (x : (trivial X).Carrier) :
    (ofHomOneEquivTrivial x₀ G).toHomeomorph.symm x =
      (ofNormalSubgroupEquivOfEq x₀ (MonoidHom.ker_one :
        (1 : FundamentalGroup X x₀ →* G).ker = ⊤)).toHomeomorph.symm
        ⟨(TauCeti.UniversalCover.subgroupQuotientTopHomeomorph x₀).symm x.val⟩ := by
  rfl

/-- If `π₁(X, x₀)` is trivial, then `ofNormalSubgroup x₀ K` is equivalent to `trivial X` for
every normal subgroup `K`. -/
noncomputable def ofNormalSubgroupEquivTrivialOfSubsingleton [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    [Subsingleton (FundamentalGroup X x₀)]
    (K : Subgroup (FundamentalGroup X x₀)) [K.Normal] :
    Equiv (ofNormalSubgroup x₀ K) (trivial X) :=
  (ofNormalSubgroupEquivOfEq x₀ (Subsingleton.elim K ⊤)).trans
    (ofNormalSubgroupTopEquivTrivial x₀)

/-- Underlying homeomorphism of `GaloisCover.ofNormalSubgroupEquivTrivialOfSubsingleton`. -/
theorem ofNormalSubgroupEquivTrivialOfSubsingleton_toHomeomorph [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    [Subsingleton (FundamentalGroup X x₀)]
    (K : Subgroup (FundamentalGroup X x₀)) [K.Normal] :
    (ofNormalSubgroupEquivTrivialOfSubsingleton x₀ K).toHomeomorph =
      (ofNormalSubgroupEquivOfEq x₀ (Subsingleton.elim K ⊤)).toHomeomorph.trans
        (ofNormalSubgroupTopEquivTrivial x₀).toHomeomorph := by
  rfl

/-- Evaluation of `(ofNormalSubgroupEquivTrivialOfSubsingleton x₀ K).toHomeomorph`. -/
@[simp]
theorem ofNormalSubgroupEquivTrivialOfSubsingleton_toHomeomorph_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    [Subsingleton (FundamentalGroup X x₀)]
    (K : Subgroup (FundamentalGroup X x₀)) [K.Normal]
    (e : (ofNormalSubgroup x₀ K).Carrier) :
    (ofNormalSubgroupEquivTrivialOfSubsingleton x₀ K).toHomeomorph e =
      ⟨TauCeti.UniversalCover.subgroupQuotientTopHomeomorph x₀
        ((ofNormalSubgroupEquivOfEq x₀ (Subsingleton.elim K ⊤)).toHomeomorph e).val⟩ := by
  rfl

/-- Inverse evaluation of `(ofNormalSubgroupEquivTrivialOfSubsingleton x₀ K).toHomeomorph`. -/
@[simp]
theorem ofNormalSubgroupEquivTrivialOfSubsingleton_toHomeomorph_symm_apply
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    (x₀ : X) [Subsingleton (FundamentalGroup X x₀)]
    (K : Subgroup (FundamentalGroup X x₀)) [K.Normal] (x : (trivial X).Carrier) :
    (ofNormalSubgroupEquivTrivialOfSubsingleton x₀ K).toHomeomorph.symm x =
      (ofNormalSubgroupEquivOfEq x₀ (Subsingleton.elim K ⊤)).toHomeomorph.symm
        ⟨(TauCeti.UniversalCover.subgroupQuotientTopHomeomorph x₀).symm x.val⟩ := by
  rfl

/-- If `π₁(X, x₀)` is trivial, then `ofHom x₀ φ` is equivalent to `trivial X` for every
homomorphism `φ : π₁(X, x₀) →* G`. -/
noncomputable def ofHomEquivTrivialOfSubsingleton [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    [Subsingleton (FundamentalGroup X x₀)] {G : Type w} [Group G]
    (φ : FundamentalGroup X x₀ →* G) :
    Equiv (ofHom x₀ φ) (trivial X) :=
  ofNormalSubgroupEquivTrivialOfSubsingleton x₀ φ.ker

/-- Underlying homeomorphism of `GaloisCover.ofHomEquivTrivialOfSubsingleton`. -/
theorem ofHomEquivTrivialOfSubsingleton_toHomeomorph [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    [Subsingleton (FundamentalGroup X x₀)] {G : Type w} [Group G]
    (φ : FundamentalGroup X x₀ →* G) :
    (ofHomEquivTrivialOfSubsingleton x₀ φ).toHomeomorph =
      (ofNormalSubgroupEquivTrivialOfSubsingleton x₀ φ.ker).toHomeomorph := by
  rfl

/-- Evaluation of `(ofHomEquivTrivialOfSubsingleton x₀ φ).toHomeomorph`. -/
@[simp]
theorem ofHomEquivTrivialOfSubsingleton_toHomeomorph_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    [Subsingleton (FundamentalGroup X x₀)] {G : Type w} [Group G]
    (φ : FundamentalGroup X x₀ →* G) (e : (ofHom x₀ φ).Carrier) :
    (ofHomEquivTrivialOfSubsingleton x₀ φ).toHomeomorph e =
      ⟨TauCeti.UniversalCover.subgroupQuotientTopHomeomorph x₀
        ((ofNormalSubgroupEquivOfEq x₀ (Subsingleton.elim φ.ker ⊤)).toHomeomorph e).val⟩ := by
  rfl

/-- Inverse evaluation of `(ofHomEquivTrivialOfSubsingleton x₀ φ).toHomeomorph`. -/
@[simp]
theorem ofHomEquivTrivialOfSubsingleton_toHomeomorph_symm_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    [Subsingleton (FundamentalGroup X x₀)] {G : Type w} [Group G]
    (φ : FundamentalGroup X x₀ →* G) (x : (trivial X).Carrier) :
    (ofHomEquivTrivialOfSubsingleton x₀ φ).toHomeomorph.symm x =
      (ofNormalSubgroupEquivOfEq x₀ (Subsingleton.elim φ.ker ⊤)).toHomeomorph.symm
        ⟨(TauCeti.UniversalCover.subgroupQuotientTopHomeomorph x₀).symm x.val⟩ := by
  rfl

/-! ### Galois correspondence and simply connected base spaces -/

private theorem pathConnectedSpace_of_connected_locallyPathConnected {E : Type u}
    [TopologicalSpace E] [ConnectedSpace E] [LocallyPathConnectedSpace E] :
    PathConnectedSpace E :=
  PathConnectedSpace.of_locallyPathConnectedSpace

private theorem range_eq_of_homeomorph_pointed {E F : Type u} [TopologicalSpace E]
    [TopologicalSpace F] {p : E → X} {q : F → X} (hp : Continuous p) (hq : Continuous q)
    {x₀ : X} {e₀ : E} {f₀ : F} (hpe : p e₀ = x₀) (hqf : q f₀ = x₀)
    (h : E ≃ₜ F) (hcomp : ∀ e, q (h e) = p e) (hbase : h e₀ = f₀) :
    (FundamentalGroup.mapOfEq ⟨p, hp⟩ hpe).range =
      (FundamentalGroup.mapOfEq ⟨q, hq⟩ hqf).range := by
  have hle₁ : (FundamentalGroup.mapOfEq ⟨p, hp⟩ hpe).range ≤
      (FundamentalGroup.mapOfEq ⟨q, hq⟩ hqf).range := by
    rintro γ ⟨α, rfl⟩
    refine ⟨FundamentalGroup.mapOfEq ⟨h, h.continuous⟩ hbase α, ?_⟩
    have hcomp' : (⟨q, hq⟩ : C(F, X)).comp ⟨h, h.continuous⟩ = ⟨p, hp⟩ := by
      ext e
      exact hcomp e
    simpa [hcomp'] using FundamentalGroup.mapOfEq_comp
      (f := (⟨h, h.continuous⟩ : C(E, F))) (g := (⟨q, hq⟩ : C(F, X))) hbase hqf α
  have hbase' : h.symm f₀ = e₀ := by
    rw [← hbase, h.symm_apply_apply]
  have hcomp' : ∀ f, p (h.symm f) = q f :=
    TauCeti.Deck.map_symm_eq_of_map_eq h hcomp
  have hle₂ : (FundamentalGroup.mapOfEq ⟨q, hq⟩ hqf).range ≤
      (FundamentalGroup.mapOfEq ⟨p, hp⟩ hpe).range := by
    rintro γ ⟨β, rfl⟩
    refine ⟨FundamentalGroup.mapOfEq ⟨h.symm, h.symm.continuous⟩ hbase' β, ?_⟩
    have hcomp'' : (⟨p, hp⟩ : C(E, X)).comp ⟨h.symm, h.symm.continuous⟩ = ⟨q, hq⟩ := by
      ext f
      exact hcomp' f
    simpa [hcomp''] using FundamentalGroup.mapOfEq_comp
      (f := (⟨h.symm, h.symm.continuous⟩ : C(F, E))) (g := (⟨p, hp⟩ : C(E, X))) hbase' hpe β
  exact le_antisymm hle₁ hle₂

/-- Over a locally path-connected, path-connected space with trivial fundamental group at `x₀`,
every Galois cover is equivalent to the trivial Galois cover. -/
theorem nonempty_equiv_trivial_of_subsingleton_fundamentalGroup [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (x₀ : X) [Subsingleton (FundamentalGroup X x₀)]
    (C : GaloisCover X) : Nonempty (Equiv C (trivial X)) := by
  have _ : LocallyPathConnectedSpace C.Carrier :=
    C.isCoveringMap_projCarrier.isLocalHomeomorph.locallyPathConnectedSpace
  have _ : PathConnectedSpace C.Carrier :=
    pathConnectedSpace_of_connected_locallyPathConnected
  obtain ⟨e₀, he₀⟩ := C.projCarrier_surjective x₀
  have hrange :
      (FundamentalGroup.mapOfEq ⟨C.projCarrier, C.isCoveringMap_projCarrier.continuous⟩ he₀).range =
        (FundamentalGroup.mapOfEq (⟨id, continuous_id⟩ : C(X, X)) rfl).range :=
    Subsingleton.elim _ _
  let h : C.Carrier ≃ₜ X :=
    IsCoveringMap.totalSpaceHomeomorphOfRangeEq C.isCoveringMap_projCarrier IsCoveringMap.id
      he₀ rfl hrange
  refine ⟨⟨h.trans (ofIsGaloisCoverCarrierHomeomorph (IsGaloisCover.id X)).symm, fun e ↦ ?_⟩⟩
  exact IsCoveringMap.comp_totalSpaceHomeomorphOfRangeEq_apply C.isCoveringMap_projCarrier
    IsCoveringMap.id he₀ rfl hrange e

/-- Over a locally path-connected, simply connected space `X`, every Galois cover is equivalent to
the trivial Galois cover. -/
theorem nonempty_equiv_trivial_of_simplyConnectedSpace [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (C : GaloisCover X) : Nonempty (Equiv C (trivial X)) := by
  have hpc : PathConnectedSpace X := inferInstance
  obtain ⟨x₀⟩ := hpc.nonempty
  have _ : Subsingleton (FundamentalGroup X x₀) :=
    (TauCeti.simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.1 inferInstance).2 x₀
  exact nonempty_equiv_trivial_of_subsingleton_fundamentalGroup x₀ C

/-- Two normal subgroups of `π₁(X, x₀)` produce equivalent Galois covers if and only if they are
equal. -/
theorem nonempty_equiv_ofNormalSubgroup_iff [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X)
    {K₁ K₂ : Subgroup (FundamentalGroup X x₀)} [K₁.Normal] [K₂.Normal] :
    Nonempty (Equiv (ofNormalSubgroup x₀ K₁) (ofNormalSubgroup x₀ K₂)) ↔ K₁ = K₂ := by
  constructor
  · rintro ⟨e⟩
    let e₁ := ofIsGaloisCoverCarrierHomeomorph (isGaloisCover_subgroupQuotientProj x₀ K₁)
    let e₂ := ofIsGaloisCoverCarrierHomeomorph (isGaloisCover_subgroupQuotientProj x₀ K₂)
    let h₀ := e₁.symm.trans (e.toHomeomorph.trans e₂)
    let p₁ := TauCeti.UniversalCover.subgroupQuotientProj x₀ K₁
    let p₂ := TauCeti.UniversalCover.subgroupQuotientProj x₀ K₂
    have hcomp₀ : ∀ y, p₂ (h₀ y) = p₁ y := fun y ↦ by
      change p₂ (e₂ (e.toHomeomorph (e₁.symm y))) = p₁ y
      exact e.proj_comp (e₁.symm y)
    let b₁ := TauCeti.UniversalCover.SubgroupQuotient.basepoint x₀ K₁
    let b₂ := TauCeti.UniversalCover.SubgroupQuotient.basepoint x₀ K₂
    have hb₁ : p₁ b₁ = x₀ := TauCeti.UniversalCover.subgroupQuotientProj_basepoint x₀ K₁
    have hb₂ : p₂ b₂ = x₀ := TauCeti.UniversalCover.subgroupQuotientProj_basepoint x₀ K₂
    have hpe : p₂ (h₀ b₁) = p₂ b₂ := by
      rw [hcomp₀ b₁, hb₁, hb₂]
    obtain ⟨φ, hφ⟩ :=
      (isGaloisCover_subgroupQuotientProj x₀ K₂).exists_deck_apply_eq hpe
    let h := h₀.trans φ.1
    have hcomp : ∀ y, p₂ (h y) = p₁ y := fun y ↦ by
      have hφy : p₂ (φ.1 (h₀ y)) = p₂ (h₀ y) := congrFun (deck.comp_eq φ) (h₀ y)
      exact hφy.trans (hcomp₀ y)
    have hrange := range_eq_of_homeomorph_pointed
      (TauCeti.UniversalCover.continuous_subgroupQuotientProj x₀ K₁)
      (TauCeti.UniversalCover.continuous_subgroupQuotientProj x₀ K₂)
      hb₁ hb₂ h hcomp hφ
    rw [TauCeti.UniversalCover.range_mapOfEq_subgroupQuotientProj x₀ K₁,
      TauCeti.UniversalCover.range_mapOfEq_subgroupQuotientProj x₀ K₂] at hrange
    exact hrange
  · intro h
    exact ⟨ofNormalSubgroupEquivOfEq x₀ h⟩

/-- Every Galois cover over a path-connected, locally path-connected, semilocally simply connected
space `X` is equivalent to `ofNormalSubgroup x₀ K` for some normal subgroup `K ◁ π₁(X, x₀)`. -/
theorem exists_equiv_ofNormalSubgroup [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) (C : GaloisCover X) :
    ∃ (K : Subgroup (FundamentalGroup X x₀)) (_ : K.Normal),
      Nonempty (Equiv C (ofNormalSubgroup x₀ K)) := by
  have _ : LocallyPathConnectedSpace C.Carrier :=
    C.isCoveringMap_projCarrier.isLocalHomeomorph.locallyPathConnectedSpace
  have _ : PathConnectedSpace C.Carrier :=
    pathConnectedSpace_of_connected_locallyPathConnected
  obtain ⟨e₀, he₀⟩ := C.projCarrier_surjective x₀
  let K : Subgroup (FundamentalGroup X x₀) :=
    (FundamentalGroup.mapOfEq ⟨C.projCarrier, C.isCoveringMap_projCarrier.continuous⟩ he₀).range
  have hK : K.Normal :=
    (IsCoveringMap.isRegular_iff_normal_range C.isCoveringMap_projCarrier ⟨e₀, he₀⟩).1
      C.isRegular_projCarrier
  refine ⟨K, hK, ?_⟩
  have _ : LocallyPathConnectedSpace (TauCeti.UniversalCover.SubgroupQuotient x₀ K) :=
    TauCeti.UniversalCover.locallyPathConnectedSpace_subgroupQuotient x₀ K
  have _ : ConnectedSpace (TauCeti.UniversalCover.SubgroupQuotient x₀ K) :=
    (isGaloisCover_subgroupQuotientProj x₀ K).connected
  have _ : PathConnectedSpace (TauCeti.UniversalCover.SubgroupQuotient x₀ K) :=
    pathConnectedSpace_of_connected_locallyPathConnected
  have hrange :
      (FundamentalGroup.mapOfEq ⟨C.projCarrier, C.isCoveringMap_projCarrier.continuous⟩ he₀).range =
        (FundamentalGroup.mapOfEq
          ⟨TauCeti.UniversalCover.subgroupQuotientProj x₀ K,
            TauCeti.UniversalCover.continuous_subgroupQuotientProj x₀ K⟩
          (TauCeti.UniversalCover.subgroupQuotientProj_basepoint x₀ K)).range := by
    rw [TauCeti.UniversalCover.range_mapOfEq_subgroupQuotientProj x₀ K]
  let h : C.Carrier ≃ₜ TauCeti.UniversalCover.SubgroupQuotient x₀ K :=
    IsCoveringMap.totalSpaceHomeomorphOfRangeEq C.isCoveringMap_projCarrier
      (TauCeti.UniversalCover.isCoveringMap_subgroupQuotientProj x₀ K) he₀
      (TauCeti.UniversalCover.subgroupQuotientProj_basepoint x₀ K) hrange
  refine ⟨⟨h.trans (ofIsGaloisCoverCarrierHomeomorph
    (isGaloisCover_subgroupQuotientProj x₀ K)).symm, fun e ↦ ?_⟩⟩
  exact IsCoveringMap.comp_totalSpaceHomeomorphOfRangeEq_apply C.isCoveringMap_projCarrier
    (TauCeti.UniversalCover.isCoveringMap_subgroupQuotientProj x₀ K) he₀
    (TauCeti.UniversalCover.subgroupQuotientProj_basepoint x₀ K) hrange e

/-- The **Galois correspondence** for covering spaces: isomorphism classes of Galois covers of
`X` are in canonical bijection with normal subgroups of `π₁(X, x₀)`. -/
noncomputable def isoClassEquivNormalSubgroup [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    IsoClass X ≃ { K : Subgroup (FundamentalGroup X x₀) // K.Normal } :=
  (_root_.Equiv.ofBijective
    (fun K : { K : Subgroup (FundamentalGroup X x₀) // K.Normal } ↦
      have := K.2
      (ofNormalSubgroup x₀ K.1).isoClass)
    ⟨fun ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ h ↦ by
      have := hK₁
      have := hK₂
      exact Subtype.ext ((nonempty_equiv_ofNormalSubgroup_iff x₀).1 ((isoClass_eq_iff _ _).1 h)),
     fun q ↦ Quotient.inductionOn q fun C ↦ by
      obtain ⟨K, hK, ⟨e⟩⟩ := exists_equiv_ofNormalSubgroup x₀ C
      exact ⟨⟨K, hK⟩, (isoClass_eq_iff _ _).2 ⟨e.symm⟩⟩⟩).symm

/-- Evaluation of `(GaloisCover.isoClassEquivNormalSubgroup x₀).symm`. -/
@[simp]
theorem isoClassEquivNormalSubgroup_symm_apply [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (K : { K : Subgroup (FundamentalGroup X x₀) // K.Normal }) :
    (isoClassEquivNormalSubgroup x₀).symm K =
      @isoClass X _ (@ofNormalSubgroup X _ _ _ _ x₀ K.1 K.2) := by
  rfl

/-- Evaluation of `GaloisCover.isoClassEquivNormalSubgroup` on `ofNormalSubgroup`. -/
@[simp]
theorem isoClassEquivNormalSubgroup_ofNormalSubgroup [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (K : Subgroup (FundamentalGroup X x₀)) [hK : K.Normal] :
    isoClassEquivNormalSubgroup x₀ (ofNormalSubgroup x₀ K).isoClass = ⟨K, hK⟩ :=
  (isoClassEquivNormalSubgroup x₀).apply_symm_apply ⟨K, hK⟩

end

/-! ### Concrete positive and negative witnesses -/

/-- Positive witness: the trivial Galois cover of `ℝ` has trivial Galois group. -/
theorem witness_real_trivial_subsingleton : Subsingleton (trivial ℝ).galoisGroup :=
  subsingleton_galoisGroup_trivial ℝ

/-- Positive witness: every Galois cover of `ℝ` is equivalent to the trivial cover. -/
theorem witness_real_all_equiv_trivial (C : GaloisCover ℝ) : Nonempty (Equiv C (trivial ℝ)) :=
  nonempty_equiv_trivial_of_simplyConnectedSpace C

/-- Positive witness: the universal Galois cover of `Circle` at `1` has Galois group isomorphic
to `Multiplicative ℤ`. -/
@[expose]
noncomputable def circleUniversalGaloisGroupMulEquiv :
    (universal (1 : Circle)).galoisGroup ≃* Multiplicative ℤ :=
  (universalGaloisGroupMulEquiv (1 : Circle)).trans (_root_.Circle.fundamentalGroupMulEquiv 1)

/-- Positive witness: the universal Galois cover of `Circle` has nontrivial, infinite Galois
group. -/
theorem witness_circle_universal_nontrivial_infinite :
    Nontrivial (universal (1 : Circle)).galoisGroup ∧
      Infinite (universal (1 : Circle)).galoisGroup :=
  ⟨circleUniversalGaloisGroupMulEquiv.symm.injective.nontrivial,
    Infinite.of_surjective circleUniversalGaloisGroupMulEquiv
      circleUniversalGaloisGroupMulEquiv.surjective⟩

/-- Negative witness: the Galois cover `ofNormalSubgroup (1 : Circle) ⊥` of the circle is not
equivalent to the trivial cover `trivial Circle`, since their Galois groups are nontrivial (`ℤ`)
and trivial, respectively. -/
theorem witness_circle_ofNormalSubgroup_bot_not_equiv_trivial :
    IsEmpty (Equiv (ofNormalSubgroup (1 : Circle) ⊥) (trivial Circle)) := by
  refine ⟨fun e ↦ ?_⟩
  have htriv : Subsingleton (trivial Circle).galoisGroup :=
    subsingleton_galoisGroup_trivial Circle
  have hsub : Subsingleton (universal (1 : Circle)).galoisGroup :=
    ((ofNormalSubgroupBotEquivUniversal (1 : Circle)).symm.trans
      e).galoisGroupMulEquiv.injective.subsingleton
  exact not_subsingleton_iff_nontrivial.2 witness_circle_universal_nontrivial_infinite.1 hsub

/-- Negative witness at the isomorphism-class level: the isomorphism classes of
`ofNormalSubgroup (1 : Circle) ⊥` and `trivial Circle` are distinct. -/
theorem witness_circle_isoClass_ne :
    (ofNormalSubgroup (1 : Circle) ⊥).isoClass ≠ (trivial Circle).isoClass := by
  intro h
  obtain ⟨e⟩ := (isoClass_eq_iff _ _).1 h
  exact witness_circle_ofNormalSubgroup_bot_not_equiv_trivial.false e

end GaloisCover

end AlgebraicTopology
