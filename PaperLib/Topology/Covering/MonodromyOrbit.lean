module

public import Mathlib.Topology.Covering.Deck
public import TauCeti.Topology.Covering.Monodromy.Transitive

import PaperLib.Topology.Covering.Section
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Data.Fin.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Fiber.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Fiber.Monodromy
import TauCeti.Topology.Covering.Category
import TauCeti.Topology.Covering.Monodromy.Basic
import TauCeti.Topology.Covering.Monodromy.Connected
import TauCeti.Topology.Covering.Monodromy.Full
import TauCeti.Topology.Homotopy.Monodromy.Basic
import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# Fundamental-Groupoid Orbit Decomposition, Deck Equivariance, and Fixed Points of Monodromy

This module develops the orbit, stabilizer, automorphism, and section theory for
fundamental-groupoid actions `F : FundamentalGroupoid X ⥤ Type u` and covering-space monodromy
functors `(TauCeti.CoveringSpace.monodromyFunctor X).obj p`, all proved under standard Lean
axioms.

## Main declarations

* **Orbits, orbit components, and component decomposition**:
  `orbitRel`, `orbitSetoid`, `isFiberwisePretransitive_iff_subsingleton_quotient`,
  `isFiberwiseTransitive_iff_unique_quotient`, `totalOrbitRel`, `totalOrbitSetoid`,
  `OrbitComponent`, `orbitComponentFunctor`, `orbitComponentInclusion`,
  `orbitComponentPretransitive`, `orbitComponentTransitive`,
  `monodromyOrbitDecompositionEquiv`, `monodromy_orbitDecomposition_components`,
  `monodromyOrbitDecompositionNatIso`, and `coveringMonodromyOrbitDecomposition`.
* **Point stabilizers and path conjugation**:
  `pointStabilizer`, `conjAut`, `pointStabilizer_map_eq_conj`, `pointStabilizer_loop_conj`, and
  `pointStabilizer_covering_eq_map_range`.
* **Forgetful and monodromy functor unification**:
  `transitiveToPretransitive_forget_faithful_simp`,
  `transitiveToPretransitiveForgetCompForgetIso`,
  `connectedMonodromyFunctorCompForgetIso`, `transitiveLiftCompForgetIso`,
  `transitiveLiftCompForgetForgetIso`, `transitiveMonodromyFunctor_forget_obj`, and
  `transitiveMonodromyFunctorObjIso`.
* **Deck automorphisms and monodromy equivariance**:
  `coveringAutEquivDeck`, `deckFiberMap`, `monodromyFunctor_autGroup_deckEquivariant`,
  `monodromyFunctor_mapAut_injective`, `monodromyFunctorAutMulEquiv`, and
  `deckEquivMonodromyAut`.
* **Monodromy fixed points and global sections**:
  `MonodromyFixedPoints`, `GlobalActionSections`, `globalActionSectionsEquivFixedPoints`,
  `monodromyFixedPointsGlobalSectionsEquiv`, `monodromy_fixedPoints_globalSections_equiv`, and
  `continuousSectionsEquivGlobalActionSections`.
-/

public section

open CategoryTheory Topology

universe u

namespace PaperLib.Topology.Covering

/-! ### 1. Fundamental-groupoid orbits, stabilizers, and path conjugation -/

section OrbitsAndComponents

variable {X : TopCat.{u}}

/-- Two elements `a, b : F.obj x` lie in the same fiberwise orbit if a loop `γ : x ⟶ x`
maps `a` to `b`. -/
def orbitRel (F : FundamentalGroupoid X ⥤ Type u) (x : FundamentalGroupoid X)
    (a b : F.obj x) : Prop :=
  ∃ γ : x ⟶ x, F.map γ a = b

/-- Unapplied definitional formula for `orbitRel F x`. -/
theorem orbitRel_def (F : FundamentalGroupoid X ⥤ Type u) (x : FundamentalGroupoid X) :
    orbitRel F x = fun a b ↦ ∃ γ : x ⟶ x, F.map γ a = b := by
  unfold orbitRel
  rfl

/-- Characterization of `orbitRel`. -/
theorem orbitRel_iff (F : FundamentalGroupoid X ⥤ Type u) (x : FundamentalGroupoid X)
    (a b : F.obj x) :
    orbitRel F x a b ↔ ∃ γ : x ⟶ x, F.map γ a = b :=
  Iff.rfl

/-- Reflexivity of `orbitRel`. -/
theorem orbitRel_refl (F : FundamentalGroupoid X ⥤ Type u) (x : FundamentalGroupoid X)
    (a : F.obj x) : orbitRel F x a a :=
  ⟨𝟙 x, by rw [F.map_id, types_id_apply]⟩

/-- Symmetry of `orbitRel`, via groupoid inversion `Groupoid.inv`. -/
theorem orbitRel_symm {F : FundamentalGroupoid X ⥤ Type u} {x : FundamentalGroupoid X}
    {a b : F.obj x} (h : orbitRel F x a b) : orbitRel F x b a := by
  obtain ⟨γ, rfl⟩ := h
  exact ⟨Groupoid.inv γ, by rw [← Functor.map_comp_apply, Groupoid.comp_inv, F.map_id,
    types_id_apply]⟩

/-- Transitivity of `orbitRel`, via composition in `FundamentalGroupoid X`. -/
theorem orbitRel_trans {F : FundamentalGroupoid X ⥤ Type u} {x : FundamentalGroupoid X}
    {a b c : F.obj x} (h₁ : orbitRel F x a b) (h₂ : orbitRel F x b c) :
    orbitRel F x a c := by
  obtain ⟨γ, hγ⟩ := h₁
  obtain ⟨δ, hδ⟩ := h₂
  exact ⟨γ ≫ δ, by rw [Functor.map_comp_apply, hγ, hδ]⟩

/-- The fiberwise orbit equivalence relation as a `Setoid` on `F.obj x`. -/
def orbitSetoid (F : FundamentalGroupoid X ⥤ Type u) (x : FundamentalGroupoid X) :
    Setoid (F.obj x) where
  r := orbitRel F x
  iseqv := ⟨orbitRel_refl F x, orbitRel_symm, orbitRel_trans⟩

/-- Membership in `orbitSetoid F x` simplifies to `orbitRel F x`. -/
@[simp]
theorem orbitSetoid_iff (F : FundamentalGroupoid X ⥤ Type u) (x : FundamentalGroupoid X)
    (a b : F.obj x) : (orbitSetoid F x).r a b ↔ orbitRel F x a b :=
  Iff.rfl

/-- Characterization of `TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive` via
`orbitRel`. -/
theorem isFiberwisePretransitive_iff_orbitRel (F : FundamentalGroupoid X ⥤ Type u) :
    TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive X F ↔
      ∀ (x : FundamentalGroupoid X) (a b : F.obj x), orbitRel F x a b :=
  TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive_iff X F

/-- A fundamental-groupoid action is fiberwise pretransitive iff every fiber orbit quotient is a
subsingleton. -/
theorem isFiberwisePretransitive_iff_subsingleton_quotient
    (F : FundamentalGroupoid X ⥤ Type u) :
    TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive X F ↔
      ∀ x : FundamentalGroupoid X, Subsingleton (Quotient (orbitSetoid F x)) := by
  rw [isFiberwisePretransitive_iff_orbitRel]
  refine ⟨fun h x ↦ ⟨Quotient.ind₂ fun a b ↦ Quotient.sound (h x a b)⟩, fun h x a b ↦ ?_⟩
  exact Quotient.exact (@Subsingleton.elim _ (h x) ⟦a⟧ ⟦b⟧)

/-- Characterization of `TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive` via
`orbitRel` and fiber nonemptiness. -/
theorem isFiberwiseTransitive_iff_orbitRel (F : FundamentalGroupoid X ⥤ Type u) :
    TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive X F ↔
      (∀ (x : FundamentalGroupoid X) (a b : F.obj x), orbitRel F x a b) ∧
        ∀ x : FundamentalGroupoid X, Nonempty (F.obj x) := by
  rw [TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive_iff F,
    isFiberwisePretransitive_iff_orbitRel]

/-- A fundamental-groupoid action is fiberwise transitive iff every fiber orbit quotient is
nonempty and subsingleton (admits a `Unique` element). -/
theorem isFiberwiseTransitive_iff_unique_quotient (F : FundamentalGroupoid X ⥤ Type u) :
    TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive X F ↔
      ∀ x : FundamentalGroupoid X, Nonempty (Unique (Quotient (orbitSetoid F x))) := by
  rw [TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive_iff,
    isFiberwisePretransitive_iff_subsingleton_quotient]
  refine ⟨fun ⟨hsub, hne⟩ x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a⟩ := hne x
    exact ⟨{ default := ⟦a⟧, uniq := fun r ↦ @Subsingleton.elim _ (hsub x) r ⟦a⟧ }⟩
  · refine ⟨fun x ↦ ⟨fun a b ↦ ?_⟩, fun x ↦ ?_⟩
    · obtain ⟨u⟩ := h x
      exact (u.uniq a).trans (u.uniq b).symm
    · exact Quotient.inductionOn (h x).some.default fun a ↦ ⟨a⟩

/-- Two pairs `⟨x, a⟩, ⟨y, b⟩ : Σ x, F.obj x` lie in the same orbit component if some path class
`γ : x ⟶ y` carries `a` to `b`. -/
def totalOrbitRel (F : FundamentalGroupoid X ⥤ Type u)
    (p q : Σ x : FundamentalGroupoid X, F.obj x) : Prop :=
  ∃ γ : p.1 ⟶ q.1, F.map γ p.2 = q.2

/-- Characterization of `totalOrbitRel`. -/
theorem totalOrbitRel_iff (F : FundamentalGroupoid X ⥤ Type u)
    (p q : Σ x : FundamentalGroupoid X, F.obj x) :
    totalOrbitRel F p q ↔ ∃ γ : p.1 ⟶ q.1, F.map γ p.2 = q.2 :=
  Iff.rfl

/-- Over the same basepoint, `totalOrbitRel` reduces to `orbitRel`. -/
theorem totalOrbitRel_mk_self_iff (F : FundamentalGroupoid X ⥤ Type u)
    (x : FundamentalGroupoid X) (a b : F.obj x) :
    totalOrbitRel F ⟨x, a⟩ ⟨x, b⟩ ↔ orbitRel F x a b :=
  Iff.rfl

/-- Reflexivity of `totalOrbitRel`. -/
theorem totalOrbitRel_refl (F : FundamentalGroupoid X ⥤ Type u)
    (p : Σ x : FundamentalGroupoid X, F.obj x) : totalOrbitRel F p p :=
  ⟨𝟙 p.1, by rw [F.map_id, types_id_apply]⟩

/-- Symmetry of `totalOrbitRel`. -/
theorem totalOrbitRel_symm {F : FundamentalGroupoid X ⥤ Type u}
    {p q : Σ x : FundamentalGroupoid X, F.obj x} (h : totalOrbitRel F p q) :
    totalOrbitRel F q p := by
  obtain ⟨γ, hγ⟩ := h
  refine ⟨Groupoid.inv γ, ?_⟩
  rw [← hγ, ← Functor.map_comp_apply, Groupoid.comp_inv, F.map_id, types_id_apply]

/-- Transitivity of `totalOrbitRel`. -/
theorem totalOrbitRel_trans {F : FundamentalGroupoid X ⥤ Type u}
    {p q r : Σ x : FundamentalGroupoid X, F.obj x}
    (h₁ : totalOrbitRel F p q) (h₂ : totalOrbitRel F q r) :
    totalOrbitRel F p r := by
  obtain ⟨γ, hγ⟩ := h₁
  obtain ⟨δ, hδ⟩ := h₂
  exact ⟨γ ≫ δ, by rw [Functor.map_comp_apply, hγ, hδ]⟩

/-- The total orbit equivalence relation as a `Setoid` on `Σ x : FundamentalGroupoid X, F.obj x`. -/
def totalOrbitSetoid (F : FundamentalGroupoid X ⥤ Type u) :
    Setoid (Σ x : FundamentalGroupoid X, F.obj x) where
  r := totalOrbitRel F
  iseqv := ⟨totalOrbitRel_refl F, totalOrbitRel_symm, totalOrbitRel_trans⟩

/-- Membership in `totalOrbitSetoid F` simplifies to `totalOrbitRel F`. -/
@[simp]
theorem totalOrbitSetoid_iff (F : FundamentalGroupoid X ⥤ Type u)
    (p q : Σ x : FundamentalGroupoid X, F.obj x) :
    (totalOrbitSetoid F).r p q ↔ totalOrbitRel F p q :=
  Iff.rfl

/-- The type of orbit components of a fundamental-groupoid action `F`. -/
abbrev OrbitComponent (F : FundamentalGroupoid X ⥤ Type u) : Type u :=
  Quotient (totalOrbitSetoid F)

/-- Construct the orbit component of `a : F.obj x`. -/
@[expose] def OrbitComponent.mk (F : FundamentalGroupoid X ⥤ Type u)
    (x : FundamentalGroupoid X) (a : F.obj x) : OrbitComponent F :=
  Quotient.mk (totalOrbitSetoid F) ⟨x, a⟩

/-- Equality of orbit-component constructors holds iff they are related by `totalOrbitRel`. -/
@[simp]
theorem OrbitComponent.mk_eq_mk_iff (F : FundamentalGroupoid X ⥤ Type u)
    {x y : FundamentalGroupoid X} (a : F.obj x) (b : F.obj y) :
    OrbitComponent.mk F x a = OrbitComponent.mk F y b ↔ totalOrbitRel F ⟨x, a⟩ ⟨y, b⟩ :=
  Quotient.eq (r := totalOrbitSetoid F)

/-- Path transport preserves orbit components. -/
@[simp]
theorem OrbitComponent.mk_map (F : FundamentalGroupoid X ⥤ Type u)
    {x y : FundamentalGroupoid X} (γ : x ⟶ y) (a : F.obj x) :
    OrbitComponent.mk F y (F.map γ a) = OrbitComponent.mk F x a :=
  Quotient.sound (totalOrbitRel_symm ⟨γ, rfl⟩)

/-- The component subfunctor of `F` associated to an orbit component `c : OrbitComponent F`. -/
@[expose] def orbitComponentFunctor (F : FundamentalGroupoid X ⥤ Type u)
    (c : OrbitComponent F) : FundamentalGroupoid X ⥤ Type u where
  obj x := { a : F.obj x // OrbitComponent.mk F x a = c }
  map {x y} γ := ↾fun a ↦ ⟨F.map γ a.1, by rw [OrbitComponent.mk_map, a.2]⟩
  map_id x := by ext a; simp
  map_comp {x y z} γ δ := by ext a; simp

/-- Underlying fiber element after path transport in `orbitComponentFunctor`. -/
@[simp]
theorem orbitComponentFunctor_map_apply_val (F : FundamentalGroupoid X ⥤ Type u)
    (c : OrbitComponent F) {x y : FundamentalGroupoid X} (γ : x ⟶ y)
    (a : (orbitComponentFunctor F c).obj x) :
    ((orbitComponentFunctor F c).map γ a).1 = F.map γ a.1 :=
  rfl

/-- Canonical monomorphic inclusion `orbitComponentFunctor F c ⟶ F`. -/
def orbitComponentInclusion (F : FundamentalGroupoid X ⥤ Type u) (c : OrbitComponent F) :
    orbitComponentFunctor F c ⟶ F where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

/-- Evaluation of `orbitComponentInclusion` extracts the underlying fiber element. -/
@[simp]
theorem orbitComponentInclusion_app_apply (F : FundamentalGroupoid X ⥤ Type u)
    (c : OrbitComponent F) (x : FundamentalGroupoid X)
    (a : (orbitComponentFunctor F c).obj x) :
    (orbitComponentInclusion F c).app x a = a.1 := by
  unfold orbitComponentInclusion
  rfl

/-- Every component inclusion `orbitComponentInclusion F c` is a monomorphism. -/
theorem orbitComponentInclusion_mono (F : FundamentalGroupoid X ⥤ Type u)
    (c : OrbitComponent F) : Mono (orbitComponentInclusion F c) := by
  have : ∀ x : FundamentalGroupoid X, Mono ((orbitComponentInclusion F c).app x) := by
    intro x
    rw [mono_iff_injective]
    intro a b h
    exact Subtype.ext (by simpa only [orbitComponentInclusion_app_apply] using h)
  exact NatTrans.mono_of_mono_app (orbitComponentInclusion F c)

/-- Every orbit component subfunctor `orbitComponentFunctor F c` is fiberwise pretransitive. -/
theorem orbitComponentFunctor_isFiberwisePretransitive (F : FundamentalGroupoid X ⥤ Type u)
    (c : OrbitComponent F) :
    TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive X (orbitComponentFunctor F c) := by
  rw [TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive_iff]
  intro x a b
  obtain ⟨γ, hγ⟩ := Quotient.exact (a.2.trans b.2.symm)
  exact ⟨γ, Subtype.ext hγ⟩

/-- Package an orbit component subfunctor as a `TauCeti.PretransitiveFundamentalGroupoidAction`. -/
noncomputable def orbitComponentPretransitive (F : FundamentalGroupoid X ⥤ Type u)
    (c : OrbitComponent F) : TauCeti.PretransitiveFundamentalGroupoidAction X :=
  TauCeti.PretransitiveFundamentalGroupoidAction.mk (orbitComponentFunctor F c)
    (orbitComponentFunctor_isFiberwisePretransitive F c)

/-- Over a path-connected base `X`, every orbit component subfunctor is fiberwise transitive. -/
theorem orbitComponentFunctor_isFiberwiseTransitive [PathConnectedSpace X]
    (F : FundamentalGroupoid X ⥤ Type u) (c : OrbitComponent F) :
    TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive X (orbitComponentFunctor F c) := by
  rw [TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive_iff]
  refine ⟨orbitComponentFunctor_isFiberwisePretransitive F c, fun x ↦ ?_⟩
  refine Quotient.inductionOn c fun ⟨y, b⟩ ↦ ?_
  let γ : y ⟶ x := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y.as x.as)
  exact ⟨⟨F.map γ b, OrbitComponent.mk_map F γ b⟩⟩

/-- Over a path-connected base `X`, package an orbit component subfunctor as a
`TauCeti.TransitiveFundamentalGroupoidAction`. -/
noncomputable def orbitComponentTransitive [PathConnectedSpace X]
    (F : FundamentalGroupoid X ⥤ Type u) (c : OrbitComponent F) :
    TauCeti.TransitiveFundamentalGroupoidAction X :=
  TauCeti.TransitiveFundamentalGroupoidAction.mk (orbitComponentFunctor F c)
    (orbitComponentFunctor_isFiberwiseTransitive F c)

/-- Over a path-connected base `X`, an action is fiberwise pretransitive iff `OrbitComponent F`
is a subsingleton. -/
theorem isFiberwisePretransitive_iff_subsingleton_orbitComponent [PathConnectedSpace X]
    (F : FundamentalGroupoid X ⥤ Type u) :
    TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive X F ↔
      Subsingleton (OrbitComponent F) := by
  rw [TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive_iff]
  constructor
  · intro hF
    refine ⟨Quotient.ind₂ fun ⟨x, a⟩ ⟨y, b⟩ ↦ Quotient.sound ?_⟩
    let γ : x ⟶ y := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x.as y.as)
    obtain ⟨δ, hδ⟩ := hF y (F.map γ a) b
    exact ⟨γ ≫ δ, by rw [Functor.map_comp_apply, hδ]⟩
  · intro hsub x a b
    exact Quotient.exact (@Subsingleton.elim _ hsub
      (OrbitComponent.mk F x a) (OrbitComponent.mk F x b))

/-- Over a path-connected base `X`, a fiberwise transitive action has a unique orbit component. -/
theorem unique_orbitComponent_of_isFiberwiseTransitive [PathConnectedSpace X]
    {F : FundamentalGroupoid X ⥤ Type u}
    (hF : TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive X F) :
    Nonempty (Unique (OrbitComponent F)) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  rw [TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive_iff] at hF
  obtain ⟨a₀⟩ := hF.2 (FundamentalGroupoid.mk x₀)
  have hsub := (isFiberwisePretransitive_iff_subsingleton_orbitComponent F).mp hF.1
  exact ⟨{ default := OrbitComponent.mk F (FundamentalGroupoid.mk x₀) a₀
           uniq := fun c ↦ Subsingleton.elim c _ }⟩

/-- The disjoint union functor `x ↦ Σ c : OrbitComponent F, (orbitComponentFunctor F c).obj x`. -/
@[expose] def orbitDecompositionFunctor (F : FundamentalGroupoid X ⥤ Type u) :
    FundamentalGroupoid X ⥤ Type u where
  obj x := Σ c : OrbitComponent F, (orbitComponentFunctor F c).obj x
  map {x y} γ := ↾Sigma.map id fun c b ↦ (orbitComponentFunctor F c).map γ b
  map_id x := by
    ext ⟨c, b⟩
    · rfl
    · simp [Sigma.map_mk]
  map_comp {x y z} γ δ := by
    ext ⟨c, b⟩
    · rfl
    · simp [Sigma.map_mk]

/-- Fiberwise equivalence decomposing `F.obj x` as the disjoint union over `c : OrbitComponent F`
of the orbit component fibers `(orbitComponentFunctor F c).obj x`. -/
@[expose] def monodromyOrbitDecompositionEquiv (F : FundamentalGroupoid X ⥤ Type u)
    (x : FundamentalGroupoid X) :
    F.obj x ≃ Σ c : OrbitComponent F, (orbitComponentFunctor F c).obj x where
  toFun a := ⟨OrbitComponent.mk F x a, ⟨a, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := fun ⟨c, ⟨a, ha⟩⟩ ↦ by subst ha; rfl

/-- Forward evaluation of `monodromyOrbitDecompositionEquiv`. -/
@[simp]
theorem monodromyOrbitDecompositionEquiv_apply (F : FundamentalGroupoid X ⥤ Type u)
    (x : FundamentalGroupoid X) (a : F.obj x) :
    monodromyOrbitDecompositionEquiv F x a = ⟨OrbitComponent.mk F x a, ⟨a, rfl⟩⟩ :=
  rfl

/-- Inverse evaluation of `monodromyOrbitDecompositionEquiv`. -/
@[simp]
theorem monodromyOrbitDecompositionEquiv_symm_apply
    (F : FundamentalGroupoid X ⥤ Type u) (x : FundamentalGroupoid X)
    (p : Σ c : OrbitComponent F, (orbitComponentFunctor F c).obj x) :
    (monodromyOrbitDecompositionEquiv F x).symm p = p.2.1 :=
  rfl

/-- Naturality of `monodromyOrbitDecompositionEquiv` with respect to path transport
`F.map γ` for all `γ : x ⟶ y`. -/
theorem monodromyOrbitDecompositionEquiv_naturality
    (F : FundamentalGroupoid X ⥤ Type u) {x y : FundamentalGroupoid X} (γ : x ⟶ y)
    (a : F.obj x) :
    monodromyOrbitDecompositionEquiv F y (F.map γ a) =
      Sigma.map id (fun c b ↦ (orbitComponentFunctor F c).map γ b)
        (monodromyOrbitDecompositionEquiv F x a) := by
  rw [monodromyOrbitDecompositionEquiv_apply,
    monodromyOrbitDecompositionEquiv_apply]
  dsimp only [Sigma.map, id_eq]
  refine Sigma.ext (OrbitComponent.mk_map F γ a) ?_
  dsimp only
  exact (Subtype.heq_iff_coe_eq (fun z ↦ by rw [OrbitComponent.mk_map])).mpr rfl

/-- Naturality of `(monodromyOrbitDecompositionEquiv F _).symm` under path transport. -/
theorem monodromyOrbitDecompositionEquiv_symm_naturality
    (F : FundamentalGroupoid X ⥤ Type u) {x y : FundamentalGroupoid X} (γ : x ⟶ y)
    (p : Σ c : OrbitComponent F, (orbitComponentFunctor F c).obj x) :
    (monodromyOrbitDecompositionEquiv F y).symm
        (Sigma.map id (fun c b ↦ (orbitComponentFunctor F c).map γ b) p) =
      F.map γ ((monodromyOrbitDecompositionEquiv F x).symm p) :=
  rfl

/-- **Orbit-Component Decomposition Theorem**: every fundamental-groupoid action `F` decomposes
fiberwise into the disjoint union of its orbit-component subfunctors `orbitComponentFunctor F c`
via `monodromyOrbitDecompositionEquiv F`, naturally with respect to path transport `F.map γ`
and its inverse along all morphisms `γ : x ⟶ y`. -/
theorem monodromy_orbitDecomposition_components (F : FundamentalGroupoid X ⥤ Type u) :
    ∃ e : ∀ x : FundamentalGroupoid X,
        F.obj x ≃ Σ c : OrbitComponent F, (orbitComponentFunctor F c).obj x,
      (∀ x, e x = monodromyOrbitDecompositionEquiv F x) ∧
      (∀ x a, e x a = ⟨OrbitComponent.mk F x a, ⟨a, rfl⟩⟩) ∧
      (∀ {x y : FundamentalGroupoid X} (γ : x ⟶ y) (a : F.obj x),
        e y (F.map γ a) =
          Sigma.map id (fun c b ↦ (orbitComponentFunctor F c).map γ b) (e x a)) ∧
      (∀ {x y : FundamentalGroupoid X} (γ : x ⟶ y)
          (p : Σ c : OrbitComponent F, (orbitComponentFunctor F c).obj x),
        (e y).symm (Sigma.map id (fun c b ↦ (orbitComponentFunctor F c).map γ b) p) =
          F.map γ ((e x).symm p)) :=
  ⟨monodromyOrbitDecompositionEquiv F, fun _ ↦ rfl, fun _ _ ↦ rfl,
    fun γ a ↦ monodromyOrbitDecompositionEquiv_naturality F γ a,
    fun γ p ↦ monodromyOrbitDecompositionEquiv_symm_naturality F γ p⟩

/-- Functorial natural isomorphism `F ≅ orbitDecompositionFunctor F`. -/
noncomputable def monodromyOrbitDecompositionNatIso (F : FundamentalGroupoid X ⥤ Type u) :
    F ≅ orbitDecompositionFunctor F :=
  NatIso.ofComponents (fun x ↦ (monodromyOrbitDecompositionEquiv F x).toIso)
    fun {x y} γ ↦ by
      ext a
      exact monodromyOrbitDecompositionEquiv_naturality F γ a

/-- Specialization of `monodromyOrbitDecompositionEquiv` to a covering space `p`. -/
@[expose] noncomputable def coveringMonodromyOrbitDecomposition
    (p : TauCeti.CoveringSpace X) (x : X) :
    (p.proj ⁻¹' {x}) ≃
      Σ c : OrbitComponent ((TauCeti.CoveringSpace.monodromyFunctor X).obj p),
        (orbitComponentFunctor ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) c).obj
          (FundamentalGroupoid.mk x) :=
  monodromyOrbitDecompositionEquiv ((TauCeti.CoveringSpace.monodromyFunctor X).obj p)
    (FundamentalGroupoid.mk x)

/-- Forward evaluation of `coveringMonodromyOrbitDecomposition`. -/
@[simp]
theorem coveringMonodromyOrbitDecomposition_apply (p : TauCeti.CoveringSpace X) (x : X)
    (e : p.proj ⁻¹' {x}) :
    coveringMonodromyOrbitDecomposition p x e =
      ⟨OrbitComponent.mk ((TauCeti.CoveringSpace.monodromyFunctor X).obj p)
        (FundamentalGroupoid.mk x) e, ⟨e, rfl⟩⟩ :=
  rfl

/-- Inverse evaluation of `coveringMonodromyOrbitDecomposition`. -/
@[simp]
theorem coveringMonodromyOrbitDecomposition_symm_apply (p : TauCeti.CoveringSpace X) (x : X)
    (q : Σ c : OrbitComponent ((TauCeti.CoveringSpace.monodromyFunctor X).obj p),
      (orbitComponentFunctor ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) c).obj
        (FundamentalGroupoid.mk x)) :
    (coveringMonodromyOrbitDecomposition p x).symm q = q.2.1 :=
  rfl

/-- Naturality of `coveringMonodromyOrbitDecomposition` under `p.isCoveringMap_proj.monodromy`. -/
theorem coveringMonodromyOrbitDecomposition_naturality (p : TauCeti.CoveringSpace X)
    {x y : X} (γ : Path.Homotopic.Quotient x y) (e : p.proj ⁻¹' {x}) :
    coveringMonodromyOrbitDecomposition p y (p.isCoveringMap_proj.monodromy γ e) =
      Sigma.map id
        (fun c b ↦
          (orbitComponentFunctor ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) c).map
            (FundamentalGroupoid.fromPath γ) b)
        (coveringMonodromyOrbitDecomposition p x e) :=
  monodromyOrbitDecompositionEquiv_naturality
    ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) (FundamentalGroupoid.fromPath γ) e

end OrbitsAndComponents

section StabilizersAndConjugation

variable {X : TopCat.{u}}

/-- Point stabilizer subgroup of `a : F.obj x` inside `CategoryTheory.Aut x`, respecting
`(γ * δ).asIso.hom = δ.asIso.hom ≫ γ.asIso.hom`. -/
def pointStabilizer (F : FundamentalGroupoid X ⥤ Type u) (x : FundamentalGroupoid X)
    (a : F.obj x) : Subgroup (CategoryTheory.Aut x) where
  carrier := { γ | F.map γ.asIso.hom a = a }
  one_mem' := by change F.map (𝟙 x) a = a; rw [F.map_id, types_id_apply]
  mul_mem' {γ δ} hγ hδ := by
    change F.map (δ.asIso.hom ≫ γ.asIso.hom) a = a
    rw [Functor.map_comp_apply, hδ, hγ]
  inv_mem' {γ} hγ := by
    change F.map γ.asIso.inv a = a
    calc
      F.map γ.asIso.inv a = F.map γ.asIso.inv (F.map γ.asIso.hom a) := by rw [hγ]
      _ = F.map (γ.asIso.hom ≫ γ.asIso.inv) a := (Functor.map_comp_apply F _ _ a).symm
      _ = a := by rw [Iso.hom_inv_id, F.map_id, types_id_apply]

/-- Membership in `pointStabilizer F x a`. -/
@[simp]
theorem mem_pointStabilizer_iff (F : FundamentalGroupoid X ⥤ Type u)
    (x : FundamentalGroupoid X) (a : F.obj x) (γ : CategoryTheory.Aut x) :
    γ ∈ pointStabilizer F x a ↔ F.map γ.asIso.hom a = a :=
  Iff.rfl

/-- Path conjugation isomorphism `CategoryTheory.Aut x ≃* CategoryTheory.Aut y` along
`p : x ⟶ y`. -/
noncomputable def conjAut {x y : FundamentalGroupoid X} (p : x ⟶ y) :
    CategoryTheory.Aut x ≃* CategoryTheory.Aut y :=
  CategoryTheory.Aut.autMulEquivOfIso (CategoryTheory.asIso p)

/-- Underlying isomorphism of `conjAut p γ`. -/
@[simp]
theorem conjAut_apply_asIso {x y : FundamentalGroupoid X} (p : x ⟶ y)
    (γ : CategoryTheory.Aut x) :
    (conjAut p γ).asIso =
      (CategoryTheory.asIso p).symm ≪≫ γ.asIso ≪≫ CategoryTheory.asIso p := by
  unfold conjAut
  rfl

/-- Underlying morphism of `conjAut p γ`. -/
theorem conjAut_apply_hom {x y : FundamentalGroupoid X} (p : x ⟶ y)
    (γ : CategoryTheory.Aut x) :
    (conjAut p γ).asIso.hom = Groupoid.inv p ≫ γ.asIso.hom ≫ p := by
  simp [Groupoid.inv_eq_inv]

/-- Underlying morphism of `(conjAut p).symm δ`. -/
theorem conjAut_symm_apply_hom {x y : FundamentalGroupoid X} (p : x ⟶ y)
    (δ : CategoryTheory.Aut y) :
    ((conjAut p).symm δ).asIso.hom = p ≫ δ.asIso.hom ≫ Groupoid.inv p := by
  simp [conjAut, Groupoid.inv_eq_inv]

/-- Inverting the conjugating path yields the inverse group isomorphism. -/
@[simp]
theorem conjAut_symm {x y : FundamentalGroupoid X} (p : x ⟶ y) :
    (conjAut p).symm = conjAut (Groupoid.inv p) := by
  ext γ; simp [conjAut, Groupoid.inv_eq_inv]

/-- Conjugation along `𝟙 x` is `MulEquiv.refl`. -/
@[simp]
theorem conjAut_id (x : FundamentalGroupoid X) :
    conjAut (𝟙 x) = MulEquiv.refl (CategoryTheory.Aut x) := by
  ext γ; simp [conjAut]

/-- Path conjugation respects composition of paths. -/
theorem conjAut_comp {x y z : FundamentalGroupoid X} (p : x ⟶ y) (q : y ⟶ z) :
    conjAut (p ≫ q) = (conjAut p).trans (conjAut q) := by
  ext γ; simp [conjAut]

/-- For `γ₀ : CategoryTheory.Aut x`, `conjAut γ₀.asIso.hom` equals `MulAut.conj γ₀`. -/
theorem conjAut_asIso_hom_eq_mulAutConj {x : FundamentalGroupoid X}
    (γ₀ : CategoryTheory.Aut x) :
    conjAut γ₀.asIso.hom = MulAut.conj γ₀ := by
  ext γ; simp [conjAut, CategoryTheory.Aut.mul_asIso, CategoryTheory.Aut.inv_asIso]

/-- **Point-Stabilizer Conjugation Theorem**: transporting `a : F.obj x` along `p : x ⟶ y`
conjugates its stabilizer subgroup by `conjAut p`. -/
theorem pointStabilizer_map_eq_conj (F : FundamentalGroupoid X ⥤ Type u)
    {x y : FundamentalGroupoid X} (p : x ⟶ y) (a : F.obj x) :
    pointStabilizer F y (F.map p a) = (pointStabilizer F x a).map (conjAut p).toMonoidHom := by
  ext δ
  rw [mem_pointStabilizer_iff, Subgroup.mem_map_equiv, mem_pointStabilizer_iff,
    conjAut_symm_apply_hom]
  refine ⟨fun hδ ↦ ?_, fun hδ ↦ ?_⟩
  · rw [Functor.map_comp_apply, Functor.map_comp_apply, hδ, ← Functor.map_comp_apply,
      Groupoid.comp_inv, F.map_id, types_id_apply]
  · calc
      F.map δ.asIso.hom (F.map p a) =
          F.map (Groupoid.inv p ≫ p) (F.map δ.asIso.hom (F.map p a)) := by
        rw [Groupoid.inv_comp, F.map_id, types_id_apply]
      _ = F.map p (F.map (p ≫ δ.asIso.hom ≫ Groupoid.inv p) a) := by
        simp only [Functor.map_comp_apply]
      _ = F.map p a := by rw [hδ]

/-- Loop conjugation of point stabilizers: acting by `γ₀ : CategoryTheory.Aut x` conjugates
`pointStabilizer F x a` by `MulAut.conj γ₀`. -/
theorem pointStabilizer_loop_conj (F : FundamentalGroupoid X ⥤ Type u)
    {x : FundamentalGroupoid X} (γ₀ : CategoryTheory.Aut x) (a : F.obj x) :
    pointStabilizer F x (F.map γ₀.asIso.hom a) =
      (pointStabilizer F x a).map (MulAut.conj γ₀).toMonoidHom := by
  rw [← conjAut_asIso_hom_eq_mulAutConj]
  exact pointStabilizer_map_eq_conj F γ₀.asIso.hom a

/-- Canonical isomorphism
`FundamentalGroup X x ≃* CategoryTheory.Aut (FundamentalGroupoid.mk x)`. -/
noncomputable def fundamentalGroupEquivAut (x : X) :
    FundamentalGroup X x ≃* CategoryTheory.Aut (FundamentalGroupoid.mk x) where
  toFun g := .of (CategoryTheory.asIso g.asHom)
  invFun φ := FundamentalGroup.fromArrow φ.asIso.hom
  left_inv g := by ext1; rfl
  right_inv φ := by ext1; ext1; rfl
  map_mul' g h := by ext1; ext1; rfl

/-- Forward morphism evaluation of `fundamentalGroupEquivAut`. -/
@[simp]
theorem fundamentalGroupEquivAut_apply_hom (x : X) (g : FundamentalGroup X x) :
    (fundamentalGroupEquivAut x g).asIso.hom = g.asHom := by
  unfold fundamentalGroupEquivAut; rfl

/-- Inverse evaluation of `fundamentalGroupEquivAut`. -/
@[simp]
theorem fundamentalGroupEquivAut_symm_apply_asHom (x : X)
    (φ : CategoryTheory.Aut (FundamentalGroupoid.mk x)) :
    ((fundamentalGroupEquivAut x).symm φ).asHom = φ.asIso.hom := by
  unfold fundamentalGroupEquivAut; rfl

/-- For a covering space `p`, the point stabilizer of `e : p.proj ⁻¹' {x}` equals the image of
`p⁎ π₁(p, e)` under `fundamentalGroupEquivAut x`. -/
theorem pointStabilizer_covering_eq_map_range (p : TauCeti.CoveringSpace X) (x : X)
    (e : p.proj ⁻¹' {x}) :
    pointStabilizer ((TauCeti.CoveringSpace.monodromyFunctor X).obj p)
        (FundamentalGroupoid.mk x) e =
      (FundamentalGroup.mapOfEq ⟨p.proj.hom, p.isCoveringMap_proj.continuous⟩ e.2).range.map
        (fundamentalGroupEquivAut x).toMonoidHom := by
  ext φ
  rw [mem_pointStabilizer_iff ((TauCeti.CoveringSpace.monodromyFunctor X).obj p)
      (FundamentalGroupoid.mk x) e φ,
    Subgroup.mem_map_equiv]
  change p.isCoveringMap_proj.monodromy φ.asIso.hom e = e ↔ _
  rw [← p.isCoveringMap_proj.monodromy_eq_self_iff_mem_range e]
  rfl

end StabilizersAndConjugation

/-! ### 2. Pretransitive/transitive forgetful and monodromy functor unification -/

section ForgetAndUnification

variable {X : TopCat.{u}}

/-- Faithfulness of `TauCeti.TransitiveFundamentalGroupoidAction.forget X` as an iff lemma. -/
theorem transitiveToPretransitive_forget_faithful_simp
    {F G : TauCeti.TransitiveFundamentalGroupoidAction X} (f g : F ⟶ G) :
    (TauCeti.TransitiveFundamentalGroupoidAction.forget X).map f =
      (TauCeti.TransitiveFundamentalGroupoidAction.forget X).map g ↔ f = g :=
  Functor.map_injective_iff (TauCeti.TransitiveFundamentalGroupoidAction.forget X) f g

/-- Underlying fundamental-groupoid action after forgetting transitivity to pretransitivity. -/
theorem transitiveToPretransitive_forget_obj_obj
    (F : TauCeti.TransitiveFundamentalGroupoidAction X) :
    ((TauCeti.TransitiveFundamentalGroupoidAction.forget X).obj F).obj = F.obj :=
  rfl

/-- Underlying natural transformation after forgetting transitivity to pretransitivity. -/
theorem transitiveToPretransitive_forget_map_hom
    {F G : TauCeti.TransitiveFundamentalGroupoidAction X} (f : F ⟶ G) :
    ((TauCeti.TransitiveFundamentalGroupoidAction.forget X).map f).hom = f.hom :=
  rfl

/-- Faithfulness of `TauCeti.PretransitiveFundamentalGroupoidAction.forget X`. -/
theorem pretransitive_forget_faithful_iff
    {F G : TauCeti.PretransitiveFundamentalGroupoidAction X} (f g : F ⟶ G) :
    (TauCeti.PretransitiveFundamentalGroupoidAction.forget X).map f =
      (TauCeti.PretransitiveFundamentalGroupoidAction.forget X).map g ↔ f = g :=
  Functor.map_injective_iff (TauCeti.PretransitiveFundamentalGroupoidAction.forget X) f g

/-- Unifying natural isomorphism identifying the composite forgetful functor from transitive
actions with the full subcategory inclusion `ObjectProperty.ι`. -/
noncomputable def transitiveToPretransitiveForgetCompForgetIso (X : TopCat.{u}) :
    TauCeti.TransitiveFundamentalGroupoidAction.forget X ⋙
        TauCeti.PretransitiveFundamentalGroupoidAction.forget X ≅
      ObjectProperty.ι (TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive X) :=
  ObjectProperty.ιOfLECompιIso (TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive_le X)

/-- Unifying natural isomorphism between `ConnectedCoveringSpace.monodromyFunctor X` and
`ConnectedCoveringSpace.forget X ⋙ CoveringSpace.monodromyFunctor X`. -/
noncomputable def connectedMonodromyFunctorCompForgetIso (X : TopCat.{u})
    [LocallyPathConnectedSpace X] :
    TauCeti.ConnectedCoveringSpace.monodromyFunctor X ⋙
        TauCeti.PretransitiveFundamentalGroupoidAction.forget X ≅
      TauCeti.ConnectedCoveringSpace.forget X ⋙ TauCeti.CoveringSpace.monodromyFunctor X :=
  TauCeti.ConnectedCoveringSpace.monodromyFunctorCompForgetIso

/-- Natural isomorphism triangle lifting `ConnectedCoveringSpace.forget X ⋙
CoveringSpace.monodromyFunctor X` through transitive actions to pretransitive actions. -/
noncomputable def transitiveLiftCompForgetIso (X : TopCat.{u})
    [LocallyPathConnectedSpace X] [PathConnectedSpace X] :
    ObjectProperty.lift (TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive X)
        (TauCeti.ConnectedCoveringSpace.forget X ⋙ TauCeti.CoveringSpace.monodromyFunctor X)
        TauCeti.ConnectedCoveringSpace.monodromy_isFiberwiseTransitive ⋙
        TauCeti.TransitiveFundamentalGroupoidAction.forget X ≅
      ObjectProperty.lift (TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive X)
        (TauCeti.ConnectedCoveringSpace.forget X ⋙ TauCeti.CoveringSpace.monodromyFunctor X)
        TauCeti.ConnectedCoveringSpace.monodromy_isFiberwisePretransitive :=
  ObjectProperty.liftCompιOfLEIso
    (TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive X)
    (TauCeti.ConnectedCoveringSpace.forget X ⋙ TauCeti.CoveringSpace.monodromyFunctor X)
    TauCeti.ConnectedCoveringSpace.monodromy_isFiberwiseTransitive
    (TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive_le X)

/-- Unifying the transitive lift with `CoveringSpace.monodromyFunctor X` via the two forgetful
functors. -/
noncomputable def transitiveLiftCompForgetForgetIso (X : TopCat.{u})
    [LocallyPathConnectedSpace X] [PathConnectedSpace X] :
    ObjectProperty.lift (TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive X)
        (TauCeti.ConnectedCoveringSpace.forget X ⋙ TauCeti.CoveringSpace.monodromyFunctor X)
        TauCeti.ConnectedCoveringSpace.monodromy_isFiberwiseTransitive ⋙
        TauCeti.TransitiveFundamentalGroupoidAction.forget X ⋙
        TauCeti.PretransitiveFundamentalGroupoidAction.forget X ≅
      TauCeti.ConnectedCoveringSpace.forget X ⋙ TauCeti.CoveringSpace.monodromyFunctor X :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (transitiveLiftCompForgetIso X)
      (TauCeti.PretransitiveFundamentalGroupoidAction.forget X) ≪≫
    ObjectProperty.liftCompιIso _ _ _

/-- On every connected cover `p`, forgetting transitivity on
`ConnectedCoveringSpace.transitiveMonodromyFunctor X` equals
`(ConnectedCoveringSpace.monodromyFunctor X).obj p`. -/
theorem transitiveMonodromyFunctor_forget_obj [LocallyPathConnectedSpace X]
    [PathConnectedSpace X] (p : TauCeti.ConnectedCoveringSpace X) :
    (TauCeti.TransitiveFundamentalGroupoidAction.forget X).obj
        ((TauCeti.ConnectedCoveringSpace.transitiveMonodromyFunctor X).obj p) =
      (TauCeti.ConnectedCoveringSpace.monodromyFunctor X).obj p := by
  have hobj :
      ((TauCeti.TransitiveFundamentalGroupoidAction.forget X).obj
          ((TauCeti.ConnectedCoveringSpace.transitiveMonodromyFunctor X).obj p)).obj =
        ((TauCeti.ConnectedCoveringSpace.monodromyFunctor X).obj p).obj := by
    rw [transitiveToPretransitive_forget_obj_obj,
      TauCeti.ConnectedCoveringSpace.transitiveMonodromyFunctor_obj_obj,
      TauCeti.ConnectedCoveringSpace.monodromyFunctor_obj_obj]
  rcases h1 : (TauCeti.TransitiveFundamentalGroupoidAction.forget X).obj
      ((TauCeti.ConnectedCoveringSpace.transitiveMonodromyFunctor X).obj p) with ⟨F, hF⟩
  rcases h2 : (TauCeti.ConnectedCoveringSpace.monodromyFunctor X).obj p with ⟨G, hG⟩
  rw [h1, h2] at hobj
  dsimp only at hobj
  subst hobj
  rfl

/-- Canonical object-level isomorphism unifying `transitiveMonodromyFunctor X`,
`ConnectedCoveringSpace.monodromyFunctor X`, and `CoveringSpace.monodromyFunctor X`. -/
noncomputable def transitiveMonodromyFunctorObjIso [LocallyPathConnectedSpace X]
    [PathConnectedSpace X] (p : TauCeti.ConnectedCoveringSpace X) :
    (TauCeti.PretransitiveFundamentalGroupoidAction.forget X).obj
        ((TauCeti.TransitiveFundamentalGroupoidAction.forget X).obj
          ((TauCeti.ConnectedCoveringSpace.transitiveMonodromyFunctor X).obj p)) ≅
      (TauCeti.CoveringSpace.monodromyFunctor X).obj
        ((TauCeti.ConnectedCoveringSpace.forget X).obj p) :=
  eqToIso (TauCeti.ConnectedCoveringSpace.transitiveMonodromyFunctor_obj_obj p)

/-- Faithfulness of `ConnectedCoveringSpace.transitiveMonodromyFunctor X`. -/
theorem transitiveMonodromyFunctor_map_injective_iff [LocallyPathConnectedSpace X]
    [PathConnectedSpace X] {p q : TauCeti.ConnectedCoveringSpace X} (f g : p ⟶ q) :
    (TauCeti.ConnectedCoveringSpace.transitiveMonodromyFunctor X).map f =
      (TauCeti.ConnectedCoveringSpace.transitiveMonodromyFunctor X).map g ↔ f = g :=
  Functor.map_injective_iff (TauCeti.ConnectedCoveringSpace.transitiveMonodromyFunctor X) f g

/-- Faithfulness of `ConnectedCoveringSpace.monodromyFunctor X`. -/
theorem connectedMonodromyFunctor_map_injective_iff [LocallyPathConnectedSpace X]
    {p q : TauCeti.ConnectedCoveringSpace X} (f g : p ⟶ q) :
    (TauCeti.ConnectedCoveringSpace.monodromyFunctor X).map f =
      (TauCeti.ConnectedCoveringSpace.monodromyFunctor X).map g ↔ f = g :=
  Functor.map_injective_iff (TauCeti.ConnectedCoveringSpace.monodromyFunctor X) f g

end ForgetAndUnification

/-! ### 3. Deck automorphisms and monodromy equivariance -/

section DeckAndAut

variable {X : TopCat.{u}}

/-- Canonical group isomorphism `CategoryTheory.Aut p ≃* deck p.proj` matching composition order. -/
def coveringAutEquivDeck (p : TauCeti.CoveringSpace X) :
    CategoryTheory.Aut p ≃* deck p.proj where
  toFun φ :=
    ⟨TopCat.homeoOfIso ((TauCeti.CoveringSpace.totalSpace X).mapIso φ.asIso),
      TauCeti.CoveringSpace.proj_hom_comp_hom_left_hom φ.asIso.hom⟩
  invFun d :=
    .of (TauCeti.CoveringSpace.isoMk (TopCat.isoOfHomeo (d : (p : TopCat) ≃ₜ (p : TopCat)))
      (by ext e; exact congr_fun d.2 e))
  left_inv φ := by
    apply CategoryTheory.Aut.ext; apply Iso.ext; apply ObjectProperty.hom_ext
    apply CategoryTheory.Over.OverMorphism.ext; apply TopCat.hom_ext; ext e; simp
  right_inv d := by ext e; simp
  map_mul' _ _ := by ext e; rfl

/-- Forward evaluation of `coveringAutEquivDeck`. -/
@[simp]
theorem coveringAutEquivDeck_apply_coe (p : TauCeti.CoveringSpace X)
    (φ : CategoryTheory.Aut p) (e : (p : TopCat)) :
    ((coveringAutEquivDeck p φ : (p : TopCat) ≃ₜ (p : TopCat)) e) = φ.asIso.hom.hom.left e := by
  unfold coveringAutEquivDeck; rfl

/-- Inverse-homeomorphism evaluation of `coveringAutEquivDeck`. -/
@[simp]
theorem coveringAutEquivDeck_apply_symm_coe (p : TauCeti.CoveringSpace X)
    (φ : CategoryTheory.Aut p) (e : (p : TopCat)) :
    ((coveringAutEquivDeck p φ : (p : TopCat) ≃ₜ (p : TopCat)).symm e) =
      φ.asIso.inv.hom.left e := by
  unfold coveringAutEquivDeck; rfl

/-- Forward map of `(coveringAutEquivDeck p).symm d`. -/
@[simp]
theorem coveringAutEquivDeck_symm_apply_coe (p : TauCeti.CoveringSpace X)
    (d : deck p.proj) (e : (p : TopCat)) :
    ((coveringAutEquivDeck p).symm d).asIso.hom.hom.left e =
      (d : (p : TopCat) ≃ₜ (p : TopCat)) e := by
  unfold coveringAutEquivDeck; simp

/-- Inverse map of `(coveringAutEquivDeck p).symm d`. -/
@[simp]
theorem coveringAutEquivDeck_symm_apply_inv_coe (p : TauCeti.CoveringSpace X)
    (d : deck p.proj) (e : (p : TopCat)) :
    ((coveringAutEquivDeck p).symm d).asIso.inv.hom.left e =
      (d : (p : TopCat) ≃ₜ (p : TopCat)).symm e := by
  unfold coveringAutEquivDeck; simp

/-- Fiberwise action of a deck transformation `d : deck p.proj` on `p.proj ⁻¹' {x}`. -/
def deckFiberMap (p : TauCeti.CoveringSpace X) (d : deck p.proj) (x : X)
    (e : p.proj ⁻¹' {x}) : p.proj ⁻¹' {x} :=
  ⟨(d : (p : TopCat) ≃ₜ (p : TopCat)) e.1, (deck.proj_smul d e.1).trans e.2⟩

/-- Total-space coordinate of `deckFiberMap`. -/
@[simp]
theorem deckFiberMap_coe (p : TauCeti.CoveringSpace X) (d : deck p.proj) (x : X)
    (e : p.proj ⁻¹' {x}) :
    (deckFiberMap p d x e : (p : TopCat)) = (d : (p : TopCat) ≃ₜ (p : TopCat)) e.1 := by
  unfold deckFiberMap; rfl

/-- On each fiber, `(CoveringSpace.monodromyFunctor X).map φ.asIso.hom` acts as
`deckFiberMap p (coveringAutEquivDeck p φ) x`. -/
theorem monodromyFunctor_autGroup_app_eq_deckFiberMap (p : TauCeti.CoveringSpace X)
    (φ : CategoryTheory.Aut p) (x : X) (e : p.proj ⁻¹' {x}) :
    ((TauCeti.CoveringSpace.monodromyFunctor X).map φ.asIso.hom).app
        (FundamentalGroupoid.mk x) e =
      deckFiberMap p (coveringAutEquivDeck p φ) x e := by
  apply Subtype.ext
  have h1 :
      ((TauCeti.CoveringSpace.monodromyFunctor X).map φ.asIso.hom).app
          (FundamentalGroupoid.mk x) e =
        Function.fiberMap φ.asIso.hom.hom.left
          (TauCeti.CoveringSpace.proj_hom_comp_hom_left_hom φ.asIso.hom) x e := by
    rw [TauCeti.CoveringSpace.monodromyFunctor_map_app]
    rfl
  rw [h1, Function.fiberMap_apply_coe, deckFiberMap_coe, coveringAutEquivDeck_apply_coe]

/-- **Deck-Equivariance of Monodromy Automorphisms**: every automorphism `φ : CategoryTheory.Aut p`
acts equivariantly on fibers via `(TauCeti.CoveringSpace.monodromyFunctor X).map φ.asIso.hom`
with respect to path transport along any `γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y`,
matching the deck-transformation action `coveringAutEquivDeck p φ`. -/
theorem monodromyFunctor_autGroup_deckEquivariant (p : TauCeti.CoveringSpace X)
    (φ : CategoryTheory.Aut p) {x y : X}
    (γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) (e : p.proj ⁻¹' {x}) :
    ((TauCeti.CoveringSpace.monodromyFunctor X).map φ.asIso.hom).app
        (FundamentalGroupoid.mk y)
        (((TauCeti.CoveringSpace.monodromyFunctor X).obj p).map γ e) =
      ((TauCeti.CoveringSpace.monodromyFunctor X).obj p).map γ
        (deckFiberMap p (coveringAutEquivDeck p φ) x e) := by
  let ey : p.proj ⁻¹' {y} := ((TauCeti.CoveringSpace.monodromyFunctor X).obj p).map γ e
  have h1 := monodromyFunctor_autGroup_app_eq_deckFiberMap p φ y ey
  have hsmul : ∀ (z : X) (u : p.proj ⁻¹' {z}),
      deckFiberMap p (coveringAutEquivDeck p φ) z u = coveringAutEquivDeck p φ • u := fun z u ↦
    Subtype.ext ((deckFiberMap_coe p (coveringAutEquivDeck p φ) z u).trans
      (deck.fiber_smul_coe (coveringAutEquivDeck p φ) u).symm)
  refine h1.trans ?_
  rw [hsmul y ey, hsmul x e]
  exact (TauCeti.Deck.monodromy_smul p.isCoveringMap_proj γ
    (coveringAutEquivDeck p φ) e).symm

/-- Naturality formulation of `monodromyFunctor_autGroup_deckEquivariant`. -/
theorem monodromyFunctor_autGroup_naturality (p : TauCeti.CoveringSpace X)
    (φ : CategoryTheory.Aut p) {x y : X}
    (γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) (e : p.proj ⁻¹' {x}) :
    ((TauCeti.CoveringSpace.monodromyFunctor X).map φ.asIso.hom).app
        (FundamentalGroupoid.mk y)
        (((TauCeti.CoveringSpace.monodromyFunctor X).obj p).map γ e) =
      ((TauCeti.CoveringSpace.monodromyFunctor X).obj p).map γ
        (((TauCeti.CoveringSpace.monodromyFunctor X).map φ.asIso.hom).app
          (FundamentalGroupoid.mk x) e) := by
  refine (monodromyFunctor_autGroup_deckEquivariant p φ γ e).trans ?_
  congr 1
  exact (monodromyFunctor_autGroup_app_eq_deckFiberMap p φ x e).symm

/-- Deck-transformation equivariance with respect to monodromy transport for `d : deck p.proj`. -/
theorem monodromyFunctor_deck_equivariant (p : TauCeti.CoveringSpace X) (d : deck p.proj)
    {x y : X} (γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) (e : p.proj ⁻¹' {x}) :
    ((TauCeti.CoveringSpace.monodromyFunctor X).map
        ((coveringAutEquivDeck p).symm d).asIso.hom).app (FundamentalGroupoid.mk y)
        (((TauCeti.CoveringSpace.monodromyFunctor X).obj p).map γ e) =
      ((TauCeti.CoveringSpace.monodromyFunctor X).obj p).map γ (deckFiberMap p d x e) := by
  simpa only [MulEquiv.apply_symm_apply] using
    monodromyFunctor_autGroup_deckEquivariant p ((coveringAutEquivDeck p).symm d) γ e

/-- Over any base `X`, monodromy induces an injective homomorphism on `CategoryTheory.Aut p`. -/
theorem monodromyFunctor_mapAut_injective (p : TauCeti.CoveringSpace X) :
    Function.Injective
      (CategoryTheory.Functor.mapAut p (TauCeti.CoveringSpace.monodromyFunctor X)) := by
  intro φ ψ h
  exact CategoryTheory.Aut.ext (Iso.ext ((TauCeti.CoveringSpace.monodromyFunctor X).map_injective
    (congrArg (fun α ↦ α.asIso.hom) h)))

/-- Over a locally path-connected base `X`, monodromy induces a group isomorphism
`CategoryTheory.Aut p ≃* CategoryTheory.Aut ((TauCeti.CoveringSpace.monodromyFunctor X).obj p)`. -/
noncomputable def monodromyFunctorAutMulEquiv [LocallyPathConnectedSpace X]
    (p : TauCeti.CoveringSpace X) :
    CategoryTheory.Aut p ≃*
      CategoryTheory.Aut ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (TauCeti.CoveringSpace.monodromyFunctor X)).autMulEquivOfFullyFaithful p

/-- Evaluation of `monodromyFunctorAutMulEquiv`. -/
@[simp]
theorem monodromyFunctorAutMulEquiv_apply [LocallyPathConnectedSpace X]
    (p : TauCeti.CoveringSpace X) (φ : CategoryTheory.Aut p) :
    monodromyFunctorAutMulEquiv p φ =
      CategoryTheory.Functor.mapAut p (TauCeti.CoveringSpace.monodromyFunctor X) φ := by
  unfold monodromyFunctorAutMulEquiv; rfl

/-- Over a locally path-connected base `X`, `deck p.proj` is isomorphic to
`CategoryTheory.Aut ((TauCeti.CoveringSpace.monodromyFunctor X).obj p)`. -/
noncomputable def deckEquivMonodromyAut [LocallyPathConnectedSpace X]
    (p : TauCeti.CoveringSpace X) :
    deck p.proj ≃*
      CategoryTheory.Aut ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) :=
  (coveringAutEquivDeck p).symm.trans (monodromyFunctorAutMulEquiv p)

end DeckAndAut

/-! ### 4. Monodromy-invariant fiber elements and global continuous sections -/

section FixedPointsAndGlobalSections

variable {X : TopCat.{u}}

/-- Fiber elements of `F` over `x₀` fixed by every loop at `x₀` in `FundamentalGroupoid X`. -/
@[ext]
structure MonodromyFixedPoints (F : FundamentalGroupoid X ⥤ Type u) (x₀ : X) : Type u where
  /-- The underlying fiber element over `x₀`. -/
  val : F.obj (FundamentalGroupoid.mk x₀)
  /-- Invariance under all loops at `x₀` in the fundamental groupoid. -/
  fixed : ∀ γ : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀, F.map γ val = val

/-- Global sections of `F : FundamentalGroupoid X ⥤ Type u` compatible with path transport. -/
@[ext]
structure GlobalActionSections (F : FundamentalGroupoid X ⥤ Type u) : Type u where
  /-- Fiber element selected over each object of the fundamental groupoid. -/
  toFun : ∀ x : FundamentalGroupoid X, F.obj x
  /-- Compatibility with path transport along every morphism. -/
  map_eq : ∀ {x y : FundamentalGroupoid X} (γ : x ⟶ y), F.map γ (toFun x) = toFun y

/-- Coercion of `GlobalActionSections F` to its underlying dependent function. -/
instance instCoeFunGlobalActionSections (F : FundamentalGroupoid X ⥤ Type u) :
    CoeFun (GlobalActionSections F) (fun _ ↦ ∀ x : FundamentalGroupoid X, F.obj x) where
  coe s := s.toFun

/-- Pointwise evaluation of a constructed `GlobalActionSections`. -/
@[simp]
theorem GlobalActionSections.coe_mk (F : FundamentalGroupoid X ⥤ Type u)
    (f : ∀ x : FundamentalGroupoid X, F.obj x)
    (hf : ∀ {x y : FundamentalGroupoid X} (γ : x ⟶ y), F.map γ (f x) = f y)
    (x : FundamentalGroupoid X) :
    ({ toFun := f, map_eq := hf } : GlobalActionSections F) x = f x :=
  rfl

/-- Canonical equivalence between `GlobalActionSections F` and `F.sections`. -/
def globalActionSectionsEquivFunctorSections (F : FundamentalGroupoid X ⥤ Type u) :
    GlobalActionSections F ≃ F.sections where
  toFun s := ⟨s.toFun, fun γ ↦ s.map_eq γ⟩
  invFun s := ⟨s.1, fun γ ↦ F.sections_property s γ⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over a path-connected base `X`, evaluation at `x₀` identifies `GlobalActionSections F` with
`MonodromyFixedPoints F x₀`. -/
noncomputable def globalActionSectionsEquivFixedPoints [PathConnectedSpace X]
    (F : FundamentalGroupoid X ⥤ Type u) (x₀ : X) :
    GlobalActionSections F ≃ MonodromyFixedPoints F x₀ where
  toFun s := ⟨s (FundamentalGroupoid.mk x₀), fun γ ↦ s.map_eq γ⟩
  invFun a :=
    { toFun := fun x ↦
        F.map (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x.as)) a.val
      map_eq := fun {x y} γ ↦ by
        let px : FundamentalGroupoid.mk x₀ ⟶ x :=
          Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x.as)
        let py : FundamentalGroupoid.mk x₀ ⟶ y :=
          Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y.as)
        have hloop := a.fixed (px ≫ γ ≫ Groupoid.inv py)
        calc
          F.map γ (F.map px a.val) = F.map (px ≫ γ) a.val :=
            (Functor.map_comp_apply F px γ a.val).symm
          _ = F.map (px ≫ γ ≫ (Groupoid.inv py ≫ py)) a.val := by
            rw [Groupoid.inv_comp, Category.comp_id]
          _ = F.map py (F.map (px ≫ γ ≫ Groupoid.inv py) a.val) := by
            simp only [Functor.map_comp_apply]
          _ = F.map py a.val := by rw [hloop] }
  left_inv s := by
    ext x
    exact s.map_eq (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x.as))
  right_inv a := by
    ext
    exact a.fixed (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x₀))

/-- Forward evaluation of `globalActionSectionsEquivFixedPoints`. -/
@[simp]
theorem globalActionSectionsEquivFixedPoints_apply_val [PathConnectedSpace X]
    (F : FundamentalGroupoid X ⥤ Type u) (x₀ : X) (s : GlobalActionSections F) :
    (globalActionSectionsEquivFixedPoints F x₀ s).val = s (FundamentalGroupoid.mk x₀) := by
  unfold globalActionSectionsEquivFixedPoints; rfl

/-- Basepoint evaluation of the inverse of `globalActionSectionsEquivFixedPoints`. -/
@[simp]
theorem globalActionSectionsEquivFixedPoints_symm_apply_base [PathConnectedSpace X]
    (F : FundamentalGroupoid X ⥤ Type u) (x₀ : X) (a : MonodromyFixedPoints F x₀) :
    (globalActionSectionsEquivFixedPoints F x₀).symm a (FundamentalGroupoid.mk x₀) = a.val :=
  a.fixed _

/-- Value of `(globalActionSectionsEquivFixedPoints F x₀).symm a` at `y` equals transport along
any path `γ : FundamentalGroupoid.mk x₀ ⟶ y`. -/
theorem globalActionSectionsEquivFixedPoints_symm_apply_path [PathConnectedSpace X]
    (F : FundamentalGroupoid X ⥤ Type u) (x₀ : X) (a : MonodromyFixedPoints F x₀)
    {y : FundamentalGroupoid X} (γ : FundamentalGroupoid.mk x₀ ⟶ y) :
    (globalActionSectionsEquivFixedPoints F x₀).symm a y = F.map γ a.val := by
  have h := ((globalActionSectionsEquivFixedPoints F x₀).symm a).map_eq γ
  rw [globalActionSectionsEquivFixedPoints_symm_apply_base] at h
  exact h.symm

/-- Equivalence between `MulAction.fixedPoints` of the fundamental-group monodromy action on
`p.proj ⁻¹' {x₀}` and
`MonodromyFixedPoints ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) x₀`. -/
def coveringFixedPointsEquivMonodromyFixedPoints (p : TauCeti.CoveringSpace X) (x₀ : X) :
    @MulAction.fixedPoints (FundamentalGroup X x₀) (p.proj ⁻¹' {x₀}) _
        (p.isCoveringMap_proj.fundamentalGroupMulAction x₀) ≃
      MonodromyFixedPoints ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) x₀ where
  toFun f := ⟨f.1, fun γ ↦ f.2 (FundamentalGroup.fromArrow γ)⟩
  invFun a := ⟨a.val, fun g ↦ a.fixed g.asHom⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `coveringFixedPointsEquivMonodromyFixedPoints`. -/
@[simp]
theorem coveringFixedPointsEquivMonodromyFixedPoints_apply_val
    (p : TauCeti.CoveringSpace X) (x₀ : X)
    (f : @MulAction.fixedPoints (FundamentalGroup X x₀) (p.proj ⁻¹' {x₀}) _
      (p.isCoveringMap_proj.fundamentalGroupMulAction x₀)) :
    (coveringFixedPointsEquivMonodromyFixedPoints p x₀ f).val = f.1 := by
  unfold coveringFixedPointsEquivMonodromyFixedPoints; rfl

/-- Inverse evaluation of `coveringFixedPointsEquivMonodromyFixedPoints`. -/
@[simp]
theorem coveringFixedPointsEquivMonodromyFixedPoints_symm_apply_val
    (p : TauCeti.CoveringSpace X) (x₀ : X)
    (a : MonodromyFixedPoints ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) x₀) :
    ((coveringFixedPointsEquivMonodromyFixedPoints p x₀).symm a).1 = a.val := by
  unfold coveringFixedPointsEquivMonodromyFixedPoints; rfl

/-- **Global Continuous Sections ↔ Monodromy-Invariant Fiber Points**: over a path-connected,
locally path-connected base `X`, evaluation at `x₀` identifies continuous global sections of `p`
with fixed points of `(TauCeti.CoveringSpace.monodromyFunctor X).obj p` at `x₀`. -/
noncomputable def monodromyFixedPointsGlobalSectionsEquiv
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (p : TauCeti.CoveringSpace X) (x₀ : X) :
    { s : C(X, (p : TopCat)) // ∀ x, p.proj (s x) = x } ≃
      MonodromyFixedPoints ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) x₀ :=
  (p.isCoveringMap_proj.sectionEquivFixedPoints x₀).trans
    (coveringFixedPointsEquivMonodromyFixedPoints p x₀)

/-- Total-space basepoint evaluation of `monodromyFixedPointsGlobalSectionsEquiv`. -/
@[simp]
theorem monodromyFixedPointsGlobalSectionsEquiv_apply_val
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (p : TauCeti.CoveringSpace X) (x₀ : X)
    (s : { s : C(X, (p : TopCat)) // ∀ x, p.proj (s x) = x }) :
    ((monodromyFixedPointsGlobalSectionsEquiv p x₀ s).val : p.proj ⁻¹' {x₀}).1 = s.1 x₀ := by
  unfold monodromyFixedPointsGlobalSectionsEquiv; simp

/-- Basepoint evaluation of `(monodromyFixedPointsGlobalSectionsEquiv p x₀).symm`. -/
@[simp]
theorem monodromyFixedPointsGlobalSectionsEquiv_symm_apply_base
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (p : TauCeti.CoveringSpace X) (x₀ : X)
    (a : MonodromyFixedPoints ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) x₀) :
    ((monodromyFixedPointsGlobalSectionsEquiv p x₀).symm a).1 x₀ =
      (a.val : p.proj ⁻¹' {x₀}).1 := by
  unfold monodromyFixedPointsGlobalSectionsEquiv; simp

/-- A continuous global section of `p` defines a `GlobalActionSections` of its monodromy. -/
def continuousSectionsToGlobalActionSections (p : TauCeti.CoveringSpace X)
    (s : { s : C(X, (p : TopCat)) // ∀ x, p.proj (s x) = x }) :
    GlobalActionSections ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) where
  toFun x := ⟨s.1 x.as, s.2 x.as⟩
  map_eq γ := p.isCoveringMap_proj.monodromy_section s.1.continuous (fun z ↦ s.2 z) γ

/-- Over a path-connected, locally path-connected base `X`, continuous global sections of `p` are
equivalent to `GlobalActionSections ((TauCeti.CoveringSpace.monodromyFunctor X).obj p)`. -/
noncomputable def continuousSectionsEquivGlobalActionSections
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (p : TauCeti.CoveringSpace X) :
    { s : C(X, (p : TopCat)) // ∀ x, p.proj (s x) = x } ≃
      GlobalActionSections ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) :=
  let x₀ : X := Classical.arbitrary X
  (monodromyFixedPointsGlobalSectionsEquiv p x₀).trans
    (globalActionSectionsEquivFixedPoints
      ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) x₀).symm

/-- Pointwise compatibility of `continuousSectionsEquivGlobalActionSections` at every `x : X`. -/
@[simp]
theorem continuousSectionsEquivGlobalActionSections_apply_coe
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (p : TauCeti.CoveringSpace X)
    (s : { s : C(X, (p : TopCat)) // ∀ x, p.proj (s x) = x }) (x : X) :
    (continuousSectionsEquivGlobalActionSections p s
      (FundamentalGroupoid.mk x) : p.proj ⁻¹' {x}).1 = s.1 x := by
  unfold continuousSectionsEquivGlobalActionSections
  dsimp only [Equiv.trans_apply]
  let x₀ : X := Classical.arbitrary X
  let γ : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)
  have h1 := globalActionSectionsEquivFixedPoints_symm_apply_path
    ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) x₀
    (monodromyFixedPointsGlobalSectionsEquiv p x₀ s) γ
  have h2 : (((TauCeti.CoveringSpace.monodromyFunctor X).obj p).map γ
      (monodromyFixedPointsGlobalSectionsEquiv p x₀ s).val) = ⟨s.1 x, s.2 x⟩ :=
    p.isCoveringMap_proj.monodromy_section s.1.continuous (fun z ↦ s.2 z) γ
  exact congrArg Subtype.val (h1.trans h2)

/-- Compatibility of `monodromyFixedPointsGlobalSectionsEquiv` with
`globalActionSectionsEquivFixedPoints`. -/
theorem monodromy_fixedPoints_globalSections_compat
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (p : TauCeti.CoveringSpace X) (x₀ : X)
    (s : { s : C(X, (p : TopCat)) // ∀ x, p.proj (s x) = x }) :
    globalActionSectionsEquivFixedPoints
        ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) x₀
        (continuousSectionsToGlobalActionSections p s) =
      monodromyFixedPointsGlobalSectionsEquiv p x₀ s := by
  ext; apply Subtype.ext
  exact (monodromyFixedPointsGlobalSectionsEquiv_apply_val p x₀ s).symm

/-- **Global Continuous Sections ↔ Monodromy Fixed Points Theorem**: over a path-connected,
locally path-connected base `X`, evaluation at `x₀` realizes a canonical bijection
`monodromyFixedPointsGlobalSectionsEquiv p x₀` between global continuous sections of `p`
and `MonodromyFixedPoints` of `(TauCeti.CoveringSpace.monodromyFunctor X).obj p` at `x₀`,
compatible with `globalActionSectionsEquivFixedPoints`. -/
theorem monodromy_fixedPoints_globalSections_equiv
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (p : TauCeti.CoveringSpace X) (x₀ : X) :
    ∃ e : { s : C(X, (p : TopCat)) // ∀ x, p.proj (s x) = x } ≃
        MonodromyFixedPoints ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) x₀,
      e = monodromyFixedPointsGlobalSectionsEquiv p x₀ ∧
      (∀ s, ((e s).val : p.proj ⁻¹' {x₀}).1 = s.1 x₀) ∧
      (∀ a, ((e.symm a).1 x₀) = (a.val : p.proj ⁻¹' {x₀}).1) ∧
      (∀ s, globalActionSectionsEquivFixedPoints
          ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) x₀
          (continuousSectionsToGlobalActionSections p s) = e s) :=
  ⟨monodromyFixedPointsGlobalSectionsEquiv p x₀, rfl,
    fun s ↦ monodromyFixedPointsGlobalSectionsEquiv_apply_val p x₀ s,
    fun a ↦ monodromyFixedPointsGlobalSectionsEquiv_symm_apply_base p x₀ a,
    fun s ↦ monodromy_fixedPoints_globalSections_compat p x₀ s⟩

end FixedPointsAndGlobalSections

/-! ### 5. Concrete non-degenerate two-sheeted circle witnesses -/

section TwoSheetWitnesses

/-- Monodromy transport for `Prod.fst : Y × F → Y` preserves the discrete fiber coordinate. -/
private theorem prod_fst_monodromy_apply {Y F : Type*} [TopologicalSpace Y]
    [TopologicalSpace F] [DiscreteTopology F] {x y : Y}
    (γ : Path.Homotopic.Quotient x y) (i : F) :
    (isCoveringMap_prod_fst (X := Y) (F := F)).monodromy γ ⟨(x, i), rfl⟩ = ⟨(y, i), rfl⟩ := by
  induction γ using Path.Homotopic.Quotient.ind with
  | mk p =>
    let Γ : C(unitInterval, Y × F) :=
      ⟨fun t ↦ (p t, i), p.continuous.prodMk continuous_const⟩
    refine Subtype.ext ((IsCoveringMap.monodromy_eq_apply_one
      (isCoveringMap_prod_fst (X := Y) (F := F)) (e := ⟨(x, i), rfl⟩)
      (Γ := Γ) rfl (Prod.ext p.source rfl)).trans ?_)
    simp [Γ]

/-- `AddCircle (1 : ℝ)` is locally path connected as a quotient cover of `ℝ`. -/
private theorem addCircle_one_locallyPathConnected :
    LocallyPathConnectedSpace (AddCircle (1 : ℝ)) :=
  ((AddCircle.isCoveringMap_coe (1 : ℝ)).isQuotientMap
    QuotientAddGroup.mk_surjective).locallyPathConnectedSpace

/-- Bundled trivial two-sheeted covering space over `AddCircle (1 : ℝ)`. -/
private noncomputable def twoSheetCircleCover :
    TauCeti.CoveringSpace (TopCat.of (AddCircle (1 : ℝ))) :=
  TauCeti.CoveringSpace.mk (E := TopCat.of (AddCircle (1 : ℝ) × Fin 2))
    (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) isCoveringMap_prod_fst

/-- Non-degenerate witness on `AddCircle (1 : ℝ) × Fin 2 → AddCircle (1 : ℝ)` exhibiting
non-pretransitivity, two distinct transitive orbit components, and a nontrivial involution
automorphism. -/
private theorem orbitDecomposition_twoSheet_nontrivial_witness :
    ∃ (X : TopCat.{0}) (_ : PathConnectedSpace X) (_ : LocallyPathConnectedSpace X)
      (_ : Nontrivial X) (p : TauCeti.CoveringSpace X),
      ¬ TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive X
          ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) ∧
      (∃ c₁ c₂ : OrbitComponent ((TauCeti.CoveringSpace.monodromyFunctor X).obj p),
        c₁ ≠ c₂ ∧ (∀ c, c = c₁ ∨ c = c₂) ∧
        TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive X
          (orbitComponentFunctor ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) c₁) ∧
        TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive X
          (orbitComponentFunctor ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) c₂)) ∧
      (∃ φ : CategoryTheory.Aut p, φ ≠ 1 ∧ φ * φ = 1) := by
  let _ : LocallyPathConnectedSpace (AddCircle (1 : ℝ)) := addCircle_one_locallyPathConnected
  let _ : Nontrivial (AddCircle (1 : ℝ)) := (ZMod.toAddCircle_injective (N := 2)).nontrivial
  let p := twoSheetCircleCover
  let F := (TauCeti.CoveringSpace.monodromyFunctor (TopCat.of (AddCircle (1 : ℝ)))).obj p
  let c₁ : OrbitComponent F :=
    OrbitComponent.mk F (FundamentalGroupoid.mk (0 : AddCircle (1 : ℝ)))
      ⟨((0 : AddCircle (1 : ℝ)), 0), rfl⟩
  let c₂ : OrbitComponent F :=
    OrbitComponent.mk F (FundamentalGroupoid.mk (0 : AddCircle (1 : ℝ)))
      ⟨((0 : AddCircle (1 : ℝ)), 1), rfl⟩
  refine ⟨TopCat.of (AddCircle (1 : ℝ)), inferInstance, inferInstance, inferInstance, p,
    ?_, ?_, ?_⟩
  · intro hpre
    rw [TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive_iff] at hpre
    obtain ⟨γ, hγ⟩ := hpre (FundamentalGroupoid.mk (0 : AddCircle (1 : ℝ)))
      ⟨((0 : AddCircle (1 : ℝ)), 0), rfl⟩ ⟨((0 : AddCircle (1 : ℝ)), 1), rfl⟩
    have hfix : F.map γ ⟨((0 : AddCircle (1 : ℝ)), 0), rfl⟩ =
        ⟨((0 : AddCircle (1 : ℝ)), 0), rfl⟩ := prod_fst_monodromy_apply γ (0 : Fin 2)
    exact Fin.zero_ne_one
      (congrArg (fun u : p.proj ⁻¹' {(0 : AddCircle (1 : ℝ))} ↦ u.1.2) (hfix.symm.trans hγ))
  · refine ⟨c₁, c₂, ?_, ?_,
      orbitComponentFunctor_isFiberwiseTransitive F c₁,
      orbitComponentFunctor_isFiberwiseTransitive F c₂⟩
    · intro hEq
      obtain ⟨γ, hγ⟩ := (OrbitComponent.mk_eq_mk_iff F _ _).mp hEq
      have hfix : F.map γ ⟨((0 : AddCircle (1 : ℝ)), 0), rfl⟩ =
          ⟨((0 : AddCircle (1 : ℝ)), 0), rfl⟩ := prod_fst_monodromy_apply γ (0 : Fin 2)
      exact Fin.zero_ne_one
        (congrArg (fun u : p.proj ⁻¹' {(0 : AddCircle (1 : ℝ))} ↦ u.1.2) (hfix.symm.trans hγ))
    · intro c
      refine Quotient.inductionOn c fun ⟨x, e⟩ ↦ ?_
      let γ : x ⟶ FundamentalGroupoid.mk (0 : AddCircle (1 : ℝ)) :=
        Path.Homotopic.Quotient.mk
          (PathConnectedSpace.joined x.as (0 : AddCircle (1 : ℝ))).somePath
      have he_eq : e = ⟨(x.as, e.1.2), rfl⟩ := Subtype.ext (Prod.ext e.2 rfl)
      have htrans : F.map γ e = ⟨((0 : AddCircle (1 : ℝ)), e.1.2), rfl⟩ := by
        rw [he_eq]; exact prod_fst_monodromy_apply γ e.1.2
      by_cases hi : e.1.2 = 0
      · left; refine Quotient.sound ⟨γ, ?_⟩; rw [htrans, hi]
      · right; refine Quotient.sound ⟨γ, ?_⟩; rw [htrans, Fin.eq_one_of_ne_zero _ hi]
  · let swap : deck p.proj :=
      prodFstDeckMulEquiv (AddCircle (1 : ℝ)) (Fin 2) (Equiv.swap (0 : Fin 2) 1)
    let φ : CategoryTheory.Aut p := (coveringAutEquivDeck p).symm swap
    refine ⟨φ, ?_, ?_⟩
    · intro h1
      have hswap1 : swap = 1 := by simpa [φ] using congrArg (coveringAutEquivDeck p) h1
      have h01 : swap.1 (0, (0 : Fin 2)) = (0, (0 : Fin 2)) := by rw [hswap1]; rfl
      have h01' : ((0 : AddCircle (1 : ℝ)), (1 : Fin 2)) = (0, (0 : Fin 2)) := h01
      exact Fin.zero_ne_one (congrArg Prod.snd h01').symm
    · rw [← map_mul, ← map_one (coveringAutEquivDeck p).symm]
      congr 1
      ext ⟨z, i⟩
      change (prodFstDeckMulEquiv (AddCircle (1 : ℝ)) (Fin 2) (Equiv.swap (0 : Fin 2) 1)).1
        ((prodFstDeckMulEquiv (AddCircle (1 : ℝ)) (Fin 2) (Equiv.swap (0 : Fin 2) 1)).1
          (z, i)) = (z, i)
      rw [prodFstDeckMulEquiv_apply_apply, prodFstDeckMulEquiv_apply_apply]
      fin_cases i <;> rfl

/-- Non-degenerate witness for `monodromyFixedPointsGlobalSectionsEquiv` and
`globalActionSectionsEquivFixedPoints` on `AddCircle (1 : ℝ) × Fin 2 → AddCircle (1 : ℝ)`. -/
private theorem monodromyFixedPoints_twoSheet_witness :
    ∃ (X : TopCat.{0}) (_ : PathConnectedSpace X) (_ : LocallyPathConnectedSpace X)
      (_ : Nontrivial X) (x₀ : X) (p : TauCeti.CoveringSpace X),
      (∃ s₁ s₂ : { s : C(X, (p : TopCat)) // ∀ x, p.proj (s x) = x },
        s₁ ≠ s₂ ∧
        monodromyFixedPointsGlobalSectionsEquiv p x₀ s₁ ≠
          monodromyFixedPointsGlobalSectionsEquiv p x₀ s₂ ∧
        continuousSectionsEquivGlobalActionSections p s₁ ≠
          continuousSectionsEquivGlobalActionSections p s₂) ∧
      (∃ d : deck p.proj, d ≠ 1) := by
  let _ : LocallyPathConnectedSpace (AddCircle (1 : ℝ)) := addCircle_one_locallyPathConnected
  let _ : Nontrivial (AddCircle (1 : ℝ)) := (ZMod.toAddCircle_injective (N := 2)).nontrivial
  let p := twoSheetCircleCover
  let s₁ : { s : C(TopCat.of (AddCircle (1 : ℝ)), (p : TopCat)) // ∀ x, p.proj (s x) = x } :=
    ⟨⟨fun z ↦ (z, (0 : Fin 2)), continuous_id.prodMk continuous_const⟩, fun _ ↦ rfl⟩
  let s₂ : { s : C(TopCat.of (AddCircle (1 : ℝ)), (p : TopCat)) // ∀ x, p.proj (s x) = x } :=
    ⟨⟨fun z ↦ (z, (1 : Fin 2)), continuous_id.prodMk continuous_const⟩, fun _ ↦ rfl⟩
  let d : deck p.proj :=
    prodFstDeckMulEquiv (AddCircle (1 : ℝ)) (Fin 2) (Equiv.swap (0 : Fin 2) 1)
  refine ⟨TopCat.of (AddCircle (1 : ℝ)), inferInstance, inferInstance, inferInstance,
    (0 : AddCircle (1 : ℝ)), p, ⟨s₁, s₂, ?_, ?_, ?_⟩, ⟨d, ?_⟩⟩
  · intro hs
    exact Fin.zero_ne_one (congrArg (fun s : { s : C(_, _) // _ } ↦
      (s.1 (0 : AddCircle (1 : ℝ))).2) hs)
  · intro hfix
    have hval := congrArg (fun a ↦ (a.val : p.proj ⁻¹' {(0 : AddCircle (1 : ℝ))}).1.2) hfix
    rw [monodromyFixedPointsGlobalSectionsEquiv_apply_val,
      monodromyFixedPointsGlobalSectionsEquiv_apply_val] at hval
    exact Fin.zero_ne_one hval
  · intro hsec
    have hval := congrArg (fun g : GlobalActionSections _ ↦
      (g (FundamentalGroupoid.mk (0 : AddCircle (1 : ℝ))) :
        p.proj ⁻¹' {(0 : AddCircle (1 : ℝ))}).1.2) hsec
    rw [continuousSectionsEquivGlobalActionSections_apply_coe,
      continuousSectionsEquivGlobalActionSections_apply_coe] at hval
    exact Fin.zero_ne_one hval
  · intro hd1
    have h01 : d.1 (0, (0 : Fin 2)) = (0, (0 : Fin 2)) := by rw [hd1]; rfl
    have h01' : ((0 : AddCircle (1 : ℝ)), (1 : Fin 2)) = (0, (0 : Fin 2)) := h01
    exact Fin.zero_ne_one (congrArg Prod.snd h01').symm

end TwoSheetWitnesses

end PaperLib.Topology.Covering
