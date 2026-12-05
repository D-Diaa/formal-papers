module

public import PaperLib.CategoryTheory.Operad.Associative
public import PaperLib.CategoryTheory.Operad.PartialComposition
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.CompactOpen

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.Topology.DiscreteSubset

/-!
# Coordinate-Free Topological Symmetric Operads and Topological Algebras

This module develops single-colored coordinate-free topological symmetric operads `TopOperad`
indexed by arbitrary finite input sets `{I : Type} [Finite I]`, their category of continuous operad
morphisms, the discrete-forgetful adjunction `discreteFunctor ⊣ forgetToOperad`, universal limits
(initial identity operad, terminal commutative operad, and Hadamard binary products), topological
`O`-algebras `AlgStruct` and `TopAlg` with unconditional compact-open currying into
`C(I → X, X)`, and `Σ`-freeness (`IsFreeSymmetric`) with positive and negative witnesses.

## Main declarations

- `PaperLib.CategoryTheory.TopOperad`, `PaperLib.CategoryTheory.TopOperad.reindexHomeomorph`,
  `PaperLib.CategoryTheory.TopOperad.instContinuousConstSMulPermOp`,
  `PaperLib.CategoryTheory.TopOperad.continuous_partialComp`,
  `PaperLib.CategoryTheory.TopOperad.IsFreeSymmetric`,
  `PaperLib.CategoryTheory.TopOperad.isFreeSymmetric_idOperad`,
  `PaperLib.CategoryTheory.TopOperad.isFreeSymmetric_discrete_assoc`,
  `PaperLib.CategoryTheory.TopOperad.nontrivial_discrete_assoc_finTwo`,
  `PaperLib.CategoryTheory.TopOperad.not_isFreeSymmetric_comm`: coordinate-free topological
  symmetric operads, reindexing homeomorphisms, continuous right `(Equiv.Perm I)ᵐᵒᵖ`-actions,
  jointly continuous Markl partial composition, and `Σ`-freeness with positive (including
  `[Nontrivial]`) and negative witnesses.
- `PaperLib.CategoryTheory.TopOperad.Hom`, `PaperLib.CategoryTheory.TopOperad.instCategory`,
  `PaperLib.CategoryTheory.TopOperad.isoMk`, `PaperLib.CategoryTheory.TopOperad.forgetToOperad`,
  `PaperLib.CategoryTheory.TopOperad.discrete`,
  `PaperLib.CategoryTheory.TopOperad.discreteFunctor`,
  `PaperLib.CategoryTheory.TopOperad.discreteAdjunction`: morphisms, category structure,
  homeomorphism isomorphism constructor, faithful forgetful functor, discrete topological operad
  functor, and left adjointness `discreteFunctor ⊣ forgetToOperad`.
- `PaperLib.CategoryTheory.TopOperad.idOperad`,
  `PaperLib.CategoryTheory.TopOperad.isInitialIdOperad`,
  `PaperLib.CategoryTheory.TopOperad.comm`, `PaperLib.CategoryTheory.TopOperad.isTerminalComm`,
  `PaperLib.CategoryTheory.TopOperad.hadamard`, `PaperLib.CategoryTheory.TopOperad.hadamardFst`,
  `PaperLib.CategoryTheory.TopOperad.hadamardSnd`, `PaperLib.CategoryTheory.TopOperad.hadamardLift`,
  `PaperLib.CategoryTheory.TopOperad.hadamardIsLimit`: initial, terminal, and Hadamard binary
  product topological operads, yielding `HasInitial`, `HasTerminal`, `HasBinaryProducts`, and
  `HasFiniteProducts` on `TopOperad.{v}`.
- `PaperLib.CategoryTheory.TopOperad.AlgStruct`,
  `PaperLib.CategoryTheory.TopOperad.AlgStruct.actContinuousMap`,
  `PaperLib.CategoryTheory.TopOperad.AlgStruct.ofHomeomorph`,
  `PaperLib.CategoryTheory.TopOperad.TopAlg`, `PaperLib.CategoryTheory.TopOperad.TopAlg.Hom`,
  `PaperLib.CategoryTheory.TopOperad.TopAlg.forget`,
  `PaperLib.CategoryTheory.TopOperad.TopAlg.restrict`,
  `PaperLib.CategoryTheory.TopOperad.TopAlg.prod`,
  `PaperLib.CategoryTheory.TopOperad.TopAlg.prodIsLimit`: jointly continuous topological
  `O`-algebras, unconditional compact-open currying `C(O.Op I, C(I → X, X))`, homeomorphism
  transport, bundled category, faithful forgetful functor to `TopCat.{u}`, contravariant
  restriction, and binary products.
-/

public section

open scoped ContinuousMap

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

universe v u

/-- A single-colored coordinate-free topological symmetric operad in `Type v` indexed by arbitrary
finite input sets `{I : Type} [Finite I]`, equipping every operation space `Op I` with a topology in
which bijection reindexing and simultaneous operadic substitution are continuous. -/
structure TopOperad : Type (v + 1) extends Operad.{v} where
  /-- Topological space structure on the `I`-ary operation space `Op I` for each finite set `I`. -/
  [topOp : ∀ (I : Type) [Finite I], TopologicalSpace (Op I)]
  /-- Continuity of contravariant reindexing along any bijection of finite input sets. -/
  continuous_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I),
    Continuous (reindex e)
  /-- Joint continuity of simultaneous operadic composition with respect to the product topology. -/
  continuous_comp : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)],
    Continuous (fun p : Op I × (∀ i, Op (J i)) ↦ comp p.1 p.2)

attribute [instance] TopOperad.topOp

namespace TopOperad

section BasicCalculus

/-- Contravariant reindexing along a bijection `e : I' ≃ I` packaged as a homeomorphism
`O.Op I ≃ₜ O.Op I'`. -/
@[expose]
def reindexHomeomorph (O : TopOperad.{v}) {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) :
    O.Op I ≃ₜ O.Op I' where
  toEquiv := O.toOperad.reindexEquiv e
  continuous_toFun := O.continuous_reindex e
  continuous_invFun := O.continuous_reindex e.symm

/-- Definitional unfolding of `TopOperad.reindexHomeomorph`. -/
lemma reindexHomeomorph_def (O : TopOperad.{v}) {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I) :
    O.reindexHomeomorph e =
      { toEquiv := O.toOperad.reindexEquiv e
        continuous_toFun := O.continuous_reindex e
        continuous_invFun := O.continuous_reindex e.symm } := by rfl

/-- Evaluation of `TopOperad.reindexHomeomorph` agrees with `reindex`. -/
@[simp, grind =] lemma reindexHomeomorph_apply (O : TopOperad.{v}) {I I' : Type}
    [Finite I] [Finite I'] (e : I' ≃ I) (θ : O.Op I) :
    O.reindexHomeomorph e θ = O.reindex e θ := by rfl

/-- The inverse of `TopOperad.reindexHomeomorph e` is `TopOperad.reindexHomeomorph e.symm`. -/
@[simp, grind =] lemma reindexHomeomorph_symm (O : TopOperad.{v}) {I I' : Type}
    [Finite I] [Finite I'] (e : I' ≃ I) :
    (O.reindexHomeomorph e).symm = O.reindexHomeomorph e.symm := by rfl

/-- Inverse evaluation of `TopOperad.reindexHomeomorph e` agrees with `reindex e.symm`. -/
@[grind =] lemma reindexHomeomorph_symm_apply (O : TopOperad.{v}) {I I' : Type}
    [Finite I] [Finite I'] (e : I' ≃ I) (θ : O.Op I') :
    (O.reindexHomeomorph e).symm θ = O.reindex e.symm θ := by rfl

/-- Reindexing along `Equiv.refl I` yields the identity homeomorphism on `O.Op I`. -/
@[simp, grind =] lemma reindexHomeomorph_refl (O : TopOperad.{v}) (I : Type) [Finite I] :
    O.reindexHomeomorph (Equiv.refl I) = Homeomorph.refl (O.Op I) := by ext θ; simp

/-- Contravariant functoriality of `reindexHomeomorph` under composition of bijections. -/
@[simp, grind =] theorem reindexHomeomorph_trans (O : TopOperad.{v}) {I₁ I₂ I₃ : Type}
    [Finite I₁] [Finite I₂] [Finite I₃] (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) :
    O.reindexHomeomorph (e₁.trans e₂) =
      (O.reindexHomeomorph e₂).trans (O.reindexHomeomorph e₁) := by
  ext θ; exact O.reindex_trans e₁ e₂ θ

/-- Right symmetric group action `MulAction (Equiv.Perm I)ᵐᵒᵖ (O.Op I)` inherited from
`O.toOperad`. -/
instance instMulActionPermOp (O : TopOperad.{v}) {I : Type} [Finite I] :
    MulAction (Equiv.Perm I)ᵐᵒᵖ (O.Op I) :=
  inferInstanceAs (MulAction (Equiv.Perm I)ᵐᵒᵖ (O.toOperad.Op I))

/-- Right scalar multiplication by `MulOpposite.op σ` on `O.Op I` is `O.reindex σ`. -/
@[simp, grind =] lemma op_smul_eq_reindex (O : TopOperad.{v}) {I : Type} [Finite I]
    (σ : Equiv.Perm I) (θ : O.Op I) : MulOpposite.op σ • θ = O.reindex σ θ := rfl

/-- The right `(Equiv.Perm I)ᵐᵒᵖ`-action on `O.Op I` acts by continuous maps. -/
@[expose] instance instContinuousConstSMulPermOp (O : TopOperad.{v}) {I : Type} [Finite I] :
    ContinuousConstSMul (Equiv.Perm I)ᵐᵒᵖ (O.Op I) where
  continuous_const_smul s := O.continuous_reindex s.unop

/-- Markl partial composition `O.partialComp i₀ θ φ` on `O.Op I` and `O.Op J` at slot `i₀ : I`. -/
noncomputable abbrev partialComp (O : TopOperad.{v}) {I J : Type} [Finite I] [Finite J]
    (i₀ : I) (θ : O.Op I) (φ : O.Op J) : O.Op (Operad.GraftIndex I i₀ J) :=
  O.toOperad.partialComp θ i₀ φ

/-- Definitional unfolding of `TopOperad.partialComp`. -/
lemma partialComp_def (O : TopOperad.{v}) {I J : Type} [Finite I] [Finite J]
    (i₀ : I) (θ : O.Op I) (φ : O.Op J) :
    O.partialComp i₀ θ φ = O.toOperad.partialComp θ i₀ φ := rfl

/-- Joint continuity of Markl partial composition `(θ, φ) ↦ O.partialComp i₀ θ φ` on
`O.Op I × O.Op J`. -/
theorem continuous_partialComp (O : TopOperad.{v}) {I J : Type} [Finite I] [Finite J] (i₀ : I) :
    Continuous (fun p : O.Op I × O.Op J ↦ O.partialComp i₀ p.1 p.2) := by
  have hfam : ∀ i : I, Continuous (fun φ : O.Op J ↦ Operad.partialCompFamily O.toOperad i₀ φ i) :=
    fun i ↦ by
      classical
      by_cases h : i = i₀
      · simpa only [Operad.partialCompFamily_of_eq O.toOperad h] using
          O.continuous_reindex (Operad.partialCompSlotEquivOfEq h J)
      · simpa only [Operad.partialCompFamily_of_ne O.toOperad h] using
          continuous_const (y := O.reindex (Operad.partialCompSlotEquivOfNe h J) O.unit)
  have hpi : Continuous (fun p : O.Op I × O.Op J ↦
      (p.1, Operad.partialCompFamily O.toOperad i₀ p.2)) :=
    continuous_fst.prodMk (continuous_pi fun i ↦ (hfam i).comp continuous_snd)
  exact (O.continuous_reindex (Operad.graftSigmaEquiv I i₀ J)).comp (O.continuous_comp.comp hpi)

end BasicCalculus

section CategoryAndDiscrete

/-- Morphisms of topological symmetric operads `O₁ ⟶ O₂`, extending `Operad.Hom` with levelwise
continuity on every finite input set `I`. -/
@[ext]
structure Hom (O₁ O₂ : TopOperad.{v}) : Type (max 1 v) extends
    Operad.Hom O₁.toOperad O₂.toOperad where
  /-- Continuity of the `I`-ary component map `app : O₁.Op I → O₂.Op I`. -/
  continuous_app : ∀ {I : Type} [Finite I], Continuous (app (I := I))

/-- Bundled continuous component map `C(O₁.Op I, O₂.Op I)` of a topological operad morphism. -/
def Hom.appContinuousMap {O₁ O₂ : TopOperad.{v}} (f : Hom O₁ O₂) (I : Type) [Finite I] :
    C(O₁.Op I, O₂.Op I) :=
  ⟨f.app (I := I), f.continuous_app⟩

/-- Evaluation of `TopOperad.Hom.appContinuousMap` agrees with `f.app`. -/
@[simp, grind =] lemma Hom.appContinuousMap_apply {O₁ O₂ : TopOperad.{v}} (f : Hom O₁ O₂)
    {I : Type} [Finite I] (θ : O₁.Op I) : f.appContinuousMap I θ = f.app θ := by rfl

/-- Category structure on `TopOperad.{v}` with componentwise identity and composition of continuous
operad morphisms. -/
instance instCategory : Category.{max 1 v} TopOperad.{v} where
  Hom := Hom
  id O :=
    { toHom := 𝟙 O.toOperad
      continuous_app := continuous_id }
  comp f g :=
    { toHom := @CategoryStruct.comp Operad.{v} _ _ _ _ f.toHom g.toHom
      continuous_app := g.continuous_app.comp f.continuous_app }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Extensionality for morphisms in `TopOperad` via equality on all `I`-ary operations. -/
@[ext] lemma hom_ext {O₁ O₂ : TopOperad.{v}} {f g : O₁ ⟶ O₂}
    (h : ∀ {I : Type} [Finite I] (θ : O₁.Op I), f.app θ = g.app θ) : f = g :=
  Hom.ext (funext fun _ ↦ funext fun _ ↦ funext fun θ ↦ h θ)

/-- Underlying `Operad` morphism of the identity in `TopOperad`. -/
@[simp, grind =] lemma id_toHom (O : TopOperad.{v}) : (𝟙 O : O ⟶ O).toHom = 𝟙 O.toOperad := rfl

/-- Underlying `Operad` morphism of a composite in `TopOperad`. -/
@[simp, grind =] lemma comp_toHom {O₁ O₂ O₃ : TopOperad.{v}} (f : O₁ ⟶ O₂) (g : O₂ ⟶ O₃) :
    (f ≫ g).toHom = @CategoryStruct.comp Operad.{v} _ _ _ _ f.toHom g.toHom := rfl

/-- Component evaluation of the identity morphism in `TopOperad`. -/
@[simp, grind =] lemma id_app (O : TopOperad.{v}) {I : Type} [Finite I] (θ : O.Op I) :
    (𝟙 O : O ⟶ O).app θ = θ := rfl

/-- Component evaluation of a composite morphism in `TopOperad`. -/
@[simp, grind =] lemma comp_app {O₁ O₂ O₃ : TopOperad.{v}} (f : O₁ ⟶ O₂) (g : O₂ ⟶ O₃)
    {I : Type} [Finite I] (θ : O₁.Op I) : (f ≫ g).app θ = g.app (f.app θ) := rfl

/-- Construct an isomorphism `O₁ ≅ O₂` in `TopOperad.{v}` from componentwise homeomorphisms
`e : O₁.Op I ≃ₜ O₂.Op I` compatible with `unit`, `reindex`, and `comp`. -/
@[expose] def isoMk {O₁ O₂ : TopOperad.{v}}
    (e : ∀ {I : Type} [Finite I], O₁.Op I ≃ₜ O₂.Op I)
    (map_unit : e O₁.unit = O₂.unit)
    (map_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I) (θ : O₁.Op I),
      e (O₁.reindex σ θ) = O₂.reindex σ (e θ))
    (map_comp : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
      (θ : O₁.Op I) (φ : ∀ i, O₁.Op (J i)),
      e (O₁.comp θ φ) = O₂.comp (e θ) (fun i ↦ e (φ i))) : O₁ ≅ O₂ where
  hom :=
    { toHom := (Operad.isoMk (fun {I} [_] ↦ (e (I := I)).toEquiv) map_unit map_reindex map_comp).hom
      continuous_app := e.continuous }
  inv :=
    { toHom := (Operad.isoMk (fun {I} [_] ↦ (e (I := I)).toEquiv) map_unit map_reindex map_comp).inv
      continuous_app := e.symm.continuous }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- Forward component evaluation of `TopOperad.isoMk`. -/
@[simp, grind =] lemma isoMk_hom_app {O₁ O₂ : TopOperad.{v}}
    (e : ∀ {I : Type} [Finite I], O₁.Op I ≃ₜ O₂.Op I) (hu : e O₁.unit = O₂.unit)
    (hr : ∀ {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I) (θ : O₁.Op I),
      e (O₁.reindex σ θ) = O₂.reindex σ (e θ))
    (hc : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
      (θ : O₁.Op I) (φ : ∀ i, O₁.Op (J i)), e (O₁.comp θ φ) = O₂.comp (e θ) (fun i ↦ e (φ i)))
    {I : Type} [Finite I] (θ : O₁.Op I) : (isoMk e hu hr hc).hom.app θ = e θ := rfl

/-- Inverse component evaluation of `TopOperad.isoMk`. -/
@[simp, grind =] lemma isoMk_inv_app {O₁ O₂ : TopOperad.{v}}
    (e : ∀ {I : Type} [Finite I], O₁.Op I ≃ₜ O₂.Op I) (hu : e O₁.unit = O₂.unit)
    (hr : ∀ {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I) (θ : O₁.Op I),
      e (O₁.reindex σ θ) = O₂.reindex σ (e θ))
    (hc : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
      (θ : O₁.Op I) (φ : ∀ i, O₁.Op (J i)), e (O₁.comp θ φ) = O₂.comp (e θ) (fun i ↦ e (φ i)))
    {I : Type} [Finite I] (θ : O₂.Op I) : (isoMk e hu hr hc).inv.app θ = e.symm θ := rfl

/-- Forgetful functor `TopOperad.{v} ⥤ Operad.{v}` forgetting the topology on every operation
space. -/
@[expose] def forgetToOperad : TopOperad.{v} ⥤ Operad.{v} where
  obj O := O.toOperad
  map f := f.toHom

/-- Definitional unfolding of `TopOperad.forgetToOperad`. -/
lemma forgetToOperad_def :
    forgetToOperad.{v} = { obj := TopOperad.toOperad, map := Hom.toHom } := rfl

/-- Object action of `TopOperad.forgetToOperad`. -/
@[simp, grind =] lemma forgetToOperad_obj (O : TopOperad.{v}) :
    forgetToOperad.obj O = O.toOperad := rfl

/-- Morphism action of `TopOperad.forgetToOperad`. -/
@[simp, grind =] lemma forgetToOperad_map {O₁ O₂ : TopOperad.{v}} (f : O₁ ⟶ O₂) :
    forgetToOperad.map f = f.toHom := rfl

/-- The forgetful functor `forgetToOperad : TopOperad.{v} ⥤ Operad.{v}` is faithful. -/
instance instFaithfulForgetToOperad : (forgetToOperad.{v}).Faithful where
  map_injective h := Hom.ext (congrArg Operad.Hom.app h)

/-- Equip a discrete symmetric operad `O : Operad.{v}` with the discrete topology on every arity
space `O.Op I`. -/
@[expose] def discrete (O : Operad.{v}) : TopOperad.{v} :=
  @TopOperad.mk O (fun _ _ ↦ ⊥) (fun _ ↦ continuous_bot)
    (fun {I} _ {J} _ ↦ by
      let _ : TopologicalSpace (O.Op I) := ⊥
      let _ : ∀ i, TopologicalSpace (O.Op (J i)) := fun _ ↦ ⊥
      let _ : TopologicalSpace (O.Op (Σ i, J i)) := ⊥
      have : DiscreteTopology (O.Op I) := ⟨rfl⟩
      have : ∀ i, DiscreteTopology (O.Op (J i)) := fun _ ↦ ⟨rfl⟩
      exact continuous_of_discreteTopology)

/-- Underlying set-operad of `TopOperad.discrete O` is `O`. -/
@[simp, grind =] lemma discrete_toOperad (O : Operad.{v}) : (discrete O).toOperad = O := rfl

/-- Arity space of `TopOperad.discrete O` at input set `I`. -/
lemma discrete_op (O : Operad.{v}) (I : Type) [Finite I] : (discrete O).Op I = O.Op I := rfl

/-- Every arity space `(discrete O).Op I` carries the discrete topology. -/
@[expose] instance instDiscreteTopologyDiscreteOp (O : Operad.{v}) (I : Type) [Finite I] :
    DiscreteTopology ((discrete O).Op I) :=
  ⟨rfl⟩

/-- Functor `Operad.{v} ⥤ TopOperad.{v}` equipping every operad with levelwise discrete
topologies. -/
@[expose] def discreteFunctor : Operad.{v} ⥤ TopOperad.{v} where
  obj := discrete
  map {O₁ O₂} f :=
    { toHom := f
      continuous_app := fun {I} _ ↦ by
        let _ : TopologicalSpace (O₁.Op I) := ⊥
        let _ : TopologicalSpace (O₂.Op I) := ⊥
        have : DiscreteTopology (O₁.Op I) := ⟨rfl⟩
        exact continuous_of_discreteTopology }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Definitional unfolding of `TopOperad.discreteFunctor`. -/
lemma discreteFunctor_def :
    discreteFunctor.{v} =
      { obj := discrete
        map := discreteFunctor.map
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } := rfl

/-- Object action of `TopOperad.discreteFunctor`. -/
@[simp, grind =] lemma discreteFunctor_obj (O : Operad.{v}) :
    discreteFunctor.obj O = discrete O := rfl

/-- Underlying `Operad` morphism of `TopOperad.discreteFunctor.map f`. -/
@[simp, grind =] lemma discreteFunctor_map_toHom {O₁ O₂ : Operad.{v}} (f : O₁ ⟶ O₂) :
    (discreteFunctor.map f).toHom = f := rfl

/-- Component evaluation of `TopOperad.discreteFunctor.map f`. -/
@[simp, grind =] lemma discreteFunctor_map_app {O₁ O₂ : Operad.{v}} (f : O₁ ⟶ O₂)
    {I : Type} [Finite I] (θ : O₁.Op I) : (discreteFunctor.map f).app θ = f.app θ := rfl

/-- The discrete operad functor `discreteFunctor` is full and faithful. -/
instance instFullDiscreteFunctor : (discreteFunctor.{v}).Full where
  map_surjective f := ⟨f.toHom, rfl⟩

/-- Faithfulness of `discreteFunctor`. -/
instance instFaithfulDiscreteFunctor : (discreteFunctor.{v}).Faithful where
  map_injective h := congrArg Hom.toHom h

/-- Canonical adjunction `discreteFunctor ⊣ forgetToOperad` identifying continuous operad morphisms
out of `discrete O` with underlying operad morphisms out of `O`. -/
def discreteAdjunction : discreteFunctor.{v} ⊣ forgetToOperad.{v} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun O P ↦
        { toFun := fun f ↦ f.toHom
          invFun := fun g ↦
            { toHom := g
              continuous_app := fun {I} _ ↦ by
                have : DiscreteTopology ((discreteFunctor.obj O).Op I) :=
                  instDiscreteTopologyDiscreteOp O I
                exact continuous_of_discreteTopology }
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Forward evaluation of `TopOperad.discreteAdjunction.homEquiv`. -/
@[grind =] lemma discreteAdjunction_homEquiv_apply {O : Operad.{v}} {P : TopOperad.{v}}
    (f : discrete O ⟶ P) : discreteAdjunction.homEquiv O P f = f.toHom := by rfl

/-- Underlying `Operad` morphism of `(TopOperad.discreteAdjunction.homEquiv O P).symm g`. -/
@[grind =] lemma discreteAdjunction_homEquiv_symm_toHom {O : Operad.{v}} {P : TopOperad.{v}}
    (g : O ⟶ P.toOperad) : ((discreteAdjunction.homEquiv O P).symm g).toHom = g := by rfl

end CategoryAndDiscrete

section LimitsAndProducts

/-- The initial (unit) topological operad `idOperad`, supported in unary arity with the discrete
subsingleton topology on `ULift.{v} (I ≃ PUnit)`. -/
@[expose] def idOperad : TopOperad.{v} := discrete Operad.idOperad.{v}

/-- Underlying set-operad of `TopOperad.idOperad` is `Operad.idOperad`. -/
@[simp, grind =] lemma idOperad_toOperad : idOperad.{v}.toOperad = Operad.idOperad.{v} := rfl

/-- Every arity space `idOperad.Op I` is a subsingleton. -/
@[expose] instance instSubsingletonIdOperadOp (I : Type) [Finite I] :
    Subsingleton (idOperad.{v}.Op I) :=
  inferInstanceAs (Subsingleton (Operad.idOperad.{v}.Op I))

/-- Canonical topological operad morphism from `idOperad` to any topological operad `O`. -/
def idOperadTo (O : TopOperad.{v}) : idOperad.{v} ⟶ O :=
  (discreteAdjunction.homEquiv Operad.idOperad.{v} O).symm (Operad.idOperadTo O.toOperad)

/-- Underlying `Operad` morphism of `TopOperad.idOperadTo O`. -/
@[simp, grind =] lemma idOperadTo_toHom (O : TopOperad.{v}) :
    (idOperadTo O).toHom = Operad.idOperadTo O.toOperad := by rfl

/-- Component evaluation of `TopOperad.idOperadTo O`. -/
@[grind =] lemma idOperadTo_app (O : TopOperad.{v}) {I : Type} [Finite I]
    (θ : idOperad.{v}.Op I) : (idOperadTo O).app θ = O.reindex θ.down O.unit := by rfl

/-- Uniqueness of morphisms out of the initial topological operad `TopOperad.idOperad`. -/
lemma hom_ext_idOperad {O : TopOperad.{v}} (f g : idOperad.{v} ⟶ O) : f = g :=
  Hom.ext (congrArg Operad.Hom.app (Operad.hom_ext_idOperad f.toHom g.toHom))

/-- Universal initiality witness for `TopOperad.idOperad`. -/
def isInitialIdOperad : Limits.IsInitial idOperad.{v} :=
  Limits.IsInitial.ofUniqueHom idOperadTo fun _ f ↦ hom_ext_idOperad f _

/-- The category `TopOperad.{v}` has an initial object. -/
instance instHasInitial : Limits.HasInitial TopOperad.{v} :=
  Limits.IsInitial.hasInitial isInitialIdOperad

/-- The terminal (commutative) topological operad `comm`, having the one-point space `PUnit.{v + 1}`
in every finite arity. -/
@[expose] def comm : TopOperad.{v} :=
  @TopOperad.mk Operad.comm.{v}
    (fun _ _ ↦ inferInstanceAs (TopologicalSpace PUnit.{v + 1}))
    (fun {I I'} _ _ _ ↦
      @continuous_const (Operad.comm.{v}.Op I) (Operad.comm.{v}.Op I')
        (inferInstanceAs (TopologicalSpace PUnit.{v + 1}))
        (inferInstanceAs (TopologicalSpace PUnit.{v + 1})) _)
    (fun {I} _ {J} _ ↦ by
      let _ : TopologicalSpace (Operad.comm.{v}.Op I) :=
        inferInstanceAs (TopologicalSpace PUnit.{v + 1})
      let _ : ∀ i, TopologicalSpace (Operad.comm.{v}.Op (J i)) :=
        fun _ ↦ inferInstanceAs (TopologicalSpace PUnit.{v + 1})
      let _ : TopologicalSpace (Operad.comm.{v}.Op (Σ i, J i)) :=
        inferInstanceAs (TopologicalSpace PUnit.{v + 1})
      exact continuous_const)

/-- Underlying set-operad of `TopOperad.comm` is `Operad.comm`. -/
@[simp, grind =] lemma comm_toOperad : comm.{v}.toOperad = Operad.comm.{v} := rfl

/-- Every arity space `comm.Op I` has a unique element. -/
instance instUniqueCommOp (I : Type) [Finite I] : Unique (comm.{v}.Op I) :=
  inferInstanceAs (Unique PUnit.{v + 1})

/-- Canonical topological operad morphism from any `O : TopOperad.{v}` to the terminal topological
operad `comm`. -/
def toComm (O : TopOperad.{v}) : O ⟶ comm.{v} where
  toHom := Operad.toComm O.toOperad
  continuous_app := continuous_const

/-- Underlying `Operad` morphism of `TopOperad.toComm O`. -/
@[simp, grind =] lemma toComm_toHom (O : TopOperad.{v}) :
    (toComm O).toHom = Operad.toComm O.toOperad := rfl

/-- Component evaluation of `TopOperad.toComm O` is `PUnit.unit`. -/
@[simp, grind =] lemma toComm_app (O : TopOperad.{v}) {I : Type} [Finite I] (θ : O.Op I) :
    (toComm O).app θ = PUnit.unit := rfl

/-- Uniqueness of morphisms into the terminal topological operad `TopOperad.comm`. -/
lemma hom_ext_comm {O : TopOperad.{v}} (f g : O ⟶ comm.{v}) : f = g :=
  Hom.ext (congrArg Operad.Hom.app (Operad.hom_ext_comm f.toHom g.toHom))

/-- Universal terminality witness for `TopOperad.comm`. -/
def isTerminalComm : Limits.IsTerminal comm.{v} :=
  Limits.IsTerminal.ofUniqueHom toComm fun _ f ↦ hom_ext_comm f _

/-- The category `TopOperad.{v}` has a terminal object. -/
instance instHasTerminal : Limits.HasTerminal TopOperad.{v} :=
  Limits.IsTerminal.hasTerminal isTerminalComm

/-- Pointwise (Hadamard) binary product of two topological symmetric operads `O₁` and `O₂`,
equipping each `O₁.Op I × O₂.Op I` with the product topology. -/
@[expose] def hadamard (O₁ O₂ : TopOperad.{v}) : TopOperad.{v} :=
  @TopOperad.mk (Operad.hadamard O₁.toOperad O₂.toOperad)
    (fun I _ ↦ @instTopologicalSpaceProd (O₁.Op I) (O₂.Op I) _ _)
    (fun e ↦ (O₁.continuous_reindex e).prodMap (O₂.continuous_reindex e))
    (fun {I} _ {J} _ ↦ by
      let _ : TopologicalSpace (O₁.Op I × O₂.Op I) := instTopologicalSpaceProd
      let _ : ∀ i, TopologicalSpace (O₁.Op (J i) × O₂.Op (J i)) := fun _ ↦ instTopologicalSpaceProd
      let _ : TopologicalSpace (O₁.Op (Σ i, J i) × O₂.Op (Σ i, J i)) := instTopologicalSpaceProd
      have h1 : Continuous (fun p : (O₁.Op I × O₂.Op I) × (∀ i, O₁.Op (J i) × O₂.Op (J i)) ↦
          O₁.comp p.1.1 (fun i ↦ (p.2 i).1)) :=
        O₁.continuous_comp.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_pi fun i ↦ continuous_fst.comp ((continuous_apply i).comp continuous_snd)))
      have h2 : Continuous (fun p : (O₁.Op I × O₂.Op I) × (∀ i, O₁.Op (J i) × O₂.Op (J i)) ↦
          O₂.comp p.1.2 (fun i ↦ (p.2 i).2)) :=
        O₂.continuous_comp.comp ((continuous_snd.comp continuous_fst).prodMk
          (continuous_pi fun i ↦ continuous_snd.comp ((continuous_apply i).comp continuous_snd)))
      exact h1.prodMk h2)

/-- Underlying set-operad of `TopOperad.hadamard O₁ O₂`. -/
@[simp, grind =] lemma hadamard_toOperad (O₁ O₂ : TopOperad.{v}) :
    (hadamard O₁ O₂).toOperad = Operad.hadamard O₁.toOperad O₂.toOperad := rfl

/-- Arity space of `TopOperad.hadamard O₁ O₂` at input set `I`. -/
lemma hadamard_op (O₁ O₂ : TopOperad.{v}) (I : Type) [Finite I] :
    (hadamard O₁ O₂).Op I = (O₁.Op I × O₂.Op I) := rfl

/-- Operadic unit of `TopOperad.hadamard O₁ O₂`. -/
@[simp, grind =] lemma hadamard_unit (O₁ O₂ : TopOperad.{v}) :
    (hadamard O₁ O₂).unit = (O₁.unit, O₂.unit) := rfl

/-- Reindexing in `TopOperad.hadamard O₁ O₂` acts componentwise. -/
@[grind =] lemma hadamard_reindex (O₁ O₂ : TopOperad.{v}) {I I' : Type}
    [Finite I] [Finite I'] (e : I' ≃ I) (θ : (hadamard O₁ O₂).Op I) :
    (hadamard O₁ O₂).reindex e θ = (O₁.reindex e θ.1, O₂.reindex e θ.2) := rfl

/-- Simultaneous composition in `TopOperad.hadamard O₁ O₂` acts componentwise. -/
@[grind =] lemma hadamard_comp (O₁ O₂ : TopOperad.{v}) {I : Type} [Finite I]
    {J : I → Type} [∀ i, Finite (J i)]
    (θ : (hadamard O₁ O₂).Op I) (φ : ∀ i, (hadamard O₁ O₂).Op (J i)) :
    (hadamard O₁ O₂).comp θ φ =
      (O₁.comp θ.1 (fun i ↦ (φ i).1), O₂.comp θ.2 (fun i ↦ (φ i).2)) := rfl

/-- First projection morphism `hadamard O₁ O₂ ⟶ O₁`. -/
@[expose] def hadamardFst (O₁ O₂ : TopOperad.{v}) : hadamard O₁ O₂ ⟶ O₁ where
  toHom := Operad.hadamardFst O₁.toOperad O₂.toOperad
  continuous_app := continuous_fst

/-- Underlying `Operad` morphism of `TopOperad.hadamardFst O₁ O₂`. -/
@[simp, grind =] lemma hadamardFst_toHom (O₁ O₂ : TopOperad.{v}) :
    (hadamardFst O₁ O₂).toHom = Operad.hadamardFst O₁.toOperad O₂.toOperad := rfl

/-- Component evaluation of `TopOperad.hadamardFst O₁ O₂`. -/
@[grind =] lemma hadamardFst_app (O₁ O₂ : TopOperad.{v}) {I : Type} [Finite I]
    (θ : (hadamard O₁ O₂).Op I) : (hadamardFst O₁ O₂).app θ = θ.1 := rfl

/-- Second projection morphism `hadamard O₁ O₂ ⟶ O₂`. -/
@[expose] def hadamardSnd (O₁ O₂ : TopOperad.{v}) : hadamard O₁ O₂ ⟶ O₂ where
  toHom := Operad.hadamardSnd O₁.toOperad O₂.toOperad
  continuous_app := continuous_snd

/-- Underlying `Operad` morphism of `TopOperad.hadamardSnd O₁ O₂`. -/
@[simp, grind =] lemma hadamardSnd_toHom (O₁ O₂ : TopOperad.{v}) :
    (hadamardSnd O₁ O₂).toHom = Operad.hadamardSnd O₁.toOperad O₂.toOperad := rfl

/-- Component evaluation of `TopOperad.hadamardSnd O₁ O₂`. -/
@[grind =] lemma hadamardSnd_app (O₁ O₂ : TopOperad.{v}) {I : Type} [Finite I]
    (θ : (hadamard O₁ O₂).Op I) : (hadamardSnd O₁ O₂).app θ = θ.2 := rfl

/-- Universal pairing morphism `Q ⟶ hadamard O₁ O₂` of two topological operad morphisms
`f₁ : Q ⟶ O₁` and `f₂ : Q ⟶ O₂`. -/
@[expose] def hadamardLift {Q O₁ O₂ : TopOperad.{v}} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂) :
    Q ⟶ hadamard O₁ O₂ where
  toHom := Operad.hadamardLift f₁.toHom f₂.toHom
  continuous_app := f₁.continuous_app.prodMk f₂.continuous_app

/-- Underlying `Operad` morphism of `TopOperad.hadamardLift f₁ f₂`. -/
@[simp, grind =] lemma hadamardLift_toHom {Q O₁ O₂ : TopOperad.{v}} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂) :
    (hadamardLift f₁ f₂).toHom = Operad.hadamardLift f₁.toHom f₂.toHom := rfl

/-- Component evaluation of `TopOperad.hadamardLift f₁ f₂`. -/
@[simp, grind =] lemma hadamardLift_app {Q O₁ O₂ : TopOperad.{v}} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂)
    {I : Type} [Finite I] (θ : Q.Op I) :
    (hadamardLift f₁ f₂).app θ = (f₁.app θ, f₂.app θ) := rfl

/-- Composing `TopOperad.hadamardLift f₁ f₂` with the first projection recovers `f₁`. -/
@[simp, grind =] lemma hadamardLift_fst {Q O₁ O₂ : TopOperad.{v}} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂) :
    hadamardLift f₁ f₂ ≫ hadamardFst O₁ O₂ = f₁ := by ext; rfl

/-- Composing `TopOperad.hadamardLift f₁ f₂` with the second projection recovers `f₂`. -/
@[simp, grind =] lemma hadamardLift_snd {Q O₁ O₂ : TopOperad.{v}} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂) :
    hadamardLift f₁ f₂ ≫ hadamardSnd O₁ O₂ = f₂ := by ext; rfl

/-- Morphisms into `TopOperad.hadamard O₁ O₂` are determined by their two projections. -/
lemma hom_ext_hadamard {Q O₁ O₂ : TopOperad.{v}} {f g : Q ⟶ hadamard O₁ O₂}
    (h₁ : f ≫ hadamardFst O₁ O₂ = g ≫ hadamardFst O₁ O₂)
    (h₂ : f ≫ hadamardSnd O₁ O₂ = g ≫ hadamardSnd O₁ O₂) : f = g :=
  Hom.ext (congrArg Operad.Hom.app
    (Operad.hom_ext_hadamard (congrArg Hom.toHom h₁) (congrArg Hom.toHom h₂)))

/-- The Hadamard product `hadamard O₁ O₂` with `hadamardFst` and `hadamardSnd` is a categorical
binary product in `TopOperad.{v}`. -/
def hadamardIsLimit (O₁ O₂ : TopOperad.{v}) :
    Limits.IsLimit (Limits.BinaryFan.mk (hadamardFst O₁ O₂) (hadamardSnd O₁ O₂)) :=
  Limits.BinaryFan.IsLimit.mk _ (fun f₁ f₂ ↦ hadamardLift f₁ f₂)
    (fun f₁ f₂ ↦ hadamardLift_fst f₁ f₂)
    (fun f₁ f₂ ↦ hadamardLift_snd f₁ f₂)
    fun f₁ f₂ _ hm₁ hm₂ ↦ hom_ext_hadamard
      (hm₁.trans (hadamardLift_fst f₁ f₂).symm)
      (hm₂.trans (hadamardLift_snd f₁ f₂).symm)

/-- The category `TopOperad.{v}` has all binary products, realized by the Hadamard product. -/
instance instHasBinaryProducts : Limits.HasBinaryProducts TopOperad.{v} :=
  have : ∀ O₁ O₂ : TopOperad.{v}, Limits.HasBinaryProduct O₁ O₂ := fun O₁ O₂ ↦
    Limits.HasLimit.mk ⟨_, hadamardIsLimit O₁ O₂⟩
  Limits.hasBinaryProducts_of_hasLimit_pair TopOperad.{v}

/-- The category `TopOperad.{v}` has all finite products. -/
instance instHasFiniteProducts : Limits.HasFiniteProducts TopOperad.{v} :=
  hasFiniteProducts_of_has_binary_and_terminal

end LimitsAndProducts

section TopologicalAlgebras

/-- A jointly continuous topological `O`-algebra structure on a topological space `X : Type u`,
equipped with evaluation maps `act : O.Op I → (I → X) → X` jointly continuous on
`O.Op I × (I → X)` and compatible with `unit`, `reindex`, and `comp`. -/
@[ext]
structure AlgStruct (O : TopOperad.{v}) (X : Type u) [TopologicalSpace X] :
    Type (max 1 v u) where
  /-- Evaluation of `I`-ary operations of `O` on `I`-tuples in `X`. -/
  act : {I : Type} → [Finite I] → O.Op I → (I → X) → X
  /-- Joint continuity of `(θ, x) ↦ act θ x` on `O.Op I × (I → X)`. -/
  continuous_act : ∀ {I : Type} [Finite I],
    Continuous (fun p : O.Op I × (I → X) ↦ act p.1 p.2)
  /-- Unitality of `O.unit` on unary tuples. -/
  act_unit : ∀ (x : PUnit → X), act O.unit x = x PUnit.unit
  /-- Contravariant equivariance under bijection reindexing. -/
  act_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I)
    (θ : O.Op I) (x : I' → X), act (O.reindex e θ) x = act θ (x ∘ e.symm)
  /-- Compatibility with simultaneous operadic substitution. -/
  act_comp : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    (θ : O.Op I) (φ : ∀ i, O.Op (J i)) (x : (Σ i, J i) → X),
    act (O.comp θ φ) x = act θ (fun i ↦ act (φ i) (fun j ↦ x ⟨i, j⟩))

attribute [simp, grind =] AlgStruct.act_unit AlgStruct.act_reindex AlgStruct.act_comp

namespace AlgStruct

section General

variable {O : TopOperad.{v}} {X : Type u} [TopologicalSpace X] (S : AlgStruct O X)

/-- Equivariant form `S.act (O.reindex e θ) (x ∘ e) = S.act θ x` of `act_reindex`. -/
theorem act_reindex_comp {I I' : Type} [Finite I] [Finite I'] (e : I' ≃ I)
    (θ : O.Op I) (x : I → X) :
    S.act (O.reindex e θ) (x ∘ e) = S.act θ x := by
  rw [S.act_reindex]
  exact congrArg (S.act θ) (funext fun i ↦ congrArg x (e.apply_symm_apply i))

/-- Continuity of `x ↦ S.act θ x` for each fixed operation `θ : O.Op I`. -/
theorem continuous_act_right {I : Type} [Finite I] (θ : O.Op I) :
    Continuous (S.act θ) :=
  S.continuous_act.comp (Continuous.prodMk_right θ)

/-- Continuity of `θ ↦ S.act θ x` for each fixed input tuple `x : I → X`. -/
theorem continuous_act_left {I : Type} [Finite I] (x : I → X) :
    Continuous (fun θ : O.Op I ↦ S.act θ x) :=
  S.continuous_act.comp (Continuous.prodMk_left x)

/-- Unconditional compact-open currying `C(O.Op I, C(I → X, X))` of the jointly continuous
evaluation map `(θ, x) ↦ S.act θ x` (requiring no local compactness assumptions on `X`). -/
def actContinuousMap {I : Type} [Finite I] : C(O.Op I, C(I → X, X)) :=
  ContinuousMap.curry ⟨fun p : O.Op I × (I → X) ↦ S.act p.1 p.2, S.continuous_act⟩

/-- Definitional unfolding of `TopOperad.AlgStruct.actContinuousMap`. -/
lemma actContinuousMap_def {I : Type} [Finite I] :
    S.actContinuousMap (I := I) =
      ContinuousMap.curry ⟨fun p : O.Op I × (I → X) ↦ S.act p.1 p.2, S.continuous_act⟩ := by rfl

/-- Evaluation of `TopOperad.AlgStruct.actContinuousMap` agrees with `S.act`. -/
@[simp, grind =] lemma actContinuousMap_apply {I : Type} [Finite I] (θ : O.Op I) (x : I → X) :
    S.actContinuousMap θ x = S.act θ x := by rfl

end General

/-- Pullback of a topological `O₂`-algebra structure on `X` along a topological operad morphism
`ψ : O₁ ⟶ O₂`. -/
@[expose] def restrict {O₁ O₂ : TopOperad.{v}} (ψ : O₁ ⟶ O₂) {X : Type u} [TopologicalSpace X]
    (S : AlgStruct O₂ X) : AlgStruct O₁ X where
  act θ x := S.act (ψ.app θ) x
  continuous_act := S.continuous_act.comp (ψ.continuous_app.prodMap continuous_id)
  act_unit x := by rw [ψ.map_unit, S.act_unit]
  act_reindex e θ x := by rw [ψ.map_reindex, S.act_reindex]
  act_comp θ φ x := by rw [ψ.map_comp, S.act_comp]

/-- Action of a restricted algebra structure `S.restrict ψ` evaluates `S.act` on `ψ.app θ`. -/
@[simp, grind =] lemma restrict_act {O₁ O₂ : TopOperad.{v}} (ψ : O₁ ⟶ O₂)
    {X : Type u} [TopologicalSpace X] (S : AlgStruct O₂ X) {I : Type} [Finite I]
    (θ : O₁.Op I) (x : I → X) : (S.restrict ψ).act θ x = S.act (ψ.app θ) x := rfl

/-- Restricting a topological algebra structure along `𝟙 O` leaves it unchanged. -/
@[simp, grind =] lemma restrict_id {O : TopOperad.{v}} {X : Type u} [TopologicalSpace X]
    (S : AlgStruct O X) : S.restrict (𝟙 O) = S := rfl

/-- Restricting along a composite operad morphism `φ ≫ ψ` composes contravariantly. -/
@[simp, grind =] lemma restrict_comp {O₁ O₂ O₃ : TopOperad.{v}} (φ : O₁ ⟶ O₂) (ψ : O₂ ⟶ O₃)
    {X : Type u} [TopologicalSpace X] (S : AlgStruct O₃ X) :
    S.restrict (φ ≫ ψ) = (S.restrict ψ).restrict φ := rfl

/-- Transport a topological `O`-algebra structure across a homeomorphism `e : X ≃ₜ Y`. -/
def ofHomeomorph {O : TopOperad.{v}} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (S : AlgStruct O X) (e : X ≃ₜ Y) : AlgStruct O Y where
  act θ y := e (S.act θ (e.symm ∘ y))
  continuous_act := e.continuous.comp <| S.continuous_act.comp <|
    continuous_fst.prodMk (continuous_pi fun i ↦
      e.symm.continuous.comp ((continuous_apply i).comp continuous_snd))
  act_unit y := by simp [Function.comp_def]
  act_reindex σ θ y := by rw [S.act_reindex]; rfl
  act_comp θ φ y := by
    rw [S.act_comp]
    exact congrArg e (congrArg (S.act θ) (funext fun i ↦ by simp [Function.comp_def]))

/-- Action of `S.ofHomeomorph e` conjugates `S.act` by `e` and `e.symm`. -/
@[simp, grind =] lemma ofHomeomorph_act {O : TopOperad.{v}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (S : AlgStruct O X) (e : X ≃ₜ Y)
    {I : Type} [Finite I] (θ : O.Op I) (y : I → Y) :
    (S.ofHomeomorph e).act θ y = e (S.act θ (e.symm ∘ y)) := by rfl

/-- Transporting an algebra structure along `Homeomorph.refl X` leaves it unchanged. -/
@[simp, grind =] lemma ofHomeomorph_refl {O : TopOperad.{v}} {X : Type u} [TopologicalSpace X]
    (S : AlgStruct O X) : S.ofHomeomorph (Homeomorph.refl X) = S := by rfl

/-- Binary product of two topological `O`-algebra structures on `X × Y`. -/
def prod {O : TopOperad.{v}} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (SX : AlgStruct O X) (SY : AlgStruct O Y) : AlgStruct O (X × Y) where
  act θ xy := (SX.act θ (fun i ↦ (xy i).1), SY.act θ (fun i ↦ (xy i).2))
  continuous_act :=
    have hX := continuous_pi fun i ↦ continuous_fst.comp ((continuous_apply i).comp continuous_snd)
    have hY := continuous_pi fun i ↦ continuous_snd.comp ((continuous_apply i).comp continuous_snd)
    (SX.continuous_act.comp (continuous_fst.prodMk hX)).prodMk
      (SY.continuous_act.comp (continuous_fst.prodMk hY))
  act_unit xy := Prod.ext (SX.act_unit fun u ↦ (xy u).1) (SY.act_unit fun u ↦ (xy u).2)
  act_reindex e θ xy :=
    Prod.ext (SX.act_reindex e θ fun i ↦ (xy i).1) (SY.act_reindex e θ fun i ↦ (xy i).2)
  act_comp θ φ xy :=
    Prod.ext (SX.act_comp θ φ fun p ↦ (xy p).1) (SY.act_comp θ φ fun p ↦ (xy p).2)

/-- Action of the product algebra structure `SX.prod SY` acts componentwise. -/
@[simp, grind =] lemma prod_act {O : TopOperad.{v}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (SX : AlgStruct O X) (SY : AlgStruct O Y)
    {I : Type} [Finite I] (θ : O.Op I) (xy : I → X × Y) :
    (SX.prod SY).act θ xy = (SX.act θ (fun i ↦ (xy i).1), SY.act θ (fun i ↦ (xy i).2)) := by rfl

end AlgStruct

/-- Bundled category object of topological `O`-algebras in `Type u`. -/
structure TopAlg (O : TopOperad.{v}) : Type (max (v + 1) (u + 1)) where
  /-- Underlying topological space carrier. -/
  carrier : Type u
  /-- Topology on `carrier`. -/
  [topCarrier : TopologicalSpace carrier]
  /-- Jointly continuous `O`-algebra structure on `carrier`. -/
  str : AlgStruct O carrier

attribute [instance] TopAlg.topCarrier

namespace TopAlg

/-- Coercion from a bundled `TopAlg O` to its underlying carrier type. -/
instance instCoeSort (O : TopOperad.{v}) : CoeSort (TopAlg.{v, u} O) (Type u) :=
  ⟨TopAlg.carrier⟩

/-- Evaluate an `I`-ary operation `θ : O.Op I` on an `I`-tuple in `A : TopAlg O`. -/
abbrev act {O : TopOperad.{v}} (A : TopAlg.{v, u} O) {I : Type} [Finite I]
    (θ : O.Op I) (x : I → A) : A :=
  A.str.act θ x

/-- Continuous `O`-algebra morphisms `A ⟶ B` between bundled topological `O`-algebras. -/
@[ext]
structure Hom {O : TopOperad.{v}} (A B : TopAlg.{v, u} O) : Type u where
  /-- Underlying continuous map `C(A, B)`. -/
  hom : C(A, B)
  /-- Equivariance with respect to all `I`-ary operations of `O`. -/
  map_act : ∀ {I : Type} [Finite I] (θ : O.Op I) (x : I → A),
    hom (A.act θ x) = B.act θ (hom ∘ x)

attribute [simp, grind =] Hom.map_act

/-- Category structure on `TopAlg.{v, u} O` with identity and composition of continuous `O`-algebra
morphisms. -/
instance instCategory (O : TopOperad.{v}) : Category.{u} (TopAlg.{v, u} O) where
  Hom := Hom
  id A :=
    { hom := ContinuousMap.id A
      map_act := fun _ _ ↦ rfl }
  comp f g :=
    { hom := g.hom.comp f.hom
      map_act := fun θ x ↦ (congrArg g.hom (f.map_act θ x)).trans (g.map_act θ (f.hom ∘ x)) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Extensionality for morphisms in `TopAlg O` via pointwise equality on `A`. -/
@[ext] lemma hom_ext {O : TopOperad.{v}} {A B : TopAlg.{v, u} O} {f g : A ⟶ B}
    (h : ∀ x : A, f.hom x = g.hom x) : f = g :=
  Hom.ext (ContinuousMap.ext h)

/-- Underlying continuous map of the identity morphism in `TopAlg O`. -/
@[simp, grind =] lemma id_hom {O : TopOperad.{v}} (A : TopAlg.{v, u} O) :
    (𝟙 A : A ⟶ A).hom = ContinuousMap.id A := rfl

/-- Underlying continuous map of a composite morphism in `TopAlg O`. -/
@[simp, grind =] lemma comp_hom {O : TopOperad.{v}} {A B D : TopAlg.{v, u} O}
    (f : A ⟶ B) (g : B ⟶ D) : (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Faithful forgetful functor `TopAlg.{v, u} O ⥤ TopCat.{u}` to bundled topological spaces. -/
@[expose] def forget (O : TopOperad.{v}) : TopAlg.{v, u} O ⥤ TopCat.{u} where
  obj A := TopCat.of A.carrier
  map f := TopCat.ofHom f.hom

/-- Definitional unfolding of `TopAlg.forget`. -/
lemma forget_def (O : TopOperad.{v}) :
    forget.{v, u} O =
      { obj := fun A ↦ TopCat.of A.carrier
        map := fun f ↦ TopCat.ofHom f.hom } := rfl

/-- Object action of `TopAlg.forget O`. -/
@[simp, grind =] lemma forget_obj (O : TopOperad.{v}) (A : TopAlg.{v, u} O) :
    (forget.{v, u} O).obj A = TopCat.of A.carrier := rfl

/-- Morphism action of `TopAlg.forget O`. -/
@[simp, grind =] lemma forget_map {O : TopOperad.{v}} {A B : TopAlg.{v, u} O} (f : A ⟶ B) :
    (forget.{v, u} O).map f = TopCat.ofHom f.hom := rfl

/-- The forgetful functor `TopAlg.forget O : TopAlg O ⥤ TopCat` is faithful. -/
instance instFaithfulForget (O : TopOperad.{v}) : (forget.{v, u} O).Faithful where
  map_injective h := Hom.ext (congrArg TopCat.Hom.hom h)

/-- Construct an isomorphism `A ≅ B` in `TopAlg O` from a homeomorphism `e : A ≃ₜ B` commuting with
all `O`-operations. -/
def isoOfHomeomorph {O : TopOperad.{v}} {A B : TopAlg.{v, u} O} (e : A ≃ₜ B)
    (he : ∀ {I : Type} [Finite I] (θ : O.Op I) (x : I → A),
      e (A.act θ x) = B.act θ (e ∘ x)) : A ≅ B where
  hom := { hom := e, map_act := he }
  inv :=
    { hom := e.symm
      map_act := fun θ y ↦ e.injective <| by
        change e (e.symm (B.act θ y)) = e (A.act θ (e.symm ∘ y))
        rw [e.apply_symm_apply, he]
        exact congrArg (B.act θ) (funext fun i ↦ (e.apply_symm_apply (y i)).symm) }
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

/-- Forward evaluation of `TopAlg.isoOfHomeomorph`. -/
@[simp, grind =] lemma isoOfHomeomorph_hom_apply {O : TopOperad.{v}} {A B : TopAlg.{v, u} O}
    (e : A ≃ₜ B) (he : ∀ {I : Type} [Finite I] (θ : O.Op I) (x : I → A),
      e (A.act θ x) = B.act θ (e ∘ x)) (x : A) :
    (isoOfHomeomorph e he).hom.hom x = e x := by rfl

/-- Inverse evaluation of `TopAlg.isoOfHomeomorph`. -/
@[simp, grind =] lemma isoOfHomeomorph_inv_apply {O : TopOperad.{v}} {A B : TopAlg.{v, u} O}
    (e : A ≃ₜ B) (he : ∀ {I : Type} [Finite I] (θ : O.Op I) (x : I → A),
      e (A.act θ x) = B.act θ (e ∘ x)) (y : B) :
    (isoOfHomeomorph e he).inv.hom y = e.symm y := by rfl

/-- Canonical isomorphism in `TopAlg O` between `A` and the algebra transported along `e : A ≃ₜ Y`.
-/
def transportIso {O : TopOperad.{v}} (A : TopAlg.{v, u} O) {Y : Type u} [TopologicalSpace Y]
    (e : A ≃ₜ Y) : A ≅ ⟨Y, A.str.ofHomeomorph e⟩ :=
  isoOfHomeomorph (B := ⟨Y, A.str.ofHomeomorph e⟩) e fun θ x ↦
    congrArg e (congrArg (A.act θ) (funext fun i ↦ (e.symm_apply_apply (x i)).symm))

/-- Contravariant restriction functor `TopAlg O₂ ⥤ TopAlg O₁` along a topological operad morphism
`ψ : O₁ ⟶ O₂`. -/
@[expose] def restrict {O₁ O₂ : TopOperad.{v}} (ψ : O₁ ⟶ O₂) :
    TopAlg.{v, u} O₂ ⥤ TopAlg.{v, u} O₁ where
  obj A := ⟨A.carrier, A.str.restrict ψ⟩
  map f :=
    { hom := f.hom
      map_act := fun θ x ↦ f.map_act (ψ.app θ) x }

/-- Underlying carrier of a restricted topological algebra `(TopAlg.restrict ψ).obj A`. -/
@[simp, grind =] lemma restrict_obj_carrier {O₁ O₂ : TopOperad.{v}} (ψ : O₁ ⟶ O₂)
    (A : TopAlg.{v, u} O₂) : ((restrict.{v, u} ψ).obj A).carrier = A.carrier := rfl

/-- Algebra structure of a restricted topological algebra `(TopAlg.restrict ψ).obj A`. -/
@[simp, grind =] lemma restrict_obj_str {O₁ O₂ : TopOperad.{v}} (ψ : O₁ ⟶ O₂)
    (A : TopAlg.{v, u} O₂) : ((restrict.{v, u} ψ).obj A).str = A.str.restrict ψ := rfl

/-- Underlying continuous map of `(TopAlg.restrict ψ).map f`. -/
@[simp, grind =] lemma restrict_map_hom {O₁ O₂ : TopOperad.{v}} (ψ : O₁ ⟶ O₂)
    {A B : TopAlg.{v, u} O₂} (f : A ⟶ B) : ((restrict.{v, u} ψ).map f).hom = f.hom := rfl

/-- Restricting topological algebras along `𝟙 O` is the identity functor. -/
@[simp, grind =] theorem restrict_id (O : TopOperad.{v}) :
    restrict.{v, u} (𝟙 O) = 𝟭 (TopAlg.{v, u} O) := rfl

/-- Restricting topological algebras along `φ ≫ ψ` composes contravariantly. -/
@[simp, grind =] theorem restrict_comp {O₁ O₂ O₃ : TopOperad.{v}} (φ : O₁ ⟶ O₂) (ψ : O₂ ⟶ O₃) :
    restrict.{v, u} (φ ≫ ψ) = restrict.{v, u} ψ ⋙ restrict.{v, u} φ := rfl

/-- Binary product of two bundled topological `O`-algebras. -/
@[expose] def prod {O : TopOperad.{v}} (A B : TopAlg.{v, u} O) : TopAlg.{v, u} O where
  carrier := A × B
  str := A.str.prod B.str

/-- Underlying carrier of `TopAlg.prod A B` is `A × B`. -/
@[simp, grind =] lemma prod_carrier {O : TopOperad.{v}} (A B : TopAlg.{v, u} O) :
    (prod A B).carrier = (A × B) := rfl

/-- Algebra structure of `TopAlg.prod A B` is `A.str.prod B.str`. -/
@[simp, grind =] lemma prod_str {O : TopOperad.{v}} (A B : TopAlg.{v, u} O) :
    (prod A B).str = A.str.prod B.str := rfl

/-- First projection morphism `prod A B ⟶ A` of topological `O`-algebras. -/
def prodFst {O : TopOperad.{v}} (A B : TopAlg.{v, u} O) : prod A B ⟶ A where
  hom := ContinuousMap.fst
  map_act _ _ := rfl

/-- Underlying continuous map of `TopAlg.prodFst A B` is `ContinuousMap.fst`. -/
@[simp, grind =] lemma prodFst_hom {O : TopOperad.{v}} (A B : TopAlg.{v, u} O) :
    (prodFst A B).hom = ContinuousMap.fst := by rfl

/-- Second projection morphism `prod A B ⟶ B` of topological `O`-algebras. -/
def prodSnd {O : TopOperad.{v}} (A B : TopAlg.{v, u} O) : prod A B ⟶ B where
  hom := ContinuousMap.snd
  map_act _ _ := rfl

/-- Underlying continuous map of `TopAlg.prodSnd A B` is `ContinuousMap.snd`. -/
@[simp, grind =] lemma prodSnd_hom {O : TopOperad.{v}} (A B : TopAlg.{v, u} O) :
    (prodSnd A B).hom = ContinuousMap.snd := by rfl

/-- Universal pairing morphism `Q ⟶ prod A B` of two topological `O`-algebra morphisms. -/
def prodLift {O : TopOperad.{v}} {Q A B : TopAlg.{v, u} O} (f : Q ⟶ A) (g : Q ⟶ B) :
    Q ⟶ prod A B where
  hom := f.hom.prodMk g.hom
  map_act θ x := Prod.ext (f.map_act θ x) (g.map_act θ x)

/-- Underlying continuous map of `TopAlg.prodLift f g` is `f.hom.prodMk g.hom`. -/
@[simp, grind =] lemma prodLift_hom {O : TopOperad.{v}} {Q A B : TopAlg.{v, u} O}
    (f : Q ⟶ A) (g : Q ⟶ B) : (prodLift f g).hom = f.hom.prodMk g.hom := by rfl

/-- Composing `TopAlg.prodLift f g` with the first projection recovers `f`. -/
@[simp, grind =] lemma prodLift_fst {O : TopOperad.{v}} {Q A B : TopAlg.{v, u} O}
    (f : Q ⟶ A) (g : Q ⟶ B) : prodLift f g ≫ prodFst A B = f := by ext; rfl

/-- Composing `TopAlg.prodLift f g` with the second projection recovers `g`. -/
@[simp, grind =] lemma prodLift_snd {O : TopOperad.{v}} {Q A B : TopAlg.{v, u} O}
    (f : Q ⟶ A) (g : Q ⟶ B) : prodLift f g ≫ prodSnd A B = g := by ext; rfl

/-- Morphisms into `TopAlg.prod A B` are determined by their two projections. -/
lemma hom_ext_prod {O : TopOperad.{v}} {Q A B : TopAlg.{v, u} O} {f g : Q ⟶ prod A B}
    (h₁ : f ≫ prodFst A B = g ≫ prodFst A B)
    (h₂ : f ≫ prodSnd A B = g ≫ prodSnd A B) : f = g := by
  ext q
  exact Prod.ext (congrArg (fun k : Q ⟶ A ↦ k.hom q) h₁)
    (congrArg (fun k : Q ⟶ B ↦ k.hom q) h₂)

/-- `TopAlg.prod A B` is a categorical binary product in `TopAlg.{v, u} O`. -/
def prodIsLimit {O : TopOperad.{v}} (A B : TopAlg.{v, u} O) :
    Limits.IsLimit (Limits.BinaryFan.mk (prodFst A B) (prodSnd A B)) :=
  Limits.BinaryFan.IsLimit.mk _ (fun f g ↦ prodLift f g)
    (fun f g ↦ prodLift_fst f g)
    (fun f g ↦ prodLift_snd f g)
    fun f g _ hm₁ hm₂ ↦ hom_ext_prod
      (hm₁.trans (prodLift_fst f g).symm)
      (hm₂.trans (prodLift_snd f g).symm)

/-- The category `TopAlg.{v, u} O` has all binary products. -/
instance instHasBinaryProducts (O : TopOperad.{v}) :
    Limits.HasBinaryProducts (TopAlg.{v, u} O) :=
  have : ∀ A B : TopAlg.{v, u} O, Limits.HasBinaryProduct A B := fun A B ↦
    Limits.HasLimit.mk ⟨_, prodIsLimit A B⟩
  Limits.hasBinaryProducts_of_hasLimit_pair (TopAlg.{v, u} O)

end TopAlg

end TopologicalAlgebras

section FreeSymmetric

/-- A topological symmetric operad `O` has free symmetric group actions (`Σ`-free arities) if no
nontrivial permutation `g : Equiv.Perm I` fixes any operation `θ : O.Op I`. -/
class IsFreeSymmetric (O : TopOperad.{v}) : Prop where
  /-- Fixed-point freeness of `O.reindex g` for `g : Equiv.Perm I`. -/
  eq_one_of_reindex_eq : ∀ {I : Type} [Finite I] (g : Equiv.Perm I) (θ : O.Op I),
    O.reindex g θ = θ → g = 1

/-- Definitional characterization of `TopOperad.IsFreeSymmetric`. -/
theorem isFreeSymmetric_iff (O : TopOperad.{v}) :
    IsFreeSymmetric O ↔ ∀ {I : Type} [Finite I] (g : Equiv.Perm I) (θ : O.Op I),
      O.reindex g θ = θ → g = 1 :=
  ⟨fun h ↦ h.eq_one_of_reindex_eq, fun h ↦ ⟨h⟩⟩

/-- Positive witness: the initial topological operad `TopOperad.idOperad` is `Σ`-free because its
only nonempty arities are subsingletons. -/
theorem isFreeSymmetric_idOperad : idOperad.{v}.IsFreeSymmetric :=
  ⟨fun _ θ _ ↦ Equiv.Perm.ext fun _ ↦ θ.down.injective (Subsingleton.elim _ _)⟩

/-- The binary arity space `(TopOperad.discrete Operad.assoc).Op (Fin 2)` is nontrivial, containing
both the standard order and its dual. -/
theorem nontrivial_discrete_assoc_finTwo :
    Nontrivial ((discrete Operad.assoc.{v}).Op (Fin 2)) :=
  ⟨⟨Operad.assocStdOp 2, (Operad.assocOp.{v}).app (Operad.assocStdOp 2),
    (Operad.assocOp_fin_two_ne.{v}).symm⟩⟩

/-- Nontrivial positive witness: the discrete topological associative operad
`TopOperad.discrete Operad.assoc` is `Σ`-free, since no nontrivial permutation preserves a linear
order on a finite set. -/
theorem isFreeSymmetric_discrete_assoc : (discrete Operad.assoc.{v}).IsFreeSymmetric := by
  refine ⟨fun {I} _ g θ hθ ↦ ?_⟩
  let _ : LinearOrder I := θ.down
  have hle : ∀ x y : I, x ≤ y ↔ g x ≤ g y := fun x y ↦ by
    have hdown : Operad.pullbackLinearOrder g θ.down = θ.down :=
      (Operad.assoc_reindex_down g (θ : Operad.assoc.{v}.Op I)).symm.trans (congrArg ULift.down hθ)
    exact (congrFun (congrFun (congrArg (fun l : LinearOrder I ↦ l.le) hdown) x) y).symm.to_iff
  have hlt : ∀ x y : I, x < y ↔ g x < g y := fun x y ↦ by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hle x y, g.injective.ne_iff]
  classical
  let _ : Fintype I := Fintype.ofFinite I
  by_contra hg
  have hne : (Finset.univ.filter fun i : I ↦ g i ≠ i).Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, g i ≠ i := Classical.not_forall.mp fun hall ↦ hg (Equiv.Perm.ext hall)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  set s := Finset.univ.filter fun i : I ↦ g i ≠ i
  set m := s.min' hne
  have hm_ne : g m ≠ m := (Finset.mem_filter.mp (Finset.min'_mem s hne)).2
  have hm_le : ∀ x : I, g x ≠ x → m ≤ x := fun x hx ↦
    Finset.min'_le s x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  rcases lt_or_gt_of_ne hm_ne with hlt_gm | hgt_gm
  · have hgg : g (g m) ≠ g m := fun h ↦ hm_ne (g.injective h)
    exact (lt_irrefl m) (lt_of_le_of_lt (hm_le (g m) hgg) hlt_gm)
  · have hginv_ne : g (g.symm m) ≠ g.symm m := by
      rw [g.apply_symm_apply]
      intro h
      exact hm_ne ((congrArg g h).trans (g.apply_symm_apply m))
    have hginv_lt : g.symm m < m := by
      rw [hlt (g.symm m) m, g.apply_symm_apply]
      exact hgt_gm
    exact (lt_irrefl m) (lt_of_le_of_lt (hm_le (g.symm m) hginv_ne) hginv_lt)

/-- Negative witness: the terminal commutative topological operad `TopOperad.comm` is not `Σ`-free,
since the nontrivial transposition `Equiv.swap 0 1` in `Equiv.Perm (Fin 2)` fixes its unique binary
operation. -/
theorem not_isFreeSymmetric_comm : ¬ comm.{v}.IsFreeSymmetric := by
  intro h
  have h1 : Equiv.swap (0 : Fin 2) 1 = 1 :=
    h.eq_one_of_reindex_eq (I := Fin 2) (Equiv.swap (0 : Fin 2) 1) PUnit.unit rfl
  have h01 : (0 : Fin 2) = 1 := by
    have := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h1
    simpa only [Equiv.swap_apply_left, Equiv.Perm.one_apply] using this.symm
  exact absurd h01 (by decide)

end FreeSymmetric

end TopOperad

end PaperLib.CategoryTheory
