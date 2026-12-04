module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Zimmer 1-Cocycles, Monod's Randomorphisms, and Random Subgroups

This module develops Zimmer 1-cocycles for group actions and Monod's measurable spaces of pointed
maps, randomorphisms, randembeddings, and random subgroups.

Given a group (or monoid) action `Λ ↷ X` and a target group (or monoid) `Γ`, a map
`α : Λ → X → Γ` is a Zimmer 1-cocycle (`PaperLib.Group.IsZimmerCocycle α`) when `α 1 x = 1` and
`α (g * h) x = α g (h • x) * α h x` for all `g, h : Λ` and `x : X`. For groups `Λ` and `Γ`, the
trivial-fiber condition `∀ g x, α g x = 1 ↔ g = 1` is equivalent to injectivity of every orbit map
`g ↦ α g x`.

Following Monod, for any pointed types `Λ` and `Γ` we define the pointed function space
`PaperLib.Group.PointedMap Λ Γ = {f : Λ → Γ // f 1 = 1}` equipped with the subspace topology
induced by the product of discrete topologies on `Λ → Γ` and the subspace `σ`-algebra induced by
the product of discrete `σ`-algebras on `Λ → Γ`. Without requiring prior topological or measurable
structure on `Λ` or `Γ`, `PointedMap Λ Γ` is a Borel, Polish, and standard Borel space whenever `Λ`
and `Γ` are countable, and measurability into `PointedMap Λ Γ` is tested on coordinatewise level
sets.

When `Λ` and `Γ` are groups, `Λ` acts continuously (and measurably when `Γ` is countable) on
`PointedMap Λ Γ` via the right-shift coboundary action `(g • f) x = f (x * g) * (f g)⁻¹`. A
`Λ`-invariant probability measure on `PointedMap Λ Γ` is a randomorphism
(`PaperLib.Group.IsRandomorphism`), a randomorphism concentrated on `PointedMap.injectiveSet Λ Γ`
is a randembedding (`PaperLib.Group.IsRandembedding`), and `Λ` is a random subgroup of `Γ`
(`PaperLib.Group.IsRandomSubgroup Λ Γ`) if a randembedding exists. For countable groups `Λ` and `Γ`,
`IsRandomSubgroup Λ Γ` holds if and only if `Λ` admits a probability-measure-preserving action
equipped with a measurable Zimmer 1-cocycle into `Γ` with trivial kernel on every fiber.

## Main declarations

- `PaperLib.Group.IsZimmerCocycle`, `PaperLib.Group.isZimmerCocycle_def`,
  `PaperLib.Group.isZimmerCocycle_iff`, `PaperLib.Group.isZimmerCocycle_iff_forall_mul`,
  `PaperLib.Group.IsZimmerCocycle.map_one`, `PaperLib.Group.IsZimmerCocycle.map_mul`,
  `PaperLib.Group.IsZimmerCocycle.map_inv`, `PaperLib.Group.IsZimmerCocycle.map_inv_smul`,
  `PaperLib.Group.IsZimmerCocycle.of_monoidHom`,
  `PaperLib.Group.IsZimmerCocycle.eq_one_iff_eq_one_iff_injective`,
  `PaperLib.Group.IsZimmerCocycle.forall_eq_one_iff_eq_one_iff_forall_injective`:
  Zimmer 1-cocycles, algebraic identities, homomorphism cocycles, and fiberwise injectivity
  characterizations.
- `PaperLib.Group.PointedMap`, `PaperLib.Group.PointedMap.instFunLike`,
  `PaperLib.Group.PointedMap.ext`, `PaperLib.Group.PointedMap.mk_apply`,
  `PaperLib.Group.PointedMap.map_one`, `PaperLib.Group.instTopologicalSpacePointedMap`,
  `PaperLib.Group.instMeasurableSpacePointedMap`, `PaperLib.Group.instBorelSpacePointedMap`,
  `PaperLib.Group.instPolishSpacePointedMap`, `PaperLib.Group.instStandardBorelSpacePointedMap`,
  `PaperLib.Group.PointedMap.measurable_eval`,
  `PaperLib.Group.PointedMap.measurable_iff_forall_measurableSet`:
  Monod's pointed map space `[Λ, Γ]` and its canonical cylinder Polish and standard Borel
  structures.
- `PaperLib.Group.PointedMap.instMulAction`, `PaperLib.Group.PointedMap.smul_apply`,
  `PaperLib.Group.PointedMap.instContinuousConstSMul`,
  `PaperLib.Group.PointedMap.instMeasurableConstSMul`,
  `PaperLib.Group.PointedMap.injectiveSet`, `PaperLib.Group.PointedMap.mem_injectiveSet_iff`,
  `PaperLib.Group.PointedMap.preimage_smul_injectiveSet`,
  `PaperLib.Group.PointedMap.measurableSet_injectiveSet`:
  the right-shift coboundary action of `Λ` on `[Λ, Γ]` and invariance/measurability of the locus of
  injective maps.
- `PaperLib.Group.IsRandomorphism`, `PaperLib.Group.isRandomorphism_def`,
  `PaperLib.Group.isRandomorphism_iff`, `PaperLib.Group.IsRandembedding`,
  `PaperLib.Group.isRandembedding_def`, `PaperLib.Group.isRandembedding_iff`,
  `PaperLib.Group.isRandembedding_iff_measure_injectiveSet_eq_one`,
  `PaperLib.Group.IsRandomSubgroup`, `PaperLib.Group.isRandomSubgroup_def`,
  `PaperLib.Group.isRandomSubgroup_iff`:
  randomorphisms, randembeddings, and random subgroups.
- `PaperLib.Group.PointedMap.ofMonoidHom`, `PaperLib.Group.IsRandembedding.dirac_ofMonoidHom`,
  `PaperLib.Group.IsRandomSubgroup.of_injective`, `PaperLib.Group.IsRandomSubgroup.refl`,
  `PaperLib.Group.IsRandomSubgroup.subgroup`, `PaperLib.Group.PointedMap.congr`,
  `PaperLib.Group.IsRandomSubgroup.congr`,
  `PaperLib.Group.isRandomSubgroup_iff_exists_zimmerCocycle`,
  `PaperLib.Group.isRandomSubgroup_iff_exists_standardBorel_zimmerCocycle`,
  `PaperLib.Group.PointedMap.injectiveSet_zmod_three_zmod_two`,
  `PaperLib.Group.not_isRandomSubgroup_zmod_three_zmod_two`:
  deterministic embeddings, isomorphism invariance, equivalence with Zimmer cocycles, and the
  pigeonhole non-embedding benchmark between `Multiplicative (ZMod 3)` and
  `Multiplicative (ZMod 2)`.
-/

public section

open Function MeasureTheory Set

namespace PaperLib.Group

/-! ### 1. Zimmer 1-cocycles -/

section ZimmerCocycleMonoid

variable {Λ Γ X : Type*} [Monoid Λ] [Monoid Γ] [MulAction Λ X]

/-- A map `α : Λ → X → Γ` is a Zimmer 1-cocycle for an action `Λ ↷ X` with values in `Γ` if
`α 1 x = 1` for all `x` and `α (g * h) x = α g (h • x) * α h x` for all `g, h : Λ` and `x : X`. -/
@[expose]
def IsZimmerCocycle (α : Λ → X → Γ) : Prop :=
  (∀ x, α 1 x = 1) ∧ ∀ g h x, α (g * h) x = α g (h • x) * α h x

theorem isZimmerCocycle_def (α : Λ → X → Γ) :
    IsZimmerCocycle α = ((∀ x, α 1 x = 1) ∧ ∀ g h x, α (g * h) x = α g (h • x) * α h x) :=
  rfl

@[grind =]
theorem isZimmerCocycle_iff {α : Λ → X → Γ} :
    IsZimmerCocycle α ↔ (∀ x, α 1 x = 1) ∧ ∀ g h x, α (g * h) x = α g (h • x) * α h x :=
  Iff.rfl

/-- Evaluation of a Zimmer 1-cocycle at the identity element `1 : Λ` yields `1 : Γ`. -/
theorem IsZimmerCocycle.map_one {α : Λ → X → Γ} (hα : IsZimmerCocycle α) (x : X) :
    α 1 x = 1 :=
  hα.1 x

/-- The multiplicative 1-cocycle identity `α (g * h) x = α g (h • x) * α h x`. -/
theorem IsZimmerCocycle.map_mul {α : Λ → X → Γ} (hα : IsZimmerCocycle α) (g h : Λ) (x : X) :
    α (g * h) x = α g (h • x) * α h x :=
  hα.2 g h x

/-- A monoid homomorphism `φ : Λ →* Γ` defines a state-independent Zimmer 1-cocycle
`(g, x) ↦ φ g`. -/
theorem IsZimmerCocycle.of_monoidHom (φ : Λ →* Γ) :
    IsZimmerCocycle (fun g (_ : X) ↦ φ g) :=
  ⟨fun _ ↦ φ.map_one, fun g h _ ↦ φ.map_mul g h⟩

/-- The constant map `(g, x) ↦ 1` is a Zimmer 1-cocycle. -/
theorem isZimmerCocycle_one : IsZimmerCocycle (fun (_ : Λ) (_ : X) ↦ (1 : Γ)) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ (mul_one 1).symm⟩

/-- Composing a Zimmer 1-cocycle with a monoid homomorphism on the target preserves the cocycle
identity. -/
theorem IsZimmerCocycle.comp_monoidHom {Γ' : Type*} [Monoid Γ'] {α : Λ → X → Γ}
    (hα : IsZimmerCocycle α) (ψ : Γ →* Γ') :
    IsZimmerCocycle (fun g x ↦ ψ (α g x)) :=
  ⟨fun x ↦ by dsimp only; rw [hα.map_one, ψ.map_one],
    fun g h x ↦ by dsimp only; rw [hα.map_mul, ψ.map_mul]⟩

/-- Pulling back a Zimmer 1-cocycle along an equivariant map on the base space preserves the
cocycle identity. -/
theorem IsZimmerCocycle.comp_equivariant {Y : Type*} [MulAction Λ Y] {α : Λ → X → Γ}
    (hα : IsZimmerCocycle α) {f : Y → X} (hf : ∀ (g : Λ) (y : Y), f (g • y) = g • f y) :
    IsZimmerCocycle (fun g y ↦ α g (f y)) :=
  ⟨fun y ↦ hα.map_one (f y), fun g h y ↦ by dsimp only; rw [hα.map_mul, hf]⟩

end ZimmerCocycleMonoid

section ZimmerCocycleTargetGroup

variable {Λ Γ X : Type*} [Monoid Λ] [Group Γ] [MulAction Λ X]

/-- When the target `Γ` is a group, the identity normalization `α 1 x = 1` follows automatically
from the multiplicative cocycle law applied to `1 * 1`. -/
theorem isZimmerCocycle_iff_forall_mul {α : Λ → X → Γ} :
    IsZimmerCocycle α ↔ ∀ g h x, α (g * h) x = α g (h • x) * α h x := by
  refine ⟨fun hα ↦ hα.2, fun hmul ↦ ⟨fun x ↦ ?_, hmul⟩⟩
  have h1 := hmul 1 1 x
  rw [one_mul, one_smul] at h1
  exact left_eq_mul.mp h1

end ZimmerCocycleTargetGroup

section ZimmerCocycleGroup

variable {Λ Γ X : Type*} [Group Λ] [Group Γ] [MulAction Λ X]

/-- Inversion formula for a Zimmer 1-cocycle evaluated at `g • x`: `α g⁻¹ (g • x) = (α g x)⁻¹`. -/
theorem IsZimmerCocycle.map_inv_smul {α : Λ → X → Γ} (hα : IsZimmerCocycle α) (g : Λ) (x : X) :
    α g⁻¹ (g • x) = (α g x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hα.map_mul, inv_mul_cancel, hα.map_one]

/-- Inversion formula for a Zimmer 1-cocycle: `α g⁻¹ x = (α g (g⁻¹ • x))⁻¹`. -/
theorem IsZimmerCocycle.map_inv {α : Λ → X → Γ} (hα : IsZimmerCocycle α) (g : Λ) (x : X) :
    α g⁻¹ x = (α g (g⁻¹ • x))⁻¹ := by
  simpa [smul_inv_smul] using hα.map_inv_smul g (g⁻¹ • x)

/-- For a Zimmer 1-cocycle between groups, two elements `g, h : Λ` agree on the fiber at `x` if and
only if `g * h⁻¹` maps `h • x` to `1`. -/
theorem IsZimmerCocycle.apply_eq_iff {α : Λ → X → Γ} (hα : IsZimmerCocycle α)
    (g h : Λ) (x : X) :
    α g x = α h x ↔ α (g * h⁻¹) (h • x) = 1 := by
  rw [hα.map_mul, inv_smul_smul, hα.map_inv_smul, mul_inv_eq_one]

/-- Characterization of trivial fibers for a Zimmer 1-cocycle: every element mapping any point to
`1` is trivial if and only if every orbit map `g ↦ α g x` is injective. -/
theorem IsZimmerCocycle.forall_eq_one_iff_eq_one_iff_forall_injective {α : Λ → X → Γ}
    (hα : IsZimmerCocycle α) :
    (∀ g x, α g x = 1 ↔ g = 1) ↔ ∀ x, Injective (fun g ↦ α g x) := by
  constructor
  · intro h x g₁ g₂ hg
    have hmul : α (g₁ * g₂⁻¹) (g₂ • x) = 1 := (hα.apply_eq_iff g₁ g₂ x).mp hg
    exact mul_inv_eq_one.mp ((h (g₁ * g₂⁻¹) (g₂ • x)).mp hmul)
  · intro hinj g x
    refine ⟨fun hgx ↦ hinj x ?_, ?_⟩
    · dsimp only
      rw [hgx, hα.map_one]
    · rintro rfl
      exact hα.map_one x

/-- Combined normalization and fiberwise-injectivity characterization of Zimmer 1-cocycles with
trivial point stabilizers in the target. -/
theorem IsZimmerCocycle.eq_one_iff_eq_one_iff_injective {α : Λ → X → Γ}
    (hα : IsZimmerCocycle α) :
    (∀ g x, α g x = 1 ↔ g = 1) ↔ ∀ x, α 1 x = 1 ∧ Injective (fun g ↦ α g x) := by
  rw [hα.forall_eq_one_iff_eq_one_iff_forall_injective]
  exact ⟨fun h x ↦ ⟨hα.map_one x, h x⟩, fun h x ↦ (h x).2⟩

end ZimmerCocycleGroup

/-! ### 2. Monod's Polish space `PointedMap Λ Γ` -/

/-- Monod's space `[Λ, Γ]` of pointed maps `{f : Λ → Γ // f 1 = 1}` preserving the identity
element. -/
@[expose]
def PointedMap (Λ Γ : Type*) [One Λ] [One Γ] : Type _ :=
  {f : Λ → Γ // f 1 = 1}

namespace PointedMap

section Basic

variable {Λ Γ : Type*} [One Λ] [One Γ]

/-- Pointed maps coerce to ordinary functions `Λ → Γ`. -/
@[macro_inline]
instance instFunLike : FunLike (PointedMap Λ Γ) Λ Γ where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

/-- Construct a pointed map from `f : Λ → Γ` and a proof `f 1 = 1`. -/
@[expose]
def mk (f : Λ → Γ) (hf : f 1 = 1) : PointedMap Λ Γ :=
  ⟨f, hf⟩

@[simp, grind =]
theorem coe_mk (f : Λ → Γ) (hf : f 1 = 1) : (mk f hf : Λ → Γ) = f :=
  rfl

@[simp, grind =]
theorem mk_apply (f : Λ → Γ) (hf : f 1 = 1) (g : Λ) : mk f hf g = f g :=
  rfl

@[ext]
theorem ext {f₁ f₂ : PointedMap Λ Γ} (h : ∀ g, f₁ g = f₂ g) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Every pointed map sends `1` to `1`. -/
@[simp, grind =]
theorem map_one (f : PointedMap Λ Γ) : f 1 = 1 :=
  f.2

/-- The constant map sending every element of `Λ` to `1 : Γ` as a pointed map. -/
instance instOne : One (PointedMap Λ Γ) where
  one := mk (fun _ ↦ 1) rfl

theorem one_apply (g : Λ) : (1 : PointedMap Λ Γ) g = 1 :=
  rfl

/-- `PointedMap Λ Γ` is inhabited by the constant map `1`. -/
instance instInhabited : Inhabited (PointedMap Λ Γ) :=
  ⟨1⟩

end Basic

end PointedMap

section CylinderStructure

/-- Canonical cylinder topology on `PointedMap Λ Γ`, induced from the product of discrete
topologies on `Λ → Γ` without requiring a prior `TopologicalSpace` on `Λ` or `Γ`. -/
instance instTopologicalSpacePointedMap (Λ Γ : Type*) [One Λ] [One Γ] :
    TopologicalSpace (PointedMap Λ Γ) :=
  let _ : TopologicalSpace Γ := ⊥
  TopologicalSpace.induced DFunLike.coe Pi.topologicalSpace

/-- Canonical cylinder `σ`-algebra on `PointedMap Λ Γ`, induced from the product of discrete
`σ`-algebras on `Λ → Γ` without requiring a prior `MeasurableSpace` on `Λ` or `Γ`. -/
instance instMeasurableSpacePointedMap (Λ Γ : Type*) [One Λ] [One Γ] :
    MeasurableSpace (PointedMap Λ Γ) :=
  let _ : MeasurableSpace Γ := ⊤
  MeasurableSpace.comap DFunLike.coe MeasurableSpace.pi

namespace PointedMap

section TopologyAndMeasurability

variable {Λ Γ : Type*} [One Λ] [One Γ]

/-- Continuity into `PointedMap Λ Γ` is equivalent to every coordinate level set being open. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {F : X → PointedMap Λ Γ} :
    Continuous F ↔
      ∀ (g : Λ) (γ : Γ), IsOpen {x : X | F x g = γ} := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  rw [continuous_induced_rng, continuous_pi_iff]
  refine ⟨fun h g γ ↦ (isOpen_discrete ({γ} : Set Γ)).preimage (h g), fun h g ↦ ?_⟩
  rw [continuous_discrete_rng]
  exact h g

/-- Coordinate evaluation `f ↦ f g` is measurable from `PointedMap Λ Γ` to `Γ` equipped with any
measurable space structure. -/
theorem measurable_eval [MeasurableSpace Γ] (g : Λ) :
    Measurable (fun f : PointedMap Λ Γ ↦ f g) := by
  intro s _
  refine ⟨(fun h : Λ → Γ ↦ h g) ⁻¹' s, ?_, rfl⟩
  exact @measurable_pi_apply Λ (fun _ ↦ Γ) (fun _ ↦ ⊤) g s trivial

/-- Every coordinate preimage `{f : PointedMap Λ Γ | f g ∈ s}` is measurable in
`PointedMap Λ Γ`. -/
theorem measurableSet_eval_mem (g : Λ) (s : Set Γ) :
    MeasurableSet {f : PointedMap Λ Γ | f g ∈ s} := by
  let _ : MeasurableSpace Γ := ⊤
  exact measurable_eval g (by trivial)

/-- Every coordinate level set `{f : PointedMap Λ Γ | f g = γ}` is measurable in
`PointedMap Λ Γ`. -/
theorem measurableSet_eval_eq (g : Λ) (γ : Γ) :
    MeasurableSet {f : PointedMap Λ Γ | f g = γ} :=
  measurableSet_eval_mem g {γ}

/-- A map `F : X → PointedMap Λ Γ` is measurable if and only if the preimage of every subset on
every coordinate is measurable in `X`. -/
theorem measurable_iff_forall_measurableSet_mem {X : Type*} [MeasurableSpace X]
    {F : X → PointedMap Λ Γ} :
    Measurable F ↔ ∀ (g : Λ) (s : Set Γ), MeasurableSet {x : X | F x g ∈ s} := by
  let mTop : MeasurableSpace Γ := ⊤
  let mPi : MeasurableSpace (Λ → Γ) := @MeasurableSpace.pi Λ (fun _ ↦ Γ) (fun _ ↦ mTop)
  have h1 : Measurable F ↔ MeasurableSpace.comap (fun x g ↦ F x g) mPi ≤ ‹MeasurableSpace X› := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap F (MeasurableSpace.comap DFunLike.coe mPi) ≤ _ ↔ _
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [h1, ← @measurable_iff_comap_le X (Λ → Γ) _ mPi,
    @measurable_pi_iff X Λ (fun _ ↦ Γ) _ (fun _ ↦ mTop)]
  refine ⟨fun h g s ↦ h g trivial, fun h g s _ ↦ h g s⟩

/-- When `Γ` is countable, a map `F : X → PointedMap Λ Γ` is measurable if and only if every
coordinate fiber `{x : X | F x g = γ}` is measurable in `X`. -/
theorem measurable_iff_forall_measurableSet {X : Type*} [MeasurableSpace X] [Countable Γ]
    {F : X → PointedMap Λ Γ} :
    Measurable F ↔ ∀ (g : Λ) (γ : Γ), MeasurableSet {x : X | F x g = γ} := by
  rw [measurable_iff_forall_measurableSet_mem]
  refine ⟨fun h g γ ↦ h g {γ}, fun h g s ↦ ?_⟩
  have hs : {x : X | F x g ∈ s} = ⋃ γ ∈ s, {x : X | F x g = γ} := by
    ext x
    simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) fun γ _ ↦ h g γ

end TopologyAndMeasurability

end PointedMap

/-- For countable `Λ` and `Γ`, the canonical cylinder `σ`-algebra on `PointedMap Λ Γ` coincides
with the Borel `σ`-algebra of its cylinder topology. -/
instance instBorelSpacePointedMap (Λ Γ : Type*) [One Λ] [One Γ] [Countable Λ] [Countable Γ] :
    BorelSpace (PointedMap Λ Γ) := by
  let _ : TopologicalSpace Γ := ⊥
  let _ : MeasurableSpace Γ := ⊤
  have : DiscreteTopology Γ := ⟨rfl⟩
  have : DiscreteMeasurableSpace Γ := ⟨fun _ ↦ trivial⟩
  have : SecondCountableTopology Γ := DiscreteTopology.secondCountableTopology_of_countable
  have : BorelSpace Γ := DiscreteMeasurableSpace.toBorelSpace
  have hpi : BorelSpace (Λ → Γ) := Pi.borelSpace
  refine ⟨?_⟩
  change MeasurableSpace.comap DFunLike.coe MeasurableSpace.pi =
    @borel (PointedMap Λ Γ) (TopologicalSpace.induced DFunLike.coe Pi.topologicalSpace)
  rw [borel_comap, hpi.measurable_eq]

/-- For countable `Λ` and `Γ`, Monod's pointed map space `PointedMap Λ Γ` is a Polish space. -/
instance instPolishSpacePointedMap (Λ Γ : Type*) [One Λ] [One Γ] [Countable Λ] [Countable Γ] :
    PolishSpace (PointedMap Λ Γ) := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  have : PolishSpace (Λ → Γ) := TauCeti.polishSpace_pi_of_discreteTopology
  have hclosed : IsClosed {f : Λ → Γ | f 1 = 1} :=
    isClosed_eq (continuous_apply 1) continuous_const
  exact @IsClosed.polishSpace (Λ → Γ) _ _ {f : Λ → Γ | f 1 = 1} hclosed

/-- For countable `Λ` and `Γ`, Monod's pointed map space `PointedMap Λ Γ` is a standard Borel
space. -/
instance instStandardBorelSpacePointedMap (Λ Γ : Type*) [One Λ] [One Γ]
    [Countable Λ] [Countable Γ] :
    StandardBorelSpace (PointedMap Λ Γ) :=
  standardBorel_of_polish

end CylinderStructure

/-! ### 3. Right-shift coboundary action and Monod's random subgroups -/

namespace PointedMap

section Action

variable {Λ Γ : Type*} [Group Λ] [Group Γ]

/-- Monod's right-shift coboundary action of `Λ` on `PointedMap Λ Γ`, given by
`(g • f) x = f (x * g) * (f g)⁻¹`. -/
instance instMulAction : MulAction Λ (PointedMap Λ Γ) where
  smul g f := mk (fun x ↦ f (x * g) * (f g)⁻¹) (by simp)
  one_smul f := by
    ext x
    change f (x * 1) * (f 1)⁻¹ = f x
    simp
  mul_smul g h f := by
    ext x
    change f (x * (g * h)) * (f (g * h))⁻¹ =
      f (x * g * h) * (f h)⁻¹ * (f (g * h) * (f h)⁻¹)⁻¹
    simp [mul_assoc]

@[simp, grind =]
theorem smul_apply (g : Λ) (f : PointedMap Λ Γ) (x : Λ) :
    (g • f) x = f (x * g) * (f g)⁻¹ :=
  rfl

/-- Each translation `f ↦ g • f` on `PointedMap Λ Γ` is continuous for the cylinder topology. -/
instance instContinuousConstSMul : ContinuousConstSMul Λ (PointedMap Λ Γ) where
  continuous_const_smul g := by
    rw [continuous_iff]
    intro x γ
    let _ : TopologicalSpace Γ := ⊥
    have : DiscreteTopology Γ := ⟨rfl⟩
    let evalPair : PointedMap Λ Γ → Γ × Γ := fun f ↦ (f (x * g), f g)
    have hcont : Continuous evalPair := by
      refine Continuous.prodMk ?_ ?_
      · exact (continuous_apply (x * g)).comp continuous_induced_dom
      · exact (continuous_apply g).comp continuous_induced_dom
    have hset : {f : PointedMap Λ Γ | (g • f) x = γ} =
        evalPair ⁻¹' {p : Γ × Γ | p.1 * p.2⁻¹ = γ} := rfl
    rw [hset]
    exact (isOpen_discrete _).preimage hcont

/-- For countable `Γ`, each translation `f ↦ g • f` on `PointedMap Λ Γ` is measurable for the
cylinder `σ`-algebra. -/
instance instMeasurableConstSMul [Countable Γ] : MeasurableConstSMul Λ (PointedMap Λ Γ) where
  measurable_const_smul g := by
    rw [measurable_iff_forall_measurableSet]
    intro x γ
    have hset : {f : PointedMap Λ Γ | (g • f) x = γ} =
        ⋃ γ₂ : Γ, {f | f (x * g) = γ * γ₂} ∩ {f | f g = γ₂} := by
      ext f
      simp only [mem_ofPred_eq, smul_apply, mem_iUnion, mem_inter_iff]
      exact ⟨fun h ↦ ⟨f g, eq_mul_of_mul_inv_eq h, rfl⟩,
        fun ⟨γ₂, h₁, h₂⟩ ↦ by rw [h₁, h₂, mul_inv_cancel_right]⟩
    rw [hset]
    exact MeasurableSet.iUnion fun γ₂ ↦
      (measurableSet_eval_eq (x * g) (γ * γ₂)).inter (measurableSet_eval_eq g γ₂)

end Action

section InjectiveSet

/-- The subset of `PointedMap Λ Γ` consisting of injective pointed maps `Λ → Γ`. -/
@[expose]
def injectiveSet (Λ Γ : Type*) [One Λ] [One Γ] : Set (PointedMap Λ Γ) :=
  {f | Injective f}

theorem injectiveSet_def (Λ Γ : Type*) [One Λ] [One Γ] :
    injectiveSet Λ Γ = {f : PointedMap Λ Γ | Injective f} :=
  rfl

@[simp, grind =]
theorem mem_injectiveSet_iff {Λ Γ : Type*} [One Λ] [One Γ] {f : PointedMap Λ Γ} :
    f ∈ injectiveSet Λ Γ ↔ Injective f :=
  Iff.rfl

/-- The locus of injective pointed maps is invariant under the right-shift coboundary action of
`Λ`. -/
@[simp]
theorem preimage_smul_injectiveSet {Λ Γ : Type*} [Group Λ] [Group Γ] (g : Λ) :
    (g • ·) ⁻¹' injectiveSet Λ Γ = injectiveSet Λ Γ := by
  ext f
  simp only [mem_preimage, mem_injectiveSet_iff]
  constructor
  · intro h x₁ x₂ hx
    have hx' : (g • f) (x₁ * g⁻¹) = (g • f) (x₂ * g⁻¹) := by
      simp [hx]
    exact mul_right_cancel (h hx')
  · intro hf x₁ x₂ hx
    simp only [smul_apply, mul_left_inj] at hx
    exact mul_right_cancel (hf hx)

/-- When `Λ` and `Γ` are countable, `PointedMap.injectiveSet Λ Γ` is measurable in
`PointedMap Λ Γ`. -/
theorem measurableSet_injectiveSet (Λ Γ : Type*) [One Λ] [One Γ] [Countable Λ] [Countable Γ] :
    MeasurableSet (injectiveSet Λ Γ) := by
  classical
  have heq : injectiveSet Λ Γ =
      ⋂ p : Λ × Λ, if p.1 = p.2 then univ else (⋃ γ : Γ, {f | f p.1 = γ} ∩ {f | f p.2 = γ})ᶜ := by
    ext f
    simp only [mem_injectiveSet_iff, Injective, mem_iInter]
    constructor
    · rintro hf ⟨g₁, g₂⟩
      split_ifs with h
      · trivial
      · simp only [mem_compl_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq, not_exists, not_and]
        intro γ h₁ h₂
        exact h (hf (h₁.trans h₂.symm))
    · intro hf g₁ g₂ hfg
      by_contra hne
      have h := hf (g₁, g₂)
      simp only [hne, ↓reduceIte, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
        not_exists, not_and] at h
      exact h (f g₁) rfl hfg.symm
  rw [heq]
  refine MeasurableSet.iInter fun p ↦ ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact (MeasurableSet.iUnion fun γ ↦
      (measurableSet_eval_eq p.1 γ).inter (measurableSet_eval_eq p.2 γ)).compl

/-- Evaluation cocycle `(g, f) ↦ f g` on `PointedMap Λ Γ` is a Zimmer 1-cocycle for the
right-shift coboundary action. -/
theorem isZimmerCocycle_eval (Λ Γ : Type*) [Group Λ] [Group Γ] :
    IsZimmerCocycle (fun (g : Λ) (f : PointedMap Λ Γ) ↦ f g) := by
  refine ⟨fun f ↦ f.map_one, fun g h f ↦ ?_⟩
  simp [smul_apply]

end InjectiveSet

end PointedMap

/-! ### 4. Randomorphisms, randembeddings, and random subgroups -/

section Definitions

variable {Λ Γ : Type*} [Group Λ] [Group Γ]

/-- A probability measure `μ` on `PointedMap Λ Γ` is a *randomorphism* from `Λ` to `Γ` (Monod) if
it is invariant under the right-shift coboundary action of `Λ`. -/
@[expose]
def IsRandomorphism (μ : Measure (PointedMap Λ Γ)) : Prop :=
  IsProbabilityMeasure μ ∧ SMulInvariantMeasure Λ (PointedMap Λ Γ) μ

theorem isRandomorphism_def (μ : Measure (PointedMap Λ Γ)) :
    IsRandomorphism μ = (IsProbabilityMeasure μ ∧ SMulInvariantMeasure Λ (PointedMap Λ Γ) μ) :=
  rfl

@[simp, grind =]
theorem isRandomorphism_iff {μ : Measure (PointedMap Λ Γ)} :
    IsRandomorphism μ ↔ IsProbabilityMeasure μ ∧ SMulInvariantMeasure Λ (PointedMap Λ Γ) μ :=
  Iff.rfl

/-- A measure `μ` on `PointedMap Λ Γ` is a *randembedding* from `Λ` to `Γ` (Monod) if it is a
randomorphism supported on injective maps, i.e. the complement of `PointedMap.injectiveSet Λ Γ` is
`μ`-null. -/
@[expose]
def IsRandembedding (μ : Measure (PointedMap Λ Γ)) : Prop :=
  IsRandomorphism μ ∧ μ (PointedMap.injectiveSet Λ Γ)ᶜ = 0

theorem isRandembedding_def (μ : Measure (PointedMap Λ Γ)) :
    IsRandembedding μ = (IsRandomorphism μ ∧ μ (PointedMap.injectiveSet Λ Γ)ᶜ = 0) :=
  rfl

@[simp, grind =]
theorem isRandembedding_iff {μ : Measure (PointedMap Λ Γ)} :
    IsRandembedding μ ↔ IsRandomorphism μ ∧ μ (PointedMap.injectiveSet Λ Γ)ᶜ = 0 :=
  Iff.rfl

/-- For countable `Λ` and `Γ`, a randomorphism `μ` is a randembedding if and only if
`μ (PointedMap.injectiveSet Λ Γ) = 1`. -/
theorem isRandembedding_iff_measure_injectiveSet_eq_one [Countable Λ] [Countable Γ]
    {μ : Measure (PointedMap Λ Γ)} :
    IsRandembedding μ ↔ IsRandomorphism μ ∧ μ (PointedMap.injectiveSet Λ Γ) = 1 := by
  refine and_congr_right fun hμ ↦ ?_
  have := hμ.1
  exact prob_compl_eq_zero_iff (PointedMap.measurableSet_injectiveSet Λ Γ)

end Definitions

/-- A group `Λ` is a *random subgroup* of `Γ` (Monod) if there exists a randembedding from `Λ` to
`Γ`. -/
@[expose]
def IsRandomSubgroup (Λ Γ : Type*) [Group Λ] [Group Γ] : Prop :=
  ∃ μ : Measure (PointedMap Λ Γ), IsRandembedding μ

theorem isRandomSubgroup_def (Λ Γ : Type*) [Group Λ] [Group Γ] :
    IsRandomSubgroup Λ Γ = ∃ μ : Measure (PointedMap Λ Γ), IsRandembedding μ :=
  rfl

@[grind =]
theorem isRandomSubgroup_iff {Λ Γ : Type*} [Group Λ] [Group Γ] :
    IsRandomSubgroup Λ Γ ↔ ∃ μ : Measure (PointedMap Λ Γ), IsRandembedding μ :=
  Iff.rfl

/-! ### 5. Functoriality, Zimmer cocycle characterization, and benchmarks -/

namespace PointedMap

section HomAndCongr

/-- Any monoid homomorphism `φ : Λ →* Γ` defines an element of `PointedMap Λ Γ`. -/
@[expose]
def ofMonoidHom {Λ Γ : Type*} [Monoid Λ] [Monoid Γ] (φ : Λ →* Γ) : PointedMap Λ Γ :=
  mk φ φ.map_one

theorem ofMonoidHom_def {Λ Γ : Type*} [Monoid Λ] [Monoid Γ] (φ : Λ →* Γ) :
    ofMonoidHom φ = mk φ φ.map_one :=
  rfl

@[simp, grind =]
theorem ofMonoidHom_apply {Λ Γ : Type*} [Monoid Λ] [Monoid Γ] (φ : Λ →* Γ) (g : Λ) :
    ofMonoidHom φ g = φ g :=
  rfl

@[simp, grind =]
theorem coe_ofMonoidHom {Λ Γ : Type*} [Monoid Λ] [Monoid Γ] (φ : Λ →* Γ) :
    (ofMonoidHom φ : Λ → Γ) = φ :=
  rfl

/-- Group homomorphisms are fixed points of Monod's right-shift coboundary action. -/
@[simp, grind =]
theorem smul_ofMonoidHom {Λ Γ : Type*} [Group Λ] [Group Γ] (g : Λ) (φ : Λ →* Γ) :
    g • ofMonoidHom φ = ofMonoidHom φ := by
  ext x
  simp [smul_apply]

@[grind =]
theorem ofMonoidHom_mem_injectiveSet_iff {Λ Γ : Type*} [Monoid Λ] [Monoid Γ] (φ : Λ →* Γ) :
    ofMonoidHom φ ∈ injectiveSet Λ Γ ↔ Injective φ :=
  Iff.rfl

/-- Transport of pointed maps along multiplicative equivalences `e₁ : Λ ≃* Λ'` and
`e₂ : Γ ≃* Γ'`. -/
@[expose]
def congr {Λ Λ' Γ Γ' : Type*} [MulOneClass Λ] [MulOneClass Λ'] [MulOneClass Γ] [MulOneClass Γ']
    (e₁ : Λ ≃* Λ') (e₂ : Γ ≃* Γ') :
    PointedMap Λ Γ ≃ᵐ PointedMap Λ' Γ' where
  toFun f := mk (fun g' ↦ e₂ (f (e₁.symm g'))) (by simp)
  invFun f' := mk (fun g ↦ e₂.symm (f' (e₁ g))) (by simp)
  left_inv f := by
    ext g
    simp
  right_inv f' := by
    ext g'
    simp
  measurable_toFun := by
    rw [measurable_iff_forall_measurableSet_mem]
    intro g' s
    exact measurableSet_eval_mem (e₁.symm g') (e₂ ⁻¹' s)
  measurable_invFun := by
    rw [measurable_iff_forall_measurableSet_mem]
    intro g s
    exact measurableSet_eval_mem (e₁ g) (e₂.symm ⁻¹' s)

@[simp, grind =]
theorem congr_apply {Λ Λ' Γ Γ' : Type*} [MulOneClass Λ] [MulOneClass Λ']
    [MulOneClass Γ] [MulOneClass Γ'] (e₁ : Λ ≃* Λ') (e₂ : Γ ≃* Γ')
    (f : PointedMap Λ Γ) (g' : Λ') :
    congr e₁ e₂ f g' = e₂ (f (e₁.symm g')) :=
  rfl

@[simp, grind =]
theorem congr_symm_apply {Λ Λ' Γ Γ' : Type*} [MulOneClass Λ] [MulOneClass Λ']
    [MulOneClass Γ] [MulOneClass Γ'] (e₁ : Λ ≃* Λ') (e₂ : Γ ≃* Γ')
    (f' : PointedMap Λ' Γ') (g : Λ) :
    (congr e₁ e₂).symm f' g = e₂.symm (f' (e₁ g)) :=
  rfl

/-- `PointedMap.congr e₁ e₂` intertwines the right-shift coboundary actions along `e₁`. -/
theorem congr_smul {Λ Λ' Γ Γ' : Type*} [Group Λ] [Group Λ'] [Group Γ] [Group Γ']
    (e₁ : Λ ≃* Λ') (e₂ : Γ ≃* Γ') (g : Λ) (f : PointedMap Λ Γ) :
    congr e₁ e₂ (g • f) = e₁ g • congr e₁ e₂ f := by
  ext x'
  have hx : e₁.symm (x' * e₁ g) = e₁.symm x' * g := by
    simp [map_mul]
  simp [smul_apply, hx, map_mul, map_inv]

@[simp]
theorem preimage_congr_injectiveSet {Λ Λ' Γ Γ' : Type*} [MulOneClass Λ] [MulOneClass Λ']
    [MulOneClass Γ] [MulOneClass Γ'] (e₁ : Λ ≃* Λ') (e₂ : Γ ≃* Γ') :
    congr e₁ e₂ ⁻¹' injectiveSet Λ' Γ' = injectiveSet Λ Γ := by
  ext f
  simp only [mem_preimage, mem_injectiveSet_iff]
  constructor
  · intro hf x₁ x₂ hx
    have h' : congr e₁ e₂ f (e₁ x₁) = congr e₁ e₂ f (e₁ x₂) := by
      simp [hx]
    exact e₁.injective (hf h')
  · intro hf x₁' x₂' hx'
    simp only [congr_apply, EmbeddingLike.apply_eq_iff_eq] at hx'
    exact e₁.symm.injective (hf hx')

end HomAndCongr

end PointedMap

section FunctorialityAndEquivalence

/-- For countable `Γ`, the Dirac measure at a group homomorphism `φ : Λ →* Γ` is a
randomorphism. -/
theorem IsRandomorphism.dirac_ofMonoidHom {Λ Γ : Type*} [Group Λ] [Group Γ] [Countable Γ]
    (φ : Λ →* Γ) :
    IsRandomorphism (Measure.dirac (PointedMap.ofMonoidHom φ)) := by
  refine ⟨Measure.dirac.isProbabilityMeasure, ⟨fun g s hs ↦ ?_⟩⟩
  rw [Measure.dirac_apply' _ (hs.preimage (measurable_const_smul g)), Measure.dirac_apply' _ hs]
  have hmem : PointedMap.ofMonoidHom φ ∈ (g • ·) ⁻¹' s ↔ PointedMap.ofMonoidHom φ ∈ s := by
    simp
  by_cases hs' : PointedMap.ofMonoidHom φ ∈ s
  · rw [indicator_of_mem (hmem.mpr hs'), indicator_of_mem hs']
  · rw [indicator_of_notMem (mt hmem.mp hs'), indicator_of_notMem hs']

/-- For countable `Λ` and `Γ`, the Dirac measure at an injective group homomorphism `φ : Λ →* Γ`
is a randembedding. -/
theorem IsRandembedding.dirac_ofMonoidHom {Λ Γ : Type*} [Group Λ] [Countable Λ]
    [Group Γ] [Countable Γ] {φ : Λ →* Γ} (hφ : Injective φ) :
    IsRandembedding (Measure.dirac (PointedMap.ofMonoidHom φ)) := by
  refine ⟨IsRandomorphism.dirac_ofMonoidHom φ, ?_⟩
  rw [dirac_eq_zero_iff_notMem (PointedMap.measurableSet_injectiveSet Λ Γ).compl]
  simpa using hφ

/-- Every countable group admitting an injective homomorphism into a countable group `Γ` is a
random subgroup of `Γ`. -/
theorem IsRandomSubgroup.of_injective {Λ Γ : Type*} [Group Λ] [Countable Λ]
    [Group Γ] [Countable Γ] (φ : Λ →* Γ) (hφ : Injective φ) :
    IsRandomSubgroup Λ Γ :=
  ⟨Measure.dirac (PointedMap.ofMonoidHom φ), IsRandembedding.dirac_ofMonoidHom hφ⟩

/-- Every countable group is a random subgroup of itself. -/
theorem IsRandomSubgroup.refl (Γ : Type*) [Group Γ] [Countable Γ] : IsRandomSubgroup Γ Γ :=
  IsRandomSubgroup.of_injective (MonoidHom.id Γ) injective_id

/-- Every subgroup `H` of a countable group `Γ` is a random subgroup of `Γ`. -/
theorem IsRandomSubgroup.subgroup {Γ : Type*} [Group Γ] [Countable Γ] (H : Subgroup Γ) :
    IsRandomSubgroup H Γ :=
  IsRandomSubgroup.of_injective H.subtype H.subtype_injective

/-- Pushforward of a randomorphism along group isomorphisms `e₁ : Λ ≃* Λ'` and `e₂ : Γ ≃* Γ'`. -/
theorem IsRandomorphism.map_congr {Λ Λ' Γ Γ' : Type*} [Group Λ] [Group Λ'] [Group Γ] [Group Γ']
    (e₁ : Λ ≃* Λ') (e₂ : Γ ≃* Γ') {μ : Measure (PointedMap Λ Γ)} (hμ : IsRandomorphism μ) :
    IsRandomorphism (μ.map (PointedMap.congr e₁ e₂)) := by
  have := hμ.1
  have := hμ.2
  refine ⟨inferInstance, ⟨fun g' s hs ↦ ?_⟩⟩
  let e := PointedMap.congr e₁ e₂
  have hpre : e ⁻¹' ((g' • ·) ⁻¹' s) = (e₁.symm g' • ·) ⁻¹' (e ⁻¹' s) := by
    ext f
    simp only [mem_preimage]
    rw [PointedMap.congr_smul, MulEquiv.apply_symm_apply]
  rw [e.map_apply, e.map_apply, hpre, measure_preimage_smul]

/-- Pushforward of a randembedding along group isomorphisms `e₁ : Λ ≃* Λ'` and `e₂ : Γ ≃* Γ'`. -/
theorem IsRandembedding.map_congr {Λ Λ' Γ Γ' : Type*} [Group Λ] [Group Λ'] [Group Γ] [Group Γ']
    (e₁ : Λ ≃* Λ') (e₂ : Γ ≃* Γ') {μ : Measure (PointedMap Λ Γ)} (hμ : IsRandembedding μ) :
    IsRandembedding (μ.map (PointedMap.congr e₁ e₂)) := by
  refine ⟨hμ.1.map_congr e₁ e₂, ?_⟩
  have hcompl : PointedMap.congr e₁ e₂ ⁻¹' (PointedMap.injectiveSet Λ' Γ')ᶜ =
      (PointedMap.congr e₁ e₂ ⁻¹' PointedMap.injectiveSet Λ' Γ')ᶜ := rfl
  rw [(PointedMap.congr e₁ e₂).map_apply, hcompl, PointedMap.preimage_congr_injectiveSet, hμ.2]

/-- Being a random subgroup is invariant under group isomorphisms of both arguments. -/
theorem IsRandomSubgroup.congr {Λ Λ' Γ Γ' : Type*} [Group Λ] [Group Λ'] [Group Γ] [Group Γ']
    (e₁ : Λ ≃* Λ') (e₂ : Γ ≃* Γ') :
    IsRandomSubgroup Λ Γ ↔ IsRandomSubgroup Λ' Γ' :=
  ⟨fun ⟨μ, hμ⟩ ↦ ⟨μ.map (PointedMap.congr e₁ e₂), hμ.map_congr e₁ e₂⟩,
    fun ⟨μ', hμ'⟩ ↦ ⟨μ'.map (PointedMap.congr e₁.symm e₂.symm), hμ'.map_congr e₁.symm e₂.symm⟩⟩

/-- **Zimmer-cocycle pushforward to a randembedding**: if `Λ` acts by measure-preserving
transformations on a probability space `(X, μ)` and `α : Λ → X → Γ` is a coordinatewise measurable
Zimmer 1-cocycle into a countable group `Γ` satisfying `α g x = 1 ↔ g = 1`, then pushing `μ`
forward along `x ↦ PointedMap.mk (fun g ↦ α g x) (hα.map_one x)` yields a randembedding on
`PointedMap Λ Γ`. -/
theorem IsZimmerCocycle.isRandembedding_map {Λ Γ X : Type*} [Group Λ] [Countable Λ]
    [Group Γ] [Countable Γ] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction Λ X] [SMulInvariantMeasure Λ X μ] {α : Λ → X → Γ}
    (hmeas : ∀ (g : Λ) (γ : Γ), MeasurableSet {x : X | α g x = γ})
    (hα : IsZimmerCocycle α) (hinj : ∀ g x, α g x = 1 ↔ g = 1) :
    IsRandembedding (μ.map (fun x : X ↦ PointedMap.mk (fun g ↦ α g x) (hα.map_one x))) := by
  let Φ : X → PointedMap Λ Γ := fun x ↦ PointedMap.mk (fun g ↦ α g x) (hα.map_one x)
  have hΦ_meas : Measurable Φ := PointedMap.measurable_iff_forall_measurableSet.mpr hmeas
  have hΦ_equiv : ∀ (g : Λ) (x : X), Φ (g • x) = g • Φ x := by
    intro g x
    ext h
    change α h (g • x) = α (h * g) x * (α g x)⁻¹
    rw [hα.map_mul, mul_inv_cancel_right]
  have hinv : SMulInvariantMeasure Λ (PointedMap Λ Γ) (μ.map Φ) :=
    smulInvariantMeasure_map μ Φ hΦ_equiv hΦ_meas
  refine ⟨⟨inferInstance, hinv⟩, ?_⟩
  have hrange : Φ ⁻¹' (PointedMap.injectiveSet Λ Γ)ᶜ = ∅ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, PointedMap.mem_injectiveSet_iff, mem_empty_iff_false,
      iff_false, not_not]
    exact (hα.forall_eq_one_iff_eq_one_iff_forall_injective.mp hinj) x
  rw [Measure.map_apply hΦ_meas (PointedMap.measurableSet_injectiveSet Λ Γ).compl, hrange,
    measure_empty]

private lemma measurableTransfer_zimmerCocycle {Λ Γ X Y : Type*} [Group Λ] [Group Γ]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction Λ X] [MeasurableConstSMul Λ X] [SMulInvariantMeasure Λ X μ]
    {α : Λ → X → Γ} (hmeas : ∀ g γ, MeasurableSet {x : X | α g x = γ})
    (hα : IsZimmerCocycle α) (hinj : ∀ g x, α g x = 1 ↔ g = 1) (e : X ≃ᵐ Y) :
    ∃ (_ : IsProbabilityMeasure (μ.map e))
      (_ : MulAction Λ Y) (_ : MeasurableConstSMul Λ Y) (_ : SMulInvariantMeasure Λ Y (μ.map e))
      (β : Λ → Y → Γ),
      (∀ g γ, MeasurableSet {y : Y | β g y = γ}) ∧
      IsZimmerCocycle β ∧
      ∀ g y, β g y = 1 ↔ g = 1 := by
  let mulActY : MulAction Λ Y :=
    { smul := fun g y ↦ e (g • e.symm y)
      one_smul := fun y ↦ by
        change e (1 • e.symm y) = y
        rw [one_smul, e.apply_symm_apply]
      mul_smul := fun g h y ↦ by
        change e ((g * h) • e.symm y) = e (g • e.symm (e (h • e.symm y)))
        rw [e.symm_apply_apply, mul_smul] }
  let smulY : SMul Λ Y := mulActY.toSMul
  have hmeasSmulY : MeasurableConstSMul Λ Y :=
    ⟨fun g ↦ e.measurable.comp ((measurable_const_smul g).comp e.symm.measurable)⟩
  have hinvY : SMulInvariantMeasure Λ Y (μ.map e) := by
    refine smulInvariantMeasure_map μ e ?_ e.measurable
    intro g x
    change e (g • x) = e (g • e.symm (e x))
    rw [e.symm_apply_apply]
  let β : Λ → Y → Γ := fun g y ↦ α g (e.symm y)
  refine ⟨inferInstance, mulActY, hmeasSmulY, hinvY, β, ?_, ?_, ?_⟩
  · intro g γ
    exact e.symm.measurable (hmeas g γ)
  · refine ⟨fun y ↦ hα.map_one (e.symm y), fun g h y ↦ ?_⟩
    change α (g * h) (e.symm y) = α g (e.symm (e (h • e.symm y))) * α h (e.symm y)
    rw [e.symm_apply_apply, hα.map_mul]
  · intro g y
    exact hinj g (e.symm y)

private lemma exists_standardBorel_zimmerCocycle_of_isRandomSubgroup {Λ Γ : Type*}
    [Group Λ] [Countable Λ] [Group Γ] [Countable Γ] (h : IsRandomSubgroup Λ Γ) :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (_ : MulAction Λ X) (_ : MeasurableConstSMul Λ X) (_ : SMulInvariantMeasure Λ X μ)
      (α : Λ → X → Γ),
      (∀ g γ, MeasurableSet {x : X | α g x = γ}) ∧
      IsZimmerCocycle α ∧
      ∀ g x, α g x = 1 ↔ g = 1 := by
  obtain ⟨μ, hrand, hnull⟩ := h
  have _ : IsProbabilityMeasure μ := hrand.1
  have _ : SMulInvariantMeasure Λ (PointedMap Λ Γ) μ := hrand.2
  have hinj_meas : MeasurableSet (PointedMap.injectiveSet Λ Γ) :=
    PointedMap.measurableSet_injectiveSet Λ Γ
  have hμ_inj : μ (PointedMap.injectiveSet Λ Γ) = 1 :=
    (prob_compl_eq_zero_iff hinj_meas).mp hnull
  let S : Set (PointedMap Λ Γ) := PointedMap.injectiveSet Λ Γ
  have hS_inv : ∀ (g : Λ) {f : PointedMap Λ Γ}, f ∈ S → g • f ∈ S := by
    intro g f hf
    have hpre : (g • ·) ⁻¹' S = S := PointedMap.preimage_smul_injectiveSet g
    exact mem_preimage.mp (hpre.symm ▸ hf)
  let mulActS : MulAction Λ S :=
    { smul := fun g f ↦ ⟨g • f.1, hS_inv g f.2⟩
      one_smul := fun f ↦ Subtype.ext (one_smul Λ f.1)
      mul_smul := fun g h f ↦ Subtype.ext (mul_smul g h f.1) }
  let smulS : SMul Λ S := mulActS.toSMul
  have hmeasSmulS : MeasurableConstSMul Λ S :=
    ⟨fun g ↦ Measurable.subtype_mk ((measurable_const_smul g).comp measurable_subtype_coe)⟩
  let μS : Measure S := μ.comap Subtype.val
  have hembS : MeasurableEmbedding (Subtype.val : S → PointedMap Λ Γ) :=
    MeasurableEmbedding.subtype_coe hinj_meas
  have hprobS : IsProbabilityMeasure μS := by
    refine ⟨?_⟩
    rw [hembS.comap_apply, image_univ, Subtype.range_coe, hμ_inj]
  have hinvS : SMulInvariantMeasure Λ S μS := by
    refine ⟨fun g s _ ↦ ?_⟩
    rw [hembS.comap_apply, hembS.comap_apply]
    have himg : Subtype.val '' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (Subtype.val '' s) := by
      ext f
      constructor
      · rintro ⟨⟨f', hf'⟩, hmem, rfl⟩
        exact ⟨⟨g • f', hS_inv g hf'⟩, hmem, rfl⟩
      · rintro ⟨⟨f', hf'⟩, hmem, heq⟩
        change f' = g • f at heq
        have hf_mem : f ∈ S := by
          have hgmem : g • f ∈ S := heq ▸ hf'
          have hinvmem : g⁻¹ • (g • f) ∈ S := hS_inv g⁻¹ hgmem
          rwa [inv_smul_smul] at hinvmem
        refine ⟨⟨f, hf_mem⟩, ?_, rfl⟩
        have hsub : (g • (⟨f, hf_mem⟩ : S)) = ⟨f', hf'⟩ := Subtype.ext heq.symm
        rwa [mem_preimage, hsub]
    rw [himg, measure_preimage_smul]
  let αS : Λ → S → Γ := fun g f ↦ f.1 g
  have hmeasS : ∀ g γ, MeasurableSet {f : S | αS g f = γ} := fun g γ ↦
    measurable_subtype_coe (PointedMap.measurableSet_eval_eq g γ)
  have hαS : IsZimmerCocycle αS :=
    ⟨fun f ↦ f.1.map_one, fun g h f ↦ (PointedMap.isZimmerCocycle_eval Λ Γ).map_mul g h f.1⟩
  have hinjS : ∀ g (f : S), αS g f = 1 ↔ g = 1 := by
    intro g f
    refine ⟨fun hgf ↦ f.2 ?_, ?_⟩
    · simpa [αS] using hgf
    · rintro rfl
      exact f.1.map_one
  have _ : StandardBorelSpace S := hinj_meas.standardBorel
  let hembR : MeasurableEmbedding (embeddingReal S) := measurableEmbedding_embeddingReal S
  let R_range : Set ℝ := range (embeddingReal S)
  have hSBS_X : StandardBorelSpace R_range := hembR.measurableSet_range.standardBorel
  obtain ⟨hprobX, mulActX, hmeasSmulX, hinvX, αX, hmeasX, hαX, hinjX⟩ :=
    measurableTransfer_zimmerCocycle μS hmeasS hαS hinjS hembR.equivRange
  exact ⟨R_range, inferInstance, hSBS_X, μS.map hembR.equivRange,
    hprobX, mulActX, hmeasSmulX, hinvX, αX, hmeasX, hαX, hinjX⟩

/-- **Standard Borel specialization**: for countable groups `Λ` and `Γ`, `IsRandomSubgroup Λ Γ`
holds if and only if there exists a `Type 0` standard Borel probability space `(X, μ)` with a
measurable measure-preserving `Λ`-action and a coordinatewise measurable Zimmer 1-cocycle
`α : Λ → X → Γ` satisfying `∀ g x, α g x = 1 ↔ g = 1`. -/
theorem isRandomSubgroup_iff_exists_standardBorel_zimmerCocycle {Λ Γ : Type*}
    [Group Λ] [Countable Λ] [Group Γ] [Countable Γ] :
    IsRandomSubgroup Λ Γ ↔
      ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
        (μ : Measure X) (_ : IsProbabilityMeasure μ)
        (_ : MulAction Λ X) (_ : MeasurableConstSMul Λ X) (_ : SMulInvariantMeasure Λ X μ)
        (α : Λ → X → Γ),
        (∀ g γ, MeasurableSet {x : X | α g x = γ}) ∧
        IsZimmerCocycle α ∧
        ∀ g x, α g x = 1 ↔ g = 1 :=
  ⟨exists_standardBorel_zimmerCocycle_of_isRandomSubgroup,
    fun ⟨_, _, _, μ, _, _, _, _, _, hmeas, hα, hinj⟩ ↦ ⟨_, hα.isRandembedding_map μ hmeas hinj⟩⟩

/-- **Equivalence between random subgroups and Zimmer 1-cocycles (universe-polymorphic)**:
for countable groups `Λ` and `Γ` and any universe `w`, `Λ` is a random subgroup of `Γ` if and only
if there exist a probability space `(X : Type w, μ)` with a measurable measure-preserving `Λ`-action
and a coordinatewise measurable Zimmer 1-cocycle `α : Λ → X → Γ` satisfying
`∀ g x, α g x = 1 ↔ g = 1`. -/
theorem isRandomSubgroup_iff_exists_zimmerCocycle.{w, u, v} {Λ : Type u} {Γ : Type v}
    [Group Λ] [Countable Λ] [Group Γ] [Countable Γ] :
    IsRandomSubgroup Λ Γ ↔
      ∃ (X : Type w) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
        (_ : MulAction Λ X) (_ : MeasurableConstSMul Λ X) (_ : SMulInvariantMeasure Λ X μ)
        (α : Λ → X → Γ),
        (∀ g γ, MeasurableSet {x : X | α g x = γ}) ∧
        IsZimmerCocycle α ∧
        ∀ g x, α g x = 1 ↔ g = 1 := by
  constructor
  · intro h
    obtain ⟨X₀, _, _, μ₀, _, _, _, _, α₀, hmeas₀, hα₀, hinj₀⟩ :=
      exists_standardBorel_zimmerCocycle_of_isRandomSubgroup h
    let e : X₀ ≃ᵐ ULift.{w} X₀ := MeasurableEquiv.ulift.symm
    obtain ⟨hprob, mulAct, hmeasSmul, hinv, α, hmeas, hα, hinj⟩ :=
      measurableTransfer_zimmerCocycle μ₀ hmeas₀ hα₀ hinj₀ e
    exact ⟨ULift.{w} X₀, inferInstance, μ₀.map e, hprob, mulAct, hmeasSmul, hinv, α,
      hmeas, hα, hinj⟩
  · rintro ⟨_, _, μ, _, _, _, _, _, hmeas, hα, hinj⟩
    exact ⟨_, hα.isRandembedding_map μ hmeas hinj⟩

/-- Whenever `Λ` does not inject into `Γ` as a set, `PointedMap.injectiveSet Λ Γ` is empty. -/
theorem PointedMap.injectiveSet_eq_empty_of_not_injective {Λ Γ : Type*} [One Λ] [One Γ]
    (h : ∀ f : Λ → Γ, ¬ Injective f) :
    PointedMap.injectiveSet Λ Γ = ∅ := by
  ext f
  simp [h f]

/-- If no function `Λ → Γ` is injective, then `Λ` cannot be a random subgroup of `Γ`. -/
theorem not_isRandomSubgroup_of_not_injective {Λ Γ : Type*} [Group Λ] [Group Γ]
    (h : ∀ f : Λ → Γ, ¬ Injective f) :
    ¬ IsRandomSubgroup Λ Γ := by
  rintro ⟨μ, hrand, hnull⟩
  have := hrand.1
  rw [PointedMap.injectiveSet_eq_empty_of_not_injective h, compl_empty, measure_univ] at hnull
  exact one_ne_zero hnull

/-- By the pigeonhole principle, there is no injective pointed map from `ZMod 3` to `ZMod 2`. -/
theorem PointedMap.injectiveSet_zmod_three_zmod_two :
    PointedMap.injectiveSet (ZMod 3) (ZMod 2) = ∅ := by
  refine PointedMap.injectiveSet_eq_empty_of_not_injective fun f hf ↦ ?_
  have hcard := Fintype.card_le_of_injective f hf
  have h3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have h2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  omega

/-- Negative benchmark: the cyclic group `Multiplicative (ZMod 3)` of order `3` is not a random
subgroup of the cyclic group `Multiplicative (ZMod 2)` of order `2`. -/
theorem not_isRandomSubgroup_zmod_three_zmod_two :
    ¬ IsRandomSubgroup (Multiplicative (ZMod 3)) (Multiplicative (ZMod 2)) := by
  refine not_isRandomSubgroup_of_not_injective fun f hf ↦ ?_
  have hcard := Fintype.card_le_of_injective f hf
  have h3 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by simp
  have h2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by simp
  omega

end FunctorialityAndEquivalence

end PaperLib.Group
