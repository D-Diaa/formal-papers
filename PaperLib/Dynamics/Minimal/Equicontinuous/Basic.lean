module

public import PaperLib.Dynamics.Minimal.Gottschalk
public import PaperLib.Dynamics.Minimal.ProximalDistal
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.UniformSpace.Equicontinuity

import PaperLib.Dynamics.Minimal.EllisSemigroup.AuslanderEllis
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Equicontinuous Actions, Coalescent Systems, and Distality of Equicontinuous Group Actions

This module develops the foundations of equicontinuous and uniformly equicontinuous actions on
uniform spaces, Auslander coalescence on topological spaces, Lipschitz and isometric criteria for
uniform equicontinuity, and the distality of uniformly equicontinuous group actions:
1. Typeclasses `MulAction.IsEquicontinuous`, `AddAction.IsEquicontinuous`,
   `MulAction.IsUniformEquicontinuous`, `AddAction.IsUniformEquicontinuous`,
   `MulAction.IsCoalescent`, and `AddAction.IsCoalescent`, together with entourage
   characterizations, pointwise continuity instances, compact equivalence between pointwise and
   uniform equicontinuity, and promoted homeomorphisms for coalescent compact Hausdorff actions.
2. Pseudometric $1$-Lipschitz and isometric criteria for uniform equicontinuity, distality of
   uniformly equicontinuous group actions on separated uniform spaces
   (`MulAction.IsUniformEquicontinuous.isDistal`), and immediate Ellis-theoretic corollaries
   (minimality of every orbit closure and global almost periodicity).

## Main declarations

- `MulAction.IsEquicontinuous`, `AddAction.IsEquicontinuous`,
  `MulAction.IsUniformEquicontinuous`, `AddAction.IsUniformEquicontinuous`,
  `MulAction.IsCoalescent`, `AddAction.IsCoalescent`: equicontinuous actions, uniformly
  equicontinuous actions, and Auslander coalescent dynamical systems.
- `MulAction.isEquicontinuous_iff_isUniformEquicontinuous`,
  `MulAction.isUniformEquicontinuous_of_lipschitz_one`,
  `MulAction.isUniformEquicontinuous_of_isometry`, `MulAction.IsUniformEquicontinuous.isDistal`,
  `MulAction.isMinimalSet_closure_orbit_of_isUniformEquicontinuous`,
  `MulAction.isAlmostPeriodicPt_of_isUniformEquicontinuous`: compact-space equivalence,
  $1$-Lipschitz / isometric criteria, and distality of uniformly equicontinuous group actions.
-/

@[expose] public section

open Filter Function Set UniformSpace
open scoped Uniformity Topology Pointwise

/-! ### Section 1: Equicontinuous Actions and Coalescent Dynamical Systems -/

/-- An additive action of $M$ on a uniform space $X$ is *equicontinuous* if the indexed family of
phase transformations $m \mapsto (x \mapsto m +_v x)$ is equicontinuous at every point of $X$. -/
class AddAction.IsEquicontinuous (M X : Type*) [UniformSpace X] [VAdd M X] : Prop where
  /-- Pointwise equicontinuity of the additive phase-map family $m \mapsto (m +_v \cdot)$. -/
  equicontinuous : Equicontinuous (fun m : M ↦ (m +ᵥ · : X → X))

/-- An action of $M$ on a uniform space $X$ is *equicontinuous* if the indexed family of phase
transformations $m \mapsto (x \mapsto m \cdot x)$ is equicontinuous at every point of $X$. -/
@[to_additive]
class MulAction.IsEquicontinuous (M X : Type*) [UniformSpace X] [SMul M X] : Prop where
  /-- Pointwise equicontinuity of the phase-map family $m \mapsto (m \cdot -)$. -/
  equicontinuous : Equicontinuous (fun m : M ↦ (m • · : X → X))

/-- An additive action of $M$ on a uniform space $X$ is *uniformly equicontinuous* if the indexed
family of phase transformations $m \mapsto (x \mapsto m +_v x)$ is uniformly equicontinuous on
$X$. -/
class AddAction.IsUniformEquicontinuous (M X : Type*) [UniformSpace X] [VAdd M X] : Prop where
  /-- Uniform equicontinuity of the additive phase-map family $m \mapsto (m +_v \cdot)$. -/
  uniformEquicontinuous : UniformEquicontinuous (fun m : M ↦ (m +ᵥ · : X → X))

/-- An action of $M$ on a uniform space $X$ is *uniformly equicontinuous* if the indexed family of
phase transformations $m \mapsto (x \mapsto m \cdot x)$ is uniformly equicontinuous on $X$. -/
@[to_additive]
class MulAction.IsUniformEquicontinuous (M X : Type*) [UniformSpace X] [SMul M X] : Prop where
  /-- Uniform equicontinuity of the phase-map family $m \mapsto (m \cdot -)$. -/
  uniformEquicontinuous : UniformEquicontinuous (fun m : M ↦ (m • · : X → X))

/-- An additive action of $M$ on a topological space $X$ is *coalescent* (in the sense of
Auslander) if every continuous surjective $M$-equivariant self-map $f : X \to X$ is bijective. -/
class AddAction.IsCoalescent (M X : Type*) [TopologicalSpace X] [VAdd M X] : Prop where
  /-- Every continuous surjective $M$-equivariant self-map of $X$ is bijective. -/
  bijective_of_surjective :
    ∀ ⦃f : X → X⦄, Continuous f → Surjective f → (∀ m : M, ∀ x : X, f (m +ᵥ x) = m +ᵥ f x) →
      Bijective f

/-- An action of $M$ on a topological space $X$ is *coalescent* (in the sense of Auslander) if
every continuous surjective $M$-equivariant self-map $f : X \to X$ is bijective. -/
@[to_additive]
class MulAction.IsCoalescent (M X : Type*) [TopologicalSpace X] [SMul M X] : Prop where
  /-- Every continuous surjective $M$-equivariant self-map of $X$ is bijective. -/
  bijective_of_surjective :
    ∀ ⦃f : X → X⦄, Continuous f → Surjective f → (∀ m : M, ∀ x : X, f (m • x) = m • f x) →
      Bijective f

namespace MulAction

section BasicEquicontinuous

variable {M X : Type*} [UniformSpace X] [SMul M X]

/-- Characterization of `MulAction.IsEquicontinuous` as equicontinuity of $m \mapsto (m \cdot -)$.
-/
@[to_additive
  /-- Characterization of `AddAction.IsEquicontinuous` as equicontinuity of
  $m \mapsto (m +_v \cdot)$. -/]
theorem isEquicontinuous_iff :
    IsEquicontinuous M X ↔ Equicontinuous (fun m : M ↦ (m • · : X → X)) :=
  ⟨fun h ↦ h.equicontinuous, fun h ↦ ⟨h⟩⟩

/-- Characterization of `MulAction.IsUniformEquicontinuous` as `UniformEquicontinuous` of
$m \mapsto (m \cdot -)$. -/
@[to_additive
  /-- Characterization of `AddAction.IsUniformEquicontinuous` as `UniformEquicontinuous` of
  $m \mapsto (m +_v \cdot)$. -/]
theorem isUniformEquicontinuous_iff :
    IsUniformEquicontinuous M X ↔ UniformEquicontinuous (fun m : M ↦ (m • · : X → X)) :=
  ⟨fun h ↦ h.uniformEquicontinuous, fun h ↦ ⟨h⟩⟩

/-- Entourage characterization of `MulAction.IsUniformEquicontinuous`: for every entourage
$V \in \mathcal{U}_X$ there exists $U \in \mathcal{U}_X$ such that $(x, y) \in U$ implies
$(m \cdot x, m \cdot y) \in V$ for all $m \in M$. -/
@[to_additive
  /-- Entourage characterization of `AddAction.IsUniformEquicontinuous`: for every entourage
  $V \in \mathcal{U}_X$ there exists $U \in \mathcal{U}_X$ such that $(x, y) \in U$ implies
  $(m +_v x, m +_v y) \in V$ for all $m \in M$. -/]
theorem isUniformEquicontinuous_iff_entourage :
    IsUniformEquicontinuous M X ↔
      ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, ∀ ⦃x y : X⦄, (x, y) ∈ U → ∀ m : M, (m • x, m • y) ∈ V := by
  rw [isUniformEquicontinuous_iff, (𝓤 X).basis_sets.uniformEquicontinuous_iff_left]
  simp only [id_eq]

/-- Every uniformly equicontinuous action is pointwise equicontinuous. -/
@[to_additive
  /-- Every uniformly equicontinuous additive action is pointwise equicontinuous. -/]
instance IsUniformEquicontinuous.toIsEquicontinuous [IsUniformEquicontinuous M X] :
    IsEquicontinuous M X :=
  ⟨IsUniformEquicontinuous.uniformEquicontinuous.equicontinuous⟩

/-- Every equicontinuous action acts by continuous phase maps (`ContinuousConstSMul M X`). -/
@[to_additive
  /-- Every equicontinuous additive action acts by continuous phase maps
  (`ContinuousConstVAdd M X`). -/]
instance IsEquicontinuous.continuousConstSMul [IsEquicontinuous M X] :
    ContinuousConstSMul M X :=
  ⟨fun m ↦ (IsEquicontinuous.equicontinuous (M := M) (X := X)).continuous m⟩

/-- On a compact uniform space, pointwise equicontinuity of an action is equivalent to uniform
equicontinuity. -/
@[to_additive
  /-- On a compact uniform space, pointwise equicontinuity of an additive action is equivalent to
  uniform equicontinuity. -/]
theorem isEquicontinuous_iff_isUniformEquicontinuous [CompactSpace X] :
    IsEquicontinuous M X ↔ IsUniformEquicontinuous M X :=
  ⟨fun h ↦ ⟨CompactSpace.uniformEquicontinuous_of_equicontinuous h.equicontinuous⟩,
    fun _ ↦ inferInstance⟩

end BasicEquicontinuous

section BasicCoalescent

variable {M X : Type*} [TopologicalSpace X] [SMul M X]

/-- Characterization of `MulAction.IsCoalescent`: every continuous surjective $M$-equivariant
self-map of $X$ is bijective. -/
@[to_additive
  /-- Characterization of `AddAction.IsCoalescent`: every continuous surjective $M$-equivariant
  self-map of $X$ is bijective. -/]
theorem isCoalescent_iff :
    IsCoalescent M X ↔ ∀ ⦃f : X → X⦄, Continuous f → Surjective f →
      (∀ m : M, ∀ x : X, f (m • x) = m • f x) → Bijective f :=
  ⟨fun h ↦ h.bijective_of_surjective, fun h ↦ ⟨h⟩⟩

/-- On a compact Hausdorff coalescent $M$-space, every continuous surjective $M$-equivariant
self-map $f : X \to X$ is a homeomorphism (`IsHomeomorph f`). -/
@[to_additive
  /-- On a compact Hausdorff coalescent additive $M$-space, every continuous surjective
  $M$-equivariant self-map $f : X \to X$ is a homeomorphism (`IsHomeomorph f`). -/]
theorem IsCoalescent.isHomeomorph_of_surjective [CompactSpace X] [T2Space X] [IsCoalescent M X]
    {f : X → X} (hfc : Continuous f) (hfs : Surjective f)
    (hfeq : ∀ m : M, ∀ x : X, f (m • x) = m • f x) : IsHomeomorph f :=
  isHomeomorph_iff_continuous_bijective.mpr
    ⟨hfc, IsCoalescent.bijective_of_surjective hfc hfs hfeq⟩

/-- Bundled homeomorphism promoted from a continuous surjective $M$-equivariant self-map of a
compact Hausdorff coalescent $M$-space. -/
@[to_additive
  /-- Bundled homeomorphism promoted from a continuous surjective $M$-equivariant self-map of a
  compact Hausdorff coalescent additive $M$-space. -/]
noncomputable def IsCoalescent.homeomorphOfSurjective [CompactSpace X] [T2Space X]
    [IsCoalescent M X] {f : X → X} (hfc : Continuous f) (hfs : Surjective f)
    (hfeq : ∀ m : M, ∀ x : X, f (m • x) = m • f x) : X ≃ₜ X :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f (IsCoalescent.bijective_of_surjective hfc hfs hfeq)) hfc

/-- Pointwise evaluation of `MulAction.IsCoalescent.homeomorphOfSurjective`. -/
@[to_additive (attr := simp, grind =)
  /-- Pointwise evaluation of `AddAction.IsCoalescent.homeomorphOfSurjective`. -/]
theorem IsCoalescent.homeomorphOfSurjective_apply [CompactSpace X] [T2Space X] [IsCoalescent M X]
    {f : X → X} (hfc : Continuous f) (hfs : Surjective f)
    (hfeq : ∀ m : M, ∀ x : X, f (m • x) = m • f x) (x : X) :
    IsCoalescent.homeomorphOfSurjective (M := M) hfc hfs hfeq x = f x := rfl

end BasicCoalescent

/-! ### Section 2: Lipschitz / Isometric Equicontinuity and Distality of Group Actions -/

section PseudoMetricEquicontinuous

variable {M X : Type*} [PseudoMetricSpace X] [SMul M X]

/-- On a pseudometric space, any action by $1$-Lipschitz maps ($d(m \cdot x, m \cdot y) \le d(x, y)$
for all $m \in M$ and $x, y \in X$) is uniformly equicontinuous. -/
@[to_additive AddAction.isUniformEquicontinuous_of_lipschitz_one
  /-- On a pseudometric space, any additive action by $1$-Lipschitz maps
  ($d(m +_v x, m +_v y) \le d(x, y)$ for all $m \in M$ and $x, y \in X$) is uniformly
  equicontinuous. -/]
theorem isUniformEquicontinuous_of_lipschitz_one
    (hlip : ∀ m : M, ∀ x y : X, dist (m • x) (m • y) ≤ dist x y) :
    IsUniformEquicontinuous M X := by
  rw [isUniformEquicontinuous_iff, Metric.uniformEquicontinuous_iff]
  exact fun ε hε ↦ ⟨ε, hε, fun x y hxy m ↦ (hlip m x y).trans_lt hxy⟩

/-- On a pseudometric space, any action by isometries is uniformly equicontinuous. -/
@[to_additive
  /-- On a pseudometric space, any additive action by isometries is uniformly equicontinuous. -/]
theorem isUniformEquicontinuous_of_isometry (hiso : ∀ m : M, Isometry (m • · : X → X)) :
    IsUniformEquicontinuous M X :=
  isUniformEquicontinuous_of_lipschitz_one fun m x y ↦ ((hiso m).dist_eq x y).le

end PseudoMetricEquicontinuous

section DistalOfUniformEquicontinuous

/-- **Distality of uniformly equicontinuous group actions**: every uniformly equicontinuous group
action on a separated (`T0Space`, equivalently Hausdorff) uniform space is distal. -/
@[to_additive
  /-- **Distality of uniformly equicontinuous additive group actions**: every uniformly
  equicontinuous additive group action on a separated (`T0Space`, equivalently Hausdorff) uniform
  space is distal. -/]
theorem IsUniformEquicontinuous.isDistal {G X : Type*} [Group G] [UniformSpace X] [T0Space X]
    [MulAction G X] [IsUniformEquicontinuous G X] : IsDistal G X := by
  rw [isDistal_iff]
  intro x y hprox
  refine eq_of_uniformity fun {V} hV ↦ ?_
  obtain ⟨U, hU, hUV⟩ := isUniformEquicontinuous_iff_entourage.mp ‹_› V hV
  obtain ⟨g, hg⟩ := proximal_iff.mp hprox U hU
  simpa only [inv_smul_smul] using hUV hg g⁻¹

/-- Typeclass instance registering distality of any uniformly equicontinuous group action on a
separated uniform space. -/
@[to_additive
  /-- Typeclass instance registering distality of any uniformly equicontinuous additive group
  action on a separated uniform space. -/]
instance instIsDistalOfIsUniformEquicontinuous {G X : Type*} [Group G] [UniformSpace X]
    [T0Space X] [MulAction G X] [IsUniformEquicontinuous G X] : IsDistal G X :=
  IsUniformEquicontinuous.isDistal

/-- On a compact Hausdorff uniform space, every orbit closure under a uniformly equicontinuous
group action is a minimal invariant set. -/
@[to_additive
  /-- On a compact Hausdorff uniform space, every orbit closure under a uniformly equicontinuous
  additive group action is a minimal invariant set. -/]
theorem isMinimalSet_closure_orbit_of_isUniformEquicontinuous {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    [IsUniformEquicontinuous G X] (x : X) :
    IsMinimalSet G (closure (MulAction.orbit G x)) :=
  isMinimalSet_closure_orbit_of_isDistal x

/-- On a compact Hausdorff uniform space, every point is almost periodic under a uniformly
equicontinuous group action. -/
@[to_additive
  /-- On a compact Hausdorff uniform space, every point is almost periodic under a uniformly
  equicontinuous additive group action. -/]
theorem isAlmostPeriodicPt_of_isUniformEquicontinuous {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [IsUniformEquicontinuous G X] (x : X) :
    IsAlmostPeriodicPt G x :=
  isAlmostPeriodicPt_of_isDistal x

end DistalOfUniformEquicontinuous

end MulAction

namespace AddAction

/-- Uniform equicontinuity of an additive action `AddAction.IsUniformEquicontinuous M X` transfers
to `MulAction.IsUniformEquicontinuous (Multiplicative M) X`. -/
instance instIsUniformEquicontinuousMultiplicative {M X : Type*} [UniformSpace X] [VAdd M X]
    [AddAction.IsUniformEquicontinuous M X] :
    MulAction.IsUniformEquicontinuous (Multiplicative M) X where
  uniformEquicontinuous V hV := by
    filter_upwards [AddAction.IsUniformEquicontinuous.uniformEquicontinuous (M := M) (X := X) V hV]
      with xy hxy m using hxy (Multiplicative.toAdd m)

end AddAction

end
