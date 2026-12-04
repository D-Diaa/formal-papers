module

public import PaperLib.Dynamics.Minimal.Factor
public import PaperLib.Dynamics.Minimal.ProximalDistal
public import Mathlib.Dynamics.Transitive

import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Closeds

/-!
# Almost One-to-One Extensions, Proximal Extensions, and the O-Diagram Theorem

This module develops equivariant factor maps, almost one-to-one extensions, proximal extensions,
transitivity and minimality lifting across almost one-to-one extensions, and the Auslander–Glasner
**O-diagram theorem** (shadow diagram theorem) for minimal continuous group actions on compact
metric spaces:
1. Equivariant factor maps (`AddAction.IsFactorMap`), almost one-to-one maps
   (`AddAction.IsAlmostOneToOne`), and uniform proximal extensions
   (`AddAction.IsProximalExtension`), with identity, composition, and finite/countable product
   closure (`AddAction.IsFactorMap.pi`, `AddAction.IsAlmostOneToOne.pi`).
2. Automatic minimality (`AddAction.isMinimal_of_dense_unique_fiber`,
   `AddAction.IsAlmostOneToOne.isMinimal`) and proximality
   (`AddAction.isProximalExtension_of_exists_unique_fiber`,
   `AddAction.IsAlmostOneToOne.isProximalExtension`) of almost one-to-one extensions of minimal
   compact Hausdorff actions.
3. Lifting of topological transitivity (`AddAction.isTopologicallyTransitive_of_dense_unique_fiber`,
   `AddAction.IsAlmostOneToOne.isTopologicallyTransitive`), dense orbits
   (`AddAction.dense_orbit_of_dense_unique_fiber`, `AddAction.IsAlmostOneToOne.exists_dense_orbit`),
   Birkhoff's dense-orbit theorem (`AddAction.isGδ_and_dense_setOf_dense_orbit`,
   `AddAction.exists_dense_orbit_of_isTopologicallyTransitive`), and diagonal $\mathbb{Z}$-actions
   on powers (`AddAction.piZSMulAddAction`,
   `AddAction.IsAlmostOneToOne.isTopologicallyTransitive_pi`,
   `AddAction.IsAlmostOneToOne.exists_dense_orbit_pi`).
4. The **O-diagram theorem** (`AddAction.exists_oDiagram`): every factor map $\pi : X \to Y$
   between minimal continuous actions of an additive group $G$ on nonempty compact metric spaces
   fits into a commutative square $\pi \circ \sigma' = \tau' \circ \pi'$ of minimal compact metric
   $G$-systems where $\sigma' : X' \to X$ and $\tau' : Y' \to Y$ are almost one-to-one factor maps
   and $\pi' : X' \to Y'$ is an open factor map, proved constructively via upper semicontinuous
   fiber maps into `TopologicalSpace.NonemptyCompacts` and Fort's theorem.
5. Concrete `[Nontrivial]` positive and negative separation witnesses on `ZMod 2` and
   `ZMod 4 → ZMod 2`.

## Main declarations

- `AddAction.IsFactorMap`, `AddAction.IsAlmostOneToOne`, `AddAction.IsProximalExtension`: factor
  maps, almost one-to-one maps, and proximal extensions.
- `AddAction.IsFactorMap.comp`, `AddAction.IsFactorMap.id`, `AddAction.IsFactorMap.pi`,
  `AddAction.IsAlmostOneToOne.exists_unique_fiber`, `AddAction.IsAlmostOneToOne.dense_unique_fiber`,
  `AddAction.IsAlmostOneToOne.pi`: structural closure and fiber APIs.
- `AddAction.isMinimal_of_dense_unique_fiber`, `AddAction.IsAlmostOneToOne.isMinimal`,
  `AddAction.isProximalExtension_of_exists_unique_fiber`,
  `AddAction.IsAlmostOneToOne.isProximalExtension`: minimality and proximality of almost one-to-one
  extensions.
- `AddAction.isTopologicallyTransitive_of_dense_unique_fiber`,
  `AddAction.IsAlmostOneToOne.isTopologicallyTransitive`,
  `AddAction.dense_orbit_of_dense_unique_fiber`, `AddAction.IsAlmostOneToOne.exists_dense_orbit`,
  `AddAction.exists_dense_orbit_of_isTopologicallyTransitive`, `AddAction.piZSMulAddAction`,
  `AddAction.IsAlmostOneToOne.isTopologicallyTransitive_pi`,
  `AddAction.IsAlmostOneToOne.exists_dense_orbit_pi`: transitivity and dense-orbit lifting.
- `AddAction.exists_oDiagram`: the Auslander–Glasner O-diagram (shadow diagram) theorem.
- `AddAction.zmodFourToTwo`, `AddAction.isFactorMap_int_zmodFourToTwo`,
  `AddAction.not_isAlmostOneToOne_zmodFourToTwo`,
  `AddAction.not_isProximalExtension_int_zmodFourToTwo`,
  `AddAction.exists_nontrivial_isFactorMap_and_isAlmostOneToOne_and_isProximalExtension`,
  `AddAction.exists_nontrivial_isFactorMap_and_not_isAlmostOneToOne_and_not_isProximalExtension`,
  `AddAction.exists_nontrivial_oDiagram`: concrete separation and non-vacuity witnesses.
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped Pointwise Topology

universe u

namespace AddAction

/-! ### Section 1: Factor Maps, Almost One-to-One Maps, and Proximal Extensions -/

section FactorMapDefs

/-- A map $\pi : X \to Y$ between topological spaces carrying additive $G$-actions is a *factor map*
if $\pi$ is continuous, surjective, and $G$-equivariant ($\pi(g +_v x) = g +_v \pi(x)$ for all
$g \in G$ and $x \in X$). -/
def IsFactorMap (G : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [VAdd G X] [VAdd G Y] (π : X → Y) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ ∀ g : G, ∀ x : X, π (g +ᵥ x) = g +ᵥ π x

/-- Definitional unfolding of `AddAction.IsFactorMap`. -/
lemma isFactorMap_def (G : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [VAdd G X] [VAdd G Y] (π : X → Y) :
    IsFactorMap G π =
      (Continuous π ∧ Function.Surjective π ∧ ∀ g : G, ∀ x : X, π (g +ᵥ x) = g +ᵥ π x) :=
  rfl

/-- The identity map on $X$ is a $G$-factor map. -/
theorem IsFactorMap.id {G X : Type*} [TopologicalSpace X] [VAdd G X] :
    IsFactorMap G (_root_.id : X → X) :=
  ⟨continuous_id, Function.surjective_id, fun _ _ ↦ rfl⟩

section FactorMapBasic

variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [VAdd G X] [VAdd G Y]
  {π : X → Y}

/-- Characterization of `AddAction.IsFactorMap` by continuity, surjectivity, and
$G$-equivariance. -/
@[simp, grind =]
lemma isFactorMap_iff :
    IsFactorMap G π ↔
      Continuous π ∧ Function.Surjective π ∧ ∀ g : G, ∀ x : X, π (g +ᵥ x) = g +ᵥ π x :=
  Iff.rfl

/-- Every factor map is continuous. -/
theorem IsFactorMap.continuous (hπ : IsFactorMap G π) : Continuous π := hπ.1

/-- Every factor map is surjective. -/
theorem IsFactorMap.surjective (hπ : IsFactorMap G π) : Function.Surjective π := hπ.2.1

/-- Every factor map is $G$-equivariant. -/
theorem IsFactorMap.equivariant (hπ : IsFactorMap G π) (g : G) (x : X) :
    π (g +ᵥ x) = g +ᵥ π x := hπ.2.2 g x

/-- Factor maps are closed under composition. -/
theorem IsFactorMap.comp {Z : Type*} [TopologicalSpace Z] [VAdd G Z] {τ : Y → Z}
    (hτ : IsFactorMap G τ) (hπ : IsFactorMap G π) : IsFactorMap G (τ ∘ π) :=
  ⟨hτ.continuous.comp hπ.continuous, hτ.surjective.comp hπ.surjective, fun g x ↦ by
    simp only [Function.comp_apply, hπ.equivariant, hτ.equivariant]⟩

/-- Coordinatewise application of a $G$-factor map $\pi : X \to Y$ on an indexed power
$\iota \to X$ is a $G$-factor map under the diagonal $G$-action. -/
theorem IsFactorMap.pi {ι : Type*} (hπ : IsFactorMap G π) :
    IsFactorMap G (fun (x : ι → X) (i : ι) ↦ π (x i)) := by
  refine ⟨continuous_pi fun i ↦ hπ.continuous.comp (continuous_apply i), fun y ↦ ?_,
    fun g x ↦ funext fun i ↦ hπ.equivariant g (x i)⟩
  choose f hf using fun i ↦ hπ.surjective (y i)
  exact ⟨f, funext hf⟩

end FactorMapBasic

/-- Every continuous $G$-equivariant map from a nonempty compact $G$-space onto a minimal Hausdorff
$G$-space is automatically a factor map. -/
theorem IsFactorMap.of_isMinimal {G X Y : Type*} [AddMonoid G] [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [TopologicalSpace Y] [T2Space Y] [VAdd G X] [AddAction G Y]
    [AddAction.IsMinimal G Y] {π : X → Y} (hπc : Continuous π)
    (heq : ∀ g : G, ∀ x : X, π (g +ᵥ x) = g +ᵥ π x) : IsFactorMap G π :=
  ⟨hπc, surjective_of_isMinimal (M := G) hπc heq, heq⟩

/-- Minimality descends along any factor map of additive monoid actions. -/
theorem IsFactorMap.isMinimal {G X Y : Type*} [AddMonoid G] [TopologicalSpace X]
    [TopologicalSpace Y] [AddAction G X] [AddAction G Y] [AddAction.IsMinimal G X] {π : X → Y}
    (hπ : IsFactorMap G π) : AddAction.IsMinimal G Y :=
  IsMinimal.of_surjective_equivariant (M := G) (N := G) (φ := _root_.id)
    hπ.continuous hπ.surjective hπ.equivariant

end FactorMapDefs

section AlmostOneToOneAndProximalDefs

/-- A map $\pi : X \to Y$ from a topological space $X$ is *almost one-to-one* if there exists a
dense $G_\delta$ subset $\Omega \subseteq X$ of points whose $\pi$-fibers are singletons
($\pi(x') = \pi(x) \implies x' = x$). -/
def IsAlmostOneToOne {X Y : Type*} [TopologicalSpace X] (π : X → Y) : Prop :=
  ∃ Ω : Set X, IsGδ Ω ∧ Dense Ω ∧ ∀ x ∈ Ω, ∀ x' : X, π x' = π x → x' = x

/-- Definitional unfolding of `AddAction.IsAlmostOneToOne`. -/
lemma isAlmostOneToOne_def {X Y : Type*} [TopologicalSpace X] (π : X → Y) :
    IsAlmostOneToOne π =
      (∃ Ω : Set X, IsGδ Ω ∧ Dense Ω ∧ ∀ x ∈ Ω, ∀ x' : X, π x' = π x → x' = x) :=
  rfl

/-- Characterization of `AddAction.IsAlmostOneToOne` via existence of a dense $G_\delta$ locus of
injectivity points. -/
@[simp, grind =]
lemma isAlmostOneToOne_iff {X Y : Type*} [TopologicalSpace X] {π : X → Y} :
    IsAlmostOneToOne π ↔
      ∃ Ω : Set X, IsGδ Ω ∧ Dense Ω ∧ ∀ x ∈ Ω, ∀ x' : X, π x' = π x → x' = x :=
  Iff.rfl

/-- On a nonempty space $X$, every almost one-to-one map $\pi : X \to Y$ admits at least one point
$x_0 \in X$ whose fiber $\pi^{-1}(\{\pi(x_0)\})$ is `{x₀}`. -/
theorem IsAlmostOneToOne.exists_unique_fiber {X Y : Type*} [TopologicalSpace X] [Nonempty X]
    {π : X → Y} (hπ : IsAlmostOneToOne π) :
    ∃ x₀ : X, ∀ x' : X, π x' = π x₀ → x' = x₀ := by
  rcases hπ with ⟨Ω, _, hΩd, hΩinj⟩
  obtain ⟨x₀, hx₀⟩ := hΩd.nonempty
  exact ⟨x₀, hΩinj x₀ hx₀⟩

/-- For any almost one-to-one map $\pi : X \to Y$, the set of points $x \in X$ with singleton fiber
$\pi^{-1}(\{\pi(x)\}) = \{x\}$ is dense in $X$. -/
theorem IsAlmostOneToOne.dense_unique_fiber {X Y : Type*} [TopologicalSpace X] {π : X → Y}
    (hπ : IsAlmostOneToOne π) :
    Dense {x : X | ∀ x' : X, π x' = π x → x' = x} := by
  rcases hπ with ⟨Ω, _, hΩd, hΩinj⟩
  exact hΩd.mono hΩinj

/-- Every injective map from a topological space is almost one-to-one (witnessed by `Set.univ`). -/
theorem IsAlmostOneToOne.of_injective {X Y : Type*} [TopologicalSpace X] {π : X → Y}
    (hinj : Function.Injective π) : IsAlmostOneToOne π :=
  ⟨Set.univ, IsGδ.univ, dense_univ, fun _ _ _ h ↦ hinj h⟩

/-- The identity map on any topological space is almost one-to-one. -/
theorem IsAlmostOneToOne.id {X : Type*} [TopologicalSpace X] :
    IsAlmostOneToOne (_root_.id : X → X) :=
  IsAlmostOneToOne.of_injective Function.injective_id

/-- Coordinatewise application of an almost one-to-one map $\pi : X \to Y$ on a countable power
$\iota \to X$ (in particular $\mathrm{Fin}\,d \to X$) is almost one-to-one. -/
theorem IsAlmostOneToOne.pi {X Y ι : Type*} [TopologicalSpace X] [Countable ι] {π : X → Y}
    (hπ : IsAlmostOneToOne π) :
    IsAlmostOneToOne (fun (x : ι → X) (i : ι) ↦ π (x i)) := by
  rcases hπ with ⟨Ω, hΩg, hΩd, hΩinj⟩
  refine ⟨Set.univ.pi (fun _ : ι ↦ Ω), ?_, dense_pi Set.univ (fun _ _ ↦ hΩd), fun x hx x' heq ↦ ?_⟩
  · have hpi : Set.univ.pi (fun _ : ι ↦ Ω) = ⋂ i : ι, (fun z : ι → X ↦ z i) ⁻¹' Ω := by
      ext z; simp
    rw [hpi]
    exact IsGδ.iInter fun i ↦ hΩg.preimage (continuous_apply i)
  · exact funext fun i ↦ hΩinj (x i) (hx i trivial) (x' i) (congr_fun heq i)

/-- A map $\pi : X \to Y$ from a uniform $G$-space $X$ is a *proximal extension* if every pair of
points $x, x' \in X$ lying in the same fiber ($\pi(x) = \pi(x')$) is proximal under $G$. -/
def IsProximalExtension (G : Type*) {X Y : Type*} [UniformSpace X] [VAdd G X] (π : X → Y) : Prop :=
  ∀ ⦃x x' : X⦄, π x = π x' → AddAction.Proximal G x x'

/-- Definitional unfolding of `AddAction.IsProximalExtension`. -/
lemma isProximalExtension_def (G : Type*) {X Y : Type*} [UniformSpace X] [VAdd G X] (π : X → Y) :
    IsProximalExtension G π = (∀ ⦃x x' : X⦄, π x = π x' → AddAction.Proximal G x x') := rfl

/-- Fiberwise characterization of `AddAction.IsProximalExtension`. -/
@[simp, grind =]
lemma isProximalExtension_iff {G X Y : Type*} [UniformSpace X] [VAdd G X] {π : X → Y} :
    IsProximalExtension G π ↔ ∀ ⦃x x' : X⦄, π x = π x' → AddAction.Proximal G x x' := Iff.rfl

/-- Applying `AddAction.IsProximalExtension` to two points in the same $\pi$-fiber yields
`AddAction.Proximal`. -/
theorem IsProximalExtension.proximal {G X Y : Type*} [UniformSpace X] [VAdd G X] {π : X → Y}
    (hπ : IsProximalExtension G π) {x x' : X} (h : π x = π x') : AddAction.Proximal G x x' := hπ h

/-- Over a nonempty acting carrier $G$, every injective map from a uniform $G$-space is a proximal
extension. -/
theorem IsProximalExtension.of_injective {G X Y : Type*} [Nonempty G] [UniformSpace X] [VAdd G X]
    {π : X → Y} (hinj : Function.Injective π) : IsProximalExtension G π :=
  fun x _ h ↦ hinj h ▸ AddAction.proximal_refl x

/-- Over a nonempty acting carrier $G$, the identity map is a proximal extension. -/
theorem IsProximalExtension.id {G X : Type*} [Nonempty G] [UniformSpace X] [VAdd G X] :
    IsProximalExtension G (_root_.id : X → X) :=
  IsProximalExtension.of_injective Function.injective_id

end AlmostOneToOneAndProximalDefs

/-! ### Section 2: Minimality and Proximality of Almost One-to-One Extensions -/

section MinimalityAndProximality

/-- If $X$ is compact, $Y$ is a minimal Hausdorff $G$-space, $\pi : X \to Y$ is continuous and
$G$-equivariant, and the singleton-fiber points of $\pi$ are dense in $X$, then the action of $G$ on
$X$ is minimal. -/
theorem isMinimal_of_dense_unique_fiber {G X Y : Type*} [AddMonoid G] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [AddAction G X] [ContinuousConstVAdd G X]
    [AddAction G Y] [AddAction.IsMinimal G Y] {π : X → Y} (hπc : Continuous π)
    (heq : ∀ g : G, ∀ x : X, π (g +ᵥ x) = g +ᵥ π x)
    (hdense : Dense {x : X | ∀ x' : X, π x' = π x → x' = x}) :
    AddAction.IsMinimal G X := by
  rw [isMinimal_iff_isClosed_vadd_invariant G]
  intro M hMcl hMinv
  refine M.eq_empty_or_nonempty.imp_right fun hMne ↦ ?_
  have himg_cl : IsClosed (π '' M) := (hMcl.isCompact.image hπc).isClosed
  have himg_inv : ∀ g : G, g +ᵥ (π '' M) ⊆ π '' M := by
    rintro g _ ⟨_, ⟨x, hxM, rfl⟩, rfl⟩
    exact ⟨g +ᵥ x, hMinv g ⟨x, hxM, rfl⟩, heq g x⟩
  have himg_univ : π '' M = Set.univ :=
    (eq_empty_or_univ_of_vadd_invariant_closed G himg_cl himg_inv).resolve_left
      (hMne.image π).ne_empty
  have hsub : {x : X | ∀ x' : X, π x' = π x → x' = x} ⊆ M := by
    intro x hx
    have hπx : π x ∈ π '' M := himg_univ.symm ▸ Set.mem_univ (π x)
    rcases hπx with ⟨x', hx'M, hxx'⟩
    exact hx x' hxx' ▸ hx'M
  exact Set.Subset.antisymm (Set.subset_univ M)
    (hdense.closure_eq ▸ closure_minimal hsub hMcl)

/-- Any almost one-to-one continuous $G$-equivariant map from a compact $G$-space into a minimal
Hausdorff $G$-space forces $X$ to be minimal under $G$. -/
theorem IsAlmostOneToOne.isMinimal {G X Y : Type*} [AddMonoid G] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [AddAction G X] [ContinuousConstVAdd G X]
    [AddAction G Y] [AddAction.IsMinimal G Y] {π : X → Y} (ha : IsAlmostOneToOne π)
    (hπc : Continuous π) (heq : ∀ g : G, ∀ x : X, π (g +ᵥ x) = g +ᵥ π x) :
    AddAction.IsMinimal G X :=
  isMinimal_of_dense_unique_fiber hπc heq ha.dense_unique_fiber

/-- **Proximality of extensions with a singleton fiber**: if $X$ is a compact Hausdorff uniform
space with a minimal $G$-action, $Y$ is Hausdorff, and $\pi : X \to Y$ is continuous,
$G$-equivariant, and possesses at least one singleton fiber $\pi^{-1}(\{\pi(x_0)\}) = \{x_0\}$, then
$\pi$ is a proximal extension. -/
theorem isProximalExtension_of_exists_unique_fiber {G X Y : Type*} [AddMonoid G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] [AddAction G X]
    [AddAction.IsMinimal G X] [VAdd G Y] {π : X → Y} (hπc : Continuous π)
    (heq : ∀ g : G, ∀ x : X, π (g +ᵥ x) = g +ᵥ π x)
    (huniq : ∃ x₀ : X, ∀ x' : X, π x' = π x₀ → x' = x₀) :
    IsProximalExtension G π := by
  rcases huniq with ⟨x₀, hx₀⟩
  intro x₁ x₂ h12
  let K : Set (X × X) := closure (AddAction.orbit G (x₁, x₂))
  have hfst_cl : IsClosed (Prod.fst '' K) :=
    (isClosed_closure.isCompact.image continuous_fst).isClosed
  have horb_sub : AddAction.orbit G x₁ ⊆ Prod.fst '' K := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g +ᵥ (x₁, x₂), subset_closure (AddAction.mem_orbit (x₁, x₂) g), rfl⟩
  have hx₀_mem : x₀ ∈ Prod.fst '' K :=
    closure_minimal horb_sub hfst_cl (AddAction.dense_orbit G x₁ x₀)
  rcases hx₀_mem with ⟨⟨a, z⟩, hazK, rfl⟩
  have hE_cl : IsClosed {q : X × X | π q.1 = π q.2} :=
    isClosed_eq (hπc.comp continuous_fst) (hπc.comp continuous_snd)
  have horb_E : AddAction.orbit G (x₁, x₂) ⊆ {q : X × X | π q.1 = π q.2} := by
    rintro _ ⟨g, rfl⟩
    change π (g +ᵥ x₁) = π (g +ᵥ x₂)
    rw [heq g x₁, h12, ← heq g x₂]
  have hπz : π a = π z := closure_minimal horb_E hE_cl hazK
  have hz_eq : z = a := hx₀ z hπz.symm
  subst hz_eq
  exact AddAction.proximal_of_mem_closure_orbit_diagonal hazK

/-- **Almost one-to-one minimal factor maps are proximal**: if $X$ is a nonempty compact Hausdorff
uniform minimal $G$-space, $Y$ is Hausdorff, and $\pi : X \to Y$ is an almost one-to-one $G$-factor
map, then $\pi$ is a proximal extension. -/
theorem IsAlmostOneToOne.isProximalExtension {G X Y : Type*} [AddMonoid G] [UniformSpace X]
    [CompactSpace X] [Nonempty X] [T2Space X] [TopologicalSpace Y] [T2Space Y] [AddAction G X]
    [AddAction.IsMinimal G X] [VAdd G Y] {π : X → Y} (ha : IsAlmostOneToOne π)
    (hπ : IsFactorMap G π) : IsProximalExtension G π :=
  isProximalExtension_of_exists_unique_fiber hπ.continuous hπ.equivariant ha.exists_unique_fiber

/-- Equivariant variant of `AddAction.IsAlmostOneToOne.isProximalExtension` assuming only continuity
and $G$-equivariance of $\pi$. -/
theorem IsAlmostOneToOne.isProximalExtension_of_equivariant {G X Y : Type*} [AddMonoid G]
    [UniformSpace X] [CompactSpace X] [Nonempty X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    [AddAction G X] [AddAction.IsMinimal G X] [VAdd G Y] {π : X → Y} (ha : IsAlmostOneToOne π)
    (hπc : Continuous π) (heq : ∀ g : G, ∀ x : X, π (g +ᵥ x) = g +ᵥ π x) :
    IsProximalExtension G π :=
  isProximalExtension_of_exists_unique_fiber hπc heq ha.exists_unique_fiber

end MinimalityAndProximality

/-! ### Section 3: Lifting Topological Transitivity and Dense Orbits -/

section TransitivityLifting

private lemma open_compl_image_compl_of_unique_fiber {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {π : X → Y} (hπc : Continuous π)
    {U : Set X} (hUo : IsOpen U) {u : X} (huU : u ∈ U)
    (hu_inj : ∀ x' : X, π x' = π u → x' = u) :
    IsOpen (π '' Uᶜ)ᶜ ∧ π u ∈ (π '' Uᶜ)ᶜ ∧ π ⁻¹' (π '' Uᶜ)ᶜ ⊆ U := by
  refine ⟨(hUo.isClosed_compl.isCompact.image hπc).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨x', hx'Uc, hx'eq⟩
    exact hx'Uc (hu_inj x' hx'eq ▸ huU)
  · intro x hx
    by_contra hxUc
    exact hx ⟨x, hxUc, rfl⟩

/-- **Topological transitivity lifts across extensions with dense singleton fibers**: if $X$ is
compact, $Y$ is Hausdorff, $\pi : X \to Y$ is an $H$-factor map whose singleton-fiber points are
dense in $X$, and the $H$-action on $Y$ is topologically transitive, then the $H$-action on $X$ is
topologically transitive. -/
theorem isTopologicallyTransitive_of_dense_unique_fiber {H X Y : Type*} [AddMonoid H]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    [AddAction H X] [AddAction H Y] [AddAction.IsTopologicallyTransitive H Y]
    {π : X → Y} (hπ : IsFactorMap H π)
    (hdense : Dense {x : X | ∀ x' : X, π x' = π x → x' = x}) :
    AddAction.IsTopologicallyTransitive H X where
  exists_vadd_inter {U V} hUo hUne hVo hVne := by
    obtain ⟨u, huU, hu_inj⟩ := hdense.inter_open_nonempty U hUo hUne
    obtain ⟨v, hvV, hv_inj⟩ := hdense.inter_open_nonempty V hVo hVne
    obtain ⟨hU'o, hu', hU'sub⟩ :=
      open_compl_image_compl_of_unique_fiber hπ.continuous hUo huU hu_inj
    obtain ⟨hV'o, hv', hV'sub⟩ :=
      open_compl_image_compl_of_unique_fiber hπ.continuous hVo hvV hv_inj
    obtain ⟨m, _, ⟨y₁, hy₁U', rfl⟩, hmy₁V'⟩ :=
      AddAction.IsTopologicallyTransitive.exists_vadd_inter (M := H) hU'o ⟨π u, hu'⟩ hV'o ⟨π v, hv'⟩
    obtain ⟨x₁, rfl⟩ := hπ.surjective y₁
    have hx₁U : x₁ ∈ U := hU'sub hy₁U'
    have hmx₁V : m +ᵥ x₁ ∈ V :=
      hV'sub (show π (m +ᵥ x₁) ∈ (π '' Vᶜ)ᶜ by rw [hπ.equivariant]; exact hmy₁V')
    exact ⟨m, m +ᵥ x₁, ⟨x₁, hx₁U, rfl⟩, hmx₁V⟩

/-- **Topological transitivity lifts across almost one-to-one factor maps** from compact spaces onto
Hausdorff spaces. -/
theorem IsAlmostOneToOne.isTopologicallyTransitive {H X Y : Type*} [AddMonoid H]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    [AddAction H X] [AddAction H Y] [AddAction.IsTopologicallyTransitive H Y]
    {π : X → Y} (ha : IsAlmostOneToOne π) (hπ : IsFactorMap H π) :
    AddAction.IsTopologicallyTransitive H X :=
  isTopologicallyTransitive_of_dense_unique_fiber hπ ha.dense_unique_fiber

/-- **Pointwise dense-orbit lifting**: if $X$ is compact, $Y$ is Hausdorff, $\pi : X \to Y$ is
continuous and $H$-equivariant with a dense set of singleton-fiber points, and $\pi(x_0)$ has a
dense $H$-orbit in $Y$, then $x_0$ has a dense $H$-orbit in $X$. -/
theorem dense_orbit_of_dense_unique_fiber {H X Y : Type*} [AddMonoid H] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [AddAction H X] [AddAction H Y]
    {π : X → Y} (hπc : Continuous π) (heq : ∀ h : H, ∀ x : X, π (h +ᵥ x) = h +ᵥ π x)
    (hdense : Dense {x : X | ∀ x' : X, π x' = π x → x' = x}) {x₀ : X}
    (horb : Dense (AddAction.orbit H (π x₀))) :
    Dense (AddAction.orbit H x₀) := by
  refine dense_iff_inter_open.mpr fun U hUo hUne ↦ ?_
  obtain ⟨u, huU, hu_inj⟩ := hdense.inter_open_nonempty U hUo hUne
  obtain ⟨hU'o, hu', hU'sub⟩ := open_compl_image_compl_of_unique_fiber hπc hUo huU hu_inj
  obtain ⟨_, hyU', h, rfl⟩ := horb.inter_open_nonempty (π '' Uᶜ)ᶜ hU'o ⟨π u, hu'⟩
  refine ⟨h +ᵥ x₀, hU'sub ?_, AddAction.mem_orbit x₀ h⟩
  simpa only [Set.mem_preimage, heq] using hyU'

/-- Every preimage of a dense-orbit point along an almost one-to-one factor map $\pi : X \to Y$
(with $X$ compact and $Y$ Hausdorff) has a dense orbit in $X$. -/
theorem IsAlmostOneToOne.dense_orbit {H X Y : Type*} [AddMonoid H] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [AddAction H X] [AddAction H Y]
    {π : X → Y} (ha : IsAlmostOneToOne π) (hπ : IsFactorMap H π) {x₀ : X}
    (horb : Dense (AddAction.orbit H (π x₀))) :
    Dense (AddAction.orbit H x₀) :=
  dense_orbit_of_dense_unique_fiber hπ.continuous hπ.equivariant ha.dense_unique_fiber horb

/-- Existence of a dense $H$-orbit lifts from a Hausdorff target $Y$ to a compact source $X$ across
any almost one-to-one factor map $\pi : X \to Y$. -/
theorem IsAlmostOneToOne.exists_dense_orbit {H X Y : Type*} [AddMonoid H] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [AddAction H X] [AddAction H Y]
    {π : X → Y} (ha : IsAlmostOneToOne π) (hπ : IsFactorMap H π)
    (hy : ∃ y₀ : Y, Dense (AddAction.orbit H y₀)) :
    ∃ x₀ : X, Dense (AddAction.orbit H x₀) := by
  rcases hy with ⟨y₀, hy₀⟩
  obtain ⟨x₀, rfl⟩ := hπ.surjective y₀
  exact ⟨x₀, ha.dense_orbit hπ hy₀⟩

/-- **Birkhoff Transitivity Theorem** for pointwise continuous additive monoid actions on
second-countable Baire spaces: if the action of $H$ on $X$ is topologically transitive, then the
set of points with dense $H$-orbit is a dense $G_\delta$ subset of $X$. -/
theorem isGδ_and_dense_setOf_dense_orbit (H X : Type*) [AddMonoid H] [TopologicalSpace X]
    [SecondCountableTopology X] [BaireSpace X] [AddAction H X] [ContinuousConstVAdd H X]
    [AddAction.IsTopologicallyTransitive H X] :
    IsGδ {x : X | Dense (AddAction.orbit H x)} ∧
      Dense {x : X | Dense (AddAction.orbit H x)} := by
  let B' : Set (Set X) := {U ∈ countableBasis X | U.Nonempty}
  have hB'_cnt : B'.Countable := (countable_countableBasis X).mono fun _ h ↦ h.1
  have hopen : ∀ U ∈ B', IsOpen (⋃ h : H, (h +ᵥ ·) ⁻¹' U) := fun U hU ↦
    isOpen_iUnion fun h ↦ (isOpen_of_mem_countableBasis hU.1).preimage (continuous_const_vadd h)
  have hdense : ∀ U ∈ B', Dense (⋃ h : H, (h +ᵥ ·) ⁻¹' U) := fun U hU ↦
    (isOpen_of_mem_countableBasis hU.1).dense_iUnion_preimage_vadd H hU.2
  have heq_set :
      {x : X | Dense (AddAction.orbit H x)} = ⋂ U ∈ B', ⋃ h : H, (h +ᵥ ·) ⁻¹' U := by
    ext x
    rw [Set.mem_ofPred, (isBasis_countableBasis X).dense_iff, Set.mem_iInter₂]
    refine ⟨fun hx U hUB ↦ ?_, fun hx U hUB hUne ↦ ?_⟩
    · obtain ⟨_, ⟨hU, h, rfl⟩⟩ := hx U hUB.1 hUB.2
      exact Set.mem_iUnion.mpr ⟨h, hU⟩
    · obtain ⟨h, hhU⟩ := Set.mem_iUnion.mp (hx U ⟨hUB, hUne⟩)
      exact ⟨h +ᵥ x, hhU, AddAction.mem_orbit x h⟩
  rw [heq_set]
  exact ⟨IsGδ.biInter_of_isOpen hB'_cnt hopen, dense_biInter_of_isOpen hopen hB'_cnt hdense⟩

/-- On any nonempty second-countable Baire space $X$, every pointwise continuous topologically
transitive additive monoid action admits a point with dense orbit. -/
theorem exists_dense_orbit_of_isTopologicallyTransitive (H X : Type*) [AddMonoid H]
    [TopologicalSpace X] [SecondCountableTopology X] [BaireSpace X] [Nonempty X] [AddAction H X]
    [ContinuousConstVAdd H X] [AddAction.IsTopologicallyTransitive H X] :
    ∃ x₀ : X, Dense (AddAction.orbit H x₀) :=
  (isGδ_and_dense_setOf_dense_orbit H X).2.nonempty

/-- On a nonempty second-countable compact Hausdorff $H$-space $X$, topological transitivity of a
Hausdorff factor $Y$ along an almost one-to-one factor map $\pi : X \to Y$ yields a point in $X$
with dense $H$-orbit. -/
theorem IsAlmostOneToOne.exists_dense_orbit_of_isTopologicallyTransitive {H X Y : Type*}
    [AddMonoid H] [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [T2Space X]
    [Nonempty X] [TopologicalSpace Y] [T2Space Y] [AddAction H X] [ContinuousConstVAdd H X]
    [AddAction H Y] [AddAction.IsTopologicallyTransitive H Y] {π : X → Y}
    (ha : IsAlmostOneToOne π) (hπ : IsFactorMap H π) :
    ∃ x₀ : X, Dense (AddAction.orbit H x₀) := by
  have htrX : AddAction.IsTopologicallyTransitive H X := ha.isTopologicallyTransitive hπ
  exact AddAction.exists_dense_orbit_of_isTopologicallyTransitive H X

/-- Coordinatewise $\mathbb{Z}$-action on an indexed power $\iota \to X$ generated by a tuple
$g : \iota \to G$ via $(n +_v x)_i \coloneqq (n \cdot g_i) +_v x_i$. -/
@[instance_reducible]
def piZSMulAddAction {G X ι : Type*} [AddGroup G] [AddAction G X] (g : ι → G) :
    AddAction ℤ (ι → X) where
  vadd n x i := (n • g i) +ᵥ x i
  zero_vadd x := funext fun i ↦ by
    change ((0 : ℤ) • g i) +ᵥ x i = x i
    simp
  add_vadd m n x := funext fun i ↦ by
    change ((m + n) • g i) +ᵥ x i = (m • g i) +ᵥ ((n • g i) +ᵥ x i)
    rw [add_zsmul, add_vadd]

/-- Definitional unfolding of the translation law of `AddAction.piZSMulAddAction`. -/
lemma piZSMulAddAction_def {G X ι : Type*} [AddGroup G] [AddAction G X] (g : ι → G) (n : ℤ)
    (x : ι → X) :
    (piZSMulAddAction g).vadd n x = fun i ↦ (n • g i) +ᵥ x i :=
  rfl

/-- Coordinatewise evaluation of `AddAction.piZSMulAddAction`. -/
lemma piZSMulAddAction_vadd_apply {G X ι : Type*} [AddGroup G] [AddAction G X] (g : ι → G)
    (n : ℤ) (x : ι → X) (i : ι) :
    @VAdd.vadd ℤ (ι → X) (piZSMulAddAction g).toVAdd n x i = (n • g i) +ᵥ x i :=
  rfl

/-- Pointwise continuity of `AddAction.piZSMulAddAction` inherited from `[ContinuousConstVAdd G X]`.
-/
theorem continuousConstVAdd_piZSMulAddAction {G X ι : Type*} [AddGroup G] [TopologicalSpace X]
    [AddAction G X] [ContinuousConstVAdd G X] (g : ι → G) :
    @ContinuousConstVAdd ℤ (ι → X) _ (piZSMulAddAction g).toVAdd :=
  @ContinuousConstVAdd.mk ℤ (ι → X) _ (piZSMulAddAction g).toVAdd fun n ↦
    continuous_pi fun i ↦ (continuous_const_vadd (n • g i)).comp (continuous_apply i)

/-- Coordinatewise application of a $G$-factor map $\pi : X \to Y$ is a $\mathbb{Z}$-factor map
between $(\iota \to X, \mathrm{piZSMulAddAction}\,g)$ and
$(\iota \to Y, \mathrm{piZSMulAddAction}\,g)$. -/
theorem IsFactorMap.pi_zsmul {G X Y ι : Type*} [AddGroup G] [TopologicalSpace X]
    [TopologicalSpace Y] [AddAction G X] [AddAction G Y] {π : X → Y} (hπ : IsFactorMap G π)
    (g : ι → G) :
    @IsFactorMap ℤ (ι → X) (ι → Y) _ _ (piZSMulAddAction g).toVAdd (piZSMulAddAction g).toVAdd
      (fun x i ↦ π (x i)) := by
  refine ⟨continuous_pi fun i ↦ hπ.continuous.comp (continuous_apply i), fun y ↦ ?_,
    fun n x ↦ funext fun i ↦ hπ.equivariant (n • g i) (x i)⟩
  choose f hf using fun i ↦ hπ.surjective (y i)
  exact ⟨f, funext hf⟩

/-- **Product topological transitivity lifting**: for an almost one-to-one $G$-factor map
$\pi : X \to Y$ from a compact space $X$ onto a Hausdorff space $Y$ and any countable index type
$\iota$ (in particular $\iota = \mathrm{Fin}\,d$), topological transitivity of the coordinatewise
$\mathbb{Z}$-action $(n +_v y)_i = (n \cdot g_i) +_v y_i$ on $\iota \to Y$ lifts to
$\iota \to X$. -/
theorem IsAlmostOneToOne.isTopologicallyTransitive_pi {G X Y ι : Type*} [AddGroup G]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [Countable ι]
    [AddAction G X] [AddAction G Y] {π : X → Y} (ha : IsAlmostOneToOne π) (hπ : IsFactorMap G π)
    (g : ι → G)
    (htr : @AddAction.IsTopologicallyTransitive ℤ (ι → Y) _ _ (piZSMulAddAction g)) :
    @AddAction.IsTopologicallyTransitive ℤ (ι → X) _ _ (piZSMulAddAction g) :=
  @IsAlmostOneToOne.isTopologicallyTransitive ℤ (ι → X) (ι → Y) _ _ _ _ _
    (piZSMulAddAction g) (piZSMulAddAction g) htr _ ha.pi (hπ.pi_zsmul g)

/-- **Product dense-orbit lifting**: under the hypotheses of
`AddAction.IsAlmostOneToOne.isTopologicallyTransitive_pi`, if $X$ is nonempty, second-countable, and
Hausdorff, then topological transitivity of `AddAction.piZSMulAddAction` $g$ on $\iota \to Y$ yields
a point $x_0 : \iota \to X$ with dense $\mathbb{Z}$-orbit in $\iota \to X$. -/
theorem IsAlmostOneToOne.exists_dense_orbit_pi {G X Y ι : Type*} [AddGroup G]
    [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [T2Space X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] [Countable ι] [AddAction G X] [ContinuousConstVAdd G X]
    [AddAction G Y] {π : X → Y} (ha : IsAlmostOneToOne π) (hπ : IsFactorMap G π) (g : ι → G)
    (htr : @AddAction.IsTopologicallyTransitive ℤ (ι → Y) _ _ (piZSMulAddAction g)) :
    ∃ x₀ : ι → X,
      Dense (@AddAction.orbit ℤ (ι → X) (piZSMulAddAction g).toVAdd x₀) :=
  @AddAction.exists_dense_orbit_of_isTopologicallyTransitive ℤ (ι → X) _ _ _ _ _
    (piZSMulAddAction g) (continuousConstVAdd_piZSMulAddAction g)
    (ha.isTopologicallyTransitive_pi hπ g htr)

end TransitivityLifting

/-! ### Section 4: The O-Diagram Theorem (Auslander–Glasner Shadow Diagram) -/

section ODiagram

section ODiagramFiber

variable {G X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]

private def oDiagramFiber [VAdd G X] [VAdd G Y] {π : X → Y} (hπ : IsFactorMap G π) (y : Y) :
    NonemptyCompacts X :=
  ⟨⟨π ⁻¹' {y}, (isClosed_singleton.preimage hπ.continuous).isCompact⟩,
    let ⟨x, hx⟩ := hπ.surjective y; ⟨x, hx⟩⟩

private lemma mem_oDiagramFiber_iff [VAdd G X] [VAdd G Y] {π : X → Y} (hπ : IsFactorMap G π)
    {y : Y} {x : X} :
    x ∈ oDiagramFiber hπ y ↔ π x = y := Iff.rfl

private lemma isOpen_setOf_oDiagramFiber_subset [VAdd G X] [VAdd G Y] {π : X → Y}
    (hπ : IsFactorMap G π) {W : Set X} (hWo : IsOpen W) :
    IsOpen {z : Y | (oDiagramFiber hπ z : Set X) ⊆ W} := by
  have heq : {z : Y | (oDiagramFiber hπ z : Set X) ⊆ W} = (π '' Wᶜ)ᶜ := by
    ext z
    simp only [Set.mem_ofPred, Set.subset_def, SetLike.mem_coe, mem_oDiagramFiber_iff,
      Set.mem_compl_iff, Set.mem_image]
    refine ⟨fun hz ⟨x, hxWc, hxz⟩ ↦ hxWc (hz x hxz), fun hz x hxz ↦ ?_⟩
    by_contra hxW
    exact hz ⟨x, hxW, hxz⟩
  rw [heq]
  exact (hWo.isClosed_compl.isCompact.image hπ.continuous).isClosed.isOpen_compl

private lemma oDiagramFiber_vadd [AddGroup G] [AddAction G X] [ContinuousConstVAdd G X]
    [AddAction G Y] {π : X → Y} (hπ : IsFactorMap G π) (g : G) (y : Y) :
    oDiagramFiber hπ (g +ᵥ y) =
      (oDiagramFiber hπ y).map (g +ᵥ ·) (continuous_const_vadd g) := by
  ext x
  simp only [NonemptyCompacts.coe_map, Set.mem_image]
  change π x = g +ᵥ y ↔ ∃ z, π z = y ∧ g +ᵥ z = x
  refine ⟨fun hx ↦ ⟨(-g) +ᵥ x, ?_, vadd_neg_vadd g x⟩, ?_⟩
  · rw [hπ.equivariant (-g) x, hx, neg_vadd_vadd]
  · rintro ⟨z, rfl, rfl⟩
    exact hπ.equivariant g z

end ODiagramFiber

section ODiagramFort

variable {G : Type*} {X Y : Type u} [MetricSpace X] [CompactSpace X] [MetricSpace Y]

section VAddOnly

variable [VAdd G X] [VAdd G Y] {π : X → Y}

private def oDiagramOscOpen (hπ : IsFactorMap G π) (ε : ℝ) : Set Y :=
  {y : Y | ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
    ∀ y₁ ∈ U, ∀ y₂ ∈ U, dist (oDiagramFiber hπ y₁) (oDiagramFiber hπ y₂) < ε}

private lemma isOpen_oDiagramOscOpen (hπ : IsFactorMap G π) (ε : ℝ) :
    IsOpen (oDiagramOscOpen hπ ε) :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨U, hUo, hyU, hU⟩ ↦
    ⟨U, fun _ hzU ↦ ⟨U, hUo, hzU, hU⟩, hUo, hyU⟩

/-- **Fort's Theorem** for upper semicontinuous compact-fiber maps: for every $\varepsilon > 0$,
the open set of points around which `oDiagramFiber hπ` has oscillation strictly less than
$\varepsilon$ in Hausdorff distance is dense in $Y$. -/
private lemma dense_oDiagramOscOpen (hπ : IsFactorMap G π) {ε : ℝ} (hε : 0 < ε) :
    Dense (oDiagramOscOpen hπ ε) := by
  classical
  refine dense_iff_inter_open.mpr fun V hVo hVne ↦ ?_
  have hr : 0 < ε / 4 := by positivity
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover (fun c : X ↦ Metric.ball c (ε / 4))
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  let P : ℕ → Prop := fun k ↦ ∃ y ∈ V, ∃ S ⊆ F, S.card = k ∧
    (oDiagramFiber hπ y : Set X) ⊆ ⋃ c ∈ S, Metric.ball c (ε / 4)
  have hP : ∃ k, P k := by
    rcases hVne with ⟨y_init, hy_init⟩
    exact ⟨F.card, y_init, hy_init, F, Finset.Subset.refl F, rfl, (Set.subset_univ _).trans hFcov⟩
  obtain ⟨y₀, hy₀V, S₀, hS₀F, hS₀card, hcov₀⟩ := Nat.find_spec hP
  let W₀ : Set X := ⋃ c ∈ S₀, Metric.ball c (ε / 4)
  have hW₀o : IsOpen W₀ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  let U : Set Y := V ∩ {z : Y | (oDiagramFiber hπ z : Set X) ⊆ W₀}
  have hUo : IsOpen U := hVo.inter (isOpen_setOf_oDiagramFiber_subset hπ hW₀o)
  have hy₀U : y₀ ∈ U := ⟨hy₀V, hcov₀⟩
  have hmeet : ∀ y ∈ U, ∀ c ∈ S₀,
      ((oDiagramFiber hπ y : Set X) ∩ Metric.ball c (ε / 4)).Nonempty := by
    intro y hyU c₀ hc₀
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    let S' : Finset X := S₀.erase c₀
    have hlt : S'.card < Nat.find hP := hS₀card ▸ Finset.card_erase_lt_of_mem hc₀
    refine Nat.find_min hP hlt ⟨y, hyU.1, S', (Finset.erase_subset c₀ S₀).trans hS₀F, rfl, ?_⟩
    intro x hx
    rcases Set.mem_iUnion₂.mp (hyU.2 hx) with ⟨c, hcS₀, hxc⟩
    have hne : c ≠ c₀ := by
      rintro rfl
      have hmem : x ∈ (oDiagramFiber hπ y : Set X) ∩ Metric.ball c (ε / 4) := ⟨hx, hxc⟩
      rw [hnot] at hmem; exact hmem
    exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_erase.mpr ⟨hne, hcS₀⟩, hxc⟩
  have hbound : ∀ a ∈ U, ∀ b ∈ U, ∀ x ∈ oDiagramFiber hπ a,
      ∃ z ∈ oDiagramFiber hπ b, dist x z ≤ ε / 2 := by
    intro a haU b hbU x hx
    rcases Set.mem_iUnion₂.mp (haU.2 hx) with ⟨c, hcS₀, hxc⟩
    obtain ⟨z, hzF, hzc⟩ := hmeet b hbU c hcS₀
    rw [Metric.mem_ball] at hxc hzc
    refine ⟨z, hzF, ?_⟩
    calc dist x z ≤ dist x c + dist c z := dist_triangle x c z
      _ = dist x c + dist z c := by rw [dist_comm c z]
      _ ≤ ε / 2 := by linarith
  refine ⟨y₀, hy₀V, U, hUo, hy₀U, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hle : dist (oDiagramFiber hπ y₁) (oDiagramFiber hπ y₂) ≤ ε / 2 := by
    rw [NonemptyCompacts.dist_eq]
    exact Metric.hausdorffDist_le_of_mem_dist (by positivity)
      (hbound y₁ hy₁ y₂ hy₂) (hbound y₂ hy₂ y₁ hy₁)
  linarith

private def oDiagramContSet (hπ : IsFactorMap G π) : Set Y :=
  {y : Y | ContinuousAt (oDiagramFiber hπ) y}

private lemma isGδ_oDiagramContSet (hπ : IsFactorMap G π) : IsGδ (oDiagramContSet hπ) :=
  IsGδ.setOfPred_continuousAt (oDiagramFiber hπ)

private lemma dense_oDiagramContSet [CompactSpace Y] (hπ : IsFactorMap G π) :
    Dense (oDiagramContSet hπ) := by
  have hdense_inter : Dense (⋂ n : ℕ, oDiagramOscOpen hπ (1 / (n + 1 : ℝ))) :=
    dense_iInter_of_isOpen (fun n ↦ isOpen_oDiagramOscOpen hπ _)
      (fun n ↦ dense_oDiagramOscOpen hπ (by positivity))
  refine hdense_inter.mono fun y hy ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨U, hUo, hyU, hU⟩ := Set.mem_iInter.mp hy n
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo y hyU
  exact ⟨δ, hδ, fun {z} hdist ↦ (hU z (hball hdist) y hyU).trans hn⟩

private def oDiagramGraph (hπ : IsFactorMap G π) : Set (Y × NonemptyCompacts X) :=
  (fun y : Y ↦ (y, oDiagramFiber hπ y)) '' oDiagramContSet hπ

private def oDiagramYSet (hπ : IsFactorMap G π) : Set (Y × NonemptyCompacts X) :=
  closure (oDiagramGraph hπ)

private lemma oDiagramYSet_fiber_sub (hπ : IsFactorMap G π) {p : Y × NonemptyCompacts X}
    (hp : p ∈ oDiagramYSet hπ) {x : X} (hx : x ∈ p.2) : π x = p.1 := by
  have hS_closed : IsClosed {q : Y × NonemptyCompacts X | ∀ z ∈ q.2, π z = q.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro ⟨y₀, A₀⟩ hnot
    rw [Set.mem_compl_iff, Set.mem_ofPred] at hnot
    push Not at hnot
    rcases hnot with ⟨x₀, hx₀A, hne_π⟩
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hx₀U₁, hy₀U₂, hdisj⟩ := t2_separation hne_π
    let W : Set (Y × NonemptyCompacts X) :=
      U₂ ×ˢ {A : NonemptyCompacts X | ((A : Set X) ∩ π ⁻¹' U₁).Nonempty}
    have hWo : IsOpen W :=
      hU₂o.prod (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen (hU₁o.preimage hπ.continuous))
    refine ⟨W, ?_, hWo, hy₀U₂, x₀, hx₀A, hx₀U₁⟩
    rintro ⟨y, A⟩ ⟨hyU₂, z, hzA, hzU₁⟩ hall
    exact hdisj.le_bot ⟨hzU₁, hall z hzA ▸ hyU₂⟩
  have hsub : oDiagramGraph hπ ⊆ {q : Y × NonemptyCompacts X | ∀ z ∈ q.2, π z = q.1} := by
    rintro _ ⟨_, _, rfl⟩ _ hz; exact hz
  exact closure_minimal hsub hS_closed hp x hx

private lemma oDiagramYSet_uniq (hπ : IsFactorMap G π) {y₀ : Y} {A : NonemptyCompacts X}
    (hy₀ : y₀ ∈ oDiagramContSet hπ) (hmem : (y₀, A) ∈ oDiagramYSet hπ) :
    A = oDiagramFiber hπ y₀ := by
  by_contra hne
  obtain ⟨U_A, U_F, hU_Ao, hU_Fo, hAU, hFU, hdisj⟩ := t2_separation hne
  rcases _root_.mem_nhds_iff.mp (hy₀ (hU_Fo.mem_nhds hFU)) with ⟨V, hVF, hVo, hy₀V⟩
  obtain ⟨w, ⟨hV_mem, hUA_mem⟩, _, _, heq_p⟩ :=
    mem_closure_iff.mp hmem (V ×ˢ U_A) (hVo.prod hU_Ao) ⟨hy₀V, hAU⟩
  subst heq_p
  exact hdisj.le_bot ⟨hUA_mem, hVF hV_mem⟩

private abbrev ODiagramY (hπ : IsFactorMap G π) : Type u := oDiagramYSet hπ

private instance instCompactSpaceODiagramY [CompactSpace Y] (hπ : IsFactorMap G π) :
    CompactSpace (ODiagramY hπ) :=
  isCompact_iff_compactSpace.mp (isClosed_closure (s := oDiagramGraph hπ)).isCompact

private instance instNonemptyODiagramY [CompactSpace Y] [Nonempty Y] (hπ : IsFactorMap G π) :
    Nonempty (ODiagramY hπ) :=
  let ⟨y₀, hy₀C⟩ := (dense_oDiagramContSet hπ).nonempty
  ⟨⟨(y₀, oDiagramFiber hπ y₀), subset_closure ⟨y₀, hy₀C, rfl⟩⟩⟩

private def oDiagramTau (hπ : IsFactorMap G π) (q : ODiagramY hπ) : Y := q.1.1

private lemma continuous_oDiagramTau (hπ : IsFactorMap G π) : Continuous (oDiagramTau hπ) :=
  continuous_fst.comp continuous_subtype_val

private lemma isAlmostOneToOne_oDiagramTau (hπ : IsFactorMap G π) :
    IsAlmostOneToOne (oDiagramTau hπ) := by
  refine ⟨oDiagramTau hπ ⁻¹' oDiagramContSet hπ,
    (isGδ_oDiagramContSet hπ).preimage (continuous_oDiagramTau hπ), ?_, fun q hq q' heq ↦ ?_⟩
  · refine dense_iff_inter_open.mpr fun W hWo ⟨q₀, hq₀W⟩ ↦ ?_
    rcases isOpen_induced_iff.mp hWo with ⟨W_amb, hW_ambo, rfl⟩
    obtain ⟨p, hpW, y, hyC, rfl⟩ := mem_closure_iff.mp q₀.2 W_amb hW_ambo hq₀W
    exact ⟨⟨(y, oDiagramFiber hπ y), subset_closure ⟨y, hyC, rfl⟩⟩, hpW, hyC⟩
  · have hq₁ : q.1.1 ∈ oDiagramContSet hπ := hq
    have hq'₁ : q'.1.1 ∈ oDiagramContSet hπ := by
      change oDiagramTau hπ q' ∈ oDiagramContSet hπ; rwa [heq]
    have hA₁ : q.1.2 = oDiagramFiber hπ q.1.1 := oDiagramYSet_uniq hπ hq₁ q.2
    have hA₂ : q'.1.2 = oDiagramFiber hπ q'.1.1 := oDiagramYSet_uniq hπ hq'₁ q'.2
    have h1 : q'.1.1 = q.1.1 := heq
    exact Subtype.ext (Prod.ext h1 (by rw [hA₂, h1, hA₁]))

private def oDiagramXSet (hπ : IsFactorMap G π) : Set (X × ODiagramY hπ) :=
  {p : X × ODiagramY hπ | p.1 ∈ p.2.1.2}

private lemma isClosed_oDiagramXSet (hπ : IsFactorMap G π) : IsClosed (oDiagramXSet hπ) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x₀, q₀⟩ hnot
  have hdisj_set : Disjoint ({x₀} : Set X) (q₀.1.2 : Set X) :=
    Set.disjoint_singleton_left.mpr hnot
  obtain ⟨U, V, hUo, hVo, hx₀U, hq₀V, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact isCompact_singleton q₀.1.2.isCompact hdisj_set
  have hcont_snd : Continuous (fun q : ODiagramY hπ ↦ q.1.2) :=
    continuous_snd.comp continuous_subtype_val
  let W : Set (X × ODiagramY hπ) := U ×ˢ {q : ODiagramY hπ | (q.1.2 : Set X) ⊆ V}
  have hWo : IsOpen W :=
    hUo.prod ((NonemptyCompacts.isOpen_subsets_of_isOpen hVo).preimage hcont_snd)
  refine ⟨W, ?_, hWo, hx₀U rfl, hq₀V⟩
  rintro ⟨x, q⟩ ⟨hxU, hqV⟩ hxA
  exact hUV.le_bot ⟨hxU, hqV hxA⟩

private abbrev ODiagramX (hπ : IsFactorMap G π) : Type u := oDiagramXSet hπ

private instance instCompactSpaceODiagramX [CompactSpace Y] (hπ : IsFactorMap G π) :
    CompactSpace (ODiagramX hπ) :=
  isCompact_iff_compactSpace.mp (isClosed_oDiagramXSet hπ).isCompact

private instance instNonemptyODiagramX [CompactSpace Y] [Nonempty Y] (hπ : IsFactorMap G π) :
    Nonempty (ODiagramX hπ) :=
  let ⟨q₀⟩ := instNonemptyODiagramY hπ
  let ⟨x₀, hx₀⟩ := q₀.1.2.nonempty
  ⟨⟨(x₀, q₀), hx₀⟩⟩

private def oDiagramPi' (hπ : IsFactorMap G π) (p : ODiagramX hπ) : ODiagramY hπ := p.1.2

private def oDiagramSigma (hπ : IsFactorMap G π) (p : ODiagramX hπ) : X := p.1.1

private lemma oDiagram_comm (hπ : IsFactorMap G π) (p : ODiagramX hπ) :
    π (oDiagramSigma hπ p) = oDiagramTau hπ (oDiagramPi' hπ p) :=
  oDiagramYSet_fiber_sub hπ p.1.2.2 p.2

private lemma isOpenMap_oDiagramPi' (hπ : IsFactorMap G π) : IsOpenMap (oDiagramPi' hπ) := by
  intro W hWo
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨⟨⟨x₀, q₀⟩, hx₀⟩, hp₀W, rfl⟩
  rcases isOpen_induced_iff.mp hWo with ⟨W_amb, hW_ambo, rfl⟩
  obtain ⟨U, V, hUo, hVo, hx₀U, hq₀V, hUV⟩ := isOpen_prod_iff.mp hW_ambo x₀ q₀ hp₀W
  have hcont_snd : Continuous (fun q : ODiagramY hπ ↦ q.1.2) :=
    continuous_snd.comp continuous_subtype_val
  let V' : Set (ODiagramY hπ) := V ∩ {q : ODiagramY hπ | ((q.1.2 : Set X) ∩ U).Nonempty}
  have hV'o : IsOpen V' :=
    hVo.inter ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hUo).preimage hcont_snd)
  refine ⟨V', ?_, hV'o, hq₀V, x₀, hx₀, hx₀U⟩
  rintro q ⟨hqV, x, hxA, hxU⟩
  exact ⟨⟨(x, q), hxA⟩, hUV ⟨hxU, hqV⟩, rfl⟩

private lemma isAlmostOneToOne_oDiagramSigma (hπ : IsFactorMap G π) :
    IsAlmostOneToOne (oDiagramSigma hπ) := by
  have hσ_cont : Continuous (oDiagramSigma hπ) := continuous_fst.comp continuous_subtype_val
  let Ω_X : Set (ODiagramX hπ) := (π ∘ oDiagramSigma hπ) ⁻¹' oDiagramContSet hπ
  refine ⟨Ω_X, (isGδ_oDiagramContSet hπ).preimage (hπ.continuous.comp hσ_cont), ?_,
    fun p hp p' heq ↦ ?_⟩
  · intro p
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨z, hzC, rfl⟩, hdist_Y⟩ := Metric.mem_closure_iff.mp p.1.2.2 ε hε
    rw [Prod.dist_eq, max_lt_iff] at hdist_Y
    have hdist_A : Metric.hausdorffDist (p.1.2.1.2 : Set X) (oDiagramFiber hπ z) < ε := hdist_Y.2
    have hx_mem : p.1.1 ∈ (p.1.2.1.2 : Set X) := p.2
    have hfin : Metric.hausdorffEDist (p.1.2.1.2 : Set X) (oDiagramFiber hπ z) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded p.1.2.1.2.nonempty
        (oDiagramFiber hπ z).nonempty p.1.2.1.2.isCompact.isBounded
        (oDiagramFiber hπ z).isCompact.isBounded
    obtain ⟨x', hx'F, hdist_x⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx_mem hdist_A hfin
    let q_Y : ODiagramY hπ := ⟨(z, oDiagramFiber hπ z), subset_closure ⟨z, hzC, rfl⟩⟩
    let q : ODiagramX hπ := ⟨(x', q_Y), hx'F⟩
    have hq_mem : q ∈ Ω_X := by
      change π x' ∈ oDiagramContSet hπ
      have hx'eq : π x' = z := hx'F
      exact hx'eq ▸ hzC
    refine ⟨q, hq_mem, ?_⟩
    change max (dist p.1.1 x') (max (dist p.1.2.1.1 z) (dist p.1.2.1.2 (oDiagramFiber hπ z))) < ε
    exact max_lt hdist_x (max_lt hdist_Y.1 hdist_Y.2)
  · have hτp : oDiagramTau hπ (oDiagramPi' hπ p) ∈ oDiagramContSet hπ := oDiagram_comm hπ p ▸ hp
    have hτ_eq : oDiagramTau hπ (oDiagramPi' hπ p') = oDiagramTau hπ (oDiagramPi' hπ p) := by
      rw [← oDiagram_comm hπ p', heq, oDiagram_comm hπ p]
    have hq₁ : p.1.2.1.1 ∈ oDiagramContSet hπ := hτp
    have hq'₁ : p'.1.2.1.1 ∈ oDiagramContSet hπ := by
      change oDiagramTau hπ (oDiagramPi' hπ p') ∈ oDiagramContSet hπ; rwa [hτ_eq]
    have hA₁ : p.1.2.1.2 = oDiagramFiber hπ p.1.2.1.1 := oDiagramYSet_uniq hπ hq₁ p.1.2.2
    have hA₂ : p'.1.2.1.2 = oDiagramFiber hπ p'.1.2.1.1 := oDiagramYSet_uniq hπ hq'₁ p'.1.2.2
    have h1 : p'.1.2.1.1 = p.1.2.1.1 := hτ_eq
    have hq_eq : p'.1.2 = p.1.2 := Subtype.ext (Prod.ext h1 (by rw [hA₂, h1, hA₁]))
    exact Subtype.ext (Prod.ext heq hq_eq)

end VAddOnly

section GroupAction

variable [AddGroup G] [AddAction G X] [ContinuousConstVAdd G X] [AddAction G Y]
  [ContinuousConstVAdd G Y] {π : X → Y}

private lemma vadd_mem_oDiagramContSet (hπ : IsFactorMap G π) (g : G) {y : Y}
    (hy : y ∈ oDiagramContSet hπ) : g +ᵥ y ∈ oDiagramContSet hπ := by
  have hy0 : ContinuousAt (oDiagramFiber hπ) y := hy
  change ContinuousAt (oDiagramFiber hπ) (g +ᵥ y)
  have hfun : oDiagramFiber hπ =
      (NonemptyCompacts.map (g +ᵥ ·) (continuous_const_vadd g)) ∘
        oDiagramFiber hπ ∘ ((-g) +ᵥ ·) := by
    funext z
    simp only [Function.comp_apply, ← oDiagramFiber_vadd hπ g ((-g) +ᵥ z), vadd_neg_vadd]
  rw [hfun]
  have hy' : ContinuousAt (oDiagramFiber hπ) ((-g) +ᵥ (g +ᵥ y)) := by
    simpa only [neg_vadd_vadd] using hy0
  exact (continuous_const_vadd g).nonemptyCompacts_map.continuousAt.comp
    (hy'.comp (continuous_const_vadd (-g)).continuousAt)

private lemma oDiagramYSet_vadd_mem (hπ : IsFactorMap G π) (g : G) {p : Y × NonemptyCompacts X}
    (hp : p ∈ oDiagramYSet hπ) :
    (g +ᵥ p.1, p.2.map (g +ᵥ ·) (continuous_const_vadd g)) ∈ oDiagramYSet hπ := by
  let φ : Y × NonemptyCompacts X → Y × NonemptyCompacts X :=
    Prod.map (g +ᵥ ·) (NonemptyCompacts.map (g +ᵥ ·) (continuous_const_vadd g))
  have hφ_cont : Continuous φ :=
    (continuous_const_vadd g).prodMap (continuous_const_vadd g).nonemptyCompacts_map
  have hφ_graph : φ '' oDiagramGraph hπ ⊆ oDiagramGraph hπ := by
    rintro _ ⟨_, ⟨y, hyC, rfl⟩, rfl⟩
    refine ⟨g +ᵥ y, vadd_mem_oDiagramContSet hπ g hyC, Prod.ext rfl ?_⟩
    dsimp [φ]; exact oDiagramFiber_vadd hπ g y
  exact closure_mono hφ_graph (image_closure_subset_closure_image hφ_cont ⟨p, hp, rfl⟩)

private instance instVAddODiagramY (hπ : IsFactorMap G π) : VAdd G (ODiagramY hπ) where
  vadd g q := ⟨(g +ᵥ q.1.1, q.1.2.map (g +ᵥ ·) (continuous_const_vadd g)),
    oDiagramYSet_vadd_mem hπ g q.2⟩

private instance instAddActionODiagramY (hπ : IsFactorMap G π) : AddAction G (ODiagramY hπ) where
  zero_vadd q := Subtype.ext (Prod.ext (zero_vadd G q.1.1) (by
    ext x
    change x ∈ ((0 : G) +ᵥ ·) '' (q.1.2 : Set X) ↔ x ∈ q.1.2
    simp))
  add_vadd g₁ g₂ q := Subtype.ext (Prod.ext (add_vadd g₁ g₂ q.1.1) (by
    ext x
    change x ∈ ((g₁ + g₂) +ᵥ ·) '' (q.1.2 : Set X) ↔
      x ∈ (g₁ +ᵥ ·) '' ((g₂ +ᵥ ·) '' (q.1.2 : Set X))
    simp only [Set.mem_image, add_vadd]
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨g₂ +ᵥ z, ⟨z, hz, rfl⟩, h⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨z, hz, h⟩⟩))

private instance instContinuousConstVAddODiagramY (hπ : IsFactorMap G π) :
    ContinuousConstVAdd G (ODiagramY hπ) :=
  ⟨fun g ↦ ((((continuous_const_vadd g).prodMap
    (continuous_const_vadd g).nonemptyCompacts_map).comp continuous_subtype_val)).subtype_mk _⟩

private instance instAddActionODiagramX (hπ : IsFactorMap G π) : AddAction G (ODiagramX hπ) where
  vadd g p := ⟨(g +ᵥ p.1.1, g +ᵥ p.1.2), ⟨p.1.1, p.2, rfl⟩⟩
  zero_vadd p := Subtype.ext (Prod.ext (zero_vadd G p.1.1) (zero_vadd G p.1.2))
  add_vadd g₁ g₂ p := Subtype.ext (Prod.ext (add_vadd g₁ g₂ p.1.1) (add_vadd g₁ g₂ p.1.2))

private instance instContinuousConstVAddODiagramX (hπ : IsFactorMap G π) :
    ContinuousConstVAdd G (ODiagramX hπ) :=
  ⟨fun g ↦ (((continuous_const_vadd g).prodMap (continuous_const_vadd g)).comp
    continuous_subtype_val).subtype_mk _⟩

end GroupAction

end ODiagramFort

/-- **The O-Diagram Theorem** (Auslander–Glasner shadow diagram theorem): for every factor map
$\pi : X \to Y$ between minimal continuous actions of an additive group $G$ on nonempty compact
metric spaces, there exist nonempty compact metric minimal $G$-spaces $X'$ and $Y'$ in the same
universe together with factor maps $\pi' : X' \to Y'$, $\sigma' : X' \to X$, and $\tau' : Y' \to Y$
such that $\pi \circ \sigma' = \tau' \circ \pi'$, both $\sigma'$ and $\tau'$ are almost one-to-one,
and $\pi'$ is an open map. -/
theorem exists_oDiagram {G : Type*} {X Y : Type u} [AddGroup G]
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y]
    [AddAction G X] [ContinuousConstVAdd G X] [AddAction.IsMinimal G X]
    [AddAction G Y] [ContinuousConstVAdd G Y]
    {π : X → Y} (hπ : IsFactorMap G π) :
    ∃ (X' Y' : Type u) (_ : MetricSpace X') (_ : CompactSpace X') (_ : Nonempty X')
      (_ : MetricSpace Y') (_ : CompactSpace Y') (_ : Nonempty Y')
      (_ : AddAction G X') (_ : ContinuousConstVAdd G X') (_ : AddAction.IsMinimal G X')
      (_ : AddAction G Y') (_ : ContinuousConstVAdd G Y') (_ : AddAction.IsMinimal G Y')
      (π' : X' → Y') (σ' : X' → X) (τ' : Y' → Y),
      IsFactorMap G π' ∧ IsFactorMap G σ' ∧ IsFactorMap G τ' ∧
      (∀ x', π (σ' x') = τ' (π' x')) ∧
      IsAlmostOneToOne σ' ∧ IsAlmostOneToOne τ' ∧ IsOpenMap π' := by
  have hneY : Nonempty Y := Nonempty.map π ‹Nonempty X›
  have hminY : AddAction.IsMinimal G Y := hπ.isMinimal
  have ha_τ' : IsAlmostOneToOne (oDiagramTau hπ) := isAlmostOneToOne_oDiagramTau hπ
  have hminY' : AddAction.IsMinimal G (ODiagramY hπ) :=
    ha_τ'.isMinimal (continuous_oDiagramTau hπ) (fun _ _ ↦ rfl)
  have hτ'_fac : IsFactorMap G (oDiagramTau hπ) :=
    IsFactorMap.of_isMinimal (continuous_oDiagramTau hπ) (fun _ _ ↦ rfl)
  have hπ'_fac : IsFactorMap G (oDiagramPi' hπ) :=
    ⟨continuous_snd.comp continuous_subtype_val,
      fun q ↦ let ⟨x, hx⟩ := q.1.2.nonempty; ⟨⟨(x, q), hx⟩, rfl⟩, fun _ _ ↦ rfl⟩
  have ha_σ' : IsAlmostOneToOne (oDiagramSigma hπ) := isAlmostOneToOne_oDiagramSigma hπ
  have hσ'_cont : Continuous (oDiagramSigma hπ) := continuous_fst.comp continuous_subtype_val
  have hminX' : AddAction.IsMinimal G (ODiagramX hπ) :=
    ha_σ'.isMinimal hσ'_cont (fun _ _ ↦ rfl)
  have hσ'_fac : IsFactorMap G (oDiagramSigma hπ) :=
    IsFactorMap.of_isMinimal hσ'_cont (fun _ _ ↦ rfl)
  exact ⟨ODiagramX hπ, ODiagramY hπ,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hminX',
    inferInstance, inferInstance, hminY',
    oDiagramPi' hπ, oDiagramSigma hπ, oDiagramTau hπ,
    hπ'_fac, hσ'_fac, hτ'_fac, oDiagram_comm hπ, ha_σ', ha_τ', isOpenMap_oDiagramPi' hπ⟩

end ODiagram

/-! ### Section 5: Concrete `[Nontrivial]` Separation Witnesses -/

section ConcreteWitnesses

/-- Discrete $\{0, 1\}$-valued metric structure on $\mathrm{ZMod}\,k$, compatible by definition
with `ZMod.instTopologicalSpace`. -/
@[instance_reducible]
def zmodMetricSpace (k : ℕ) : MetricSpace (ZMod k) :=
  MetricSpace.ofDistTopology (fun x y : ZMod k ↦ if x = y then 0 else 1)
    (fun _ ↦ by simp)
    (fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm])
    (fun x y z ↦ by
      by_cases hxz : x = z
      · subst hxz
        refine le_trans (by simp) (add_nonneg ?_ ?_) <;> split_ifs <;> norm_num
      · by_cases hxy : x = y
        · subst hxy
          simp [hxz]
        · by_cases hyz : y = z <;> simp [hxz, hxy, hyz])
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      split_ifs at hy with hxy
      · exact hxy ▸ hx
      · exact absurd hy (lt_irrefl 1)⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun x y h ↦ by
      split_ifs at h with hxy
      · exact hxy
      · exact absurd h one_ne_zero)

/-- The canonical mod-$2$ reduction map $\mathrm{ZMod}\,4 \to \mathrm{ZMod}\,2$. -/
def zmodFourToTwo (x : ZMod 4) : ZMod 2 :=
  (x.val : ZMod 2)

/-- Definitional unfolding of `AddAction.zmodFourToTwo`. -/
lemma zmodFourToTwo_def (x : ZMod 4) : zmodFourToTwo x = (x.val : ZMod 2) :=
  rfl

/-- Evaluation of `AddAction.zmodFourToTwo` via `ZMod.val`. -/
@[simp, grind =]
lemma zmodFourToTwo_apply (x : ZMod 4) : zmodFourToTwo x = (x.val : ZMod 2) :=
  rfl

/-- On nontrivial `ZMod 2` under the minimal $\mathbb{Z}$-shift action, the identity map is a
$\mathbb{Z}$-factor map. -/
theorem isFactorMap_int_id_zmod_two :
    @IsFactorMap ℤ (ZMod 2) (ZMod 2) _ _
      (zmodShiftAddAction 2).toVAdd (zmodShiftAddAction 2).toVAdd _root_.id :=
  @IsFactorMap.id ℤ (ZMod 2) _ (zmodShiftAddAction 2).toVAdd

/-- On `ZMod 2`, the identity map is almost one-to-one. -/
theorem isAlmostOneToOne_id_zmod_two : IsAlmostOneToOne (_root_.id : ZMod 2 → ZMod 2) :=
  IsAlmostOneToOne.id

/-- On `ZMod 2` with `AddAction.zmodMetricSpace 2` and `AddAction.zmodShiftAddAction 2`, the
identity map is a proximal extension. -/
theorem isProximalExtension_int_id_zmod_two :
    @IsProximalExtension ℤ (ZMod 2) (ZMod 2)
      (zmodMetricSpace 2).toUniformSpace (zmodShiftAddAction 2).toVAdd _root_.id :=
  @IsProximalExtension.id ℤ (ZMod 2) _ (zmodMetricSpace 2).toUniformSpace
    (zmodShiftAddAction 2).toVAdd

/-- The mod-$2$ projection `AddAction.zmodFourToTwo` $: \mathrm{ZMod}\,4 \to \mathrm{ZMod}\,2$ is a
$\mathbb{Z}$-factor map between minimal $\mathbb{Z}$-shift actions. -/
theorem isFactorMap_int_zmodFourToTwo :
    @IsFactorMap ℤ (ZMod 4) (ZMod 2) _ _
      (zmodShiftAddAction 4).toVAdd (zmodShiftAddAction 2).toVAdd zmodFourToTwo := by
  let φ : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have hφ : ∀ z : ZMod 4, zmodFourToTwo z = φ z := by decide
  refine ⟨continuous_of_discreteTopology, fun y ↦ ⟨(y.val : ZMod 4), by revert y; decide⟩,
    fun n x ↦ ?_⟩
  change zmodFourToTwo ((n : ZMod 4) + x) = (n : ZMod 2) + zmodFourToTwo x
  rw [hφ, map_add, map_intCast, ← hφ]

/-- The $2$-to-$1$ factor map `AddAction.zmodFourToTwo` $: \mathrm{ZMod}\,4 \to \mathrm{ZMod}\,2$
is not almost one-to-one because every fiber has cardinality $2$. -/
theorem not_isAlmostOneToOne_zmodFourToTwo : ¬ IsAlmostOneToOne zmodFourToTwo := by
  rintro ⟨Ω, _, hΩd, hΩinj⟩
  obtain ⟨x, hxΩ⟩ := hΩd.nonempty
  have heq : ∀ z : ZMod 4, zmodFourToTwo (z + 2) = zmodFourToTwo z := by decide
  have hne : ∀ z : ZMod 4, z + 2 ≠ z := by decide
  exact hne x (hΩinj x hxΩ (x + 2) (heq x))

/-- The $2$-to-$1$ isometric factor map `AddAction.zmodFourToTwo`
$: \mathrm{ZMod}\,4 \to \mathrm{ZMod}\,2$ is not a proximal extension. -/
theorem not_isProximalExtension_int_zmodFourToTwo :
    ¬ @IsProximalExtension ℤ (ZMod 4) (ZMod 2)
      (zmodMetricSpace 4).toUniformSpace (zmodShiftAddAction 4).toVAdd zmodFourToTwo := by
  let instM4 : MetricSpace (ZMod 4) := zmodMetricSpace 4
  let inst4 : AddAction ℤ (ZMod 4) := zmodShiftAddAction 4
  intro hprox
  have h02 : zmodFourToTwo 0 = zmodFourToTwo 2 := by decide
  have hp : AddAction.Proximal ℤ (0 : ZMod 4) (2 : ZMod 4) := hprox h02
  obtain ⟨n, hlt⟩ := (AddAction.proximal_iff_forall_pos_exists_dist_lt.mp hp) 1 zero_lt_one
  have hne_pt : n +ᵥ (0 : ZMod 4) ≠ n +ᵥ (2 : ZMod 4) := by
    intro heq
    have hadd : (n : ZMod 4) + 0 = (n : ZMod 4) + 2 := heq
    have h0eq2 : (0 : ZMod 4) = 2 := add_left_cancel hadd
    revert h0eq2
    decide
  change (if n +ᵥ (0 : ZMod 4) = n +ᵥ (2 : ZMod 4) then (0 : ℝ) else 1) < 1 at hlt
  split_ifs at hlt with heq
  · exact hne_pt heq
  · exact lt_irrefl 1 hlt

private lemma continuousConstVAdd_zmodShift' (k : ℕ) :
    @ContinuousConstVAdd ℤ (ZMod k) _ (zmodShiftAddAction k).toVAdd :=
  @ContinuousConstVAdd.mk ℤ (ZMod k) _ (zmodShiftAddAction k).toVAdd fun _ ↦
    continuous_of_discreteTopology

/-- Positive `[Nontrivial]` non-vacuity witness simultaneously satisfying `AddAction.IsFactorMap`,
`AddAction.IsAlmostOneToOne`, and `AddAction.IsProximalExtension` on minimal compact metric
`ZMod 2`. -/
theorem exists_nontrivial_isFactorMap_and_isAlmostOneToOne_and_isProximalExtension :
    ∃ (G X Y : Type) (_ : Nontrivial X) (_ : Nontrivial Y) (_ : AddGroup G)
      (_ : MetricSpace X) (_ : CompactSpace X) (_ : MetricSpace Y) (_ : CompactSpace Y)
      (_ : AddAction G X) (_ : ContinuousConstVAdd G X) (_ : AddAction.IsMinimal G X)
      (_ : AddAction G Y) (_ : ContinuousConstVAdd G Y) (_ : AddAction.IsMinimal G Y)
      (π : X → Y),
      IsFactorMap G π ∧ IsAlmostOneToOne π ∧ IsProximalExtension G π :=
  ⟨ℤ, ZMod 2, ZMod 2, inferInstance, inferInstance, inferInstance,
    zmodMetricSpace 2, inferInstance, zmodMetricSpace 2, inferInstance,
    zmodShiftAddAction 2, continuousConstVAdd_zmodShift' 2, isMinimal_int_zmod 2,
    zmodShiftAddAction 2, continuousConstVAdd_zmodShift' 2, isMinimal_int_zmod 2,
    _root_.id, isFactorMap_int_id_zmod_two, isAlmostOneToOne_id_zmod_two,
    isProximalExtension_int_id_zmod_two⟩

/-- Negative `[Nontrivial]` separation witness (`ZMod 4 → ZMod 2`): a minimal compact metric factor
map that is neither `AddAction.IsAlmostOneToOne` nor `AddAction.IsProximalExtension`. -/
theorem exists_nontrivial_isFactorMap_and_not_isAlmostOneToOne_and_not_isProximalExtension :
    ∃ (G X Y : Type) (_ : Nontrivial X) (_ : Nontrivial Y) (_ : AddGroup G)
      (_ : MetricSpace X) (_ : CompactSpace X) (_ : MetricSpace Y) (_ : CompactSpace Y)
      (_ : AddAction G X) (_ : ContinuousConstVAdd G X) (_ : AddAction.IsMinimal G X)
      (_ : AddAction G Y) (_ : ContinuousConstVAdd G Y) (_ : AddAction.IsMinimal G Y)
      (π : X → Y),
      IsFactorMap G π ∧ ¬ IsAlmostOneToOne π ∧ ¬ IsProximalExtension G π := by
  have hfact4 : Fact (1 < 4) := ⟨by decide⟩
  exact ⟨ℤ, ZMod 4, ZMod 2, inferInstance, inferInstance, inferInstance,
    zmodMetricSpace 4, inferInstance, zmodMetricSpace 2, inferInstance,
    zmodShiftAddAction 4, continuousConstVAdd_zmodShift' 4, isMinimal_int_zmod 4,
    zmodShiftAddAction 2, continuousConstVAdd_zmodShift' 2, isMinimal_int_zmod 2,
    zmodFourToTwo, isFactorMap_int_zmodFourToTwo, not_isAlmostOneToOne_zmodFourToTwo,
    not_isProximalExtension_int_zmodFourToTwo⟩

/-- Concrete `[Nontrivial]` non-vacuity witness for `AddAction.exists_oDiagram` resolving the
non-almost-one-to-one factor map `AddAction.zmodFourToTwo` $: \mathrm{ZMod}\,4 \to \mathrm{ZMod}\,2$
into nontrivial minimal extensions $X'$ and $Y'$. -/
theorem exists_nontrivial_oDiagram :
    ∃ (X' Y' : Type) (_ : Nontrivial X') (_ : Nontrivial Y')
      (mX' : MetricSpace X') (_ : CompactSpace X')
      (mY' : MetricSpace Y') (_ : CompactSpace Y')
      (aX' : AddAction ℤ X') (_ : ContinuousConstVAdd ℤ X') (_ : AddAction.IsMinimal ℤ X')
      (aY' : AddAction ℤ Y') (_ : ContinuousConstVAdd ℤ Y') (_ : AddAction.IsMinimal ℤ Y')
      (π' : X' → Y') (σ' : X' → ZMod 4) (τ' : Y' → ZMod 2),
      @IsFactorMap ℤ X' Y' mX'.toUniformSpace.toTopologicalSpace
        mY'.toUniformSpace.toTopologicalSpace aX'.toVAdd aY'.toVAdd π' ∧
      @IsFactorMap ℤ X' (ZMod 4) mX'.toUniformSpace.toTopologicalSpace _
        aX'.toVAdd (zmodShiftAddAction 4).toVAdd σ' ∧
      @IsFactorMap ℤ Y' (ZMod 2) mY'.toUniformSpace.toTopologicalSpace _
        aY'.toVAdd (zmodShiftAddAction 2).toVAdd τ' ∧
      (∀ x', zmodFourToTwo (σ' x') = τ' (π' x')) ∧
      IsAlmostOneToOne σ' ∧ IsAlmostOneToOne τ' ∧ IsOpenMap π' := by
  have hfact4 : Fact (1 < 4) := ⟨by decide⟩
  obtain ⟨X', Y', mX', cX', _, mY', cY', _, aX', ccX', minX', aY', ccY', minY',
    π', σ', τ', hπ', hσ', hτ', hcomm, haσ', haτ', hopen⟩ :=
    @exists_oDiagram ℤ (ZMod 4) (ZMod 2) _ (zmodMetricSpace 4) inferInstance inferInstance
      (zmodMetricSpace 2) inferInstance (zmodShiftAddAction 4) (continuousConstVAdd_zmodShift' 4)
      (isMinimal_int_zmod 4) (zmodShiftAddAction 2) (continuousConstVAdd_zmodShift' 2)
      zmodFourToTwo isFactorMap_int_zmodFourToTwo
  have hntX' : Nontrivial X' := hσ'.2.1.nontrivial
  have hntY' : Nontrivial Y' := hτ'.2.1.nontrivial
  exact ⟨X', Y', hntX', hntY', mX', cX', mY', cY', aX', ccX', minX', aY', ccY', minY',
    π', σ', τ', hπ', hσ', hτ', hcomm, haσ', haτ', hopen⟩

end ConcreteWitnesses

end AddAction
