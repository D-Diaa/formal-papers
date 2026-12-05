module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import PaperLib.Geometry.Complex.RiemannDomain

import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Kugelsatz
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Envelopes of Holomorphy over Riemann Domains

Foundations of morphisms over `E`, holomorphic extensions, envelopes of holomorphy over
unbranched Riemann domains (`Complex.IsRiemannDomain`), univalent envelopes of holomorphy, their
domain-of-holomorphy characterization, intersection and holomorphic real-part sublevel permanence,
and the hollow-polydisc univalent envelope witness.

## Main declarations

* `Complex.IsRiemannDomainMorphism`, `Complex.IsHolomorphicExtension`,
  `Complex.IsEnvelopeOfHolomorphy`, `Complex.IsUnivalentEnvelopeOfHolomorphy` (`_def`, `_iff`
  equivalences, projections, `id`, `comp`): morphisms over `E`, holomorphic extensions, universal
  envelopes of holomorphy over connected Hausdorff complex manifolds in the same universe as `E`,
  and univalent envelopes of holomorphy.
* `Complex.IsRiemannDomain.eqOn_of_eventuallyEq_nhds`,
  `Complex.IsHolomorphicExtension.eq_of_comp_eq`,
  `Complex.IsHolomorphicExtension.existsUnique_extension`: identity principle on preconnected open
  subsets of unbranched Riemann domains and uniqueness of holomorphic extensions.
* `Complex.IsEnvelopeOfHolomorphy.existsUnique_biholomorphism`,
  `Complex.IsUnivalentEnvelopeOfHolomorphy.eq_of_isUnivalentEnvelopeOfHolomorphy`: uniqueness of
  envelopes of holomorphy up to unique biholomorphism over `E` and exact equality of univalent
  envelopes.
* `Complex.IsUnivalentEnvelopeOfHolomorphy.range_subset_of_isHolomorphicExtension`,
  `Complex.IsUnivalentEnvelopeOfHolomorphy.injective_and_range_eq_of_isEnvelopeOfHolomorphy`,
  `Complex.isUnivalentEnvelopeOfHolomorphy_iff`: range control, forced univalence of arbitrary
  envelopes when a univalent envelope exists, and the full domain-of-holomorphy characterization of
  univalent envelopes (using two-chart Riemann-domain gluing in the converse direction).
* `Complex.isDomainOfHolomorphy_inter`, `Complex.isDomainOfHolomorphy_re_lt`,
  `Complex.isDomainOfHolomorphy_lt_re`, `Complex.isPseudoconvex_re_lt`,
  `Complex.isPseudoconvex_lt_re`: finite intersections of domains of holomorphy and
  domain-of-holomorphy / pseudoconvexity theorems for strict sublevel and superlevel domains of
  `Re ∘ Φ` for entire `Φ : E → ℂ`.
* `Complex.isUnivalentEnvelopeOfHolomorphy_hollow_polydisc`,
  `Complex.not_isUnivalentEnvelopeOfHolomorphy_hollow_polydisc_self`: hollow-polydisc univalent
  envelope witness for `2 ≤ n` and `0 < r < R`.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff Manifold

namespace Complex

universe u

/-! ### 1. Morphisms, holomorphic extensions, and envelopes of holomorphy -/

section MorphismDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X₁ : Type*} [TopologicalSpace X₁] [ChartedSpace E X₁]
  {X₂ : Type*} [TopologicalSpace X₂] [ChartedSpace E X₂]

/-- A **morphism over `E`** between complex manifolds `X₁` and `X₂` modelled on `E` with
projections `p₁ : X₁ → E` and `p₂ : X₂ → E` is a holomorphic map `Φ : X₁ → X₂` satisfying
`p₂ (Φ x) = p₁ x` for all `x : X₁`. -/
@[expose]
def IsRiemannDomainMorphism (p₁ : X₁ → E) (p₂ : X₂ → E) (Φ : X₁ → X₂) : Prop :=
  MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) Φ ∧ ∀ x : X₁, p₂ (Φ x) = p₁ x

/-- Explicit unfolding of `Complex.IsRiemannDomainMorphism`. -/
theorem isRiemannDomainMorphism_def (p₁ : X₁ → E) (p₂ : X₂ → E) (Φ : X₁ → X₂) :
    IsRiemannDomainMorphism p₁ p₂ Φ =
      (MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) Φ ∧ ∀ x : X₁, p₂ (Φ x) = p₁ x) := rfl

theorem isRiemannDomainMorphism_iff {p₁ : X₁ → E} {p₂ : X₂ → E} {Φ : X₁ → X₂} :
    IsRiemannDomainMorphism p₁ p₂ Φ ↔
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) Φ ∧ ∀ x : X₁, p₂ (Φ x) = p₁ x := Iff.rfl

/-- Every morphism over `E` is holomorphic. -/
theorem IsRiemannDomainMorphism.mdifferentiable {p₁ : X₁ → E} {p₂ : X₂ → E} {Φ : X₁ → X₂}
    (h : IsRiemannDomainMorphism p₁ p₂ Φ) : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) Φ := h.1

/-- Pointwise projection compatibility of a morphism over `E`. -/
theorem IsRiemannDomainMorphism.proj_apply {p₁ : X₁ → E} {p₂ : X₂ → E} {Φ : X₁ → X₂}
    (h : IsRiemannDomainMorphism p₁ p₂ Φ) (x : X₁) : p₂ (Φ x) = p₁ x := h.2 x

/-- Functional projection compatibility `p₂ ∘ Φ = p₁` of a morphism over `E`. -/
theorem IsRiemannDomainMorphism.proj_comp {p₁ : X₁ → E} {p₂ : X₂ → E} {Φ : X₁ → X₂}
    (h : IsRiemannDomainMorphism p₁ p₂ Φ) : p₂ ∘ Φ = p₁ := funext h.2

/-- The composition of morphisms over `E` is a morphism over `E`. -/
theorem IsRiemannDomainMorphism.comp {X₃ : Type*} [TopologicalSpace X₃] [ChartedSpace E X₃]
    {p₁ : X₁ → E} {p₂ : X₂ → E} {p₃ : X₃ → E} {Ψ : X₂ → X₃} {Φ : X₁ → X₂}
    (hΨ : IsRiemannDomainMorphism p₂ p₃ Ψ) (hΦ : IsRiemannDomainMorphism p₁ p₂ Φ) :
    IsRiemannDomainMorphism p₁ p₃ (Ψ ∘ Φ) :=
  ⟨hΨ.1.comp hΦ.1, fun x ↦ by rw [Function.comp_apply, hΨ.2, hΦ.2]⟩

end MorphismDefs

section ExtensionDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- The identity map is a morphism over `E`. -/
theorem IsRiemannDomainMorphism.id (p : X → E) : IsRiemannDomainMorphism p p id :=
  ⟨mdifferentiable_id, fun _ ↦ rfl⟩

/-- A map `α : G → X` from an open subset `G : TopologicalSpace.Opens E` to a complex manifold `X`
modelled on `E` with projection `p : X → E` is a **holomorphic extension of `G`** if `(X, p)` is
an unbranched Riemann domain over `Set.range p`, `α` is a morphism over `E`, and every holomorphic
function `f : G → ℂ` extends to a holomorphic function `F : X → ℂ` with `F (α z) = f z` for all
`z : G`. -/
@[expose]
def IsHolomorphicExtension (G : TopologicalSpace.Opens E) (p : X → E) (α : G → X) : Prop :=
  IsRiemannDomain p (Set.range p) ∧ IsRiemannDomainMorphism (Subtype.val : G → E) p α ∧
    ∀ f : G → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f →
      ∃ F : X → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F ∧ ∀ z : G, F (α z) = f z

/-- Explicit unfolding of `Complex.IsHolomorphicExtension`. -/
theorem isHolomorphicExtension_def (G : TopologicalSpace.Opens E) (p : X → E) (α : G → X) :
    IsHolomorphicExtension G p α =
      (IsRiemannDomain p (Set.range p) ∧ IsRiemannDomainMorphism (Subtype.val : G → E) p α ∧
        ∀ f : G → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f →
          ∃ F : X → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F ∧ ∀ z : G, F (α z) = f z) := rfl

theorem isHolomorphicExtension_iff {G : TopologicalSpace.Opens E} {p : X → E} {α : G → X} :
    IsHolomorphicExtension G p α ↔
      IsRiemannDomain p (Set.range p) ∧ IsRiemannDomainMorphism (Subtype.val : G → E) p α ∧
        ∀ f : G → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f →
          ∃ F : X → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F ∧ ∀ z : G, F (α z) = f z := Iff.rfl

/-- A holomorphic extension `(X, p, α)` makes `(X, p)` an unbranched Riemann domain over
`Set.range p`. -/
theorem IsHolomorphicExtension.isRiemannDomain {G : TopologicalSpace.Opens E} {p : X → E}
    {α : G → X} (h : IsHolomorphicExtension G p α) : IsRiemannDomain p (Set.range p) := h.1

/-- The embedding `α : G → X` of a holomorphic extension is a morphism over `E`. -/
theorem IsHolomorphicExtension.isRiemannDomainMorphism {G : TopologicalSpace.Opens E} {p : X → E}
    {α : G → X} (h : IsHolomorphicExtension G p α) :
    IsRiemannDomainMorphism (Subtype.val : G → E) p α := h.2.1

/-- Every holomorphic function on `G` extends to `X` along a holomorphic extension `(X, p, α)`. -/
theorem IsHolomorphicExtension.exists_extension {G : TopologicalSpace.Opens E} {p : X → E}
    {α : G → X} (h : IsHolomorphicExtension G p α) {f : G → ℂ}
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f) :
    ∃ F : X → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F ∧ ∀ z : G, F (α z) = f z := h.2.2 f hf

end ExtensionDefs

section EnvelopeDefs

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X₀ : Type u} [TopologicalSpace X₀] [ChartedSpace E X₀]

/-- A connected Hausdorff complex manifold `(X₀, p₀, α₀ : G → X₀)` modelled on `E` (in the same
universe `u` as `E`) is an **envelope of holomorphy of `G`** if it is a holomorphic extension of
`G` that is terminal among all connected Hausdorff holomorphic extensions `(X, p, α)` of `G` in
universe `u`. -/
@[expose]
def IsEnvelopeOfHolomorphy (G : TopologicalSpace.Opens E) (p₀ : X₀ → E) (α₀ : G → X₀) : Prop :=
  T2Space X₀ ∧ ConnectedSpace X₀ ∧ IsManifold 𝓘(ℂ, E) 1 X₀ ∧
    IsHolomorphicExtension G p₀ α₀ ∧
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
      [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X] (p : X → E) (α : G → X),
      IsHolomorphicExtension G p α →
        ∃! Φ : X → X₀, IsRiemannDomainMorphism p p₀ Φ ∧ ∀ z : G, Φ (α z) = α₀ z

/-- Explicit unfolding of `Complex.IsEnvelopeOfHolomorphy`. -/
theorem isEnvelopeOfHolomorphy_def (G : TopologicalSpace.Opens E) (p₀ : X₀ → E) (α₀ : G → X₀) :
    IsEnvelopeOfHolomorphy G p₀ α₀ =
      (T2Space X₀ ∧ ConnectedSpace X₀ ∧ IsManifold 𝓘(ℂ, E) 1 X₀ ∧
        IsHolomorphicExtension G p₀ α₀ ∧
        ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
          [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X] (p : X → E) (α : G → X),
          IsHolomorphicExtension G p α →
            ∃! Φ : X → X₀, IsRiemannDomainMorphism p p₀ Φ ∧ ∀ z : G, Φ (α z) = α₀ z) := rfl

theorem isEnvelopeOfHolomorphy_iff {G : TopologicalSpace.Opens E} {p₀ : X₀ → E} {α₀ : G → X₀} :
    IsEnvelopeOfHolomorphy G p₀ α₀ ↔
      T2Space X₀ ∧ ConnectedSpace X₀ ∧ IsManifold 𝓘(ℂ, E) 1 X₀ ∧
        IsHolomorphicExtension G p₀ α₀ ∧
        ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
          [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X] (p : X → E) (α : G → X),
          IsHolomorphicExtension G p α →
            ∃! Φ : X → X₀, IsRiemannDomainMorphism p p₀ Φ ∧ ∀ z : G, Φ (α z) = α₀ z := Iff.rfl

/-- An envelope of holomorphy is Hausdorff. -/
theorem IsEnvelopeOfHolomorphy.t2Space {G : TopologicalSpace.Opens E} {p₀ : X₀ → E} {α₀ : G → X₀}
    (h : IsEnvelopeOfHolomorphy G p₀ α₀) : T2Space X₀ := h.1

/-- An envelope of holomorphy is connected. -/
theorem IsEnvelopeOfHolomorphy.connectedSpace {G : TopologicalSpace.Opens E} {p₀ : X₀ → E}
    {α₀ : G → X₀} (h : IsEnvelopeOfHolomorphy G p₀ α₀) : ConnectedSpace X₀ := h.2.1

/-- An envelope of holomorphy is a `C¹` complex manifold modelled on `E`. -/
theorem IsEnvelopeOfHolomorphy.isManifold {G : TopologicalSpace.Opens E} {p₀ : X₀ → E}
    {α₀ : G → X₀} (h : IsEnvelopeOfHolomorphy G p₀ α₀) : IsManifold 𝓘(ℂ, E) 1 X₀ := h.2.2.1

/-- An envelope of holomorphy of `G` is a holomorphic extension of `G`. -/
theorem IsEnvelopeOfHolomorphy.isHolomorphicExtension {G : TopologicalSpace.Opens E} {p₀ : X₀ → E}
    {α₀ : G → X₀} (h : IsEnvelopeOfHolomorphy G p₀ α₀) :
    IsHolomorphicExtension G p₀ α₀ := h.2.2.2.1

/-- Universal property of an envelope of holomorphy: every connected Hausdorff holomorphic
extension `(X, p, α)` of `G` in universe `u` admits a unique morphism `Φ : X → X₀` over `E` with
`Φ (α z) = α₀ z` for all `z : G`. -/
theorem IsEnvelopeOfHolomorphy.existsUnique_morphism {G : TopologicalSpace.Opens E} {p₀ : X₀ → E}
    {α₀ : G → X₀} (h : IsEnvelopeOfHolomorphy G p₀ α₀)
    {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X] {p : X → E} {α : G → X}
    (hext : IsHolomorphicExtension G p α) :
    ∃! Φ : X → X₀, IsRiemannDomainMorphism p p₀ Φ ∧ ∀ z : G, Φ (α z) = α₀ z :=
  h.2.2.2.2 X p α hext

end EnvelopeDefs

section UnivalentEnvelopeDefs

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A subset `Ω ⊆ E` is the **univalent envelope of holomorphy** of `G ⊆ E` if `G` and `Ω` are open
in `E`, `G ⊆ Ω`, and the canonical open-submanifold inclusion `(Ω, Subtype.val, Set.inclusion)` is
an envelope of holomorphy of `G`. -/
@[expose]
def IsUnivalentEnvelopeOfHolomorphy (G Ω : Set E) : Prop :=
  ∃ (hG : IsOpen G) (hΩ : IsOpen Ω) (hsub : G ⊆ Ω),
    IsEnvelopeOfHolomorphy (⟨G, hG⟩ : TopologicalSpace.Opens E)
      (Subtype.val : (⟨Ω, hΩ⟩ : TopologicalSpace.Opens E) → E) (Set.inclusion hsub)

/-- Explicit unfolding of `Complex.IsUnivalentEnvelopeOfHolomorphy`. -/
theorem isUnivalentEnvelopeOfHolomorphy_def (G Ω : Set E) :
    IsUnivalentEnvelopeOfHolomorphy G Ω =
      (∃ (hG : IsOpen G) (hΩ : IsOpen Ω) (hsub : G ⊆ Ω),
        IsEnvelopeOfHolomorphy (⟨G, hG⟩ : TopologicalSpace.Opens E)
          (Subtype.val : (⟨Ω, hΩ⟩ : TopologicalSpace.Opens E) → E) (Set.inclusion hsub)) := rfl

theorem isUnivalentEnvelopeOfHolomorphy_iff_exists {G Ω : Set E} :
    IsUnivalentEnvelopeOfHolomorphy G Ω ↔
      ∃ (hG : IsOpen G) (hΩ : IsOpen Ω) (hsub : G ⊆ Ω),
        IsEnvelopeOfHolomorphy (⟨G, hG⟩ : TopologicalSpace.Opens E)
          (Subtype.val : (⟨Ω, hΩ⟩ : TopologicalSpace.Opens E) → E) (Set.inclusion hsub) := Iff.rfl

/-- The source domain `G` of a univalent envelope of holomorphy is open. -/
theorem IsUnivalentEnvelopeOfHolomorphy.isOpen_left {G Ω : Set E}
    (h : IsUnivalentEnvelopeOfHolomorphy G Ω) : IsOpen G := let ⟨hG, _, _, _⟩ := h; hG

/-- A univalent envelope of holomorphy `Ω` is open. -/
theorem IsUnivalentEnvelopeOfHolomorphy.isOpen_right {G Ω : Set E}
    (h : IsUnivalentEnvelopeOfHolomorphy G Ω) : IsOpen Ω := let ⟨_, hΩ, _, _⟩ := h; hΩ

/-- A univalent envelope of holomorphy `Ω` of `G` contains `G`. -/
theorem IsUnivalentEnvelopeOfHolomorphy.subset {G Ω : Set E}
    (h : IsUnivalentEnvelopeOfHolomorphy G Ω) : G ⊆ Ω := let ⟨_, _, hsub, _⟩ := h; hsub

/-- A univalent envelope of holomorphy `Ω` is connected. -/
theorem IsUnivalentEnvelopeOfHolomorphy.isConnected {G Ω : Set E}
    (h : IsUnivalentEnvelopeOfHolomorphy G Ω) : IsConnected Ω := by
  obtain ⟨_, hΩ, _, henv⟩ := h
  have hconn : ConnectedSpace (⟨Ω, hΩ⟩ : TopologicalSpace.Opens E) := henv.connectedSpace
  exact isConnected_iff_connectedSpace.mpr hconn

/-- Extract the underlying `IsEnvelopeOfHolomorphy` statement from a univalent envelope of
holomorphy. -/
theorem IsUnivalentEnvelopeOfHolomorphy.isEnvelopeOfHolomorphy {G Ω : Set E}
    (h : IsUnivalentEnvelopeOfHolomorphy G Ω) :
    IsEnvelopeOfHolomorphy (⟨G, h.isOpen_left⟩ : TopologicalSpace.Opens E)
      (Subtype.val : (⟨Ω, h.isOpen_right⟩ : TopologicalSpace.Opens E) → E)
      (Set.inclusion h.subset) := by
  obtain ⟨_, _, _, henv⟩ := h; exact henv

end UnivalentEnvelopeDefs

/-! ### 2. Identity principle and uniqueness of envelopes of holomorphy -/

section IdentityPrinciple

private lemma localInverse_image_subset_eq {E X : Type*} {p : X → E} {V B : Set E} {η : E → X}
    (hBV : B ⊆ V) (hη_right : ∀ z ∈ V, p (η z) = z) (hη_left : ∀ y ∈ η '' V, η (p y) = y) :
    η '' B = (η '' V) ∩ p ⁻¹' B := by
  ext y
  refine ⟨?_, fun ⟨hyV, hyB⟩ ↦ ⟨p y, hyB, hη_left y hyV⟩⟩
  rintro ⟨z, hzB, rfl⟩
  exact ⟨⟨z, hBV hzB, rfl⟩, by rw [mem_preimage, hη_right z (hBV hzB)]; exact hzB⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X]

private lemma exists_nhds_proj_mem_and_alpha_eq {G : TopologicalSpace.Opens E} {p : X → E}
    {α : G → X} (hext : IsHolomorphicExtension G p α) (g₀ : G) :
    ∃ N : Set X, IsOpen N ∧ α g₀ ∈ N ∧
      ∀ y ∈ N, ∃ hyG : p y ∈ (G : Set E), α ⟨p y, hyG⟩ = y := by
  have hp := hext.isRiemannDomain; have hα := hext.isRiemannDomainMorphism
  obtain ⟨V, η, hV_open, hpx_V, _, _, hη_px, hη_right, hη_img_open, hη_left⟩ :=
    hp.exists_holomorphic_localInverse (α g₀)
  obtain ⟨W₀, hW₀_open, hW₀_eq⟩ :=
    isOpen_induced_iff.mp (hη_img_open.preimage hα.mdifferentiable.continuous)
  let W : Set E := (G : Set E) ∩ V ∩ W₀
  have hg₀_W : g₀.1 ∈ W := ⟨⟨g₀.2, by simpa [hα.proj_apply g₀] using hpx_V⟩,
    show g₀ ∈ (Subtype.val : G → E) ⁻¹' W₀ from hW₀_eq ▸ ⟨p (α g₀), hpx_V, hη_px⟩⟩
  refine ⟨(η '' V) ∩ p ⁻¹' W, hη_img_open.inter
      (((G.isOpen.inter hV_open).inter hW₀_open).preimage hp.mdifferentiable.continuous),
    ⟨⟨p (α g₀), hpx_V, hη_px⟩, by simpa [mem_preimage, hα.proj_apply g₀] using hg₀_W⟩,
    fun y ⟨hy_img, hy_W⟩ ↦ ⟨hy_W.1.1, ?_⟩⟩
  have hα_in : α ⟨p y, hy_W.1.1⟩ ∈ η '' V := by
    change (⟨p y, hy_W.1.1⟩ : G) ∈ α ⁻¹' (η '' V); rw [← hW₀_eq]; exact hy_W.2
  have h1 : η (p (α ⟨p y, hy_W.1.1⟩)) = α ⟨p y, hy_W.1.1⟩ := hη_left _ hα_in
  rw [hα.proj_apply] at h1; exact h1.symm.trans (hη_left y hy_img)

/-- **Identity principle on unbranched Riemann domains.** If `F₁, F₂ : X → ℂ` are holomorphic on a
preconnected open subset `C` of an unbranched Riemann domain `(X, p)` over a finite-dimensional
complex normed space `E`, and agree on a neighborhood of some `x₀ ∈ C`, then `F₁ = F₂` on `C`. -/
theorem IsRiemannDomain.eqOn_of_eventuallyEq_nhds {p : X → E} {U : Set E}
    (hp : IsRiemannDomain p U) {C : Set X} (hC_open : IsOpen C) (hC_pre : IsPreconnected C)
    {F₁ F₂ : X → ℂ} (hF₁ : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F₁ C)
    (hF₂ : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F₂ C) {x₀ : X} (hx₀ : x₀ ∈ C)
    (hev : F₁ =ᶠ[𝓝 x₀] F₂) : Set.EqOn F₁ F₂ C := by
  let S : Set X := {x ∈ C | F₁ =ᶠ[𝓝 x] F₂}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun x ⟨hxC, hx_ev⟩ ↦ by
    obtain ⟨W, hW_sub, hW_open, hxW⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (hC_open.mem_nhds hxC) hx_ev)
    refine Filter.mem_of_superset (hW_open.mem_nhds hxW) fun y hy ↦
      ⟨(hW_sub hy).1, Filter.eventuallyEq_of_mem (hW_open.mem_nhds hy) fun z hz ↦ (hW_sub hz).2⟩
  have hS_closed_in_C : closure S ∩ C ⊆ S := fun x ⟨hx_cl, hxC⟩ ↦ by
    obtain ⟨V, η, hV_open, hpx_V, _, hη_mdiff, hη_px, hη_right, hη_img_open, hη_left⟩ :=
      hp.exists_holomorphic_localInverse x
    obtain ⟨r, hr_pos, hB_sub⟩ := Metric.isOpen_iff.mp
      (hη_mdiff.continuousOn.isOpen_inter_preimage hV_open hC_open) (p x)
      ⟨hpx_V, by simpa [hη_px] using hxC⟩
    let B : Set E := Metric.ball (p x) r
    have hBV : B ⊆ V := hB_sub.trans inter_subset_left
    have hB_img_open : IsOpen (η '' B) := by
      rw [localInverse_image_subset_eq hBV hη_right hη_left]
      exact hη_img_open.inter (Metric.isOpen_ball.preimage hp.mdifferentiable.continuous)
    have hx_Bimg : x ∈ η '' B := ⟨p x, Metric.mem_ball_self hr_pos, hη_px⟩
    obtain ⟨_, ⟨z₁, hz₁B, rfl⟩, hy₁S⟩ := mem_closure_iff.mp hx_cl (η '' B) hB_img_open hx_Bimg
    have hcomp_ev : (F₁ ∘ η) =ᶠ[𝓝 z₁] (F₂ ∘ η) :=
      (hη_mdiff.continuousOn.continuousAt (hV_open.mem_nhds (hBV hz₁B))).tendsto.eventually hy₁S.2
    have hcomp_eq : Set.EqOn (F₁ ∘ η) (F₂ ∘ η) B :=
      ((mdifferentiableOn_iff_differentiableOn.mp
        (hF₁.comp (hη_mdiff.mono hBV) fun _ hz ↦ (hB_sub hz).2)).analyticOnNhd_of_finiteDimensional
          Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        ((mdifferentiableOn_iff_differentiableOn.mp (hF₂.comp (hη_mdiff.mono hBV) fun _ hz ↦
          (hB_sub hz).2)).analyticOnNhd_of_finiteDimensional Metric.isOpen_ball)
        (convex_ball (p x) r).isPreconnected hz₁B hcomp_ev
    refine ⟨hxC, Filter.eventuallyEq_of_mem (hB_img_open.mem_nhds hx_Bimg) fun _ hy ↦ ?_⟩
    obtain ⟨z, hzB, rfl⟩ := hy; exact hcomp_eq hzB
  exact fun x hx ↦ (hC_pre.subset_of_closure_inter_subset hS_open
    ⟨x₀, hx₀, ⟨hx₀, hev⟩⟩ hS_closed_in_C hx).2.eq_of_nhds

/-- **Uniqueness of holomorphic extensions.** On a connected unbranched Riemann domain `(X, p)`
extending a nonempty open set `G`, two holomorphic functions `F₁, F₂ : X → ℂ` that agree on `α '' G`
must be equal everywhere on `X`. -/
theorem IsHolomorphicExtension.eq_of_comp_eq [ConnectedSpace X] {G : TopologicalSpace.Opens E}
    {p : X → E} {α : G → X} (hext : IsHolomorphicExtension G p α) (hG : (G : Set E).Nonempty)
    {F₁ F₂ : X → ℂ} (hF₁ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F₁)
    (hF₂ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F₂) (hcomp : ∀ z : G, F₁ (α z) = F₂ (α z)) :
    F₁ = F₂ := by
  obtain ⟨z₀, hz₀⟩ := hG
  let g₀ : G := ⟨z₀, hz₀⟩
  obtain ⟨N, hN_open, hx₀N, hN_alpha⟩ := exists_nhds_proj_mem_and_alpha_eq hext g₀
  have hev : F₁ =ᶠ[𝓝 (α g₀)] F₂ :=
    Filter.eventuallyEq_of_mem (hN_open.mem_nhds hx₀N) fun y hy ↦ by
      obtain ⟨hyG, hy_eq⟩ := hN_alpha y hy; rw [← hy_eq]; exact hcomp ⟨p y, hyG⟩
  funext x
  exact hext.isRiemannDomain.eqOn_of_eventuallyEq_nhds isOpen_univ isPreconnected_univ
    hF₁.mdifferentiableOn hF₂.mdifferentiableOn (mem_univ (α g₀)) hev (mem_univ x)

/-- On a connected holomorphic extension `(X, p, α)` of a nonempty open set `G`, every holomorphic
function `f : G → ℂ` admits a unique holomorphic extension `F : X → ℂ` satisfying `F ∘ α = f`. -/
theorem IsHolomorphicExtension.existsUnique_extension [ConnectedSpace X]
    {G : TopologicalSpace.Opens E} {p : X → E} {α : G → X}
    (hext : IsHolomorphicExtension G p α) (hG : (G : Set E).Nonempty)
    {f : G → ℂ} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f) :
    ∃! F : X → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F ∧ ∀ z : G, F (α z) = f z := by
  obtain ⟨F, hF_diff, hF_eq⟩ := hext.exists_extension hf
  exact ⟨F, ⟨hF_diff, hF_eq⟩, fun F' ⟨hF'_diff, hF'_eq⟩ ↦
    hext.eq_of_comp_eq hG hF'_diff hF_diff fun z ↦ (hF'_eq z).trans (hF_eq z).symm⟩

end IdentityPrinciple

section EnvelopeUniqueness

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Uniqueness of envelopes of holomorphy up to unique biholomorphism over `E`.** Any two
envelopes of holomorphy `(X₁, p₁, α₁)` and `(X₂, p₂, α₂)` of `G` admit unique morphisms
`Φ : X₁ → X₂` and `Ψ : X₂ → X₁` over `E` intertwining `α₁` and `α₂`, and `Φ`, `Ψ` are mutually
inverse biholomorphisms. -/
theorem IsEnvelopeOfHolomorphy.existsUnique_biholomorphism
    {X₁ : Type u} [TopologicalSpace X₁] [ChartedSpace E X₁]
    {X₂ : Type u} [TopologicalSpace X₂] [ChartedSpace E X₂]
    {G : TopologicalSpace.Opens E} {p₁ : X₁ → E} {α₁ : G → X₁} {p₂ : X₂ → E} {α₂ : G → X₂}
    (h₁ : IsEnvelopeOfHolomorphy G p₁ α₁) (h₂ : IsEnvelopeOfHolomorphy G p₂ α₂) :
    ∃ (Φ : X₁ → X₂) (Ψ : X₂ → X₁),
      IsRiemannDomainMorphism p₁ p₂ Φ ∧ (∀ z : G, Φ (α₁ z) = α₂ z) ∧
      (∀ Φ' : X₁ → X₂, IsRiemannDomainMorphism p₁ p₂ Φ' → (∀ z : G, Φ' (α₁ z) = α₂ z) →
        Φ' = Φ) ∧
      IsRiemannDomainMorphism p₂ p₁ Ψ ∧ (∀ z : G, Ψ (α₂ z) = α₁ z) ∧
      (∀ Ψ' : X₂ → X₁, IsRiemannDomainMorphism p₂ p₁ Ψ' → (∀ z : G, Ψ' (α₂ z) = α₁ z) →
        Ψ' = Ψ) ∧
      Ψ ∘ Φ = id ∧ Φ ∘ Ψ = id := by
  let _ : T2Space X₁ := h₁.t2Space; let _ : ConnectedSpace X₁ := h₁.connectedSpace
  let _ : IsManifold 𝓘(ℂ, E) 1 X₁ := h₁.isManifold
  let _ : T2Space X₂ := h₂.t2Space; let _ : ConnectedSpace X₂ := h₂.connectedSpace
  let _ : IsManifold 𝓘(ℂ, E) 1 X₂ := h₂.isManifold
  obtain ⟨Φ, ⟨hΦ_mor, hΦ_α⟩, hΦ_uniq⟩ := h₂.existsUnique_morphism h₁.isHolomorphicExtension
  obtain ⟨Ψ, ⟨hΨ_mor, hΨ_α⟩, hΨ_uniq⟩ := h₁.existsUnique_morphism h₂.isHolomorphicExtension
  obtain ⟨_, _, h₁_self⟩ := h₁.existsUnique_morphism h₁.isHolomorphicExtension
  obtain ⟨_, _, h₂_self⟩ := h₂.existsUnique_morphism h₂.isHolomorphicExtension
  have hΨΦ : Ψ ∘ Φ = id :=
    (h₁_self (Ψ ∘ Φ) ⟨hΨ_mor.comp hΦ_mor, fun z ↦ by simp [hΦ_α z, hΨ_α z]⟩).trans
      (h₁_self id ⟨IsRiemannDomainMorphism.id p₁, fun _ ↦ rfl⟩).symm
  have hΦΨ : Φ ∘ Ψ = id :=
    (h₂_self (Φ ∘ Ψ) ⟨hΦ_mor.comp hΨ_mor, fun z ↦ by simp [hΨ_α z, hΦ_α z]⟩).trans
      (h₂_self id ⟨IsRiemannDomainMorphism.id p₂, fun _ ↦ rfl⟩).symm
  exact ⟨Φ, Ψ, hΦ_mor, hΦ_α, fun Φ' h1 h2 ↦ hΦ_uniq Φ' ⟨h1, h2⟩,
    hΨ_mor, hΨ_α, fun Ψ' h1 h2 ↦ hΨ_uniq Ψ' ⟨h1, h2⟩, hΨΦ, hΦΨ⟩

/-- **Uniqueness of univalent envelopes of holomorphy.** If `Ω₁` and `Ω₂` are both univalent
envelopes of holomorphy of `G`, then `Ω₁ = Ω₂`. -/
theorem IsUnivalentEnvelopeOfHolomorphy.eq_of_isUnivalentEnvelopeOfHolomorphy {G Ω₁ Ω₂ : Set E}
    (h₁ : IsUnivalentEnvelopeOfHolomorphy G Ω₁) (h₂ : IsUnivalentEnvelopeOfHolomorphy G Ω₂) :
    Ω₁ = Ω₂ := by
  obtain ⟨Φ, Ψ, hΦ_mor, -, -, hΨ_mor, -, -, -, -⟩ :=
    h₁.isEnvelopeOfHolomorphy.existsUnique_biholomorphism h₂.isEnvelopeOfHolomorphy
  ext z
  exact ⟨fun hz ↦ by
      have hval : (Φ ⟨z, hz⟩).1 = z := hΦ_mor.proj_apply ⟨z, hz⟩
      exact hval ▸ (Φ ⟨z, hz⟩).2,
    fun hz ↦ by
      have hval : (Ψ ⟨z, hz⟩).1 = z := hΨ_mor.proj_apply ⟨z, hz⟩
      exact hval ▸ (Ψ ⟨z, hz⟩).2⟩

end EnvelopeUniqueness

/-! ### 3. Domain-of-holomorphy characterization of univalent envelopes -/

section OpensBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma mdifferentiable_comp_subtype_val {U : TopologicalSpace.Opens E} {F : E → ℂ}
    (hF : DifferentiableOn ℂ F (U : Set E)) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun z : U ↦ F z.1) := fun z ↦
  ((hF.differentiableAt (U.isOpen.mem_nhds z.2)).mdifferentiableAt).comp z
    ((isProperRiemannDomain_subtype_val U).isRiemannDomain.mdifferentiable z)

private lemma exists_differentiableOn_of_mdifferentiable_opens {U : TopologicalSpace.Opens E}
    {f : U → ℂ} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F (U : Set E) ∧ ∀ z : U, F z.1 = f z := by
  classical
  refine ⟨fun w ↦ if hw : w ∈ (U : Set E) then f ⟨w, hw⟩ else 0, fun w hw ↦ ?_,
    fun z ↦ dite_eq_left z.2⟩
  let x : U := ⟨w, hw⟩; have hfx := hf x; rw [mdifferentiableAt_iff] at hfx
  have hchart_x : extChartAt 𝓘(ℂ, E) x x = w := by simp [extChartAt, mfld_simps]; rfl
  have hfun_eq : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) x f = f ∘ (chartAt E x).symm := by
    ext y; simp [writtenInExtChartAt, extChartAt, mfld_simps]
  have hdiff_chart : DifferentiableAt ℂ (f ∘ (chartAt E x).symm) w := by
    have h1 := hfx.2.differentiableAt (by simp); rwa [hfun_eq, hchart_x] at h1
  refine (hdiff_chart.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [U.isOpen.mem_nhds hw,
    TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := E) U (x := x)]
    with y hy hy_eq
  rw [dite_eq_left hy]; exact congrArg f (Subtype.ext hy_eq)

private lemma mdifferentiable_subtype_mk_opens
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {U : TopologicalSpace.Opens E}
    {p : X → E} (hp : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) p) (hpU : ∀ x : X, p x ∈ (U : Set E)) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : X ↦ (⟨p x, hpU x⟩ : U)) := fun x ↦ by
  let Φ : X → U := fun x ↦ ⟨p x, hpU x⟩; have hpx := hp x; rw [mdifferentiableAt_iff] at hpx ⊢
  refine ⟨(hp.continuous.subtype_mk hpU).continuousAt, ?_⟩
  have hchart_val : ∀ y : U, chartAt E (Φ x) y = y.1 := fun _ ↦ rfl
  simpa [writtenInExtChartAt, extChartAt, Function.comp_def, Φ, hchart_val, mfld_simps] using hpx.2

private lemma mdifferentiable_set_inclusion {G Ω : TopologicalSpace.Opens E}
    (hsub : (G : Set E) ⊆ (Ω : Set E)) :
    MDifferentiable (M := G) (M' := Ω) 𝓘(ℂ, E) 𝓘(ℂ, E) (Set.inclusion hsub) :=
  mdifferentiable_subtype_mk_opens
    (isProperRiemannDomain_subtype_val G).isRiemannDomain.mdifferentiable (fun z ↦ hsub z.2)

end OpensBridge

section GlueSetoid

variable {E : Type u} {A B W : Set E}

private def glueRel (A B W : Set E) : (↥A ⊕ ↥B) → (↥A ⊕ ↥B) → Prop
  | Sum.inl x, Sum.inl y => x = y
  | Sum.inr x, Sum.inr y => x = y
  | Sum.inl x, Sum.inr y => x.1 = y.1 ∧ x.1 ∈ W
  | Sum.inr x, Sum.inl y => x.1 = y.1 ∧ x.1 ∈ W

private def glueSetoid (A B W : Set E) : Setoid (↥A ⊕ ↥B) where
  r := glueRel A B W
  iseqv :=
    ⟨fun s ↦ by cases s <;> exact rfl,
     fun {s t} h ↦ by
       cases s <;> cases t <;> first | exact h.symm | exact ⟨h.1.symm, h.1 ▸ h.2⟩,
     fun {s t u} h₁ h₂ ↦ by
       cases s <;> cases t <;> cases u
       · exact h₁.trans h₂
       · exact h₁ ▸ h₂
       · exact Subtype.ext (h₁.1.trans h₂.1)
       · exact h₂ ▸ h₁
       · exact h₂ ▸ h₁
       · exact Subtype.ext (h₁.1.trans h₂.1)
       · exact h₁ ▸ h₂
       · exact h₁.trans h₂⟩

private abbrev GlueSpace (A B W : Set E) : Type u := Quotient (glueSetoid A B W)

private def glueInl (a : ↥A) : GlueSpace A B W := Quotient.mk (glueSetoid A B W) (Sum.inl a)

private def glueInr (b : ↥B) : GlueSpace A B W := Quotient.mk (glueSetoid A B W) (Sum.inr b)

private def glueProj : GlueSpace A B W → E :=
  Quotient.lift (Sum.elim Subtype.val Subtype.val) fun s t h ↦ by
    cases s <;> cases t <;> first | exact congrArg Subtype.val h | exact h.1

private lemma glueInl_injective : Function.Injective (@glueInl E A B W) := fun _ _ ↦ Quotient.exact

private lemma glueInr_injective : Function.Injective (@glueInr E A B W) := fun _ _ ↦ Quotient.exact

private lemma glueInl_eq_glueInr_iff {a : ↥A} {b : ↥B} :
    glueInl (W := W) a = glueInr b ↔ a.1 = b.1 ∧ a.1 ∈ W := Quotient.eq (r := glueSetoid A B W)

private lemma range_glueInl_union_glueInr :
    Set.range (@glueInl E A B W) ∪ Set.range (@glueInr E A B W) = Set.univ := by
  ext x
  refine ⟨fun _ ↦ trivial, fun _ ↦ Quotient.inductionOn x fun s ↦ ?_⟩
  cases s with | inl a => exact Or.inl ⟨a, rfl⟩ | inr b => exact Or.inr ⟨b, rfl⟩

end GlueSetoid

section GlueTopology

variable {E : Type u} [TopologicalSpace E] {A B W : Set E}

private lemma continuous_glueInl : Continuous (@glueInl E A B W) :=
  continuous_quot_mk.comp continuous_inl

private lemma continuous_glueInr : Continuous (@glueInr E A B W) :=
  continuous_quot_mk.comp continuous_inr

private lemma continuous_glueProj : Continuous (@glueProj E A B W) :=
  continuous_quot_lift _ (Continuous.sumElim continuous_subtype_val continuous_subtype_val)

private lemma isOpenMap_glueInl (hA : IsOpen A) (hW : IsOpen W) :
    IsOpenMap (@glueInl E A B W) := fun U hU ↦ by
  rw [isOpen_coinduced, isOpen_sum_iff]
  refine ⟨by simpa [glueInl] using (Set.preimage_image_eq U glueInl_injective).symm ▸ hU, ?_⟩
  have hpre : (@glueInr E A B W) ⁻¹' (glueInl '' U) =
      (Subtype.val : ↥B → E) ⁻¹' (W ∩ Subtype.val '' U) := by
    ext b; simp only [mem_preimage, mem_image, mem_inter_iff]
    exact ⟨fun ⟨a, haU, hab⟩ ↦ let ⟨hval, haW⟩ := glueInl_eq_glueInr_iff.mp hab
        ⟨hval ▸ haW, a, haU, hval⟩,
      fun ⟨hbW, a, haU, hval⟩ ↦ ⟨a, haU, glueInl_eq_glueInr_iff.mpr ⟨hval, hval.symm ▸ hbW⟩⟩⟩
  simpa [glueInr] using
    hpre.symm ▸ (hW.inter (hA.isOpenMap_subtype_val U hU)).preimage continuous_subtype_val

private lemma isOpenMap_glueInr (hB : IsOpen B) (hW : IsOpen W) :
    IsOpenMap (@glueInr E A B W) := fun U hU ↦ by
  rw [isOpen_coinduced, isOpen_sum_iff]
  refine ⟨?_, by simpa [glueInr] using (Set.preimage_image_eq U glueInr_injective).symm ▸ hU⟩
  have hpre : (@glueInl E A B W) ⁻¹' (glueInr '' U) =
      (Subtype.val : ↥A → E) ⁻¹' (W ∩ Subtype.val '' U) := by
    ext a; simp only [mem_preimage, mem_image, mem_inter_iff]
    exact ⟨fun ⟨b, hbU, hba⟩ ↦ let ⟨hval, haW⟩ := glueInl_eq_glueInr_iff.mp hba.symm
        ⟨haW, b, hbU, hval.symm⟩,
      fun ⟨haW, b, hbU, hval⟩ ↦ ⟨b, hbU, (glueInl_eq_glueInr_iff.mpr ⟨hval.symm, haW⟩).symm⟩⟩
  simpa [glueInl] using
    hpre.symm ▸ (hW.inter (hB.isOpenMap_subtype_val U hU)).preimage continuous_subtype_val

private lemma glueSpace_connectedSpace (hA : IsConnected A) (hB : IsConnected B)
    (hW_ne : W.Nonempty) (hW_sub : W ⊆ A ∩ B) : ConnectedSpace (GlueSpace A B W) := by
  have _ : ConnectedSpace ↥A := isConnected_iff_connectedSpace.mp hA
  have _ : ConnectedSpace ↥B := isConnected_iff_connectedSpace.mp hB
  have hO₁ : IsConnected (Set.range (@glueInl E A B W)) := by
    rw [← Set.image_univ]; exact isConnected_univ.image glueInl continuous_glueInl.continuousOn
  have hO₂ : IsConnected (Set.range (@glueInr E A B W)) := by
    rw [← Set.image_univ]; exact isConnected_univ.image glueInr continuous_glueInr.continuousOn
  obtain ⟨w, hwW⟩ := hW_ne
  let a₀ : ↥A := ⟨w, (hW_sub hwW).1⟩; let b₀ : ↥B := ⟨w, (hW_sub hwW).2⟩
  have hglue : glueInl (B := B) (W := W) a₀ = glueInr b₀ := glueInl_eq_glueInr_iff.mpr ⟨rfl, hwW⟩
  have hinter : (Set.range (@glueInl E A B W) ∩ Set.range (@glueInr E A B W)).Nonempty :=
    ⟨glueInl a₀, ⟨a₀, rfl⟩, ⟨b₀, hglue.symm⟩⟩
  exact connectedSpace_iff_univ.mpr (range_glueInl_union_glueInr ▸ IsConnected.union hinter hO₁ hO₂)

private lemma glueSpace_t2Space [T2Space E] (hA : IsOpen A) (hB : IsOpen B) (hW : IsOpen W)
    (hsep : ∀ z ∈ (A ∩ B) \ W, ∃ W', IsOpen W' ∧ z ∈ W' ∧ Disjoint W' W) :
    T2Space (GlueSpace A B W) := ⟨fun x y hxy ↦ by
  by_cases hp : glueProj x ≠ glueProj y
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hp
    exact ⟨glueProj ⁻¹' u, glueProj ⁻¹' v, hu.preimage continuous_glueProj,
      hv.preimage continuous_glueProj, hxu, hyv, huv.preimage glueProj⟩
  · push Not at hp
    have hlr : ∀ (a : ↥A) (b : ↥B), glueInl (W := W) a ≠ glueInr b → a.1 = b.1 →
        ∃ u v : Set (GlueSpace A B W), IsOpen u ∧ IsOpen v ∧
          glueInl a ∈ u ∧ glueInr b ∈ v ∧ Disjoint u v := fun a b hne hval ↦ by
      have hnotW : a.1 ∉ W := fun haW ↦ hne (glueInl_eq_glueInr_iff.mpr ⟨hval, haW⟩)
      obtain ⟨W', hW'_open, haW', hdisj⟩ := hsep a.1 ⟨⟨a.2, hval ▸ b.2⟩, hnotW⟩
      refine ⟨glueInl '' ((Subtype.val : ↥A → E) ⁻¹' W'),
        glueInr '' ((Subtype.val : ↥B → E) ⁻¹' W'),
        isOpenMap_glueInl hA hW _ (hW'_open.preimage continuous_subtype_val),
        isOpenMap_glueInr hB hW _ (hW'_open.preimage continuous_subtype_val),
        ⟨a, haW', rfl⟩, ⟨b, show b.1 ∈ W' from hval ▸ haW', rfl⟩, Set.disjoint_left.mpr ?_⟩
      rintro _ ⟨a', ha'W', rfl⟩ ⟨b', _, hab'⟩
      exact Set.disjoint_left.mp hdisj ha'W' (glueInl_eq_glueInr_iff.mp hab'.symm).2
    refine Quotient.inductionOn₂ x y (fun s t hxy hp ↦ ?_) hxy hp
    cases s with
    | inl a => cases t with
      | inl a' => exact False.elim (hxy (congrArg glueInl (Subtype.ext hp)))
      | inr b => exact hlr a b hxy hp
    | inr b => cases t with
      | inl a =>
        obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := hlr a b hxy.symm hp.symm
        exact ⟨v, u, hv, hu, hbv, hau, huv.symm⟩
      | inr b' => exact False.elim (hxy (congrArg glueInr (Subtype.ext hp)))⟩

private noncomputable def glueChart {S : Set E} (hS : IsOpen S) (j : ↥S → GlueSpace A B W)
    (hj_cont : Continuous j) (hj_open : IsOpenMap j)
    (hj_proj : ∀ s : ↥S, glueProj (j s) = s.1) (x₀ : GlueSpace A B W) :
    OpenPartialHomeomorph (GlueSpace A B W) E := by
  classical
  exact {
    toFun := glueProj, invFun := fun z ↦ if hz : z ∈ S then j ⟨z, hz⟩ else x₀
    source := Set.range j, target := S
    map_source' := by rintro _ ⟨s, rfl⟩; rw [hj_proj s]; exact s.2
    map_target' := fun z hz ↦ by simp only [dite_eq_left hz]; exact ⟨⟨z, hz⟩, rfl⟩
    left_inv' := by rintro _ ⟨s, rfl⟩; rw [hj_proj s, dite_eq_left s.2]
    right_inv' := fun z hz ↦ by rw [dite_eq_left hz]; exact hj_proj ⟨z, hz⟩
    open_source := by rw [← Set.image_univ]; exact hj_open _ isOpen_univ
    open_target := hS, continuousOn_toFun := continuous_glueProj.continuousOn
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : S.domRestrict (fun z ↦ if hz : z ∈ S then j ⟨z, hz⟩ else x₀) = j :=
        funext fun s ↦ dite_eq_left s.2
      rw [heq]; exact hj_cont }

private noncomputable def glueChart₁ (hA : IsOpen A) (hW : IsOpen W) (x₀ : GlueSpace A B W) :=
  glueChart hA glueInl continuous_glueInl (isOpenMap_glueInl hA hW) (fun _ ↦ rfl) x₀

private noncomputable def glueChart₂ (hB : IsOpen B) (hW : IsOpen W) (x₀ : GlueSpace A B W) :=
  glueChart hB glueInr continuous_glueInr (isOpenMap_glueInr hB hW) (fun _ ↦ rfl) x₀

@[instance_reducible]
private noncomputable def glueChartedSpace (hA : IsOpen A) (hB : IsOpen B) (hW : IsOpen W)
    (x₀ : GlueSpace A B W) : ChartedSpace E (GlueSpace A B W) := by
  classical
  exact {
    atlas := {glueChart₁ hA hW x₀, glueChart₂ hB hW x₀}
    chartAt := fun x ↦ if x ∈ Set.range (@glueInl E A B W) then
      glueChart₁ hA hW x₀ else glueChart₂ hB hW x₀
    mem_chart_source := fun x ↦ by
      split_ifs with hx
      · exact hx
      · exact (range_glueInl_union_glueInr ▸ mem_univ x).resolve_left hx
    chart_mem_atlas := fun x ↦ by split_ifs <;> simp }

private lemma glueChartedSpace_toFun (hA : IsOpen A) (hB : IsOpen B) (hW : IsOpen W)
    (x₀ x : GlueSpace A B W) :
    let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
    (chartAt E x : GlueSpace A B W → E) = glueProj := by
  classical
  dsimp only; let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
  change (↑(if x ∈ Set.range (@glueInl E A B W) then
    glueChart₁ hA hW x₀ else glueChart₂ hB hW x₀) : GlueSpace A B W → E) = glueProj
  split_ifs <;> rfl

private lemma glueChartedSpace_chartAt_inl (hA : IsOpen A) (hB : IsOpen B) (hW : IsOpen W)
    (x₀ : GlueSpace A B W) (a : ↥A) :
    let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
    chartAt E (glueInl (B := B) (W := W) a) = glueChart₁ hA hW x₀ := by
  classical
  dsimp only; let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
  change (if glueInl (B := B) (W := W) a ∈ Set.range (@glueInl E A B W) then
    glueChart₁ hA hW x₀ else glueChart₂ hB hW x₀) = glueChart₁ hA hW x₀
  exact ite_eq_left ⟨a, rfl⟩

private lemma glueChartedSpace_chartAt_inr (hA : IsOpen A) (hB : IsOpen B) (hW : IsOpen W)
    (x₀ : GlueSpace A B W) {b : ↥B}
    (hb : glueInr (A := A) (W := W) b ∉ Set.range (@glueInl E A B W)) :
    let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
    chartAt E (glueInr (A := A) (W := W) b) = glueChart₂ hB hW x₀ := by
  classical
  dsimp only; let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
  change (if glueInr (A := A) (W := W) b ∈ Set.range (@glueInl E A B W) then
    glueChart₁ hA hW x₀ else glueChart₂ hB hW x₀) = glueChart₂ hB hW x₀
  exact ite_eq_right hb

end GlueTopology

section GlueManifold

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] {A B W : Set E}

private lemma glueSpace_isManifold (hA : IsOpen A) (hB : IsOpen B) (hW : IsOpen W)
    (x₀ : GlueSpace A B W) :
    let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
    IsManifold 𝓘(ℂ, E) 1 (GlueSpace A B W) := by
  dsimp only; let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
  have htoFun : ∀ e ∈ atlas E (GlueSpace A B W), (e : GlueSpace A B W → E) = glueProj := by
    rintro e (rfl | rfl) <;> rfl
  have hgrp : HasGroupoid (GlueSpace A B W) (contDiffGroupoid 1 𝓘(ℂ, E)) := ⟨by
    intro e₁ e₂ he₁ he₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.range_id, Set.preimage_id_eq, Set.inter_univ]
    refine ⟨contDiffOn_id.congr fun z hz ↦ ?_, contDiffOn_id.congr fun z hz ↦ ?_⟩
    · change e₂ (e₁.symm z) = z; rw [htoFun e₂ he₂, ← htoFun e₁ he₁]; exact e₁.right_inv hz.1
    · change e₁ (e₂.symm z) = z; rw [htoFun e₁ he₁, ← htoFun e₂ he₂]; exact e₂.right_inv hz.1⟩
  exact ⟨⟩

private lemma glueSpace_isRiemannDomain (hA : IsOpen A) (hB : IsOpen B) (hW : IsOpen W)
    (x₀ : GlueSpace A B W) :
    let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
    IsRiemannDomain (@glueProj E A B W) (Set.range (@glueProj E A B W)) := by
  dsimp only; let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
  have hrange : Set.range (@glueProj E A B W) = A ∪ B := by
    ext z
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ Quotient.inductionOn x (fun s ↦ by
      cases s with | inl a => exact Or.inl a.2 | inr b => exact Or.inr b.2),
      fun hz ↦ hz.elim (fun hzA ↦ ⟨glueInl ⟨z, hzA⟩, rfl⟩) (fun hzB ↦ ⟨glueInr ⟨z, hzB⟩, rfl⟩)⟩
  have hdiff : ∀ x : GlueSpace A B W,
      MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (@glueProj E A B W) x ∧
      Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (@glueProj E A B W) x) := fun x ↦ by
    let L : TangentSpace 𝓘(ℂ, E) x →L[ℂ] TangentSpace 𝓘(ℂ, E) (glueProj x) :=
      (tangentSpaceCastModel 𝓘(ℂ, E) (glueProj x)).symm.toContinuousLinearMap.comp
        (tangentSpaceCastModel 𝓘(ℂ, E) x).toContinuousLinearMap
    have hcomp : ((tangentSpaceCastModel 𝓘(ℂ, E) (glueProj x)).toContinuousLinearMap.comp
        (L.comp (tangentSpaceCastModel 𝓘(ℂ, E) x).symm.toContinuousLinearMap)) =
        ContinuousLinearMap.id ℂ E := by ext v; simp [L]
    have hev : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x (@glueProj E A B W) =ᶠ[
        𝓝 (extChartAt 𝓘(ℂ, E) x x)] id := by
      filter_upwards [(chartAt E x).open_target.mem_nhds
        ((chartAt E x).map_source (mem_chart_source E x))] with z hz
      change glueProj ((chartAt E x).symm z) = z
      rw [← glueChartedSpace_toFun hA hB hW x₀ x]; exact (chartAt E x).right_inv hz
    have hmd : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) (@glueProj E A B W) x L :=
      ⟨continuous_glueProj.continuousAt, by
        rw [hcomp]; exact ((hasFDerivAt_id _).congr_of_eventuallyEq hev).hasFDerivWithinAt⟩
    exact ⟨hmd.mdifferentiableAt, hmd.mfderiv ▸
      (tangentSpaceCastModel 𝓘(ℂ, E) (glueProj x)).symm.bijective.comp
        (tangentSpaceCastModel 𝓘(ℂ, E) x).bijective⟩
  exact (isRiemannDomain_iff _ _).mpr
    ⟨hrange ▸ hA.union hB, fun x ↦ (hdiff x).1, fun x ↦ (hdiff x).2, rfl⟩

private lemma glueSpace_mdifferentiable_alpha (hA : IsOpen A) (hB : IsOpen B) (hW : IsOpen W)
    (x₀ : GlueSpace A B W) {G : TopologicalSpace.Opens E} (hsub : (G : Set E) ⊆ A) :
    let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun z : G ↦ glueInl (B := B) (W := W) ⟨z.1, hsub z.2⟩) := by
  dsimp only; let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
  let α : G → GlueSpace A B W := fun z ↦ glueInl ⟨z.1, hsub z.2⟩
  intro z; rw [mdifferentiableAt_iff]
  refine ⟨(continuous_glueInl.comp
      (continuous_subtype_val.subtype_mk fun z ↦ hsub z.2)).continuousAt, ?_⟩
  have hev : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) z α =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) z z)] id := by
    filter_upwards [TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := E) G
      (x := z)] with w hw
    change (chartAt E (α z)) (α ((chartAt E z).symm w)) = w
    rw [glueChartedSpace_toFun hA hB hW x₀ (α z)]; exact hw.symm
  exact ((differentiableAt_id).congr_of_eventuallyEq hev).differentiableWithinAt

private lemma glueSpace_mdifferentiable_lift (hA : IsOpen A) (hB : IsOpen B) (hW : IsOpen W)
    (x₀ : GlueSpace A B W) {fA fB : E → ℂ} (hfA : DifferentiableOn ℂ fA A)
    (hfB : DifferentiableOn ℂ fB B) (hagree : Set.EqOn fA fB W) :
    let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
    ∃ F : GlueSpace A B W → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F ∧
      (∀ a : ↥A, F (glueInl a) = fA a.1) ∧ (∀ b : ↥B, F (glueInr b) = fB b.1) := by
  dsimp only; let _ : ChartedSpace E (GlueSpace A B W) := glueChartedSpace hA hB hW x₀
  let F : GlueSpace A B W → ℂ :=
    Quotient.lift (Sum.elim (fun a : ↥A ↦ fA a.1) (fun b : ↥B ↦ fB b.1)) fun s t h ↦ by
      cases s with
      | inl a => cases t with
        | inl a' => exact congrArg (fun x : ↥A ↦ fA x.1) h
        | inr b => change fA a.1 = fB b.1; rw [← h.1]; exact hagree h.2
      | inr b => cases t with
        | inl a => change fB b.1 = fA a.1; rw [h.1]; exact (hagree (h.1 ▸ h.2)).symm
        | inr b' => exact congrArg (fun x : ↥B ↦ fB x.1) h
  have hF_cont : Continuous F := continuous_quot_lift _ (Continuous.sumElim
    (hfA.continuousOn.comp_continuous continuous_subtype_val fun a ↦ a.2)
    (hfB.continuousOn.comp_continuous continuous_subtype_val fun b ↦ b.2))
  refine ⟨F, fun x ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [mdifferentiableAt_iff]; refine ⟨hF_cont.continuousAt, ?_⟩
  rw [show extChartAt 𝓘(ℂ, E) x x = glueProj x by
    change (chartAt E x) x = glueProj x; rw [glueChartedSpace_toFun hA hB hW x₀ x]]
  by_cases hx : x ∈ Set.range (@glueInl E A B W)
  · obtain ⟨a, rfl⟩ := hx
    refine DifferentiableAt.differentiableWithinAt
      ((hfA.differentiableAt (hA.mem_nhds a.2)).congr_of_eventuallyEq ?_)
    filter_upwards [hA.mem_nhds a.2] with z hz
    change F ((chartAt E (glueInl (B := B) (W := W) a)).symm z) = fA z
    rw [glueChartedSpace_chartAt_inl hA hB hW x₀ a,
      show (glueChart₁ hA hW x₀).symm z = glueInl ⟨z, hz⟩ from
        (glueChart₁ hA hW x₀).left_inv ⟨⟨z, hz⟩, rfl⟩]; rfl
  · obtain ⟨b, rfl⟩ : x ∈ Set.range (@glueInr E A B W) :=
      (range_glueInl_union_glueInr ▸ mem_univ x).resolve_left hx
    refine DifferentiableAt.differentiableWithinAt
      ((hfB.differentiableAt (hB.mem_nhds b.2)).congr_of_eventuallyEq ?_)
    filter_upwards [hB.mem_nhds b.2] with z hz
    change F ((chartAt E (glueInr (A := A) (W := W) b)).symm z) = fB z
    rw [glueChartedSpace_chartAt_inr hA hB hW x₀ hx,
      show (glueChart₂ hB hW x₀).symm z = glueInr ⟨z, hz⟩ from
        (glueChart₂ hB hW x₀).left_inv ⟨⟨z, hz⟩, rfl⟩]; rfl

end GlueManifold

section UnivalentCharacterization

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Range containment for holomorphic extensions.** If `Ω` is the univalent envelope of
holomorphy of `G`, then every connected Hausdorff holomorphic extension `(X, p, α)` of `G` in
universe `u` projects into `Ω`. -/
theorem IsUnivalentEnvelopeOfHolomorphy.range_subset_of_isHolomorphicExtension
    {G : TopologicalSpace.Opens E} {Ω : Set E}
    (hΩ : IsUnivalentEnvelopeOfHolomorphy (G : Set E) Ω)
    {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X] {p : X → E} {α : G → X}
    (hext : IsHolomorphicExtension G p α) : Set.range p ⊆ Ω := by
  obtain ⟨Φ, ⟨hΦ_mor, -⟩, -⟩ := hΩ.isEnvelopeOfHolomorphy.existsUnique_morphism hext
  rintro _ ⟨x, rfl⟩; exact (hΦ_mor.proj_apply x) ▸ (Φ x).2

/-- **Forced univalence of arbitrary envelopes.** If `Ω` is the univalent envelope of holomorphy of
`G`, then every envelope of holomorphy `(X₀, p₀, α₀)` of `G` is univalent (`p₀` is injective) and
has exact range `Ω`. -/
theorem IsUnivalentEnvelopeOfHolomorphy.injective_and_range_eq_of_isEnvelopeOfHolomorphy
    {G : TopologicalSpace.Opens E} {Ω : Set E}
    (hΩ : IsUnivalentEnvelopeOfHolomorphy (G : Set E) Ω)
    {X₀ : Type u} [TopologicalSpace X₀] [ChartedSpace E X₀]
    {p₀ : X₀ → E} {α₀ : G → X₀} (h₀ : IsEnvelopeOfHolomorphy G p₀ α₀) :
    Function.Injective p₀ ∧ Set.range p₀ = Ω := by
  obtain ⟨Φ, Ψ, hΦ_mor, -, -, hΨ_mor, -, -, hΨΦ, -⟩ :=
    h₀.existsUnique_biholomorphism hΩ.isEnvelopeOfHolomorphy
  refine ⟨fun x y hxy ↦ ?_, Subset.antisymm ?_ fun z hz ↦ ⟨Ψ ⟨z, hz⟩, hΨ_mor.proj_apply ⟨z, hz⟩⟩⟩
  · have hΦ_eq : Φ x = Φ y :=
      Subtype.ext ((hΦ_mor.proj_apply x).trans (hxy.trans (hΦ_mor.proj_apply y).symm))
    simpa [Function.comp_apply] using
      (congr_fun hΨΦ x).symm.trans ((congrArg Ψ hΦ_eq).trans (congr_fun hΨΦ y))
  · rintro _ ⟨x, rfl⟩; exact (hΦ_mor.proj_apply x) ▸ (Φ x).2

private lemma range_subset_of_isDomainOfHolomorphy
    [FiniteDimensional ℂ E] {G : TopologicalSpace.Opens E} {Ω : Set E}
    (hG_ne : (G : Set E).Nonempty) (hsub : (G : Set E) ⊆ Ω) (hΩ_dom : IsDomainOfHolomorphy Ω)
    {X : Type u} [TopologicalSpace X] [ConnectedSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X] {p : X → E} {α : G → X}
    (hext : IsHolomorphicExtension G p α) : ∀ x : X, p x ∈ Ω := by
  by_contra hnot; push Not at hnot; obtain ⟨x_out, hx_out⟩ := hnot
  have hp := hext.isRiemannDomain; have hα := hext.isRiemannDomainMorphism
  have hp_cont : Continuous p := hp.mdifferentiable.continuous
  let _ : LocallyConnectedSpace X := hp.locallyConnectedSpace
  obtain ⟨z₀, hz₀⟩ := hG_ne; let g₀ : G := ⟨z₀, hz₀⟩; let x₀ : X := α g₀
  have hx₀_pre : x₀ ∈ p ⁻¹' Ω := by
    change p (α g₀) ∈ Ω; rw [hα.proj_apply]; exact hsub hz₀
  have hpre_open : IsOpen (p ⁻¹' Ω) := hΩ_dom.isOpen.preimage hp_cont
  let C : Set X := connectedComponentIn (p ⁻¹' Ω) x₀
  have hC_open : IsOpen C := hpre_open.connectedComponentIn
  have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx₀_pre
  have hC_sub : C ⊆ p ⁻¹' Ω := connectedComponentIn_subset (p ⁻¹' Ω) x₀
  have hx₀_C : x₀ ∈ C := mem_connectedComponentIn hx₀_pre
  have hC_not_closed : ¬ IsClosed C := fun hC_cl ↦
    hx_out (hC_sub ((IsClopen.eq_univ ⟨hC_cl, hC_open⟩ ⟨x₀, hx₀_C⟩) ▸ mem_univ x_out))
  obtain ⟨x_bd, hx_bd_cl, hx_bd_notC⟩ :=
    not_subset.mp fun h ↦ hC_not_closed (closure_subset_iff_isClosed.mp h)
  have hx_bd_notΩ : p x_bd ∉ Ω := fun hmem ↦ by
    obtain ⟨y, hy_bd, hy_C⟩ := mem_closure_iff.mp hx_bd_cl _
      hpre_open.connectedComponentIn (mem_connectedComponentIn hmem)
    have heq : connectedComponentIn (p ⁻¹' Ω) x_bd = C :=
      (connectedComponentIn_eq hy_bd).trans (connectedComponentIn_eq hy_C).symm
    exact hx_bd_notC (heq ▸ mem_connectedComponentIn hmem)
  obtain ⟨V, η, hV_open, hpx_V, _, hη_mdiff, hη_px, hη_right, hη_img_open, hη_left⟩ :=
    hp.exists_holomorphic_localInverse x_bd
  obtain ⟨R, hR_pos, hU₂_V⟩ := Metric.isOpen_iff.mp hV_open (p x_bd) hpx_V
  let U₂ : Set E := Metric.ball (p x_bd) R
  have hU₂_img_open : IsOpen (η '' U₂) := by
    rw [localInverse_image_subset_eq hU₂_V hη_right hη_left]
    exact hη_img_open.inter (Metric.isOpen_ball.preimage hp_cont)
  obtain ⟨_, ⟨z₁, hz₁_U₂, rfl⟩, hy₁_C⟩ :=
    mem_closure_iff.mp hx_bd_cl (η '' U₂) hU₂_img_open ⟨p x_bd, Metric.mem_ball_self hR_pos, hη_px⟩
  have hz₁_Ω : z₁ ∈ Ω := by
    have := hC_sub hy₁_C; rwa [mem_preimage, hη_right z₁ (hU₂_V hz₁_U₂)] at this
  obtain ⟨δ, hδ_pos, hU₁_sub⟩ := Metric.isOpen_iff.mp
    ((hΩ_dom.isOpen.inter Metric.isOpen_ball).inter
      (hη_mdiff.continuousOn.isOpen_inter_preimage hV_open hC_open)) z₁
    ⟨⟨hz₁_Ω, hz₁_U₂⟩, hU₂_V hz₁_U₂, hy₁_C⟩
  obtain ⟨f, hf_diff, hnoext⟩ := (isDomainOfHolomorphy_iff.mp hΩ_dom).2 (Metric.ball z₁ δ) U₂
    Metric.isOpen_ball Metric.isOpen_ball ⟨z₁, Metric.mem_ball_self hδ_pos⟩
    (hU₁_sub.trans inter_subset_left)
    ((convex_ball (p x_bd) R).isConnected ⟨p x_bd, Metric.mem_ball_self hR_pos⟩)
    (fun h ↦ hx_bd_notΩ (h (Metric.mem_ball_self hR_pos)))
  obtain ⟨F, hF_diff, hF_eq⟩ := hext.exists_extension (mdifferentiable_comp_subtype_val
    (hf_diff.mono hsub))
  have hfp_mdiff : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (f ∘ p) C := fun y hy ↦
    ((hf_diff.differentiableAt (hΩ_dom.isOpen.mem_nhds (hC_sub hy))).mdifferentiableAt.comp y
      (hp.mdifferentiable y)).mdifferentiableWithinAt
  obtain ⟨N, hN_open, hx₀_N, hN_alpha⟩ := exists_nhds_proj_mem_and_alpha_eq hext g₀
  have hev : F =ᶠ[𝓝 x₀] (f ∘ p) :=
    Filter.eventuallyEq_of_mem (hN_open.mem_nhds hx₀_N) fun y hy ↦ by
      obtain ⟨hyG, hy_eq⟩ := hN_alpha y hy
      rw [← hy_eq, Function.comp_apply, hα.proj_apply]; exact hF_eq ⟨p y, hyG⟩
  have hF_eq_C : Set.EqOn F (f ∘ p) C :=
    hp.eqOn_of_eventuallyEq_nhds hC_open hC_conn.isPreconnected hF_diff.mdifferentiableOn
      hfp_mdiff hx₀_C hev
  have hg_diff : DifferentiableOn ℂ (F ∘ η) U₂ :=
    mdifferentiableOn_iff_differentiableOn.mp
      ((hF_diff.mdifferentiableOn (s := Set.univ)).comp (hη_mdiff.mono hU₂_V) (mapsTo_univ η U₂))
  refine hnoext (F ∘ η) hg_diff fun z hz ↦ ?_
  calc f z = f (p (η z)) := by rw [hη_right z (hU₁_sub hz).2.1]
    _ = F (η z) := (hF_eq_C (hU₁_sub hz).2.2).symm

/-- **Domain-of-holomorphy characterization of univalent envelopes of holomorphy.** Over a
finite-dimensional complex normed space `E`, for a nonempty set `G ⊆ E`, a set `Ω ⊆ E` is the
univalent envelope of holomorphy of `G` if and only if `G` and `Ω` are open, `G ⊆ Ω`, `Ω` is
connected and a domain of holomorphy, and every holomorphic function on `G` extends holomorphically
to `Ω`. -/
theorem isUnivalentEnvelopeOfHolomorphy_iff [FiniteDimensional ℂ E] {G Ω : Set E}
    (hG_ne : G.Nonempty) :
    IsUnivalentEnvelopeOfHolomorphy G Ω ↔
      IsOpen G ∧ IsOpen Ω ∧ G ⊆ Ω ∧ IsConnected Ω ∧ IsDomainOfHolomorphy Ω ∧
        ∀ f : E → ℂ, DifferentiableOn ℂ f G →
          ∃ F : E → ℂ, DifferentiableOn ℂ F Ω ∧ Set.EqOn F f G := by
  constructor
  · intro h
    have hG_open := h.isOpen_left; have hΩ_open := h.isOpen_right
    have hsub := h.subset; have hΩ_conn := h.isConnected; have henv := h.isEnvelopeOfHolomorphy
    have hext_fn : ∀ f : E → ℂ, DifferentiableOn ℂ f G →
        ∃ F : E → ℂ, DifferentiableOn ℂ F Ω ∧ Set.EqOn F f G := fun f hf ↦ by
      obtain ⟨F₀, hF₀_diff, hF₀_eq⟩ := henv.isHolomorphicExtension.exists_extension
        (mdifferentiable_comp_subtype_val (U := ⟨G, hG_open⟩) hf)
      obtain ⟨F, hF_diff, hF_val⟩ := exists_differentiableOn_of_mdifferentiable_opens hF₀_diff
      exact ⟨F, hF_diff, fun z hz ↦ (hF_val ⟨z, hsub hz⟩).trans (hF₀_eq ⟨z, hz⟩)⟩
    refine ⟨hG_open, hΩ_open, hsub, hΩ_conn, ?_, hext_fn⟩
    rw [isDomainOfHolomorphy_iff]
    refine ⟨hΩ_open, fun U₁ U₂ hU₁_open hU₂_open ⟨z₁, hz₁_U₁⟩ hU₁_sub hU₂_conn hU₂_not_sub ↦ ?_⟩
    by_contra hno; push Not at hno
    have hz₁_inter : z₁ ∈ Ω ∩ U₂ := hU₁_sub hz₁_U₁
    let W : Set E := connectedComponentIn (Ω ∩ U₂) z₁
    have hW_open : IsOpen W := (hΩ_open.inter hU₂_open).connectedComponentIn
    have hW_conn : IsConnected W := isConnected_connectedComponentIn_iff.mpr hz₁_inter
    have hW_sub : W ⊆ Ω ∩ U₂ := connectedComponentIn_subset (Ω ∩ U₂) z₁
    have hW_sep : ∀ z ∈ (Ω ∩ U₂) \ W, ∃ W', IsOpen W' ∧ z ∈ W' ∧ Disjoint W' W :=
      fun z ⟨hz_inter, hz_notW⟩ ↦
        ⟨connectedComponentIn (Ω ∩ U₂) z, (hΩ_open.inter hU₂_open).connectedComponentIn,
          mem_connectedComponentIn hz_inter, Set.disjoint_left.mpr fun _ hyz hyW ↦ by
            have heq : connectedComponentIn (Ω ∩ U₂) z = W :=
              (connectedComponentIn_eq hyz).trans (connectedComponentIn_eq hyW).symm
            exact hz_notW (heq ▸ mem_connectedComponentIn hz_inter)⟩
    let x₀ : GlueSpace Ω U₂ W := glueInl ⟨z₁, hz₁_inter.1⟩
    let _ : T2Space (GlueSpace Ω U₂ W) := glueSpace_t2Space hΩ_open hU₂_open hW_open hW_sep
    let _ : ConnectedSpace (GlueSpace Ω U₂ W) :=
      glueSpace_connectedSpace hΩ_conn hU₂_conn hW_conn.nonempty hW_sub
    let _ : ChartedSpace E (GlueSpace Ω U₂ W) := glueChartedSpace hΩ_open hU₂_open hW_open x₀
    let _ : IsManifold 𝓘(ℂ, E) 1 (GlueSpace Ω U₂ W) :=
      glueSpace_isManifold hΩ_open hU₂_open hW_open x₀
    let G' : TopologicalSpace.Opens E := ⟨G, hG_open⟩
    let α : G' → GlueSpace Ω U₂ W := fun z ↦ glueInl ⟨z.1, hsub z.2⟩
    have hglue_ext : IsHolomorphicExtension G' (@glueProj E Ω U₂ W) α := by
      refine isHolomorphicExtension_iff.mpr ⟨glueSpace_isRiemannDomain hΩ_open hU₂_open hW_open x₀,
        isRiemannDomainMorphism_iff.mpr
          ⟨glueSpace_mdifferentiable_alpha hΩ_open hU₂_open hW_open x₀ hsub, fun _ ↦ rfl⟩,
        fun f hf ↦ ?_⟩
      obtain ⟨f₀, hf₀_diff, hf₀_val⟩ := exists_differentiableOn_of_mdifferentiable_opens hf
      obtain ⟨f₁, hf₁_diff, hf₁_eq⟩ := hext_fn f₀ hf₀_diff
      obtain ⟨g, hg_diff, hg_eq⟩ := hno f₁ hf₁_diff
      have hagree_W : Set.EqOn f₁ g W :=
        ((hf₁_diff.mono (hW_sub.trans inter_subset_left)).analyticOnNhd_of_finiteDimensional
            hW_open).eqOn_of_preconnected_of_eventuallyEq
          ((hg_diff.mono (hW_sub.trans inter_subset_right)).analyticOnNhd_of_finiteDimensional
            hW_open) hW_conn.isPreconnected (mem_connectedComponentIn hz₁_inter)
          (Filter.eventuallyEq_of_mem (hU₁_open.mem_nhds hz₁_U₁) hg_eq)
      obtain ⟨F, hF_diff, hF_inl, -⟩ :=
        glueSpace_mdifferentiable_lift hΩ_open hU₂_open hW_open x₀ hf₁_diff hg_diff hagree_W
      exact ⟨F, hF_diff, fun z ↦ (hF_inl ⟨z.1, hsub z.2⟩).trans ((hf₁_eq z.2).trans (hf₀_val z))⟩
    obtain ⟨Φ, ⟨hΦ_mor, -⟩, -⟩ := henv.existsUnique_morphism hglue_ext
    obtain ⟨z₂, hz₂_U₂, hz₂_notΩ⟩ := not_subset.mp hU₂_not_sub
    have hval : (Φ (glueInr ⟨z₂, hz₂_U₂⟩)).1 = z₂ := hΦ_mor.proj_apply (glueInr ⟨z₂, hz₂_U₂⟩)
    exact hz₂_notΩ (hval ▸ (Φ (glueInr ⟨z₂, hz₂_U₂⟩)).2)
  · rintro ⟨hG_open, hΩ_open, hsub, hΩ_conn, hΩ_dom, hext_fn⟩
    let G' : TopologicalSpace.Opens E := ⟨G, hG_open⟩
    let Ω' : TopologicalSpace.Opens E := ⟨Ω, hΩ_open⟩
    refine ⟨hG_open, hΩ_open, hsub, isEnvelopeOfHolomorphy_iff.mpr
      ⟨inferInstance, isConnected_iff_connectedSpace.mp hΩ_conn, inferInstance, ?_, ?_⟩⟩
    · refine isHolomorphicExtension_iff.mpr ⟨?_,
        isRiemannDomainMorphism_iff.mpr
          ⟨mdifferentiable_set_inclusion (G := G') (Ω := Ω') hsub, fun _ ↦ rfl⟩,
        fun f hf ↦ ?_⟩
      · exact (Subtype.range_coe (s := (Ω' : Set E))).symm ▸
          (isProperRiemannDomain_subtype_val Ω').isRiemannDomain
      · obtain ⟨f₀, hf₀_diff, hf₀_val⟩ := exists_differentiableOn_of_mdifferentiable_opens hf
        obtain ⟨F₀, hF₀_diff, hF₀_eq⟩ := hext_fn f₀ hf₀_diff
        exact ⟨fun z : Ω' ↦ F₀ z.1, mdifferentiable_comp_subtype_val hF₀_diff,
          fun z ↦ (hF₀_eq z.2).trans (hf₀_val z)⟩
    · intro X _ _ _ _ _ p α hext
      have hrange : ∀ x : X, p x ∈ Ω :=
        range_subset_of_isDomainOfHolomorphy hG_ne hsub hΩ_dom hext
      refine ⟨fun x ↦ ⟨p x, hrange x⟩, ⟨isRiemannDomainMorphism_iff.mpr
          ⟨mdifferentiable_subtype_mk_opens hext.isRiemannDomain.mdifferentiable hrange,
            fun _ ↦ rfl⟩,
        fun z ↦ Subtype.ext (hext.isRiemannDomainMorphism.proj_apply z)⟩,
        fun Ψ ⟨hΨ_mor, _⟩ ↦ funext fun x ↦ Subtype.ext (hΨ_mor.proj_apply x)⟩

end UnivalentCharacterization

/-! ### 4. Intersections, holomorphic real-part sublevel domains, and hollow-polydisc envelopes -/

section SublevelAndShellEnvelope

/-- **Finite intersections of domains of holomorphy.** The intersection of two domains of
holomorphy in a complex normed space `E` is a domain of holomorphy. -/
theorem isDomainOfHolomorphy_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω₁ Ω₂ : Set E} (h₁ : IsDomainOfHolomorphy Ω₁) (h₂ : IsDomainOfHolomorphy Ω₂) :
    IsDomainOfHolomorphy (Ω₁ ∩ Ω₂) := by
  rw [isDomainOfHolomorphy_iff]
  refine ⟨h₁.isOpen.inter h₂.isOpen, fun U₁ U₂ hU₁ hU₂ hne hsub hconn hnot ↦ ?_⟩
  rw [Set.subset_inter_iff, not_and_or] at hnot
  rcases hnot with hnot₁ | hnot₂
  · obtain ⟨f, hf, hnoext⟩ := (isDomainOfHolomorphy_iff.mp h₁).2 U₁ U₂ hU₁ hU₂ hne
      (hsub.trans (Set.inter_subset_inter_left U₂ Set.inter_subset_left)) hconn hnot₁
    exact ⟨f, hf.mono Set.inter_subset_left, hnoext⟩
  · obtain ⟨f, hf, hnoext⟩ := (isDomainOfHolomorphy_iff.mp h₂).2 U₁ U₂ hU₁ hU₂ hne
      (hsub.trans (Set.inter_subset_inter_left U₂ Set.inter_subset_right)) hconn hnot₂
    exact ⟨f, hf.mono Set.inter_subset_right, hnoext⟩

private lemma isPlurisubharmonicOn_inv_sub_re {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Φ : E → ℂ} (hΦ : Differentiable ℂ Φ) (c : ℝ) :
    let Ω : Set E := {z : E | (Φ z).re < c}
    ContinuousOn (fun z : E ↦ (c - (Φ z).re)⁻¹) Ω ∧
      IsPlurisubharmonicOn (fun z : E ↦ (((c - (Φ z).re)⁻¹ : ℝ) : EReal)) Ω := by
  intro Ω
  have hre_cont : Continuous fun z : E ↦ (Φ z).re := Complex.continuous_re.comp hΦ.continuous
  have hpos : ∀ z ∈ Ω, 0 < c - (Φ z).re := fun z hz ↦ sub_pos.mpr hz
  have hcont : ContinuousOn (fun z : E ↦ (c - (Φ z).re)⁻¹) Ω :=
    (continuous_const.sub hre_cont).continuousOn.inv₀ fun z hz ↦ (hpos z hz).ne'
  have hre_psh : IsPlurisubharmonicOn (fun z : E ↦ (((Φ z).re : ℝ) : EReal)) Set.univ := by
    refine (isPlurisubharmonicOn_log_ofReal_norm isOpen_univ
      (Complex.differentiable_exp.comp hΦ).differentiableOn).congr fun z _ ↦ ?_
    simp only [Function.comp_apply, Complex.norm_exp, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
      Real.log_exp]
  refine ⟨hcont, (isPlurisubharmonicOn_coe_iff hcont).mpr fun z hz v hD ↦ ?_⟩
  let u : ℂ → ℝ := fun ζ ↦ (Φ (z + ζ • v)).re; let t₀ : ℝ := c - (Φ z).re
  have ht₀ : 0 < t₀ := hpos z hz; have hu_cont : Continuous u := hre_cont.comp (by fun_prop)
  have hu_le : (Φ z).re ≤ Real.circleAverage u 0 1 :=
    hre_psh.le_circleAverage hre_cont.continuousOn (mem_univ z) (subset_univ _)
  have hu_int : CircleIntegrable u 0 1 := hu_cont.continuousOn.circleIntegrable'
  have hmul_int : CircleIntegrable (fun ζ : ℂ ↦ (t₀ ^ 2)⁻¹ * (u ζ - (Φ z).re)) 0 1 :=
    (continuous_const.mul (hu_cont.sub continuous_const)).continuousOn.circleIntegrable'
  have hinv_int : CircleIntegrable (fun ζ : ℂ ↦ (c - u ζ)⁻¹) 0 1 :=
    (hcont.comp (by fun_prop) fun ζ hζ ↦
      hD ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩).circleIntegrable'
  have hlin_int : CircleIntegrable (fun ζ : ℂ ↦ t₀⁻¹ + (t₀ ^ 2)⁻¹ * (u ζ - (Φ z).re)) 0 1 :=
    continuousOn_const.circleIntegrable'.add hmul_int
  have havg_mono := Real.circleAverage_mono hlin_int hinv_int fun ζ hζ ↦ by
    have ht : 0 < c - u ζ := hpos _ (hD ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩)
    have hdiff : (c - u ζ)⁻¹ - (t₀⁻¹ + (t₀ ^ 2)⁻¹ * (u ζ - (Φ z).re)) =
        (c - u ζ - t₀) ^ 2 / ((c - u ζ) * t₀ ^ 2) := by
      have hsub : u ζ - (Φ z).re = -(c - u ζ - t₀) := by dsimp [t₀]; ring
      rw [hsub]; field_simp [ht.ne', ht₀.ne']; ring
    linarith [div_nonneg (sq_nonneg (c - u ζ - t₀)) (mul_pos ht (pow_pos ht₀ 2)).le]
  have h1 := Real.circleAverage_add (f₁ := fun _ : ℂ ↦ t₀⁻¹)
    (f₂ := fun ζ : ℂ ↦ (t₀ ^ 2)⁻¹ * (u ζ - (Φ z).re)) continuousOn_const.circleIntegrable' hmul_int
  have h2 := Real.circleAverage_sub (f₁ := u) (f₂ := fun _ : ℂ ↦ (Φ z).re)
    hu_int continuousOn_const.circleIntegrable'
  have hsmul : Real.circleAverage (fun ζ : ℂ ↦ (t₀ ^ 2)⁻¹ * (u ζ - (Φ z).re)) 0 1 =
      (t₀ ^ 2)⁻¹ * Real.circleAverage (fun ζ : ℂ ↦ u ζ - (Φ z).re) 0 1 := by
    simpa only [smul_eq_mul] using Real.circleAverage_fun_smul
      (a := (t₀ ^ 2)⁻¹) (f := fun ζ : ℂ ↦ u ζ - (Φ z).re) (c := 0) (R := 1)
  have havg_eq : Real.circleAverage (fun ζ ↦ t₀⁻¹ + (t₀ ^ 2)⁻¹ * (u ζ - (Φ z).re)) 0 1 =
      t₀⁻¹ + (t₀ ^ 2)⁻¹ * (Real.circleAverage u 0 1 - (Φ z).re) := by
    change Real.circleAverage ((fun _ : ℂ ↦ t₀⁻¹) + fun ζ ↦ (t₀ ^ 2)⁻¹ * (u ζ - (Φ z).re)) 0 1 = _
    rw [h1, Real.circleAverage_const, hsmul,
      show Real.circleAverage (fun ζ : ℂ ↦ u ζ - (Φ z).re) 0 1 =
        Real.circleAverage u 0 1 - Real.circleAverage (fun _ : ℂ ↦ (Φ z).re) 0 1 from h2,
      Real.circleAverage_const]
  rw [havg_eq] at havg_mono
  exact (le_add_of_nonneg_right
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg t₀)) (sub_nonneg.mpr hu_le))).trans havg_mono

section SublevelFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Holomorphic real-part sublevel domains are domains of holomorphy.** For an entire function
`Φ : E → ℂ` on a finite-dimensional complex normed space `E` and any `c : ℝ`, the open sublevel set
`{z : E | (Φ z).re < c}` is a domain of holomorphy. -/
theorem isDomainOfHolomorphy_re_lt {Φ : E → ℂ} (hΦ : Differentiable ℂ Φ) (c : ℝ) :
    IsDomainOfHolomorphy {z : E | (Φ z).re < c} := by
  let Ω : Set E := {z : E | (Φ z).re < c}
  have hre_cont : Continuous fun z : E ↦ (Φ z).re := Complex.continuous_re.comp hΦ.continuous
  rw [isDomainOfHolomorphy_iff]
  refine ⟨isOpen_lt hre_cont continuous_const, fun U₁ U₂ hU₁ hU₂ ⟨z₁, hz₁⟩ hsub hconn hnot ↦ ?_⟩
  obtain ⟨z₂, hz₂_U₂, hz₂_notΩ⟩ := not_subset.mp hnot
  obtain ⟨p, hp_U₂, hp_eq⟩ := hconn.isPreconnected.intermediate_value (hsub hz₁).2 hz₂_U₂
    hre_cont.continuousOn ⟨(show (Φ z₁).re < c from (hsub hz₁).1).le, not_lt.mp hz₂_notΩ⟩
  have hne : ∀ z ∈ Ω, Φ z - Φ p ≠ 0 := fun z hz h0 ↦
    (show (Φ z).re < c from hz).ne ((congrArg Complex.re (sub_eq_zero.mp h0)).trans hp_eq)
  refine ⟨fun z ↦ (Φ z - Φ p)⁻¹, (hΦ.sub_const (Φ p)).differentiableOn.inv hne,
    fun g hg heq ↦ ?_⟩
  let h : E → ℂ := fun z ↦ (Φ z - Φ p) * g z - 1
  have hh_an : AnalyticOnNhd ℂ h U₂ :=
    (((hΦ.sub_const (Φ p)).differentiableOn.mul hg).sub
      (differentiableOn_const 1)).analyticOnNhd_of_finiteDimensional hU₂
  have hh_ev : h =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [hU₁.mem_nhds hz₁] with z hz
    simp only [h, Pi.zero_apply, ← heq hz, mul_inv_cancel₀ (hne z (hsub hz).1), sub_self]
  have hp0 := hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconn.isPreconnected (hsub hz₁).2 hh_ev hp_U₂
  simp [h] at hp0

/-- **Holomorphic real-part superlevel domains are domains of holomorphy.** For an entire function
`Φ : E → ℂ` on a finite-dimensional complex normed space `E` and any `c : ℝ`, the open superlevel
set `{z : E | c < (Φ z).re}` is a domain of holomorphy. -/
theorem isDomainOfHolomorphy_lt_re {Φ : E → ℂ} (hΦ : Differentiable ℂ Φ) (c : ℝ) :
    IsDomainOfHolomorphy {z : E | c < (Φ z).re} := by
  have heq : {z : E | c < (Φ z).re} = {z : E | ((-Φ) z).re < -c} := by ext z; simp [neg_lt_neg_iff]
  rw [heq]; exact isDomainOfHolomorphy_re_lt hΦ.neg (-c)

/-- **Holomorphic real-part sublevel domains are pseudoconvex.** For an entire function `Φ : E → ℂ`
on a finite-dimensional complex normed space `E` and any `c : ℝ`, the open sublevel set
`{z : E | (Φ z).re < c}` is pseudoconvex. -/
theorem isPseudoconvex_re_lt {Φ : E → ℂ} (hΦ : Differentiable ℂ Φ) (c : ℝ) :
    IsPseudoconvex {z : E | (Φ z).re < c} := by
  let Ω : Set E := {z : E | (Φ z).re < c}
  have hre_cont : Continuous fun z : E ↦ (Φ z).re := Complex.continuous_re.comp hΦ.continuous
  obtain ⟨-, ψ₀, hψ₀_cont, hψ₀_psh, hψ₀_exh⟩ :=
    isPseudoconvex_iff.mp (isPseudoconvex_univ (V := E))
  obtain ⟨hψ₁_cont, hψ₁_psh⟩ := isPlurisubharmonicOn_inv_sub_re hΦ c
  rw [isPseudoconvex_iff]
  refine ⟨isOpen_lt hre_cont continuous_const, fun z ↦ max (ψ₀ z) ((c - (Φ z).re)⁻¹),
    (hψ₀_cont.mono (subset_univ Ω)).sup hψ₁_cont,
    ((hψ₀_psh.mono (subset_univ Ω)).max hψ₁_psh).congr fun _ _ ↦
      (EReal.coe_strictMono.monotone.map_max).symm, fun M ↦ ?_⟩
  have hsplit : {z ∈ Ω | max (ψ₀ z) ((c - (Φ z).re)⁻¹) ≤ M} =
      {z ∈ (Set.univ : Set E) | ψ₀ z ≤ M} ∩ {z ∈ Ω | (c - (Φ z).re)⁻¹ ≤ M} := by
    ext z; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_univ, true_and, max_le_iff]; tauto
  rw [hsplit]; refine (hψ₀_exh M).inter_right ?_
  by_cases hM : 0 < M
  · have heq : {z ∈ Ω | (c - (Φ z).re)⁻¹ ≤ M} = {z : E | (Φ z).re ≤ c - M⁻¹} := by
      ext z; simp only [Set.mem_ofPred_eq, Ω]
      refine ⟨fun ⟨hz, hle⟩ ↦ by linarith [(inv_le_comm₀ hM (sub_pos.mpr hz)).mpr hle],
        fun hle ↦ ⟨by linarith [inv_pos.mpr hM],
          (inv_le_comm₀ hM (by linarith [inv_pos.mpr hM])).mp (by linarith)⟩⟩
    rw [heq]; exact isClosed_Iic.preimage hre_cont
  · rw [show {z ∈ Ω | (c - (Φ z).re)⁻¹ ≤ M} = ∅ from eq_empty_of_forall_notMem fun z ⟨hz, hle⟩ ↦
      hM ((inv_pos.mpr (sub_pos.mpr hz)).trans_le hle)]
    exact isClosed_empty

/-- **Holomorphic real-part superlevel domains are pseudoconvex.** For an entire function
`Φ : E → ℂ` on a finite-dimensional complex normed space `E` and any `c : ℝ`, the open superlevel
set `{z : E | c < (Φ z).re}` is pseudoconvex. -/
theorem isPseudoconvex_lt_re {Φ : E → ℂ} (hΦ : Differentiable ℂ Φ) (c : ℝ) :
    IsPseudoconvex {z : E | c < (Φ z).re} := by
  have heq : {z : E | c < (Φ z).re} = {z : E | ((-Φ) z).re < -c} := by ext z; simp [neg_lt_neg_iff]
  rw [heq]; exact isPseudoconvex_re_lt hΦ.neg (-c)

end SublevelFiniteDim

/-- **Hollow-polydisc univalent envelope witness.** For `2 ≤ n` and `0 < r < R`, the open polydisc
`∏ j : Fin n, Metric.ball (0 : ℂ) R` is the univalent envelope of holomorphy of the hollow polydisc
`(∏ j, Metric.ball (0 : ℂ) R) \ (∏ j, Metric.closedBall (0 : ℂ) r)`. -/
theorem isUnivalentEnvelopeOfHolomorphy_hollow_polydisc {n : ℕ} (hn : 2 ≤ n)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    IsUnivalentEnvelopeOfHolomorphy
      ((Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) R) \
        (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) r))
      (Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) R) := by
  let ΔR : Set (Fin n → ℂ) := Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) R
  let Δcl : Set (Fin n → ℂ) := Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) r
  have hΔR_open : IsOpen ΔR := isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hΔcl_closed : IsClosed Δcl := isClosed_set_pi fun _ _ ↦ Metric.isClosed_closedBall
  have hG_conn : IsConnected (ΔR \ Δcl) :=
    isConnected_pi_ball_diff_pi_closedBall (by omega) (fun _ ↦ hr.le) (fun _ ↦ hrR)
  have hΔR_conv : Convex ℝ ΔR := convex_pi fun _ _ ↦ convex_ball (0 : ℂ) R
  rw [isUnivalentEnvelopeOfHolomorphy_iff hG_conn.nonempty]
  refine ⟨hΔR_open.sdiff hΔcl_closed, hΔR_open, Set.sdiff_subset,
    hΔR_conv.isConnected ⟨0, mem_univ_pi.mpr fun _ ↦ Metric.mem_ball_self (hr.trans hrR)⟩,
    isDomainOfHolomorphy_of_isOpen_of_convex hΔR_open hΔR_conv, fun f hf ↦ ?_⟩
  obtain ⟨F, hF_diff, hF_eq, -⟩ := exists_differentiableOn_eqOn_sdiff hn hΔR_open
    (fun _ ↦ hr.le) (fun _ ↦ hrR) Subset.rfl hΔcl_closed Subset.rfl hG_conn hf
  exact ⟨F, hF_diff, hF_eq⟩

/-- **Non-self-envelope witness for hollow polydiscs.** For `2 ≤ n` and `0 < r < R`, the hollow
polydisc `(∏ j, Metric.ball (0 : ℂ) R) \ (∏ j, Metric.closedBall (0 : ℂ) r)` is not its own
univalent envelope of holomorphy. -/
theorem not_isUnivalentEnvelopeOfHolomorphy_hollow_polydisc_self {n : ℕ} (hn : 2 ≤ n)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ¬ IsUnivalentEnvelopeOfHolomorphy
      ((Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) R) \
        (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) r))
      ((Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) R) \
        (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) r)) := fun hself ↦ by
  have h0_mem : (0 : Fin n → ℂ) ∈ Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) R :=
    mem_univ_pi.mpr fun _ ↦ Metric.mem_ball_self (hr.trans hrR)
  rw [← hself.eq_of_isUnivalentEnvelopeOfHolomorphy
    (isUnivalentEnvelopeOfHolomorphy_hollow_polydisc hn hr hrR)] at h0_mem
  exact h0_mem.2 (mem_univ_pi.mpr fun _ ↦ Metric.mem_closedBall_self hr.le)

end SublevelAndShellEnvelope

end Complex

