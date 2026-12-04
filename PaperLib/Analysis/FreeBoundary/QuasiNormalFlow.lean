/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.FreeBoundary.BoundaryHolder
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.HolderSpaces
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Quasi-normal vector fields, tubular strips, and space-time Banach norms

This module develops reusable geometric and functional-analytic infrastructure for
quasi-normal parameterizations of moving hypersurfaces and free-boundary flows:

* `FreeBoundary.IsQuasiNormalField`: a transverse unit vector field along `frontier ω`
  admitting a `C^{2,α}` extension on the ambient bounding ball of an enclosing domain `D`
  and vanishing on an open neighborhood of `frontier D`, together with compactness-based
  uniform positivity of the inner product with the outward unit normal.
* `FreeBoundary.quasiNormalMap`, `FreeBoundary.quasiNormalStrip`,
  `FreeBoundary.quasiNormalOpenStrip`, `FreeBoundary.quasiNormalGraphSurface`,
  `FreeBoundary.quasiNormalMovingBoundary`, and `FreeBoundary.normalVelocityOfGraph`:
  universe-polymorphic tubular maps, closed/open strips, graph hypersurfaces, space-time
  moving boundaries, and normal velocities along a quasi-normal vector field.
* `FreeBoundary.spaceTimeC0Norm`, `FreeBoundary.spaceTimePairNorm`,
  `FreeBoundary.MemSpaceTimeC0C1`, and `FreeBoundary.spaceTimeC0C1Norm`:
  universe-polymorphic supremum norms and `C⁰([a,b]; X) ∩ C¹([a,b]; Y)` regularity on
  arbitrary normed spaces.
* `FreeBoundary.exists_isQuasiNormalField_concentricBalls` and
  `FreeBoundary.not_isQuasiNormalField_zero`: a smooth radial witness on concentric balls
  and a non-degeneracy counterexample for the zero field.

All proofs rely solely on standard Lean axioms.
-/

public section

noncomputable section

namespace FreeBoundary

open Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

/-! ### Quasi-normal vector fields -/

section QuasiNormalField

/-- A vector field `N` on `ℝⁿ` is quasi-normal for an inner domain `ω` inside an enclosing
domain `D` at Hölder regularity `C^{2,α}` if:
1. `N` agrees along `frontier ω` with a `C^{2,α}` field on `domainBoundingOpen D`;
2. `N` vanishes on an open neighborhood of the outer boundary `frontier D`;
3. `N` has unit length and strictly positive inner product with the outward unit normal
   `c1OutwardNormal hn ω` at every point of `frontier ω`. -/
def IsQuasiNormalField {n : ℕ} (hn : 0 < n) (α : ℝ≥0)
    (D ω : Set (EuclideanSpace ℝ (Fin n)))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∃ NExt : PaperLib.PDE.DomainCkHolderSpace 2 α (TauCeti.PDE.domainBoundingOpen D)
      (EuclideanSpace ℝ (Fin n)),
      ∀ ξ ∈ frontier ω, N ξ = NExt.toAmbientFun ξ) ∧
  (∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ frontier D ⊆ U ∧ ∀ x ∈ U, N x = 0) ∧
  (∀ ξ ∈ frontier ω,
      ‖N ξ‖ = 1 ∧ 0 < ⟪N ξ, TauCeti.PDE.c1OutwardNormal hn ω ξ⟫_ℝ)

/-- Definitional unfolding of `IsQuasiNormalField`. -/
theorem isQuasiNormalField_def {n : ℕ} (hn : 0 < n) (α : ℝ≥0)
    (D ω : Set (EuclideanSpace ℝ (Fin n)))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsQuasiNormalField hn α D ω N =
      ((∃ NExt : PaperLib.PDE.DomainCkHolderSpace 2 α (TauCeti.PDE.domainBoundingOpen D)
          (EuclideanSpace ℝ (Fin n)),
          ∀ ξ ∈ frontier ω, N ξ = NExt.toAmbientFun ξ) ∧
       (∃ U : Set (EuclideanSpace ℝ (Fin n)),
          IsOpen U ∧ frontier D ⊆ U ∧ ∀ x ∈ U, N x = 0) ∧
       (∀ ξ ∈ frontier ω,
          ‖N ξ‖ = 1 ∧ 0 < ⟪N ξ, TauCeti.PDE.c1OutwardNormal hn ω ξ⟫_ℝ)) := by
  rfl

/-- Equivalence characterization of `IsQuasiNormalField`. -/
@[simp]
theorem isQuasiNormalField_iff {n : ℕ} (hn : 0 < n) (α : ℝ≥0)
    (D ω : Set (EuclideanSpace ℝ (Fin n)))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsQuasiNormalField hn α D ω N ↔
      (∃ NExt : PaperLib.PDE.DomainCkHolderSpace 2 α (TauCeti.PDE.domainBoundingOpen D)
          (EuclideanSpace ℝ (Fin n)),
          ∀ ξ ∈ frontier ω, N ξ = NExt.toAmbientFun ξ) ∧
      (∃ U : Set (EuclideanSpace ℝ (Fin n)),
          IsOpen U ∧ frontier D ⊆ U ∧ ∀ x ∈ U, N x = 0) ∧
      (∀ ξ ∈ frontier ω,
          ‖N ξ‖ = 1 ∧ 0 < ⟪N ξ, TauCeti.PDE.c1OutwardNormal hn ω ξ⟫_ℝ) := by
  exact Iff.rfl

/-- A quasi-normal field admits a `C^{2,α}` extension agreeing with it on `frontier ω`. -/
theorem IsQuasiNormalField.exists_c2Alpha_ext {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hN : IsQuasiNormalField hn α D ω N) :
    ∃ NExt : PaperLib.PDE.DomainCkHolderSpace 2 α (TauCeti.PDE.domainBoundingOpen D)
      (EuclideanSpace ℝ (Fin n)),
      ∀ ξ ∈ frontier ω, N ξ = NExt.toAmbientFun ξ :=
  hN.1

/-- A quasi-normal field vanishes on an open neighborhood of `frontier D`. -/
theorem IsQuasiNormalField.vanishes_near_outer {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hN : IsQuasiNormalField hn α D ω N) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ frontier D ⊆ U ∧ ∀ x ∈ U, N x = 0 :=
  hN.2.1

/-- A quasi-normal field has unit norm at every point of `frontier ω`. -/
theorem IsQuasiNormalField.norm_eq_one {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hN : IsQuasiNormalField hn α D ω N) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ frontier ω) :
    ‖N ξ‖ = 1 :=
  (hN.2.2 ξ hξ).1

/-- A quasi-normal field has strictly positive inner product with the outward unit normal
at every point of `frontier ω`. -/
theorem IsQuasiNormalField.inner_pos {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hN : IsQuasiNormalField hn α D ω N) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ frontier ω) :
    0 < ⟪N ξ, TauCeti.PDE.c1OutwardNormal hn ω ξ⟫_ℝ :=
  (hN.2.2 ξ hξ).2

/-- A quasi-normal field is continuous on `frontier ω` whenever `frontier ω` is contained in
the closure of `domainBoundingOpen D`. -/
theorem IsQuasiNormalField.continuousOn_frontier {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hN : IsQuasiNormalField hn α D ω N)
    (hsub : frontier ω ⊆
      closure (TauCeti.PDE.domainBoundingOpen D : Set (EuclideanSpace ℝ (Fin n)))) :
    ContinuousOn N (frontier ω) := by
  obtain ⟨NExt, hExt⟩ := hN.exists_c2Alpha_ext
  exact (NExt.continuousOn_closure.mono hsub).congr hExt

/-- A quasi-normal field is continuous on `frontier ω` whenever `D` is bounded and
`closure ω ⊆ D`. -/
theorem IsQuasiNormalField.continuousOn_frontier_of_subset {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hN : IsQuasiNormalField hn α D ω N)
    (hD : Bornology.IsBounded D) (hωD : closure ω ⊆ D) :
    ContinuousOn N (frontier ω) := by
  refine hN.continuousOn_frontier ?_
  calc frontier ω
      ⊆ closure ω := frontier_subset_closure
    _ ⊆ D := hωD
    _ ⊆ closure D := subset_closure
    _ ⊆ (TauCeti.PDE.domainBoundingOpen D : Set (EuclideanSpace ℝ (Fin n))) :=
        TauCeti.PDE.closure_subset_domainBoundingOpen hD
    _ ⊆ closure (TauCeti.PDE.domainBoundingOpen D : Set (EuclideanSpace ℝ (Fin n))) :=
        subset_closure

/-- Compactness of `frontier ω` yields a strictly positive uniform lower bound on the
transversality inner product `⟪N ξ, ν(ξ)⟫` along `frontier ω`. -/
theorem IsQuasiNormalField.exists_pos_lower_bound {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hω : TauCeti.PDE.IsC1Domain hn ω) (hD : Bornology.IsBounded D) (hωD : closure ω ⊆ D)
    (hne : (frontier ω).Nonempty) (hN : IsQuasiNormalField hn α D ω N) :
    ∃ νStar > 0, ∀ ξ ∈ frontier ω, νStar ≤ ⟪N ξ, TauCeti.PDE.c1OutwardNormal hn ω ξ⟫_ℝ := by
  have hcontN : ContinuousOn N (frontier ω) := hN.continuousOn_frontier_of_subset hD hωD
  have hcontν : ContinuousOn (TauCeti.PDE.c1OutwardNormal hn ω) (frontier ω) :=
    TauCeti.PDE.continuousOn_c1OutwardNormal hω
  have hcont : ContinuousOn (fun ξ ↦ ⟪N ξ, TauCeti.PDE.c1OutwardNormal hn ω ξ⟫_ℝ) (frontier ω) :=
    hcontN.inner hcontν
  obtain ⟨ξ₀, hξ₀, hmin⟩ := hω.isCompact_frontier.exists_isMinOn hne hcont
  refine ⟨⟪N ξ₀, TauCeti.PDE.c1OutwardNormal hn ω ξ₀⟫_ℝ, hN.inner_pos hξ₀, ?_⟩
  intro ξ hξ
  exact hmin hξ

end QuasiNormalField

/-! ### Tubular maps, strips, graph surfaces, moving boundaries, and normal velocity -/

section TubularGeometry

/-- Tubular displacement map `(ξ, r) ↦ ξ + r • N ξ` along a vector field `N`. -/
def quasiNormalMap {E : Type*} [Add E] [SMul ℝ E] (N : E → E) (ξ : E) (r : ℝ) : E :=
  ξ + r • N ξ

/-- Definitional unfolding of `quasiNormalMap`. -/
theorem quasiNormalMap_def {E : Type*} [Add E] [SMul ℝ E] (N : E → E) :
    quasiNormalMap N = fun ξ r ↦ ξ + r • N ξ := by
  rfl

/-- Evaluation of `quasiNormalMap`. -/
@[simp]
theorem quasiNormalMap_apply {E : Type*} [Add E] [SMul ℝ E] (N : E → E) (ξ : E) (r : ℝ) :
    quasiNormalMap N ξ r = ξ + r • N ξ := by
  rfl

/-- Zero normal displacement fixes the base point. -/
theorem quasiNormalMap_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (N : E → E) (ξ : E) :
    quasiNormalMap N ξ 0 = ξ := by
  simp [quasiNormalMap_apply]

/-- Closed tubular strip of half-width `ε` around `Γ` along the vector field `N`. -/
def quasiNormalStrip {E : Type*} [Add E] [SMul ℝ E] (Γ : Set E) (N : E → E) (ε : ℝ) : Set E :=
  {x | ∃ ξ ∈ Γ, ∃ r ∈ Set.Icc (-ε) ε, x = ξ + r • N ξ}

/-- Definitional unfolding of `quasiNormalStrip`. -/
theorem quasiNormalStrip_def {E : Type*} [Add E] [SMul ℝ E] (Γ : Set E) (N : E → E) (ε : ℝ) :
    quasiNormalStrip Γ N ε = {x | ∃ ξ ∈ Γ, ∃ r ∈ Set.Icc (-ε) ε, x = ξ + r • N ξ} := by
  rfl

/-- Membership characterization for `quasiNormalStrip`. -/
@[simp]
theorem mem_quasiNormalStrip_iff {E : Type*} [Add E] [SMul ℝ E]
    (Γ : Set E) (N : E → E) (ε : ℝ) {x : E} :
    x ∈ quasiNormalStrip Γ N ε ↔ ∃ ξ ∈ Γ, ∃ r ∈ Set.Icc (-ε) ε, x = ξ + r • N ξ := by
  exact Iff.rfl

/-- Every base surface `Γ` lies inside its closed tubular strip for any `ε ≥ 0`. -/
theorem subset_quasiNormalStrip_of_nonneg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Γ : Set E) (N : E → E) {ε : ℝ} (hε : 0 ≤ ε) :
    Γ ⊆ quasiNormalStrip Γ N ε := by
  intro ξ hξ
  exact ⟨ξ, hξ, 0, ⟨by linarith, hε⟩, by simp⟩

/-- Open tubular strip of half-width `ε` around `Γ` along the vector field `N`. -/
def quasiNormalOpenStrip {E : Type*} [Add E] [SMul ℝ E] (Γ : Set E) (N : E → E) (ε : ℝ) :
    Set E :=
  {x | ∃ ξ ∈ Γ, ∃ r ∈ Set.Ioo (-ε) ε, x = ξ + r • N ξ}

/-- Definitional unfolding of `quasiNormalOpenStrip`. -/
theorem quasiNormalOpenStrip_def {E : Type*} [Add E] [SMul ℝ E]
    (Γ : Set E) (N : E → E) (ε : ℝ) :
    quasiNormalOpenStrip Γ N ε = {x | ∃ ξ ∈ Γ, ∃ r ∈ Set.Ioo (-ε) ε, x = ξ + r • N ξ} := by
  rfl

/-- Membership characterization for `quasiNormalOpenStrip`. -/
@[simp]
theorem mem_quasiNormalOpenStrip_iff {E : Type*} [Add E] [SMul ℝ E]
    (Γ : Set E) (N : E → E) (ε : ℝ) {x : E} :
    x ∈ quasiNormalOpenStrip Γ N ε ↔ ∃ ξ ∈ Γ, ∃ r ∈ Set.Ioo (-ε) ε, x = ξ + r • N ξ := by
  exact Iff.rfl

/-- The open tubular strip is contained in the closed tubular strip of the same half-width. -/
theorem quasiNormalOpenStrip_subset_quasiNormalStrip {E : Type*} [Add E] [SMul ℝ E]
    (Γ : Set E) (N : E → E) (ε : ℝ) :
    quasiNormalOpenStrip Γ N ε ⊆ quasiNormalStrip Γ N ε := by
  rintro x ⟨ξ, hξ, r, hr, hx⟩
  exact ⟨ξ, hξ, r, Ioo_subset_Icc_self hr, hx⟩

/-- Every base surface `Γ` lies inside its open tubular strip for any `ε > 0`. -/
theorem subset_quasiNormalOpenStrip_of_pos {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Γ : Set E) (N : E → E) {ε : ℝ} (hε : 0 < ε) :
    Γ ⊆ quasiNormalOpenStrip Γ N ε := by
  intro ξ hξ
  exact ⟨ξ, hξ, 0, ⟨by linarith, hε⟩, by simp⟩

/-- Graph hypersurface `{ξ + ρ(ξ) • N(ξ) | ξ ∈ Γ}` over `Γ` along `N`. -/
def quasiNormalGraphSurface {E : Type*} [Add E] [SMul ℝ E]
    (Γ : Set E) (N : E → E) (ρ : E → ℝ) : Set E :=
  {x | ∃ ξ ∈ Γ, x = ξ + ρ ξ • N ξ}

/-- Definitional unfolding of `quasiNormalGraphSurface`. -/
theorem quasiNormalGraphSurface_def {E : Type*} [Add E] [SMul ℝ E]
    (Γ : Set E) (N : E → E) (ρ : E → ℝ) :
    quasiNormalGraphSurface Γ N ρ = {x | ∃ ξ ∈ Γ, x = ξ + ρ ξ • N ξ} := by
  rfl

/-- Membership characterization for `quasiNormalGraphSurface`. -/
@[simp]
theorem mem_quasiNormalGraphSurface_iff {E : Type*} [Add E] [SMul ℝ E]
    (Γ : Set E) (N : E → E) (ρ : E → ℝ) {x : E} :
    x ∈ quasiNormalGraphSurface Γ N ρ ↔ ∃ ξ ∈ Γ, x = ξ + ρ ξ • N ξ := by
  exact Iff.rfl

/-- The zero graph over `Γ` coincides with `Γ`. -/
@[simp]
theorem quasiNormalGraphSurface_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Γ : Set E) (N : E → E) :
    quasiNormalGraphSurface Γ N 0 = Γ := by
  ext x
  simp

/-- Space-time moving boundary `{(x, t) | t ∈ I ∧ x ∈ Γ_{ρ(t)}}` generated by a family
`ρ : ℝ → E → ℝ` over `Γ` along `N`. -/
def quasiNormalMovingBoundary {E : Type*} [Add E] [SMul ℝ E]
    (Γ : Set E) (N : E → E) (ρ : ℝ → E → ℝ) (I : Set ℝ) : Set (E × ℝ) :=
  {p | p.2 ∈ I ∧ p.1 ∈ quasiNormalGraphSurface Γ N (ρ p.2)}

/-- Definitional unfolding of `quasiNormalMovingBoundary`. -/
theorem quasiNormalMovingBoundary_def {E : Type*} [Add E] [SMul ℝ E]
    (Γ : Set E) (N : E → E) (ρ : ℝ → E → ℝ) (I : Set ℝ) :
    quasiNormalMovingBoundary Γ N ρ I =
      {p | p.2 ∈ I ∧ p.1 ∈ quasiNormalGraphSurface Γ N (ρ p.2)} := by
  rfl

/-- Membership characterization for `quasiNormalMovingBoundary`. -/
@[simp]
theorem mem_quasiNormalMovingBoundary_iff {E : Type*} [Add E] [SMul ℝ E]
    (Γ : Set E) (N : E → E) (ρ : ℝ → E → ℝ) (I : Set ℝ) {p : E × ℝ} :
    p ∈ quasiNormalMovingBoundary Γ N ρ I ↔
      p.2 ∈ I ∧ p.1 ∈ quasiNormalGraphSurface Γ N (ρ p.2) := by
  exact Iff.rfl

/-- Normal velocity `V_n(ξ) = ρ_t(ξ) * ⟪N(ξ), ν_t(ξ)⟫` of a graph evolving along `N` with
time derivative `ρ_t` and instantaneous unit normal `ν_t`. -/
def normalVelocityOfGraph {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N ν_t : E → E) (ρ_t : E → ℝ) (ξ : E) : ℝ :=
  ρ_t ξ * ⟪N ξ, ν_t ξ⟫_ℝ

/-- Definitional unfolding of `normalVelocityOfGraph`. -/
theorem normalVelocityOfGraph_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N ν_t : E → E) (ρ_t : E → ℝ) :
    normalVelocityOfGraph N ν_t ρ_t = fun ξ ↦ ρ_t ξ * ⟪N ξ, ν_t ξ⟫_ℝ := by
  rfl

/-- Pointwise evaluation of `normalVelocityOfGraph`. -/
@[simp]
theorem normalVelocityOfGraph_apply {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N ν_t : E → E) (ρ_t : E → ℝ) (ξ : E) :
    normalVelocityOfGraph N ν_t ρ_t ξ = ρ_t ξ * ⟪N ξ, ν_t ξ⟫_ℝ := by
  rfl

/-- A stationary graph (`ρ_t = 0`) has zero normal velocity. -/
theorem normalVelocityOfGraph_zero {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N ν_t : E → E) (ξ : E) :
    normalVelocityOfGraph N ν_t 0 ξ = 0 := by
  simp [normalVelocityOfGraph_apply]

end TubularGeometry

/-! ### Space-time Banach norms and `C⁰ ∩ C¹` regularity -/

section SpaceTimeNorms

/-- Supremum norm `sup_{τ ∈ [a, b]} ‖u(τ)‖` of a time-dependent curve `u : ℝ → X`. -/
def spaceTimeC0Norm {X : Type*} [SeminormedAddCommGroup X] (a b : ℝ) (u : ℝ → X) : ℝ :=
  sSup ((fun τ ↦ ‖u τ‖) '' Set.Icc a b)

/-- Definitional unfolding of `spaceTimeC0Norm`. -/
theorem spaceTimeC0Norm_def {X : Type*} [SeminormedAddCommGroup X] (a b : ℝ) (u : ℝ → X) :
    spaceTimeC0Norm a b u = sSup ((fun τ ↦ ‖u τ‖) '' Set.Icc a b) := by
  rfl

/-- The `C⁰([a, b]; X)` norm is always nonnegative. -/
theorem spaceTimeC0Norm_nonneg {X : Type*} [SeminormedAddCommGroup X] (a b : ℝ) (u : ℝ → X) :
    0 ≤ spaceTimeC0Norm a b u := by
  rw [spaceTimeC0Norm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨τ, _, rfl⟩
  exact norm_nonneg _

/-- Pointwise norm bound by `spaceTimeC0Norm` for a continuous curve on `[a, b]`. -/
theorem norm_le_spaceTimeC0Norm {X : Type*} [SeminormedAddCommGroup X] {a b : ℝ} {u : ℝ → X}
    (hu : ContinuousOn u (Set.Icc a b)) {τ : ℝ} (hτ : τ ∈ Set.Icc a b) :
    ‖u τ‖ ≤ spaceTimeC0Norm a b u := by
  rw [spaceTimeC0Norm_def]
  have hbdd : BddAbove ((fun s ↦ ‖u s‖) '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn hu)).bddAbove
  exact le_csSup hbdd ⟨τ, hτ, rfl⟩

/-- Upper bound for `spaceTimeC0Norm` from a uniform pointwise bound on `[a, b]` when `a ≤ b`. -/
theorem spaceTimeC0Norm_le {X : Type*} [SeminormedAddCommGroup X] {a b M : ℝ} {u : ℝ → X}
    (hab : a ≤ b) (hM : ∀ τ ∈ Set.Icc a b, ‖u τ‖ ≤ M) :
    spaceTimeC0Norm a b u ≤ M := by
  rw [spaceTimeC0Norm_def]
  refine csSup_le ((Set.nonempty_Icc.2 hab).image _) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact hM τ hτ

/-- The zero curve has zero `C⁰([a, b]; X)` norm. -/
@[simp]
theorem spaceTimeC0Norm_zero {X : Type*} [SeminormedAddCommGroup X] (a b : ℝ) :
    spaceTimeC0Norm a b (0 : ℝ → X) = 0 := by
  rw [spaceTimeC0Norm_def]
  by_cases hab : a ≤ b
  · have himg : (fun τ ↦ ‖(0 : ℝ → X) τ‖) '' Set.Icc a b = {0} := by
      ext y
      constructor
      · rintro ⟨τ, _, rfl⟩
        simp
      · rintro rfl
        exact ⟨a, Set.left_mem_Icc.2 hab, by simp⟩
    rw [himg, csSup_singleton]
  · have hemp : Set.Icc a b = ∅ := Set.Icc_eq_empty hab
    rw [hemp, Set.image_empty, Real.sSup_empty]

/-- Triangle inequality for `spaceTimeC0Norm` on continuous curves. -/
theorem spaceTimeC0Norm_add_le {X : Type*} [SeminormedAddCommGroup X] {a b : ℝ} {u v : ℝ → X}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b)) :
    spaceTimeC0Norm a b (u + v) ≤ spaceTimeC0Norm a b u + spaceTimeC0Norm a b v := by
  by_cases hab : a ≤ b
  · refine spaceTimeC0Norm_le hab fun τ hτ ↦ ?_
    exact (norm_add_le (u τ) (v τ)).trans
      (add_le_add (norm_le_spaceTimeC0Norm hu hτ) (norm_le_spaceTimeC0Norm hv hτ))
  · have hemp : Set.Icc a b = ∅ := Set.Icc_eq_empty hab
    simp [spaceTimeC0Norm_def, hemp]

/-- Positive homogeneity of `spaceTimeC0Norm` under real scalar multiplication. -/
theorem spaceTimeC0Norm_smul {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (a b c : ℝ) (u : ℝ → X) :
    spaceTimeC0Norm a b (c • u) = |c| * spaceTimeC0Norm a b u := by
  rw [spaceTimeC0Norm_def, spaceTimeC0Norm_def]
  have himg :
      (fun τ ↦ ‖(c • u) τ‖) '' Set.Icc a b =
        |c| • ((fun τ ↦ ‖u τ‖) '' Set.Icc a b) := by
    ext y
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨‖u τ‖, ⟨τ, hτ, rfl⟩, by simp [Pi.smul_apply, norm_smul]⟩
    · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
      exact ⟨τ, hτ, by simp [Pi.smul_apply, norm_smul]⟩
  rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

/-- Interval monotonicity of `spaceTimeC0Norm` for a curve continuous on `[a', b']`. -/
theorem spaceTimeC0Norm_mono_interval {X : Type*} [SeminormedAddCommGroup X]
    {a a' b b' : ℝ} {u : ℝ → X} (ha : a' ≤ a) (hb : b ≤ b')
    (hu : ContinuousOn u (Set.Icc a' b')) :
    spaceTimeC0Norm a b u ≤ spaceTimeC0Norm a' b' u := by
  by_cases hab : a ≤ b
  · refine spaceTimeC0Norm_le hab fun τ hτ ↦ ?_
    exact norm_le_spaceTimeC0Norm hu ⟨ha.trans hτ.1, hτ.2.trans hb⟩
  · have hemp : Set.Icc a b = ∅ := Set.Icc_eq_empty hab
    rw [spaceTimeC0Norm_def, hemp, Set.image_empty, Real.sSup_empty]
    exact spaceTimeC0Norm_nonneg a' b' u

/-- Product supremum norm `‖u‖_{C⁰([a,b]; X)} + ‖v‖_{C⁰([a,b]; Y)}` for a pair of curves. -/
def spaceTimePairNorm {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (a b : ℝ) (u : ℝ → X) (v : ℝ → Y) : ℝ :=
  spaceTimeC0Norm a b u + spaceTimeC0Norm a b v

/-- Definitional unfolding of `spaceTimePairNorm`. -/
theorem spaceTimePairNorm_def {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (a b : ℝ) (u : ℝ → X) (v : ℝ → Y) :
    spaceTimePairNorm a b u v = spaceTimeC0Norm a b u + spaceTimeC0Norm a b v := by
  rfl

/-- The pair norm is always nonnegative. -/
theorem spaceTimePairNorm_nonneg {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (a b : ℝ) (u : ℝ → X) (v : ℝ → Y) :
    0 ≤ spaceTimePairNorm a b u v :=
  add_nonneg (spaceTimeC0Norm_nonneg a b u) (spaceTimeC0Norm_nonneg a b v)

/-- The zero pair has zero `spaceTimePairNorm`. -/
@[simp]
theorem spaceTimePairNorm_zero {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (a b : ℝ) :
    spaceTimePairNorm a b (0 : ℝ → X) (0 : ℝ → Y) = 0 := by
  simp [spaceTimePairNorm_def]

/-- Triangle inequality for `spaceTimePairNorm`. -/
theorem spaceTimePairNorm_add_le {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {a b : ℝ} {u₁ u₂ : ℝ → X} {v₁ v₂ : ℝ → Y}
    (hu₁ : ContinuousOn u₁ (Set.Icc a b)) (hu₂ : ContinuousOn u₂ (Set.Icc a b))
    (hv₁ : ContinuousOn v₁ (Set.Icc a b)) (hv₂ : ContinuousOn v₂ (Set.Icc a b)) :
    spaceTimePairNorm a b (u₁ + u₂) (v₁ + v₂) ≤
      spaceTimePairNorm a b u₁ v₁ + spaceTimePairNorm a b u₂ v₂ := by
  rw [spaceTimePairNorm_def, spaceTimePairNorm_def, spaceTimePairNorm_def]
  have h1 := spaceTimeC0Norm_add_le hu₁ hu₂
  have h2 := spaceTimeC0Norm_add_le hv₁ hv₂
  linarith

/-- Positive homogeneity of `spaceTimePairNorm`. -/
theorem spaceTimePairNorm_smul {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (a b c : ℝ) (u : ℝ → X) (v : ℝ → Y) :
    spaceTimePairNorm a b (c • u) (c • v) = |c| * spaceTimePairNorm a b u v := by
  rw [spaceTimePairNorm_def, spaceTimePairNorm_def, spaceTimeC0Norm_smul, spaceTimeC0Norm_smul]
  ring

/-- Left-component domination by `spaceTimePairNorm`. -/
theorem le_spaceTimePairNorm_left {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (a b : ℝ) (u : ℝ → X) (v : ℝ → Y) :
    spaceTimeC0Norm a b u ≤ spaceTimePairNorm a b u v :=
  le_add_of_nonneg_right (spaceTimeC0Norm_nonneg a b v)

/-- Right-component domination by `spaceTimePairNorm`. -/
theorem le_spaceTimePairNorm_right {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (a b : ℝ) (u : ℝ → X) (v : ℝ → Y) :
    spaceTimeC0Norm a b v ≤ spaceTimePairNorm a b u v :=
  le_add_of_nonneg_left (spaceTimeC0Norm_nonneg a b u)

/-- Regularity predicate `ρ ∈ C⁰([a, b]; X) ∩ C¹([a, b]; Y)` with derivative `ρ_t` along a
continuous linear embedding `ι : X →L[ℝ] Y`. -/
def MemSpaceTimeC0C1 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a b : ℝ) (ι : X →L[ℝ] Y) (ρ : ℝ → X) (ρ_t : ℝ → Y) : Prop :=
  ContinuousOn ρ (Set.Icc a b) ∧
  ContinuousOn ρ_t (Set.Icc a b) ∧
  ∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun s ↦ ι (ρ s)) (ρ_t t) (Set.Icc a b) t

/-- Definitional unfolding of `MemSpaceTimeC0C1`. -/
theorem memSpaceTimeC0C1_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a b : ℝ) (ι : X →L[ℝ] Y) (ρ : ℝ → X) (ρ_t : ℝ → Y) :
    MemSpaceTimeC0C1 a b ι ρ ρ_t =
      (ContinuousOn ρ (Set.Icc a b) ∧
       ContinuousOn ρ_t (Set.Icc a b) ∧
       ∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun s ↦ ι (ρ s)) (ρ_t t) (Set.Icc a b) t) := by
  rfl

/-- Equivalence characterization of `MemSpaceTimeC0C1`. -/
@[simp]
theorem memSpaceTimeC0C1_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a b : ℝ) (ι : X →L[ℝ] Y) (ρ : ℝ → X) (ρ_t : ℝ → Y) :
    MemSpaceTimeC0C1 a b ι ρ ρ_t ↔
      ContinuousOn ρ (Set.Icc a b) ∧
      ContinuousOn ρ_t (Set.Icc a b) ∧
      ∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun s ↦ ι (ρ s)) (ρ_t t) (Set.Icc a b) t := by
  exact Iff.rfl

/-- The zero pair `(0, 0)` lies in `C⁰([a, b]; X) ∩ C¹([a, b]; Y)`. -/
theorem memSpaceTimeC0C1_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a b : ℝ) (ι : X →L[ℝ] Y) :
    MemSpaceTimeC0C1 a b ι 0 0 := by
  refine ⟨continuousOn_const, continuousOn_const, fun t _ ↦ ?_⟩
  have hfun : (fun s : ℝ ↦ ι ((0 : ℝ → X) s)) = fun _ ↦ (0 : Y) := by
    ext s
    simp
  rw [hfun]
  exact hasDerivWithinAt_const t (Set.Icc a b) (0 : Y)

/-- `MemSpaceTimeC0C1` is closed under addition. -/
theorem MemSpaceTimeC0C1.add {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b : ℝ} {ι : X →L[ℝ] Y}
    {ρ₁ ρ₂ : ℝ → X} {ρ₁_t ρ₂_t : ℝ → Y}
    (h₁ : MemSpaceTimeC0C1 a b ι ρ₁ ρ₁_t) (h₂ : MemSpaceTimeC0C1 a b ι ρ₂ ρ₂_t) :
    MemSpaceTimeC0C1 a b ι (ρ₁ + ρ₂) (ρ₁_t + ρ₂_t) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun t ht ↦ ?_⟩
  have hfun : (fun s : ℝ ↦ ι ((ρ₁ + ρ₂) s)) = fun s ↦ ι (ρ₁ s) + ι (ρ₂ s) := by
    ext s
    simp [map_add]
  rw [hfun]
  exact (h₁.2.2 t ht).add (h₂.2.2 t ht)

/-- `MemSpaceTimeC0C1` is closed under real scalar multiplication. -/
theorem MemSpaceTimeC0C1.smul {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b : ℝ} {ι : X →L[ℝ] Y}
    {ρ : ℝ → X} {ρ_t : ℝ → Y} (c : ℝ) (h : MemSpaceTimeC0C1 a b ι ρ ρ_t) :
    MemSpaceTimeC0C1 a b ι (c • ρ) (c • ρ_t) := by
  refine ⟨continuousOn_const.smul h.1, continuousOn_const.smul h.2.1, fun t ht ↦ ?_⟩
  have hfun : (fun s : ℝ ↦ ι ((c • ρ) s)) = fun s ↦ c • ι (ρ s) := by
    ext s
    simp [map_smul]
  rw [hfun]
  exact (h.2.2 t ht).const_smul c

/-- Restriction of `MemSpaceTimeC0C1` to a subinterval `[a, b] ⊆ [a', b']`. -/
theorem MemSpaceTimeC0C1.mono_interval {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a a' b b' : ℝ} {ι : X →L[ℝ] Y}
    {ρ : ℝ → X} {ρ_t : ℝ → Y} (ha : a' ≤ a) (hb : b ≤ b')
    (h : MemSpaceTimeC0C1 a' b' ι ρ ρ_t) :
    MemSpaceTimeC0C1 a b ι ρ ρ_t := by
  have hsub : Set.Icc a b ⊆ Set.Icc a' b' := Set.Icc_subset_Icc ha hb
  exact ⟨h.1.mono hsub, h.2.1.mono hsub, fun t ht ↦ (h.2.2 t (hsub ht)).mono hsub⟩

/-- Natural `C⁰([a, b]; X) ∩ C¹([a, b]; Y)` norm `‖ρ‖_{C⁰([a,b]; X)} + ‖ρ_t‖_{C⁰([a,b]; Y)}`. -/
def spaceTimeC0C1Norm {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (a b : ℝ) (ρ : ℝ → X) (ρ_t : ℝ → Y) : ℝ :=
  spaceTimeC0Norm a b ρ + spaceTimeC0Norm a b ρ_t

/-- Definitional unfolding of `spaceTimeC0C1Norm`. -/
theorem spaceTimeC0C1Norm_def {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (a b : ℝ) (ρ : ℝ → X) (ρ_t : ℝ → Y) :
    spaceTimeC0C1Norm a b ρ ρ_t = spaceTimeC0Norm a b ρ + spaceTimeC0Norm a b ρ_t := by
  rfl

/-- The `C⁰ ∩ C¹` space-time norm is always nonnegative. -/
theorem spaceTimeC0C1Norm_nonneg {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (a b : ℝ) (ρ : ℝ → X) (ρ_t : ℝ → Y) :
    0 ≤ spaceTimeC0C1Norm a b ρ ρ_t :=
  add_nonneg (spaceTimeC0Norm_nonneg a b ρ) (spaceTimeC0Norm_nonneg a b ρ_t)

/-- The zero pair has zero `spaceTimeC0C1Norm`. -/
@[simp]
theorem spaceTimeC0C1Norm_zero {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (a b : ℝ) :
    spaceTimeC0C1Norm a b (0 : ℝ → X) (0 : ℝ → Y) = 0 := by
  simp [spaceTimeC0C1Norm_def]

/-- Triangle inequality for `spaceTimeC0C1Norm`. -/
theorem spaceTimeC0C1Norm_add_le {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {a b : ℝ} {ρ₁ ρ₂ : ℝ → X} {ρ₁_t ρ₂_t : ℝ → Y}
    (hρ₁ : ContinuousOn ρ₁ (Set.Icc a b)) (hρ₂ : ContinuousOn ρ₂ (Set.Icc a b))
    (hρ₁_t : ContinuousOn ρ₁_t (Set.Icc a b)) (hρ₂_t : ContinuousOn ρ₂_t (Set.Icc a b)) :
    spaceTimeC0C1Norm a b (ρ₁ + ρ₂) (ρ₁_t + ρ₂_t) ≤
      spaceTimeC0C1Norm a b ρ₁ ρ₁_t + spaceTimeC0C1Norm a b ρ₂ ρ₂_t :=
  spaceTimePairNorm_add_le hρ₁ hρ₂ hρ₁_t hρ₂_t

/-- Positive homogeneity of `spaceTimeC0C1Norm`. -/
theorem spaceTimeC0C1Norm_smul {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (a b c : ℝ) (ρ : ℝ → X) (ρ_t : ℝ → Y) :
    spaceTimeC0C1Norm a b (c • ρ) (c • ρ_t) = |c| * spaceTimeC0C1Norm a b ρ ρ_t :=
  spaceTimePairNorm_smul a b c ρ ρ_t

/-- Interval monotonicity of `spaceTimeC0C1Norm`. -/
theorem spaceTimeC0C1Norm_mono_interval {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {a a' b b' : ℝ} {ρ : ℝ → X} {ρ_t : ℝ → Y}
    (ha : a' ≤ a) (hb : b ≤ b')
    (hρ : ContinuousOn ρ (Set.Icc a' b')) (hρ_t : ContinuousOn ρ_t (Set.Icc a' b')) :
    spaceTimeC0C1Norm a b ρ ρ_t ≤ spaceTimeC0C1Norm a' b' ρ ρ_t :=
  add_le_add (spaceTimeC0Norm_mono_interval ha hb hρ)
    (spaceTimeC0Norm_mono_interval ha hb hρ_t)

end SpaceTimeNorms

/-! ### Smooth radial witness and non-degeneracy counterexample -/

section Examples

private theorem norm_eq_of_mem_frontier_ball {E : Type*} [SeminormedAddCommGroup E] {r : ℝ}
    {x : E} (hx : x ∈ frontier (Metric.ball (0 : E) r)) :
    ‖x‖ = r := by
  have hcl : x ∈ Metric.closedBall (0 : E) r :=
    Metric.closure_ball_subset_closedBall hx.1
  have hnot : x ∉ Metric.ball (0 : E) r := by
    simpa [Metric.isOpen_ball.interior_eq] using hx.2
  rw [Metric.mem_closedBall, dist_zero_right] at hcl
  rw [Metric.mem_ball, dist_zero_right] at hnot
  linarith

private theorem exists_holderOnWith_iteratedFDeriv_of_contDiff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U)
    {g : E → F} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : ℕ)
    {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∃ K : ℝ≥0, HolderOnWith K α (_root_.iteratedFDeriv ℝ k g) U := by
  have hcomp : IsCompact (closure U) := hU_bdd.isCompact_closure
  have hcont_k : Continuous (_root_.iteratedFDeriv ℝ k g) :=
    hg.continuous_iteratedFDeriv (m := k) (by simp)
  have hcont_k1 : Continuous (_root_.iteratedFDeriv ℝ (k + 1) g) :=
    hg.continuous_iteratedFDeriv (m := k + 1) (by simp)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont_k.continuousOn
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont_k1.continuousOn
  have hlip : LipschitzOnWith (max C 0).toNNReal (_root_.iteratedFDeriv ℝ k g) U := by
    refine hU_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun x ↦ continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F
        (_root_.iteratedFDeriv ℝ (k + 1) g x))
      (fun x _ ↦ ?_) (fun x hx ↦ ?_)
    · have hdiff : DifferentiableAt ℝ (_root_.iteratedFDeriv ℝ k g) x :=
        hg.differentiable_iteratedFDeriv (m := k) (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top k)) x
      have hf := hdiff.hasFDerivAt
      rw [fderiv_iteratedFDeriv] at hf
      exact hf.hasFDerivWithinAt
    · have hnorm :
          ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F
            (_root_.iteratedFDeriv ℝ (k + 1) g x)‖ =
            ‖_root_.iteratedFDeriv ℝ (k + 1) g x‖ :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).norm_map _
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
      exact hnorm.trans_le ((hC x (subset_closure hx)).trans (le_max_left C 0))
  have hMnn : ∀ x ∈ U, ‖_root_.iteratedFDeriv ℝ k g x‖₊ ≤ (max M 0).toNNReal := fun x hx ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M 0)]
    exact (hM x (subset_closure hx)).trans (le_max_left M 0)
  exact ⟨_, PaperLib.PDE.holderOnWith_interpolate_of_le zero_lt_one hα1 hMnn hlip.holderOnWith⟩

/-- Concentric open Euclidean balls `B_r(0) ⊂ B_R(0)` (`0 < r < R`, `n ≥ 2`) admit a smooth
radial quasi-normal vector field for every Hölder exponent `0 < α ≤ 1`. -/
theorem exists_isQuasiNormalField_concentricBalls {n : ℕ} (hn : 2 ≤ n) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsQuasiNormalField (by omega) α
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) N := by
  set a : ℝ := r ^ 2
  set b : ℝ := (r ^ 2 + R ^ 2) / 2
  have ha_lt_b : a < b := by
    have hsq : r ^ 2 < R ^ 2 := by nlinarith
    dsimp [a, b]
    linarith
  have hb_lt_R2 : b < R ^ 2 := by
    have hsq : r ^ 2 < R ^ 2 := by nlinarith
    dsimp [b]
    linarith
  have hba_pos : 0 < b - a := sub_pos.2 ha_lt_b
  let χ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((b - s) / (b - a))
  let N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ χ (‖x‖ ^ 2) • (r⁻¹ • x)
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const (b - a))
  have hN_cd : ContDiff ℝ (⊤ : ℕ∞) N :=
    (hχ_cd.comp (contDiff_norm_sq ℝ)).smul (contDiff_id.const_smul r⁻¹)
  let B := TauCeti.PDE.domainBoundingOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)
  have hB_bdd : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin n))) :=
    TauCeti.PDE.domainBoundingOpen_isBounded _
  have hB_conv : Convex ℝ (B : Set (EuclideanSpace ℝ (Fin n))) :=
    TauCeti.PDE.domainBoundingOpen_convex _
  have hN_bdd : ∀ i ≤ 2, ∃ C, ∀ x ∈ (B : Set (EuclideanSpace ℝ (Fin n))),
      ‖_root_.iteratedFDeriv ℝ i N x‖ ≤ C := by
    intro i _
    have hcont : Continuous (_root_.iteratedFDeriv ℝ i N) :=
      hN_cd.continuous_iteratedFDeriv (m := i) (by simp)
    obtain ⟨C, hC⟩ := hB_bdd.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨C, fun x hx ↦ hC x (subset_closure hx)⟩
  obtain ⟨K, hHolder⟩ :=
    exists_holderOnWith_iteratedFDeriv_of_contDiff hB_bdd hB_conv hN_cd 2 hα1
  let NExt : PaperLib.PDE.DomainCkHolderSpace 2 α B (EuclideanSpace ℝ (Fin n)) :=
    PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn hB_conv N
      (hN_cd.of_le (by simp)).contDiffOn hN_bdd hα0 hHolder
  have hfr_sub_B :
      frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ⊆
        (B : Set (EuclideanSpace ℝ (Fin n))) := by
    intro ξ hξ
    have hnorm : ‖ξ‖ = r := norm_eq_of_mem_frontier_ball hξ
    have hmem_ballR : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [Metric.mem_ball, dist_zero_right, hnorm]
      exact hrR
    exact TauCeti.PDE.closure_subset_domainBoundingOpen Metric.isBounded_ball
      (subset_closure hmem_ballR)
  refine ⟨N, ?_, ?_, ?_⟩
  · refine ⟨NExt, fun ξ hξ ↦ ?_⟩
    have hξB : ξ ∈ (B : Set (EuclideanSpace ℝ (Fin n))) := hfr_sub_B hξ
    rw [NExt.toAmbientFun_of_mem (subset_closure hξB), NExt.toFun_eq_coe]
    symm
    exact PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn_apply_of_mem
      hB_conv N (hN_cd.of_le (by simp)).contDiffOn hN_bdd hα0 hHolder hξB
  · refine ⟨{x : EuclideanSpace ℝ (Fin n) | b < ‖x‖ ^ 2}, ?_, ?_, ?_⟩
    · exact isOpen_lt continuous_const (continuous_norm.pow 2)
    · intro x hx
      have hnorm : ‖x‖ = R := norm_eq_of_mem_frontier_ball hx
      simpa [hnorm] using hb_lt_R2
    · intro x hx
      have hle : (b - ‖x‖ ^ 2) / (b - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hx.out]) hba_pos.le
      have hχ0 : χ (‖x‖ ^ 2) = 0 := Real.smoothTransition.zero_of_nonpos hle
      simp [N, hχ0]
  · intro ξ hξ
    have hnorm : ‖ξ‖ = r := norm_eq_of_mem_frontier_ball hξ
    have hχ1 : χ (‖ξ‖ ^ 2) = 1 := by
      have harg : (b - ‖ξ‖ ^ 2) / (b - a) = 1 := by
        rw [hnorm]
        exact div_self hba_pos.ne'
      simp [χ, harg, Real.smoothTransition.one]
    have hNξ : N ξ = r⁻¹ • ξ := by
      simp [N, hχ1]
    have hnormN : ‖N ξ‖ = 1 := by
      rw [hNξ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), hnorm,
        inv_mul_cancel₀ hr.ne']
    have hν : TauCeti.PDE.c1OutwardNormal (by omega)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ξ = r⁻¹ • ξ := by
      simpa using TauCeti.PDE.c1OutwardNormal_ball (by omega)
        (0 : EuclideanSpace ℝ (Fin n)) hr hξ
    refine ⟨hnormN, ?_⟩
    rw [hν, ← hNξ, real_inner_self_eq_norm_sq, hnormN]
    norm_num

/-- The zero vector field is never quasi-normal on any positive-radius Euclidean ball. -/
theorem not_isQuasiNormalField_zero {n : ℕ} (hn : 0 < n) (α : ℝ≥0)
    (D : Set (EuclideanSpace ℝ (Fin n))) {r : ℝ} (hr : 0 < r) :
    ¬ IsQuasiNormalField hn α D (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) 0 := by
  intro hN
  let ξ : EuclideanSpace ℝ (Fin n) := r • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hnorm : ‖ξ‖ = r := by
    simp [ξ, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hξ : ξ ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
    refine ⟨?_, ?_⟩
    · rw [closure_ball (0 : EuclideanSpace ℝ (Fin n)) hr.ne', Metric.mem_closedBall,
        dist_zero_right, hnorm]
    · rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right, hnorm]
      exact lt_irrefl r
  have h1 : ‖(0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ξ‖ = 1 :=
    hN.norm_eq_one hξ
  simp at h1

end Examples

end FreeBoundary

end
