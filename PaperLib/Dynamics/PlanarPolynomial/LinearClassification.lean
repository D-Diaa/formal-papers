module

public import PaperLib.Dynamics.Hyperbolic.FlowLinearization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.LyapunovPerron.VectorField

/-!
# Planar Linear and Hyperbolic Equilibrium Classification

Canonical planar normal-form vector fields, local topological equivalence of planar differential
equations, qualitative phase-portrait and dynamical stability predicates (saddles, nodes, foci,
linear centers, cusps, saddle-nodes, and hyperbolic-elliptic sectors), unconditional pairwise
topological non-equivalence separations, the planar hyperbolic singular point classification, and
$C^n$ local stable and unstable manifold graph extraction via Lyapunov--Perron theory.

## Main declarations

- `Dynamics.stdSaddleField`, `Dynamics.stdAttractingNodeField`, `Dynamics.stdRepellingNodeField`,
  `Dynamics.stdAttractingFocusField`, `Dynamics.stdRepellingFocusField`,
  `Dynamics.stdCenterField`, `Dynamics.stdCuspField`, `Dynamics.stdSaddleNodeField`,
  `Dynamics.stdHyperbolicEllipticField`: canonical planar normal-form vector fields on
  $\mathbb{R} \times \mathbb{R}$.
- `Dynamics.LocallyTopologicallyEquivalentAt`, `Dynamics.locallyTopologicallyEquivalentAt_refl`,
  `Dynamics.LocallyTopologicallyEquivalentAt.symm`,
  `Dynamics.LocallyTopologicallyEquivalentAt.trans`,
  `Dynamics.locallyTopologicallyEquivalentAt_of_linearConj`,
  `Dynamics.locallyTopologicallyEquivalentAt_of_diffConj`,
  `Dynamics.locallyTopologicallyEquivalentAt_fderiv_of_contDiffAt`: local topological equivalence of
  planar vector fields, linear and smooth conjugacy transfer, and local continuous-time
  Hartman--Grobman linearization.
-/

@[expose] public section

open Filter Metric NormedSpace Set Topology
open scoped NNReal

namespace Dynamics

/-! ### 1. Canonical planar normal-form vector fields -/

/-- Canonical hyperbolic saddle vector field $(x, y) \mapsto (x, -y)$. -/
def stdSaddleField (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

theorem stdSaddleField_def : stdSaddleField = fun p : ℝ × ℝ ↦ (p.1, -p.2) := (rfl)

@[simp]
theorem stdSaddleField_apply (p : ℝ × ℝ) : stdSaddleField p = (p.1, -p.2) := (rfl)

/-- Canonical attracting node vector field $(x, y) \mapsto (-x, -y)$. -/
def stdAttractingNodeField (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, -p.2)

theorem stdAttractingNodeField_def :
    stdAttractingNodeField = fun p : ℝ × ℝ ↦ (-p.1, -p.2) := (rfl)

@[simp]
theorem stdAttractingNodeField_apply (p : ℝ × ℝ) :
    stdAttractingNodeField p = (-p.1, -p.2) := (rfl)

/-- Canonical repelling node vector field $(x, y) \mapsto (x, y)$. -/
def stdRepellingNodeField (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2)

theorem stdRepellingNodeField_def :
    stdRepellingNodeField = fun p : ℝ × ℝ ↦ (p.1, p.2) := (rfl)

@[simp]
theorem stdRepellingNodeField_apply (p : ℝ × ℝ) :
    stdRepellingNodeField p = (p.1, p.2) := (rfl)

/-- Canonical attracting focus vector field $(x, y) \mapsto (-x - y, x - y)$. -/
def stdAttractingFocusField (p : ℝ × ℝ) : ℝ × ℝ := (-p.1 - p.2, p.1 - p.2)

theorem stdAttractingFocusField_def :
    stdAttractingFocusField = fun p : ℝ × ℝ ↦ (-p.1 - p.2, p.1 - p.2) := (rfl)

@[simp]
theorem stdAttractingFocusField_apply (p : ℝ × ℝ) :
    stdAttractingFocusField p = (-p.1 - p.2, p.1 - p.2) := (rfl)

/-- Canonical repelling focus vector field $(x, y) \mapsto (x - y, x + y)$. -/
def stdRepellingFocusField (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - p.2, p.1 + p.2)

theorem stdRepellingFocusField_def :
    stdRepellingFocusField = fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1 + p.2) := (rfl)

@[simp]
theorem stdRepellingFocusField_apply (p : ℝ × ℝ) :
    stdRepellingFocusField p = (p.1 - p.2, p.1 + p.2) := (rfl)

/-- Canonical linear center vector field $(x, y) \mapsto (-y, x)$. -/
def stdCenterField (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, p.1)

theorem stdCenterField_def : stdCenterField = fun p : ℝ × ℝ ↦ (-p.2, p.1) := (rfl)

@[simp]
theorem stdCenterField_apply (p : ℝ × ℝ) : stdCenterField p = (-p.2, p.1) := (rfl)

/-- Canonical nilpotent cusp vector field $(x, y) \mapsto (y, x^2)$. -/
def stdCuspField (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1 ^ 2)

theorem stdCuspField_def : stdCuspField = fun p : ℝ × ℝ ↦ (p.2, p.1 ^ 2) := (rfl)

@[simp]
theorem stdCuspField_apply (p : ℝ × ℝ) : stdCuspField p = (p.2, p.1 ^ 2) := (rfl)

/-- Canonical saddle-node vector field $(x, y) \mapsto (x^2, -y)$. -/
def stdSaddleNodeField (p : ℝ × ℝ) : ℝ × ℝ := (p.1 ^ 2, -p.2)

theorem stdSaddleNodeField_def :
    stdSaddleNodeField = fun p : ℝ × ℝ ↦ (p.1 ^ 2, -p.2) := (rfl)

@[simp]
theorem stdSaddleNodeField_apply (p : ℝ × ℝ) :
    stdSaddleNodeField p = (p.1 ^ 2, -p.2) := (rfl)

/-- Canonical hyperbolic-elliptic sector vector field $(x, y) \mapsto (y, -4x^3 - 6xy)$. -/
def stdHyperbolicEllipticField (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -4 * p.1 ^ 3 - 6 * p.1 * p.2)

theorem stdHyperbolicEllipticField_def :
    stdHyperbolicEllipticField =
      fun p : ℝ × ℝ ↦ (p.2, -4 * p.1 ^ 3 - 6 * p.1 * p.2) := (rfl)

@[simp]
theorem stdHyperbolicEllipticField_apply (p : ℝ × ℝ) :
    stdHyperbolicEllipticField p = (p.2, -4 * p.1 ^ 3 - 6 * p.1 * p.2) := (rfl)

/-! ### 2. Local topological equivalence -/

/-- Two planar vector fields `V₁` near `x₁` and `V₂` near `x₂` are locally topologically equivalent
if there exist open neighborhoods `U₁` of `x₁` and `U₂` of `x₂`, a homeomorphism
`h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)` mapping `x₁` to `x₂` and `U₁` onto `U₂`, and an orientation-preserving
homeomorphism `τ : ℝ ≃ₜ ℝ` fixing `0` that maps integral curves of `V₁` in `U₁` onto
time-reparametrized integral curves of `V₂` in `U₂` and conversely. -/
def LocallyTopologicallyEquivalentAt
    (V₁ : (ℝ × ℝ) → (ℝ × ℝ)) (x₁ : ℝ × ℝ)
    (V₂ : (ℝ × ℝ) → (ℝ × ℝ)) (x₂ : ℝ × ℝ) : Prop :=
  ∃ (U₁ U₂ : Set (ℝ × ℝ)) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (τ : ℝ ≃ₜ ℝ),
    IsOpen U₁ ∧ IsOpen U₂ ∧ x₁ ∈ U₁ ∧ x₂ ∈ U₂ ∧ h x₁ = x₂ ∧ h '' U₁ = U₂ ∧
    StrictMono τ ∧ τ 0 = 0 ∧
    (∀ (I : Set ℝ) (γ : ℝ → ℝ × ℝ), IsOpen I ∧ Convex ℝ I →
      ((∀ t ∈ I, HasDerivAt γ (V₁ (γ t)) t) ∧ MapsTo γ I U₁) →
      (∀ s ∈ τ '' I,
        HasDerivAt (fun u ↦ h (γ (τ.symm u))) (V₂ (h (γ (τ.symm s)))) s) ∧
        MapsTo (fun u ↦ h (γ (τ.symm u))) (τ '' I) U₂) ∧
    (∀ (J : Set ℝ) (η : ℝ → ℝ × ℝ), IsOpen J ∧ Convex ℝ J →
      ((∀ t ∈ J, HasDerivAt η (V₂ (η t)) t) ∧ MapsTo η J U₂) →
      (∀ s ∈ τ.symm '' J,
        HasDerivAt (fun u ↦ h.symm (η (τ u))) (V₁ (h.symm (η (τ s)))) s) ∧
        MapsTo (fun u ↦ h.symm (η (τ u))) (τ.symm '' J) U₁)

theorem locallyTopologicallyEquivalentAt_def
    (V₁ : (ℝ × ℝ) → (ℝ × ℝ)) (x₁ : ℝ × ℝ)
    (V₂ : (ℝ × ℝ) → (ℝ × ℝ)) (x₂ : ℝ × ℝ) :
    LocallyTopologicallyEquivalentAt V₁ x₁ V₂ x₂ ↔
      ∃ (U₁ U₂ : Set (ℝ × ℝ)) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (τ : ℝ ≃ₜ ℝ),
        IsOpen U₁ ∧ IsOpen U₂ ∧ x₁ ∈ U₁ ∧ x₂ ∈ U₂ ∧ h x₁ = x₂ ∧ h '' U₁ = U₂ ∧
        StrictMono τ ∧ τ 0 = 0 ∧
        (∀ (I : Set ℝ) (γ : ℝ → ℝ × ℝ), IsOpen I ∧ Convex ℝ I →
          ((∀ t ∈ I, HasDerivAt γ (V₁ (γ t)) t) ∧ MapsTo γ I U₁) →
          (∀ s ∈ τ '' I,
            HasDerivAt (fun u ↦ h (γ (τ.symm u))) (V₂ (h (γ (τ.symm s)))) s) ∧
            MapsTo (fun u ↦ h (γ (τ.symm u))) (τ '' I) U₂) ∧
        (∀ (J : Set ℝ) (η : ℝ → ℝ × ℝ), IsOpen J ∧ Convex ℝ J →
          ((∀ t ∈ J, HasDerivAt η (V₂ (η t)) t) ∧ MapsTo η J U₂) →
          (∀ s ∈ τ.symm '' J,
            HasDerivAt (fun u ↦ h.symm (η (τ u))) (V₁ (h.symm (η (τ s)))) s) ∧
            MapsTo (fun u ↦ h.symm (η (τ u))) (τ.symm '' J) U₁) :=
  Iff.rfl

/-- Local topological equivalence is reflexive. -/
theorem locallyTopologicallyEquivalentAt_refl
    (V : (ℝ × ℝ) → (ℝ × ℝ)) (x : ℝ × ℝ) :
    LocallyTopologicallyEquivalentAt V x V x := by
  refine ⟨univ, univ, Homeomorph.refl _, Homeomorph.refl _,
    isOpen_univ, isOpen_univ, mem_univ x, mem_univ x, rfl, image_univ_of_surjective
    (Homeomorph.refl _).surjective, strictMono_id, rfl, ?_, ?_⟩
  · intro I γ _ hγ
    simpa using hγ
  · intro J η _ hη
    simpa using hη

private lemma strictMono_homeomorph_symm {τ : ℝ ≃ₜ ℝ} (hτ : StrictMono τ) :
    StrictMono τ.symm := by
  intro a b hab
  by_contra hle
  rw [not_lt] at hle
  have := hτ.monotone hle
  simp only [Homeomorph.apply_symm_apply] at this
  linarith

/-- Local topological equivalence is symmetric. -/
theorem LocallyTopologicallyEquivalentAt.symm
    {V₁ : (ℝ × ℝ) → (ℝ × ℝ)} {x₁ : ℝ × ℝ}
    {V₂ : (ℝ × ℝ) → (ℝ × ℝ)} {x₂ : ℝ × ℝ}
    (h : LocallyTopologicallyEquivalentAt V₁ x₁ V₂ x₂) :
    LocallyTopologicallyEquivalentAt V₂ x₂ V₁ x₁ := by
  rcases h with ⟨U₁, U₂, φ, τ, hU₁, hU₂, hx₁, hx₂, hφx, hφU, hτ, hτ0, hfwd, hbwd⟩
  refine ⟨U₂, U₁, φ.symm, τ.symm, hU₂, hU₁, hx₂, hx₁, ?_, ?_,
    strictMono_homeomorph_symm hτ, ?_, hbwd, ?_⟩
  · rw [← hφx, φ.symm_apply_apply]
  · rw [← hφU, ← Set.image_comp]
    have hid : φ.symm ∘ φ = id := funext φ.symm_apply_apply
    rw [hid, Set.image_id]
  · conv_lhs => rw [← hτ0]
    exact τ.symm_apply_apply 0
  · simpa only [Homeomorph.symm_symm] using hfwd

private lemma isOpen_and_convex_image_homeomorph {τ : ℝ ≃ₜ ℝ} {I : Set ℝ}
    (hI : IsOpen I ∧ Convex ℝ I) : IsOpen (τ '' I) ∧ Convex ℝ (τ '' I) := by
  refine ⟨τ.isOpenMap I hI.1, ?_⟩
  exact (hI.2.isPreconnected.image τ τ.continuous.continuousOn).convex

/-- Local topological equivalence is transitive. -/
theorem LocallyTopologicallyEquivalentAt.trans
    {V₁ : (ℝ × ℝ) → (ℝ × ℝ)} {x₁ : ℝ × ℝ}
    {V₂ : (ℝ × ℝ) → (ℝ × ℝ)} {x₂ : ℝ × ℝ}
    {V₃ : (ℝ × ℝ) → (ℝ × ℝ)} {x₃ : ℝ × ℝ}
    (h₁₂ : LocallyTopologicallyEquivalentAt V₁ x₁ V₂ x₂)
    (h₂₃ : LocallyTopologicallyEquivalentAt V₂ x₂ V₃ x₃) :
    LocallyTopologicallyEquivalentAt V₁ x₁ V₃ x₃ := by
  rcases h₁₂ with ⟨U₁, U₂, φ₁, τ₁, hU₁, hU₂, hx₁, hx₂, hφ₁x, hφ₁U, hτ₁, hτ₁0, hfwd₁, hbwd₁⟩
  rcases h₂₃ with ⟨W₂, U₃, φ₂, τ₂, hW₂, hU₃, hx₂', hx₃, hφ₂x, hφ₂U, hτ₂, hτ₂0, hfwd₂, hbwd₂⟩
  let V₂' : Set (ℝ × ℝ) := U₂ ∩ W₂
  let U₁' : Set (ℝ × ℝ) := φ₁.symm '' V₂'
  let U₃' : Set (ℝ × ℝ) := φ₂ '' V₂'
  have hV₂' : IsOpen V₂' := hU₂.inter hW₂
  have hx₂V : x₂ ∈ V₂' := ⟨hx₂, hx₂'⟩
  have hU₁' : IsOpen U₁' := φ₁.symm.isOpenMap V₂' hV₂'
  have hU₃' : IsOpen U₃' := φ₂.isOpenMap V₂' hV₂'
  have hU₁'_sub : U₁' ⊆ U₁ := by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    have hzU₂ : z ∈ U₂ := hz.1
    rw [← hφ₁U] at hzU₂
    rcases hzU₂ with ⟨w, hw, rfl⟩
    simpa using hw
  have hU₃'_sub : U₃' ⊆ U₃ := by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    rw [← hφ₂U]
    exact mem_image_of_mem φ₂ hz.2
  have hφ_image : (φ₁.trans φ₂) '' U₁' = U₃' := by
    ext y
    simp only [U₁', U₃', Homeomorph.trans_apply, mem_image]
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      rw [φ₁.apply_symm_apply]
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨φ₁.symm z, ⟨z, hz, rfl⟩, by rw [φ₁.apply_symm_apply]⟩
  refine ⟨U₁', U₃', φ₁.trans φ₂, τ₁.trans τ₂, hU₁', hU₃',
    ⟨x₂, hx₂V, by rw [← hφ₁x, φ₁.symm_apply_apply]⟩, ⟨x₂, hx₂V, hφ₂x⟩,
    by simp [hφ₁x, hφ₂x], hφ_image, hτ₂.comp hτ₁, by simp [hτ₁0, hτ₂0], ?_, ?_⟩
  · intro I γ hI ⟨hγd, hγm⟩
    have hγm₁ : MapsTo γ I U₁ := hγm.mono_right hU₁'_sub
    obtain ⟨hηd, hηm⟩ := hfwd₁ I γ hI ⟨hγd, hγm₁⟩
    let η : ℝ → ℝ × ℝ := fun u ↦ φ₁ (γ (τ₁.symm u))
    have hηmW : MapsTo η (τ₁ '' I) W₂ := by
      rintro s ⟨t, ht, rfl⟩
      have hgt : γ t ∈ U₁' := hγm ht
      rcases hgt with ⟨z, hz, hzx⟩
      have hfz : φ₁ (γ t) = z := by rw [← hzx, φ₁.apply_symm_apply]
      simpa [η, hfz] using hz.2
    obtain ⟨hξd, _⟩ := hfwd₂ (τ₁ '' I) η (isOpen_and_convex_image_homeomorph hI) ⟨hηd, hηmW⟩
    have him : (τ₁.trans τ₂) '' I = τ₂ '' (τ₁ '' I) := by
      ext s
      simp [Homeomorph.trans_apply, mem_image]
    have hfn : (fun u ↦ (φ₁.trans φ₂) (γ ((τ₁.trans τ₂).symm u))) =
        fun u ↦ φ₂ (η (τ₂.symm u)) := rfl
    rw [him, hfn]
    refine ⟨hξd, ?_⟩
    rintro s ⟨u, ⟨t, ht, rfl⟩, rfl⟩
    simp only [η, Homeomorph.symm_apply_apply]
    rcases hγm ht with ⟨z, hz, hzx⟩
    have hfz : φ₁ (γ t) = z := by rw [← hzx, φ₁.apply_symm_apply]
    rw [hfz]
    exact mem_image_of_mem φ₂ hz
  · intro J ξ hJ ⟨hξd, hξm⟩
    have hξm₂ : MapsTo ξ J U₃ := hξm.mono_right hU₃'_sub
    obtain ⟨hηd, _⟩ := hbwd₂ J ξ hJ ⟨hξd, hξm₂⟩
    let η : ℝ → ℝ × ℝ := fun u ↦ φ₂.symm (ξ (τ₂ u))
    have hηmU₂ : MapsTo η (τ₂.symm '' J) U₂ := by
      rintro s ⟨t, ht, rfl⟩
      have hxt : ξ t ∈ U₃' := hξm ht
      rcases hxt with ⟨z, hz, hzx⟩
      have hfz : φ₂.symm (ξ t) = z := by rw [← hzx, φ₂.symm_apply_apply]
      simpa [η, hfz] using hz.1
    obtain ⟨hγd, _⟩ := hbwd₁ (τ₂.symm '' J) η
      (isOpen_and_convex_image_homeomorph hJ) ⟨hηd, hηmU₂⟩
    have him : (τ₁.trans τ₂).symm '' J = τ₁.symm '' (τ₂.symm '' J) := by
      ext s
      simp only [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨τ₂.symm x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    have hfn : (fun u ↦ (φ₁.trans φ₂).symm (ξ ((τ₁.trans τ₂) u))) =
        fun u ↦ φ₁.symm (η (τ₁ u)) := rfl
    rw [him, hfn]
    refine ⟨hγd, ?_⟩
    rintro s ⟨u, ⟨t, ht, rfl⟩, rfl⟩
    simp only [η, Homeomorph.apply_symm_apply]
    rcases hξm ht with ⟨z, hz, hzx⟩
    have hfz : φ₂.symm (ξ t) = z := by rw [← hzx, φ₂.symm_apply_apply]
    rw [hfz]
    exact mem_image_of_mem φ₁.symm hz

/-- Linear conjugacy with positive time scaling implies local topological equivalence at `0`. -/
theorem locallyTopologicallyEquivalentAt_of_linearConj
    (A B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) {c : ℝ} (hc : 0 < c)
    (hconj : ∀ v : ℝ × ℝ, e (A v) = c • B (e v)) :
    LocallyTopologicallyEquivalentAt A 0 B 0 := by
  let τ : ℝ ≃ₜ ℝ :=
    { toFun := fun t ↦ c * t
      invFun := fun u ↦ c⁻¹ * u
      left_inv := fun t ↦ by field_simp [hc.ne']
      right_inv := fun u ↦ by field_simp [hc.ne']
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hτ : StrictMono τ := fun a b hab ↦ mul_lt_mul_of_pos_left hab hc
  have hconj_symm : ∀ w : ℝ × ℝ, e.symm (c • B w) = A (e.symm w) := fun w ↦ by
    have h1 := congrArg e.symm (hconj (e.symm w))
    rw [e.apply_symm_apply, e.symm_apply_apply] at h1
    exact h1.symm
  refine ⟨univ, univ, e.toHomeomorph, τ, isOpen_univ, isOpen_univ, mem_univ 0, mem_univ 0,
    e.map_zero, image_univ_of_surjective e.surjective, hτ, mul_zero c, ?_, ?_⟩
  · intro I γ _ ⟨hγd, _⟩
    refine ⟨?_, mapsTo_univ _ _⟩
    rintro s ⟨t, ht, rfl⟩
    have hτs : HasDerivAt τ.symm c⁻¹ (c * t) := by
      simpa [τ] using (hasDerivAt_id (c * t)).const_mul c⁻¹
    have h0 : τ.symm (c * t) = t := τ.left_inv t
    have hγd' : HasDerivAt γ (A (γ (τ.symm (c * t)))) (τ.symm (c * t)) := by
      rw [h0]; exact hγd t ht
    have hcomp : HasDerivAt (γ ∘ τ.symm) (c⁻¹ • A (γ t)) (c * t) := by
      simpa [h0] using hγd'.scomp (c * t) hτs
    have he : HasDerivAt (fun u ↦ e (γ (τ.symm u))) (e (c⁻¹ • A (γ t))) (c * t) :=
      e.hasFDerivAt.comp_hasDerivAt (c * t) hcomp
    have hval : e (c⁻¹ • A (γ t)) = B (e (γ (τ.symm (c * t)))) := by
      rw [h0, map_smul, hconj, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact hval ▸ he
  · intro J η _ ⟨hηd, _⟩
    refine ⟨?_, mapsTo_univ _ _⟩
    rintro s ⟨t, ht, rfl⟩
    have hτd : HasDerivAt τ c (τ.symm t) := by
      simpa [τ] using (hasDerivAt_id (τ.symm t)).const_mul c
    have h0 : τ (τ.symm t) = t := τ.right_inv t
    have hηd' : HasDerivAt η (B (η (τ (τ.symm t)))) (τ (τ.symm t)) := by
      rw [h0]; exact hηd t ht
    have hcomp : HasDerivAt (η ∘ τ) (c • B (η t)) (τ.symm t) := by
      simpa [h0] using hηd'.scomp (τ.symm t) hτd
    have he : HasDerivAt (fun u ↦ e.symm (η (τ u))) (e.symm (c • B (η t))) (τ.symm t) :=
      e.symm.hasFDerivAt.comp_hasDerivAt (τ.symm t) hcomp
    have hval : e.symm (c • B (η t)) = A (e.symm (η (τ (τ.symm t)))) := by
      rw [h0, hconj_symm]
    exact hval ▸ he

/-- Smooth conjugacy with positive time scaling implies local topological equivalence: if a
homeomorphism `φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)` maps `x₁` to `x₂`, is differentiable on an open
neighborhood `U₁` of `x₁` with differentiable inverse on `φ '' U₁`, and satisfies
`fderiv ℝ φ x (V₁ x) = c • V₂ (φ x)` on `U₁` for some `c > 0`, then `V₁` near `x₁` is locally
topologically equivalent to `V₂` near `x₂`. -/
theorem locallyTopologicallyEquivalentAt_of_diffConj
    {V₁ V₂ : (ℝ × ℝ) → (ℝ × ℝ)} {x₁ x₂ : ℝ × ℝ}
    (φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) {U₁ : Set (ℝ × ℝ)} (hU₁ : IsOpen U₁) (hx₁ : x₁ ∈ U₁)
    (hφx : φ x₁ = x₂)
    (hφ_diff : ∀ x ∈ U₁, DifferentiableAt ℝ φ x)
    (hφ_symm_diff : ∀ y ∈ φ '' U₁, DifferentiableAt ℝ φ.symm y)
    {c : ℝ} (hc : 0 < c)
    (hconj : ∀ x ∈ U₁, fderiv ℝ φ x (V₁ x) = c • V₂ (φ x)) :
    LocallyTopologicallyEquivalentAt V₁ x₁ V₂ x₂ := by
  let τ : ℝ ≃ₜ ℝ :=
    { toFun := fun t ↦ c * t
      invFun := fun u ↦ c⁻¹ * u
      left_inv := fun t ↦ by field_simp [hc.ne']
      right_inv := fun u ↦ by field_simp [hc.ne']
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hτ : StrictMono τ := fun a b hab ↦ mul_lt_mul_of_pos_left hab hc
  let U₂ : Set (ℝ × ℝ) := φ '' U₁
  have hU₂ : IsOpen U₂ := φ.isOpenMap U₁ hU₁
  have hx₂ : x₂ ∈ U₂ := ⟨x₁, hx₁, hφx⟩
  have hconj_symm : ∀ y ∈ U₂, fderiv ℝ φ.symm y (V₂ y) = c⁻¹ • V₁ (φ.symm y) := by
    rintro y ⟨x, hx, rfl⟩
    have hinv : (fderiv ℝ φ.symm (φ x)).comp (fderiv ℝ φ x) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [← fderiv_comp x (hφ_symm_diff (φ x) ⟨x, hx, rfl⟩) (hφ_diff x hx)]
      have hid : φ.symm ∘ φ = id := funext φ.symm_apply_apply
      rw [hid, fderiv_id]
    have hcomp := congrArg (fderiv ℝ φ.symm (φ x)) (hconj x hx)
    rw [← ContinuousLinearMap.comp_apply, hinv, ContinuousLinearMap.id_apply, map_smul] at hcomp
    rw [φ.symm_apply_apply, hcomp, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  refine ⟨U₁, U₂, φ, τ, hU₁, hU₂, hx₁, hx₂, hφx, rfl, hτ, mul_zero c, ?_, ?_⟩
  · intro I γ _ ⟨hγd, hγm⟩
    refine ⟨?_, ?_⟩
    · rintro s ⟨t, ht, rfl⟩
      have hτs : HasDerivAt τ.symm c⁻¹ (c * t) := by
        simpa [τ] using (hasDerivAt_id (c * t)).const_mul c⁻¹
      have h0 : τ.symm (c * t) = t := τ.left_inv t
      have hγd' : HasDerivAt γ (V₁ (γ (τ.symm (c * t)))) (τ.symm (c * t)) := by
        rw [h0]; exact hγd t ht
      have hcomp : HasDerivAt (γ ∘ τ.symm) (c⁻¹ • V₁ (γ t)) (c * t) := by
        simpa [h0] using hγd'.scomp (c * t) hτs
      have hφt : HasFDerivAt φ (fderiv ℝ φ (γ (τ.symm (c * t)))) (γ (τ.symm (c * t))) := by
        rw [h0]; exact (hφ_diff (γ t) (hγm ht)).hasFDerivAt
      have he := hφt.comp_hasDerivAt (c * t) hcomp
      have hval : fderiv ℝ φ (γ (τ.symm (c * t))) (c⁻¹ • V₁ (γ t)) =
          V₂ (φ (γ (τ.symm (c * t)))) := by
        rw [h0, map_smul, hconj (γ t) (hγm ht), smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      exact hval ▸ he
    · rintro s ⟨t, ht, rfl⟩
      dsimp only
      rw [τ.symm_apply_apply]
      exact ⟨γ t, hγm ht, rfl⟩
  · intro J η _ ⟨hηd, hηm⟩
    refine ⟨?_, ?_⟩
    · rintro s ⟨t, ht, rfl⟩
      have hτd : HasDerivAt τ c (τ.symm t) := by
        simpa [τ] using (hasDerivAt_id (τ.symm t)).const_mul c
      have h0 : τ (τ.symm t) = t := τ.right_inv t
      have hηd' : HasDerivAt η (V₂ (η (τ (τ.symm t)))) (τ (τ.symm t)) := by
        rw [h0]; exact hηd t ht
      have hcomp : HasDerivAt (η ∘ τ) (c • V₂ (η t)) (τ.symm t) := by
        simpa [h0] using hηd'.scomp (τ.symm t) hτd
      have hφt : HasFDerivAt φ.symm (fderiv ℝ φ.symm (η (τ (τ.symm t)))) (η (τ (τ.symm t))) := by
        rw [h0]; exact (hφ_symm_diff (η t) (hηm ht)).hasFDerivAt
      have he := hφt.comp_hasDerivAt (τ.symm t) hcomp
      have hval : fderiv ℝ φ.symm (η (τ (τ.symm t))) (c • V₂ (η t)) =
          V₁ (φ.symm (η (τ (τ.symm t)))) := by
        rw [h0, map_smul, hconj_symm (η t) (hηm ht), smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      exact hval ▸ he
    · rintro s ⟨t, ht, rfl⟩
      dsimp only
      rw [τ.apply_symm_apply]
      rcases hηm ht with ⟨x, hx, hxq⟩
      rw [← hxq, φ.symm_apply_apply]
      exact hx

private lemma abs_le_of_mem_uIcc_zero {u v : ℝ} (hv : v ∈ uIcc (0 : ℝ) u) : |v| ≤ |u| := by
  rw [mem_uIcc] at hv
  rcases hv with ⟨h0, hu⟩ | ⟨hu, h0⟩
  · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hu)]
    exact hu
  · rw [abs_of_nonpos h0, abs_of_nonpos (hu.trans h0)]
    linarith

private lemma hasDerivAt_linear_flow {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (z : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ A.flow (t - s) z) (A z) s := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - s) (1 : ℝ) s := by
    simpa only [← sub_eq_add_neg, id_eq] using (hasDerivAt_id s).add_const (-s)
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
      (A * NormedSpace.exp ((s - s) • A)) (s - s) := by
    rw [sub_self]; exact hasDerivAt_exp_smul_const' A (0 : ℝ)
  have hcomp : HasDerivAt ((fun u : ℝ ↦ NormedSpace.exp (u • A)) ∘ (fun t : ℝ ↦ t - s))
      ((1 : ℝ) • (A * NormedSpace.exp ((s - s) • A))) s :=
    HasDerivAt.scomp (h := fun t : ℝ ↦ t - s) s hexp hsub
  have happ := hcomp.clm_apply (hasDerivAt_const s z)
  simpa [ContinuousLinearMap.flow_apply, sub_self, zero_smul, NormedSpace.exp_zero] using happ

/-- **Local continuous-time Hartman–Grobman topological equivalence**: a `C¹` planar vector
field `V` with a hyperbolic equilibrium `V x₀ = 0` is locally topologically equivalent at `x₀`
to its linearization `fderiv ℝ V x₀` at `0`. -/
theorem locallyTopologicallyEquivalentAt_fderiv_of_contDiffAt
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hV0 : V x₀ = 0) (hV : ContDiffAt ℝ 1 V x₀)
    (hhyp : ∀ z : ℂ,
      Polynomial.aeval z
        ((fderiv ℝ V x₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 →
      z.re ≠ 0) :
    LocallyTopologicallyEquivalentAt V x₀ (fderiv ℝ V x₀) 0 := by
  set A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ V x₀
  obtain ⟨r, φ, H, hr, hH0, hsem, hφ_deriv, huniq⟩ :=
    exists_localFlow_hartmanGrobman_of_contDiffAt hV0 hV hhyp
  let U₁ : Set (ℝ × ℝ) := Metric.ball x₀ r
  let U₂ : Set (ℝ × ℝ) := H.symm '' U₁
  have hU₁ : IsOpen U₁ := Metric.isOpen_ball
  have hU₂ : IsOpen U₂ := H.symm.isOpenMap U₁ hU₁
  have hx₀U₁ : x₀ ∈ U₁ := Metric.mem_ball_self hr
  have h0x₀ : H.symm x₀ = 0 := by rw [← hH0, H.symm_apply_apply]
  have h0U₂ : (0 : ℝ × ℝ) ∈ U₂ := ⟨x₀, hx₀U₁, h0x₀⟩
  refine ⟨U₁, U₂, H.symm, Homeomorph.refl ℝ, hU₁, hU₂, hx₀U₁, h0U₂, h0x₀, rfl,
    strictMono_id, rfl, ?_, ?_⟩
  · intro I γ ⟨hI_open, _⟩ ⟨hγd, hγm⟩
    simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, image_id]
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ mem_image_of_mem H.symm (hγm hs)⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI_open s hs
    let γ_s : ℝ → ℝ × ℝ := fun u ↦ γ (s + u)
    let I_s : Set ℝ := (fun u ↦ s + u) ⁻¹' I
    have hγ_s_deriv : ∀ u ∈ I_s, HasDerivWithinAt γ_s (V (γ_s u)) I_s u := by
      intro u hu
      have h1 : HasDerivAt (γ ∘ fun u ↦ s + u) ((1 : ℝ) • V (γ (s + u))) u :=
        (hγd (s + u) hu).scomp u ((hasDerivAt_id u).const_add s)
      rw [one_smul] at h1
      exact h1.hasDerivWithinAt
    have hev : (fun t : ℝ ↦ H.symm (γ t)) =ᶠ[𝓝 s]
        fun t : ℝ ↦ A.flow (t - s) (H.symm (γ s)) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds s hδ) fun t ht ↦ ?_
      dsimp only
      have hts : t - s ∈ Metric.ball (0 : ℝ) δ := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs]
        simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hIu : uIcc (0 : ℝ) (t - s) ⊆ I_s := by
        intro v hv
        change s + v ∈ I
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
        exact (abs_le_of_mem_uIcc_zero hv).trans_lt (by simpa [mem_ball_zero_iff] using hts)
      have hmem : ∀ v ∈ uIcc (0 : ℝ) (t - s), γ_s v ∈ Metric.closedBall x₀ r := fun v hv ↦
        Metric.ball_subset_closedBall (hγm (hIu hv))
      have hγ_eq : γ t = φ (t - s) (γ s) := by
        have h1 := huniq γ_s I_s (t - s) hIu hmem hγ_s_deriv
        simpa [γ_s, add_sub_cancel, add_zero] using h1
      rw [hγ_eq]
      have hsem_eq : φ (t - s) (γ s) = H (A.flow (t - s) (H.symm (γ s))) := by
        have h1 : φ (t - s) (H (H.symm (γ s))) = H (A.flow (t - s) (H.symm (γ s))) :=
          (hsem.semiconj (t - s) (H.symm (γ s))).symm
        rwa [H.apply_symm_apply] at h1
      rw [hsem_eq, H.symm_apply_apply]
    exact (hasDerivAt_linear_flow (H.symm (γ s)) s).congr_of_eventuallyEq hev
  · intro J η ⟨hJ_open, _⟩ ⟨hηd, hηm⟩
    simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, image_id]
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ_open s hs
      let g : ℝ → ℝ × ℝ := fun u ↦ NormedSpace.exp ((-u) • A) (η (s + u))
      have hg_deriv : ∀ u ∈ Metric.ball (0 : ℝ) δ, HasDerivAt g 0 u := by
        intro u hu
        have hsu : s + u ∈ J := hball (by
          simpa [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left] using hu)
        have h1 : HasDerivAt ((fun v : ℝ ↦ NormedSpace.exp (v • A)) ∘ (fun v : ℝ ↦ -v))
            ((-1 : ℝ) • (A * NormedSpace.exp ((-u) • A))) u :=
          (hasDerivAt_exp_smul_const' A (-u)).scomp u (hasDerivAt_id u).neg
        have h2 : HasDerivAt (η ∘ fun v : ℝ ↦ s + v) ((1 : ℝ) • A (η (s + u))) u :=
          (hηd (s + u) hsu).scomp u ((hasDerivAt_id u).const_add s)
        rw [one_smul] at h2
        have h3 := h1.clm_apply h2
        convert h3 using 1
        · rfl
        · have hcomm : A * NormedSpace.exp ((-u) • A) = NormedSpace.exp ((-u) • A) * A :=
            (Commute.smul_right (Commute.refl A) (-u)).exp_right.eq
          rw [hcomm, neg_one_smul, neg_apply, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply]
          simp only [Function.comp_apply, neg_add_cancel]
      have hg_const : ∀ u ∈ Metric.ball (0 : ℝ) δ, g u = η s := fun u hu ↦ by
        have hconst := (convex_ball (0 : ℝ) δ).is_const_of_fderivWithin_eq_zero
          (fun v hv ↦ (hg_deriv v hv).differentiableAt.differentiableWithinAt)
          (fun v hv ↦ by
            rw [(hg_deriv v hv).hasFDerivAt.hasFDerivWithinAt.fderivWithin
              (Metric.isOpen_ball.uniqueDiffWithinAt hv)]
            simp)
          (Metric.mem_ball_self hδ) hu
        simpa [g, neg_zero, zero_smul, NormedSpace.exp_zero] using hconst.symm
      have hev : (fun t : ℝ ↦ H (η t)) =ᶠ[𝓝 s] fun t : ℝ ↦ φ (t - s) (H (η s)) := by
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds s hδ) fun t ht ↦ ?_
        dsimp only
        have hts : t - s ∈ Metric.ball (0 : ℝ) δ := by
          simpa [Metric.mem_ball, Real.dist_eq] using ht
        have hη_eq : η t = A.flow (t - s) (η s) := by
          have h1 : A.flow (-(t - s)) (η t) = η s := by
            rw [ContinuousLinearMap.flow_apply]
            have h0 := hg_const (t - s) hts
            dsimp [g] at h0
            rwa [add_sub_cancel] at h0
          have h2 := congrArg (A.flow (t - s)) h1
          rw [← A.flow.map_add, add_neg_cancel, A.flow.map_zero_apply] at h2
          exact h2
        rw [hη_eq, ← hsem.semiconj (t - s) (η s)]
      have hφ_sub : HasDerivAt (fun t : ℝ ↦ φ (t - s) (H (η s))) (V (H (η s))) s := by
        have hs_mem : φ (0 : ℝ) (H (η s)) ∈ Metric.closedBall x₀ r := by
          rw [φ.map_zero_apply]
          rcases hηm hs with ⟨z, hz, hzx⟩
          rw [← hzx, H.apply_symm_apply]
          exact Metric.ball_subset_closedBall hz
        have hd0 := hφ_deriv (H (η s)) 0 hs_mem
        rw [φ.map_zero_apply] at hd0
        have hsub : HasDerivAt (fun t : ℝ ↦ t - s) (1 : ℝ) s := by
          simpa only [← sub_eq_add_neg, id_eq] using (hasDerivAt_id s).add_const (-s)
        have hd0' : HasDerivAt (fun u : ℝ ↦ φ u (H (η s))) (V (H (η s))) (s - s) := by
          rwa [sub_self]
        have h1 : HasDerivAt ((fun u : ℝ ↦ φ u (H (η s))) ∘ (fun t : ℝ ↦ t - s))
            ((1 : ℝ) • V (H (η s))) s :=
          HasDerivAt.scomp (h := fun t : ℝ ↦ t - s) s hd0' hsub
        simpa [Function.comp_def] using h1
      exact hφ_sub.congr_of_eventuallyEq hev
    · simp only [Homeomorph.symm_symm, id_eq]
      rcases hηm hs with ⟨z, hz, hzx⟩
      rw [← hzx, H.apply_symm_apply]
      exact hz

end Dynamics
