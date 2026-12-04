/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Riemannian Retractions, Vector Transports, and Smoothness Pullback

Reusable theory of first-order Riemannian retractions, vector transports, retraction smoothness,
Lipschitz-continuous Riemannian gradients, embedded submanifold pullback theorems, Euclidean and
round unit sphere witnesses, and Riemannian gradient descent (RGD) convergence on canonical
`TauCeti` smooth Riemannian manifolds.

## Main declarations

- `PaperLib.Optimization.RiemannianRetraction`, `apply_zero`, `mvfderiv_comp_zero`,
  `HasRetractionLipschitzBounds`, `hasRetractionLipschitzBounds_iff`, `norm_sub_le`,
  `norm_sub_sub_mvfderiv_le`.
- `VectorTransport`, `IsIsometricVectorTransport`, `isIsometricVectorTransport_iff`,
  `HasAmbientTransportBound`, `hasAmbientTransportBound_iff`.
- `IsRetrSmooth`, `isRetrSmooth_iff`, `IsRetrSmooth.mono`, `IsGradLipschitz`,
  `isGradLipschitz_iff`, `IsGradLipschitz.mono`.
- `sub_le_inner_add_half_mul_sq_of_lipschitz_grad`, `inner_mgradient_comp_eq_inner_grad`,
  `mvfderiv_mgradient_comp_eq_starProjection`, `norm_mgradient_comp_le_norm_grad`,
  `isRetrSmooth_comp_of_lipschitz_grad`, `isGradLipschitz_comp_of_lipschitz_grad`.
- `euclideanRetraction`, `hasRetractionLipschitzBounds_euclidean`, `euclideanVectorTransport`,
  `isIsometricVectorTransport_euclidean`, `hasAmbientTransportBound_euclidean`,
  `sphereRadialRetraction`, `hasRetractionLipschitzBounds_sphereRadialRetraction`,
  `sphereIsometricVectorTransport`, `isIsometricVectorTransport_sphereIsometricVectorTransport`,
  `hasAmbientTransportBound_sphereIsometricVectorTransport`, `lipschitz_starProjection_sphere`.
- `rgdStep`, `rgdIter`, `rgd_descent_step`, `rgd_min_grad_norm_sq_le`,
  `rgd_exists_grad_norm_le`, `rgd_exists_grad_norm_le_succ`.
-/

public section
open Bundle Filter Function Manifold Metric Set TauCeti TauCeti.Manifold
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Topology
noncomputable section

namespace PaperLib.Optimization

/-! ### 1. Riemannian Retractions and Ambient Lipschitz Bounds -/
section RetractionStruct
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (M) in
/-- A first-order **Riemannian retraction** on a `C¹` Riemannian manifold `M` modelled on `I`:
a family of `C¹` maps `R_x : T_x M → M` with `R_x(0) = x` and differential `d(R_x)_0 = id_{T_x M}`
(under the canonical identifications `T_0(T_x M) ≃ T_x M` and `T_{R_x(0)} M = T_x M`). -/
@[ext]
structure RiemannianRetraction where
  /-- The underlying retraction map `(x, u) ↦ R_x(u)`. -/
  toFun : (x : M) → TangentSpace I x → M
  /-- Each fibre map `R_x : T_x M → M` is `C¹`. -/
  contMDiff_apply : ∀ x : M, ContMDiff 𝓘(ℝ, TangentSpace I x) I 1 (toFun x)
  /-- Each fibre map sends `0 ∈ T_x M` to the basepoint `x`. -/
  map_zero : ∀ x : M, toFun x 0 = x
  /-- The differential `d(R_x)_0` is the identity on `T_x M` after casting along `R_x(0) = x`. -/
  mfderiv_zero : ∀ (x : M) (v : TangentSpace I x),
    cast (congrArg (TangentSpace I) (map_zero x))
      (mfderiv 𝓘(ℝ, TangentSpace I x) I (toFun x) 0
        ((NormedSpace.fromTangentSpace (0 : TangentSpace I x)).symm v)) = v

/-- Coercion of a `RiemannianRetraction` to a basepoint-indexed tangent-space map
`(x : M) → T_x M → M`. -/
instance instCoeFunRiemannianRetraction :
    CoeFun (RiemannianRetraction I M) (fun _ ↦ (x : M) → TangentSpace I x → M) where
  coe R := R.toFun

end RetractionStruct
namespace RiemannianRetraction
section RetractionProps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

@[simp, grind =] theorem apply_zero (R : RiemannianRetraction I M) (x : M) : R x 0 = x :=
  R.map_zero x

/-- Chain rule at `0` for an embedded manifold map `φ : M → F` composed with a retraction `R`:
`d(φ ∘ R_x)_0(v) = dφ_x(v)` under the canonical tangent identification at `0 ∈ T_x M`. -/
theorem mvfderiv_comp_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : RiemannianRetraction I M) {φ : M → F} (hφ : MDifferentiable I 𝓘(ℝ, F) φ) (x : M)
    (v : TangentSpace I x) :
    mvfderiv 𝓘(ℝ, TangentSpace I x) (φ ∘ R x) 0
        ((NormedSpace.fromTangentSpace (0 : TangentSpace I x)).symm v) = mvfderiv I φ x v := by
  have hmdR : MDifferentiableAt 𝓘(ℝ, TangentSpace I x) I (R x) 0 :=
    (R.contMDiff_apply x).mdifferentiable one_ne_zero 0
  rw [mvfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, TangentSpace I x))
    (f := R x) (g := φ) (0 : TangentSpace I x) (hφ (R x 0)) hmdR]
  have hcast : ∀ (y : M) (hy : y = x) (w : TangentSpace I y),
      mvfderiv I φ y w = mvfderiv I φ x (cast (congrArg (TangentSpace I) hy) w) := by
    rintro y rfl w; rfl
  rw [hcast (R x 0) (R.map_zero x), R.mfderiv_zero x v]
end RetractionProps

section RetractionBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Ambient first- and second-order Lipschitz retraction bounds for `R` with respect to `φ : M → F`:
`‖φ(R_x(u)) - φ(x)‖ ≤ α ‖u‖` and `‖φ(R_x(u)) - φ(x) - dφ_x(u)‖ ≤ β ‖u‖²` (`α, β > 0`). -/
@[expose] def HasRetractionLipschitzBounds (R : RiemannianRetraction I M) (φ : M → F)
    (α β : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ ∀ (x : M) (u : TangentSpace I x),
    ‖φ (R x u) - φ x‖ ≤ α * ‖u‖ ∧ ‖φ (R x u) - φ x - mvfderiv I φ x u‖ ≤ β * ‖u‖ ^ 2

theorem hasRetractionLipschitzBounds_iff {R : RiemannianRetraction I M}
    {φ : M → F} {α β : ℝ} : HasRetractionLipschitzBounds R φ α β ↔
      0 < α ∧ 0 < β ∧ ∀ (x : M) (u : TangentSpace I x),
        ‖φ (R x u) - φ x‖ ≤ α * ‖u‖ ∧ ‖φ (R x u) - φ x - mvfderiv I φ x u‖ ≤ β * ‖u‖ ^ 2 :=
  Iff.rfl

namespace HasRetractionLipschitzBounds
variable {R : RiemannianRetraction I M} {φ : M → F} {α β : ℝ}

/-- First-order ambient displacement bound `‖φ(R_x(u)) - φ(x)‖ ≤ α ‖u‖`. -/
theorem norm_sub_le (h : HasRetractionLipschitzBounds R φ α β) (x : M) (u : TangentSpace I x) :
    ‖φ (R x u) - φ x‖ ≤ α * ‖u‖ := (h.2.2 x u).1

/-- Second-order ambient retraction deviation bound `‖φ(R_x(u)) - φ(x) - dφ_x(u)‖ ≤ β ‖u‖²`. -/
theorem norm_sub_sub_mvfderiv_le (h : HasRetractionLipschitzBounds R φ α β) (x : M)
    (u : TangentSpace I x) : ‖φ (R x u) - φ x - mvfderiv I φ x u‖ ≤ β * ‖u‖ ^ 2 := (h.2.2 x u).2
end HasRetractionLipschitzBounds
end RetractionBounds

/-! ### 2. Vector Transports and Ambient Transport Bounds -/
section VectorTransportDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (M) in
/-- A **vector transport** associated with a retraction `R` on `M`: a family of continuous linear
maps `T_{x, η} : T_x M →L[ℝ] T_{R_x(η)} M` reducing to the identity at `η = 0`. -/
@[ext]
structure VectorTransport (R : RiemannianRetraction I M) where
  /-- The linear transport map along `(x, η)` from `T_x M` to `T_{R_x(η)} M`. -/
  transport : (x : M) → (η : TangentSpace I x) → TangentSpace I x →L[ℝ] TangentSpace I (R x η)
  /-- Transport along the zero tangent vector is the identity after casting along `R_x(0) = x`. -/
  transport_zero : ∀ (x : M) (ξ : TangentSpace I x),
    cast (congrArg (TangentSpace I) (R.map_zero x)) (transport x 0 ξ) = ξ

variable {I}

/-- A vector transport `T` is **isometric** if every `T_{x, η}` preserves Riemannian norms. -/
@[expose] def IsIsometricVectorTransport {R : RiemannianRetraction I M}
    (T : VectorTransport I M R) : Prop :=
  ∀ (x : M) (η ξ : TangentSpace I x), ‖T.transport x η ξ‖ = ‖ξ‖

theorem isIsometricVectorTransport_iff {R : RiemannianRetraction I M}
    {T : VectorTransport I M R} :
    IsIsometricVectorTransport T ↔ ∀ (x : M) (η ξ : TangentSpace I x), ‖T.transport x η ξ‖ = ‖ξ‖ :=
  Iff.rfl

/-- Ambient Lipschitz transport bound with respect to `φ : M → F`:
`‖dφ_{R_x(η)}(T_{x, η}(u)) - dφ_x(u)‖ ≤ ζ ‖η‖ ‖u‖` with `0 ≤ ζ`. -/
@[expose] def HasAmbientTransportBound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {R : RiemannianRetraction I M} (T : VectorTransport I M R) (φ : M → F) (ζ : ℝ) : Prop :=
  0 ≤ ζ ∧ ∀ (x : M) (η u : TangentSpace I x),
    ‖mvfderiv I φ (R x η) (T.transport x η u) - mvfderiv I φ x u‖ ≤ ζ * ‖η‖ * ‖u‖

theorem hasAmbientTransportBound_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {R : RiemannianRetraction I M} {T : VectorTransport I M R} {φ : M → F}
    {ζ : ℝ} : HasAmbientTransportBound T φ ζ ↔ 0 ≤ ζ ∧ ∀ (x : M) (η u : TangentSpace I x),
      ‖mvfderiv I φ (R x η) (T.transport x η u) - mvfderiv I φ x u‖ ≤ ζ * ‖η‖ * ‖u‖ := Iff.rfl
end VectorTransportDefs

/-! ### 3. Retraction Smoothness and Lipschitz Riemannian Gradients -/
section SmoothnessDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A function `f : M → ℝ` is **`L`-retraction-smooth** with respect to `R` if for every
`x ∈ M` and `η ∈ T_x M`, `f(R_x(η)) ≤ f(x) + ⟪grad f(x), η⟫ + (L / 2) ‖η‖²`. -/
@[expose] def IsRetrSmooth (R : RiemannianRetraction I M) (L : ℝ) (f : M → ℝ) : Prop :=
  ∀ (x : M) (η : TangentSpace I x), f (R x η) ≤ f x + ⟪mgradient I f x, η⟫_ℝ + (L / 2) * ‖η‖ ^ 2

theorem isRetrSmooth_iff {R : RiemannianRetraction I M} {L : ℝ} {f : M → ℝ} :
    IsRetrSmooth R L f ↔ ∀ (x : M) (η : TangentSpace I x),
      f (R x η) ≤ f x + ⟪mgradient I f x, η⟫_ℝ + (L / 2) * ‖η‖ ^ 2 := Iff.rfl

/-- Retraction smoothness is monotone in the smoothness parameter `L`. -/
theorem IsRetrSmooth.mono {R : RiemannianRetraction I M} {L₁ L₂ : ℝ} {f : M → ℝ}
    (h : IsRetrSmooth R L₁ f) (hle : L₁ ≤ L₂) : IsRetrSmooth R L₂ f :=
  fun x η ↦ by nlinarith [h x η, sq_nonneg ‖η‖]

/-- A function `f : M → ℝ` has **`L`-Lipschitz Riemannian gradient** with respect to `(R, T)` if
`‖grad f(R_x(η)) - T_{x, η}(grad f(x))‖ ≤ L ‖η‖` for all `x ∈ M`, `η ∈ T_x M`. -/
@[expose] def IsGradLipschitz (R : RiemannianRetraction I M) (T : VectorTransport I M R) (L : ℝ)
    (f : M → ℝ) : Prop :=
  ∀ (x : M) (η : TangentSpace I x),
    ‖mgradient I f (R x η) - T.transport x η (mgradient I f x)‖ ≤ L * ‖η‖

theorem isGradLipschitz_iff {R : RiemannianRetraction I M}
    {T : VectorTransport I M R} {L : ℝ} {f : M → ℝ} :
    IsGradLipschitz R T L f ↔ ∀ (x : M) (η : TangentSpace I x),
      ‖mgradient I f (R x η) - T.transport x η (mgradient I f x)‖ ≤ L * ‖η‖ := Iff.rfl

/-- Gradient Lipschitzness is monotone in the Lipschitz parameter `L`. -/
theorem IsGradLipschitz.mono {R : RiemannianRetraction I M} {T : VectorTransport I M R}
    {L₁ L₂ : ℝ} {f : M → ℝ} (h : IsGradLipschitz R T L₁ f) (hle : L₁ ≤ L₂) :
    IsGradLipschitz R T L₂ f :=
  fun x η ↦ (h x η).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg η))

end SmoothnessDefs

/-! ### 4. Embedded Submanifold Pullback Theorems -/
section PullbackTheorems

/-- **Euclidean descent lemma** in a complete real inner product space: if `f` has `L`-Lipschitz
gradient `g` everywhere, then `f(y) ≤ f(x) + ⟪g(x), y - x⟫ + (L / 2) ‖y - x‖²`. -/
theorem sub_le_inner_add_half_mul_sq_of_lipschitz_grad
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : F → ℝ} {g : F → F} {L : ℝ} (hf : ∀ z, HasGradientAt f (g z) z)
    (hg : ∀ z₁ z₂, ‖g z₁ - g z₂‖ ≤ L * ‖z₁ - z₂‖) (x y : F) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  let d : F := y - x
  let γ : ℝ → F := fun t ↦ x + t • d
  let ψ : ℝ → ℝ := fun t ↦ f (γ t) - f x - t * ⟪g x, d⟫_ℝ - (L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ d t := fun t ↦ by
    simpa [γ] using (hasDerivAt_id t).smul_const d |>.const_add x
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (⟪g (γ t) - g x, d⟫_ℝ - L * t * ‖d‖ ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ f (γ s)) ⟪g (γ t), d⟫_ℝ t := by
      have hfd : HasDerivAt (f ∘ γ) (InnerProductSpace.toDual ℝ F (g (γ t)) d) t :=
        (hf (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      rwa [InnerProductSpace.toDual_apply_apply] at hfd
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪g x, d⟫_ℝ) ⟪g x, d⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g x, d⟫_ℝ
    have h3 : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      convert ((show HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t by
        simpa using hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2) using 1
      ring
    convert ((h1.sub_const (f x)).sub h2).sub h3 using 1; rw [inner_sub_left]
  have hψ_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪g (γ t) - g x, d⟫_ℝ - L * t * ‖d‖ ^ 2 ≤ 0 := by
    intro t ht
    have hlip : ‖g (γ t) - g x‖ ≤ L * (t * ‖d‖) := by
      simpa [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] using hg (γ t) x
    have hmul : ‖g (γ t) - g x‖ * ‖d‖ ≤ L * t * ‖d‖ ^ 2 := by
      calc ‖g (γ t) - g x‖ * ‖d‖
          ≤ (L * (t * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
        _ = L * t * ‖d‖ ^ 2 := by ring
    linarith [real_inner_le_norm (g (γ t) - g x) d]
  have hle : ψ 1 ≤ ψ 0 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hψ_deriv t).hasDerivWithinAt) (fun t ht ↦ hψ_nonpos t (interior_subset ht))
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have hψ0 : ψ 0 = 0 := by simp [ψ, γ]
  have hψ1 : ψ 1 = f y - f x - ⟪g x, y - x⟫_ℝ - (L / 2) * ‖y - x‖ ^ 2 := by simp [ψ, γ, d]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Along a `C¹` isometric immersion `φ : M → F`, the inner product of the intrinsic gradient
`grad(f ∘ φ)(x)` with `u ∈ T_x M` equals the ambient inner product `⟪g(φ x), dφ_x(u)⟫`. -/
theorem inner_mgradient_comp_eq_inner_grad {φ : M → F} (hφ : IsIsometricImmersion I 𝓘(ℝ, F) 1 φ)
    {f : F → ℝ} {g : F → F} {x : M} (hf : HasGradientAt f (g (φ x)) (φ x))
    (u : TangentSpace I x) :
    ⟪mgradient I (f ∘ φ) x, u⟫_ℝ = ⟪g (φ x), mvfderiv I φ x u⟫_ℝ := by
  rw [inner_mgradient,
    mvfderiv_comp_hasFDerivAt hf.hasFDerivAt (hφ.mdifferentiableAt one_ne_zero x) u,
    InnerProductSpace.toDual_apply_apply]

/-- Along a `C¹` isometric immersion `φ : M → F`, the pushforward `dφ_x(grad(f ∘ φ)(x))` equals
the orthogonal projection of the ambient gradient `g(φ x)` onto `range(dφ_x)`. -/
theorem mvfderiv_mgradient_comp_eq_starProjection {φ : M → F}
    (hφ : IsIsometricImmersion I 𝓘(ℝ, F) 1 φ) {f : F → ℝ} {g : F → F} {x : M}
    (hf : HasGradientAt f (g (φ x)) (φ x)) :
    mvfderiv I φ x (mgradient I (f ∘ φ) x) =
      (LinearMap.range (mvfderiv I φ x).toLinearMap).starProjection (g (φ x)) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (LinearMap.mem_range_self (mvfderiv I φ x).toLinearMap _) ?_
  rintro _ ⟨w, rfl⟩
  change ⟪g (φ x) - mvfderiv I φ x (mgradient I (f ∘ φ) x), mvfderiv I φ x w⟫_ℝ = 0
  rw [inner_sub_left, ← inner_mfderiv_eq_inner_mvfderiv, hφ.inner_mfderiv,
    inner_mgradient_comp_eq_inner_grad hφ hf w, sub_self]

/-- Along a `C¹` isometric immersion `φ : M → F`, the intrinsic gradient norm of `f ∘ φ` is at
most the ambient gradient norm `‖g(φ x)‖`. -/
theorem norm_mgradient_comp_le_norm_grad {φ : M → F} (hφ : IsIsometricImmersion I 𝓘(ℝ, F) 1 φ)
    {f : F → ℝ} {g : F → F} {x : M} (hf : HasGradientAt f (g (φ x)) (φ x)) :
    ‖mgradient I (f ∘ φ) x‖ ≤ ‖g (φ x)‖ := by
  rw [← hφ.norm_mfderiv x, norm_mfderiv_eq_norm_mvfderiv,
    mvfderiv_mgradient_comp_eq_starProjection hφ hf]
  exact Submodule.norm_starProjection_apply_le _ _

/-- **Submanifold retraction-smoothness pullback**: if `φ : M → F` is a `C¹` isometric immersion,
`R` satisfies ambient Lipschitz bounds `(α, β)`, `f : F → ℝ` has `L`-Lipschitz ambient gradient `g`
bounded by `G` on `φ(M)`, then `f ∘ φ` is `(α² L + 2 G β)`-retraction-smooth. -/
theorem isRetrSmooth_comp_of_lipschitz_grad
    {R : RiemannianRetraction I M} {φ : M → F} (hφ : IsIsometricImmersion I 𝓘(ℝ, F) 1 φ)
    {α β L G : ℝ} (hR : HasRetractionLipschitzBounds R φ α β)
    {f : F → ℝ} {g : F → F} (hf : ∀ y, HasGradientAt f (g y) y)
    (hL0 : 0 ≤ L) (hg : ∀ y₁ y₂, ‖g y₁ - g y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hG0 : 0 ≤ G) (hG : ∀ x, ‖g (φ x)‖ ≤ G) :
    IsRetrSmooth R (α ^ 2 * L + 2 * G * β) (f ∘ φ) := by
  intro x η
  have hdesc := sub_le_inner_add_half_mul_sq_of_lipschitz_grad hf hg (φ x) (φ (R x η))
  have hsplit : ⟪g (φ x), φ (R x η) - φ x⟫_ℝ =
      ⟪g (φ x), mvfderiv I φ x η⟫_ℝ + ⟪g (φ x), φ (R x η) - φ x - mvfderiv I φ x η⟫_ℝ := by
    rw [← inner_add_right, add_sub_cancel]
  have hgrad : ⟪g (φ x), mvfderiv I φ x η⟫_ℝ = ⟪mgradient I (f ∘ φ) x, η⟫_ℝ :=
    (inner_mgradient_comp_eq_inner_grad hφ (hf (φ x)) η).symm
  have hrem : ⟪g (φ x), φ (R x η) - φ x - mvfderiv I φ x η⟫_ℝ ≤ G * (β * ‖η‖ ^ 2) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul (hG x) (hR.norm_sub_sub_mvfderiv_le x η) (norm_nonneg _) hG0)
  have hL2 : (L / 2) * ‖φ (R x η) - φ x‖ ^ 2 ≤ (L / 2) * (α * ‖η‖) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR.norm_sub_le x η) 2)
      (by linarith)
  change f (φ (R x η)) ≤ f (φ x) + ⟪mgradient I (f ∘ φ) x, η⟫_ℝ +
    ((α ^ 2 * L + 2 * G * β) / 2) * ‖η‖ ^ 2
  nlinarith

/-- **Submanifold Lipschitz Riemannian gradient pullback**: under the hypotheses of
`isRetrSmooth_comp_of_lipschitz_grad`, together with `L_p`-Lipschitz tangent-space orthogonal
projections and ambient transport bound `ζ`, `f ∘ φ` has `((α L_p + ζ) G + α L)`-Lipschitz
Riemannian gradient with respect to `(R, T)`. -/
theorem isGradLipschitz_comp_of_lipschitz_grad
    {R : RiemannianRetraction I M} {T : VectorTransport I M R}
    {φ : M → F} (hφ : IsIsometricImmersion I 𝓘(ℝ, F) 1 φ)
    {α β L G L_p ζ : ℝ} (hR : HasRetractionLipschitzBounds R φ α β)
    (hT : HasAmbientTransportBound T φ ζ) {f : F → ℝ} {g : F → F}
    (hf : ∀ y, HasGradientAt f (g y) y) (hL0 : 0 ≤ L)
    (hg : ∀ y₁ y₂, ‖g y₁ - g y₂‖ ≤ L * ‖y₁ - y₂‖) (hG0 : 0 ≤ G) (hG : ∀ x, ‖g (φ x)‖ ≤ G)
    (hLp0 : 0 ≤ L_p)
    (hP : ∀ x y : M,
      ‖(LinearMap.range (mvfderiv I φ x).toLinearMap).starProjection -
        (LinearMap.range (mvfderiv I φ y).toLinearMap).starProjection‖ ≤ L_p * ‖φ x - φ y‖) :
    IsGradLipschitz R T ((α * L_p + ζ) * G + α * L) (f ∘ φ) := by
  intro x η
  set y : M := R x η
  set Px := (LinearMap.range (mvfderiv I φ x).toLinearMap).starProjection
  set Py := (LinearMap.range (mvfderiv I φ y).toLinearMap).starProjection
  set gx := mgradient I (f ∘ φ) x
  set gy := mgradient I (f ∘ φ) y
  have hnorm_eq : ‖gy - T.transport x η gx‖ =
      ‖mvfderiv I φ y gy - mvfderiv I φ y (T.transport x η gx)‖ := by
    rw [← map_sub, ← norm_mfderiv_eq_norm_mvfderiv, hφ.norm_mfderiv y]
  have hdecomp : mvfderiv I φ y gy - mvfderiv I φ y (T.transport x η gx) =
      Py (g (φ y) - g (φ x)) + (Py - Px) (g (φ x)) -
        (mvfderiv I φ y (T.transport x η gx) - mvfderiv I φ x gx) := by
    rw [mvfderiv_mgradient_comp_eq_starProjection hφ (hf (φ y)),
      mvfderiv_mgradient_comp_eq_starProjection hφ (hf (φ x)), map_sub, sub_apply]; abel
  have h1 : ‖Py (g (φ y) - g (φ x))‖ ≤ α * L * ‖η‖ := by
    calc ‖Py (g (φ y) - g (φ x))‖
        ≤ ‖g (φ y) - g (φ x)‖ := Submodule.norm_starProjection_apply_le _ _
      _ ≤ L * ‖φ y - φ x‖ := hg (φ y) (φ x)
      _ ≤ L * (α * ‖η‖) := mul_le_mul_of_nonneg_left (hR.norm_sub_le x η) hL0
      _ = α * L * ‖η‖ := by ring
  have h2 : ‖(Py - Px) (g (φ x))‖ ≤ α * L_p * G * ‖η‖ := by
    calc ‖(Py - Px) (g (φ x))‖ ≤ ‖Py - Px‖ * ‖g (φ x)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L_p * ‖φ y - φ x‖) * G :=
          mul_le_mul (hP y x) (hG x) (norm_nonneg _) (mul_nonneg hLp0 (norm_nonneg _))
      _ ≤ (L_p * (α * ‖η‖)) * G := by gcongr; exact hR.norm_sub_le x η
      _ = α * L_p * G * ‖η‖ := by ring
  have h3 : ‖mvfderiv I φ y (T.transport x η gx) - mvfderiv I φ x gx‖ ≤ ζ * G * ‖η‖ := by
    calc ‖mvfderiv I φ y (T.transport x η gx) - mvfderiv I φ x gx‖
        ≤ ζ * ‖η‖ * ‖gx‖ := hT.2 x η gx
      _ ≤ ζ * ‖η‖ * G := mul_le_mul_of_nonneg_left
          ((norm_mgradient_comp_le_norm_grad hφ (hf (φ x))).trans (hG x))
          (mul_nonneg hT.1 (norm_nonneg η))
      _ = ζ * G * ‖η‖ := by ring
  rw [hnorm_eq, hdecomp]
  calc ‖Py (g (φ y) - g (φ x)) + (Py - Px) (g (φ x)) -
          (mvfderiv I φ y (T.transport x η gx) - mvfderiv I φ x gx)‖
      ≤ ‖Py (g (φ y) - g (φ x)) + (Py - Px) (g (φ x))‖ +
          ‖mvfderiv I φ y (T.transport x η gx) - mvfderiv I φ x gx‖ := norm_sub_le _ _
    _ ≤ ‖Py (g (φ y) - g (φ x))‖ + ‖(Py - Px) (g (φ x))‖ +
          ‖mvfderiv I φ y (T.transport x η gx) - mvfderiv I φ x gx‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ α * L * ‖η‖ + α * L_p * G * ‖η‖ + ζ * G * ‖η‖ := by linarith
    _ = ((α * L_p + ζ) * G + α * L) * ‖η‖ := by ring

end PullbackTheorems

/-! ### 5. Euclidean Instances -/
section EuclideanInstances
variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The canonical Euclidean retraction `R_x(u) = x + u` on a real inner product space `F`. -/
def euclideanRetraction : RiemannianRetraction 𝓘(ℝ, F) F where
  toFun x u := x + NormedSpace.fromTangentSpace x u
  contMDiff_apply x :=
    ((contDiff_const (c := x)).add (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).contDiff).contMDiff
  map_zero x := by simp
  mfderiv_zero x v := by
    let e : TangentSpace 𝓘(ℝ, F) x →L[ℝ] F :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
    have hfd : HasFDerivAt (fun u : TangentSpace 𝓘(ℝ, F) x ↦ x + e u) e 0 := by
      have h1 : HasFDerivAt (fun u : TangentSpace 𝓘(ℝ, F) x ↦ x + e u)
          ((0 : TangentSpace 𝓘(ℝ, F) x →L[ℝ] F) + e) 0 :=
        (hasFDerivAt_const x (0 : TangentSpace 𝓘(ℝ, F) x)).add e.hasFDerivAt
      simpa only [zero_add] using h1
    have hmf : mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, F) x) 𝓘(ℝ, F)
        (fun u : TangentSpace 𝓘(ℝ, F) x ↦ x + NormedSpace.fromTangentSpace x u) 0
        ((NormedSpace.fromTangentSpace (0 : TangentSpace 𝓘(ℝ, F) x)).symm v) =
        (NormedSpace.fromTangentSpace (x + NormedSpace.fromTangentSpace x 0)).symm
          (NormedSpace.fromTangentSpace x v) := by
      rw [mfderiv_eq_fderiv]; simp only [ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
      exact congrArg (NormedSpace.fromTangentSpace _).symm (congrArg (fun L ↦ L v) hfd.fderiv)
    have hcast : ∀ (y : F) (hy : y = x) (w : TangentSpace 𝓘(ℝ, F) y),
        cast (congrArg (TangentSpace 𝓘(ℝ, F)) hy) w =
          (NormedSpace.fromTangentSpace x).symm (NormedSpace.fromTangentSpace y w) := by
      rintro y rfl w; simp
    rw [hcast _ (by simp), hmf, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply]

@[simp, grind =]
theorem euclideanRetraction_apply (x : F) (u : TangentSpace 𝓘(ℝ, F) x) :
    euclideanRetraction F x u = x + NormedSpace.fromTangentSpace x u := by rfl

/-- The Euclidean retraction satisfies ambient Lipschitz bounds with `α = 1` and any `β > 0`. -/
theorem hasRetractionLipschitzBounds_euclidean {β : ℝ} (hβ : 0 < β) :
    HasRetractionLipschitzBounds (euclideanRetraction F) (id : F → F) 1 β := by
  refine ⟨zero_lt_one, hβ, fun x u ↦ ⟨?_, ?_⟩⟩
  · rw [euclideanRetraction_apply, id_eq, id_eq, add_sub_cancel_left, one_mul,
      norm_tangentSpace_vectorSpace]
  · have hmvf : mvfderiv 𝓘(ℝ, F) (id : F → F) x u = NormedSpace.fromTangentSpace x u := by
      rw [mvfderiv_eq_fderiv, fderiv_id]; rfl
    rw [euclideanRetraction_apply, id_eq, id_eq, hmvf, add_sub_cancel_left, sub_self, norm_zero]
    positivity

/-- The canonical identity vector transport on a real inner product space `F`. -/
def euclideanVectorTransport : VectorTransport 𝓘(ℝ, F) F (euclideanRetraction F) where
  transport x η :=
    (NormedSpace.fromTangentSpace (euclideanRetraction F x η)).symm.toContinuousLinearMap.comp
      (NormedSpace.fromTangentSpace x).toContinuousLinearMap
  transport_zero x ξ := by
    have hcast : ∀ (y : F) (hy : y = x) (w : TangentSpace 𝓘(ℝ, F) y),
        cast (congrArg (TangentSpace 𝓘(ℝ, F)) hy) w =
          (NormedSpace.fromTangentSpace x).symm (NormedSpace.fromTangentSpace y w) := by
      rintro y rfl w; simp
    rw [hcast (euclideanRetraction F x 0) ((euclideanRetraction F).map_zero x)]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The Euclidean identity vector transport is isometric. -/
theorem isIsometricVectorTransport_euclidean :
    IsIsometricVectorTransport (euclideanVectorTransport F) := fun x η ξ ↦ by
  rw [norm_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace]
  simp only [euclideanVectorTransport, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

/-- The Euclidean identity vector transport has zero ambient transport deviation (`ζ = 0`). -/
theorem hasAmbientTransportBound_euclidean :
    HasAmbientTransportBound (euclideanVectorTransport F) (id : F → F) 0 :=
  ⟨le_rfl, fun x η u ↦ by
    have h1 : mvfderiv 𝓘(ℝ, F) (id : F → F) (euclideanRetraction F x η)
        ((euclideanVectorTransport F).transport x η u) = NormedSpace.fromTangentSpace x u := by
      rw [mvfderiv_eq_fderiv, fderiv_id]
      simp only [euclideanVectorTransport, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    have h2 : mvfderiv 𝓘(ℝ, F) (id : F → F) x u = NormedSpace.fromTangentSpace x u := by
      rw [mvfderiv_eq_fderiv, fderiv_id]; rfl
    rw [h1, h2, sub_self, norm_zero]; simp⟩

end EuclideanInstances

/-! ### 6. Round Unit Sphere Instances -/
section SphereInstances
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (n : ℕ) [Fact (Module.finrank ℝ F = n + 1)]

private lemma sphere_norm_add_tangent_sq (x : Metric.sphere (0 : F) 1)
    (u : TangentSpace (𝓡 n) x) :
    ‖(x : F) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x u‖ ^ 2 = 1 + ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, mem_sphere_zero_iff_norm.mp x.2, one_pow,
    inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero, ← norm_tangentSpace_sphere]

private lemma sphere_norm_add_tangent_eq_sqrt (x : Metric.sphere (0 : F) 1)
    (u : TangentSpace (𝓡 n) x) :
    ‖(x : F) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x u‖ = Real.sqrt (1 + ‖u‖ ^ 2) :=
  by rw [← Real.sqrt_sq (norm_nonneg _), sphere_norm_add_tangent_sq n]

private lemma sphere_add_tangent_ne_zero (x : Metric.sphere (0 : F) 1)
    (u : TangentSpace (𝓡 n) x) :
    (x : F) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x u ≠ 0 := fun h0 ↦ by
  have hsq := sphere_norm_add_tangent_sq n x u
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; nlinarith [sq_nonneg ‖u‖]

/-- Normalizing `x + dι_x(u)` yields a point on the unit sphere `Sⁿ`. -/
lemma sphere_radial_mem_sphere (x : Metric.sphere (0 : F) 1) (u : TangentSpace (𝓡 n) x) :
    ‖(x : F) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x u‖⁻¹ •
      ((x : F) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x u) ∈
      Metric.sphere (0 : F) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sphere_add_tangent_ne_zero n x u))]

/-- The **radial (projection) retraction** on the round unit sphere `Sⁿ ⊂ F`:
`R_x(u) = (x + dι_x(u)) / ‖x + dι_x(u)‖`. -/
def sphereRadialRetraction : RiemannianRetraction (𝓡 n) (Metric.sphere (0 : F) 1) where
  toFun x u :=
    ⟨‖(x : F) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x u‖⁻¹ •
      ((x : F) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x u),
      sphere_radial_mem_sphere n x u⟩
  contMDiff_apply x := by
    let g : TangentSpace (𝓡 n) x → F :=
      fun u ↦ (x : F) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x u
    have hg : ContDiff ℝ 1 g := contDiff_const.add (mvfderiv (𝓡 n) Subtype.val x).contDiff
    have hinv : ContDiff ℝ 1 (fun u ↦ ‖g u‖⁻¹) :=
      (hg.norm ℝ (fun u ↦ sphere_add_tangent_ne_zero n x u)).inv
        (fun u ↦ norm_ne_zero_iff.mpr (sphere_add_tangent_ne_zero n x u))
    exact (hinv.smul hg).contMDiff.codRestrict_sphere (fun u ↦ sphere_radial_mem_sphere n x u)
  map_zero x := Subtype.ext <| by
    change ‖(x : F) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x 0‖⁻¹ •
        ((x : F) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x 0) = (x : F)
    rw [_root_.map_zero, add_zero, mem_sphere_zero_iff_norm.mp x.2, inv_one, one_smul]
  mfderiv_zero x v := by
    let ι : Metric.sphere (0 : F) 1 → F := Subtype.val
    let L : TangentSpace (𝓡 n) x →L[ℝ] F := mvfderiv (𝓡 n) ι x
    let g : TangentSpace (𝓡 n) x → F := fun u ↦ (x : F) + L u
    let r : TangentSpace (𝓡 n) x → Metric.sphere (0 : F) 1 :=
      fun u ↦ ⟨‖g u‖⁻¹ • g u, sphere_radial_mem_sphere n x u⟩
    have hr0 : r 0 = x := Subtype.ext <| by
      change ‖(x : F) + L 0‖⁻¹ • ((x : F) + L 0) = (x : F)
      rw [_root_.map_zero, add_zero, mem_sphere_zero_iff_norm.mp x.2, inv_one, one_smul]
    have hg_cd : ContDiff ℝ 1 g := contDiff_const.add L.contDiff
    have hr_md : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 n) x) (𝓡 n) r 0 :=
      ((((hg_cd.norm ℝ (fun u ↦ sphere_add_tangent_ne_zero n x u)).inv
        (fun u ↦ norm_ne_zero_iff.mpr (sphere_add_tangent_ne_zero n x u))).smul
        hg_cd).contMDiff.codRestrict_sphere
        (fun u ↦ sphere_radial_mem_sphere n x u)).mdifferentiable one_ne_zero 0
    have hι_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) ι (r 0) :=
      (contMDiff_coe_sphere (m := 1) (r 0)).mdifferentiableAt one_ne_zero
    have hg0 : g 0 = (x : F) := by simp [g]
    have hng0 : ‖g 0‖ = 1 := by rw [hg0, mem_sphere_zero_iff_norm.mp x.2]
    have hg_fd : HasFDerivAt g L 0 := by
      have h1 : HasFDerivAt (fun u : TangentSpace (𝓡 n) x ↦ (x : F) + L u)
          ((0 : TangentSpace (𝓡 n) x →L[ℝ] F) + L) 0 :=
        (hasFDerivAt_const (x : F) (0 : TangentSpace (𝓡 n) x)).add L.hasFDerivAt
      simpa only [zero_add] using h1
    have hsq_fd : HasFDerivAt (fun u ↦ ‖g u‖ ^ 2) (0 : TangentSpace (𝓡 n) x →L[ℝ] ℝ) 0 := by
      have h1 := hg_fd.norm_sq
      have h0 : 2 • (innerSL ℝ) (g 0) ∘L L = (0 : TangentSpace (𝓡 n) x →L[ℝ] ℝ) := by
        ext w
        simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply,
          hg0, L, ι, inner_coe_mvfderiv_subtypeVal_sphere, smul_zero]
      rwa [h0] at h1
    have hnorm_fd : HasFDerivAt (fun u ↦ ‖g u‖) (0 : TangentSpace (𝓡 n) x →L[ℝ] ℝ) 0 := by
      have hcomp := (Real.hasDerivAt_sqrt (x := ‖g 0‖ ^ 2)
        (by rw [hng0]; norm_num)).comp_hasFDerivAt 0 hsq_fd
      rw [show ((fun t : ℝ ↦ Real.sqrt t) ∘ fun u ↦ ‖g u‖ ^ 2) = fun u ↦ ‖g u‖ from
        funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)] at hcomp
      simpa using hcomp
    have hinv_fd : HasFDerivAt (fun u ↦ ‖g u‖⁻¹) (0 : TangentSpace (𝓡 n) x →L[ℝ] ℝ) 0 := by
      simpa [Function.comp_def] using
        (hasDerivAt_inv (x := ‖g 0‖) (by rw [hng0]; norm_num)).comp_hasFDerivAt 0 hnorm_fd
    have hprod_fd : HasFDerivAt (ι ∘ r) L 0 := by
      have hsm : HasFDerivAt (fun u ↦ ‖g u‖⁻¹ • g u)
          (‖g 0‖⁻¹ • L + (0 : TangentSpace (𝓡 n) x →L[ℝ] ℝ).smulRight (g 0)) 0 :=
        hinv_fd.smul hg_fd
      simpa [ι, r, Function.comp_def, hng0] using hsm
    have hmvf : mvfderiv 𝓘(ℝ, TangentSpace (𝓡 n) x) (ι ∘ r) 0
        ((NormedSpace.fromTangentSpace (0 : TangentSpace (𝓡 n) x)).symm v) = L v := by
      rw [mvfderiv_eq_fderiv, hprod_fd.fderiv]; simp
    have hcomp := mvfderiv_comp_apply (I := 𝓡 n) (I' := 𝓘(ℝ, TangentSpace (𝓡 n) x))
      (f := r) (g := ι) (0 : TangentSpace (𝓡 n) x) hι_md hr_md
      ((NormedSpace.fromTangentSpace (0 : TangentSpace (𝓡 n) x)).symm v)
    have hcast_mvf : ∀ (y : Metric.sphere (0 : F) 1) (hy : y = x) (w : TangentSpace (𝓡 n) y),
        mvfderiv (𝓡 n) ι y w = mvfderiv (𝓡 n) ι x (cast (congrArg (TangentSpace (𝓡 n)) hy) w) := by
      rintro y rfl w; rfl
    exact injective_mvfderiv_subtypeVal_sphere x (by rw [← hcast_mvf (r 0) hr0, ← hcomp, hmvf])

@[simp, grind =]
theorem coe_sphereRadialRetraction_apply (x : Metric.sphere (0 : F) 1)
    (u : TangentSpace (𝓡 n) x) :
    (sphereRadialRetraction n x u : F) =
      ‖(x : F) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x u‖⁻¹ •
        ((x : F) + mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x u) := by rfl

/-- **Sharp ambient Lipschitz bounds for the spherical radial retraction**:
`‖R_x(u) - x‖ ≤ ‖u‖` (`α = 1`) and `‖R_x(u) - x - dι_x(u)‖ ≤ (1 / 2) ‖u‖²` (`β = 1 / 2`). -/
theorem hasRetractionLipschitzBounds_sphereRadialRetraction :
    HasRetractionLipschitzBounds (sphereRadialRetraction (F := F) n)
      ((↑) : Metric.sphere (0 : F) 1 → F) 1 (1 / 2) := by
  refine ⟨zero_lt_one, by norm_num, fun x u ↦ ?_⟩
  set v : F := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x u
  set r : ℝ := ‖u‖
  set s : ℝ := Real.sqrt (1 + r ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hs_ge1 : 1 ≤ s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
  have hnorm_xv : ‖(x : F) + v‖ = s := sphere_norm_add_tangent_eq_sqrt n x u
  have hx_norm : ‖(x : F)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hvx_inner : ⟪v, (x : F)⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_coe_mvfderiv_subtypeVal_sphere]
  have hR_coe : (sphereRadialRetraction n x u : F) = s⁻¹ • ((x : F) + v) := by
    rw [coe_sphereRadialRetraction_apply, hnorm_xv]
  constructor
  · have hsq : ‖(sphereRadialRetraction n x u : F) - (x : F)‖ ^ 2 = 2 - 2 * s⁻¹ := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp (sphereRadialRetraction n x u).2,
        hx_norm, hR_coe, inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hx_norm,
        hvx_inner]
      simp [s]; ring
    have hle_sq : 2 - 2 * s⁻¹ ≤ r ^ 2 := by
      have h1 : 2 * s - 2 ≤ r ^ 2 * s := by
        have hdiff : s - 1 = r ^ 2 / (s + 1) := by
          field_simp [show s + 1 ≠ 0 by linarith]; linarith [hs_sq]
        have h2 : 2 / (s + 1) ≤ s := by rw [div_le_iff₀ (by linarith)]; nlinarith [hs_ge1]
        have h3 : 2 * (s - 1) = r ^ 2 * (2 / (s + 1)) := by rw [hdiff]; ring
        nlinarith [sq_nonneg r]
      have h3 : (2 * s - 2) / s = 2 - 2 * s⁻¹ := by field_simp [hs_pos.ne']
      linarith [(div_le_iff₀ hs_pos).mpr h1]
    have hgoal_sq : ‖(sphereRadialRetraction n x u : F) - (x : F)‖ ^ 2 ≤ (1 * r) ^ 2 := by
      rw [hsq, one_mul]; exact hle_sq
    nlinarith [hgoal_sq, norm_nonneg ((sphereRadialRetraction n x u : F) - (x : F)), norm_nonneg u]
  · have hdiff : (sphereRadialRetraction n x u : F) - (x : F) - v = (s⁻¹ - 1) • ((x : F) + v) := by
      rw [hR_coe, sub_smul, one_smul]; abel
    rw [hdiff, norm_smul, hnorm_xv, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [inv_le_one_of_one_le₀ hs_ge1])]
    have heq : -(s⁻¹ - 1) * s = s - 1 := by field_simp [hs_pos.ne']; ring
    rw [heq]; nlinarith [hs_sq, hs_ge1]

/-- Auxiliary linear map in ambient space `F` representing parallel transport along the great
circle from `x` to `y` on `Sⁿ`: `v ↦ v - (⟪y, v⟫ / (1 + ⟪x, y⟫)) • (x + y)`. -/
def sphereTransportAmbient (x y : Metric.sphere (0 : F) 1) : F →L[ℝ] F :=
  ContinuousLinearMap.id ℝ F -
    ((1 + ⟪(x : F), (y : F)⟫_ℝ)⁻¹ • (innerSL ℝ (y : F))).smulRight ((x : F) + (y : F))

@[simp, grind =]
theorem sphereTransportAmbient_apply (x y : Metric.sphere (0 : F) 1) (v : F) :
    sphereTransportAmbient x y v =
      v - ((1 + ⟪(x : F), (y : F)⟫_ℝ)⁻¹ * ⟪(y : F), v⟫_ℝ) • ((x : F) + (y : F)) := by
  simp [sphereTransportAmbient]

private lemma inner_sphere_radial_pos (x : Metric.sphere (0 : F) 1)
    (η : TangentSpace (𝓡 n) x) : 0 < ⟪(x : F), (sphereRadialRetraction n x η : F)⟫_ℝ := by
  rw [coe_sphereRadialRetraction_apply, sphere_norm_add_tangent_eq_sqrt n x η, inner_smul_right,
    inner_add_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow,
    inner_coe_mvfderiv_subtypeVal_sphere, add_zero, mul_one]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- Image of any ambient vector under `sphereTransportAmbient x y` lies in `yᗮ`
whenever `1 + ⟪x, y⟫ ≠ 0`. -/
lemma sphereTransportAmbient_mem_orth {x y : Metric.sphere (0 : F) 1}
    (hxy : 1 + ⟪(x : F), (y : F)⟫_ℝ ≠ 0) {v : F} :
    sphereTransportAmbient x y v ∈ (ℝ ∙ (y : F))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, sphereTransportAmbient_apply,
    inner_sub_right, inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp y.2, one_pow,
    show ⟪(y : F), (x : F)⟫_ℝ = ⟪(x : F), (y : F)⟫_ℝ from real_inner_comm _ _]
  have hcancel : (1 + ⟪(x : F), (y : F)⟫_ℝ)⁻¹ * ⟪(y : F), v⟫_ℝ *
      (⟪(x : F), (y : F)⟫_ℝ + 1) = ⟪(y : F), v⟫_ℝ := by
    rw [add_comm (⟪(x : F), (y : F)⟫_ℝ) 1]; field_simp [hxy]
  rw [hcancel, sub_self]

private lemma sphereTransportAmbient_norm {x y : Metric.sphere (0 : F) 1}
    (hxy : 1 + ⟪(x : F), (y : F)⟫_ℝ ≠ 0) {v : F} (hv : ⟪(x : F), v⟫_ℝ = 0) :
    ‖sphereTransportAmbient x y v‖ = ‖v‖ := by
  have hnorm_xy : ‖(x : F) + (y : F)‖ ^ 2 = 2 * (1 + ⟪(x : F), (y : F)⟫_ℝ) := by
    rw [norm_add_sq_real, mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2]; ring
  have hv_xy : ⟪v, (x : F) + (y : F)⟫_ℝ = ⟪(y : F), v⟫_ℝ := by
    rw [inner_add_right, show ⟪v, (x : F)⟫_ℝ = 0 by rw [real_inner_comm, hv], zero_add,
      real_inner_comm]
  set c : ℝ := (1 + ⟪(x : F), (y : F)⟫_ℝ)⁻¹ * ⟪(y : F), v⟫_ℝ
  have hsq : ‖sphereTransportAmbient x y v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [sphereTransportAmbient_apply, norm_sub_sq_real, inner_smul_right, hv_xy,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_xy]
    have hc : c ^ 2 * (2 * (1 + ⟪(x : F), (y : F)⟫_ℝ)) = 2 * c * ⟪(y : F), v⟫_ℝ := by
      simp only [c]; field_simp [hxy]
    linarith
  nlinarith [norm_nonneg (sphereTransportAmbient x y v), norm_nonneg v]

private lemma mvfderiv_coe_sphereTangentEquiv_symm (y : Metric.sphere (0 : F) 1)
    (z : (ℝ ∙ (y : F))ᗮ) :
    mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) y
      (((sphereTangentEquiv (n := n) y).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap) z) = (z : F) := by
  change mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) y
    ((sphereTangentEquiv (n := n) y).symm z) = (z : F)
  rw [mvfderiv_apply_eq_mfderiv_apply, ← coe_sphereTangentEquiv_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- The **isometric great-circle vector transport** on the round unit sphere `Sⁿ ⊂ F` along the
radial retraction `sphereRadialRetraction`, given in ambient coordinates by
`v ↦ v - (⟪R_x(η), v⟫ / (1 + ⟪x, R_x(η)⟫)) • (x + R_x(η))`. -/
def sphereIsometricVectorTransport :
    VectorTransport (𝓡 n) (Metric.sphere (0 : F) 1) (sphereRadialRetraction n) where
  transport x η :=
    (sphereTangentEquiv (n := n) (sphereRadialRetraction n x η)).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap.comp
      (((sphereTransportAmbient x (sphereRadialRetraction n x η)).comp
        (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x)).codRestrict
          (ℝ ∙ (sphereRadialRetraction n x η : F))ᗮ
          fun _ ↦ sphereTransportAmbient_mem_orth (by linarith [inner_sphere_radial_pos n x η]))
  transport_zero x ξ := by
    have hcast : ∀ (y : Metric.sphere (0 : F) 1) (hy : y = x) (w : TangentSpace (𝓡 n) y),
        mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x
          (cast (congrArg (TangentSpace (𝓡 n)) hy) w) =
        mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) y w := by rintro y rfl w; rfl
    apply injective_mvfderiv_subtypeVal_sphere x
    rw [hcast (sphereRadialRetraction n x 0) ((sphereRadialRetraction n).map_zero x),
      ContinuousLinearMap.comp_apply, mvfderiv_coe_sphereTangentEquiv_symm n]
    change sphereTransportAmbient x (sphereRadialRetraction n x 0)
        (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x ξ) =
      mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x ξ
    rw [sphereTransportAmbient_apply, (sphereRadialRetraction n).apply_zero,
      inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, zero_smul, sub_zero]

/-- Ambient coordinate formula for `sphereIsometricVectorTransport`. -/
theorem mvfderiv_coe_sphereIsometricVectorTransport (x : Metric.sphere (0 : F) 1)
    (η ξ : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) (sphereRadialRetraction n x η)
        ((sphereIsometricVectorTransport n).transport x η ξ) =
      mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x ξ -
        ((1 + ⟪(x : F), (sphereRadialRetraction n x η : F)⟫_ℝ)⁻¹ *
          ⟪(sphereRadialRetraction n x η : F),
            mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x ξ⟫_ℝ) •
          ((x : F) + (sphereRadialRetraction n x η : F)) := by
  have hdef : (sphereIsometricVectorTransport n).transport x η ξ =
      ((sphereTangentEquiv (n := n) (sphereRadialRetraction n x η)).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap)
        ((((sphereTransportAmbient x (sphereRadialRetraction n x η)).comp
          (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x)).codRestrict
            (ℝ ∙ (sphereRadialRetraction n x η : F))ᗮ
            fun _ ↦ sphereTransportAmbient_mem_orth (by linarith [inner_sphere_radial_pos n x η]))
          ξ) := rfl
  rw [hdef, mvfderiv_coe_sphereTangentEquiv_symm n]
  exact sphereTransportAmbient_apply x (sphereRadialRetraction n x η) _

/-- The spherical great-circle vector transport is isometric. -/
theorem isIsometricVectorTransport_sphereIsometricVectorTransport :
    IsIsometricVectorTransport (sphereIsometricVectorTransport (F := F) n) := by
  intro x η ξ
  have hxy : 1 + ⟪(x : F), (sphereRadialRetraction n x η : F)⟫_ℝ ≠ 0 := by
    linarith [inner_sphere_radial_pos n x η]
  rw [norm_tangentSpace_sphere, norm_tangentSpace_sphere,
    mvfderiv_coe_sphereIsometricVectorTransport n, ← sphereTransportAmbient_apply]
  exact sphereTransportAmbient_norm hxy (inner_coe_mvfderiv_subtypeVal_sphere x ξ)

/-- The spherical great-circle vector transport satisfies the ambient transport bound with
`ζ = √2`. -/
theorem hasAmbientTransportBound_sphereIsometricVectorTransport :
    HasAmbientTransportBound (sphereIsometricVectorTransport (F := F) n)
      ((↑) : Metric.sphere (0 : F) 1 → F) (Real.sqrt 2) := by
  refine ⟨Real.sqrt_nonneg 2, fun x η u ↦ ?_⟩
  set y : Metric.sphere (0 : F) 1 := sphereRadialRetraction n x η
  set v : F := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x u
  set c : ℝ := 1 + ⟪(x : F), (y : F)⟫_ℝ
  have hc_pos : 0 < c := by linarith [inner_sphere_radial_pos n x η]
  have hc_ge1 : 1 ≤ c := by linarith [inner_sphere_radial_pos n x η]
  have hsub : mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) y
      ((sphereIsometricVectorTransport n).transport x η u) - v =
      -(c⁻¹ * ⟪(y : F), v⟫_ℝ) • ((x : F) + (y : F)) := by
    rw [mvfderiv_coe_sphereIsometricVectorTransport n]
    simp only [y, v, c, sub_sub_cancel_left, neg_smul]
  have hy_inner_v : ⟪(y : F), v⟫_ℝ = ⟪(y : F) - (x : F), v⟫_ℝ := by
    rw [inner_sub_left, inner_coe_mvfderiv_subtypeVal_sphere, sub_zero]
  have hyx_le : ‖(y : F) - (x : F)‖ ≤ ‖η‖ := by
    simpa [y] using (hasRetractionLipschitzBounds_sphereRadialRetraction n).norm_sub_le x η
  have hnorm_xy : ‖(x : F) + (y : F)‖ = Real.sqrt (2 * c) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, mem_sphere_zero_iff_norm.mp x.2,
      mem_sphere_zero_iff_norm.mp y.2]
    congr 1; simp only [c]; ring
  have hratio : c⁻¹ * Real.sqrt (2 * c) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_mul zero_le_two c]
    have hinv_sqrt : c⁻¹ * Real.sqrt c ≤ 1 := by
      have hsq : (c⁻¹ * Real.sqrt c) ^ 2 = c⁻¹ := by
        rw [mul_pow, Real.sq_sqrt hc_pos.le]; field_simp [hc_pos.ne']
      nlinarith [inv_le_one_of_one_le₀ hc_ge1,
        mul_nonneg (inv_nonneg.mpr hc_pos.le) (Real.sqrt_nonneg c)]
    nlinarith [Real.sqrt_nonneg 2]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hc_pos),
    hnorm_xy]
  calc c⁻¹ * |⟪(y : F), v⟫_ℝ| * Real.sqrt (2 * c)
      = (c⁻¹ * Real.sqrt (2 * c)) * |⟪(y : F) - (x : F), v⟫_ℝ| := by rw [hy_inner_v]; ring
    _ ≤ Real.sqrt 2 * (‖(y : F) - (x : F)‖ * ‖v‖) :=
        mul_le_mul hratio (abs_real_inner_le_norm _ _) (abs_nonneg _) (Real.sqrt_nonneg 2)
    _ ≤ Real.sqrt 2 * (‖η‖ * ‖u‖) := by
        rw [show ‖v‖ = ‖u‖ from (norm_tangentSpace_sphere x u).symm]; gcongr
    _ = Real.sqrt 2 * ‖η‖ * ‖u‖ := by ring

/-- **Lipschitz continuity of the tangent-space orthogonal projection on `Sⁿ`** with constant
`L_p = 2`: `‖P_{T_x Sⁿ} - P_{T_y Sⁿ}‖ ≤ 2 ‖x - y‖`. -/
theorem lipschitz_starProjection_sphere (x y : Metric.sphere (0 : F) 1) :
    ‖(LinearMap.range
        (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x).toLinearMap).starProjection -
      (LinearMap.range
        (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) y).toLinearMap).starProjection‖ ≤
      2 * ‖(x : F) - (y : F)‖ := by
  have hproj (z : Metric.sphere (0 : F) 1) (w : F) :
      (LinearMap.range
          (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) z).toLinearMap).starProjection w =
        w - ⟪(z : F), w⟫_ℝ • (z : F) := by
    have hz1 : ⟪(z : F), (z : F)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.2, one_pow]
    have hmem_iff (u : F) :
        u ∈ LinearMap.range (mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) z).toLinearMap ↔
          ⟪(z : F), u⟫_ℝ = 0 := by
      rw [range_mvfderiv_subtypeVal z, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (by rw [hmem_iff, inner_sub_right, inner_smul_right, hz1, mul_one, sub_self])
      fun u hu ↦ by rw [sub_sub_cancel, inner_smul_left, (hmem_iff u).mp hu]; simp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [sub_apply, hproj x w, hproj y w, show (w - ⟪(x : F), w⟫_ℝ • (x : F)) -
    (w - ⟪(y : F), w⟫_ℝ • (y : F)) = ⟪(y : F) - (x : F), w⟫_ℝ • (y : F) +
      ⟪(x : F), w⟫_ℝ • ((y : F) - (x : F)) by rw [inner_sub_left, sub_smul, smul_sub]; abel]
  calc ‖⟪(y : F) - (x : F), w⟫_ℝ • (y : F) + ⟪(x : F), w⟫_ℝ • ((y : F) - (x : F))‖
      ≤ ‖⟪(y : F) - (x : F), w⟫_ℝ • (y : F)‖ + ‖⟪(x : F), w⟫_ℝ • ((y : F) - (x : F))‖ :=
        norm_add_le _ _
    _ = |⟪(y : F) - (x : F), w⟫_ℝ| * 1 + |⟪(x : F), w⟫_ℝ| * ‖(y : F) - (x : F)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mem_sphere_zero_iff_norm.mp y.2]
    _ ≤ (‖(y : F) - (x : F)‖ * ‖w‖) * 1 + (‖(x : F)‖ * ‖w‖) * ‖(y : F) - (x : F)‖ := by
        gcongr <;> exact abs_real_inner_le_norm _ _
    _ = 2 * ‖(x : F) - (y : F)‖ * ‖w‖ := by
        rw [mem_sphere_zero_iff_norm.mp x.2, norm_sub_rev (y : F) (x : F)]; ring

end SphereInstances

/-! ### 7. Riemannian Gradient Descent (RGD) Convergence -/
section RiemannianGradientDescent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Single step of **Riemannian gradient descent (RGD)**: `x⁺ = R_x(-α · grad f(x))`. -/
@[expose] def rgdStep (R : RiemannianRetraction I M) (f : M → ℝ) (α : ℝ) (x : M) : M :=
  R x ((-α) • mgradient I f x)

theorem rgdStep_def (R : RiemannianRetraction I M) (f : M → ℝ) (α : ℝ) (x : M) :
    rgdStep R f α x = R x ((-α) • mgradient I f x) := rfl

/-- Sequence of **Riemannian gradient descent (RGD)** iterates starting from `x₀`:
`x_{t+1} = R_{x_t}(-α · grad f(x_t))`. -/
@[expose] def rgdIter (R : RiemannianRetraction I M) (f : M → ℝ) (α : ℝ) (x₀ : M) : ℕ → M
  | 0 => x₀
  | t + 1 => rgdStep R f α (rgdIter R f α x₀ t)

@[simp, grind =] theorem rgdIter_zero (R : RiemannianRetraction I M) (f : M → ℝ) (α : ℝ) (x₀ : M) :
    rgdIter R f α x₀ 0 = x₀ := rfl

@[simp, grind =] theorem rgdIter_succ (R : RiemannianRetraction I M) (f : M → ℝ) (α : ℝ) (x₀ : M)
    (t : ℕ) : rgdIter R f α x₀ (t + 1) = rgdStep R f α (rgdIter R f α x₀ t) := rfl

/-- **Sufficient decrease lemma for RGD**: if `f` is `L`-retraction-smooth (`0 < L`), then a step
with stepsize `L⁻¹` decreases `f` by at least `(1 / (2 L)) ‖grad f(x)‖²`. -/
theorem rgd_descent_step {R : RiemannianRetraction I M} {L : ℝ} {f : M → ℝ}
    (hf : IsRetrSmooth R L f) (hL : 0 < L) (x : M) :
    f (rgdStep R f L⁻¹ x) ≤ f x - (1 / (2 * L)) * ‖mgradient I f x‖ ^ 2 := by
  have h := hf x ((-L⁻¹) • mgradient I f x)
  rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.mpr hL), mul_pow] at h
  have hsimp : f x + -L⁻¹ * ‖mgradient I f x‖ ^ 2 + L / 2 * ((L⁻¹) ^ 2 * ‖mgradient I f x‖ ^ 2) =
      f x - (1 / (2 * L)) * ‖mgradient I f x‖ ^ 2 := by field_simp [hL.ne']; ring
  rw [rgdStep_def]; linarith

/-- **RGD minimum squared gradient norm bound**: after `T ≥ 1` iterations with stepsize `L⁻¹`,
the minimum squared Riemannian gradient norm over `t ∈ {0, …, T - 1}` is at most
`2 L (f(x₀) - f_min) / T`. -/
theorem rgd_min_grad_norm_sq_le {R : RiemannianRetraction I M} {L f_min : ℝ} {f : M → ℝ}
    (hf : IsRetrSmooth R L f) (hL : 0 < L) (hmin : ∀ x, f_min ≤ f x) (x₀ : M)
    {T : ℕ} (hT : (Finset.range T).Nonempty) :
    (Finset.range T).inf' hT (fun t ↦ ‖mgradient I f (rgdIter R f L⁻¹ x₀ t)‖ ^ 2) ≤
      2 * L * (f x₀ - f_min) / T := by
  have hTpos : (0 : ℝ) < T :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.nonempty_range_iff.mp hT))
  have hsum_le : ∑ t ∈ Finset.range T,
      (1 / (2 * L)) * ‖mgradient I f (rgdIter R f L⁻¹ x₀ t)‖ ^ 2 ≤
      f x₀ - f (rgdIter R f L⁻¹ x₀ T) := by
    calc ∑ t ∈ Finset.range T, (1 / (2 * L)) * ‖mgradient I f (rgdIter R f L⁻¹ x₀ t)‖ ^ 2
        ≤ ∑ t ∈ Finset.range T, (f (rgdIter R f L⁻¹ x₀ t) - f (rgdIter R f L⁻¹ x₀ (t + 1))) :=
          Finset.sum_le_sum fun t _ ↦ by
            have hd := rgd_descent_step hf hL (rgdIter R f L⁻¹ x₀ t); rw [rgdIter_succ]; linarith
      _ = f x₀ - f (rgdIter R f L⁻¹ x₀ T) := by
          simpa using Finset.sum_range_sub' (fun t ↦ f (rgdIter R f L⁻¹ x₀ t)) T
  have hinf_le_sum :
      (T : ℝ) * (Finset.range T).inf' hT (fun t ↦ ‖mgradient I f (rgdIter R f L⁻¹ x₀ t)‖ ^ 2) ≤
      ∑ t ∈ Finset.range T, ‖mgradient I f (rgdIter R f L⁻¹ x₀ t)‖ ^ 2 := by
    calc (T : ℝ) * (Finset.range T).inf' hT (fun t ↦ ‖mgradient I f (rgdIter R f L⁻¹ x₀ t)‖ ^ 2)
        = ∑ _t ∈ Finset.range T,
            (Finset.range T).inf' hT (fun s ↦ ‖mgradient I f (rgdIter R f L⁻¹ x₀ s)‖ ^ 2) := by simp
      _ ≤ ∑ t ∈ Finset.range T, ‖mgradient I f (rgdIter R f L⁻¹ x₀ t)‖ ^ 2 :=
          Finset.sum_le_sum fun t ht ↦ Finset.inf'_le _ ht
  rw [← Finset.mul_sum] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left
    (hsum_le.trans (sub_le_sub_left (hmin _) _)) (by linarith : 0 ≤ 2 * L)
  have hcancel : 2 * L * (1 / (2 * L)) = 1 := by field_simp [hL.ne']
  have hsum_bound : ∑ t ∈ Finset.range T, ‖mgradient I f (rgdIter R f L⁻¹ x₀ t)‖ ^ 2 ≤
      2 * L * (f x₀ - f_min) := by
    linarith [show 2 * L * (1 / (2 * L) *
        ∑ t ∈ Finset.range T, ‖mgradient I f (rgdIter R f L⁻¹ x₀ t)‖ ^ 2) =
        ∑ t ∈ Finset.range T, ‖mgradient I f (rgdIter R f L⁻¹ x₀ t)‖ ^ 2 by
      rw [← mul_assoc, hcancel, one_mul]]
  exact (le_div_iff₀ hTpos).mpr (by linarith [hinf_le_sum.trans hsum_bound])

/-- **RGD `O(1/√T)` stationarity rate** over `t < T` (`0 < T`): there exists `t < T` with
`‖grad f(x_t)‖ ≤ √(2 L (f(x₀) - f_min)) / √T`. -/
theorem rgd_exists_grad_norm_le {R : RiemannianRetraction I M} {L f_min : ℝ} {f : M → ℝ}
    (hf : IsRetrSmooth R L f) (hL : 0 < L) (hmin : ∀ x, f_min ≤ f x) (x₀ : M)
    {T : ℕ} (hT : 0 < T) :
    ∃ t < T, ‖mgradient I f (rgdIter R f L⁻¹ x₀ t)‖ ≤
      Real.sqrt (2 * L * (f x₀ - f_min)) / Real.sqrt T := by
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_inf' hne
    (fun s ↦ ‖mgradient I f (rgdIter R f L⁻¹ x₀ s)‖ ^ 2)
  refine ⟨t, Finset.mem_range.mp ht, ?_⟩
  rw [← Real.sqrt_div (mul_nonneg (by linarith) (sub_nonneg.mpr (hmin x₀))),
    ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (hteq ▸ rgd_min_grad_norm_sq_le hf hL hmin x₀ hne)

/-- **RGD `O(1/√(T + 1))` stationarity rate** over `t ≤ T`: there exists `t ≤ T` with
`‖grad f(x_t)‖ ≤ √(2 L (f(x₀) - f_min)) / √(T + 1)`. -/
theorem rgd_exists_grad_norm_le_succ {R : RiemannianRetraction I M} {L f_min : ℝ} {f : M → ℝ}
    (hf : IsRetrSmooth R L f) (hL : 0 < L) (hmin : ∀ x, f_min ≤ f x) (x₀ : M) (T : ℕ) :
    ∃ t ≤ T, ‖mgradient I f (rgdIter R f L⁻¹ x₀ t)‖ ≤
      Real.sqrt (2 * L * (f x₀ - f_min)) / Real.sqrt (T + 1) := by
  obtain ⟨t, ht, hle⟩ := rgd_exists_grad_norm_le hf hL hmin x₀ (Nat.succ_pos T)
  exact ⟨t, Nat.lt_succ_iff.mp ht, by simpa [Nat.cast_add, Nat.cast_one] using hle⟩

end RiemannianGradientDescent
end RiemannianRetraction
end PaperLib.Optimization
end
