module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Embedded Second Fundamental Form and Curvature Bounds

This module develops extrinsic normal acceleration, the pointwise second fundamental form operator
norm, and uniform second fundamental form bounds for subsets (in particular, embedded
submanifolds) of a finite-dimensional real inner product space `E`.

Given a subset `S ⊆ E`, a point `x : E`, and an ambient vector `a : E`, the normal acceleration
`Manifold.normalAcceleration S x a` is the orthogonal projection of `a` onto the normal space
`(submanifoldTangentSubspace 𝓘(ℝ, E) S x)ᗮ`. Measuring the supremum of
`‖normalAcceleration S x (deriv (deriv γ) 0)‖` over all unit-speed `C²` curves `γ : ℝ → E`
staying in `S` near `0` with `γ 0 = x` defines the pointwise operator norm
`Manifold.secondFundamentalFormOpNorm S x` and the uniform curvature bound
`Manifold.HasBoundedSecondFundamentalForm S C`.

## Main definitions

* `Manifold.normalAcceleration`: orthogonal projection of an ambient acceleration vector onto
  `(submanifoldTangentSubspace 𝓘(ℝ, E) S x)ᗮ`.
* `Manifold.secondFundamentalFormOpNorm`: supremum of normal acceleration norms over unit-speed
  `C²` curves in `S` passing through `x`.
* `Manifold.HasBoundedSecondFundamentalForm`: uniform bound `C ≥ 0` on the normal acceleration of
  all unit-speed `C²` curves in `S`.

## Main results

* `Manifold.normalAcceleration_mem_orthogonal`, `Manifold.inner_normalAcceleration_eq_zero`,
  `Manifold.norm_normalAcceleration_le`: fundamental orthogonal projection properties.
* `Manifold.HasBoundedSecondFundamentalForm.secondFundamentalFormOpNorm_le`,
  `Manifold.HasBoundedSecondFundamentalForm.mono`: comparison with the pointwise operator norm and
  monotonicity in the bound.
* `Manifold.HasBoundedSecondFundamentalForm.norm_secondFundamentalForm_le`: bridge showing that a
  uniform bound on `S` controls `‖TauCeti.secondFundamentalForm ℝ i y v v‖` for every local `C²`
  parametrization `i` of `S` with unit tangent image `‖fderiv ℝ i y v‖ = 1`.
* `Manifold.hasBoundedSecondFundamentalForm_sphere`: spheres `Metric.sphere 0 R` (`R > 0`) have
  second fundamental form bounded by `R⁻¹`.
* `Manifold.hasBoundedSecondFundamentalForm_submodule`: linear subspaces `(W : Set E)` are totally
  geodesic, with second fundamental form bounded by `0`.
-/

public section

open Filter Topology
open scoped Manifold InnerProductSpace

namespace Manifold

/-! ### Normal acceleration -/

section NormalAcceleration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The normal component of an ambient acceleration vector `a : E` relative to the intrinsic
tangent subspace of `S ⊆ E` at `x : E`. -/
noncomputable def normalAcceleration (S : Set E) (x : E) (a : E) : E :=
  (Submodule.orthogonal (E := E) (submanifoldTangentSubspace 𝓘(ℝ, E) S x)).starProjection a

/-- Unapplied definitional unfolding of `Manifold.normalAcceleration`. -/
theorem normalAcceleration_def (S : Set E) (x : E) :
    normalAcceleration S x =
      fun a ↦
        (Submodule.orthogonal (E := E) (submanifoldTangentSubspace 𝓘(ℝ, E) S x)).starProjection
          a := by
  rfl

/-- Pointwise evaluation formula for `Manifold.normalAcceleration`. -/
@[simp]
theorem normalAcceleration_apply (S : Set E) (x a : E) :
    normalAcceleration S x a =
      (Submodule.orthogonal (E := E) (submanifoldTangentSubspace 𝓘(ℝ, E) S x)).starProjection
        a := by
  rfl

/-- The normal acceleration lies in the orthogonal complement of the tangent subspace. -/
theorem normalAcceleration_mem_orthogonal (S : Set E) (x a : E) :
    normalAcceleration S x a ∈
      Submodule.orthogonal (E := E) (submanifoldTangentSubspace 𝓘(ℝ, E) S x) :=
  Submodule.starProjection_apply_mem _ a

/-- The normal acceleration is orthogonal to every tangent vector in
`submanifoldTangentSubspace 𝓘(ℝ, E) S x`. -/
theorem inner_normalAcceleration_eq_zero {S : Set E} {x a v : E}
    (hv : v ∈ submanifoldTangentSubspace 𝓘(ℝ, E) S x) :
    ⟪normalAcceleration S x a, v⟫_ℝ = 0 := by
  let K : Submodule ℝ E := submanifoldTangentSubspace 𝓘(ℝ, E) S x
  have hvK : v ∈ K := hv
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal hvK (normalAcceleration_mem_orthogonal S x a)

/-- Orthogonal projection does not increase norm: `‖normalAcceleration S x a‖ ≤ ‖a‖`. -/
theorem norm_normalAcceleration_le (S : Set E) (x a : E) :
    ‖normalAcceleration S x a‖ ≤ ‖a‖ :=
  Submodule.norm_starProjection_apply_le _ a

/-- Pairing `normalAcceleration S x a` with any normal vector `ν` recovers `⟪ν, a⟫_ℝ`. -/
theorem inner_normalAcceleration_of_mem_orthogonal {S : Set E} {x a ν : E}
    (hν : ν ∈ Submodule.orthogonal (E := E) (submanifoldTangentSubspace 𝓘(ℝ, E) S x)) :
    ⟪ν, normalAcceleration S x a⟫_ℝ = ⟪ν, a⟫_ℝ := by
  rw [normalAcceleration_apply, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hν]

/-- Any tangent vector has zero normal acceleration. -/
theorem normalAcceleration_eq_zero_of_mem {S : Set E} {x a : E}
    (ha : a ∈ submanifoldTangentSubspace 𝓘(ℝ, E) S x) :
    normalAcceleration S x a = 0 := by
  have hmem := normalAcceleration_mem_orthogonal S x a
  have hinner : ⟪normalAcceleration S x a, normalAcceleration S x a⟫_ℝ = 0 := by
    rw [inner_normalAcceleration_of_mem_orthogonal hmem, inner_normalAcceleration_eq_zero ha]
  exact inner_self_eq_zero.mp hinner

end NormalAcceleration

/-! ### Pointwise operator norm and uniform second fundamental form bounds -/

section SecondFundamentalFormBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise operator norm of the extrinsic second fundamental form of `S ⊆ E` at `x : E`,
defined as the supremum of normal acceleration norms over unit-speed `C²` curves in `S` through
`x`. -/
noncomputable def secondFundamentalFormOpNorm (S : Set E) (x : E) : ℝ :=
  sSup {r : ℝ | ∃ γ : ℝ → E, ContDiffAt ℝ 2 γ 0 ∧ (∀ᶠ t in 𝓝 0, γ t ∈ S) ∧
    γ 0 = x ∧ ‖deriv γ 0‖ = 1 ∧ r = ‖normalAcceleration S x (deriv (deriv γ) 0)‖}

/-- Definitional unfolding of `Manifold.secondFundamentalFormOpNorm`. -/
theorem secondFundamentalFormOpNorm_def (S : Set E) (x : E) :
    secondFundamentalFormOpNorm S x =
      sSup {r : ℝ | ∃ γ : ℝ → E, ContDiffAt ℝ 2 γ 0 ∧ (∀ᶠ t in 𝓝 0, γ t ∈ S) ∧
        γ 0 = x ∧ ‖deriv γ 0‖ = 1 ∧ r = ‖normalAcceleration S x (deriv (deriv γ) 0)‖} := by
  rfl

/-- The pointwise second fundamental form operator norm is always nonnegative. -/
theorem secondFundamentalFormOpNorm_nonneg (S : Set E) (x : E) :
    0 ≤ secondFundamentalFormOpNorm S x := by
  rw [secondFundamentalFormOpNorm_def]
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, _, _, rfl⟩
  exact norm_nonneg _

/-- Uniform extrinsic curvature bound: `C ≥ 0` and every unit-speed `C²` curve in `S` has normal
acceleration of norm at most `C`. -/
def HasBoundedSecondFundamentalForm (S : Set E) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ x ∈ S, ∀ γ : ℝ → E, ContDiffAt ℝ 2 γ 0 → (∀ᶠ t in 𝓝 0, γ t ∈ S) →
    γ 0 = x → ‖deriv γ 0‖ = 1 → ‖normalAcceleration S x (deriv (deriv γ) 0)‖ ≤ C

/-- Definitional unfolding of `Manifold.HasBoundedSecondFundamentalForm`. -/
theorem hasBoundedSecondFundamentalForm_def (S : Set E) (C : ℝ) :
    HasBoundedSecondFundamentalForm S C =
      (0 ≤ C ∧ ∀ x ∈ S, ∀ γ : ℝ → E, ContDiffAt ℝ 2 γ 0 → (∀ᶠ t in 𝓝 0, γ t ∈ S) →
        γ 0 = x → ‖deriv γ 0‖ = 1 → ‖normalAcceleration S x (deriv (deriv γ) 0)‖ ≤ C) := by
  rfl

/-- Characterization of `Manifold.HasBoundedSecondFundamentalForm`. -/
@[simp]
theorem hasBoundedSecondFundamentalForm_iff {S : Set E} {C : ℝ} :
    HasBoundedSecondFundamentalForm S C ↔
      0 ≤ C ∧ ∀ x ∈ S, ∀ γ : ℝ → E, ContDiffAt ℝ 2 γ 0 → (∀ᶠ t in 𝓝 0, γ t ∈ S) →
        γ 0 = x → ‖deriv γ 0‖ = 1 → ‖normalAcceleration S x (deriv (deriv γ) 0)‖ ≤ C := by
  rfl

/-- A uniform second fundamental form bound `C` bounds the pointwise operator norm at every
`x ∈ S`. -/
theorem HasBoundedSecondFundamentalForm.secondFundamentalFormOpNorm_le {S : Set E} {C : ℝ}
    (hS : HasBoundedSecondFundamentalForm S C) {x : E} (hx : x ∈ S) :
    secondFundamentalFormOpNorm S x ≤ C := by
  rw [secondFundamentalFormOpNorm_def]
  refine Real.sSup_le ?_ hS.1
  rintro r ⟨γ, hγ, hγS, hγ0, hγ1, rfl⟩
  exact hS.2 x hx γ hγ hγS hγ0 hγ1

/-- Monotonicity of `HasBoundedSecondFundamentalForm` in the curvature bound `C`. -/
theorem HasBoundedSecondFundamentalForm.mono {S : Set E} {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    (hS : HasBoundedSecondFundamentalForm S C₁) :
    HasBoundedSecondFundamentalForm S C₂ :=
  ⟨hS.1.trans hC, fun x hx γ hγ hγS hγ0 hγ1 ↦ (hS.2 x hx γ hγ hγS hγ0 hγ1).trans hC⟩

private theorem starProjection_orthogonal_congr {K₁ K₂ : Submodule ℝ E} (h : K₁ = K₂) (a : E) :
    K₁ᗮ.starProjection a = K₂ᗮ.starProjection a := by
  subst h
  rfl

/-- Bridge to `TauCeti.secondFundamentalForm`: for any local `C²` parametrization `i : V → E`
mapping a neighborhood of `y` into `S` with `i y = x`, tangent image matching
`submanifoldTangentSubspace 𝓘(ℝ, E) S x`, and unit image velocity `‖fderiv ℝ i y v‖ = 1`, a uniform
second fundamental form bound `C` on `S` yields `‖TauCeti.secondFundamentalForm ℝ i y v v‖ ≤ C`. -/
theorem HasBoundedSecondFundamentalForm.norm_secondFundamentalForm_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Set E} {C : ℝ} (hS : HasBoundedSecondFundamentalForm S C)
    {i : V → E} {y : V} {x : E} {v : V}
    (hi : ContDiffAt ℝ 2 i y) (hiS : ∀ᶠ z in 𝓝 y, i z ∈ S) (hy : i y = x)
    (hrange : (fderiv ℝ i y).range = submanifoldTangentSubspace 𝓘(ℝ, E) S x)
    (hv : ‖fderiv ℝ i y v‖ = 1) :
    ‖TauCeti.secondFundamentalForm ℝ i y v v‖ ≤ C := by
  let φ : ℝ → V := fun t ↦ y + t • v
  let γ : ℝ → E := fun t ↦ i (φ t)
  have hφ0 : φ 0 = y := by simp [φ]
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ v t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
  have hφ_cont : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
  have hφ_tend : Tendsto φ (𝓝 (0 : ℝ)) (𝓝 y) := by
    have ht : Tendsto φ (𝓝 (0 : ℝ)) (𝓝 (φ 0)) := hφ_cont.continuousAt.tendsto
    rwa [hφ0] at ht
  have hφ_smooth : ContDiffAt ℝ 2 φ 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hγ_smooth : ContDiffAt ℝ 2 γ 0 := by
    change ContDiffAt ℝ 2 (i ∘ φ) 0
    exact (hφ0 ▸ hi).comp 0 hφ_smooth
  have hγS : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S := hφ_tend.eventually hiS
  have hγ0 : γ 0 = x := by simp [γ, φ, hy]
  have hx : x ∈ S := hy ▸ hiS.self_of_nhds
  have hi_diff_nhds : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ i z := by
    have hev := hi.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))
    exact hev.mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have hderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv γ t = fderiv ℝ i (φ t) v := by
    filter_upwards [hφ_tend.eventually hi_diff_nhds] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)).deriv
  have hγ1 : ‖deriv γ 0‖ = 1 := by
    rw [hderiv_ev.self_of_nhds, hφ0, hv]
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ i) y :=
    (hi.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hderiv2_has :
      HasDerivAt (fun t ↦ fderiv ℝ i (φ t) v) (fderiv ℝ (fderiv ℝ i) y v v) 0 := by
    have heval : HasFDerivAt (fun L : V →L[ℝ] E ↦ L v) (ContinuousLinearMap.apply ℝ E v)
        (fderiv ℝ i y) :=
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt
    have hcomp1 : HasFDerivAt (fun z ↦ fderiv ℝ i z v)
        ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ i) y)) y :=
      heval.comp y hfderiv_diff.hasFDerivAt
    have hcomp1' : HasFDerivAt (fun z ↦ fderiv ℝ i z v)
        ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ i) y)) (φ 0) := by
      rwa [hφ0]
    have hcomp2 := hcomp1'.comp_hasDerivAt (0 : ℝ) (hφ_deriv 0)
    exact hcomp2
  have hγ2 : deriv (deriv γ) 0 = fderiv ℝ (fderiv ℝ i) y v v := by
    rw [Filter.EventuallyEq.deriv_eq hderiv_ev, hderiv2_has.deriv]
  have hform :
      TauCeti.secondFundamentalForm ℝ i y v v =
        normalAcceleration S x (deriv (deriv γ) 0) := by
    rw [TauCeti.secondFundamentalForm_apply, hγ2, normalAcceleration_apply]
    exact starProjection_orthogonal_congr hrange _
  rw [hform]
  exact hS.2 x hx γ hγ_smooth hγS hγ0 hγ1

end SecondFundamentalFormBound

/-! ### Concrete witnesses: spheres and linear subspaces -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem submanifoldTangentSubspace_model_eq_span_tangentConeAt (S : Set E) (x : E) :
    (submanifoldTangentSubspace 𝓘(ℝ, E) S x : Submodule ℝ E) =
      Submodule.span ℝ (tangentConeAt ℝ S x) := by
  rw [submanifoldTangentSubspace_def]
  simp
  rfl

private theorem mem_tangentConeAt_of_hasDerivAt {S : Set E} {x w : E} {c : ℝ → E}
    (hc0 : c 0 = x) (hcS : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ S) (hcd : HasDerivAt c w 0) :
    w ∈ tangentConeAt ℝ S x := by
  refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun t ↦ t⁻¹) (fun t ↦ c t - x) ?_ ?_ ?_
  · have hcont : Tendsto (fun t : ℝ ↦ c t - x) (𝓝 0) (𝓝 (c 0 - x)) :=
      hcd.continuousAt.tendsto.sub tendsto_const_nhds
    rw [hc0, sub_self] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  · filter_upwards [hcS.filter_mono nhdsWithin_le_nhds] with t ht
    simpa [add_sub_cancel] using ht
  · have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcd
    simpa [zero_add, hc0] using hslope

private theorem differentiableAt_deriv_of_contDiffAt_two {γ : ℝ → E}
    (hγ : ContDiffAt ℝ 2 γ 0) : DifferentiableAt ℝ (deriv γ) 0 := by
  have hfun : deriv γ = (fun L : ℝ →L[ℝ] E ↦ L 1) ∘ fderiv ℝ γ := by
    funext t
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := γ) (x := t)).symm
  have h1 : ContDiffAt ℝ 1 (deriv γ) 0 := by
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp 0
      (hγ.fderiv_right (m := 1) (by norm_num))
  exact h1.differentiableAt (by norm_num)

private theorem orthogonal_span_le_tangent_sphere {R : ℝ} (hR : 0 < R) {x : E}
    (hx : x ∈ Metric.sphere (0 : E) R) :
    (Submodule.span ℝ ({x} : Set E))ᗮ ≤
      (submanifoldTangentSubspace 𝓘(ℝ, E) (Metric.sphere (0 : E) R) x : Submodule ℝ E) := by
  rw [submanifoldTangentSubspace_model_eq_span_tangentConeAt]
  intro w hw
  apply Submodule.subset_span
  have hxnorm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hxw : ⟪x, w⟫_ℝ = 0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
    exact hw
  have hnorm_sq : ∀ t : ℝ, ‖x + t • w‖ ^ 2 = R ^ 2 + t ^ 2 * ‖w‖ ^ 2 := fun t ↦ by
    rw [norm_add_sq_real, hxnorm, real_inner_smul_right, hxw, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_eq : ∀ t : ℝ, ‖x + t • w‖ = Real.sqrt (R ^ 2 + t ^ 2 * ‖w‖ ^ 2) := fun t ↦ by
    rw [← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_pos : ∀ t : ℝ, 0 < ‖x + t • w‖ := fun t ↦ by
    rw [hnorm_eq t]
    exact Real.sqrt_pos.mpr (by positivity)
  let c : ℝ → E := fun t ↦ (R / ‖x + t • w‖) • (x + t • w)
  have hc0 : c 0 = x := by
    simp [c, hxnorm, div_self hR.ne']
  have hcS : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Metric.sphere (0 : E) R := by
    refine Eventually.of_forall fun t ↦ ?_
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [c]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR (hnorm_pos t)),
      div_mul_cancel₀ _ (hnorm_pos t).ne']
  have hpoly : HasDerivAt (fun t : ℝ ↦ R ^ 2 + t ^ 2 * ‖w‖ ^ 2) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ) ^ (2 - 1)) 0 := hasDerivAt_pow 2 0
    have h2 : HasDerivAt (fun t : ℝ ↦ R ^ 2 + t ^ 2 * ‖w‖ ^ 2)
        ((2 * (0 : ℝ) ^ (2 - 1)) * ‖w‖ ^ 2) 0 :=
      (h1.mul_const (‖w‖ ^ 2)).const_add (R ^ 2)
    simpa using h2
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (R ^ 2 + t ^ 2 * ‖w‖ ^ 2)) 0 0 := by
    have hne : R ^ 2 + (0 : ℝ) ^ 2 * ‖w‖ ^ 2 ≠ 0 := by positivity
    simpa using hpoly.sqrt hne
  have hscale : HasDerivAt (fun t : ℝ ↦ R / ‖x + t • w‖) 0 0 := by
    have hfun : (fun t : ℝ ↦ R / ‖x + t • w‖) =
        fun t ↦ R / Real.sqrt (R ^ 2 + t ^ 2 * ‖w‖ ^ 2) := funext fun t ↦ by rw [hnorm_eq t]
    rw [hfun]
    have hval : Real.sqrt (R ^ 2 + (0 : ℝ) ^ 2 * ‖w‖ ^ 2) ≠ 0 := by
      simp [Real.sqrt_sq hR.le, hR.ne']
    have hdiv := (hasDerivAt_const (0 : ℝ) R).div hsqrt hval
    have hzero : (0 * Real.sqrt (R ^ 2 + (0 : ℝ) ^ 2 * ‖w‖ ^ 2) - R * 0) /
        Real.sqrt (R ^ 2 + (0 : ℝ) ^ 2 * ‖w‖ ^ 2) ^ 2 = 0 := by ring
    rw [hzero] at hdiv
    exact hdiv
  have hvec : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
  have hcd : HasDerivAt c w 0 := by
    have hprod := hscale.smul hvec
    have hval0 : R / ‖x + (0 : ℝ) • w‖ = 1 := by simp [hxnorm, div_self hR.ne']
    have hderiv0 : (R / ‖x + (0 : ℝ) • w‖) • w + (0 : ℝ) • (x + (0 : ℝ) • w) = w := by
      rw [hval0, one_smul, zero_smul, add_zero]
    rw [hderiv0] at hprod
    exact hprod
  exact mem_tangentConeAt_of_hasDerivAt hc0 hcS hcd

variable [FiniteDimensional ℝ E]

private theorem deriv_mem_submodule {W : Submodule ℝ E} {f : ℝ → E} {t₀ : ℝ}
    (hfW : ∀ᶠ t in 𝓝 t₀, f t ∈ W) (hf : DifferentiableAt ℝ f t₀) :
    deriv f t₀ ∈ W := by
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (t₀ + t) - f t₀)) (𝓝[≠] 0) (𝓝 (deriv f t₀)) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hf.hasDerivAt
  have hmem : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (f (t₀ + t) - f t₀) ∈ (W : Set E) := by
    have ht0 : f t₀ ∈ W := hfW.self_of_nhds
    have hadd : Tendsto (fun t : ℝ ↦ t₀ + t) (𝓝[≠] (0 : ℝ)) (𝓝 t₀) := by
      have hc : Tendsto (fun t : ℝ ↦ t₀ + t) (𝓝 (0 : ℝ)) (𝓝 (t₀ + 0)) :=
        (continuous_const.add continuous_id).continuousAt.tendsto
      rw [add_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    filter_upwards [hadd.eventually hfW] with t ht
    exact W.smul_mem t⁻¹ (W.sub_mem ht ht0)
  have hclosed : IsClosed (W : Set E) := Submodule.isClosed_of_finiteDimensional W
  exact hclosed.mem_of_tendsto hslope hmem

/-- Witness 1 (curved submanifold): for every `R > 0`, the sphere `Metric.sphere (0 : E) R` has
second fundamental form bounded by `R⁻¹`. -/
theorem hasBoundedSecondFundamentalForm_sphere {R : ℝ} (hR : 0 < R) :
    HasBoundedSecondFundamentalForm (Metric.sphere (0 : E) R) R⁻¹ := by
  refine ⟨inv_nonneg.mpr hR.le, fun x hx γ hγ hγS hγ0 hγ1 ↦ ?_⟩
  have hxnorm : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hγ_diff_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ t := by
    have hev := hγ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))
    exact hev.mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hinner_const : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪γ t, γ t⟫_ℝ = R ^ 2 := by
    filter_upwards [hγS] with t ht
    rw [real_inner_self_eq_norm_sq]
    have htnorm : ‖γ t‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using ht
    rw [htnorm]
  have hinner_deriv_zero : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪γ t, deriv γ t⟫_ℝ = 0 := by
    have hderiv_const : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (fun s ↦ ⟪γ s, γ s⟫_ℝ) t = 0 := by
      filter_upwards [hinner_const.eventually_nhds] with t ht
      rw [Filter.EventuallyEq.deriv_eq ht, deriv_const]
    filter_upwards [hγ_diff_nhds, hderiv_const] with t htd htz
    have hd : HasDerivAt (fun s ↦ ⟪γ s, γ s⟫_ℝ) (⟪γ t, deriv γ t⟫_ℝ + ⟪deriv γ t, γ t⟫_ℝ) t :=
      htd.hasDerivAt.inner ℝ htd.hasDerivAt
    rw [hd.deriv, real_inner_comm (γ t) (deriv γ t)] at htz
    linarith
  have hγderiv_diff : DifferentiableAt ℝ (deriv γ) 0 :=
    differentiableAt_deriv_of_contDiffAt_two hγ
  have hsec_inner : ⟪x, deriv (deriv γ) 0⟫_ℝ = -1 := by
    have hd0 : deriv (fun t ↦ ⟪γ t, deriv γ t⟫_ℝ) 0 = 0 := by
      rw [Filter.EventuallyEq.deriv_eq hinner_deriv_zero, deriv_const]
    have hhas : HasDerivAt (fun t ↦ ⟪γ t, deriv γ t⟫_ℝ)
        (⟪γ 0, deriv (deriv γ) 0⟫_ℝ + ⟪deriv γ 0, deriv γ 0⟫_ℝ) 0 :=
      (hγ_diff_nhds.self_of_nhds.hasDerivAt).inner ℝ hγderiv_diff.hasDerivAt
    rw [hhas.deriv, hγ0, real_inner_self_eq_norm_sq, hγ1, one_pow] at hd0
    linarith
  set p := normalAcceleration (Metric.sphere (0 : E) R) x (deriv (deriv γ) 0)
  have hp_mem :
      p ∈ Submodule.orthogonal (E := E)
        (submanifoldTangentSubspace 𝓘(ℝ, E) (Metric.sphere (0 : E) R) x) :=
    normalAcceleration_mem_orthogonal _ _ _
  have horth_le :
      Submodule.orthogonal (E := E)
          (submanifoldTangentSubspace 𝓘(ℝ, E) (Metric.sphere (0 : E) R) x) ≤
        Submodule.span ℝ ({x} : Set E) := by
    have hle := Submodule.orthogonal_le (orthogonal_span_le_tangent_sphere hR hx)
    simpa [Submodule.orthogonal_orthogonal] using hle
  have hp_span : p ∈ Submodule.span ℝ ({x} : Set E) := horth_le hp_mem
  rw [Submodule.mem_span_singleton] at hp_span
  rcases hp_span with ⟨c, hcx⟩
  have hp_inner : ‖p‖ ^ 2 = ⟪p, deriv (deriv γ) 0⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    exact inner_normalAcceleration_of_mem_orthogonal hp_mem
  have hp_norm : ‖p‖ = |c| * R := by
    rw [← hcx, norm_smul, Real.norm_eq_abs, hxnorm]
  have hp_sq_eq : ‖p‖ ^ 2 = -c := by
    rw [hp_inner, ← hcx, real_inner_smul_left, hsec_inner, mul_neg_one]
  by_cases hp0 : ‖p‖ = 0
  · rw [hp0]
    exact inv_nonneg.mpr hR.le
  · have hp_pos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp0)
    have hsq_abs : ‖p‖ ^ 2 = |c| := by
      have hc_nonpos : c ≤ 0 := by nlinarith [sq_nonneg ‖p‖]
      rw [hp_sq_eq, abs_of_nonpos hc_nonpos]
    have hmul : ‖p‖ * (‖p‖ * R) = ‖p‖ * 1 := by
      calc
        ‖p‖ * (‖p‖ * R) = ‖p‖ ^ 2 * R := by ring
        _ = |c| * R := by rw [hsq_abs]
        _ = ‖p‖ := hp_norm.symm
        _ = ‖p‖ * 1 := (mul_one _).symm
    have hpr : ‖p‖ * R = 1 := mul_left_cancel₀ hp_pos.ne' hmul
    have hpeq : ‖p‖ = R⁻¹ := eq_inv_of_mul_eq_one_left hpr
    exact hpeq.le

/-- Witness 2 (flat submanifold): every linear subspace `W : Submodule ℝ E` is totally geodesic,
with second fundamental form bounded by `0`. -/
theorem hasBoundedSecondFundamentalForm_submodule (W : Submodule ℝ E) :
    HasBoundedSecondFundamentalForm (W : Set E) 0 := by
  refine ⟨le_rfl, fun x hx γ hγ hγW hγ0 _ ↦ ?_⟩
  have hW_le :
      W ≤ (submanifoldTangentSubspace 𝓘(ℝ, E) (W : Set E) x : Submodule ℝ E) := by
    rw [submanifoldTangentSubspace_model_eq_span_tangentConeAt]
    intro w hw
    apply Submodule.subset_span
    let c : ℝ → E := fun t ↦ x + t • w
    have hc0 : c 0 = x := by simp [c]
    have hcW : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ (W : Set E) :=
      Eventually.of_forall fun t ↦ W.add_mem hx (W.smul_mem t hw)
    have hcd : HasDerivAt c w 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
    exact mem_tangentConeAt_of_hasDerivAt hc0 hcW hcd
  have hγ_diff_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ t := by
    have hev := hγ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))
    exact hev.mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hderiv_W : ∀ᶠ t in 𝓝 (0 : ℝ), deriv γ t ∈ W := by
    filter_upwards [hγW.eventually_nhds, hγ_diff_nhds] with t htW htd
    exact deriv_mem_submodule htW htd
  have hγderiv_diff : DifferentiableAt ℝ (deriv γ) 0 :=
    differentiableAt_deriv_of_contDiffAt_two hγ
  have hacc_W : deriv (deriv γ) 0 ∈ W := deriv_mem_submodule hderiv_W hγderiv_diff
  have hzero : normalAcceleration (W : Set E) x (deriv (deriv γ) 0) = 0 :=
    normalAcceleration_eq_zero_of_mem (hW_le hacc_W)
  rw [hzero, norm_zero]

end Witnesses

end Manifold
