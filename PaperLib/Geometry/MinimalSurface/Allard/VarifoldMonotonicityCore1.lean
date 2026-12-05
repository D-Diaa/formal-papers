/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Tactic

public section

namespace PaperLib.Geometry.MinimalSurface.Allard.VarifoldMonotonicity

open MeasureTheory Filter Topology
open scoped ENNReal

/-!
# Stationary Varifolds, First Variation, and Monotonicity Formula

This module develops the foundational theory of rectifiable `k`-varifolds in `ℝⁿ`,
their first variation `δV(X)`, generalized mean curvature `H`, and Allard's monotonicity
formula:
1. Monotonicity of `ρ ↦ exp (Λ * ρ) * ρ⁻ᵏ * μ_V(B(x₀, ρ))` for varifolds with
   generalized mean curvature bounded by `Λ` (and exact monotonicity of `ρ⁻ᵏ * μ_V(B(x₀, ρ))`
   for stationary varifolds).
2. Existence and upper semicontinuity of the `k`-dimensional density `Θᵏ(μ_V, x)`.
3. Uniform local mass bounds, existence of conical tangent functionals via weak-* compactness,
   and vanishing of the rescaled first variation in the blow-up limit.

All results are proved under standard Lean axioms.

## References

- William K. Allard, *On the First Variation of a Varifold*, Annals of Mathematics 95 (1972),
  no. 3, 417–491. DOI: `10.2307/1970868`.
- Leon Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for
  Mathematical Analysis, Australian National University, Vol. 3, 1984.
-/

/-! ### 1. Orthogonal Projections and Tangential Divergence -/

/-- The ambient `n`-dimensional Euclidean space `ℝⁿ`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The orthogonal projection onto a linear subspace `S ⊆ ℝⁿ`, viewed as a continuous
linear endomorphism of `ℝⁿ`. -/
@[expose]
noncomputable def planeProj {n : ℕ} (S : Submodule ℝ (Euc n)) : Euc n →L[ℝ] Euc n :=
  S.subtypeL.comp (Submodule.orthogonalProjectionOnto S)

/-- The tangential divergence `div_S X(x) = tr(P_S ∘ DX(x) ∘ P_S)` of a vector field `X`
along a linear subspace `S ⊆ ℝⁿ` at `x`. -/
@[expose]
noncomputable def tangentialDiv {n : ℕ} (S : Submodule ℝ (Euc n))
    (X : Euc n → Euc n) (x : Euc n) : ℝ :=
  LinearMap.trace ℝ (Euc n)
    ((planeProj S).toLinearMap.comp
      ((fderiv ℝ X x).toLinearMap.comp (planeProj S).toLinearMap))

/-- A radial vector field centered at `x₀` with profile `γ`: `y ↦ γ ‖y - x₀‖ • (y - x₀)`. -/
@[expose]
noncomputable def radialField {n : ℕ} (x₀ : Euc n) (γ : ℝ → ℝ) (y : Euc n) : Euc n :=
  γ ‖y - x₀‖ • (y - x₀)

/-- Definitional unfolding of `planeProj`. -/
theorem planeProj_def {n : ℕ} (S : Submodule ℝ (Euc n)) :
    planeProj S = S.subtypeL.comp (Submodule.orthogonalProjectionOnto S) := rfl

/-- Pointwise evaluation of `planeProj S` as `S.starProjection`. -/
theorem planeProj_apply {n : ℕ} (S : Submodule ℝ (Euc n)) (x : Euc n) :
    planeProj S x = S.starProjection x := by
  rw [planeProj, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.starProjection_apply]
  rfl

/-- Pointwise evaluation of `planeProj S` as the coercion of `S.orthogonalProjectionOnto`. -/
theorem planeProj_apply_eq_coe {n : ℕ} (S : Submodule ℝ (Euc n)) (x : Euc n) :
    planeProj S x = (S.orthogonalProjectionOnto x : Euc n) := rfl

/-- Symmetry (self-adjointness) of the orthogonal projection `planeProj S`. -/
theorem planeProj_selfAdjoint {n : ℕ} (S : Submodule ℝ (Euc n)) (u v : Euc n) :
    inner ℝ (planeProj S u) v = inner ℝ u (planeProj S v) := by
  simpa [planeProj] using Submodule.inner_starProjection_left_eq_right S u v

/-- Idempotence of the orthogonal projection `planeProj S`. -/
@[simp]
theorem planeProj_idempotent {n : ℕ} (S : Submodule ℝ (Euc n)) (v : Euc n) :
    planeProj S (planeProj S v) = planeProj S v := by
  simp [planeProj, Submodule.starProjection_eq_self_iff]

/-- Contraction bound `‖planeProj S v‖ ≤ ‖v‖` for the orthogonal projection. -/
theorem norm_planeProj_le {n : ℕ} (S : Submodule ℝ (Euc n)) (v : Euc n) :
    ‖planeProj S v‖ ≤ ‖v‖ := by
  simpa [planeProj] using S.norm_orthogonalProjectionOnto_apply_le v

/-- For `u ∈ S`, `⟨u, P_S x⟩ = ⟨u, x⟩`. -/
theorem inner_planeProj_left {n : ℕ} (S : Submodule ℝ (Euc n)) (u : S) (x : Euc n) :
    inner ℝ (u : Euc n) (planeProj S x) = inner ℝ (u : Euc n) x := by
  have h0 : inner ℝ (u : Euc n) (x - S.starProjection x) = 0 :=
    (S.sub_starProjection_mem_orthogonal x) (u : Euc n) u.2
  rw [inner_sub_right, sub_eq_zero] at h0
  rw [planeProj_apply]
  exact h0.symm

/-- Quadratic identity `⟨x, P_S x⟩ = ‖P_S x‖²`. -/
theorem inner_planeProj_self {n : ℕ} (S : Submodule ℝ (Euc n)) (x : Euc n) :
    inner ℝ x (planeProj S x) = ‖planeProj S x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_comm]
  have h1 := inner_planeProj_left S (S.orthogonalProjectionOnto x) x
  rw [← planeProj_apply_eq_coe S x] at h1
  exact h1.symm

/-- Trace of the orthogonal projection `planeProj S` equals `dim S`. -/
theorem trace_planeProj {n : ℕ} (S : Submodule ℝ (Euc n)) :
    LinearMap.trace ℝ (Euc n) (planeProj S).toLinearMap = (Module.finrank ℝ S : ℝ) := by
  change LinearMap.trace ℝ (Euc n)
    (S.subtypeL.toLinearMap.comp (Submodule.orthogonalProjectionOnto S).toLinearMap) = _
  rw [LinearMap.trace_comp_comm']
  have h : (Submodule.orthogonalProjectionOnto S).toLinearMap.comp S.subtypeL.toLinearMap =
      LinearMap.id :=
    LinearMap.ext fun v => by
      simp
  rw [h, LinearMap.trace_id]

/-- Definitional unfolding of `tangentialDiv`. -/
theorem tangentialDiv_def {n : ℕ} (S : Submodule ℝ (Euc n))
    (X : Euc n → Euc n) (x : Euc n) :
    tangentialDiv S X x =
      LinearMap.trace ℝ (Euc n)
        ((planeProj S).toLinearMap.comp
          ((fderiv ℝ X x).toLinearMap.comp (planeProj S).toLinearMap)) := rfl

/-- Standard orthonormal basis expansion of `tangentialDiv`. -/
theorem tangentialDiv_eq_sum {n : ℕ} (S : Submodule ℝ (Euc n))
    (X : Euc n → Euc n) (x : Euc n) :
    tangentialDiv S X x =
      ∑ i : Fin n,
        inner ℝ (planeProj S (fderiv ℝ X x (planeProj S (EuclideanSpace.single i 1))))
          (EuclideanSpace.single i 1) := by
  unfold tangentialDiv
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply, EuclideanSpace.inner_single_right]

/-- Pythagorean decomposition `‖P_S w‖² + ‖w - P_S w‖² = ‖w‖²`. -/
theorem norm_sq_planeProj_add_perp {n : ℕ} (S : Submodule ℝ (Euc n)) (w : Euc n) :
    ‖planeProj S w‖ ^ 2 + ‖w - planeProj S w‖ ^ 2 = ‖w‖ ^ 2 := by
  have h1 : inner ℝ (planeProj S w) (w - planeProj S w) = 0 := by
    rw [inner_sub_right, planeProj_selfAdjoint, planeProj_selfAdjoint, planeProj_idempotent,
      sub_self]
  have hw : w = planeProj S w + (w - planeProj S w) := (add_sub_cancel _ _).symm
  conv_rhs => rw [hw]
  rw [norm_add_sq_real, h1]
  ring

/-- Exact tangential divergence formula for a radial vector field `y ↦ γ ‖y - x₀‖ • (y - x₀)`
whose profile `γ` is `C¹` and locally constant near `0`. -/
lemma tangentialDiv_radialField {n : ℕ} (S : Submodule ℝ (Euc n)) (x₀ : Euc n)
    (γ : ℝ → ℝ) (hγ : ContDiff ℝ 1 γ) (hγ0 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t = γ 0) (y : Euc n) :
    tangentialDiv S (radialField x₀ γ) y =
      (Module.finrank ℝ S : ℝ) * γ ‖y - x₀‖
        + ‖y - x₀‖ * deriv γ ‖y - x₀‖
        - deriv γ ‖y - x₀‖ * ‖y - x₀‖⁻¹ * ‖(y - x₀) - planeProj S (y - x₀)‖ ^ 2 := by
  by_cases hy : y = x₀
  · subst hy
    have h_ev : radialField y γ =ᶠ[𝓝 y] fun z => γ 0 • (z - y) := by
      have hcont : Continuous (fun z : Euc n => ‖z - y‖) :=
        (continuous_id.sub continuous_const).norm
      have htend : Tendsto (fun z : Euc n => ‖z - y‖) (𝓝 y) (𝓝 (0 : ℝ)) := by
        simpa using hcont.tendsto y
      exact (htend.eventually hγ0).mono fun z hz => by simp [radialField, hz]
    have hfd : fderiv ℝ (radialField y γ) y = γ 0 • ContinuousLinearMap.id ℝ (Euc n) := by
      rw [h_ev.fderiv_eq]
      exact (((hasFDerivAt_id y).sub_const y).const_smul (γ 0)).fderiv
    have hcomp :
        (planeProj S).toLinearMap.comp
          ((fderiv ℝ (radialField y γ) y).toLinearMap.comp (planeProj S).toLinearMap) =
        γ 0 • (planeProj S).toLinearMap := by
      ext v
      simp [hfd, planeProj_idempotent]
    simp [tangentialDiv, hcomp, trace_planeProj, mul_comm]
  · set w : Euc n := y - x₀
    have hw : w ≠ 0 := sub_ne_zero.mpr hy
    have hwnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hsq : HasFDerivAt (fun z : Euc n => ‖z - x₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) y := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hrem : (fun h : Euc n =>
          ‖y + h - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2 - ((2 : ℝ) • innerSL ℝ w) h) =
          fun h : Euc n => ‖h‖ ^ 2 := by
        ext h
        have h1 : y + h - x₀ = w + h := by simp [w, add_sub_right_comm]
        rw [h1, norm_add_sq_real]
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
        change ‖w‖ ^ 2 + 2 * inner ℝ w h + ‖h‖ ^ 2 - ‖w‖ ^ 2 - 2 * inner ℝ w h = ‖h‖ ^ 2
        ring
      rw [hrem, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : Euc n) hc] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    have hnorm : HasFDerivAt (fun z : Euc n => ‖z - x₀‖) (‖w‖⁻¹ • innerSL ℝ w) y := by
      have hsqrt : HasDerivAt Real.sqrt (1 / (2 * ‖w‖)) (‖w‖ ^ 2) := by
        rw [hasDerivAt_iff_tendsto_slope]
        have h_ev : slope Real.sqrt (‖w‖ ^ 2) =ᶠ[𝓝[≠] (‖w‖ ^ 2)]
            fun t => (Real.sqrt t + ‖w‖)⁻¹ := by
          have hpos : ∀ᶠ t in 𝓝[≠] (‖w‖ ^ 2), 0 < t :=
            nhdsWithin_le_nhds (Ioi_mem_nhds (sq_pos_of_ne_zero hwnorm))
          filter_upwards [hpos, self_mem_nhdsWithin] with t ht hne
          rw [slope_def_field, Real.sqrt_sq (norm_nonneg w)]
          have hden : Real.sqrt t + ‖w‖ ≠ 0 := by positivity
          have hsub : t - ‖w‖ ^ 2 ≠ 0 := sub_ne_zero.mpr hne
          field_simp
          have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
          nlinarith
        rw [tendsto_congr' h_ev]
        have hcont : ContinuousAt (fun t : ℝ => (Real.sqrt t + ‖w‖)⁻¹) (‖w‖ ^ 2) := by
          refine (Real.continuous_sqrt.continuousAt.add continuousAt_const).inv₀ ?_
          dsimp only [Pi.add_apply]
          rw [Real.sqrt_sq (norm_nonneg w)]
          positivity
        simpa [Real.sqrt_sq (norm_nonneg w), two_mul] using
          hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hcomp := hsqrt.comp_hasFDerivAt y hsq
      have hfun : (Real.sqrt ∘ fun z : Euc n => ‖z - x₀‖ ^ 2) = fun z : Euc n => ‖z - x₀‖ := by
        ext z
        exact Real.sqrt_sq (norm_nonneg _)
      have hsmul : (1 / (2 * ‖w‖)) • ((2 : ℝ) • innerSL ℝ w) = ‖w‖⁻¹ • innerSL ℝ w := by
        rw [smul_smul]
        congr 1
        field_simp
      rwa [hfun, hsmul] at hcomp
    have hγ_deriv : HasDerivAt γ (deriv γ ‖w‖) ‖w‖ :=
      (hγ.differentiable one_ne_zero ‖w‖).hasDerivAt
    have hγ_comp : HasFDerivAt (fun z : Euc n => γ ‖z - x₀‖)
        ((deriv γ ‖w‖ * ‖w‖⁻¹) • innerSL ℝ w) y := by
      have := hγ_deriv.comp_hasFDerivAt y hnorm
      rwa [smul_smul] at this
    have hrad : HasFDerivAt (radialField x₀ γ)
        (γ ‖w‖ • ContinuousLinearMap.id ℝ (Euc n) +
          ((deriv γ ‖w‖ * ‖w‖⁻¹) • innerSL ℝ w).smulRight w) y := by
      have hsub : HasFDerivAt (fun z : Euc n => z - x₀) (ContinuousLinearMap.id ℝ (Euc n)) y :=
        (hasFDerivAt_id y).sub_const x₀
      have hsm := hγ_comp.smul hsub
      have hfun : ((fun z : Euc n => γ ‖z - x₀‖) • fun z : Euc n => z - x₀) = radialField x₀ γ :=
        rfl
      rw [hfun] at hsm
      simpa [w, add_comm] using hsm
    have hfd : fderiv ℝ (radialField x₀ γ) y =
        γ ‖w‖ • ContinuousLinearMap.id ℝ (Euc n) +
          ((deriv γ ‖w‖ * ‖w‖⁻¹) • innerSL ℝ w).smulRight w := hrad.fderiv
    have hsum_proj :
        ∑ i : Fin n, inner ℝ (planeProj S (EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1) = (Module.finrank ℝ S : ℝ) := by
      have hid := tangentialDiv_eq_sum S id (0 : Euc n)
      have hcomp :
          (planeProj S).toLinearMap.comp
            ((fderiv ℝ (id : Euc n → Euc n) 0).toLinearMap.comp (planeProj S).toLinearMap) =
          (planeProj S).toLinearMap := by
        ext v
        simp [planeProj_idempotent]
      have htr : tangentialDiv S id (0 : Euc n) = (Module.finrank ℝ S : ℝ) := by
        rw [tangentialDiv, hcomp, trace_planeProj]
      rw [← htr, hid]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [planeProj_idempotent]
    have hsum_sq :
        ∑ i : Fin n, inner ℝ w (planeProj S (EuclideanSpace.single i 1)) *
          inner ℝ (planeProj S w) (EuclideanSpace.single i 1) = ‖planeProj S w‖ ^ 2 := by
      calc
        ∑ i : Fin n, inner ℝ w (planeProj S (EuclideanSpace.single i 1)) *
            inner ℝ (planeProj S w) (EuclideanSpace.single i 1)
            = ∑ i : Fin n, (planeProj S w i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← planeProj_selfAdjoint, EuclideanSpace.inner_single_right]
              simp [sq]
        _ = ‖planeProj S w‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp [Real.norm_eq_abs, sq_abs]
    rw [tangentialDiv_eq_sum]
    have hterm : ∀ i : Fin n,
        inner ℝ (planeProj S (fderiv ℝ (radialField x₀ γ) y
          (planeProj S (EuclideanSpace.single i 1)))) (EuclideanSpace.single i 1) =
        γ ‖w‖ * inner ℝ (planeProj S (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) +
          (deriv γ ‖w‖ * ‖w‖⁻¹) *
            (inner ℝ w (planeProj S (EuclideanSpace.single i 1)) *
              inner ℝ (planeProj S w) (EuclideanSpace.single i 1)) := by
      intro i
      rw [hfd]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, map_add, map_smul, planeProj_idempotent,
        inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_proj, hsum_sq]
    have hperp := norm_sq_planeProj_add_perp S w
    have hproj_sq : ‖planeProj S w‖ ^ 2 = ‖w‖ ^ 2 - ‖w - planeProj S w‖ ^ 2 := by linarith
    rw [hproj_sq]
    have hinv : ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ := by field_simp
    calc
      γ ‖w‖ * (Module.finrank ℝ S : ℝ) +
          deriv γ ‖w‖ * ‖w‖⁻¹ * (‖w‖ ^ 2 - ‖w - planeProj S w‖ ^ 2)
          = (Module.finrank ℝ S : ℝ) * γ ‖w‖ +
              deriv γ ‖w‖ * (‖w‖⁻¹ * ‖w‖ ^ 2) -
              deriv γ ‖w‖ * ‖w‖⁻¹ * ‖w - planeProj S w‖ ^ 2 := by ring
      _ = (Module.finrank ℝ S : ℝ) * γ ‖w‖ + ‖w‖ * deriv γ ‖w‖ -
            deriv γ ‖w‖ * ‖w‖⁻¹ * ‖w - planeProj S w‖ ^ 2 := by rw [hinv]; ring


private lemma hasFDerivAt_norm_euc {n : ℕ} {x : Euc n} (hx : x ≠ 0) :
    HasFDerivAt (norm : Euc n → ℝ) (‖x‖⁻¹ • innerSL ℝ x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hbound : ∀ h : Euc n,
      ‖‖x + h‖ - ‖x‖ - (‖x‖⁻¹ • innerSL ℝ x) h‖ ≤ (2 / ‖x‖) * ‖h‖ ^ 2 := by
    intro h
    have hden_pos : 0 < ‖x + h‖ + ‖x‖ := add_pos_of_nonneg_of_pos (norm_nonneg _) hxpos
    have hsq : ‖x + h‖ ^ 2 - ‖x‖ ^ 2 = 2 * inner ℝ x h + ‖h‖ ^ 2 := by
      rw [norm_add_sq_real]; ring
    have heq : ‖x + h‖ - ‖x‖ - (‖x‖⁻¹ • innerSL ℝ x) h =
        ((‖x‖ - ‖x + h‖) * inner ℝ x h + ‖x‖ * ‖h‖ ^ 2) / ((‖x + h‖ + ‖x‖) * ‖x‖) := by
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      have h1 : (‖x + h‖ - ‖x‖) * (‖x + h‖ + ‖x‖) = 2 * inner ℝ x h + ‖h‖ ^ 2 := by
        linarith [hsq]
      field_simp [hden_pos.ne', hxpos.ne']
      nlinarith [h1]
    rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hden_pos hxpos)]
    have hnum : |(‖x‖ - ‖x + h‖) * inner ℝ x h + ‖x‖ * ‖h‖ ^ 2| ≤ 2 * ‖x‖ * ‖h‖ ^ 2 := by
      calc |(‖x‖ - ‖x + h‖) * inner ℝ x h + ‖x‖ * ‖h‖ ^ 2|
          ≤ |(‖x‖ - ‖x + h‖) * inner ℝ x h| + |‖x‖ * ‖h‖ ^ 2| := abs_add_le _ _
        _ = |‖x‖ - ‖x + h‖| * |inner ℝ x h| + ‖x‖ * ‖h‖ ^ 2 := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg hxpos.le (sq_nonneg _))]
        _ ≤ ‖h‖ * (‖x‖ * ‖h‖) + ‖x‖ * ‖h‖ ^ 2 := by
            gcongr
            · simpa [sub_add_cancel_left] using abs_norm_sub_norm_le x (x + h)
            · exact abs_real_inner_le_norm x h
        _ = 2 * ‖x‖ * ‖h‖ ^ 2 := by ring
    have hden_ge : ‖x‖ * ‖x‖ ≤ (‖x + h‖ + ‖x‖) * ‖x‖ := by
      nlinarith [norm_nonneg (x + h)]
    calc |(‖x‖ - ‖x + h‖) * inner ℝ x h + ‖x‖ * ‖h‖ ^ 2| / ((‖x + h‖ + ‖x‖) * ‖x‖)
        ≤ (2 * ‖x‖ * ‖h‖ ^ 2) / (‖x‖ * ‖x‖) :=
          div_le_div₀ (by positivity) hnum (mul_pos hxpos hxpos) hden_ge
      _ = (2 / ‖x‖) * ‖h‖ ^ 2 := by field_simp [hxpos.ne']
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : Euc n) (show 0 < c * ‖x‖ / 2 by positivity)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  calc ‖‖x + h‖ - ‖x‖ - (‖x‖⁻¹ • innerSL ℝ x) h‖
      ≤ (2 / ‖x‖) * ‖h‖ ^ 2 := hbound h
    _ = ((2 / ‖x‖) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        gcongr
        rw [div_mul_eq_mul_div, div_le_iff₀ hxpos]
        linarith

private lemma contDiffAt_norm_one {n : ℕ} {x : Euc n} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (norm : Euc n → ℝ) x := by
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun z => ‖z‖⁻¹ • innerSL ℝ z, ⟨{z | z ≠ 0}, isOpen_ne.mem_nhds hx, fun z hz =>
    hasFDerivAt_norm_euc hz⟩, ?_⟩
  rw [Nat.cast_zero, contDiffAt_zero]
  refine ⟨{z | z ≠ 0}, isOpen_ne.mem_nhds hx, ?_⟩
  exact (continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.mpr hz).smul
    (innerSL ℝ).continuous.continuousOn

private lemma contDiff_radialField {n : ℕ} (x₀ : Euc n) (γ : ℝ → ℝ)
    (hγ : ContDiff ℝ 1 γ) (hγ0 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t = γ 0) :
    ContDiff ℝ 1 (radialField x₀ γ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = x₀
  · subst hy
    have hcont : Continuous (fun z : Euc n => ‖z - y‖) :=
      (continuous_id.sub continuous_const).norm
    have htend : Tendsto (fun z : Euc n => ‖z - y‖) (𝓝 y) (𝓝 0) := by
      simpa using (hcont.continuousAt (x := y)).tendsto
    have hev : radialField y γ =ᶠ[𝓝 y] fun z => γ 0 • (z - y) := by
      filter_upwards [htend.eventually hγ0] with z hz
      simp [radialField, hz]
    have hlin : ContDiffAt ℝ 1 (fun z : Euc n => γ 0 • (z - y)) y := by
      fun_prop
    exact hlin.congr_of_eventuallyEq hev
  · have hsub : ContDiffAt ℝ 1 (fun z => z - x₀) y :=
      (contDiff_id.sub contDiff_const).contDiffAt
    have hnorm : ContDiffAt ℝ 1 (fun z => ‖z - x₀‖) y :=
      (contDiffAt_norm_one (sub_ne_zero.mpr hy)).comp y hsub
    exact (hγ.contDiffAt.comp y hnorm).smul hsub

/-! ### 2. Rectifiable k-Varifolds, First Variation, and Mean Curvature -/

/-- A rectifiable `k`-varifold in `ℝⁿ`, specified by a locally finite Radon weight measure `μ_V`
and a measurable field of approximate tangent `k`-planes `x ↦ T_x V`. -/
structure RectifiableVarifold (n k : ℕ) where
  /-- The weight measure `μ_V` on `ℝⁿ`. -/
  weight : Measure (Euc n)
  /-- `μ_V` is finite on every compact subset of `ℝⁿ`. -/
  locallyFinite : IsFiniteMeasureOnCompacts weight
  /-- The approximate tangent plane `T_x V` at `x`. -/
  tangentPlane : Euc n → Submodule ℝ (Euc n)
  /-- The approximate tangent plane has dimension `k` at `μ_V`-almost every point. -/
  tangentPlane_dim : ∀ᵐ x ∂weight, Module.finrank ℝ (tangentPlane x) = k
  /-- Measurability of the matrix entries of the orthogonal projection `P_{T_x V}`. -/
  measurable_proj : ∀ i j : Fin n,
    Measurable fun x =>
      inner ℝ (planeProj (tangentPlane x) (EuclideanSpace.single i 1))
        (EuclideanSpace.single j 1)

attribute [instance] RectifiableVarifold.locallyFinite

/-- The first variation `δV(X) = ∫ div_{T_x V} X(x) dμ_V(x)` of a rectifiable `k`-varifold `V`
along a vector field `X`. -/
@[expose]
noncomputable def firstVariation {n k : ℕ} (V : RectifiableVarifold n k)
    (X : Euc n → Euc n) : ℝ :=
  ∫ x, tangentialDiv (V.tangentPlane x) X x ∂V.weight

/-- Definitional unfolding of `firstVariation`. -/
theorem firstVariation_def {n k : ℕ} (V : RectifiableVarifold n k)
    (X : Euc n → Euc n) :
    firstVariation V X = ∫ x, tangentialDiv (V.tangentPlane x) X x ∂V.weight := rfl

/-- `V` has generalized mean curvature `H` if `H` is locally integrable with respect to `μ_V`
and `δV(X) = -∫ ⟨H(x), X(x)⟩ dμ_V(x)` for every `C¹` compactly supported vector field `X`. -/
@[expose]
def HasGeneralizedMeanCurvature {n k : ℕ} (V : RectifiableVarifold n k)
    (H : Euc n → Euc n) : Prop :=
  (∀ K : Set (Euc n), IsCompact K → IntegrableOn H K V.weight) ∧
  ∀ X : Euc n → Euc n, ContDiff ℝ 1 X → HasCompactSupport X →
    firstVariation V X = -∫ x, inner ℝ (H x) (X x) ∂V.weight

/-- A rectifiable `k`-varifold is stationary if its first variation vanishes identically
(equivalently, it has zero generalized mean curvature). -/
@[expose]
def IsStationary {n k : ℕ} (V : RectifiableVarifold n k) : Prop :=
  HasGeneralizedMeanCurvature V 0

/-- `V` has generalized mean curvature `H` bounded `μ_V`-almost everywhere by `Λ ≥ 0`. -/
@[expose]
def HasBoundedMeanCurvature {n k : ℕ} (V : RectifiableVarifold n k)
    (H : Euc n → Euc n) (Λ : ℝ) : Prop :=
  0 ≤ Λ ∧ HasGeneralizedMeanCurvature V H ∧ ∀ᵐ x ∂V.weight, ‖H x‖ ≤ Λ

/-- Characterization of stationarity as vanishing generalized mean curvature. -/
theorem isStationary_iff {n k : ℕ} {V : RectifiableVarifold n k} :
    IsStationary V ↔ HasGeneralizedMeanCurvature V 0 := Iff.rfl

/-- Every stationary varifold has generalized mean curvature `0` bounded by `0`. -/
theorem IsStationary.hasBoundedMeanCurvature_zero {n k : ℕ} {V : RectifiableVarifold n k}
    (hV : IsStationary V) : HasBoundedMeanCurvature V 0 0 :=
  ⟨le_rfl, hV, Filter.Eventually.of_forall fun _ => by simp⟩

/-- Concrete nontrivial example: a point mass `δ_{x₀}` as a stationary `0`-varifold in `ℝⁿ`. -/
@[expose]
noncomputable def diracVarifold {n : ℕ} (x₀ : Euc n) : RectifiableVarifold n 0 where
  weight := Measure.dirac x₀
  locallyFinite := inferInstance
  tangentPlane := fun _ => ⊥
  tangentPlane_dim := Filter.Eventually.of_forall fun _ => finrank_bot ℝ (Euc n)
  measurable_proj := fun _ _ => measurable_const

/-- Every Dirac `0`-varifold is stationary. -/
theorem isStationary_diracVarifold {n : ℕ} (x₀ : Euc n) :
    IsStationary (diracVarifold x₀) := by
  refine ⟨fun K _ => integrableOn_zero, fun X _ _ => ?_⟩
  have hbot : (planeProj (⊥ : Submodule ℝ (Euc n))).toLinearMap = 0 :=
    LinearMap.ext fun v => (Submodule.mem_bot ℝ).mp (Submodule.orthogonalProjectionOnto ⊥ v).2
  simp [firstVariation, diracVarifold, tangentialDiv, hbot]

/-! ### 3. Cubic Hermite Radial Cutoff and Smoothed Monotonicity -/

/-- Explicit `C¹` nonincreasing cubic Hermite cutoff equal to `1` on `(-∞, δ]` and `0` on
`[1, ∞)` for `0 < δ < 1`. -/
@[expose]
noncomputable def hermiteCutoff (δ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ δ then 1
  else if 1 ≤ t then 0
  else
    let s := (t - δ) / (1 - δ)
    1 - 3 * s ^ 2 + 2 * s ^ 3

private lemma hermiteCutoff_eq_one {δ t : ℝ} (ht : t ≤ δ) : hermiteCutoff δ t = 1 := by
  simp [hermiteCutoff, ht]

private lemma hermiteCutoff_eq_zero {δ t : ℝ} (hδ : δ < 1) (ht : 1 ≤ t) :
    hermiteCutoff δ t = 0 := by
  have hnot : ¬ t ≤ δ := by linarith
  simp [hermiteCutoff, hnot, ht]

private lemma hermiteCutoff_bounds {δ : ℝ} (_hδ : δ < 1) (t : ℝ) :
    0 ≤ hermiteCutoff δ t ∧ hermiteCutoff δ t ≤ 1 := by
  unfold hermiteCutoff
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2
    set s := (t - δ) / (1 - δ)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
    have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    constructor
    · nlinarith [mul_nonneg (sq_nonneg (1 - s)) (by linarith : 0 ≤ 1 + 2 * s)]
    · nlinarith [mul_nonneg (sq_nonneg s) (by linarith : 0 ≤ 3 - 2 * s)]

private lemma hermiteCutoff_contDiff {δ : ℝ} (hδ : δ < 1) :
    ContDiff ℝ 1 (hermiteCutoff δ) := by
  have h1δ : (1 - δ : ℝ) ≠ 0 := by linarith
  let p : ℝ → ℝ := fun t =>
    1 - 3 * ((t - δ) / (1 - δ)) ^ 2 + 2 * ((t - δ) / (1 - δ)) ^ 3
  let p' : ℝ → ℝ := fun t =>
    (-6 * ((t - δ) / (1 - δ)) + 6 * ((t - δ) / (1 - δ)) ^ 2) / (1 - δ)
  have hp : ∀ t, HasDerivAt p (p' t) t := by
    intro t
    have hs : HasDerivAt (fun x : ℝ => (x - δ) / (1 - δ)) (1 / (1 - δ)) t := by
      simpa using ((hasDerivAt_id t).sub_const δ).div_const (1 - δ)
    have hs2 := hs.fun_mul hs
    have hs3 := hs2.fun_mul hs
    have h123 :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hs2.const_mul 3)).fun_add (hs3.const_mul 2)
    have h123' : HasDerivAt p _ t := h123.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by dsimp only [p]; ring)
    convert h123' using 1
    dsimp only [p']
    ring
  have hpδ : p δ = 1 := by simp [p]
  have hp1 : p 1 = 0 := by simp [p, div_self h1δ]; norm_num
  have hp'δ : p' δ = 0 := by simp [p']
  have hp'1 : p' 1 = 0 := by simp [p', div_self h1δ]
  let g : ℝ → ℝ := fun t => p' (max δ (min 1 t))
  have hderiv : ∀ t, HasDerivAt (hermiteCutoff δ) (g t) t := by
    intro t
    rcases lt_trichotomy t δ with htδ | htδ | hδt
    · have hgt : g t = 0 := by
        simp only [g, min_eq_right (le_of_lt (htδ.trans hδ)), max_eq_left (le_of_lt htδ), hp'δ]
      rw [hgt]
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds htδ] with y hy
      exact hermiteCutoff_eq_one (le_of_lt hy)
    · rw [htδ]
      have hgt : g δ = 0 := by
        simp only [g, min_eq_right (le_of_lt hδ), max_self, hp'δ]
      rw [hgt]
      have hL : HasDerivWithinAt (hermiteCutoff δ) 0 (Set.Iic δ) δ :=
        (hasDerivAt_const δ (1 : ℝ)).hasDerivWithinAt.congr
          (fun y hy => hermiteCutoff_eq_one hy) (hermiteCutoff_eq_one le_rfl)
      have hR : HasDerivWithinAt (hermiteCutoff δ) 0 (Set.Ici δ) δ := by
        have hEq : hermiteCutoff δ =ᶠ[𝓝[≥] δ] p := by
          filter_upwards [Ico_mem_nhdsGE hδ] with y hy
          by_cases hyδ : y ≤ δ
          · have hy' : y = δ := le_antisymm hyδ hy.1
            rw [hy', hermiteCutoff_eq_one le_rfl, hpδ]
          · have hy1 : ¬ (1 ≤ y) := not_le.mpr hy.2
            simp [hermiteCutoff, hyδ, hy1, p]
        have hR' := (hp δ).hasDerivWithinAt (s := Set.Ici δ)
        rw [hp'δ] at hR'
        exact hR'.congr_of_eventuallyEq hEq (by rw [hermiteCutoff_eq_one le_rfl, hpδ])
      have hU := hL.union hR
      rw [Set.Iic_union_Ici] at hU
      exact hasDerivWithinAt_univ.mp hU
    · rcases lt_trichotomy t 1 with ht1 | rfl | h1t
      · have hgt : g t = p' t := by
          simp only [g, min_eq_right (le_of_lt ht1), max_eq_right (le_of_lt hδt)]
        rw [hgt]
        refine (hp t).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hδt ht1] with y hy
        have hyδ : ¬ (y ≤ δ) := not_le.mpr hy.1
        have hy1 : ¬ (1 ≤ y) := not_le.mpr hy.2
        simp [hermiteCutoff, hyδ, hy1, p]
      · have hgt : g 1 = 0 := by
          simp only [g, min_self, max_eq_right (le_of_lt hδ), hp'1]
        rw [hgt]
        have hL : HasDerivWithinAt (hermiteCutoff δ) 0 (Set.Iic 1) 1 := by
          have hEq : hermiteCutoff δ =ᶠ[𝓝[≤] 1] p := by
            filter_upwards [Ioc_mem_nhdsLE hδ] with y hy
            by_cases hy1 : 1 ≤ y
            · have hy' : y = 1 := le_antisymm hy.2 hy1
              rw [hy', hermiteCutoff_eq_zero hδ le_rfl, hp1]
            · have hyδ : ¬ (y ≤ δ) := not_le.mpr hy.1
              simp [hermiteCutoff, hyδ, hy1, p]
          have hL' := (hp 1).hasDerivWithinAt (s := Set.Iic 1)
          rw [hp'1] at hL'
          exact hL'.congr_of_eventuallyEq hEq (by rw [hermiteCutoff_eq_zero hδ le_rfl, hp1])
        have hR : HasDerivWithinAt (hermiteCutoff δ) 0 (Set.Ici 1) 1 :=
          (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
            (fun y hy => hermiteCutoff_eq_zero hδ hy) (hermiteCutoff_eq_zero hδ le_rfl)
        have hU := hL.union hR
        rw [Set.Iic_union_Ici] at hU
        exact hasDerivWithinAt_univ.mp hU
      · have hgt : g t = 0 := by
          simp only [g, min_eq_left (le_of_lt h1t), max_eq_right (le_of_lt hδ), hp'1]
        rw [hgt]
        refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h1t] with y hy
        exact hermiteCutoff_eq_zero hδ (le_of_lt hy)
  have hg_cont : Continuous g := by
    have hp'_cont : Continuous p' := by fun_prop
    exact hp'_cont.comp (continuous_const.max (continuous_const.min continuous_id))
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hderiv t).differentiableAt, ?_⟩
  have hderiv_eq : deriv (hermiteCutoff δ) = g := funext fun t => (hderiv t).deriv
  rw [hderiv_eq]
  exact hg_cont

private lemma hermiteCutoff_deriv_nonpos {δ : ℝ} (hδ : δ < 1) (t : ℝ) :
    deriv (hermiteCutoff δ) t ≤ 0 := by
  have hanti : Antitone (hermiteCutoff δ) := by
    intro t₁ t₂ hle
    by_cases h1 : t₁ ≤ δ
    · rw [hermiteCutoff_eq_one h1]
      exact (hermiteCutoff_bounds hδ t₂).2
    · by_cases h2 : 1 ≤ t₂
      · rw [hermiteCutoff_eq_zero hδ h2]
        exact (hermiteCutoff_bounds hδ t₁).1
      · push Not at h1 h2
        have h1' : ¬ t₂ ≤ δ := by linarith
        have h2' : ¬ 1 ≤ t₁ := by linarith
        simp only [hermiteCutoff, h1.not_ge, h1', h2.not_ge, h2', ↓reduceIte]
        set s₁ := (t₁ - δ) / (1 - δ)
        set s₂ := (t₂ - δ) / (1 - δ)
        have h1δ : 0 < 1 - δ := by linarith
        have hs10 : 0 ≤ s₁ := div_nonneg (by linarith) h1δ.le
        have hs12 : s₁ ≤ s₂ := div_le_div_of_nonneg_right (by linarith) h1δ.le
        have hs21 : s₂ ≤ 1 := (div_le_one h1δ).2 (by linarith)
        have hfac :
            0 ≤ 2 * s₁ * (1 - s₁) + 2 * s₂ * (1 - s₂) + s₁ * (1 - s₂) + s₂ * (1 - s₁) := by
          nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hs12) hfac]
  have hd : HasDerivAt (hermiteCutoff δ) (deriv (hermiteCutoff δ) t) t :=
    ((hermiteCutoff_contDiff hδ).differentiable (by simp) t).hasDerivAt
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd) (Eventually.of_forall fun x => ?_)
  rw [slope_def_field]
  rcases le_total x t with hx | hx
  · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hanti hx)) (sub_nonpos.mpr hx)
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti hx)) (sub_nonneg.mpr hx)

private lemma hermiteCutoff_tendsto_indicator (r : ℝ) (_hr : 0 ≤ r) :
    Tendsto (fun m : ℕ => hermiteCutoff (1 - 1 / ((m : ℝ) + 2)) r)
      atTop (nhds (if r < 1 then (1 : ℝ) else 0)) := by
  by_cases hr1 : r < 1
  · simp only [hr1, ↓reduceIte]
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / (1 - r))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    symm
    apply hermiteCutoff_eq_one
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h1r : 0 < 1 - r := by linarith
    have hm' : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hdiv : 1 / ((m : ℝ) + 2) ≤ 1 - r := by
      rw [div_le_iff₀ hpos]
      have h1 : 1 ≤ (1 - r) * (N : ℝ) := by
        have := (div_le_iff₀ h1r).mp hN
        linarith
      nlinarith
    linarith
  · simp only [hr1, ↓reduceIte]
    have h1r : 1 ≤ r := not_lt.mp hr1
    have hzero : (fun m : ℕ => hermiteCutoff (1 - 1 / ((m : ℝ) + 2)) r) = fun _ => 0 := by
      funext m
      apply hermiteCutoff_eq_zero _ h1r
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    rw [hzero]
    exact tendsto_const_nhds

/-- The smoothed `k`-dimensional mass ratio `ρ⁻ᵏ ∫ φ(‖y - x₀‖ / ρ) dμ_V(y)`. -/
@[expose]
noncomputable def smoothedMassRatio {n k : ℕ} (V : RectifiableVarifold n k)
    (φ : ℝ → ℝ) (x₀ : Euc n) (ρ : ℝ) : ℝ :=
  ρ⁻¹ ^ k * ∫ y, φ (‖y - x₀‖ / ρ) ∂V.weight

private lemma hasDerivAt_inv_real {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : ContinuousAt (fun y : ℝ => -(y * x)⁻¹) x :=
    ((continuousAt_id.mul continuousAt_const).inv₀ (mul_ne_zero hx hx)).neg
  have htend : Filter.Tendsto (fun y : ℝ => -(y * x)⁻¹) (𝓝[≠] x) (𝓝 (-(x ^ 2)⁻¹)) := by
    simpa [sq] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  have hne0 : ∀ᶠ y in 𝓝[≠] x, y ≠ 0 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx)
  filter_upwards [self_mem_nhdsWithin, hne0] with y hyx hy0
  rw [slope_def_field]
  field_simp [hy0, hx, sub_ne_zero.mpr hyx]
  ring

private lemma hasDerivAt_inv_pow_real {x : ℝ} (hx : x ≠ 0) (k : ℕ) :
    HasDerivAt (fun y : ℝ => y⁻¹ ^ k) (-(k : ℝ) * x⁻¹ ^ (k + 1)) x := by
  induction k with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ m ih =>
    have hmul := ih.mul (hasDerivAt_inv_real hx)
    have hfun : (fun y : ℝ => y⁻¹ ^ (m + 1)) = (fun y : ℝ => y⁻¹ ^ m) * (fun y : ℝ => y⁻¹) := by
      ext y; simp [pow_succ]
    rw [hfun]
    refine hmul.congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hx]
    ring

private lemma hasDerivAt_smoothedMassRatio {n k : ℕ} (V : RectifiableVarifold n k)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (x₀ : Euc n) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (smoothedMassRatio V (hermiteCutoff δ) x₀)
      (-ρ⁻¹ ^ (k + 1) * ∫ y,
        ((k : ℝ) * hermiteCutoff δ (‖y - x₀‖ / ρ)
          + (‖y - x₀‖ / ρ) * deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ)) ∂V.weight) ρ := by
  set φ := hermiteCutoff δ
  have hφ : ContDiff ℝ 1 φ := hermiteCutoff_contDiff hδ1
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ'_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  set s : Set ℝ := Set.Ioo (ρ / 2) (2 * ρ)
  have hs : s ∈ 𝓝 ρ := Ioo_mem_nhds (by linarith) (by linarith)
  set K : Set (Euc n) := Metric.closedBall x₀ (2 * ρ)
  have hK_meas : MeasurableSet K := measurableSet_closedBall
  have hK_fin : V.weight K < ⊤ := (isCompact_closedBall x₀ (2 * ρ)).measure_lt_top
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ'_cont.continuousOn (s := Set.Icc (0 : ℝ) 4))
  set M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  set C : ℝ := M' * (2 * ρ) / (ρ / 2) ^ 2
  set F : ℝ → Euc n → ℝ := fun r y => φ (‖y - x₀‖ / r)
  set F' : ℝ → Euc n → ℝ := fun r y => deriv φ (‖y - x₀‖ / r) * (-‖y - x₀‖ / r ^ 2)
  have hF_meas : ∀ r : ℝ, AEStronglyMeasurable (F r) V.weight := fun r =>
    (hφ_cont.comp ((continuous_id.sub continuous_const).norm.div_const r)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' ρ) V.weight :=
    ((hφ'_cont.comp ((continuous_id.sub continuous_const).norm.div_const ρ)).mul
      (((continuous_id.sub continuous_const).norm.neg).div_const (ρ ^ 2))).aestronglyMeasurable
  have h1_int : Integrable (K.indicator (fun _ => (1 : ℝ))) V.weight :=
    (integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_meas
  have hF_int : Integrable (F ρ) V.weight := by
    refine h1_int.mono' (hF_meas ρ) (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]
      have hb := hermiteCutoff_bounds hδ1 (‖y - x₀‖ / ρ)
      rw [abs_of_nonneg hb.1]
      exact hb.2
    · rw [Set.indicator_of_notMem hy]
      have hgt : 2 * ρ < ‖y - x₀‖ := by
        simpa [K, Metric.mem_closedBall, dist_eq_norm] using hy
      have hge1 : 1 ≤ ‖y - x₀‖ / ρ := (one_le_div hρ).mpr (by linarith)
      simp [F, φ, hermiteCutoff_eq_zero hδ1 hge1]
  have hbound_int : Integrable (K.indicator (fun _ => C)) V.weight :=
    (integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_meas
  have h_bound : ∀ᵐ y ∂V.weight, ∀ r ∈ s, ‖F' r y‖ ≤ K.indicator (fun _ => C) y := by
    refine Filter.Eventually.of_forall fun y r hr => ?_
    have hr0 : 0 < r := by linarith [hr.1]
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]
      have hyn : ‖y - x₀‖ ≤ 2 * ρ := by
        simpa [K, Metric.mem_closedBall, dist_eq_norm] using hy
      have ht_mem : ‖y - x₀‖ / r ∈ Set.Icc (0 : ℝ) 4 := by
        refine ⟨div_nonneg (norm_nonneg _) hr0.le, ?_⟩
        rw [div_le_iff₀ hr0]
        linarith [hr.1]
      have hderiv_le : ‖deriv φ (‖y - x₀‖ / r)‖ ≤ M' :=
        (hM _ ht_mem).trans (le_max_left M 0)
      have hfac_le : ‖-‖y - x₀‖ / r ^ 2‖ ≤ 2 * ρ / (ρ / 2) ^ 2 := by
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (sq_nonneg r)]
        have hsq : (ρ / 2) ^ 2 ≤ r ^ 2 := by nlinarith [hr.1]
        exact div_le_div₀ (by linarith) hyn (by positivity) hsq
      calc ‖F' r y‖ = ‖deriv φ (‖y - x₀‖ / r)‖ * ‖-‖y - x₀‖ / r ^ 2‖ := norm_mul _ _
        _ ≤ M' * (2 * ρ / (ρ / 2) ^ 2) :=
            mul_le_mul hderiv_le hfac_le (norm_nonneg _) hM'_nonneg
        _ = C := by ring
    · rw [Set.indicator_of_notMem hy]
      have hgt : 2 * ρ < ‖y - x₀‖ := by
        simpa [K, Metric.mem_closedBall, dist_eq_norm] using hy
      have hgt1 : 1 < ‖y - x₀‖ / r := (one_lt_div hr0).mpr (by linarith [hr.2])
      have hev : φ =ᶠ[𝓝 (‖y - x₀‖ / r)] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hgt1] with t ht
        exact hermiteCutoff_eq_zero hδ1 (le_of_lt ht)
      have hd0 : deriv φ (‖y - x₀‖ / r) = 0 := by
        rw [hev.deriv_eq, deriv_const]
      simp [F', hd0]
  have h_deriv : ∀ᵐ y ∂V.weight, ∀ r ∈ s, HasDerivAt (fun r => F r y) (F' r y) r := by
    refine Filter.Eventually.of_forall fun y r hr => ?_
    have hr0 : 0 < r := by linarith [hr.1]
    have h1 : HasDerivAt (fun t : ℝ => ‖y - x₀‖ / t) (-‖y - x₀‖ / r ^ 2) r := by
      have h := (hasDerivAt_inv_real hr0.ne').const_mul ‖y - x₀‖
      simpa [div_eq_mul_inv, neg_div] using h
    exact (hφ_diff (‖y - x₀‖ / r)).hasDerivAt.comp r h1
  obtain ⟨hF'_int, hInt_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_deriv
  have hpow_deriv : HasDerivAt (fun r : ℝ => r⁻¹ ^ k) (-(k : ℝ) * ρ⁻¹ ^ (k + 1)) ρ :=
    hasDerivAt_inv_pow_real hρ.ne' k
  have hprod := hpow_deriv.mul hInt_deriv
  change HasDerivAt (smoothedMassRatio V (hermiteCutoff δ) x₀) _ ρ at hprod
  refine hprod.congr_deriv ?_
  have hG_int : Integrable (fun y => (‖y - x₀‖ / ρ) * deriv φ (‖y - x₀‖ / ρ)) V.weight := by
    have h := hF'_int.const_mul (-ρ)
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [F']
    field_simp [hρ.ne']
  have hF_mul_int : Integrable (fun y => (k : ℝ) * F ρ y) V.weight := hF_int.const_mul (k : ℝ)
  have hF'_eq : ∫ y, F' ρ y ∂V.weight =
      -ρ⁻¹ * ∫ y, (‖y - x₀‖ / ρ) * deriv φ (‖y - x₀‖ / ρ) ∂V.weight := by
    rw [← integral_const_mul]
    congr 1
    ext y
    simp only [F']
    field_simp [hρ.ne']
  rw [hF'_eq, integral_add hF_mul_int hG_int, integral_const_mul]
  simp only [F, φ, pow_succ]
  ring


private lemma measurable_planeProj_apply {n k : ℕ} (V : RectifiableVarifold n k) (x₀ : Euc n) :
    Measurable (fun y => planeProj (V.tangentPlane y) (y - x₀)) := by
  have h_eq : ∀ y : Euc n,
      planeProj (V.tangentPlane y) (y - x₀) =
        ∑ i : Fin n, ∑ j : Fin n,
          (inner ℝ (y - x₀) (EuclideanSpace.single i 1) *
            inner ℝ (planeProj (V.tangentPlane y) (EuclideanSpace.single i 1))
              (EuclideanSpace.single j 1)) • EuclideanSpace.single j 1 := by
    intro y
    set b := EuclideanSpace.basisFun (Fin n) ℝ
    have hb_single : ∀ i : Fin n, b i = EuclideanSpace.single i 1 := fun i => by
      simp [b, EuclideanSpace.basisFun_apply]
    have hw : y - x₀ = ∑ i : Fin n, inner ℝ (y - x₀) (EuclideanSpace.single i 1) •
        EuclideanSpace.single i 1 := by
      conv_lhs => rw [← b.sum_repr' (y - x₀)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb_single, real_inner_comm]
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    have hp : planeProj (V.tangentPlane y) (EuclideanSpace.single i 1) =
        ∑ j : Fin n,
          inner ℝ (planeProj (V.tangentPlane y) (EuclideanSpace.single i 1))
            (EuclideanSpace.single j 1) • EuclideanSpace.single j 1 := by
      conv_lhs => rw [← b.sum_repr' (planeProj (V.tangentPlane y) (EuclideanSpace.single i 1))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hb_single, real_inner_comm]
    conv_lhs => rw [hp]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
  simp_rw [h_eq]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have h1 : Measurable (fun y : Euc n => inner ℝ (y - x₀) (EuclideanSpace.single i 1)) :=
    ((continuous_id.sub continuous_const).inner continuous_const).measurable
  exact (h1.mul (V.measurable_proj i j)).smul measurable_const

private lemma smoothed_monotonicity_deriv_nonneg {n k : ℕ} {V : RectifiableVarifold n k}
    {H : Euc n → Euc n} {Λ : ℝ} (hH : HasBoundedMeanCurvature V H Λ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (x₀ : Euc n) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ deriv (fun r => Real.exp (Λ * r) * smoothedMassRatio V (hermiteCutoff δ) x₀ r) ρ := by
  have hexp : HasDerivAt (fun r => Real.exp (Λ * r)) (Real.exp (Λ * ρ) * Λ) ρ := by
    have h1 : HasDerivAt (fun r => Λ * r) Λ ρ := by
      simpa using (hasDerivAt_id ρ).const_mul Λ
    simpa [mul_comm] using h1.exp
  have hM := hasDerivAt_smoothedMassRatio V hδ0 hδ1 x₀ hρ
  have hprod : HasDerivAt
      (fun r => Real.exp (Λ * r) * smoothedMassRatio V (hermiteCutoff δ) x₀ r) _ ρ :=
    hexp.mul hM
  rw [hprod.deriv]
  have h_eq :
      Real.exp (Λ * ρ) * Λ * smoothedMassRatio V (hermiteCutoff δ) x₀ ρ +
        Real.exp (Λ * ρ) *
          (-ρ⁻¹ ^ (k + 1) *
            ∫ y, ((k : ℝ) * hermiteCutoff δ (‖y - x₀‖ / ρ)
              + (‖y - x₀‖ / ρ) * deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ)) ∂V.weight) =
      Real.exp (Λ * ρ) * ρ⁻¹ ^ (k + 1) *
        (Λ * ρ * ∫ y, hermiteCutoff δ (‖y - x₀‖ / ρ) ∂V.weight -
          ∫ y, ((k : ℝ) * hermiteCutoff δ (‖y - x₀‖ / ρ)
            + (‖y - x₀‖ / ρ) * deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ)) ∂V.weight) := by
    unfold smoothedMassRatio
    have hρ0 : ρ ≠ 0 := hρ.ne'
    have hpow : ρ⁻¹ ^ (k + 1) * ρ = ρ⁻¹ ^ k := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hρ0, mul_one]
    linear_combination
      Real.exp (Λ * ρ) * Λ * (∫ y, hermiteCutoff δ (‖y - x₀‖ / ρ) ∂V.weight) * (-hpow)
  rw [h_eq]
  apply mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (inv_nonneg.mpr hρ.le) _))
  rw [sub_nonneg]
  let γ : ℝ → ℝ := fun t => hermiteCutoff δ (t / ρ)
  let X : Euc n → Euc n := radialField x₀ γ
  have hφ_cd : ContDiff ℝ 1 (hermiteCutoff δ) := hermiteCutoff_contDiff hδ1
  have hφ_cont : Continuous (hermiteCutoff δ) := hφ_cd.continuous
  have hdφ_cont : Continuous (deriv (hermiteCutoff δ)) := hφ_cd.continuous_deriv le_rfl
  have hγ_cd : ContDiff ℝ 1 γ := hφ_cd.comp (contDiff_id.div_const ρ)
  have hγ0 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t = γ 0 := by
    have hmem : Set.Iio (δ * ρ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (mul_pos hδ0 hρ)
    filter_upwards [hmem] with t ht
    change hermiteCutoff δ (t / ρ) = hermiteCutoff δ (0 / ρ)
    rw [hermiteCutoff_eq_one ((div_le_iff₀ hρ).mpr ht.le),
      hermiteCutoff_eq_one (by simp [hδ0.le])]
  have hderiv_γ : ∀ t : ℝ, deriv γ t = deriv (hermiteCutoff δ) (t / ρ) / ρ := by
    intro t
    have hdiff : DifferentiableAt ℝ (hermiteCutoff δ) (t / ρ) :=
      hφ_cd.differentiable one_ne_zero (t / ρ)
    have hlin : HasDerivAt (fun s : ℝ => s / ρ) (1 / ρ) t := by
      simpa using (hasDerivAt_id t).div_const ρ
    have hc : HasDerivAt γ (deriv (hermiteCutoff δ) (t / ρ) * (1 / ρ)) t := by
      simpa [γ, Function.comp_def] using hdiff.hasDerivAt.comp t hlin
    rw [hc.deriv, mul_one_div]
  have hdφ_zero : ∀ t : ℝ, 1 < t → deriv (hermiteCutoff δ) t = 0 := by
    intro t ht
    have hev : hermiteCutoff δ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hermiteCutoff_eq_zero hδ1 hs.le
    rw [hev.deriv_eq, deriv_const]
  have hX_cd : ContDiff ℝ 1 X := contDiff_radialField x₀ γ hγ_cd hγ0
  have hX_zero_out : ∀ y : Euc n, y ∉ Metric.closedBall x₀ ρ → X y = 0 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
    have h1 : 1 ≤ ‖y - x₀‖ / ρ := (one_le_div hρ).mpr hy.le
    simp [X, radialField, γ, hermiteCutoff_eq_zero hδ1 h1]
  have hX_supp : HasCompactSupport X := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ρ) ?_
    intro y hy
    by_contra hnot
    exact hy (hX_zero_out y hnot)
  have hfv : firstVariation V X = -∫ y, inner ℝ (H y) (X y) ∂V.weight :=
    hH.2.1.2 X hX_cd hX_supp
  have hnorm_div_cont : Continuous (fun y : Euc n => ‖y - x₀‖ / ρ) :=
    (continuous_id.sub continuous_const).norm.div_const ρ
  have h_le1 :
      ∫ y, ((k : ℝ) * hermiteCutoff δ (‖y - x₀‖ / ρ)
        + (‖y - x₀‖ / ρ) * deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ)) ∂V.weight ≤
      firstVariation V X := by
    unfold firstVariation
    let f : Euc n → ℝ := fun y =>
      (k : ℝ) * hermiteCutoff δ (‖y - x₀‖ / ρ) +
        (‖y - x₀‖ / ρ) * deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ)
    let D : Euc n → ℝ := fun y =>
      (k : ℝ) * hermiteCutoff δ (‖y - x₀‖ / ρ) +
        2 * (‖y - x₀‖ / ρ) * |deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ)|
    have hf_cont : Continuous f :=
      (continuous_const.mul (hφ_cont.comp hnorm_div_cont)).add
        (hnorm_div_cont.mul (hdφ_cont.comp hnorm_div_cont))
    have hf_supp : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ρ) ?_
      intro y hy
      rw [Function.mem_support] at hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hgt
      push Not at hgt
      have h1 : 1 < ‖y - x₀‖ / ρ := (one_lt_div hρ).mpr hgt
      exact hy (by simp [f, hermiteCutoff_eq_zero hδ1 h1.le, hdφ_zero _ h1])
    have hf_int : Integrable f V.weight := hf_cont.integrable_of_hasCompactSupport hf_supp
    have hD_cont : Continuous D :=
      (continuous_const.mul (hφ_cont.comp hnorm_div_cont)).add
        ((continuous_const.mul hnorm_div_cont).mul (hdφ_cont.comp hnorm_div_cont).abs)
    have hD_supp : HasCompactSupport D := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ρ) ?_
      intro y hy
      rw [Function.mem_support] at hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hgt
      push Not at hgt
      have h1 : 1 < ‖y - x₀‖ / ρ := (one_lt_div hρ).mpr hgt
      exact hy (by simp [D, hermiteCutoff_eq_zero hδ1 h1.le, hdφ_zero _ h1])
    have hD_int : Integrable D V.weight := hD_cont.integrable_of_hasCompactSupport hD_supp
    have htd_ae : ∀ᵐ y ∂V.weight,
        tangentialDiv (V.tangentPlane y) X y =
          f y - deriv γ ‖y - x₀‖ * ‖y - x₀‖⁻¹ *
            ‖(y - x₀) - planeProj (V.tangentPlane y) (y - x₀)‖ ^ 2 := by
      filter_upwards [V.tangentPlane_dim] with y hy
      rw [tangentialDiv_radialField (V.tangentPlane y) x₀ γ hγ_cd hγ0 y, hy, hderiv_γ]
      change (k : ℝ) * hermiteCutoff δ (‖y - x₀‖ / ρ) +
          ‖y - x₀‖ * (deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ) / ρ) - _ = _
      simp only [f]
      ring
    have hg_meas :
        AEStronglyMeasurable (fun y => tangentialDiv (V.tangentPlane y) X y) V.weight := by
      have hm : Measurable (fun y : Euc n =>
          f y - deriv γ ‖y - x₀‖ * ‖y - x₀‖⁻¹ *
            ‖(y - x₀) - planeProj (V.tangentPlane y) (y - x₀)‖ ^ 2) := by
        have hm1 : Measurable (fun y : Euc n => deriv γ ‖y - x₀‖) := by
          simp_rw [hderiv_γ]
          exact (hdφ_cont.comp hnorm_div_cont).measurable.div_const ρ
        have hm2 : Measurable (fun y : Euc n => ‖y - x₀‖⁻¹) :=
          (continuous_id.sub continuous_const).norm.measurable.inv
        have hm3 : Measurable (fun y : Euc n =>
            ‖(y - x₀) - planeProj (V.tangentPlane y) (y - x₀)‖ ^ 2) :=
          (((continuous_id.sub continuous_const).measurable.sub
            (measurable_planeProj_apply V x₀)).norm).pow_const 2
        exact hf_cont.measurable.sub ((hm1.mul hm2).mul hm3)
      exact hm.aestronglyMeasurable.congr (htd_ae.mono fun _ h => h.symm)
    have hg_dom : ∀ᵐ y ∂V.weight, ‖tangentialDiv (V.tangentPlane y) X y‖ ≤ D y := by
      filter_upwards [htd_ae] with y hy
      rw [hy, Real.norm_eq_abs]
      set a := (k : ℝ) * hermiteCutoff δ (‖y - x₀‖ / ρ)
      set b := (‖y - x₀‖ / ρ) * deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ)
      set c := deriv γ ‖y - x₀‖ * ‖y - x₀‖⁻¹ *
        ‖(y - x₀) - planeProj (V.tangentPlane y) (y - x₀)‖ ^ 2
      have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) (hermiteCutoff_bounds hδ1 _).1
      have hperp : ‖(y - x₀) - planeProj (V.tangentPlane y) (y - x₀)‖ ^ 2 ≤ ‖y - x₀‖ ^ 2 := by
        have hpy := norm_sq_planeProj_add_perp (V.tangentPlane y) (y - x₀)
        nlinarith [sq_nonneg ‖planeProj (V.tangentPlane y) (y - x₀)‖]
      have hinv_le : ‖y - x₀‖⁻¹ *
          ‖(y - x₀) - planeProj (V.tangentPlane y) (y - x₀)‖ ^ 2 ≤ ‖y - x₀‖ := by
        by_cases h0 : ‖y - x₀‖ = 0
        · simp [h0]
        · calc ‖y - x₀‖⁻¹ * ‖(y - x₀) - planeProj (V.tangentPlane y) (y - x₀)‖ ^ 2
              ≤ ‖y - x₀‖⁻¹ * ‖y - x₀‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hperp (inv_nonneg.mpr (norm_nonneg _))
            _ = ‖y - x₀‖ := by field_simp [h0]
      have hc_abs : |c| ≤ (‖y - x₀‖ / ρ) * |deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ)| := by
        rw [show c = deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ) / ρ *
            (‖y - x₀‖⁻¹ * ‖(y - x₀) - planeProj (V.tangentPlane y) (y - x₀)‖ ^ 2) by
              simp [c, hderiv_γ, mul_assoc]]
        rw [abs_mul, abs_div, abs_of_pos hρ,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _))]
        calc |deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ)| / ρ *
              (‖y - x₀‖⁻¹ * ‖(y - x₀) - planeProj (V.tangentPlane y) (y - x₀)‖ ^ 2)
            ≤ |deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ)| / ρ * ‖y - x₀‖ :=
              mul_le_mul_of_nonneg_left hinv_le (div_nonneg (abs_nonneg _) hρ.le)
          _ = (‖y - x₀‖ / ρ) * |deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ)| := by ring
      have hb_abs : |b| = (‖y - x₀‖ / ρ) * |deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ)| := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg _) hρ.le)]
      have htri : |a + b - c| ≤ |a| + |b| + |c| := by
        calc |a + b - c| ≤ |a + b| + |c| := abs_sub _ _
          _ ≤ |a| + |b| + |c| := by linarith [abs_add_le a b]
      rw [abs_of_nonneg ha0] at htri
      change |a + b - c| ≤ a + 2 * (‖y - x₀‖ / ρ) * |deriv (hermiteCutoff δ) (‖y - x₀‖ / ρ)|
      linarith
    have hg_int : Integrable (fun y => tangentialDiv (V.tangentPlane y) X y) V.weight :=
      hD_int.mono' hg_meas hg_dom
    refine integral_mono_ae hf_int hg_int ?_
    filter_upwards [htd_ae] with y hy
    rw [hy]
    have hdg : deriv γ ‖y - x₀‖ ≤ 0 := by
      rw [hderiv_γ]
      exact div_nonpos_of_nonpos_of_nonneg (hermiteCutoff_deriv_nonpos hδ1 _) hρ.le
    have hc_nonpos : deriv γ ‖y - x₀‖ * ‖y - x₀‖⁻¹ *
        ‖(y - x₀) - planeProj (V.tangentPlane y) (y - x₀)‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hdg (inv_nonneg.mpr (norm_nonneg _)))
        (sq_nonneg _)
    linarith
  have h_le2 :
      -∫ y, inner ℝ (H y) (X y) ∂V.weight ≤
      Λ * ρ * ∫ y, hermiteCutoff δ (‖y - x₀‖ / ρ) ∂V.weight := by
    rw [← integral_neg, ← integral_const_mul]
    have hrhs_cont : Continuous (fun y : Euc n => Λ * ρ * hermiteCutoff δ (‖y - x₀‖ / ρ)) :=
      continuous_const.mul (hφ_cont.comp hnorm_div_cont)
    have hrhs_supp :
        HasCompactSupport (fun y : Euc n => Λ * ρ * hermiteCutoff δ (‖y - x₀‖ / ρ)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ρ) ?_
      intro y hy
      rw [Function.mem_support] at hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hgt
      push Not at hgt
      have h1 : 1 ≤ ‖y - x₀‖ / ρ := (one_le_div hρ).mpr hgt.le
      exact hy (by simp [hermiteCutoff_eq_zero hδ1 h1])
    have hrhs_int : Integrable (fun y => Λ * ρ * hermiteCutoff δ (‖y - x₀‖ / ρ)) V.weight :=
      hrhs_cont.integrable_of_hasCompactSupport hrhs_supp
    have hlhs_int_on :
        IntegrableOn (fun y => inner ℝ (H y) (X y)) (Metric.closedBall x₀ ρ) V.weight := by
      have hH_on : IntegrableOn H (Metric.closedBall x₀ ρ) V.weight :=
        hH.2.1.1 _ (isCompact_closedBall x₀ ρ)
      refine (hH_on.norm.const_mul ρ).mono'
        (continuous_inner.comp_aestronglyMeasurable
          (hH_on.aestronglyMeasurable.prodMk hX_cd.continuous.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have hX_norm : ‖X y‖ ≤ ρ := by
        simp only [X, radialField, γ, norm_smul, Real.norm_eq_abs]
        have hb := hermiteCutoff_bounds hδ1 (‖y - x₀‖ / ρ)
        rw [abs_of_nonneg hb.1]
        nlinarith [norm_nonneg (y - x₀)]
      calc ‖inner ℝ (H y) (X y)‖ ≤ ‖H y‖ * ‖X y‖ := abs_real_inner_le_norm (H y) (X y)
        _ ≤ ‖H y‖ * ρ := mul_le_mul_of_nonneg_left hX_norm (norm_nonneg _)
        _ = ρ * ‖H y‖ := mul_comm _ _
    have hlhs_int : Integrable (fun y => -inner ℝ (H y) (X y)) V.weight := by
      have hind : Integrable
          ((Metric.closedBall x₀ ρ).indicator (fun y => inner ℝ (H y) (X y))) V.weight :=
        hlhs_int_on.integrable_indicator measurableSet_closedBall
      have hfeq : (Metric.closedBall x₀ ρ).indicator (fun y => inner ℝ (H y) (X y)) =
          fun y => inner ℝ (H y) (X y) := by
        ext y
        by_cases hy : y ∈ Metric.closedBall x₀ ρ
        · simp [hy]
        · simp [hy, hX_zero_out y hy]
      rw [hfeq] at hind
      exact hind.neg
    refine integral_mono_ae hlhs_int hrhs_int ?_
    filter_upwards [hH.2.2] with y hHy
    by_cases hle : ‖y - x₀‖ ≤ ρ
    · have hb := hermiteCutoff_bounds hδ1 (‖y - x₀‖ / ρ)
      have hcs : -inner ℝ (H y) (y - x₀) ≤ Λ * ρ := by
        calc -inner ℝ (H y) (y - x₀) ≤ |inner ℝ (H y) (y - x₀)| := neg_le_abs _
          _ ≤ ‖H y‖ * ‖y - x₀‖ := abs_real_inner_le_norm (H y) (y - x₀)
          _ ≤ Λ * ρ := mul_le_mul hHy hle (norm_nonneg _) hH.1
      have hinner : -inner ℝ (H y) (X y) =
          hermiteCutoff δ (‖y - x₀‖ / ρ) * (-inner ℝ (H y) (y - x₀)) := by
        simp [X, radialField, γ, inner_smul_right]
      rw [hinner]
      calc hermiteCutoff δ (‖y - x₀‖ / ρ) * (-inner ℝ (H y) (y - x₀))
          ≤ hermiteCutoff δ (‖y - x₀‖ / ρ) * (Λ * ρ) :=
            mul_le_mul_of_nonneg_left hcs hb.1
        _ = Λ * ρ * hermiteCutoff δ (‖y - x₀‖ / ρ) := mul_comm _ _
    · push Not at hle
      have h1 : 1 ≤ ‖y - x₀‖ / ρ := (one_le_div hρ).mpr hle.le
      simp [X, radialField, γ, hermiteCutoff_eq_zero hδ1 h1]
  linarith

private lemma monotoneOn_exp_smoothedMassRatio {n k : ℕ} {V : RectifiableVarifold n k}
    {H : Euc n → Euc n} {Λ : ℝ} (hH : HasBoundedMeanCurvature V H Λ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (x₀ : Euc n) :
    MonotoneOn (fun ρ => Real.exp (Λ * ρ) * smoothedMassRatio V (hermiteCutoff δ) x₀ ρ)
      (Set.Ioi 0) := by
  have hd : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ
        (fun r => Real.exp (Λ * r) * smoothedMassRatio V (hermiteCutoff δ) x₀ r) ρ := by
    intro ρ hρ
    exact (((hasDerivAt_id ρ).const_mul Λ).exp.differentiableAt).mul
      (hasDerivAt_smoothedMassRatio V hδ0 hδ1 x₀ hρ).differentiableAt
  exact monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun ρ hρ => (hd ρ hρ).continuousAt.continuousWithinAt)
    (fun ρ hρ => (hd ρ (interior_subset hρ)).differentiableWithinAt)
    (fun ρ hρ => smoothed_monotonicity_deriv_nonneg hH hδ0 hδ1 x₀ (interior_subset hρ))

/-! ### 4. Allard's Monotonicity Formula for Balls -/

/-- The `k`-dimensional ball mass ratio `r⁻ᵏ μ(B(x₀, r))`. -/
@[expose]
noncomputable def massRatio {n : ℕ} (μ : Measure (Euc n)) (k : ℕ)
    (x₀ : Euc n) (r : ℝ) : ℝ :=
  r⁻¹ ^ k * (μ (Metric.ball x₀ r)).toReal

/-- Definitional unfolding of `massRatio`. -/
theorem massRatio_def {n : ℕ} (μ : Measure (Euc n)) (k : ℕ)
    (x₀ : Euc n) (r : ℝ) :
    massRatio μ k x₀ r = r⁻¹ ^ k * (μ (Metric.ball x₀ r)).toReal := rfl

/-- The `k`-dimensional ball mass ratio is nonnegative for `0 ≤ r`. -/
theorem massRatio_nonneg {n : ℕ} (μ : Measure (Euc n)) (k : ℕ)
    (x₀ : Euc n) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ massRatio μ k x₀ r := by
  rw [massRatio_def]
  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hr) k) ENNReal.toReal_nonneg

/-- The `k`-dimensional ball mass ratio of the zero measure vanishes. -/
@[simp]
theorem massRatio_zero_measure {n : ℕ} (k : ℕ) (x₀ : Euc n) (r : ℝ) :
    massRatio (0 : Measure (Euc n)) k x₀ r = 0 := by
  simp [massRatio_def]

private lemma tendsto_smoothedMassRatio_massRatio {n k : ℕ} (V : RectifiableVarifold n k)
    (x₀ : Euc n) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun m : ℕ => smoothedMassRatio V (hermiteCutoff (1 - 1 / ((m : ℝ) + 2))) x₀ ρ)
      atTop (nhds (massRatio V.weight k x₀ ρ)) := by
  unfold smoothedMassRatio massRatio
  refine Tendsto.const_mul (ρ⁻¹ ^ k) ?_
  have hint : ∫ y, (Metric.ball x₀ ρ).indicator (fun _ => (1 : ℝ)) y ∂V.weight =
      (V.weight (Metric.ball x₀ ρ)).toReal := by
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one, Measure.real]
  rw [← hint]
  refine tendsto_integral_of_dominated_convergence
    ((Metric.closedBall x₀ ρ).indicator (fun _ => (1 : ℝ))) ?_ ?_ ?_ ?_
  · intro m
    have hδ : 1 - 1 / ((m : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    exact ((hermiteCutoff_contDiff hδ).continuous.comp
      (((continuous_id.sub continuous_const).norm).div_const ρ)).aestronglyMeasurable
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (continuousOn_const.integrableOn_compact (isCompact_closedBall x₀ ρ))
  · intro m
    have hδ : 1 - 1 / ((m : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ Metric.closedBall x₀ ρ
    · rw [Set.indicator_of_mem hy]
      have hb := hermiteCutoff_bounds hδ (‖y - x₀‖ / ρ)
      rw [Real.norm_of_nonneg hb.1]
      exact hb.2
    · rw [Set.indicator_of_notMem hy]
      have hgt : ρ < ‖y - x₀‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have hge : 1 ≤ ‖y - x₀‖ / ρ := (one_le_div hρ).2 hgt.le
      rw [hermiteCutoff_eq_zero hδ hge, norm_zero]
  · refine Filter.Eventually.of_forall fun y => ?_
    have h := hermiteCutoff_tendsto_indicator (‖y - x₀‖ / ρ) (div_nonneg (norm_nonneg _) hρ.le)
    convert h using 2
    simp [Set.indicator, Metric.mem_ball, dist_eq_norm, div_lt_one hρ]

/-- **Allard's Monotonicity Formula**: for a rectifiable `k`-varifold `V` with generalized
mean curvature bounded by `Λ`, the exponentially weighted mass ratio
`r ↦ exp (Λ * r) * r⁻ᵏ * μ_V(B(x₀, r))` is monotone nondecreasing on `(0, ∞)`. -/
theorem allard_monotonicity_formula {n k : ℕ} {V : RectifiableVarifold n k}
    {H : Euc n → Euc n} {Λ : ℝ} (hH : HasBoundedMeanCurvature V H Λ) (x₀ : Euc n) :
    MonotoneOn (fun r => Real.exp (Λ * r) * massRatio V.weight k x₀ r) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have ht₁ := (tendsto_smoothedMassRatio_massRatio V x₀ hr₁).const_mul (Real.exp (Λ * r₁))
  have ht₂ := (tendsto_smoothedMassRatio_massRatio V x₀ hr₂).const_mul (Real.exp (Λ * r₂))
  refine le_of_tendsto_of_tendsto ht₁ ht₂ (Eventually.of_forall fun m => ?_)
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hδ0 : 0 < 1 - 1 / ((m : ℝ) + 2) := by
    rw [sub_pos, div_lt_one hm]
    linarith
  have hδ1 : 1 - 1 / ((m : ℝ) + 2) < 1 := by
    linarith [one_div_pos.mpr hm]
  exact monotoneOn_exp_smoothedMassRatio hH hδ0 hδ1 x₀ hr₁ hr₂ hle

/-- **Stationary Monotonicity Formula**: for a stationary rectifiable `k`-varifold `V`,
the mass ratio `r ↦ r⁻ᵏ * μ_V(B(x₀, r))` is monotone nondecreasing on `(0, ∞)`. -/
theorem stationary_monotonicity_formula {n k : ℕ} {V : RectifiableVarifold n k}
    (hV : IsStationary V) (x₀ : Euc n) :
    MonotoneOn (fun r => massRatio V.weight k x₀ r) (Set.Ioi 0) := by
  simpa using allard_monotonicity_formula hV.hasBoundedMeanCurvature_zero x₀

/-! ### 5. k-Dimensional Density and Upper Semicontinuity -/

/-- The `k`-dimensional density `Θᵏ(μ, x₀) = lim_{r → 0⁺} r⁻ᵏ μ(B(x₀, r))`
(normalized up to the dimensional volume constant `ω_k`). -/
@[expose]
noncomputable def density {n : ℕ} (μ : Measure (Euc n)) (k : ℕ) (x₀ : Euc n) : ℝ :=
  limUnder (nhdsWithin 0 (Set.Ioi 0)) (massRatio μ k x₀)

/-- Existence and monotonicity bound for the `k`-dimensional density `Θᵏ(μ_V, x₀)` of a
rectifiable `k`-varifold with bounded generalized mean curvature. -/
theorem tendsto_massRatio_density {n k : ℕ} {V : RectifiableVarifold n k}
    {H : Euc n → Euc n} {Λ : ℝ} (hH : HasBoundedMeanCurvature V H Λ) (x₀ : Euc n) :
    Tendsto (massRatio V.weight k x₀) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (density V.weight k x₀)) ∧
      0 ≤ density V.weight k x₀ ∧
      ∀ r > 0, density V.weight k x₀ ≤ Real.exp (Λ * r) * massRatio V.weight k x₀ r := by
  let g : ℝ → ℝ := fun r => Real.exp (Λ * r) * massRatio V.weight k x₀ r
  have hmono : MonotoneOn g (Set.Ioi 0) := allard_monotonicity_formula hH x₀
  have hnonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ g r := by
    intro r hr
    have hmr : 0 ≤ massRatio V.weight k x₀ r :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) k) ENNReal.toReal_nonneg
    exact mul_nonneg (Real.exp_pos _).le hmr
  have hbdd : BddBelow (g '' Set.Ioi 0) :=
    ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact hnonneg r hr⟩
  have hne : (g '' Set.Ioi 0).Nonempty := ⟨g 1, 1, zero_lt_one, rfl⟩
  let L : ℝ := sInf (g '' Set.Ioi 0)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 L) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun r hr =>
        lt_of_lt_of_le ha (csInf_le hbdd ⟨r, hr, rfl⟩)
    · obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hgb⟩ := exists_lt_of_csInf_lt hne hb
      exact Filter.eventually_of_mem (Ioo_mem_nhdsGT hr₀) fun r hr =>
        lt_of_le_of_lt (hmono hr.1 hr₀ hr.2.le) hgb
  have hexp : Tendsto (fun r : ℝ => Real.exp (-(Λ * r))) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun r : ℝ => Real.exp (-(Λ * r))) :=
      Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul_eq : (fun r => g r * Real.exp (-(Λ * r))) = massRatio V.weight k x₀ := by
    funext r
    simp only [g, Real.exp_neg]
    rw [mul_comm (Real.exp (Λ * r)), mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]
  have hmass : Tendsto (massRatio V.weight k x₀) (𝓝[>] 0) (𝓝 L) := by
    simpa [hmul_eq] using hg.mul hexp
  have hden : density V.weight k x₀ = L := hmass.limUnder_eq
  refine ⟨hden ▸ hmass, ?_, ?_⟩
  · rw [hden]
    exact le_csInf hne (by rintro _ ⟨r, hr, rfl⟩; exact hnonneg r hr)
  · intro r hr
    rw [hden]
    exact csInf_le hbdd ⟨r, hr, rfl⟩

/-- **Upper Semicontinuity of Density**: for a rectifiable `k`-varifold with bounded
generalized mean curvature, the density function `x ↦ Θᵏ(μ_V, x)` is upper semicontinuous
on `ℝⁿ`. -/
theorem upperSemicontinuous_density {n k : ℕ} {V : RectifiableVarifold n k}
    {H : Euc n → Euc n} {Λ : ℝ} (hH : HasBoundedMeanCurvature V H Λ) :
    UpperSemicontinuous (density V.weight k) := by
  intro x b hb
  have htend := (tendsto_massRatio_density hH x).1
  have hexp : Tendsto (fun r => Real.exp (Λ * r)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h : ContinuousAt (fun r => Real.exp (Λ * r)) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun r => Real.exp (Λ * r) * massRatio V.weight k x r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (density V.weight k x)) := by
    simpa using hexp.mul htend
  have hr_ev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < r ∧ Real.exp (Λ * r) * massRatio V.weight k x r < b :=
    Filter.Eventually.and self_mem_nhdsWithin (hprod.eventually (gt_mem_nhds hb))
  obtain ⟨r, hr0, hr⟩ := hr_ev.exists
  set M := Real.exp (Λ * r) * massRatio V.weight k x r
  have hg_cont : ContinuousAt (fun δ => (r / (r - δ)) ^ k * M) 0 := by
    refine ContinuousAt.mul (ContinuousAt.pow ?_ k) continuousAt_const
    exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by linarith)
  have hr' : (r / (r - 0)) ^ k * M < b := by
    simpa [div_self hr0.ne'] using hr
  have hδ_ev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < δ ∧ δ < r ∧ (r / (r - δ)) ^ k * M < b :=
    Filter.Eventually.and self_mem_nhdsWithin
      ((Filter.Eventually.and (gt_mem_nhds hr0)
        (hg_cont.eventually (gt_mem_nhds hr'))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ, hδ0, hδr, hδb⟩ := hδ_ev.exists
  have hrd : 0 < r - δ := sub_pos.mpr hδr
  refine Filter.mem_of_superset (Metric.ball_mem_nhds x hδ0) fun y hy => ?_
  have hdy := (tendsto_massRatio_density hH y).2.2 (r - δ) hrd
  have hsub : Metric.ball y (r - δ) ⊆ Metric.ball x r := by
    intro z hz
    simp only [Metric.mem_ball] at hz hy ⊢
    linarith [dist_triangle z y x]
  have hfin : V.weight (Metric.ball x r) ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall x r).measure_lt_top).ne
  have hmeas : (V.weight (Metric.ball y (r - δ))).toReal ≤ (V.weight (Metric.ball x r)).toReal :=
    ENNReal.toReal_mono hfin (measure_mono hsub)
  have hexp_le : Real.exp (Λ * (r - δ)) ≤ Real.exp (Λ * r) :=
    Real.exp_le_exp.mpr (by nlinarith [hH.1])
  have hpow : (r - δ)⁻¹ ^ k = (r / (r - δ)) ^ k * r⁻¹ ^ k := by
    rw [← mul_pow]
    congr 1
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hr0.ne', one_div]
  have hle : Real.exp (Λ * (r - δ)) * massRatio V.weight k y (r - δ) ≤ (r / (r - δ)) ^ k * M := by
    have hM : (r / (r - δ)) ^ k * M =
        Real.exp (Λ * r) * ((r - δ)⁻¹ ^ k * (V.weight (Metric.ball x r)).toReal) := by
      simp only [M, massRatio, hpow]
      ring
    rw [hM, massRatio]
    have h1 : 0 ≤ (r - δ)⁻¹ ^ k := by positivity
    have h2 : 0 ≤ (V.weight (Metric.ball y (r - δ))).toReal := ENNReal.toReal_nonneg
    gcongr
  exact lt_of_le_of_lt (hdy.trans hle) hδb

/-! ### 6. Rescaling, Tangent Cone Functionals, and Ball Mass Bounds -/

/-- The `k`-dimensional rescaled weight measure `s⁻ᵏ (η_{x₀, s})_# μ` where
`η_{x₀, s}(y) = s⁻¹ • (y - x₀)`. -/
@[expose]
noncomputable def rescaleMeasure {n : ℕ} (k : ℕ) (μ : Measure (Euc n))
    (x₀ : Euc n) (s : ℝ) : Measure (Euc n) :=
  ENNReal.ofReal (s⁻¹ ^ k) • μ.map (fun y => s⁻¹ • (y - x₀))

/-- Definitional unfolding of `rescaleMeasure`. -/
theorem rescaleMeasure_def {n : ℕ} (k : ℕ) (μ : Measure (Euc n))
    (x₀ : Euc n) (s : ℝ) :
    rescaleMeasure k μ x₀ s =
      ENNReal.ofReal (s⁻¹ ^ k) • μ.map (fun y => s⁻¹ • (y - x₀)) := rfl

/-- Continuous compactly supported test functions on `ℝⁿ`. -/
abbrev CompactTestFun (n : ℕ) := { f : Euc n → ℝ // Continuous f ∧ HasCompactSupport f }

/-- Evaluation of the rescaled measure `μ_{x₀, s}` on a compactly supported continuous
test function `f`. -/
@[expose]
noncomputable def evalRescaled {n k : ℕ} (V : RectifiableVarifold n k)
    (x₀ : Euc n) (s : ℝ) (f : CompactTestFun n) : ℝ :=
  ∫ y, f.1 y ∂(rescaleMeasure k V.weight x₀ s)

/-- Definitional unfolding of `evalRescaled`. -/
theorem evalRescaled_def {n k : ℕ} (V : RectifiableVarifold n k)
    (x₀ : Euc n) (s : ℝ) (f : CompactTestFun n) :
    evalRescaled V x₀ s f = ∫ y, f.1 y ∂(rescaleMeasure k V.weight x₀ s) := rfl

/-- A functional `T : C_c(ℝⁿ) → ℝ` is a tangent cone functional of `V` at `x₀` if it is a
weak-* cluster point of the rescaled measures `μ_{x₀, s}` as `s → 0⁺`. -/
@[expose]
def IsTangentConeFunctional {n k : ℕ} (V : RectifiableVarifold n k)
    (x₀ : Euc n) (T : CompactTestFun n → ℝ) : Prop :=
  ClusterPt T (Filter.map (evalRescaled V x₀) (nhdsWithin 0 (Set.Ioi 0)))

/-- Auxiliary helper declaration. -/
lemma rescaleMeasure_ball {n k : ℕ} (V : RectifiableVarifold n k)
    (x₀ : Euc n) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    (rescaleMeasure k V.weight x₀ s (Metric.ball 0 R)).toReal =
      R ^ k * massRatio V.weight k x₀ (s * R) := by
  have hf : Measurable (fun y : Euc n => s⁻¹ • (y - x₀)) :=
    ((continuous_sub_right x₀).const_smul s⁻¹).measurable
  have hpre :
      (fun y : Euc n => s⁻¹ • (y - x₀)) ⁻¹' Metric.ball 0 R = Metric.ball x₀ (s * R) := by
    ext y
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    exact inv_mul_lt_iff₀ hs
  simp only [rescaleMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply hf measurableSet_ball, hpre, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ s⁻¹ ^ k), massRatio]
  rw [← mul_assoc, mul_inv, mul_pow, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hR.ne',
    one_pow, mul_one]

/-- Auxiliary helper declaration. -/
lemma rescaleMeasure_ball_le {n k : ℕ} {V : RectifiableVarifold n k}
    {H : Euc n → Euc n} {Λ : ℝ} (hH : HasBoundedMeanCurvature V H Λ)
    (x₀ : Euc n) {s R : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hR : 0 < R) :
    (rescaleMeasure k V.weight x₀ s (Metric.ball 0 R)).toReal ≤
      Real.exp (Λ * R) * (V.weight (Metric.ball x₀ R)).toReal := by
  rw [rescaleMeasure_ball V x₀ hs0 hR]
  have hsR : 0 < s * R := mul_pos hs0 hR
  have hle : s * R ≤ R := by nlinarith
  have hmono := allard_monotonicity_formula hH x₀ hsR hR hle
  have hexp : 1 ≤ Real.exp (Λ * (s * R)) :=
    Real.one_le_exp (mul_nonneg hH.1 hsR.le)
  have hmr : 0 ≤ massRatio V.weight k x₀ (s * R) := by
    unfold massRatio
    positivity
  have hstep : massRatio V.weight k x₀ (s * R) ≤ Real.exp (Λ * R) * massRatio V.weight k x₀ R :=
    le_trans (le_mul_of_one_le_left hmr hexp) hmono
  calc
    R ^ k * massRatio V.weight k x₀ (s * R)
        ≤ R ^ k * (Real.exp (Λ * R) * massRatio V.weight k x₀ R) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg hR.le k)
    _ = Real.exp (Λ * R) * (V.weight (Metric.ball x₀ R)).toReal := by
          unfold massRatio
          rw [mul_left_comm (R ^ k), ← mul_assoc (R ^ k), ← mul_pow,
            mul_inv_cancel₀ hR.ne', one_pow, one_mul]

end PaperLib.Geometry.MinimalSurface.Allard.VarifoldMonotonicity
