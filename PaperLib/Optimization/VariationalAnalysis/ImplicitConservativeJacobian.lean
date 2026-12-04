/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ConservativeJacobian
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Partial Conservative Jacobians and Implicit Fixed-Point Sensitivity

Partial conservative Jacobians on $L^2$ product spaces, conservative-Jacobian implicit
differentiation for fixed-point equations $z(\theta) = \Phi(\theta, z(\theta))$, and non-vacuity
and sharpness witnesses, proved unconditionally under standard Lean axioms:

1. **Partial conservative Jacobians**: factor inclusions `inlL2` and `inrL2`, partial projections
   `partialLeftConservativeJacobian` and `partialRightConservativeJacobian`, additive chain-rule
   splitting (`clm_withLp_eq_add_partial`), and slice conservative Jacobians (`partialLeft`,
   `partialRight`).
2. **Implicit fixed-point sensitivity**: `fixedPointImplicitJacobian`, pointwise Fréchet identity
   `hasFDerivAt_fixedPoint_implicit`, almost-everywhere chain-rule identity
   `ae_fixedPoint_implicit_chainRule`, and the conservative-Jacobian implicit fixed-point theorem
   (`isConservativeJacobian_fixedPoint_implicit`, `isPathDifferentiable_fixedPoint_implicit`).
3. **Non-vacuity and sharpness witnesses**: Euclidean norm, coordinate maximum, a 1D parametric
   quadratic program fixed-point solution $z(\theta) = \max(0, -\theta)$, and `[Nontrivial]`
   negative witnesses for discontinuous step indicators and continuous non-Lipschitz functions.

## Main definitions

- `VariationalAnalysis.inlL2`, `VariationalAnalysis.inrL2`: canonical factor inclusions into
  `WithLp 2 (E₁ × E₂)`.
- `VariationalAnalysis.partialLeftConservativeJacobian`,
  `VariationalAnalysis.partialRightConservativeJacobian`: left and right partial projections of a
  set-valued Jacobian on `WithLp 2 (E₁ × E₂)`.
- `VariationalAnalysis.fixedPointImplicitJacobian`: implicit fixed-point conservative Jacobian
  candidate `{(id - M_z)⁻¹ ∘ M_θ | M ∈ JΦ (θ, z θ)}`.

## Main results

- `VariationalAnalysis.clm_withLp_eq_add_partial`,
  `VariationalAnalysis.IsConservativeJacobian.partialLeft`,
  `VariationalAnalysis.IsConservativeJacobian.partialRight`: additive block splitting and slice
  conservative Jacobians.
- `VariationalAnalysis.hasFDerivAt_fixedPoint_implicit`,
  `VariationalAnalysis.ae_fixedPoint_implicit_chainRule`,
  `VariationalAnalysis.isConservativeJacobian_fixedPoint_implicit`,
  `VariationalAnalysis.isPathDifferentiable_fixedPoint_implicit`: pointwise, almost-everywhere,
  and full conservative-Jacobian implicit fixed-point differentiation theorems.
- `VariationalAnalysis.isPathDifferentiable_norm`,
  `VariationalAnalysis.isPathDifferentiable_norm_euclidean_two`,
  `VariationalAnalysis.isPathDifferentiable_max_coord_euclidean_two`,
  `VariationalAnalysis.parametricQP_fixedPoint_isConservativeJacobian`,
  `VariationalAnalysis.parametricQP_solution_isPathDifferentiable`,
  `VariationalAnalysis.not_isPathDifferentiable_step_indicator`,
  `VariationalAnalysis.not_isPathDifferentiable_sqrt_norm`,
  `VariationalAnalysis.exists_isPathDifferentiable_and_not`: non-vacuity and sharpness witnesses.

## References

- J. Bolte and E. Pauwels, *Conservative set valued fields, automatic differentiation, stochastic
  gradient methods and deep learning*, Mathematical Programming **188** (2021), 19–51.
- R. Zuliani, E. Bolognani, and F. Dörfler, *Implicit differentiation of nonsmooth fixed-point
  equations via conservative Jacobians* (2023).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

private lemma exists_lipschitzOnWith_of_locallyLipschitz_map' {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] {φ : E → F} (hφ : LocallyLipschitz φ)
    {K : Set E} (hK : IsCompact K) : ∃ L : ℝ≥0, LipschitzOnWith L φ K := by
  classical
  rcases eq_empty_or_nonempty K with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, by simp⟩
  have hcont : ContinuousOn (fun x : E ↦ dist (φ x) (φ y₀)) K :=
    (hφ.continuous.dist continuous_const).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.mp hK).exists_bound_of_continuousOn
    (f := fun p : K ↦ dist (φ p) (φ y₀))
    (continuousOn_iff_continuous_domRestrict.mp hcont).continuousOn
  have hdiam : ∀ x ∈ K, ∀ y ∈ K, dist (φ x) (φ y) ≤ 2 * Max.max 0 C := fun x hx y hy ↦ by
    have h1 : dist (φ x) (φ y₀) ≤ Max.max 0 C :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC ⟨x, hx⟩ trivial).trans (le_max_right _ _))
    have h2 : dist (φ y) (φ y₀) ≤ Max.max 0 C :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC ⟨y, hy⟩ trivial).trans (le_max_right _ _))
    linarith [dist_triangle_right (φ x) (φ y) (φ y₀)]
  have hloc : ∀ x : E, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L φ (Metric.ball x r) := by
    intro x
    obtain ⟨L, U, hU, hL⟩ := hφ x
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨r, hr, L, hL.mono hball⟩
  choose r hr_pos L hL using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : E ↦ Metric.ball x (r x / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hr_pos x))⟩)
  by_cases hte : t.Nonempty
  · set δ : ℝ := (t.inf' hte r) / 2
    have hδ : 0 < δ := half_pos ((Finset.lt_inf'_iff hte).mpr fun x _ ↦ hr_pos x)
    set L₀ : ℝ := Max.max (t.sup' hte fun x ↦ (L x : ℝ)) (2 * Max.max 0 C / δ)
    have hL₀ : 0 ≤ L₀ := le_trans (by positivity) (le_max_right _ _)
    refine ⟨⟨L₀, hL₀⟩, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
    by_cases hxy : dist x y < δ
    · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (ht hx)
      have hrz : δ ≤ r z / 2 := div_le_div_of_nonneg_right (Finset.inf'_le r hz) zero_le_two
      have hxz' : x ∈ Metric.ball z (r z) := by
        rw [Metric.mem_ball] at hxz ⊢; linarith [hr_pos z]
      have hyz' : y ∈ Metric.ball z (r z) := by
        rw [Metric.mem_ball] at hxz ⊢; linarith [dist_triangle y x z, dist_comm x y]
      exact ((lipschitzOnWith_iff_dist_le_mul.mp (hL z)) x hxz' y hyz').trans
        (mul_le_mul_of_nonneg_right
          ((Finset.le_sup' (fun w ↦ (L w : ℝ)) hz).trans (le_max_left _ _)) dist_nonneg)
    · push Not at hxy
      calc dist (φ x) (φ y) ≤ 2 * Max.max 0 C := hdiam x hx y hy
        _ = (2 * Max.max 0 C / δ) * δ := by field_simp [hδ.ne']
        _ ≤ L₀ * dist x y := mul_le_mul (le_max_right _ _) hxy hδ.le hL₀
  · rw [Finset.not_nonempty_iff_eq_empty] at hte
    exact ⟨0, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx ↦ by have := ht hx; simp [hte] at this⟩

/-! ### Partial Conservative Jacobians -/

section PartialConservativeJacobians

section FactorInclusions

/-- Canonical continuous linear inclusion of the first factor `E₁` into `WithLp 2 (E₁ × E₂)`. -/
@[expose] noncomputable def inlL2 (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E₁ E₂)

/-- Canonical continuous linear inclusion of the second factor `E₂` into `WithLp 2 (E₁ × E₂)`. -/
@[expose] noncomputable def inrL2 (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ E₁ E₂)

end FactorInclusions

section PartialDefs

variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Definitional unfolding of `VariationalAnalysis.inlL2`. -/
theorem inlL2_def :
    inlL2 E₁ E₂ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ E₁ E₂) :=
  rfl

/-- Evaluation of `VariationalAnalysis.inlL2` at `x : E₁`. -/
@[simp, grind =]
theorem inlL2_apply (x : E₁) : inlL2 E₁ E₂ x = WithLp.toLp 2 (x, 0) :=
  rfl

/-- Definitional unfolding of `VariationalAnalysis.inrL2`. -/
theorem inrL2_def :
    inrL2 E₁ E₂ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ E₁ E₂) :=
  rfl

/-- Evaluation of `VariationalAnalysis.inrL2` at `y : E₂`. -/
@[simp, grind =]
theorem inrL2_apply (y : E₂) : inrL2 E₁ E₂ y = WithLp.toLp 2 (0, y) :=
  rfl

/-- Additive decomposition of `WithLp.toLp 2 (u, v)` via `inlL2` and `inrL2`. -/
theorem inlL2_add_inrL2 (u : E₁) (v : E₂) :
    inlL2 E₁ E₂ u + inrL2 E₁ E₂ v = WithLp.toLp 2 (u, v) := by
  apply WithLp.ofLp_injective
  ext <;> simp

/-- Left partial projection `{M.comp (inlL2 E₁ E₂) | M ∈ J (WithLp.toLp 2 (x, y))}` of a set-valued
Jacobian `J` on `WithLp 2 (E₁ × E₂)`. -/
@[expose] noncomputable def partialLeftConservativeJacobian
    (J : WithLp 2 (E₁ × E₂) → Set (WithLp 2 (E₁ × E₂) →L[ℝ] F)) (x : E₁) (y : E₂) :
    Set (E₁ →L[ℝ] F) :=
  (fun M ↦ M.comp (inlL2 E₁ E₂)) '' J (WithLp.toLp 2 (x, y))

/-- Definitional unfolding of `VariationalAnalysis.partialLeftConservativeJacobian`. -/
theorem partialLeftConservativeJacobian_def
    (J : WithLp 2 (E₁ × E₂) → Set (WithLp 2 (E₁ × E₂) →L[ℝ] F)) (x : E₁) (y : E₂) :
    partialLeftConservativeJacobian J x y =
      (fun M ↦ M.comp (inlL2 E₁ E₂)) '' J (WithLp.toLp 2 (x, y)) :=
  rfl

/-- Membership characterization for `VariationalAnalysis.partialLeftConservativeJacobian`. -/
@[simp, grind =]
theorem mem_partialLeftConservativeJacobian_iff
    {J : WithLp 2 (E₁ × E₂) → Set (WithLp 2 (E₁ × E₂) →L[ℝ] F)} {x : E₁} {y : E₂}
    {A : E₁ →L[ℝ] F} :
    A ∈ partialLeftConservativeJacobian J x y ↔
      ∃ M ∈ J (WithLp.toLp 2 (x, y)), M.comp (inlL2 E₁ E₂) = A :=
  Iff.rfl

/-- Right partial projection `{M.comp (inrL2 E₁ E₂) | M ∈ J (WithLp.toLp 2 (x, y))}` of a set-valued
Jacobian `J` on `WithLp 2 (E₁ × E₂)`. -/
@[expose] noncomputable def partialRightConservativeJacobian
    (J : WithLp 2 (E₁ × E₂) → Set (WithLp 2 (E₁ × E₂) →L[ℝ] F)) (x : E₁) (y : E₂) :
    Set (E₂ →L[ℝ] F) :=
  (fun M ↦ M.comp (inrL2 E₁ E₂)) '' J (WithLp.toLp 2 (x, y))

/-- Definitional unfolding of `VariationalAnalysis.partialRightConservativeJacobian`. -/
theorem partialRightConservativeJacobian_def
    (J : WithLp 2 (E₁ × E₂) → Set (WithLp 2 (E₁ × E₂) →L[ℝ] F)) (x : E₁) (y : E₂) :
    partialRightConservativeJacobian J x y =
      (fun M ↦ M.comp (inrL2 E₁ E₂)) '' J (WithLp.toLp 2 (x, y)) :=
  rfl

/-- Membership characterization for `VariationalAnalysis.partialRightConservativeJacobian`. -/
@[simp, grind =]
theorem mem_partialRightConservativeJacobian_iff
    {J : WithLp 2 (E₁ × E₂) → Set (WithLp 2 (E₁ × E₂) →L[ℝ] F)} {x : E₁} {y : E₂}
    {B : E₂ →L[ℝ] F} :
    B ∈ partialRightConservativeJacobian J x y ↔
      ∃ M ∈ J (WithLp.toLp 2 (x, y)), M.comp (inrL2 E₁ E₂) = B :=
  Iff.rfl

/-- Additive block decomposition `M (WithLp.toLp 2 (u, v)) = (M.comp (inlL2 E₁ E₂)) u +
(M.comp (inrL2 E₁ E₂)) v` for continuous linear maps on `WithLp 2 (E₁ × E₂)`. -/
theorem clm_withLp_eq_add_partial (M : WithLp 2 (E₁ × E₂) →L[ℝ] F) (u : E₁) (v : E₂) :
    M (WithLp.toLp 2 (u, v)) = (M.comp (inlL2 E₁ E₂)) u + (M.comp (inrL2 E₁ E₂)) v := by
  rw [← inlL2_add_inrL2, map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

end PartialDefs

section FiniteDimPartial

private lemma isConservativeJacobian_comp_const_add_clm
    {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : G → F} {J : G → Set (G →L[ℝ] F)} (hg : IsConservativeJacobian g J)
    (c : G) (L : E →L[ℝ] G) :
    IsConservativeJacobian (fun x ↦ g (c + L x))
      (fun x ↦ (fun M ↦ M.comp L) '' J (c + L x)) := by
  let φ : E → G := fun x ↦ c + L x
  have hφ_cj : IsConservativeJacobian φ (fun _ ↦ {L}) := by
    have h1 : ContDiff ℝ 1 φ := ContDiff.add (contDiff_const (c := c)) L.contDiff
    have hfderiv : ∀ x : E, fderiv ℝ φ x = L := fun _ ↦
      (L.hasFDerivAt.const_add c).fderiv
    have h2 := h1.isConservativeJacobian_singleton
    rwa [funext hfderiv] at h2
  have hcomp := hg.comp hφ_cj
  refine hcomp.mono (fun x ↦ ?_) ?_ (fun x Z hZ ↦ ?_)
  · obtain ⟨M, hM⟩ := hg.nonempty (c + L x)
    exact ⟨M.comp L, M, hM, rfl⟩
  · have hclosed_set : {p : E × (E →L[ℝ] F) | p.2 ∈ (fun M ↦ M.comp L) '' J (c + L p.1)} =
        {p : E × (E →L[ℝ] F) | p.2 ∈ {B.comp A | (A ∈ ({L} : Set (E →L[ℝ] G)))
          (B ∈ J (φ p.1))}} := by
      ext ⟨x, Z⟩
      simp [φ]
    rw [hclosed_set]
    exact hcomp.isClosed_graph
  · obtain ⟨M, hM, rfl⟩ := hZ
    exact ⟨L, rfl, M, hM, rfl⟩

variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Left slice conservative Jacobian: if `J` is a conservative Jacobian for
`g : WithLp 2 (E₁ × E₂) → F`, then `x ↦ partialLeftConservativeJacobian J x y` is a conservative
Jacobian for `x ↦ g (WithLp.toLp 2 (x, y))`. -/
theorem IsConservativeJacobian.partialLeft
    {g : WithLp 2 (E₁ × E₂) → F} {J : WithLp 2 (E₁ × E₂) → Set (WithLp 2 (E₁ × E₂) →L[ℝ] F)}
    (hg : IsConservativeJacobian g J) (y : E₂) :
    IsConservativeJacobian (fun x ↦ g (WithLp.toLp 2 (x, y)))
      (fun x ↦ partialLeftConservativeJacobian J x y) := by
  have hpt : ∀ x : E₁, WithLp.toLp 2 ((0 : E₁), y) + inlL2 E₁ E₂ x = WithLp.toLp 2 (x, y) := by
    intro x
    apply WithLp.ofLp_injective
    ext <;> simp
  simpa only [hpt, partialLeftConservativeJacobian] using
    isConservativeJacobian_comp_const_add_clm hg (WithLp.toLp 2 ((0 : E₁), y)) (inlL2 E₁ E₂)

/-- Right slice conservative Jacobian: if `J` is a conservative Jacobian for
`g : WithLp 2 (E₁ × E₂) → F`, then `y ↦ partialRightConservativeJacobian J x y` is a conservative
Jacobian for `y ↦ g (WithLp.toLp 2 (x, y))`. -/
theorem IsConservativeJacobian.partialRight
    {g : WithLp 2 (E₁ × E₂) → F} {J : WithLp 2 (E₁ × E₂) → Set (WithLp 2 (E₁ × E₂) →L[ℝ] F)}
    (hg : IsConservativeJacobian g J) (x : E₁) :
    IsConservativeJacobian (fun y ↦ g (WithLp.toLp 2 (x, y)))
      (fun y ↦ partialRightConservativeJacobian J x y) := by
  have hpt : ∀ y : E₂, WithLp.toLp 2 (x, (0 : E₂)) + inrL2 E₁ E₂ y = WithLp.toLp 2 (x, y) := by
    intro y
    apply WithLp.ofLp_injective
    ext <;> simp
  simpa only [hpt, partialRightConservativeJacobian] using
    isConservativeJacobian_comp_const_add_clm hg (WithLp.toLp 2 (x, (0 : E₂))) (inrL2 E₁ E₂)

end FiniteDimPartial

end PartialConservativeJacobians

/-! ### Implicit Conservative-Jacobian Sensitivity for Fixed-Point Maps -/

section FixedPointSensitivity

section GeneralFixedPoint

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Implicit fixed-point conservative Jacobian candidate
`{(id - M.comp (inrL2 E F)).inverse.comp (M.comp (inlL2 E F)) | M ∈ JΦ (WithLp.toLp 2 (θ, z θ))}`
for a fixed-point solution `z θ = Φ (WithLp.toLp 2 (θ, z θ))` (Zuliani et al. 2023). -/
@[expose] noncomputable def fixedPointImplicitJacobian
    (JΦ : WithLp 2 (E × F) → Set (WithLp 2 (E × F) →L[ℝ] F)) (z : E → F) (θ : E) :
    Set (E →L[ℝ] F) :=
  {(ContinuousLinearMap.id ℝ F - M.comp (inrL2 E F)).inverse.comp (M.comp (inlL2 E F)) |
    M ∈ JΦ (WithLp.toLp 2 (θ, z θ))}

/-- Definitional unfolding of `VariationalAnalysis.fixedPointImplicitJacobian`. -/
theorem fixedPointImplicitJacobian_def
    (JΦ : WithLp 2 (E × F) → Set (WithLp 2 (E × F) →L[ℝ] F)) (z : E → F) (θ : E) :
    fixedPointImplicitJacobian JΦ z θ =
      {(ContinuousLinearMap.id ℝ F - M.comp (inrL2 E F)).inverse.comp (M.comp (inlL2 E F)) |
        M ∈ JΦ (WithLp.toLp 2 (θ, z θ))} :=
  rfl

/-- Membership characterization for `VariationalAnalysis.fixedPointImplicitJacobian`. -/
@[simp, grind =]
theorem mem_fixedPointImplicitJacobian_iff
    {JΦ : WithLp 2 (E × F) → Set (WithLp 2 (E × F) →L[ℝ] F)} {z : E → F} {θ : E}
    {Z : E →L[ℝ] F} :
    Z ∈ fixedPointImplicitJacobian JΦ z θ ↔
      ∃ M ∈ JΦ (WithLp.toLp 2 (θ, z θ)),
        (ContinuousLinearMap.id ℝ F - M.comp (inrL2 E F)).inverse.comp (M.comp (inlL2 E F)) = Z :=
  Iff.rfl

/-- Pointwise Fréchet fixed-point differentiation identity: if `z θ' = Φ (WithLp.toLp 2 (θ', z θ'))`
and `Φ`, `z` are Fréchet differentiable at `(θ, z θ)` and `θ` with derivatives `M` and `Z`, then
`(id - M_z).comp Z = M_θ`. -/
theorem hasFDerivAt_fixedPoint_implicit
    {Φ : WithLp 2 (E × F) → F} {z : E → F} {θ : E}
    {M : WithLp 2 (E × F) →L[ℝ] F} {Z : E →L[ℝ] F}
    (hz_eq : ∀ θ', z θ' = Φ (WithLp.toLp 2 (θ', z θ')))
    (hΦ : HasFDerivAt Φ M (WithLp.toLp 2 (θ, z θ)))
    (hz : HasFDerivAt z Z θ) :
    (ContinuousLinearMap.id ℝ F - M.comp (inrL2 E F)).comp Z = M.comp (inlL2 E F) := by
  let emb : E → WithLp 2 (E × F) := fun θ' ↦ WithLp.toLp 2 (θ', z θ')
  have hemb_eq : emb = fun θ' ↦ inlL2 E F θ' + inrL2 E F (z θ') := by
    ext θ'
    exact (inlL2_add_inrL2 θ' (z θ')).symm
  have hemb : HasFDerivAt emb
      (inlL2 E F + (inrL2 E F).comp Z) θ := by
    rw [hemb_eq]
    exact (inlL2 E F).hasFDerivAt.add ((inrL2 E F).hasFDerivAt.comp θ hz)
  have hcomp : HasFDerivAt (Φ ∘ emb) (M.comp (inlL2 E F + (inrL2 E F).comp Z)) θ :=
    hΦ.comp θ hemb
  have hcomp_eq : Φ ∘ emb = z := funext fun θ' ↦ (hz_eq θ').symm
  rw [hcomp_eq] at hcomp
  have hunique : M.comp (inlL2 E F + (inrL2 E F).comp Z) = Z := hcomp.unique hz
  ext v
  have hv := DFunLike.congr_fun hunique v
  simp only [add_apply, ContinuousLinearMap.comp_apply, map_add] at hv
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply]
  nth_rw 1 [← hv]
  abel

private lemma ae_fixedPoint_density_eq [CompleteSpace E] [CompleteSpace F]
    {Φ : WithLp 2 (E × F) → F} {JΦ : WithLp 2 (E × F) → Set (WithLp 2 (E × F) →L[ℝ] F)}
    {z : E → F} (hΦ : IsConservativeJacobian Φ JΦ)
    (hz_eq : ∀ θ : E, z θ = Φ (WithLp.toLp 2 (θ, z θ)))
    {T : ℝ} (hT : 0 < T) {γ v : ℝ → E} {w : ℝ → F}
    (hv : IntervalIntegrable v volume 0 T)
    (hMv : ∃ Mv : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ Mv)
    (hrep : ∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s)
    (hw_int : IntervalIntegrable w volume 0 T)
    (hw_rep : ∀ t ∈ Set.Icc 0 T, z (γ t) = z (γ 0) + ∫ s in (0 : ℝ)..t, w s)
    (hw_bdd : ∃ Mw : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖w t‖ ≤ Mw) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ M ∈ JΦ (WithLp.toLp 2 (γ t, z (γ t))),
        w t = (M.comp (inlL2 E F)) (v t) + (M.comp (inrL2 E F)) (w t) := by
  let Γ : ℝ → WithLp 2 (E × F) := fun t ↦ WithLp.toLp 2 (γ t, z (γ t))
  let V : ℝ → WithLp 2 (E × F) := fun t ↦ WithLp.toLp 2 (v t, w t)
  have hV_eq : V = fun t ↦ inlL2 E F (v t) + inrL2 E F (w t) := by
    ext t
    exact (inlL2_add_inrL2 (v t) (w t)).symm
  have hv_l2 : IntervalIntegrable (fun t ↦ inlL2 E F (v t)) volume 0 T :=
    ⟨ContinuousLinearMap.integrable_comp (inlL2 E F) hv.1,
      ContinuousLinearMap.integrable_comp (inlL2 E F) hv.2⟩
  have hw_l2 : IntervalIntegrable (fun t ↦ inrL2 E F (w t)) volume 0 T :=
    ⟨ContinuousLinearMap.integrable_comp (inrL2 E F) hw_int.1,
      ContinuousLinearMap.integrable_comp (inrL2 E F) hw_int.2⟩
  have hV_int : IntervalIntegrable V volume 0 T := by
    rw [hV_eq]
    exact hv_l2.add hw_l2
  have hV_bdd : ∃ MV : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖V t‖ ≤ MV := by
    obtain ⟨Mv, hMv⟩ := hMv
    obtain ⟨Mw, hMw⟩ := hw_bdd
    refine ⟨‖inlL2 E F‖ * max 0 Mv + ‖inrL2 E F‖ * max 0 Mw, ?_⟩
    filter_upwards [hMv, hMw] with t hvt hwt
    have hvt' : ‖v t‖ ≤ max 0 Mv := hvt.trans (le_max_right 0 Mv)
    have hwt' : ‖w t‖ ≤ max 0 Mw := hwt.trans (le_max_right 0 Mw)
    calc ‖V t‖ = ‖inlL2 E F (v t) + inrL2 E F (w t)‖ := by rw [inlL2_add_inrL2]
      _ ≤ ‖inlL2 E F (v t)‖ + ‖inrL2 E F (w t)‖ := norm_add_le _ _
      _ ≤ ‖inlL2 E F‖ * max 0 Mv + ‖inrL2 E F‖ * max 0 Mw :=
          add_le_add ((inlL2 E F).le_opNorm (v t) |>.trans
            (mul_le_mul_of_nonneg_left hvt' (norm_nonneg _)))
            ((inrL2 E F).le_opNorm (w t) |>.trans
              (mul_le_mul_of_nonneg_left hwt' (norm_nonneg _)))
  have hΓ_rep : ∀ t ∈ Set.Icc 0 T, Γ t = Γ 0 + ∫ s in (0 : ℝ)..t, V s := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
    have hv_sub : IntegrableOn v (Set.Ioc 0 t) volume :=
      hv.1.mono_set (Set.Ioc_subset_Ioc_right ht.2)
    have hw_sub : IntegrableOn w (Set.Ioc 0 t) volume :=
      hw_int.1.mono_set (Set.Ioc_subset_Ioc_right ht.2)
    have hV_app : ∀ s, V s = inlL2 E F (v s) + inrL2 E F (w s) := fun s ↦ congr_fun hV_eq s
    have hint_eq : ∫ s in (0 : ℝ)..t, V s =
        WithLp.toLp 2 (∫ s in (0 : ℝ)..t, v s, ∫ s in (0 : ℝ)..t, w s) := by
      simp_rw [hV_app]
      rw [intervalIntegral.integral_add (hv_l2.mono_set hsub) (hw_l2.mono_set hsub)]
      simp_rw [intervalIntegral.integral_of_le ht.1]
      rw [(inlL2 E F).integral_comp_comm hv_sub,
        (inrL2 E F).integral_comp_comm hw_sub]
      apply WithLp.ofLp_injective
      ext <;> simp
    rw [hint_eq]
    apply WithLp.ofLp_injective
    ext
    · simp [Γ, hrep t ht]
    · simp [Γ, hw_rep t ht]
  obtain ⟨wΦ, hwΦ_int, hwΦ_rep, hwΦ_ae⟩ := hΦ.2.2.2 T hT Γ V hV_int hV_bdd hΓ_rep
  have hwΦ_rep' : ∀ t ∈ Set.Icc 0 T, z (γ t) = z (γ 0) + ∫ s in (0 : ℝ)..t, wΦ s := by
    intro t ht
    have h1 := hwΦ_rep t ht
    dsimp only [Γ] at h1
    rwa [← hz_eq (γ t), ← hz_eq (γ 0)] at h1
  filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hw_int hw_rep,
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hwΦ_int hwΦ_rep',
    hwΦ_ae] with t hdw hdwΦ ht_Φ M hM
  have hw_eq : wΦ t = w t := hdwΦ.unique hdw
  have hΦ_val := ht_Φ M hM
  rw [hw_eq, clm_withLp_eq_add_partial M (v t) (w t)] at hΦ_val
  exact hΦ_val

/-- Almost-everywhere chain-rule identity along Lipschitz absolutely continuous curves for
conservative Jacobians `JΦ` and `Jz` of a fixed-point relation
`z θ = Φ (WithLp.toLp 2 (θ, z θ))`. -/
theorem ae_fixedPoint_implicit_chainRule [CompleteSpace E] [CompleteSpace F]
    {Φ : WithLp 2 (E × F) → F} {JΦ : WithLp 2 (E × F) → Set (WithLp 2 (E × F) →L[ℝ] F)}
    {z : E → F} {Jz : E → Set (E →L[ℝ] F)}
    (hΦ : IsConservativeJacobian Φ JΦ) (hz : IsConservativeJacobian z Jz)
    (hz_eq : ∀ θ : E, z θ = Φ (WithLp.toLp 2 (θ, z θ)))
    {T : ℝ} (hT : 0 < T) {γ v : ℝ → E}
    (hv : IntervalIntegrable v volume 0 T)
    (hMv : ∃ Mv : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ Mv)
    (hrep : ∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, v s) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ M ∈ JΦ (WithLp.toLp 2 (γ t, z (γ t))), ∀ Z ∈ Jz (γ t),
        ((ContinuousLinearMap.id ℝ F - M.comp (inrL2 E F)).comp Z) (v t) =
          (M.comp (inlL2 E F)) (v t) := by
  obtain ⟨w, hw_int, hw_rep, hw_ae⟩ := hz.2.2.2 T hT γ v hv hMv hrep
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) :=
    ODE.IsAbsolutelyContinuousOn.continuousOn hT.le ⟨v, hv, hrep⟩
  obtain ⟨Mz, hMz_nonneg, hMz⟩ :=
    hz.exists_bound_on_isCompact (isCompact_Icc.image_of_continuousOn hγ_cont)
  have hw_bdd : ∃ Mw : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖w t‖ ≤ Mw := by
    obtain ⟨Mv, hMv_ae⟩ := hMv
    refine ⟨Mz * max 0 Mv, ?_⟩
    filter_upwards [hMv_ae, hw_ae, ae_restrict_mem measurableSet_Icc] with t hvt ht_z ht_mem
    obtain ⟨Z₀, hZ₀⟩ := hz.nonempty (γ t)
    have hZ₀_norm : ‖Z₀‖ ≤ Mz := hMz (γ t) ⟨t, ht_mem, rfl⟩ Z₀ hZ₀
    rw [ht_z Z₀ hZ₀]
    exact (Z₀.le_opNorm (v t)).trans
      (mul_le_mul hZ₀_norm (hvt.trans (le_max_right 0 Mv)) (norm_nonneg _) hMz_nonneg)
  have hdens := ae_fixedPoint_density_eq hΦ hz_eq hT hv hMv hrep hw_int hw_rep hw_bdd
  filter_upwards [hw_ae, hdens] with t ht_z ht_Φ M hM Z hZ
  have hΦ_val := ht_Φ M hM
  rw [ht_z Z hZ] at hΦ_val
  simp only [ContinuousLinearMap.comp_apply] at hΦ_val
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply]
  nth_rw 1 [hΦ_val]
  abel

end GeneralFixedPoint

section FiniteDimFixedPoint

private lemma exists_subseq_fixedPoint_invOp_tendsto
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : WithLp 2 (E × F) → F} {JΦ : WithLp 2 (E × F) → Set (WithLp 2 (E × F) →L[ℝ] F)}
    {z : E → F} (hΦ : IsConservativeJacobian Φ JΦ) (hz_lip : LocallyLipschitz z)
    (hunit : ∀ θ : E, ∀ M ∈ JΦ (WithLp.toLp 2 (θ, z θ)),
      IsUnit (ContinuousLinearMap.id ℝ F - M.comp (inrL2 E F)))
    {θs : ℕ → E} {θ₀ : E} (hθ_lim : Tendsto θs atTop (𝓝 θ₀))
    {M : ℕ → WithLp 2 (E × F) →L[ℝ] F}
    (hM : ∀ n, M n ∈ JΦ (WithLp.toLp 2 (θs n, z (θs n)))) :
    ∃ (N₀ : ℕ) (φ : ℕ → ℕ) (M₀ : WithLp 2 (E × F) →L[ℝ] F),
      StrictMono φ ∧ M₀ ∈ JΦ (WithLp.toLp 2 (θ₀, z θ₀)) ∧
        Tendsto (fun k ↦ (ContinuousLinearMap.id ℝ F -
            (M (φ k + N₀)).comp (inrL2 E F)).inverse.comp ((M (φ k + N₀)).comp (inlL2 E F)))
          atTop (𝓝 ((ContinuousLinearMap.id ℝ F - M₀.comp (inrL2 E F)).inverse.comp
            (M₀.comp (inlL2 E F)))) := by
  let invOp : (WithLp 2 (E × F) →L[ℝ] F) → (E →L[ℝ] F) := fun N ↦
    (ContinuousLinearMap.id ℝ F - N.comp (inrL2 E F)).inverse.comp (N.comp (inlL2 E F))
  have hinvOp_cont : ∀ M₀ ∈ JΦ (WithLp.toLp 2 (θ₀, z θ₀)), ContinuousAt invOp M₀ := by
    intro M₀ hM₀
    let subMap : (WithLp 2 (E × F) →L[ℝ] F) → (F →L[ℝ] F) := fun N ↦
      ContinuousLinearMap.id ℝ F - N.comp (inrL2 E F)
    have hsub_cont : Continuous subMap :=
      continuous_const.sub
        (((ContinuousLinearMap.compL ℝ F (WithLp 2 (E × F)) F).flip (inrL2 E F)).continuous)
    have hleft_cont : Continuous (fun N : WithLp 2 (E × F) →L[ℝ] F ↦ N.comp (inlL2 E F)) :=
      ((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × F)) F).flip (inlL2 E F)).continuous
    have hinv_raw : ContinuousAt (Ring.inverse : (F →L[ℝ] F) → (F →L[ℝ] F)) (subMap M₀) := by
      have hu := NormedRing.inverse_continuousAt (hunit θ₀ M₀ hM₀).unit
      rwa [(hunit θ₀ M₀ hM₀).unit_spec] at hu
    have hring_at : ContinuousAt (fun N ↦ Ring.inverse (subMap N)) M₀ :=
      hinv_raw.comp hsub_cont.continuousAt
    have hcongr : (fun N ↦ (subMap N).inverse) =ᶠ[𝓝 M₀] (fun N ↦ Ring.inverse (subMap N)) := by
      filter_upwards [hsub_cont.continuousAt (Units.isOpen.mem_nhds (hunit θ₀ M₀ hM₀))] with N hN
      let u := hN.unit
      have hu_eq : (↑u : F →L[ℝ] F) = subMap N := hN.unit_spec
      rw [← hu_eq, ContinuousLinearMap.inverse_eq u.mul_inv u.inv_mul, Ring.inverse_unit]
    have hinv_at : ContinuousAt (fun N ↦ (subMap N).inverse) M₀ :=
      hring_at.congr_of_eventuallyEq hcongr
    have hpair_at : ContinuousAt
        (fun N ↦ ((subMap N).inverse, N.comp (inlL2 E F))) M₀ :=
      hinv_at.prodMk hleft_cont.continuousAt
    exact ((ContinuousLinearMap.compL ℝ E F F).continuous₂.tendsto
      ((subMap M₀).inverse, M₀.comp (inlL2 E F))).comp hpair_at.tendsto
  have hΓ_lim : Tendsto (fun n ↦ WithLp.toLp 2 (θs n, z (θs n))) atTop
      (𝓝 (WithLp.toLp 2 (θ₀, z θ₀))) := by
    have hprod : Tendsto (fun n ↦ (θs n, z (θs n))) atTop (𝓝 (θ₀, z θ₀)) :=
      hθ_lim.prodMk_nhds (hz_lip.continuous.continuousAt.tendsto.comp hθ_lim)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous.tendsto _ |>.comp hprod
  obtain ⟨U, hU, B, hB⟩ := hΦ.locallyBounded (WithLp.toLp 2 (θ₀, z θ₀))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hΓ_lim.eventually hU)
  have hM_bdd : ∀ n, ‖M (n + N₀)‖ ≤ max 0 B := fun n ↦
    (hB _ (hN₀ (n + N₀) (Nat.le_add_left N₀ n)) _ (hM (n + N₀))).trans (le_max_right 0 B)
  obtain ⟨M₀, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : WithLp 2 (E × F) →L[ℝ] F) (max 0 B)).tendsto_subseq
      (fun n ↦ mem_closedBall_zero_iff.mpr (hM_bdd n))
  have hshift_tendsto : Tendsto (fun k ↦ φ k + N₀) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) N₀) hφ_mono.tendsto_atTop
  have hM₀_mem : M₀ ∈ JΦ (WithLp.toLp 2 (θ₀, z θ₀)) := by
    have hp_pair : Tendsto (fun k ↦ (WithLp.toLp 2 (θs (φ k + N₀), z (θs (φ k + N₀))),
        M (φ k + N₀))) atTop (𝓝 (WithLp.toLp 2 (θ₀, z θ₀), M₀)) :=
      (hΓ_lim.comp hshift_tendsto).prodMk_nhds hφ_lim
    exact hΦ.isClosed_graph.mem_of_tendsto hp_pair
      (Eventually.of_forall fun k ↦ hM (φ k + N₀))
  exact ⟨N₀, φ, M₀, hφ_mono, hM₀_mem, (hinvOp_cont M₀ hM₀_mem).tendsto.comp hφ_lim⟩

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Conservative-Jacobian implicit fixed-point theorem** (Bolte–Pauwels 2021; Zuliani et al.
2023): if `Φ : WithLp 2 (E × F) → F` admits a conservative Jacobian `JΦ`, `z : E → F` is locally
Lipschitz and satisfies `z θ = Φ (WithLp.toLp 2 (θ, z θ))` for all `θ : E`, and
`id - M.comp (inrL2 E F)` is invertible (a unit in `F →L[ℝ] F`) for every `θ : E` and
`M ∈ JΦ (WithLp.toLp 2 (θ, z θ))`, then `VariationalAnalysis.fixedPointImplicitJacobian JΦ z` is a
conservative Jacobian for `z`. -/
theorem isConservativeJacobian_fixedPoint_implicit
    {Φ : WithLp 2 (E × F) → F}
    {JΦ : WithLp 2 (E × F) → Set (WithLp 2 (E × F) →L[ℝ] F)}
    {z : E → F}
    (hΦ : IsConservativeJacobian Φ JΦ)
    (hz_lip : LocallyLipschitz z)
    (hz_eq : ∀ θ : E, z θ = Φ (WithLp.toLp 2 (θ, z θ)))
    (hunit : ∀ θ : E, ∀ M ∈ JΦ (WithLp.toLp 2 (θ, z θ)),
      IsUnit (ContinuousLinearMap.id ℝ F - M.comp (inrL2 E F))) :
    IsConservativeJacobian z (fixedPointImplicitJacobian JΦ z) := by
  refine ⟨fun θ ↦ ?_, ?_, fun θ₀ ↦ ?_, fun T hT γ v hv hMv hrep ↦ ?_⟩
  -- Step 1: Nonemptiness at each parameter `θ`.
  · obtain ⟨M, hM⟩ := hΦ.nonempty (WithLp.toLp 2 (θ, z θ))
    exact ⟨_, M, hM, rfl⟩
  -- Step 2: Sequential closedness of the graph via compact subsequence extraction and inversion.
  · rw [← isSeqClosed_iff_isClosed]
    rintro p ⟨θ, Z⟩ hp hlim
    have hθ_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 θ) := continuous_fst.tendsto _ |>.comp hlim
    have hZ_lim : Tendsto (fun n ↦ (p n).2) atTop (𝓝 Z) := continuous_snd.tendsto _ |>.comp hlim
    choose M hM hp_eq using fun n ↦ (mem_fixedPointImplicitJacobian_iff.mp (hp n))
    obtain ⟨N₀, φ, M₀, hφ_mono, hM₀_mem, hinv_subseq⟩ :=
      exists_subseq_fixedPoint_invOp_tendsto hΦ hz_lip hunit hθ_lim hM
    have hshift_tendsto : Tendsto (fun k ↦ φ k + N₀) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) N₀) hφ_mono.tendsto_atTop
    have hZ_subseq : Tendsto (fun k ↦ (p (φ k + N₀)).2) atTop (𝓝 Z) :=
      hZ_lim.comp hshift_tendsto
    have hZ_eq := tendsto_nhds_unique (hinv_subseq.congr fun k ↦ hp_eq (φ k + N₀)) hZ_subseq
    exact ⟨M₀, hM₀_mem, hZ_eq⟩
  -- Step 3: Local boundedness by contradiction on shrinking balls `B(θ₀, (n + 1)⁻¹)`.
  · by_contra hnot
    push Not at hnot
    have hball : ∀ n : ℕ, ∃ θ ∈ Metric.ball θ₀ (((n : ℝ) + 1)⁻¹),
        ∃ Z ∈ fixedPointImplicitJacobian JΦ z θ, (n : ℝ) < ‖Z‖ := fun n ↦
      hnot (Metric.ball θ₀ (((n : ℝ) + 1)⁻¹)) (Metric.ball_mem_nhds θ₀ (by positivity)) n
    choose θs hθs_mem Zs hZs_mem hZs_gt using hball
    have hθs_lim : Tendsto θs atTop (𝓝 θ₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : dist (θs n) θ₀ < ((n : ℝ) + 1)⁻¹ := Metric.mem_ball.mp (hθs_mem n)
      have h2 : ((n : ℝ) + 1)⁻¹ < ε := by
        rw [inv_lt_comm₀ (by positivity) hε]
        have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith [one_div ε]
      exact h1.trans h2
    choose M hM hZ_eq using fun n ↦ (mem_fixedPointImplicitJacobian_iff.mp (hZs_mem n))
    obtain ⟨N₀, φ, M₀, hφ_mono, _, hinv_lim⟩ :=
      exists_subseq_fixedPoint_invOp_tendsto hΦ hz_lip hunit hθs_lim hM
    obtain ⟨C, _, hC⟩ := (isBounded_range_of_tendsto _ hinv_lim).exists_pos_norm_le
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have hgt : ((φ k + N₀ : ℕ) : ℝ) <
        ‖(ContinuousLinearMap.id ℝ F - (M (φ k + N₀)).comp (inrL2 E F)).inverse.comp
          ((M (φ k + N₀)).comp (inlL2 E F))‖ := by
      rw [hZ_eq (φ k + N₀)]
      exact hZs_gt (φ k + N₀)
    have hle := hC _ ⟨k, rfl⟩
    have hφk : (k : ℝ) ≤ ((φ k + N₀ : ℕ) : ℝ) := by
      exact_mod_cast (hφ_mono.id_le k).trans (Nat.le_add_right (φ k) N₀)
    linarith
  -- Step 4: Chain-rule identity along Lipschitz absolutely continuous curves via `id - M_z` unit.
  · obtain ⟨Mv, hMv_ae⟩ := hMv
    have hγ_lip : LipschitzOnWith (Real.toNNReal (max 0 Mv)) γ (Set.Icc 0 T) :=
      ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep
        (by
          filter_upwards [hMv_ae] with t hvt
          exact (hvt.trans (le_max_right 0 Mv)).trans (Real.le_coe_toNNReal _))
    obtain ⟨Lz, hLz⟩ := exists_lipschitzOnWith_of_locallyLipschitz_map' hz_lip
      (isCompact_Icc.image_of_continuousOn hγ_lip.continuousOn)
    have hzγ_lip : LipschitzOnWith (Lz * Real.toNNReal (max 0 Mv)) (z ∘ γ) (Set.Icc 0 T) :=
      hLz.comp hγ_lip (Set.mapsTo_image γ (Set.Icc 0 T))
    obtain ⟨w, hw_int, hw_rep, hw_bdd⟩ :=
      ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT.le hzγ_lip
    have hw_bdd_norm : ∃ Mw : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖w t‖ ≤ Mw := by
      refine ⟨(Lz : ℝ) * max 0 Mv, ?_⟩
      filter_upwards [hw_bdd] with t ⟨_, hwt⟩
      refine hwt.trans ?_
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (le_max_left 0 Mv)]
    have hdens := ae_fixedPoint_density_eq hΦ hz_eq hT hv ⟨Mv, hMv_ae⟩ hrep hw_int hw_rep
      hw_bdd_norm
    refine ⟨w, hw_int, hw_rep, ?_⟩
    filter_upwards [hdens] with t ht_Φ Z hZ
    obtain ⟨M, hM, rfl⟩ := hZ
    have hΦ_val := ht_Φ M hM
    have himp : (ContinuousLinearMap.id ℝ F - M.comp (inrL2 E F)) (w t) =
        (M.comp (inlL2 E F)) (v t) := by
      simp only [sub_apply, ContinuousLinearMap.id_apply]
      nth_rw 1 [hΦ_val]
      simp only [ContinuousLinearMap.comp_apply, add_sub_cancel_right]
    let u := (hunit (γ t) M hM).unit
    have hu_eq : (↑u : F →L[ℝ] F) = ContinuousLinearMap.id ℝ F - M.comp (inrL2 E F) :=
      (hunit (γ t) M hM).unit_spec
    rw [ContinuousLinearMap.comp_apply, ← himp, ← hu_eq,
      ContinuousLinearMap.inverse_eq u.mul_inv u.inv_mul]
    exact (ContinuousLinearMap.ext_iff.mp u.inv_mul (w t)).symm

/-- Path-differentiability of a locally Lipschitz fixed-point branch `z : E → F` of a
conservative-Jacobian operator `Φ : WithLp 2 (E × F) → F` under unit invertibility of
`id - M_z`. -/
theorem isPathDifferentiable_fixedPoint_implicit
    {Φ : WithLp 2 (E × F) → F}
    {JΦ : WithLp 2 (E × F) → Set (WithLp 2 (E × F) →L[ℝ] F)}
    {z : E → F}
    (_ : IsConservativeJacobian Φ JΦ)
    (_ : LocallyLipschitz z)
    (_ : ∀ θ : E, z θ = Φ (WithLp.toLp 2 (θ, z θ)))
    (_ : ∀ θ : E, ∀ M ∈ JΦ (WithLp.toLp 2 (θ, z θ)),
      IsUnit (ContinuousLinearMap.id ℝ F - M.comp (inrL2 E F))) :
    IsPathDifferentiable z := by
  rename_i hΦ hz_lip hz_eq hunit
  exact (isConservativeJacobian_fixedPoint_implicit hΦ hz_lip hz_eq hunit).isPathDifferentiable

end FiniteDimFixedPoint

end FixedPointSensitivity

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The norm `x ↦ ‖x‖` on any real Hilbert space is path-differentiable. -/
theorem isPathDifferentiable_norm (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsPathDifferentiable (fun x : H ↦ ‖x‖) :=
  (convexOn_norm convex_univ).isPathDifferentiable_of_continuous continuous_norm

/-- The Euclidean norm `x ↦ ‖x‖` on `EuclideanSpace ℝ (Fin 2)` is path-differentiable. -/
theorem isPathDifferentiable_norm_euclidean_two :
    IsPathDifferentiable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) :=
  isPathDifferentiable_norm (EuclideanSpace ℝ (Fin 2))

/-- The coordinate maximum `x ↦ max (x 0) (x 1)` on `EuclideanSpace ℝ (Fin 2)` is
path-differentiable. -/
theorem isPathDifferentiable_max_coord_euclidean_two :
    IsPathDifferentiable (fun x : EuclideanSpace ℝ (Fin 2) ↦ max (x 0) (x 1)) := by
  have h0 : IsPathDifferentiable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).isPathDifferentiable
  have h1 : IsPathDifferentiable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).isPathDifferentiable
  exact h0.max h1

/-- 1D parametric quadratic program fixed-point witness: for the projected-gradient operator
`Φ(θ, y) = max 0 (y - (1 / 2) * (y + θ))` of `min_{y ≥ 0} (1 / 2) * y ^ 2 + θ * y`, the unique
solution `z(θ) = max 0 (-θ)` satisfies `isConservativeJacobian_fixedPoint_implicit` with
nontrivial feedback operator `M_z = 1 / 2` on the active branch. -/
theorem parametricQP_fixedPoint_isConservativeJacobian :
    let L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
      (1 / 2 : ℝ) • WithLp.sndL 2 ℝ ℝ ℝ - (1 / 2 : ℝ) • WithLp.fstL 2 ℝ ℝ ℝ
    let JΦ : WithLp 2 (ℝ × ℝ) → Set (WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) :=
      fun p ↦ if L p < 0 then {0} else if 0 < L p then {L} else {0, L}
    let z : ℝ → ℝ := fun θ ↦ max 0 (-θ)
    IsConservativeJacobian z (fixedPointImplicitJacobian JΦ z) := by
  intro L JΦ z
  let Φ : WithLp 2 (ℝ × ℝ) → ℝ := fun p ↦ max 0 (p.ofLp.2 - (1 / 2 : ℝ) * (p.ofLp.2 + p.ofLp.1))
  have hΦ_eq : Φ = fun p ↦ max (0 : ℝ) (L p) := by
    ext p
    simp only [Φ, L, sub_apply, smul_apply, WithLp.sndL_apply, WithLp.fstL_apply, smul_eq_mul,
      WithLp.ofLp_snd, WithLp.ofLp_fst]
    ring_nf
  have h0_cj : IsConservativeJacobian (fun _ : WithLp 2 (ℝ × ℝ) ↦ (0 : ℝ)) (fun _ ↦ {0}) := by
    have hc : ContDiff ℝ 1 (fun _ : WithLp 2 (ℝ × ℝ) ↦ (0 : ℝ)) := contDiff_const
    have h2 := hc.isConservativeJacobian_singleton
    have hfd : ∀ x : WithLp 2 (ℝ × ℝ), fderiv ℝ (fun _ : WithLp 2 (ℝ × ℝ) ↦ (0 : ℝ)) x = 0 :=
      fun _ ↦ fderiv_const_apply (0 : ℝ)
    rwa [funext hfd] at h2
  have hJΦ_cj : IsConservativeJacobian Φ JΦ := by
    rw [hΦ_eq]
    exact h0_cj.max L.isConservativeJacobian_singleton
  have hz_lip : LocallyLipschitz z :=
    (LocallyLipschitz.const 0).max (-ContinuousLinearMap.id ℝ ℝ).lipschitzWith.locallyLipschitz
  have hz_eq : ∀ θ : ℝ, z θ = Φ (WithLp.toLp 2 (θ, z θ)) := by
    intro θ
    simp only [z, Φ]
    rcases le_total θ 0 with hθ | hθ
    · have h1 : max (0 : ℝ) (-θ) = -θ := max_eq_right (neg_nonneg.mpr hθ)
      rw [h1, show -θ - (1 / 2 : ℝ) * (-θ + θ) = -θ by ring, h1]
    · have h1 : max (0 : ℝ) (-θ) = 0 := max_eq_left (neg_nonpos.mpr hθ)
      rw [h1, show (0 : ℝ) - (1 / 2 : ℝ) * (0 + θ) = -(1 / 2 : ℝ) * θ by ring,
        max_eq_left (by linarith)]
  have hunit : ∀ θ : ℝ, ∀ M ∈ JΦ (WithLp.toLp 2 (θ, z θ)),
      IsUnit (ContinuousLinearMap.id ℝ ℝ - M.comp (inrL2 ℝ ℝ)) := by
    intro θ M hM
    have hsub : M = 0 ∨ M = L := by
      dsimp only [JΦ] at hM
      split_ifs at hM
      · exact Or.inl hM
      · exact Or.inr hM
      · exact hM
    rcases hsub with rfl | rfl
    · simp only [ContinuousLinearMap.zero_comp, sub_zero]
      exact isUnit_one
    · have hsub_id : ContinuousLinearMap.id ℝ ℝ - L.comp (inrL2 ℝ ℝ) =
          (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
        ext
        simp [L]
        norm_num
      rw [hsub_id]
      exact ⟨⟨(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ,
        (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ,
        by ext; simp, by ext; simp⟩, rfl⟩
  exact isConservativeJacobian_fixedPoint_implicit hJΦ_cj hz_lip hz_eq hunit

/-- The 1D parametric quadratic program solution `z(θ) = max 0 (-θ)` is path-differentiable. -/
theorem parametricQP_solution_isPathDifferentiable :
    IsPathDifferentiable (fun θ : ℝ ↦ max 0 (-θ)) :=
  parametricQP_fixedPoint_isConservativeJacobian.isPathDifferentiable

/-- Negative witness on any nontrivial real Banach space: a discontinuous step function is not
path-differentiable. -/
theorem not_isPathDifferentiable_step_indicator (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    ∃ φ : E → F, ¬ IsPathDifferentiable φ := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : F)
  refine ⟨fun x ↦ if x = 0 then (0 : F) else y₀, fun hφ ↦ ?_⟩
  have hcont := hφ.continuous
  have hxs : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • v) atTop (𝓝 (0 : E)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_smul] using h0.smul_const v
  have hlim1 : Tendsto (fun n : ℕ ↦ if ((n : ℝ) + 1)⁻¹ • v = 0 then (0 : F) else y₀)
      atTop (𝓝 (0 : F)) := by
    simpa only [Function.comp_def, ↓reduceIte] using hcont.continuousAt.tendsto.comp hxs
  have hlim2 : Tendsto (fun n : ℕ ↦ if ((n : ℝ) + 1)⁻¹ • v = 0 then (0 : F) else y₀)
      atTop (𝓝 y₀) :=
    tendsto_const_nhds.congr fun n ↦
      (ite_eq_right (smul_ne_zero (inv_ne_zero (by positivity)) hv)).symm
  exact hy₀ (tendsto_nhds_unique hlim1 hlim2).symm

/-- Continuous non-Lipschitz negative witness on any nontrivial real Banach space:
`x ↦ Real.sqrt ‖x‖` is continuous everywhere yet not path-differentiable. -/
theorem not_isPathDifferentiable_sqrt_norm (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    Continuous (fun x : E ↦ Real.sqrt ‖x‖) ∧
      ¬ IsPathDifferentiable (fun x : E ↦ Real.sqrt ‖x‖) := by
  refine ⟨continuous_norm.sqrt, fun hφ ↦ ?_⟩
  obtain ⟨K, U, hU, hlip⟩ := hφ.locallyLipschitz 0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := min (r / (2 * ‖v‖)) (1 / (4 * ((K : ℝ) + 1) ^ 2 * ‖v‖))
  have ht_pos : 0 < t := lt_min (div_pos hr (by positivity)) (div_pos one_pos (by positivity))
  have hmem : t • v ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖v‖ ≤ (r / (2 * ‖v‖)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hvn.le
      _ = r / 2 := by field_simp
      _ < r := half_lt_self hr
  have hineq := hlip.dist_le_mul (t • v) (hball hmem) 0 (hball (Metric.mem_ball_self hr))
  rw [Real.dist_eq, norm_zero, Real.sqrt_zero, sub_zero,
    abs_of_nonneg (Real.sqrt_nonneg _), dist_zero_right, norm_smul,
    Real.norm_of_nonneg ht_pos.le, Real.sqrt_mul ht_pos.le] at hineq
  have ht_le : t ≤ 1 / (4 * ((K : ℝ) + 1) ^ 2 * ‖v‖) := min_le_right _ _
  have hsqrt_t : Real.sqrt t ≤ 1 / (2 * ((K : ℝ) + 1) * Real.sqrt ‖v‖) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * ((K : ℝ) + 1) * Real.sqrt ‖v‖))]
    refine Real.sqrt_le_sqrt (ht_le.trans_eq ?_)
    rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hvn.le]
    ring
  have h1 : Real.sqrt t * Real.sqrt ‖v‖ ≤ (K : ℝ) * (t * ‖v‖) := hineq
  have h2 : (K : ℝ) * (t * ‖v‖) < ((K : ℝ) + 1) * (t * ‖v‖) :=
    mul_lt_mul_of_pos_right (lt_add_one (K : ℝ)) (mul_pos ht_pos hvn)
  have h3 : ((K : ℝ) + 1) * (t * ‖v‖) =
      (((K : ℝ) + 1) * Real.sqrt t * Real.sqrt ‖v‖) * (Real.sqrt t * Real.sqrt ‖v‖) := by
    calc ((K : ℝ) + 1) * (t * ‖v‖)
        = ((K : ℝ) + 1) * ((Real.sqrt t * Real.sqrt t) * (Real.sqrt ‖v‖ * Real.sqrt ‖v‖)) := by
          rw [Real.mul_self_sqrt ht_pos.le, Real.mul_self_sqrt hvn.le]
      _ = (((K : ℝ) + 1) * Real.sqrt t * Real.sqrt ‖v‖) * (Real.sqrt t * Real.sqrt ‖v‖) := by ring
  have h4 : ((K : ℝ) + 1) * Real.sqrt t * Real.sqrt ‖v‖ ≤ 1 / 2 := by
    calc ((K : ℝ) + 1) * Real.sqrt t * Real.sqrt ‖v‖
        ≤ ((K : ℝ) + 1) * (1 / (2 * ((K : ℝ) + 1) * Real.sqrt ‖v‖)) * Real.sqrt ‖v‖ := by
          gcongr
      _ = 1 / 2 := by field_simp [show (K : ℝ) + 1 ≠ 0 by positivity, Real.sqrt_ne_zero'.mpr hvn]
  have hpos_prod : 0 < Real.sqrt t * Real.sqrt ‖v‖ :=
    mul_pos (Real.sqrt_pos.mpr ht_pos) (Real.sqrt_pos.mpr hvn)
  nlinarith

/-- Nontrivial positive and negative witnesses for `VariationalAnalysis.IsPathDifferentiable`. -/
theorem exists_isPathDifferentiable_and_not (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    (∃ φ : E → ℝ, IsPathDifferentiable φ) ∧ (∃ φ : E → ℝ, ¬ IsPathDifferentiable φ) :=
  ⟨⟨fun _ ↦ 0, isPathDifferentiable_const 0⟩, not_isPathDifferentiable_step_indicator E ℝ⟩

end Witnesses

end VariationalAnalysis
