/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.MuElliptic

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smooth Linear-Growth Model μ-Elliptic Integrands Across All μ > 1

While the minimal-surface integrand `TauCeti.areaTypeIntegrand 2` (`√(1 + ‖Z‖ ^ 2)`) is sharply
`3`-elliptic and the general area-type integrand `TauCeti.areaTypeIntegrand p`
(`(1 + ‖Z‖ ^ p) ^ (1 / p)`) fails to be `C²` at the origin for `1 < p < 2`, regularity theory for
linear-growth variational problems on `BV` and `BD` spaces requires smooth linear-growth
`μ`-elliptic integrands in the subquadratic and quadratic elliptic regime `1 < μ ≤ 2` (and across
all `1 < μ`).

This module constructs the canonical radially symmetric `C^∞` elementary model family
`TauCeti.modelMuEllipticIntegrand μ Z = modelMuEllipticProfile μ √(1 + ‖Z‖ ^ 2)` on arbitrary real
inner product spaces `V` and establishes its smoothness, linear growth with constants `(1 / 2, 1)`,
exact recession norm `‖Z‖`, orthogonal-radial Hessian decomposition, global `μ`-ellipticity for
every `1 < μ`, strict convexity, and sharpness against `μ ≤ 1` and against `areaTypeIntegrand 2`
for `μ < 3`.

## Main declarations

* `TauCeti.modelMuEllipticProfile`, `TauCeti.hasDerivAt_modelMuEllipticProfile`,
  `TauCeti.deriv_modelMuEllipticProfile`, `TauCeti.deriv2_modelMuEllipticProfile`,
  `TauCeti.deriv_modelMuEllipticProfile_bounds`, `TauCeti.deriv2_modelMuEllipticProfile_pos`,
  `TauCeti.modelMuEllipticProfile_bounds`: scalar profile `σ_μ` on `(0, ∞)` with unified first and
  second derivatives `1 - 2⁻¹ * u ^ (1 - μ)` and `((μ - 1) / 2) * u ^ (-μ)` across `μ = 2` and
  `μ ≠ 2`, derivative bounds `[1 / 2, 1)`, and Mean Value Theorem linear bounds
  `(1 + u) / 2 ≤ σ_μ(u) ≤ u` on `[1, ∞)`.
* `TauCeti.modelMuEllipticIntegrand`, `TauCeti.modelMuEllipticIntegrand_zero`,
  `TauCeti.modelMuEllipticIntegrand_neg`, `TauCeti.modelMuEllipticIntegrand_linearIsometry`,
  `TauCeti.hasLinearGrowth_modelMuEllipticIntegrand`,
  `TauCeti.not_hasLinearGrowth_modelMuEllipticIntegrand_of_lt_one`: smooth radially symmetric
  model integrand `f_μ(Z) = σ_μ(√(1 + ‖Z‖ ^ 2))`, orthogonal invariance, linear growth with
  constants `(1 / 2, 1)` for `1 < μ`, and failure of linear growth for `μ < 1`.
* `TauCeti.contDiff_modelMuEllipticIntegrand`, `TauCeti.modelMuEllipticIntegrand_hessian_eq`,
  `TauCeti.isMuEllipticWith_modelMuEllipticIntegrand`,
  `TauCeti.isMuEllipticWith_modelMuEllipticIntegrand_of_le_two`,
  `TauCeti.isMuElliptic_modelMuEllipticIntegrand`,
  `TauCeti.strictConvexOn_modelMuEllipticIntegrand`,
  `TauCeti.convexOn_modelMuEllipticIntegrand`,
  `TauCeti.realRecessionFun_modelMuEllipticIntegrand`: `C^∞` regularity, exact orthogonal-radial
  Hessian decomposition, global `μ`-ellipticity for all `1 < μ` (with simplified constants
  `((μ - 1) / 2, 1)` when `1 < μ ≤ 2`), strict convexity, and exact unit-norm recession function.
* `TauCeti.not_isMuElliptic_areaTypeIntegrand_two_of_lt_three`,
  `TauCeti.not_isMuElliptic_modelMuEllipticIntegrand_one_of_lt_three`,
  `TauCeti.exists_subquadratic_muElliptic_euclidean_fin_two`: sharpness of `3`-ellipticity for
  `areaTypeIntegrand 2` and `modelMuEllipticIntegrand 1` when `μ < 3`, and planar subquadratic
  `(3 / 2)`-elliptic positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace TauCeti

/-! ### Scalar profile `modelMuEllipticProfile` and its `(0, ∞)` calculus -/

section ModelProfile

/-- Scalar profile `σ_μ` underlying the smooth linear-growth `μ`-elliptic model integrand:
`σ_2(u) = u - 2⁻¹ * log u` and `σ_μ(u) = u + (1 - u ^ (2 - μ)) / (2 * (2 - μ))` for `μ ≠ 2`.
Its intended analytical domain is `u ∈ Set.Ioi (0 : ℝ)`; in `TauCeti.modelMuEllipticIntegrand` it
is evaluated exclusively at `u = √(1 + ‖Z‖ ^ 2) ≥ 1 > 0`. -/
noncomputable def modelMuEllipticProfile (μ u : ℝ) : ℝ :=
  if μ = 2 then
    u - 2⁻¹ * Real.log u
  else
    u + (1 - u ^ (2 - μ)) / (2 * (2 - μ))

/-- Definitional equality expanding `modelMuEllipticProfile μ u`. -/
theorem modelMuEllipticProfile_def (μ u : ℝ) :
    modelMuEllipticProfile μ u =
      if μ = 2 then u - 2⁻¹ * Real.log u else u + (1 - u ^ (2 - μ)) / (2 * (2 - μ)) := rfl

@[simp, grind =] theorem modelMuEllipticProfile_of_eq_two (u : ℝ) :
    modelMuEllipticProfile 2 u = u - 2⁻¹ * Real.log u := by
  simp [modelMuEllipticProfile_def]

/-- Formula for `modelMuEllipticProfile μ u` when `μ ≠ 2`. -/
theorem modelMuEllipticProfile_of_ne_two {μ : ℝ} (hμ : μ ≠ 2) (u : ℝ) :
    modelMuEllipticProfile μ u = u + (1 - u ^ (2 - μ)) / (2 * (2 - μ)) := by
  simp [modelMuEllipticProfile_def, hμ]

/-- At `u = 1`, `modelMuEllipticProfile μ 1 = 1` for every `μ : ℝ`. -/
@[simp, grind =] theorem modelMuEllipticProfile_one (μ : ℝ) :
    modelMuEllipticProfile μ 1 = 1 := by
  by_cases hμ : μ = 2
  · subst hμ; simp
  · rw [modelMuEllipticProfile_of_ne_two hμ, Real.one_rpow, sub_self, zero_div, add_zero]

/-- **Unified first derivative of `TauCeti.modelMuEllipticProfile` on `(0, ∞)`.** For every `μ : ℝ`
and `0 < u`, `modelMuEllipticProfile μ` has derivative `1 - 2⁻¹ * u ^ (1 - μ)` at `u`. -/
theorem hasDerivAt_modelMuEllipticProfile (μ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (modelMuEllipticProfile μ) (1 - 2⁻¹ * u ^ (1 - μ)) u := by
  by_cases hμ : μ = 2
  · subst hμ
    have hfun : modelMuEllipticProfile 2 = fun t ↦ t - 2⁻¹ * Real.log t :=
      funext modelMuEllipticProfile_of_eq_two
    rw [hfun, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    exact (hasDerivAt_id u).sub ((Real.hasDerivAt_log hu.ne').const_mul 2⁻¹)
  · have h2μ : 2 - μ ≠ 0 := sub_ne_zero.2 (Ne.symm hμ)
    have hfun : modelMuEllipticProfile μ = fun t ↦ t + (1 - t ^ (2 - μ)) / (2 * (2 - μ)) :=
      funext (modelMuEllipticProfile_of_ne_two hμ)
    rw [hfun]
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 - μ)) ((2 - μ) * u ^ (1 - μ)) u := by
      simpa only [show (2 - μ - 1 : ℝ) = 1 - μ by ring] using
        Real.hasDerivAt_rpow_const (x := u) (p := 2 - μ) (Or.inl hu.ne')
    have hfrac : HasDerivAt (fun t : ℝ ↦ (1 - t ^ (2 - μ)) / (2 * (2 - μ)))
        (-(2⁻¹ * u ^ (1 - μ))) u := by
      have h1 := (hrpow.const_sub 1).div_const (2 * (2 - μ))
      rwa [show -((2 - μ) * u ^ (1 - μ)) / (2 * (2 - μ)) = -(2⁻¹ * u ^ (1 - μ)) by
        field_simp [h2μ]] at h1
    simpa only [sub_eq_add_neg] using (hasDerivAt_id' u).fun_add hfrac

/-- Pointwise formula for `deriv (modelMuEllipticProfile μ)` on `(0, ∞)`. -/
theorem deriv_modelMuEllipticProfile (μ : ℝ) {u : ℝ} (hu : 0 < u) :
    deriv (modelMuEllipticProfile μ) u = 1 - 2⁻¹ * u ^ (1 - μ) :=
  (hasDerivAt_modelMuEllipticProfile μ hu).deriv

/-- **Unified second derivative of `TauCeti.modelMuEllipticProfile` on `(0, ∞)`.** For every `μ : ℝ`
and `0 < u`, `deriv (modelMuEllipticProfile μ)` has derivative `((μ - 1) / 2) * u ^ (-μ)` at `u`. -/
theorem hasDerivAt_deriv_modelMuEllipticProfile (μ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv (modelMuEllipticProfile μ)) ((μ - 1) / 2 * u ^ (-μ)) u := by
  have hev : deriv (modelMuEllipticProfile μ) =ᶠ[𝓝 u] fun t ↦ 1 - 2⁻¹ * t ^ (1 - μ) := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    exact deriv_modelMuEllipticProfile μ ht
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 - μ)) ((1 - μ) * u ^ (-μ)) u := by
    simpa only [show (1 - μ - 1 : ℝ) = -μ by ring] using
      Real.hasDerivAt_rpow_const (x := u) (p := 1 - μ) (Or.inl hu.ne')
  have h1 := ((hrpow.const_mul (2⁻¹ : ℝ)).const_sub 1).congr_of_eventuallyEq hev
  rwa [show -(2⁻¹ * ((1 - μ) * u ^ (-μ))) = (μ - 1) / 2 * u ^ (-μ) by ring] at h1

/-- Pointwise formula for the second derivative `deriv (deriv (modelMuEllipticProfile μ))` on
`(0, ∞)`. -/
theorem deriv2_modelMuEllipticProfile (μ : ℝ) {u : ℝ} (hu : 0 < u) :
    deriv (deriv (modelMuEllipticProfile μ)) u = (μ - 1) / 2 * u ^ (-μ) :=
  (hasDerivAt_deriv_modelMuEllipticProfile μ hu).deriv

/-- For `1 < μ` and `1 ≤ u`, the first derivative of `TauCeti.modelMuEllipticProfile μ` satisfies
`1 / 2 ≤ σ_μ'(u) < 1`. -/
theorem deriv_modelMuEllipticProfile_bounds {μ u : ℝ} (hμ : 1 < μ) (hu : 1 ≤ u) :
    1 / 2 ≤ deriv (modelMuEllipticProfile μ) u ∧ deriv (modelMuEllipticProfile μ) u < 1 := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  rw [deriv_modelMuEllipticProfile μ hu_pos]
  have hpow_le : u ^ (1 - μ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hu (sub_neg.2 hμ).le
  have hpow_pos : 0 < u ^ (1 - μ) := Real.rpow_pos_of_pos hu_pos _
  exact ⟨by linarith, by linarith⟩

/-- For `1 < μ` and `0 < u`, the second derivative of `TauCeti.modelMuEllipticProfile μ` is
strictly positive. -/
theorem deriv2_modelMuEllipticProfile_pos {μ u : ℝ} (hμ : 1 < μ) (hu : 0 < u) :
    0 < deriv (deriv (modelMuEllipticProfile μ)) u := by
  rw [deriv2_modelMuEllipticProfile μ hu]
  exact mul_pos (div_pos (sub_pos.2 hμ) zero_lt_two) (Real.rpow_pos_of_pos hu _)

private lemma differentiableOn_modelMuEllipticProfile (μ : ℝ) :
    DifferentiableOn ℝ (modelMuEllipticProfile μ) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_modelMuEllipticProfile μ hx).differentiableAt.differentiableWithinAt

/-- **Two-sided linear Mean Value Theorem bounds for `TauCeti.modelMuEllipticProfile`.** For every
`1 < μ` and `1 ≤ u`, `(1 + u) / 2 ≤ modelMuEllipticProfile μ u ≤ u`. -/
theorem modelMuEllipticProfile_bounds {μ u : ℝ} (hμ : 1 < μ) (hu : 1 ≤ u) :
    (1 + u) / 2 ≤ modelMuEllipticProfile μ u ∧ modelMuEllipticProfile μ u ≤ u := by
  have hsub : Ici (1 : ℝ) ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le zero_lt_one hx
  have hdiff : DifferentiableOn ℝ (modelMuEllipticProfile μ) (Ici 1) :=
    (differentiableOn_modelMuEllipticProfile μ).mono hsub
  have hlo := (convex_Ici (1 : ℝ)).mul_sub_le_image_sub_of_le_deriv hdiff.continuousOn
    (hdiff.mono interior_subset)
    (fun x hx ↦ (deriv_modelMuEllipticProfile_bounds hμ (interior_subset hx)).1)
    1 (le_refl 1) u hu hu
  have hhi := (convex_Ici (1 : ℝ)).image_sub_le_mul_sub_of_deriv_le hdiff.continuousOn
    (hdiff.mono interior_subset)
    (fun x hx ↦ (deriv_modelMuEllipticProfile_bounds hμ (interior_subset hx)).2.le)
    1 (le_refl 1) u hu hu
  rw [modelMuEllipticProfile_one] at hlo hhi
  exact ⟨by linarith, by linarith⟩

end ModelProfile

/-! ### Smooth radially symmetric model `μ`-elliptic integrand -/

section ModelIntegrandBasic

variable {V : Type*} [SeminormedAddCommGroup V]

/-- The *model `μ`-elliptic integrand* `f_μ(Z) = modelMuEllipticProfile μ √(1 + ‖Z‖ ^ 2)` on a
seminormed group `V`. Because `√(1 + ‖Z‖ ^ 2) ≥ 1`, this composes `modelMuEllipticProfile μ`
strictly inside `(0, ∞)` and avoids the origin singularity of `(1 + ‖Z‖ ^ p) ^ (1 / p)` for
`1 < p < 2`. -/
noncomputable def modelMuEllipticIntegrand (μ : ℝ) (Z : V) : ℝ :=
  modelMuEllipticProfile μ √(1 + ‖Z‖ ^ 2)

/-- Definitional equality expanding `modelMuEllipticIntegrand μ Z`. -/
theorem modelMuEllipticIntegrand_def (μ : ℝ) (Z : V) :
    modelMuEllipticIntegrand μ Z = modelMuEllipticProfile μ √(1 + ‖Z‖ ^ 2) := rfl

/-- At `0`, `modelMuEllipticIntegrand μ` evaluates to `1` for every `μ : ℝ`. -/
@[simp, grind =] theorem modelMuEllipticIntegrand_zero (μ : ℝ) :
    modelMuEllipticIntegrand μ (0 : V) = 1 := by
  rw [modelMuEllipticIntegrand_def, norm_zero, sq, mul_zero, add_zero, Real.sqrt_one,
    modelMuEllipticProfile_one]

/-- Radial invariance: `modelMuEllipticIntegrand μ` depends on `Z` solely through `‖Z‖`. -/
theorem modelMuEllipticIntegrand_eq_of_norm_eq (μ : ℝ) {Z₁ Z₂ : V} (h : ‖Z₁‖ = ‖Z₂‖) :
    modelMuEllipticIntegrand μ Z₁ = modelMuEllipticIntegrand μ Z₂ := by
  rw [modelMuEllipticIntegrand_def, modelMuEllipticIntegrand_def, h]

/-- Antipodal symmetry `modelMuEllipticIntegrand μ (-Z) = modelMuEllipticIntegrand μ Z`. -/
@[simp, grind =] theorem modelMuEllipticIntegrand_neg (μ : ℝ) (Z : V) :
    modelMuEllipticIntegrand μ (-Z) = modelMuEllipticIntegrand μ Z :=
  modelMuEllipticIntegrand_eq_of_norm_eq μ (norm_neg Z)

/-- Full orthogonal / linear-isometry invariance of `TauCeti.modelMuEllipticIntegrand`. -/
@[simp, grind =] theorem modelMuEllipticIntegrand_linearIsometry (μ : ℝ)
    {W : Type*} [SeminormedAddCommGroup W] [Module ℝ V] [Module ℝ W]
    (L : V →ₗᵢ[ℝ] W) (Z : V) :
    modelMuEllipticIntegrand μ (L Z) = modelMuEllipticIntegrand μ Z := by
  rw [modelMuEllipticIntegrand_def, modelMuEllipticIntegrand_def, L.norm_map]

/-- For `1 < μ`, `modelMuEllipticIntegrand μ` is bounded below by `1` everywhere on `V`. -/
theorem one_le_modelMuEllipticIntegrand {μ : ℝ} (hμ : 1 < μ) (Z : V) :
    1 ≤ modelMuEllipticIntegrand μ Z := by
  have hu : 1 ≤ √(1 + ‖Z‖ ^ 2) := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖Z‖])
  have hlo := (modelMuEllipticProfile_bounds hμ hu).1
  rw [modelMuEllipticIntegrand_def]
  linarith

/-- Nonnegativity of `TauCeti.modelMuEllipticIntegrand` for `1 < μ`. -/
theorem modelMuEllipticIntegrand_nonneg {μ : ℝ} (hμ : 1 < μ) (Z : V) :
    0 ≤ modelMuEllipticIntegrand μ Z :=
  zero_le_one.trans (one_le_modelMuEllipticIntegrand hμ Z)

end ModelIntegrandBasic

/-! ### Linear growth and failure below `μ = 1` -/

section ModelIntegrandLinearGrowth

variable {V : Type*} [NormedAddCommGroup V]

/-- **Linear growth of `TauCeti.modelMuEllipticIntegrand` for all `1 < μ`.** On any normed group
`V`, `modelMuEllipticIntegrand μ` satisfies `(1 / 2) * ‖Z‖ ≤ f_μ(Z) ≤ 1 * (1 + ‖Z‖)`. -/
theorem hasLinearGrowth_modelMuEllipticIntegrand {μ : ℝ} (hμ : 1 < μ) :
    HasLinearGrowth (modelMuEllipticIntegrand μ : V → ℝ) (1 / 2) 1 := by
  rw [hasLinearGrowth_iff]
  refine ⟨by norm_num, zero_lt_one, fun Z ↦ ?_⟩
  set u : ℝ := √(1 + ‖Z‖ ^ 2)
  have hu1 : 1 ≤ u := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖Z‖])
  have hnorm_le_u : ‖Z‖ ≤ u := by
    rw [← Real.sqrt_sq (norm_nonneg Z)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu_le : u ≤ 1 + ‖Z‖ := by
    have hsum_nn : 0 ≤ 1 + ‖Z‖ := by positivity
    rw [← Real.sqrt_sq hsum_nn]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg Z])
  obtain ⟨hlo, hhi⟩ := modelMuEllipticProfile_bounds hμ hu1
  rw [modelMuEllipticIntegrand_def, one_mul]
  exact ⟨by linarith, hhi.trans hu_le⟩

/-- **Sharpness at `μ < 1` for linear growth.** On any nontrivial real normed space `V`, when
`μ < 1`, `modelMuEllipticIntegrand μ` takes negative values along rays (since `2 - μ > 1` grows
superlinearly) and hence fails `TauCeti.HasLinearGrowth` for all `c₁, c₂ : ℝ`. -/
theorem not_hasLinearGrowth_modelMuEllipticIntegrand_of_lt_one [NormedSpace ℝ V] [Nontrivial V]
    {μ : ℝ} (hμ : μ < 1) (c₁ c₂ : ℝ) :
    ¬ HasLinearGrowth (modelMuEllipticIntegrand (V := V) μ) c₁ c₂ := by
  intro hg
  obtain ⟨Z, hZ⟩ := exists_ne (0 : V)
  have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
  have h1μ : 0 < 1 - μ := sub_pos.2 hμ
  have h2μ_pos : 0 < 2 * (2 - μ) := by linarith
  let M : ℝ := (2 * (2 - μ) + 1) ^ (1 / (1 - μ)) + 1
  have hM_gt1 : 1 < M := lt_add_of_pos_left 1 (by positivity)
  let t : ℝ := M / ‖Z‖
  have ht_pos : 0 < t := div_pos (zero_lt_one.trans hM_gt1) hZ_pos
  have hnorm_tZ : ‖t • Z‖ = M := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact div_mul_cancel₀ M hZ_pos.ne'
  set u : ℝ := √(1 + ‖t • Z‖ ^ 2)
  have hu_ge_M : M ≤ u := by
    rw [← Real.sqrt_sq (zero_lt_one.trans hM_gt1).le]
    exact Real.sqrt_le_sqrt (by rw [hnorm_tZ]; linarith)
  have hu_pos : 0 < u := (zero_lt_one.trans hM_gt1).trans_le hu_ge_M
  have hu_pow_ge : 2 * (2 - μ) + 1 ≤ u ^ (1 - μ) := by
    have hbase : (2 * (2 - μ) + 1) ^ (1 / (1 - μ)) ≤ u := by dsimp [M] at hu_ge_M; linarith
    have h1 := Real.rpow_le_rpow (by positivity) hbase h1μ.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1μ.ne', Real.rpow_one] at h1
    exact h1
  have hu_decomp : u ^ (2 - μ) = u * u ^ (1 - μ) := by
    rw [show (2 - μ : ℝ) = 1 + (1 - μ) by ring, Real.rpow_add hu_pos, Real.rpow_one]
  have hf_neg : modelMuEllipticIntegrand μ (t • Z) < 0 := by
    rw [modelMuEllipticIntegrand_def, modelMuEllipticProfile_of_ne_two (by linarith)]
    change u + (1 - u ^ (2 - μ)) / (2 * (2 - μ)) < 0
    have hmul : (2 * (2 - μ) + 1) * u ≤ u ^ (2 - μ) := by
      rw [hu_decomp]; nlinarith
    have hu_gt1 : 1 < u := hM_gt1.trans_le hu_ge_M
    have hnum_neg : 2 * (2 - μ) * u + (1 - u ^ (2 - μ)) < 0 := by linarith
    have hdiv_neg : (2 * (2 - μ) * u + (1 - u ^ (2 - μ))) / (2 * (2 - μ)) < 0 :=
      div_neg_of_neg_of_pos hnum_neg h2μ_pos
    have h2μ_ne : 2 - μ ≠ 0 := by linarith
    rwa [show (2 * (2 - μ) * u + (1 - u ^ (2 - μ))) / (2 * (2 - μ)) =
      u + (1 - u ^ (2 - μ)) / (2 * (2 - μ)) by field_simp [h2μ_ne]] at hdiv_neg
  linarith [hg.nonneg (t • Z)]

end ModelIntegrandLinearGrowth

/-! ### `C^∞` smoothness, Hessian decomposition, `μ`-ellipticity, and recession norm -/

section ModelIntegrandEllipticity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def innerCLM : V →L[ℝ] V →L[ℝ] ℝ :=
  { toFun := innerSL ℝ
    map_add' := map_add (innerSL ℝ)
    map_smul' := fun _ _ ↦ by simp
    cont := (innerSL ℝ).continuous }

private lemma innerCLM_apply (x y : V) : innerCLM x y = ⟪x, y⟫ := rfl

private lemma hasFDerivAt_norm_sq' (B : V) :
    HasFDerivAt (fun x : V ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ B) B := by
  simpa only [Nat.cast_ofNat, ← Nat.cast_smul_eq_nsmul ℝ 2] using
    (hasStrictFDerivAt_norm_sq B).hasFDerivAt

private lemma hasFDerivAt_sqrt_one_add_norm_sq (B : V) :
    HasFDerivAt (fun x : V ↦ √(1 + ‖x‖ ^ 2))
      ((√(1 + ‖B‖ ^ 2))⁻¹ • innerCLM B) B := by
  have hs_pos : (0 : ℝ) < 1 + ‖B‖ ^ 2 := by positivity
  have hu_pos : 0 < √(1 + ‖B‖ ^ 2) := Real.sqrt_pos.2 hs_pos
  have h1 := ((hasFDerivAt_norm_sq' B).const_add (1 : ℝ)).sqrt hs_pos.ne'
  have hder : (1 / (2 * √(1 + ‖B‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ B) =
      (√(1 + ‖B‖ ^ 2))⁻¹ • innerCLM B := by
    rw [smul_smul]; change _ = (√(1 + ‖B‖ ^ 2))⁻¹ • innerSL ℝ B
    congr 1; field_simp [hu_pos.ne']
  rwa [hder] at h1

private lemma contDiff_sqrt_one_add_norm_sq {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : V ↦ √(1 + ‖x‖ ^ 2)) := by
  have hsq : ContDiff ℝ n (fun x : V ↦ 1 + ‖x‖ ^ 2) := by
    rw [show (fun x : V ↦ 1 + ‖x‖ ^ 2) = fun x : V ↦ 1 + ⟪x, x⟫ by
      ext x; rw [real_inner_self_eq_norm_sq]]
    exact contDiff_const.add (contDiff_id.inner ℝ contDiff_id)
  exact hsq.sqrt fun x ↦ by positivity

/-- **`C^∞` smoothness of `TauCeti.modelMuEllipticIntegrand`.** On any real inner product space `V`
and for every `μ : ℝ`, `modelMuEllipticIntegrand μ` is `C^∞` on `V`. -/
theorem contDiff_modelMuEllipticIntegrand (μ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (modelMuEllipticIntegrand μ : V → ℝ) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun x : V ↦ √(1 + ‖x‖ ^ 2)) := contDiff_sqrt_one_add_norm_sq
  have hu_ne : ∀ x : V, √(1 + ‖x‖ ^ 2) ≠ 0 := fun x ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  by_cases hμ : μ = 2
  · subst hμ
    have hfun : (modelMuEllipticIntegrand 2 : V → ℝ) =
        fun x ↦ √(1 + ‖x‖ ^ 2) - 2⁻¹ * Real.log √(1 + ‖x‖ ^ 2) := by
      ext x; rw [modelMuEllipticIntegrand_def, modelMuEllipticProfile_of_eq_two]
    rw [hfun]
    exact hu.sub (contDiff_const.mul (hu.log hu_ne))
  · have hfun : (modelMuEllipticIntegrand μ : V → ℝ) =
        fun x ↦ √(1 + ‖x‖ ^ 2) + (1 - √(1 + ‖x‖ ^ 2) ^ (2 - μ)) / (2 * (2 - μ)) := by
      ext x; rw [modelMuEllipticIntegrand_def, modelMuEllipticProfile_of_ne_two hμ]
    rw [hfun]
    exact hu.add ((contDiff_const.sub (hu.rpow_const_of_ne hu_ne)).div_const _)

private lemma hasFDerivAt_modelMuEllipticIntegrand (μ : ℝ) (B : V) :
    HasFDerivAt (modelMuEllipticIntegrand (V := V) μ)
      (((1 - 2⁻¹ * √(1 + ‖B‖ ^ 2) ^ (1 - μ)) / √(1 + ‖B‖ ^ 2)) • innerCLM B) B := by
  have hu_pos : 0 < √(1 + ‖B‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hcomp := (hasDerivAt_modelMuEllipticProfile μ hu_pos).comp_hasFDerivAt B
    (hasFDerivAt_sqrt_one_add_norm_sq B)
  have hfun : (modelMuEllipticProfile μ ∘ fun x : V ↦ √(1 + ‖x‖ ^ 2)) =
      modelMuEllipticIntegrand (V := V) μ := funext (modelMuEllipticIntegrand_def μ)
  have hder : (1 - 2⁻¹ * √(1 + ‖B‖ ^ 2) ^ (1 - μ)) • ((√(1 + ‖B‖ ^ 2))⁻¹ • innerCLM B) =
      ((1 - 2⁻¹ * √(1 + ‖B‖ ^ 2) ^ (1 - μ)) / √(1 + ‖B‖ ^ 2)) • innerCLM B := by
    rw [smul_smul, div_eq_mul_inv]
  rwa [hfun, hder] at hcomp

/-- **Exact orthogonal-radial Hessian decomposition of `TauCeti.modelMuEllipticIntegrand`.**
For every `μ : ℝ` and `B, A : V`, with `u = √(1 + ‖B‖ ^ 2)`, the second Fréchet derivative of
`modelMuEllipticIntegrand μ` decomposes as
`D² f_μ(B)(A, A) = ((1 - 2⁻¹ * u ^ (1 - μ)) / u) * (‖A‖ ^ 2 - (⟪B, A⟫ / u) ^ 2)
  + (((μ - 1) / 2) * u ^ (-μ)) * (⟪B, A⟫ / u) ^ 2`. -/
theorem modelMuEllipticIntegrand_hessian_eq (μ : ℝ) (B A : V) :
    let u := √(1 + ‖B‖ ^ 2)
    fderiv ℝ (fderiv ℝ (modelMuEllipticIntegrand (V := V) μ)) B A A =
      ((1 - 2⁻¹ * u ^ (1 - μ)) / u) * (‖A‖ ^ 2 - (⟪B, A⟫ / u) ^ 2) +
        ((μ - 1) / 2 * u ^ (-μ)) * (⟪B, A⟫ / u) ^ 2 := by
  intro u
  have hu_pos : 0 < u := Real.sqrt_pos.2 (by positivity)
  let σ' : ℝ → ℝ := fun t ↦ 1 - 2⁻¹ * t ^ (1 - μ)
  let σ'' : ℝ → ℝ := fun t ↦ (μ - 1) / 2 * t ^ (-μ)
  let ψ : ℝ → ℝ := fun t ↦ σ' t / t
  have hfd1 : fderiv ℝ (modelMuEllipticIntegrand (V := V) μ) =
      fun x : V ↦ ψ √(1 + ‖x‖ ^ 2) • innerCLM x :=
    funext fun x ↦ (hasFDerivAt_modelMuEllipticIntegrand μ x).fderiv
  have hσ'_der : HasDerivAt σ' (σ'' u) u := by
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 - μ)) ((1 - μ) * u ^ (-μ)) u := by
      simpa only [show (1 - μ - 1 : ℝ) = -μ by ring] using
        Real.hasDerivAt_rpow_const (x := u) (p := 1 - μ) (Or.inl hu_pos.ne')
    have h1 := (hrpow.const_mul (2⁻¹ : ℝ)).const_sub 1
    rwa [show -(2⁻¹ * ((1 - μ) * u ^ (-μ))) = σ'' u by dsimp [σ'']; ring] at h1
  have hψ_der : HasDerivAt ψ ((σ'' u * u - σ' u) / u ^ 2) u := by
    simpa only [mul_one] using hσ'_der.fun_div (hasDerivAt_id' u) hu_pos.ne'
  have hcoeff : HasFDerivAt (fun x : V ↦ ψ √(1 + ‖x‖ ^ 2))
      ((((σ'' u * u - σ' u) / u ^ 2) * u⁻¹) • innerSL ℝ B) B := by
    have h1 := hψ_der.comp_hasFDerivAt B (hasFDerivAt_sqrt_one_add_norm_sq B)
    rwa [smul_smul] at h1
  rw [hfd1, (hcoeff.fun_smul (innerCLM (V := V)).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerCLM_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq]
  change (σ' u / u) * ‖A‖ ^ 2 + ((σ'' u * u - σ' u) / u ^ 2 * u⁻¹) * ⟪B, A⟫ * ⟪B, A⟫ =
    (σ' u / u) * (‖A‖ ^ 2 - (⟪B, A⟫ / u) ^ 2) + σ'' u * (⟪B, A⟫ / u) ^ 2
  field_simp [hu_pos.ne']
  ring

/-- **Global `μ`-ellipticity of `TauCeti.modelMuEllipticIntegrand` for all `1 < μ`.** On any real
inner product space `V` and for every `1 < μ`, `modelMuEllipticIntegrand μ` satisfies
`IsMuEllipticWith` with explicit ellipticity constants `min (1 / 2) ((μ - 1) / 2)` and
`max 1 ((μ - 1) / 2)`. -/
theorem isMuEllipticWith_modelMuEllipticIntegrand {μ : ℝ} (hμ : 1 < μ) :
    IsMuEllipticWith (modelMuEllipticIntegrand μ : V → ℝ) μ
      (min (1 / 2) ((μ - 1) / 2)) (max 1 ((μ - 1) / 2)) := by
  set lam : ℝ := min (1 / 2) ((μ - 1) / 2)
  set Lam : ℝ := max 1 ((μ - 1) / 2)
  have hlam_pos : 0 < lam := lt_min (by norm_num) (by linarith)
  have hle : lam ≤ Lam :=
    (min_le_left _ _).trans ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans (le_max_left _ _))
  rw [isMuEllipticWith_iff]
  refine ⟨hμ, hlam_pos, hle, (contDiff_modelMuEllipticIntegrand μ).of_le (by simp),
    modelMuEllipticIntegrand_nonneg hμ, fun B A ↦ ?_⟩
  rw [modelMuEllipticIntegrand_hessian_eq μ B A]
  set s : ℝ := 1 + ‖B‖ ^ 2
  set u : ℝ := √s
  have hs_pos : 0 < s := by positivity
  have hu1 : 1 ≤ u := Real.one_le_sqrt.2 (by dsimp [s]; linarith [sq_nonneg ‖B‖])
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hu_sq : u ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hs_half : s ^ ((1 : ℝ) / 2) = u := (Real.sqrt_eq_rpow s).symm
  have hs_mu : s ^ (μ / 2) = u ^ μ := by
    rw [show u = s ^ ((1 : ℝ) / 2) from hs_half.symm, ← Real.rpow_mul hs_pos.le]
    congr 1; ring
  have hu_mu_pos : 0 < u ^ μ := Real.rpow_pos_of_pos hu_pos _
  set c_par : ℝ := (⟪B, A⟫ / u) ^ 2
  set c_perp : ℝ := ‖A‖ ^ 2 - c_par
  have hc_par_nn : 0 ≤ c_par := sq_nonneg _
  have hc_perp_nn : 0 ≤ c_perp := by
    dsimp [c_perp, c_par]
    rw [sub_nonneg, div_pow, div_le_iff₀ (sq_pos_of_pos hu_pos), hu_sq]
    have hcs : |⟪B, A⟫| ≤ ‖B‖ * ‖A‖ := abs_real_inner_le_norm B A
    have hcs2 : ⟪B, A⟫ ^ 2 ≤ ‖B‖ ^ 2 * ‖A‖ ^ 2 := by
      nlinarith [sq_abs ⟪B, A⟫, abs_nonneg ⟪B, A⟫, norm_nonneg B, norm_nonneg A]
    dsimp [s]
    nlinarith [sq_nonneg ‖A‖]
  have hσ'_lo : 1 / 2 ≤ 1 - 2⁻¹ * u ^ (1 - μ) := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hu1 (sub_neg.2 hμ).le
    linarith
  have hσ'_hi : 1 - 2⁻¹ * u ^ (1 - μ) ≤ 1 := by
    have := Real.rpow_pos_of_pos hu_pos (1 - μ)
    linarith
  have hu_le_umu : u ≤ u ^ μ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1 hμ.le
  have humu_eq : u ^ (-μ) = 1 / u ^ μ := by rw [Real.rpow_neg hu_pos.le, one_div]
  constructor
  · rw [hs_mu]
    have h1 : lam / u ^ μ ≤ (1 - 2⁻¹ * u ^ (1 - μ)) / u := by
      calc
        lam / u ^ μ ≤ (1 / 2) / u ^ μ :=
          div_le_div_of_nonneg_right (min_le_left _ _) hu_mu_pos.le
        _ ≤ (1 / 2) / u := div_le_div_of_nonneg_left (by norm_num) hu_pos hu_le_umu
        _ ≤ (1 - 2⁻¹ * u ^ (1 - μ)) / u := div_le_div_of_nonneg_right hσ'_lo hu_pos.le
    have h2 : lam / u ^ μ ≤ (μ - 1) / 2 * u ^ (-μ) := by
      rw [humu_eq, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right (min_le_right _ _) hu_mu_pos.le
    have hsplit : lam * ‖A‖ ^ 2 / u ^ μ = lam / u ^ μ * c_perp + lam / u ^ μ * c_par := by
      dsimp [c_perp]; ring
    rw [hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 hc_perp_nn)
      (mul_le_mul_of_nonneg_right h2 hc_par_nn)
  · rw [hs_half]
    have h1 : (1 - 2⁻¹ * u ^ (1 - μ)) / u ≤ Lam / u :=
      div_le_div_of_nonneg_right (hσ'_hi.trans (le_max_left _ _)) hu_pos.le
    have h2 : (μ - 1) / 2 * u ^ (-μ) ≤ Lam / u := by
      have hpow : u ^ (-μ) ≤ 1 / u := by
        simpa only [Real.rpow_neg_one, one_div] using
          Real.rpow_le_rpow_of_exponent_le hu1 (by linarith : -μ ≤ -1)
      calc
        (μ - 1) / 2 * u ^ (-μ) ≤ (μ - 1) / 2 * (1 / u) :=
          mul_le_mul_of_nonneg_left hpow (by linarith)
        _ = ((μ - 1) / 2) / u := by ring
        _ ≤ Lam / u := div_le_div_of_nonneg_right (le_max_right _ _) hu_pos.le
    have hsplit : Lam / u * c_perp + Lam / u * c_par = Lam * ‖A‖ ^ 2 / u := by
      dsimp [c_perp]; ring
    exact (add_le_add (mul_le_mul_of_nonneg_right h1 hc_perp_nn)
      (mul_le_mul_of_nonneg_right h2 hc_par_nn)).trans_eq hsplit

/-- **Subquadratic and quadratic specialization (`1 < μ ≤ 2`).** When `1 < μ ≤ 2`,
`TauCeti.modelMuEllipticIntegrand μ` satisfies `IsMuEllipticWith` with simplified constants
`lam = (μ - 1) / 2` and `Lam = 1`. -/
theorem isMuEllipticWith_modelMuEllipticIntegrand_of_le_two {μ : ℝ} (hμ₁ : 1 < μ) (hμ₂ : μ ≤ 2) :
    IsMuEllipticWith (modelMuEllipticIntegrand μ : V → ℝ) μ ((μ - 1) / 2) 1 := by
  have hmin : min (1 / 2) ((μ - 1) / 2) = (μ - 1) / 2 := min_eq_right (by linarith)
  have hmax : max 1 ((μ - 1) / 2) = 1 := max_eq_left (by linarith)
  simpa only [hmin, hmax] using isMuEllipticWith_modelMuEllipticIntegrand (V := V) hμ₁

/-- Every `TauCeti.modelMuEllipticIntegrand μ` with `1 < μ` is `μ`-elliptic on `V`. -/
theorem isMuElliptic_modelMuEllipticIntegrand {μ : ℝ} (hμ : 1 < μ) :
    IsMuElliptic (modelMuEllipticIntegrand μ : V → ℝ) μ :=
  (isMuEllipticWith_modelMuEllipticIntegrand hμ).isMuElliptic

/-- Global strict convexity of `TauCeti.modelMuEllipticIntegrand μ` for `1 < μ`. -/
theorem strictConvexOn_modelMuEllipticIntegrand {μ : ℝ} (hμ : 1 < μ) :
    StrictConvexOn ℝ univ (modelMuEllipticIntegrand μ : V → ℝ) :=
  (isMuEllipticWith_modelMuEllipticIntegrand hμ).strictConvexOn

/-- Global convexity of `TauCeti.modelMuEllipticIntegrand μ` for `1 < μ`. -/
theorem convexOn_modelMuEllipticIntegrand {μ : ℝ} (hμ : 1 < μ) :
    ConvexOn ℝ univ (modelMuEllipticIntegrand μ : V → ℝ) :=
  (isMuEllipticWith_modelMuEllipticIntegrand hμ).convexOn

private lemma modelMuEllipticProfile_lower_of_one_le {μ M u : ℝ} (hμ : 1 < μ) (hM : 1 ≤ M)
    (hu : 1 ≤ u) :
    (1 - 2⁻¹ * M ^ (1 - μ)) * (u - M) ≤ modelMuEllipticProfile μ u := by
  have hc_pos : 0 < 1 - 2⁻¹ * M ^ (1 - μ) := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hM (sub_neg.2 hμ).le
    linarith
  have hσM_nn : 0 ≤ modelMuEllipticProfile μ M := by
    have := (modelMuEllipticProfile_bounds hμ hM).1; linarith
  rcases le_or_gt M u with hMu | huM
  · have hsub : Ici M ⊆ Ioi 0 := fun x hx ↦ (lt_of_lt_of_le zero_lt_one hM).trans_le hx
    have hdiff : DifferentiableOn ℝ (modelMuEllipticProfile μ) (Ici M) :=
      (differentiableOn_modelMuEllipticProfile μ).mono hsub
    have hlo := (convex_Ici M).mul_sub_le_image_sub_of_le_deriv hdiff.continuousOn
      (hdiff.mono interior_subset) (C := 1 - 2⁻¹ * M ^ (1 - μ)) (fun x hx ↦ by
        have hxM : M ≤ x := interior_subset hx
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
        rw [deriv_modelMuEllipticProfile μ (hM_pos.trans_le hxM)]
        have hpow := Real.rpow_le_rpow_of_nonpos hM_pos hxM (sub_neg.2 hμ).le
        linarith) M (le_refl M) u hMu hMu
    linarith
  · have hneg : (1 - 2⁻¹ * M ^ (1 - μ)) * (u - M) < 0 := mul_neg_of_pos_of_neg hc_pos (by linarith)
    have hσu_nn : 0 ≤ modelMuEllipticProfile μ u := by
      have := (modelMuEllipticProfile_bounds hμ hu).1; linarith
    linarith

/-- **Exact recession norm of `TauCeti.modelMuEllipticIntegrand`.** For every `1 < μ` and `Z : V`,
the real-valued recession function of `modelMuEllipticIntegrand μ` equals `‖Z‖`. -/
@[simp] theorem realRecessionFun_modelMuEllipticIntegrand {μ : ℝ} (hμ : 1 < μ) (Z : V) :
    realRecessionFun (modelMuEllipticIntegrand μ : V → ℝ) Z = ‖Z‖ := by
  have hg := hasLinearGrowth_modelMuEllipticIntegrand (V := V) hμ
  have hconv := convexOn_modelMuEllipticIntegrand (V := V) hμ
  have hub : realRecessionFun (modelMuEllipticIntegrand μ : V → ℝ) Z ≤ ‖Z‖ := by
    simpa only [one_mul] using (hg.realRecessionFun_bounds hconv Z).2
  have hray := hg.tendsto_mul_inv_smul_realRecessionFun hconv Z
  have hM_bound : ∀ M : ℝ, 1 ≤ M →
      (1 - 2⁻¹ * M ^ (1 - μ)) * ‖Z‖ ≤ realRecessionFun (modelMuEllipticIntegrand μ : V → ℝ) Z := by
    intro M hM
    have hc_pos : 0 < 1 - 2⁻¹ * M ^ (1 - μ) := by
      have := Real.rpow_le_one_of_one_le_of_nonpos hM (sub_neg.2 hμ).le
      linarith
    have hlin : Tendsto (fun t : ℝ ↦ (1 - 2⁻¹ * M ^ (1 - μ)) * (‖Z‖ - t * M)) (𝓝[>] 0)
        (𝓝 ((1 - 2⁻¹ * M ^ (1 - μ)) * ‖Z‖)) := by
      have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
        tendsto_id
      simpa only [zero_mul, sub_zero] using
        tendsto_const_nhds.mul (tendsto_const_nhds.sub (ht0.mul tendsto_const_nhds))
    refine le_of_tendsto_of_tendsto hlin hray ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    set u : ℝ := √(1 + ‖t⁻¹ • Z‖ ^ 2)
    have hu1 : 1 ≤ u := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖t⁻¹ • Z‖])
    have hZ_le_tu : ‖Z‖ ≤ t * u := by
      have h1 : ‖t⁻¹ • Z‖ ≤ u := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 ht.le
      rwa [norm_smul, Real.norm_of_nonneg (inv_pos.2 ht).le, mul_inv_cancel_left₀ ht.ne'] at h2
    have hprof := modelMuEllipticProfile_lower_of_one_le hμ hM hu1
    have hmul := mul_le_mul_of_nonneg_left hprof ht.le
    rw [modelMuEllipticIntegrand_def]
    calc
      (1 - 2⁻¹ * M ^ (1 - μ)) * (‖Z‖ - t * M)
        ≤ (1 - 2⁻¹ * M ^ (1 - μ)) * (t * u - t * M) :=
          mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      _ = t * ((1 - 2⁻¹ * M ^ (1 - μ)) * (u - M)) := by ring
      _ ≤ t * modelMuEllipticProfile μ u := hmul
  have hM_tend : Tendsto (fun M : ℝ ↦ (1 - 2⁻¹ * M ^ (1 - μ)) * ‖Z‖) atTop (𝓝 ‖Z‖) := by
    have hrpow0 : Tendsto (fun M : ℝ ↦ M ^ (1 - μ)) atTop (𝓝 0) := by
      rw [show (1 - μ : ℝ) = -(μ - 1) by ring]
      exact tendsto_rpow_neg_atTop (sub_pos.2 hμ)
    simpa only [mul_zero, sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul hrpow0)).mul tendsto_const_nhds
  have hlb : ‖Z‖ ≤ realRecessionFun (modelMuEllipticIntegrand μ : V → ℝ) Z :=
    le_of_tendsto hM_tend (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
      exact hM_bound M hM)
  exact le_antisymm hub hlb

end ModelIntegrandEllipticity

/-! ### Sharpness against `areaTypeIntegrand 2` and subquadratic planar witnesses -/

section SharpnessAndWitnesses

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma radial_decay_not_muElliptic [Nontrivial V] {f : V → ℝ} {c μ : ℝ} (hc : 0 < c)
    (hμ : μ < 3)
    (hrad : ∀ u₀ : V, ‖u₀‖ = 1 → ∀ t : ℝ, 0 < t →
      fderiv ℝ (fderiv ℝ f) (t • u₀) u₀ u₀ = c / (1 + t ^ 2) ^ ((3 : ℝ) / 2)) :
    ¬ IsMuElliptic f μ := by
  rintro ⟨lam, Lam, hw⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let u₀ : V := (‖v‖⁻¹) • v
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hv_pos).le, inv_mul_cancel₀ hv_pos.ne']
  have h3μ : 0 < (3 - μ) / 2 := by linarith
  have hlam_pos : 0 < lam := hw.pos_lam
  let S : ℝ := (2 * c / lam) ^ (1 / ((3 - μ) / 2)) + 1
  have hS_gt1 : 1 < S := lt_add_of_pos_left 1 (by positivity)
  let t : ℝ := √S
  have ht_pos : 0 < t := Real.sqrt_pos.2 (zero_lt_one.trans hS_gt1)
  have ht_sq : t ^ 2 = S := Real.sq_sqrt (zero_lt_one.trans hS_gt1).le
  have hnorm_tu : ‖t • u₀‖ ^ 2 = S := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hu₀, mul_one, ht_sq]
  have hlow := hw.hessian_lower (t • u₀) u₀
  rw [hrad u₀ hu₀ t ht_pos, ht_sq, hu₀, one_pow, mul_one, hnorm_tu] at hlow
  have hden_pos : 0 < (1 + S) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hmul := mul_le_mul_of_nonneg_right hlow hden_pos.le
  rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
  have hquot : lam / (1 + S) ^ (μ / 2) * (1 + S) ^ ((3 : ℝ) / 2) =
      lam * (1 + S) ^ ((3 - μ) / 2) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub (by linarith : 0 < 1 + S)]
    congr 2; ring
  rw [hquot] at hmul
  have hpow_gt : 2 * c / lam < (1 + S) ^ ((3 - μ) / 2) := by
    have hbase : (2 * c / lam) ^ (1 / ((3 - μ) / 2)) < 1 + S := by dsimp [S]; linarith
    have h1 := Real.rpow_lt_rpow (by positivity) hbase h3μ
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h3μ.ne', Real.rpow_one] at h1
  have : 2 * c < lam * (1 + S) ^ ((3 - μ) / 2) := by
    have := (div_lt_iff₀ hlam_pos).1 hpow_gt
    linarith
  linarith

private lemma modelMuEllipticIntegrand_one_hessian_radial {u₀ : V} (hu₀ : ‖u₀‖ = 1) {t : ℝ}
    (ht : 0 < t) :
    fderiv ℝ (fderiv ℝ (modelMuEllipticIntegrand (V := V) 1)) (t • u₀) u₀ u₀ =
      (1 / 2) / (1 + t ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [modelMuEllipticIntegrand_hessian_eq 1 (t • u₀) u₀]
  have hnorm : ‖t • u₀‖ ^ 2 = t ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, hu₀, mul_one]
  have hinner : ⟪t • u₀, u₀⟫ = t := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
  rw [hnorm, hinner, hu₀, one_pow, show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, zero_div,
    zero_mul, zero_mul, add_zero]
  set s : ℝ := 1 + t ^ 2
  have hs_pos : 0 < s := by positivity
  have hu_pos : 0 < √s := Real.sqrt_pos.2 hs_pos
  have hu_sq : (√s) ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hs32 : s ^ ((3 : ℝ) / 2) = s * √s := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hs32]
  field_simp [hs_pos.ne', hu_pos.ne']
  rw [hu_sq]
  ring

/-- **Sharpness of the exponent `3` for `TauCeti.areaTypeIntegrand 2`.** On any nontrivial real
inner product space `V`, the minimal-surface integrand `√(1 + ‖Z‖ ^ 2)` is *not* `μ`-elliptic for
any `μ < 3` (in particular, it cannot witness subquadratic `μ`-ellipticity for `1 < μ < 2`). -/
theorem not_isMuElliptic_areaTypeIntegrand_two_of_lt_three [Nontrivial V] {μ : ℝ} (hμ : μ < 3) :
    ¬ IsMuElliptic (areaTypeIntegrand (V := V) 2) μ := by
  refine radial_decay_not_muElliptic zero_lt_one hμ fun u₀ hu₀ t ht ↦ ?_
  have heq : areaTypeIntegrand (V := V) 2 = fun x : V ↦ 2 * modelMuEllipticIntegrand 1 x - 1 := by
    ext x
    rw [areaTypeIntegrand_def, Real.rpow_two, ← Real.sqrt_eq_rpow, modelMuEllipticIntegrand_def,
      modelMuEllipticProfile_of_ne_two (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one]
    ring
  have hcd : ContDiff ℝ 2 (modelMuEllipticIntegrand 1 : V → ℝ) :=
    (contDiff_modelMuEllipticIntegrand 1).of_le (by simp)
  have hfd1 : fderiv ℝ (areaTypeIntegrand (V := V) 2) =
      fun x : V ↦ (2 : ℝ) • fderiv ℝ (modelMuEllipticIntegrand (V := V) 1) x := by
    ext x v
    rw [heq]
    have hd : DifferentiableAt ℝ (modelMuEllipticIntegrand (V := V) 1) x :=
      (hcd.differentiable (by norm_num)).differentiableAt
    have hder : HasFDerivAt (fun y : V ↦ 2 * modelMuEllipticIntegrand (V := V) 1 y - 1)
        ((2 : ℝ) • fderiv ℝ (modelMuEllipticIntegrand (V := V) 1) x) x := by
      simpa only [smul_eq_mul] using (hd.hasFDerivAt.fun_const_smul (2 : ℝ)).sub_const (1 : ℝ)
    rw [hder.fderiv]
  have hfd2 : fderiv ℝ (fderiv ℝ (areaTypeIntegrand (V := V) 2)) (t • u₀) =
      (2 : ℝ) • fderiv ℝ (fderiv ℝ (modelMuEllipticIntegrand (V := V) 1)) (t • u₀) := by
    rw [hfd1]
    have hfd_cd : ContDiff ℝ 1 (fderiv ℝ (modelMuEllipticIntegrand (V := V) 1)) :=
      ((contDiff_succ_iff_fderiv (n := 1)).1 hcd).2.2
    exact ((hfd_cd.differentiable (by norm_num)).differentiableAt.hasFDerivAt.fun_const_smul
      (2 : ℝ)).fderiv
  rw [hfd2, smul_apply, smul_apply, smul_eq_mul, modelMuEllipticIntegrand_one_hessian_radial hu₀ ht]
  ring

/-- **Sharpness at parameter `1` for `TauCeti.modelMuEllipticIntegrand 1`.** On any nontrivial real
inner product space `V`, `modelMuEllipticIntegrand 1` is not `μ`-elliptic for any `μ < 3`. -/
theorem not_isMuElliptic_modelMuEllipticIntegrand_one_of_lt_three [Nontrivial V] {μ : ℝ}
    (hμ : μ < 3) :
    ¬ IsMuElliptic (modelMuEllipticIntegrand (V := V) 1) μ :=
  radial_decay_not_muElliptic (c := 1 / 2) (by norm_num) hμ fun _ hu₀ _ ht ↦
    modelMuEllipticIntegrand_one_hessian_radial hu₀ ht

/-- **Planar subquadratic `(3 / 2)`-elliptic positive and negative witness suite on
`EuclideanSpace ℝ (Fin 2)`.** At the subquadratic exponent `3 / 2 ∈ Set.Ioo 1 2`,
`modelMuEllipticIntegrand (3 / 2)` is simultaneously `C^∞`, strictly convex, convex, of linear
growth with constants `(1 / 2, 1)`, of unit-norm recession, and `(3 / 2)`-elliptic with constants
`(1 / 4, 1)`, whereas `areaTypeIntegrand 2` is not `(3 / 2)`-elliptic and
`modelMuEllipticIntegrand 1` is neither `(3 / 2)`-elliptic nor `1`-elliptic. -/
theorem exists_subquadratic_muElliptic_euclidean_fin_two :
    let V := EuclideanSpace ℝ (Fin 2)
    ((3 : ℝ) / 2 ∈ Ioo 1 2) ∧
      ContDiff ℝ (⊤ : ℕ∞) (modelMuEllipticIntegrand (3 / 2) : V → ℝ) ∧
      StrictConvexOn ℝ univ (modelMuEllipticIntegrand (3 / 2) : V → ℝ) ∧
      ConvexOn ℝ univ (modelMuEllipticIntegrand (3 / 2) : V → ℝ) ∧
      HasLinearGrowth (modelMuEllipticIntegrand (3 / 2) : V → ℝ) (1 / 2) 1 ∧
      (∀ Z : V, realRecessionFun (modelMuEllipticIntegrand (3 / 2) : V → ℝ) Z = ‖Z‖) ∧
      IsMuEllipticWith (modelMuEllipticIntegrand (3 / 2) : V → ℝ) (3 / 2) (1 / 4) 1 ∧
      IsMuElliptic (modelMuEllipticIntegrand (3 / 2) : V → ℝ) (3 / 2) ∧
      ¬ IsMuElliptic (areaTypeIntegrand (V := V) 2) (3 / 2) ∧
      ¬ IsMuElliptic (modelMuEllipticIntegrand 1 : V → ℝ) (3 / 2) ∧
      ¬ IsMuElliptic (modelMuEllipticIntegrand 1 : V → ℝ) 1 := by
  intro V
  have hmem : (3 : ℝ) / 2 ∈ Ioo 1 2 := ⟨by norm_num, by norm_num⟩
  have hew : IsMuEllipticWith (modelMuEllipticIntegrand (3 / 2) : V → ℝ) (3 / 2) (1 / 4) 1 := by
    simpa only [show ((3 : ℝ) / 2 - 1) / 2 = 1 / 4 by norm_num] using
      isMuEllipticWith_modelMuEllipticIntegrand_of_le_two (V := V) hmem.1 hmem.2.le
  exact ⟨hmem, contDiff_modelMuEllipticIntegrand (3 / 2),
    strictConvexOn_modelMuEllipticIntegrand hmem.1, convexOn_modelMuEllipticIntegrand hmem.1,
    hasLinearGrowth_modelMuEllipticIntegrand hmem.1,
    realRecessionFun_modelMuEllipticIntegrand hmem.1, hew, hew.isMuElliptic,
    not_isMuElliptic_areaTypeIntegrand_two_of_lt_three (by norm_num),
    not_isMuElliptic_modelMuEllipticIntegrand_one_of_lt_three (by norm_num),
    not_isMuElliptic_of_le_one le_rfl⟩

end SharpnessAndWitnesses

end TauCeti
