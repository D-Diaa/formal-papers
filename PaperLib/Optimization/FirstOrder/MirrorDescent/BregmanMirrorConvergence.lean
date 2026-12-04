/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.FirstOrder.RelativeSmoothness
public import PaperLib.Optimization.Minimax.Extragradient
public import PaperLib.Optimization.MonotoneOperator.BregmanResolvent
public import PaperLib.Optimization.NaturalGradient.FenchelMirror
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Convex.Jensen

/-!
# Bregman Mirror Descent, Online Regret, and Relative-Smoothness Convergence

Canonical convergence theory for Bregman mirror descent, online mirror descent, and Bregman
proximal gradient (NoLips) on arbitrary real normed spaces `E` with dual norm `‖·‖` on
`StrongDual ℝ E`.

## Main declarations

- **Three-point identity and generalized Pythagorean inequality**:
  `Optimization.MirrorDescent.bregman_threePoint_identity`,
  `Optimization.MirrorDescent.bregman_threePoint_identity_of_hasFDerivAt`,
  `Optimization.MirrorDescent.bregman_threePoint_identity_inner`,
  `Optimization.MirrorDescent.bregman_threePoint_identity_bilin`,
  `Optimization.MirrorDescent.bregmanProjection`,
  `Optimization.MirrorDescent.bregman_generalized_pythagorean`,
  `Optimization.MirrorDescent.bregman_generalized_pythagorean_bregmanProjection`.
- **Composite three-point and one-step mirror-descent inequalities**:
  `Optimization.MirrorDescent.bregman_threePoint_prox_ineq`,
  `Optimization.MirrorDescent.IsProxMirrorStep`,
  `Optimization.MirrorDescent.proxMirrorStep_oneStep_ineq`,
  `Optimization.MirrorDescent.proxMirrorStep_oneStep_ineq_div`.
- **Online mirror descent regret and deterministic subgradient convergence**:
  `Optimization.MirrorDescent.onlineMirrorDescent_linear_regret_le`,
  `Optimization.MirrorDescent.onlineMirrorDescent_regret_le`,
  `Optimization.MirrorDescent.onlineMirrorDescent_regret_sqrt_le`,
  `Optimization.MirrorDescent.subgradMirrorDescent_avg_rate_of_step`,
  `Optimization.MirrorDescent.subgradMirrorDescent_avg_rate`,
  `Optimization.MirrorDescent.subgradMirrorDescent_avg_rate_of_bound`.
- **Bauschke–Bolte–Teboulle–Lu relative smoothness and relative strong convexity**:
  `Optimization.MirrorDescent.IsRelativelySmooth`,
  `Optimization.MirrorDescent.IsRelativelyStronglyConvex`,
  `Optimization.MirrorDescent.isRelativelySmooth_iff_isRelativelySmoothOn`,
  `Optimization.MirrorDescent.isRelativelySmooth_iff_bregman_le`,
  `Optimization.MirrorDescent.isRelativelyStronglyConvex_iff_bregman_ge`,
  `Optimization.MirrorDescent.IsBregmanProxGradStep`,
  `Optimization.MirrorDescent.bregmanProxGrad_oneStep_descent`,
  `Optimization.MirrorDescent.bregmanProxGrad_monotone`,
  `Optimization.MirrorDescent.relSmooth_bregmanProxGrad_invT_rate`,
  `Optimization.MirrorDescent.relStrongConvex_linear_rate`,
  `Optimization.MirrorDescent.relStrongConvex_obj_linear_rate`.
- **Positive and sharpness witnesses**:
  `Optimization.MirrorDescent.isRelativelySmooth_half_norm_sq`,
  `Optimization.MirrorDescent.isRelativelyStronglyConvex_half_norm_sq`,
  `Optimization.MirrorDescent.exists_relSmooth_quartic_witness`,
  `Optimization.MirrorDescent.not_isRelativelyStronglyConvex_half_sq_of_gt`,
  `Optimization.MirrorDescent.exists_bregmanProxGrad_linear_rate_sharp_witness`,
  `Optimization.MirrorDescent.exists_proxMirrorStep_nontrivial_witness`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace BigOperators

namespace Optimization.MirrorDescent

/-! ### Bregman Three-Point Identity and Generalized Pythagorean Inequality -/

section ThreePointPythagorean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bregman three-point identity**: for any potential `h : E → ℝ` on a real normed vector space
and any three points `z, x, xNext : E`,
`D_h(z, x) - D_h(z, xNext) - D_h(xNext, x) = (fderiv ℝ h xNext - fderiv ℝ h x) (z - xNext)`. -/
theorem bregman_threePoint_identity (h : E → ℝ) (z x xNext : E) :
    bregmanDivergence h z x - bregmanDivergence h z xNext - bregmanDivergence h xNext x =
      (fderiv ℝ h xNext - fderiv ℝ h x) (z - xNext) := by
  linarith [bregmanDivergence_three_point h z xNext x]

/-- Fréchet-derivative form of `bregman_threePoint_identity` with explicit derivatives
`h'x` at `x` and `h'next` at `xNext`. -/
theorem bregman_threePoint_identity_of_hasFDerivAt {h : E → ℝ} {h'x h'next : StrongDual ℝ E}
    {x xNext : E} (hx : HasFDerivAt h h'x x) (hnext : HasFDerivAt h h'next xNext) (z : E) :
    bregmanDivergence h z x - bregmanDivergence h z xNext - bregmanDivergence h xNext x =
      (h'next - h'x) (z - xNext) := by
  rw [bregman_threePoint_identity, hx.fderiv, hnext.fderiv]

/-- Hilbert-space inner-product form of the Bregman three-point identity:
`D_h(z, x) - D_h(z, xNext) - D_h(xNext, x) = ⟪gradient h xNext - gradient h x, z - xNext⟫_ℝ`. -/
theorem bregman_threePoint_identity_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {h : H → ℝ} {x xNext : H}
    (hx : DifferentiableAt ℝ h x) (hnext : DifferentiableAt ℝ h xNext) (z : H) :
    bregmanDivergence h z x - bregmanDivergence h z xNext - bregmanDivergence h xNext x =
      ⟪gradient h xNext - gradient h x, z - xNext⟫_ℝ := by
  rw [bregman_threePoint_identity_of_hasFDerivAt hx.hasGradientAt.hasFDerivAt
    hnext.hasGradientAt.hasFDerivAt]
  simp only [sub_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left]

/-- Continuous bilinear pairing form of the Bregman three-point identity for
`Optimization.bregmanDiv` from `FenchelMirror`. -/
theorem bregman_threePoint_identity_bilin {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : X →L[ℝ] Y →L[ℝ] ℝ) (Φ : X → ℝ)
    (gradPhi : X → Y) (z x xNext : X) :
    Optimization.bregmanDiv B Φ gradPhi z x - Optimization.bregmanDiv B Φ gradPhi z xNext -
        Optimization.bregmanDiv B Φ gradPhi xNext x =
      B (z - xNext) (gradPhi xNext - gradPhi x) := by
  simp only [Optimization.bregmanDiv_def, map_sub, sub_apply]
  have hsub : B (z - x) (gradPhi x) - B (xNext - x) (gradPhi x) = B (z - xNext) (gradPhi x) := by
    rw [← sub_apply, ← map_sub]
    congr 1
    abel_nf
  linarith

/-- The Bregman projection `P_C^h(x) ∈ argmin_{u ∈ C} D_h(u, x)` onto a set `C : Set E`,
implemented via `Optimization.bregmanProx C h 0 1 x`. -/
noncomputable def bregmanProjection (C : Set E) (h : E → ℝ) (x : E) : E :=
  Optimization.bregmanProx C h 0 1 x

/-- Definitional unfolding of `bregmanProjection`. -/
theorem bregmanProjection_def (C : Set E) (h : E → ℝ) (x : E) :
    bregmanProjection C h x = Optimization.bregmanProx C h 0 1 x := by
  rw [bregmanProjection]

/-- Membership of `bregmanProjection C h x` in `C` when `C` is nonempty and compact, and `h` is
continuous on `C`. -/
theorem bregmanProjection_mem {C : Set E} {h : E → ℝ} (hcomp : IsCompact C) (hne : C.Nonempty)
    (hcont : ContinuousOn h C) (x : E) :
    bregmanProjection C h x ∈ C :=
  Optimization.bregmanProx_mem 0 1 x hcomp hne hcont

/-- Minimality of `bregmanProjection C h x` for `u ↦ bregmanDivergence h u x` on `C`. -/
theorem isMinOn_bregmanProjection {C : Set E} {h : E → ℝ} (hcomp : IsCompact C) (hne : C.Nonempty)
    (hcont : ContinuousOn h C) (x : E) :
    IsMinOn (fun u ↦ bregmanDivergence h u x) C (bregmanProjection C h x) := by
  have hmin := Optimization.isMinOn_bregmanProx 0 1 x hcomp hne hcont
  have hfun : Optimization.bregmanProxObj h 0 1 x = fun u ↦ bregmanDivergence h u x := by
    ext u
    simp [Optimization.bregmanProxObj_def]
  rw [bregmanProjection_def, ← hfun]
  exact hmin

/-- Uniqueness characterization of `bregmanProjection C h x` when `h` is `μ`-strongly convex on `C`
with `0 < μ`. -/
theorem bregmanProjection_eq_of_isMinOn {C : Set E} {h : E → ℝ} {μ : ℝ}
    (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) {x xProj : E} (hxProj : xProj ∈ C)
    (hmin : IsMinOn (fun u ↦ bregmanDivergence h u x) C xProj) :
    bregmanProjection C h x = xProj := by
  rw [bregmanProjection_def]
  have hfun : Optimization.bregmanProxObj h 0 1 x = fun u ↦ bregmanDivergence h u x := by
    ext u
    simp [Optimization.bregmanProxObj_def]
  exact Optimization.bregmanProx_eq_of_isMinOn hstrong hμ zero_lt_one hxProj (hfun ▸ hmin)

/-- **Generalized Pythagorean inequality for Bregman projections**: if `h` is convex on `C`,
`xProj ∈ C` minimizes `u ↦ D_h(u, x)` over `C`, `h` is Fréchet differentiable at `xProj`,
and `z ∈ C`, then `D_h(z, xProj) + D_h(xProj, x) ≤ D_h(z, x)`. -/
theorem bregman_generalized_pythagorean {C : Set E} {h : E → ℝ} {x xProj z : E}
    (hh : ConvexOn ℝ C h) (hxProj : xProj ∈ C) (hz : z ∈ C)
    (hmin : IsMinOn (fun u ↦ bregmanDivergence h u x) C xProj)
    (hdiff : DifferentiableAt ℝ h xProj) :
    bregmanDivergence h z xProj + bregmanDivergence h xProj x ≤ bregmanDivergence h z x := by
  have hfun : Optimization.bregmanProxObj h 0 1 x = fun u ↦ bregmanDivergence h u x := by
    ext u
    simp [Optimization.bregmanProxObj_def]
  have h3 := Optimization.bregman_three_point_prox_le hh zero_le_one hxProj hz (hfun ▸ hmin) hdiff
  simp only [zero_apply, one_mul] at h3
  linarith

/-- Generalized Pythagorean inequality stated directly for `bregmanProjection C h x`. -/
theorem bregman_generalized_pythagorean_bregmanProjection {C : Set E} {h : E → ℝ}
    (hcomp : IsCompact C) (hne : C.Nonempty) (hcont : ContinuousOn h C) (hh : ConvexOn ℝ C h)
    {x z : E} (hz : z ∈ C) (hdiff : DifferentiableAt ℝ h (bregmanProjection C h x)) :
    bregmanDivergence h z (bregmanProjection C h x) +
        bregmanDivergence h (bregmanProjection C h x) x ≤
      bregmanDivergence h z x :=
  bregman_generalized_pythagorean hh (bregmanProjection_mem hcomp hne hcont x) hz
    (isMinOn_bregmanProjection hcomp hne hcont x) hdiff

end ThreePointPythagorean

/-! ### Composite Three-Point Inequality and One-Step Mirror-Descent Inequality -/

section OneStepMirror

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Composite Bregman three-point proximal inequality** (Chen–Teboulle / Tseng):
for a convex function `ψ : E → ℝ` on a convex set `C`, a potential `h : E → ℝ` Fréchet
differentiable at `xNext ∈ C`, and a weight `α : ℝ`, if `xNext` minimizes
`u ↦ ψ u + α * D_h(u, x)` over `C`, then for every `z ∈ C`,
`ψ xNext - ψ z ≤ α * (D_h(z, x) - D_h(z, xNext) - D_h(xNext, x))`. -/
theorem bregman_threePoint_prox_ineq {C : Set E} {h ψ : E → ℝ} {α : ℝ} {x xNext z : E}
    (hψ : ConvexOn ℝ C ψ) (hxNext : xNext ∈ C) (hz : z ∈ C)
    (hmin : IsMinOn (fun u ↦ ψ u + α * bregmanDivergence h u x) C xNext)
    (hdiff : DifferentiableAt ℝ h xNext) :
    ψ xNext - ψ z ≤
      α * (bregmanDivergence h z x - bregmanDivergence h z xNext -
        bregmanDivergence h xNext x) := by
  let D : E → ℝ := fun u ↦ bregmanDivergence h u x
  have hD_deriv : HasFDerivAt D (fderiv ℝ h xNext - fderiv ℝ h x) xNext := by
    have h0 := Optimization.hasFDerivAt_bregmanProxObj 0 1 x hdiff.hasFDerivAt
    have hfun : Optimization.bregmanProxObj h 0 1 x = D := by
      ext u
      simp [D, Optimization.bregmanProxObj_def]
    simpa only [hfun, zero_add, one_smul] using h0
  let φ : ℝ → ℝ := fun t ↦ D (xNext + t • (z - xNext))
  have hφ_deriv : HasDerivAt φ ((fderiv ℝ h xNext - fderiv ℝ h x) (z - xNext)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ xNext + t • (z - xNext)) (z - xNext) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - xNext)).const_add xNext
    have hD0 : HasFDerivAt D (fderiv ℝ h xNext - fderiv ℝ h x)
        (xNext + (0 : ℝ) • (z - xNext)) := by
      simpa using hD_deriv
    exact hD0.comp_hasDerivAt (0 : ℝ) hline
  have hslope : Tendsto (fun t : ℝ ↦ α * slope φ 0 t) (𝓝[>] (0 : ℝ))
      (𝓝 (α * (fderiv ℝ h xNext - fderiv ℝ h x) (z - xNext))) := by
    have htend : Tendsto (slope φ 0) (𝓝[>] (0 : ℝ))
        (𝓝 ((fderiv ℝ h xNext - fderiv ℝ h x) (z - xNext))) :=
      hφ_deriv.tendsto_slope.mono_left
        (tendsto_nhdsWithin_mono_left (fun _ ht ↦ ne_of_gt ht) tendsto_id)
    exact htend.const_mul α
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ψ xNext - ψ z ≤ α * slope φ 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : xNext + t • (z - xNext) = (1 - t) • xNext + t • z := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hmem : xNext + t • (z - xNext) ∈ C := by
      rw [hpt]
      exact hψ.1 hxNext hz (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hopt : ψ xNext + α * D xNext ≤ ψ (xNext + t • (z - xNext)) +
        α * D (xNext + t • (z - xNext)) := hmin hmem
    have hconv_t : ψ (xNext + t • (z - xNext)) ≤ (1 - t) * ψ xNext + t * ψ z := by
      rw [hpt]
      simpa only [smul_eq_mul] using
        hψ.2 hxNext hz (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hphi0 : φ 0 = D xNext := by simp [φ]
    rw [slope_def_field, sub_zero, hphi0]
    have hmul : t * (ψ xNext - ψ z) ≤ α * (φ t - D xNext) := by
      have : ψ (xNext + t • (z - xNext)) - ψ xNext ≤ t * (ψ z - ψ xNext) := by linarith
      dsimp only [φ]
      linarith
    have hdiv := (le_div_iff₀' ht.1).mpr hmul
    simpa [mul_div_assoc] using hdiv
  have hlim := ge_of_tendsto hslope hev
  rwa [← bregman_threePoint_identity h z x xNext] at hlim

/-- Predicate asserting that `xNext ∈ C` is a Bregman proximal mirror-descent update from `x`
with stepsize `η` and dual subgradient `g : StrongDual ℝ E`:
`xNext ∈ argmin_{u ∈ C} { η * g u + D_h(u, x) }`. -/
def IsProxMirrorStep (C : Set E) (h : E → ℝ) (η : ℝ) (x : E) (g : StrongDual ℝ E)
    (xNext : E) : Prop :=
  xNext ∈ C ∧ IsMinOn (fun u ↦ η * g u + bregmanDivergence h u x) C xNext

/-- Definitional unfolding of `IsProxMirrorStep`. -/
theorem isProxMirrorStep_def (C : Set E) (h : E → ℝ) (η : ℝ) (x : E) (g : StrongDual ℝ E)
    (xNext : E) :
    IsProxMirrorStep C h η x g xNext =
      (xNext ∈ C ∧ IsMinOn (fun u ↦ η * g u + bregmanDivergence h u x) C xNext) := by
  rw [IsProxMirrorStep]

/-- `simp`-normal equivalence for `IsProxMirrorStep`. -/
@[simp, grind =]
theorem isProxMirrorStep_iff {C : Set E} {h : E → ℝ} {η : ℝ} {x : E} {g : StrongDual ℝ E}
    {xNext : E} :
    IsProxMirrorStep C h η x g xNext ↔
      xNext ∈ C ∧ IsMinOn (fun u ↦ η * g u + bregmanDivergence h u x) C xNext := by
  rw [IsProxMirrorStep]

/-- Equivalence between `IsProxMirrorStep` and minimizing `Optimization.bregmanProxObj`. -/
theorem isProxMirrorStep_iff_bregmanProxObj {C : Set E} {h : E → ℝ} {η : ℝ} {x : E}
    {g : StrongDual ℝ E} {xNext : E} :
    IsProxMirrorStep C h η x g xNext ↔
      xNext ∈ C ∧ IsMinOn (Optimization.bregmanProxObj h (η • g) 1 x) C xNext := by
  rw [isProxMirrorStep_iff]
  have hfun : Optimization.bregmanProxObj h (η • g) 1 x =
      fun u ↦ η * g u + bregmanDivergence h u x := by
    ext u
    simp [Optimization.bregmanProxObj_def]
  rw [hfun]

/-- **Unified one-step mirror-descent inequality in arbitrary dual norms**:
for a `μ`-strongly convex distance-generating potential `h` on `C` (`0 < μ`), stepsize `η > 0`,
and dual vector `g : StrongDual ℝ E`, if `xNext` satisfies `IsProxMirrorStep C h η x g xNext`
with `x ∈ C`, `z ∈ C`, and `h` Fréchet differentiable at `x` and `xNext`, then
`η * g (x - z) ≤ D_h(z, x) - D_h(z, xNext) + η ^ 2 * ‖g‖ ^ 2 / (2 * μ)`. -/
theorem proxMirrorStep_oneStep_ineq {C : Set E} {h : E → ℝ} {μ η : ℝ} {x xNext z : E}
    {g : StrongDual ℝ E} (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hη : 0 < η)
    (hx : x ∈ C) (hz : z ∈ C) (hstep : IsProxMirrorStep C h η x g xNext)
    (hdiff_x : DifferentiableAt ℝ h x) (hdiff_next : DifferentiableAt ℝ h xNext) :
    η * g (x - z) ≤
      bregmanDivergence h z x - bregmanDivergence h z xNext +
        η ^ 2 * ‖g‖ ^ 2 / (2 * μ) := by
  have hstep' := isProxMirrorStep_iff_bregmanProxObj.mp hstep
  have hbase := Optimization.bregman_prox_mirror_step_le hstrong hμ zero_lt_one hstep'.1 hx hz
    hstep'.2 hdiff_next hdiff_x
  simp only [smul_apply, smul_eq_mul, one_mul, mul_one, norm_smul, Real.norm_eq_abs,
    abs_of_pos hη, mul_pow] at hbase
  exact hbase

/-- Divided-by-`η` form of the one-step mirror-descent inequality:
`g (x - z) ≤ (D_h(z, x) - D_h(z, xNext)) / η + η * ‖g‖ ^ 2 / (2 * μ)`. -/
theorem proxMirrorStep_oneStep_ineq_div {C : Set E} {h : E → ℝ} {μ η : ℝ} {x xNext z : E}
    {g : StrongDual ℝ E} (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hη : 0 < η)
    (hx : x ∈ C) (hz : z ∈ C) (hstep : IsProxMirrorStep C h η x g xNext)
    (hdiff_x : DifferentiableAt ℝ h x) (hdiff_next : DifferentiableAt ℝ h xNext) :
    g (x - z) ≤
      (bregmanDivergence h z x - bregmanDivergence h z xNext) / η +
        η * ‖g‖ ^ 2 / (2 * μ) := by
  have h1 := proxMirrorStep_oneStep_ineq hstrong hμ hη hx hz hstep hdiff_x hdiff_next
  have hdiv := (le_div_iff₀' hη).mpr h1
  calc
    g (x - z) ≤
        (bregmanDivergence h z x - bregmanDivergence h z xNext +
          η ^ 2 * ‖g‖ ^ 2 / (2 * μ)) / η := hdiv
    _ = (bregmanDivergence h z x - bregmanDivergence h z xNext) / η +
          η * ‖g‖ ^ 2 / (2 * μ) := by
      field_simp [hη.ne', hμ.ne']

end OneStepMirror

/-! ### Online Mirror Descent Regret and Deterministic Subgradient Convergence -/

section OnlineAndSubgradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Online mirror descent linear-loss regret bound**: for a `μ`-strongly convex potential `h`
on `C` (`0 < μ`), constant stepsize `η > 0`, and mirror-descent iterates `x : ℕ → E` with
dual vectors `g : ℕ → StrongDual ℝ E`,
`∑ t < T, g t (x t - z) ≤ D_h(z, x 0) / η + (η / (2 * μ)) * ∑ t < T, ‖g t‖ ^ 2`. -/
theorem onlineMirrorDescent_linear_regret_le {C : Set E} {h : E → ℝ} {μ η : ℝ}
    {x : ℕ → E} {g : ℕ → StrongDual ℝ E} {z : E} (T : ℕ)
    (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hη : 0 < η) (hz : z ∈ C)
    (hx_mem : ∀ t ≤ T, x t ∈ C) (hdiff : ∀ t ≤ T, DifferentiableAt ℝ h (x t))
    (hstep : ∀ t < T, IsProxMirrorStep C h η (x t) (g t) (x (t + 1))) :
    ∑ t ∈ Finset.range T, g t (x t - z) ≤
      bregmanDivergence h z (x 0) / η +
        (η / (2 * μ)) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
  have hstep_sum :
      ∑ t ∈ Finset.range T, g t (x t - z) ≤
        ∑ t ∈ Finset.range T,
          ((bregmanDivergence h z (x t) - bregmanDivergence h z (x (t + 1))) / η +
            η * ‖g t‖ ^ 2 / (2 * μ)) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htT : t < T := Finset.mem_range.mp ht
    exact proxMirrorStep_oneStep_ineq_div hstrong hμ hη (hx_mem t htT.le) hz (hstep t htT)
      (hdiff t htT.le) (hdiff (t + 1) htT)
  have htele :
      ∑ t ∈ Finset.range T, (bregmanDivergence h z (x t) - bregmanDivergence h z (x (t + 1))) / η =
        (bregmanDivergence h z (x 0) - bregmanDivergence h z (x T)) / η := by
    rw [← Finset.sum_div, Finset.sum_range_sub' (fun t ↦ bregmanDivergence h z (x t)) T]
  have hD_nonneg : 0 ≤ bregmanDivergence h z (x T) := by
    have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq hstrong hz (hx_mem T le_rfl)
      (hdiff T le_rfl)
    exact le_trans (by positivity) hq
  have hnorm_sum :
      ∑ t ∈ Finset.range T, η * ‖g t‖ ^ 2 / (2 * μ) =
        (η / (2 * μ)) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [Finset.sum_add_distrib, htele, hnorm_sum] at hstep_sum
  have hdrop : (bregmanDivergence h z (x 0) - bregmanDivergence h z (x T)) / η ≤
      bregmanDivergence h z (x 0) / η :=
    div_le_div_of_nonneg_right (sub_le_self _ hD_nonneg) hη.le
  linarith

/-- **Online mirror descent static regret bound**: for losses `f : ℕ → E → ℝ` admitting
subgradients `g t` at `x t` with uniform dual-norm bound `‖g t‖ ≤ G`,
`∑ t < T, (f t (x t) - f t z) ≤ D_h(z, x 0) / η + η * T * G ^ 2 / (2 * μ)`. -/
theorem onlineMirrorDescent_regret_le {C : Set E} {h : E → ℝ} {μ η G : ℝ}
    {f : ℕ → E → ℝ} {x : ℕ → E} {g : ℕ → StrongDual ℝ E} {z : E} (T : ℕ)
    (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hη : 0 < η) (hz : z ∈ C)
    (hx_mem : ∀ t ≤ T, x t ∈ C) (hdiff : ∀ t ≤ T, DifferentiableAt ℝ h (x t))
    (hstep : ∀ t < T, IsProxMirrorStep C h η (x t) (g t) (x (t + 1)))
    (hsub : ∀ t < T, f t (x t) - f t z ≤ g t (x t - z))
    (hgnorm : ∀ t < T, ‖g t‖ ≤ G) :
    ∑ t ∈ Finset.range T, (f t (x t) - f t z) ≤
      bregmanDivergence h z (x 0) / η + η * (T : ℝ) * G ^ 2 / (2 * μ) := by
  have h1 : ∑ t ∈ Finset.range T, (f t (x t) - f t z) ≤
      ∑ t ∈ Finset.range T, g t (x t - z) :=
    Finset.sum_le_sum fun t ht ↦ hsub t (Finset.mem_range.mp ht)
  have h2 := onlineMirrorDescent_linear_regret_le T hstrong hμ hη hz hx_mem hdiff hstep
  have h3 : ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ (T : ℝ) * G ^ 2 := by
    calc
      ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ ∑ _t ∈ Finset.range T, G ^ 2 :=
        Finset.sum_le_sum fun t ht ↦
          pow_le_pow_left₀ (norm_nonneg _) (hgnorm t (Finset.mem_range.mp ht)) 2
      _ = (T : ℝ) * G ^ 2 := by simp
  have h4 : (η / (2 * μ)) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤
      η * (T : ℝ) * G ^ 2 / (2 * μ) := by
    have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ η / (2 * μ))
    simpa only [div_mul_eq_mul_div, mul_assoc] using hmul
  linarith

private lemma opt_step_balance {R T G μ : ℝ} (hR : 0 < R) (hT : 0 < T) (hG : 0 < G) (hμ : 0 < μ) :
    R / Real.sqrt (2 * μ * R / (T * G ^ 2)) +
        Real.sqrt (2 * μ * R / (T * G ^ 2)) * T * G ^ 2 / (2 * μ) =
      G * Real.sqrt (2 * R * T / μ) := by
  set η : ℝ := Real.sqrt (2 * μ * R / (T * G ^ 2))
  have harg : 0 < 2 * μ * R / (T * G ^ 2) := by positivity
  have hη : 0 < η := Real.sqrt_pos.mpr harg
  have hη_sq : η ^ 2 = 2 * μ * R / (T * G ^ 2) := Real.sq_sqrt harg.le
  have hlhs_nonneg : 0 ≤ R / η + η * T * G ^ 2 / (2 * μ) := by positivity
  have hrhs_nonneg : 0 ≤ G * Real.sqrt (2 * R * T / μ) := by positivity
  have hsq : (R / η + η * T * G ^ 2 / (2 * μ)) ^ 2 = (G * Real.sqrt (2 * R * T / μ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * R * T / μ)]
    have h1 : (R / η + η * T * G ^ 2 / (2 * μ)) ^ 2 =
        R ^ 2 / η ^ 2 + R * T * G ^ 2 / μ + η ^ 2 * T ^ 2 * G ^ 4 / (4 * μ ^ 2) := by
      field_simp [hη.ne', hμ.ne']
      ring
    rw [h1, hη_sq]
    field_simp [hR.ne', hT.ne', hG.ne', hμ.ne']
    ring
  nlinarith

private lemma opt_step_avg_balance {R T G μ : ℝ} (hR : 0 < R) (hT : 0 < T) (hG : 0 < G)
    (hμ : 0 < μ) :
    R / (Real.sqrt (2 * μ * R / (T * G ^ 2)) * T) +
        Real.sqrt (2 * μ * R / (T * G ^ 2)) * G ^ 2 / (2 * μ) =
      G * Real.sqrt (2 * R / (μ * T)) := by
  set η : ℝ := Real.sqrt (2 * μ * R / (T * G ^ 2))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hbal := opt_step_balance hR hT hG hμ
  have hsq : Real.sqrt (2 * R * T / μ) / T = Real.sqrt (2 * R / (μ * T)) := by
    have h1 : (Real.sqrt (2 * R * T / μ) / T) ^ 2 = (Real.sqrt (2 * R / (μ * T))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hT.ne', hμ.ne']
    have hnn1 : 0 ≤ Real.sqrt (2 * R * T / μ) / T := by positivity
    have hnn2 : 0 ≤ Real.sqrt (2 * R / (μ * T)) := by positivity
    nlinarith
  have hscale : T⁻¹ * (R / η + η * T * G ^ 2 / (2 * μ)) =
      R / (η * T) + η * G ^ 2 / (2 * μ) := by
    field_simp [hT.ne', hη.ne', hμ.ne']
  calc
    R / (η * T) + η * G ^ 2 / (2 * μ)
        = T⁻¹ * (R / η + η * T * G ^ 2 / (2 * μ)) := hscale.symm
    _ = T⁻¹ * (G * Real.sqrt (2 * R * T / μ)) := by rw [hbal]
    _ = G * (Real.sqrt (2 * R * T / μ) / T) := by ring
    _ = G * Real.sqrt (2 * R / (μ * T)) := by rw [hsq]

/-- **Online mirror descent `O(√T)` static regret bound** with the tuned constant stepsize
`η = √(2 μ R / (T G ^ 2))`:
`∑ t < T, (f t (x t) - f t z) ≤ G * √(2 R T / μ)`. -/
theorem onlineMirrorDescent_regret_sqrt_le {C : Set E} {h : E → ℝ} {μ R G : ℝ}
    {f : ℕ → E → ℝ} {x : ℕ → E} {g : ℕ → StrongDual ℝ E} {z : E} {T : ℕ}
    (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hR : 0 < R) (hG : 0 < G) (hT : 1 ≤ T)
    (hz : z ∈ C) (hD_le : bregmanDivergence h z (x 0) ≤ R)
    (hx_mem : ∀ t ≤ T, x t ∈ C) (hdiff : ∀ t ≤ T, DifferentiableAt ℝ h (x t))
    (hstep : ∀ t < T, IsProxMirrorStep C h (Real.sqrt (2 * μ * R / ((T : ℝ) * G ^ 2)))
      (x t) (g t) (x (t + 1)))
    (hsub : ∀ t < T, f t (x t) - f t z ≤ g t (x t - z))
    (hgnorm : ∀ t < T, ‖g t‖ ≤ G) :
    ∑ t ∈ Finset.range T, (f t (x t) - f t z) ≤ G * Real.sqrt (2 * R * (T : ℝ) / μ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set η : ℝ := Real.sqrt (2 * μ * R / ((T : ℝ) * G ^ 2))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hreg := onlineMirrorDescent_regret_le T hstrong hμ hη hz hx_mem hdiff hstep hsub hgnorm
  have hD : bregmanDivergence h z (x 0) / η ≤ R / η :=
    div_le_div_of_nonneg_right hD_le hη.le
  have hbal := opt_step_balance hR hT_pos hG hμ
  linarith

/-- **Deterministic subgradient mirror descent convergence** for an arbitrary constant stepsize
`η > 0`: for convex `f` on convex `C` with subgradients `g t` bounded in dual norm by `G`,
`f (ergodicAvg x T) - f xStar ≤ D_h(xStar, x 0) / (η * T) + η * G ^ 2 / (2 * μ)`. -/
theorem subgradMirrorDescent_avg_rate_of_step {C : Set E} {h f : E → ℝ} {μ η G : ℝ}
    {x : ℕ → E} {g : ℕ → StrongDual ℝ E} {xStar : E} {T : ℕ}
    (hf : ConvexOn ℝ C f) (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hη : 0 < η)
    (hT : 1 ≤ T) (hxStar : xStar ∈ C)
    (hx_mem : ∀ t ≤ T, x t ∈ C) (hdiff : ∀ t ≤ T, DifferentiableAt ℝ h (x t))
    (hstep : ∀ t < T, IsProxMirrorStep C h η (x t) (g t) (x (t + 1)))
    (hsub : ∀ t < T, f (x t) - f xStar ≤ g t (x t - xStar))
    (hgnorm : ∀ t < T, ‖g t‖ ≤ G) :
    f (Optimization.ergodicAvg x T) - f xStar ≤
      bregmanDivergence h xStar (x 0) / (η * (T : ℝ)) + η * G ^ 2 / (2 * μ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hjensen : f (Optimization.ergodicAvg x T) ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (x t) := by
    rw [Optimization.ergodicAvg_def, Finset.smul_sum]
    have hsum_w : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
      simp [hT_pos.ne']
    have hj := hf.map_sum_le (t := Finset.range T) (w := fun _ ↦ (T : ℝ)⁻¹) (p := x)
      (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hsum_w
      (fun t ht ↦ hx_mem t (Finset.mem_range.mp ht).le)
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hj
  have havg_sub : f (Optimization.ergodicAvg x T) - f xStar ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (f (x t) - f xStar) := by
    have hconst : (T : ℝ)⁻¹ * ∑ _t ∈ Finset.range T, f xStar = f xStar := by
      simp [hT_pos.ne']
    rw [Finset.sum_sub_distrib, mul_sub, hconst]
    linarith
  have hreg := onlineMirrorDescent_regret_le (f := fun _ ↦ f) T hstrong hμ hη hxStar hx_mem
    hdiff hstep hsub hgnorm
  have hscaled := mul_le_mul_of_nonneg_left hreg (inv_nonneg.mpr hT_pos.le)
  have hsimp :
      (T : ℝ)⁻¹ * (bregmanDivergence h xStar (x 0) / η + η * (T : ℝ) * G ^ 2 / (2 * μ)) =
        bregmanDivergence h xStar (x 0) / (η * (T : ℝ)) + η * G ^ 2 / (2 * μ) := by
    field_simp [hT_pos.ne', hη.ne', hμ.ne']
  linarith

/-- **Deterministic subgradient mirror descent `O(G √(2 D_h(x*, x₀) / (μ T)))` rate** with
optimal stepsize `η = √(2 μ D_h(x*, x₀) / (T G ^ 2))`. -/
theorem subgradMirrorDescent_avg_rate {C : Set E} {h f : E → ℝ} {μ G : ℝ}
    {x : ℕ → E} {g : ℕ → StrongDual ℝ E} {xStar : E} {T : ℕ}
    (hf : ConvexOn ℝ C f) (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hG : 0 < G)
    (hT : 1 ≤ T) (hxStar : xStar ∈ C) (hD_pos : 0 < bregmanDivergence h xStar (x 0))
    (hx_mem : ∀ t ≤ T, x t ∈ C) (hdiff : ∀ t ≤ T, DifferentiableAt ℝ h (x t))
    (hstep : ∀ t < T, IsProxMirrorStep C h
      (Real.sqrt (2 * μ * bregmanDivergence h xStar (x 0) / ((T : ℝ) * G ^ 2)))
      (x t) (g t) (x (t + 1)))
    (hsub : ∀ t < T, f (x t) - f xStar ≤ g t (x t - xStar))
    (hgnorm : ∀ t < T, ‖g t‖ ≤ G) :
    f (Optimization.ergodicAvg x T) - f xStar ≤
      G * Real.sqrt (2 * bregmanDivergence h xStar (x 0) / (μ * (T : ℝ))) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set D : ℝ := bregmanDivergence h xStar (x 0)
  set η : ℝ := Real.sqrt (2 * μ * D / ((T : ℝ) * G ^ 2))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hrate := subgradMirrorDescent_avg_rate_of_step hf hstrong hμ hη hT hxStar hx_mem
    hdiff hstep hsub hgnorm
  have hbal := opt_step_avg_balance hD_pos hT_pos hG hμ
  linarith

/-- Upper-bound variant of `subgradMirrorDescent_avg_rate` using any domain diameter bound
`D_h(x*, x₀) ≤ R` (`0 < R`). -/
theorem subgradMirrorDescent_avg_rate_of_bound {C : Set E} {h f : E → ℝ} {μ R G : ℝ}
    {x : ℕ → E} {g : ℕ → StrongDual ℝ E} {xStar : E} {T : ℕ}
    (hf : ConvexOn ℝ C f) (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hR : 0 < R)
    (hG : 0 < G) (hT : 1 ≤ T) (hxStar : xStar ∈ C) (hD_le : bregmanDivergence h xStar (x 0) ≤ R)
    (hx_mem : ∀ t ≤ T, x t ∈ C) (hdiff : ∀ t ≤ T, DifferentiableAt ℝ h (x t))
    (hstep : ∀ t < T, IsProxMirrorStep C h
      (Real.sqrt (2 * μ * R / ((T : ℝ) * G ^ 2))) (x t) (g t) (x (t + 1)))
    (hsub : ∀ t < T, f (x t) - f xStar ≤ g t (x t - xStar))
    (hgnorm : ∀ t < T, ‖g t‖ ≤ G) :
    f (Optimization.ergodicAvg x T) - f xStar ≤ G * Real.sqrt (2 * R / (μ * (T : ℝ))) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set η : ℝ := Real.sqrt (2 * μ * R / ((T : ℝ) * G ^ 2))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hrate := subgradMirrorDescent_avg_rate_of_step hf hstrong hμ hη hT hxStar hx_mem
    hdiff hstep hsub hgnorm
  have hD : bregmanDivergence h xStar (x 0) / (η * (T : ℝ)) ≤ R / (η * (T : ℝ)) :=
    div_le_div_of_nonneg_right hD_le (by positivity)
  have hbal := opt_step_avg_balance hR hT_pos hG hμ
  linarith

end OnlineAndSubgradient

/-! ### Relative Smoothness, Relative Strong Convexity, and Bregman Proximal Gradient -/

section RelativeSmoothnessConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bauschke–Bolte–Teboulle–Lu relative smoothness** (`f ≤ L h` in convex order):
`f` is `L`-relatively smooth with respect to `h` on `C` if `x ↦ L * h x - f x` is convex on `C`. -/
def IsRelativelySmooth (C : Set E) (L : ℝ) (h f : E → ℝ) : Prop :=
  ConvexOn ℝ C (fun x ↦ L * h x - f x)

/-- Definitional unfolding of `IsRelativelySmooth`. -/
theorem isRelativelySmooth_def (C : Set E) (L : ℝ) (h f : E → ℝ) :
    IsRelativelySmooth C L h f = ConvexOn ℝ C (fun x ↦ L * h x - f x) := by
  rw [IsRelativelySmooth]

/-- `simp`-normal equivalence for `IsRelativelySmooth`. -/
@[simp, grind =]
theorem isRelativelySmooth_iff {C : Set E} {L : ℝ} {h f : E → ℝ} :
    IsRelativelySmooth C L h f ↔ ConvexOn ℝ C (fun x ↦ L * h x - f x) := by
  rw [IsRelativelySmooth]

/-- **Lu–Freund–Nesterov relative strong convexity** (`σ h ≤ f` in convex order):
`f` is `σ`-relatively strongly convex with respect to `h` on `C` if
`x ↦ f x - σ * h x` is convex on `C`. -/
def IsRelativelyStronglyConvex (C : Set E) (σ : ℝ) (h f : E → ℝ) : Prop :=
  ConvexOn ℝ C (fun x ↦ f x - σ * h x)

/-- Definitional unfolding of `IsRelativelyStronglyConvex`. -/
theorem isRelativelyStronglyConvex_def (C : Set E) (σ : ℝ) (h f : E → ℝ) :
    IsRelativelyStronglyConvex C σ h f = ConvexOn ℝ C (fun x ↦ f x - σ * h x) := by
  rw [IsRelativelyStronglyConvex]

/-- `simp`-normal equivalence for `IsRelativelyStronglyConvex`. -/
@[simp, grind =]
theorem isRelativelyStronglyConvex_iff {C : Set E} {σ : ℝ} {h f : E → ℝ} :
    IsRelativelyStronglyConvex C σ h f ↔ ConvexOn ℝ C (fun x ↦ f x - σ * h x) := by
  rw [IsRelativelyStronglyConvex]

/-- `0`-relative strong convexity coincides with ordinary convexity on `C`. -/
theorem isRelativelyStronglyConvex_zero_iff {C : Set E} {h f : E → ℝ} :
    IsRelativelyStronglyConvex C 0 h f ↔ ConvexOn ℝ C f := by
  simp [isRelativelyStronglyConvex_iff]

/-- Monotonicity of `IsRelativelySmooth` in `L` for convex reference potentials `h`. -/
theorem IsRelativelySmooth.mono_param {C : Set E} {L₁ L₂ : ℝ} {h f : E → ℝ}
    (hL : IsRelativelySmooth C L₁ h f) (hh : ConvexOn ℝ C h) (hle : L₁ ≤ L₂) :
    IsRelativelySmooth C L₂ h f := by
  rw [isRelativelySmooth_iff] at hL ⊢
  have hadd : ConvexOn ℝ C (fun x ↦ (L₁ * h x - f x) + (L₂ - L₁) * h x) :=
    hL.add (hh.smul (sub_nonneg.mpr hle))
  convert hadd using 1
  ext x
  ring

/-- Antitonicity of `IsRelativelyStronglyConvex` in `σ` for convex reference potentials `h`. -/
theorem IsRelativelyStronglyConvex.mono_param {C : Set E} {σ₁ σ₂ : ℝ} {h f : E → ℝ}
    (hσ : IsRelativelyStronglyConvex C σ₂ h f) (hh : ConvexOn ℝ C h) (hle : σ₁ ≤ σ₂) :
    IsRelativelyStronglyConvex C σ₁ h f := by
  rw [isRelativelyStronglyConvex_iff] at hσ ⊢
  have hadd : ConvexOn ℝ C (fun x ↦ (f x - σ₂ * h x) + (σ₂ - σ₁) * h x) :=
    hσ.add (hh.smul (sub_nonneg.mpr hle))
  convert hadd using 1
  ext x
  ring

/-- Bridge between convex-order `IsRelativelySmooth` and first-order
`Optimization.IsRelativelySmoothOn` for Fréchet differentiable `h` and `f` on a convex set `C`. -/
theorem isRelativelySmooth_iff_isRelativelySmoothOn {C : Set E} (hC : Convex ℝ C) {L : ℝ}
    {h f : E → ℝ} (hh : ∀ x ∈ C, DifferentiableAt ℝ h x) (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    IsRelativelySmooth C L h f ↔ Optimization.IsRelativelySmoothOn C L h f := by
  rw [isRelativelySmooth_iff]
  exact (Optimization.isRelativelySmoothOn_iff_convexOn_sub hC
    (fun x hx ↦ (hh x hx).hasFDerivAt) (fun x hx ↦ (hf x hx).hasFDerivAt)).symm

/-- Bregman domination characterization of `IsRelativelySmooth`:
for Fréchet differentiable `h` and `f` on convex `C`, `f` is `L`-relatively smooth with respect
to `h` iff `D_f(x, y) ≤ L * D_h(x, y)` for all `x, y ∈ C`. -/
theorem isRelativelySmooth_iff_bregman_le {C : Set E} (hC : Convex ℝ C) {L : ℝ}
    {h f : E → ℝ} (hh : ∀ x ∈ C, DifferentiableAt ℝ h x) (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    IsRelativelySmooth C L h f ↔
      ∀ x ∈ C, ∀ y ∈ C, bregmanDivergence f x y ≤ L * bregmanDivergence h x y := by
  rw [isRelativelySmooth_iff_isRelativelySmoothOn hC hh hf, Optimization.isRelativelySmoothOn_iff]
  rfl

/-- Bregman lower-bound characterization of `IsRelativelyStronglyConvex`:
for Fréchet differentiable `h` and `f` on convex `C`, `f` is `σ`-relatively strongly convex with
respect to `h` iff `σ * D_h(x, y) ≤ D_f(x, y)` for all `x, y ∈ C`. -/
theorem isRelativelyStronglyConvex_iff_bregman_ge {C : Set E} (hC : Convex ℝ C) {σ : ℝ}
    {h f : E → ℝ} (hh : ∀ x ∈ C, DifferentiableAt ℝ h x) (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    IsRelativelyStronglyConvex C σ h f ↔
      ∀ x ∈ C, ∀ y ∈ C, σ * bregmanDivergence h x y ≤ bregmanDivergence f x y := by
  rw [isRelativelyStronglyConvex_iff]
  have hconv := convexOn_iff_tangent_le_of_hasFDerivWithinAt hC (f := fun x ↦ f x - σ * h x)
    (fun x hx ↦ ((hf x hx).hasFDerivAt.sub ((hh x hx).hasFDerivAt.const_mul σ)).hasFDerivWithinAt)
  rw [hconv]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  simp only [bregmanDivergence_def, sub_apply, smul_apply, smul_eq_mul]
  constructor <;> intro hle <;> linarith

/-- Predicate asserting that `xNext ∈ C` is a composite Bregman proximal-gradient (NoLips) step
for `f + g` with reference kernel `h` and curvature parameter `L`:
`xNext ∈ argmin_{u ∈ C} { fderiv ℝ f x (u - x) + g u + L * D_h(u, x) }`. -/
def IsBregmanProxGradStep (C : Set E) (h f g : E → ℝ) (L : ℝ) (x xNext : E) : Prop :=
  xNext ∈ C ∧
    IsMinOn (fun u ↦ fderiv ℝ f x (u - x) + g u + L * bregmanDivergence h u x) C xNext

/-- Definitional unfolding of `IsBregmanProxGradStep`. -/
theorem isBregmanProxGradStep_def (C : Set E) (h f g : E → ℝ) (L : ℝ) (x xNext : E) :
    IsBregmanProxGradStep C h f g L x xNext =
      (xNext ∈ C ∧
        IsMinOn (fun u ↦ fderiv ℝ f x (u - x) + g u + L * bregmanDivergence h u x) C xNext) := by
  rw [IsBregmanProxGradStep]

/-- `simp`-normal equivalence for `IsBregmanProxGradStep`. -/
@[simp, grind =]
theorem isBregmanProxGradStep_iff {C : Set E} {h f g : E → ℝ} {L : ℝ} {x xNext : E} :
    IsBregmanProxGradStep C h f g L x xNext ↔
      xNext ∈ C ∧
        IsMinOn (fun u ↦ fderiv ℝ f x (u - x) + g u + L * bregmanDivergence h u x) C xNext := by
  rw [IsBregmanProxGradStep]

/-- **Master one-step descent inequality for composite Bregman proximal gradient**
(Bauschke–Bolte–Teboulle / Lu–Freund–Nesterov): if `f` is `L`-relatively smooth and
`σ`-relatively strongly convex with respect to `h` on `C`, `g` is convex on `C`, and `xNext`
satisfies `IsBregmanProxGradStep C h f g L x xNext`, then for every `z ∈ C`,
`(f xNext + g xNext) + L * D_h(z, xNext) ≤ (f z + g z) + (L - σ) * D_h(z, x)`. -/
theorem bregmanProxGrad_oneStep_descent {C : Set E} {h f g : E → ℝ} {L σ : ℝ} {x xNext z : E}
    (hsmooth : IsRelativelySmooth C L h f) (hstrong : IsRelativelyStronglyConvex C σ h f)
    (hg : ConvexOn ℝ C g) (hx : x ∈ C) (hz : z ∈ C)
    (hstep : IsBregmanProxGradStep C h f g L x xNext)
    (hh_x : DifferentiableAt ℝ h x) (hh_next : DifferentiableAt ℝ h xNext)
    (hf_x : DifferentiableAt ℝ f x) :
    (f xNext + g xNext) + L * bregmanDivergence h z xNext ≤
      (f z + g z) + (L - σ) * bregmanDivergence h z x := by
  rw [isRelativelySmooth_iff] at hsmooth
  rw [isRelativelyStronglyConvex_iff] at hstrong
  rw [isBregmanProxGradStep_iff] at hstep
  have hlin_conv : ConvexOn ℝ C (fun u ↦ fderiv ℝ f x (u - x)) := by
    refine ⟨hg.1, fun u _ v _ a b _ _ hab ↦ ?_⟩
    dsimp only
    have hsub : a • u + b • v - x = a • (u - x) + b • (v - x) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [hsub, map_add, map_smul, map_smul]
  have hψ_conv : ConvexOn ℝ C (fun u ↦ fderiv ℝ f x (u - x) + g u) := hlin_conv.add hg
  have h3 := bregman_threePoint_prox_ineq hψ_conv hstep.1 hz hstep.2 hh_next
  have hupper : bregmanDivergence f xNext x ≤ L * bregmanDivergence h xNext x := by
    have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq
      (strongConvexOn_zero.mpr hsmooth) hstep.1 hx ((hh_x.const_mul L).sub hf_x)
    have hlin : bregmanDivergence (fun u ↦ L * h u - f u) xNext x =
        L * bregmanDivergence h xNext x - bregmanDivergence f xNext x := by
      have heq := ((hh_x.hasFDerivAt.const_mul L).sub hf_x.hasFDerivAt).bregmanDivergence_eq xNext
      change bregmanDivergence ((fun y ↦ L * h y) - f) xNext x = _
      rw [heq, bregmanDivergence_def, bregmanDivergence_def, sub_apply, smul_apply, smul_eq_mul]
      dsimp only [Pi.sub_apply]
      ring
    linarith
  have hlower : σ * bregmanDivergence h z x ≤ bregmanDivergence f z x := by
    have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq
      (strongConvexOn_zero.mpr hstrong) hz hx (hf_x.sub (hh_x.const_mul σ))
    have hlin : bregmanDivergence (fun u ↦ f u - σ * h u) z x =
        bregmanDivergence f z x - σ * bregmanDivergence h z x := by
      have heq := (hf_x.hasFDerivAt.sub (hh_x.hasFDerivAt.const_mul σ)).bregmanDivergence_eq z
      change bregmanDivergence (f - fun y ↦ σ * h y) z x = _
      rw [heq, bregmanDivergence_def, bregmanDivergence_def, sub_apply, smul_apply, smul_eq_mul]
      dsimp only [Pi.sub_apply]
      ring
    linarith
  rw [bregmanDivergence_def f] at hupper hlower
  linarith

/-- Monotonic decrease of the composite objective `f + g` along Bregman proximal gradient steps
when `h` is convex on `C`, `0 ≤ L`, and `f` is `L`-relatively smooth with respect to `h` on `C`
(no convexity of `f` is required). -/
theorem bregmanProxGrad_monotone {C : Set E} {h f g : E → ℝ} {L : ℝ} {x xNext : E}
    (hh_conv : ConvexOn ℝ C h) (hL : 0 ≤ L) (hsmooth : IsRelativelySmooth C L h f)
    (hg : ConvexOn ℝ C g) (hx : x ∈ C)
    (hstep : IsBregmanProxGradStep C h f g L x xNext)
    (hh_x : DifferentiableAt ℝ h x) (hh_next : DifferentiableAt ℝ h xNext)
    (hf_x : DifferentiableAt ℝ f x) :
    f xNext + g xNext ≤ f x + g x := by
  rw [isRelativelySmooth_iff] at hsmooth
  rw [isBregmanProxGradStep_iff] at hstep
  have hlin_conv : ConvexOn ℝ C (fun u ↦ fderiv ℝ f x (u - x)) := by
    refine ⟨hg.1, fun u _ v _ a b _ _ hab ↦ ?_⟩
    dsimp only
    have hsub : a • u + b • v - x = a • (u - x) + b • (v - x) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [hsub, map_add, map_smul, map_smul]
  have hψ_conv : ConvexOn ℝ C (fun u ↦ fderiv ℝ f x (u - x) + g u) := hlin_conv.add hg
  have h3 := bregman_threePoint_prox_ineq hψ_conv hstep.1 hx hstep.2 hh_next
  simp only [sub_self, map_zero, zero_add, bregmanDivergence_self, zero_sub] at h3
  have hupper : bregmanDivergence f xNext x ≤ L * bregmanDivergence h xNext x := by
    have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq
      (strongConvexOn_zero.mpr hsmooth) hstep.1 hx ((hh_x.const_mul L).sub hf_x)
    have hlin : bregmanDivergence (fun u ↦ L * h u - f u) xNext x =
        L * bregmanDivergence h xNext x - bregmanDivergence f xNext x := by
      have heq := ((hh_x.hasFDerivAt.const_mul L).sub hf_x.hasFDerivAt).bregmanDivergence_eq xNext
      change bregmanDivergence ((fun y ↦ L * h y) - f) xNext x = _
      rw [heq, bregmanDivergence_def, bregmanDivergence_def, sub_apply, smul_apply, smul_eq_mul]
      dsimp only [Pi.sub_apply]
      ring
    linarith
  have hD_nonneg : 0 ≤ bregmanDivergence h x xNext := by
    have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq
      (strongConvexOn_zero.mpr hh_conv) hx hstep.1 hh_next
    simpa only [zero_div, zero_mul] using hq
  have hL_nonneg : 0 ≤ L * bregmanDivergence h x xNext := mul_nonneg hL hD_nonneg
  rw [bregmanDivergence_def f] at hupper
  linarith

/-- **Bauschke–Bolte–Teboulle–Lu `O(L / T)` sublinear rate for Bregman proximal gradient**:
for convex `h`, convex `g`, convex `L`-relatively smooth `f` (`0 < L`), and `1 ≤ T`,
the last iterate satisfies
`(f (x T) + g (x T)) - (f xStar + g xStar) ≤ L * D_h(xStar, x 0) / T`. -/
theorem relSmooth_bregmanProxGrad_invT_rate {C : Set E} {h f g : E → ℝ} {L : ℝ}
    {x : ℕ → E} {xStar : E} {T : ℕ}
    (hh_conv : ConvexOn ℝ C h) (hL : 0 < L) (hsmooth : IsRelativelySmooth C L h f)
    (hf_conv : ConvexOn ℝ C f) (hg : ConvexOn ℝ C g) (hT : 1 ≤ T) (hxStar : xStar ∈ C)
    (hx_mem : ∀ k ≤ T, x k ∈ C) (hh_diff : ∀ k ≤ T, DifferentiableAt ℝ h (x k))
    (hf_diff : ∀ k < T, DifferentiableAt ℝ f (x k))
    (hstep : ∀ k < T, IsBregmanProxGradStep C h f g L (x k) (x (k + 1))) :
    (f (x T) + g (x T)) - (f xStar + g xStar) ≤
      L * bregmanDivergence h xStar (x 0) / (T : ℝ) := by
  have hstrong0 : IsRelativelyStronglyConvex C 0 h f :=
    isRelativelyStronglyConvex_zero_iff.mpr hf_conv
  have hmono_step : ∀ k < T, f (x (k + 1)) + g (x (k + 1)) ≤ f (x k) + g (x k) := fun k hk ↦
    bregmanProxGrad_monotone hh_conv hL.le hsmooth hg (hx_mem k hk.le) (hstep k hk)
      (hh_diff k hk.le) (hh_diff (k + 1) hk) (hf_diff k hk)
  have hmono_le : ∀ {m n : ℕ}, m ≤ n → n ≤ T → f (x n) + g (x n) ≤ f (x m) + g (x m) := by
    intro m n hmn hnT
    induction n with
    | zero =>
      have : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst this
      exact le_rfl
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact le_rfl
      · exact (hmono_step n hnT).trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hnT))
  have hsum_le :
      ∑ k ∈ Finset.range T, ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar)) ≤
        L * bregmanDivergence h xStar (x 0) := by
    have hstep_ineq : ∀ k ∈ Finset.range T,
        (f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar) ≤
          L * bregmanDivergence h xStar (x k) - L * bregmanDivergence h xStar (x (k + 1)) := by
      intro k hk
      have hkT : k < T := Finset.mem_range.mp hk
      have hdesc := bregmanProxGrad_oneStep_descent hsmooth hstrong0 hg (hx_mem k hkT.le) hxStar
        (hstep k hkT) (hh_diff k hkT.le) (hh_diff (k + 1) hkT) (hf_diff k hkT)
      rw [sub_zero] at hdesc
      linarith
    calc
      ∑ k ∈ Finset.range T, ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar))
          ≤ ∑ k ∈ Finset.range T,
              (L * bregmanDivergence h xStar (x k) - L * bregmanDivergence h xStar (x (k + 1))) :=
        Finset.sum_le_sum hstep_ineq
      _ = L * bregmanDivergence h xStar (x 0) - L * bregmanDivergence h xStar (x T) :=
        Finset.sum_range_sub' (fun k ↦ L * bregmanDivergence h xStar (x k)) T
      _ ≤ L * bregmanDivergence h xStar (x 0) := by
        have hD_nn : 0 ≤ bregmanDivergence h xStar (x T) := by
          have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq
            (strongConvexOn_zero.mpr hh_conv) hxStar (hx_mem T le_rfl) (hh_diff T le_rfl)
          simpa only [zero_div, zero_mul] using hq
        nlinarith
  have hlast_le :
      (T : ℝ) * ((f (x T) + g (x T)) - (f xStar + g xStar)) ≤
        ∑ k ∈ Finset.range T, ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar)) := by
    calc
      (T : ℝ) * ((f (x T) + g (x T)) - (f xStar + g xStar))
          = ∑ _k ∈ Finset.range T, ((f (x T) + g (x T)) - (f xStar + g xStar)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range T, ((f (x (k + 1)) + g (x (k + 1))) - (f xStar + g xStar)) :=
        Finset.sum_le_sum fun k hk ↦ by
          have hk1 : k + 1 ≤ T := Finset.mem_range.mp hk
          linarith [hmono_le hk1 le_rfl]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [le_div_iff₀ hT_pos]
  linarith

/-- **Lu–Freund–Nesterov linear convergence of Bregman proximal gradient** under relative
smoothness (`L`) and relative strong convexity (`σ`): if `xStar ∈ C` minimizes `f + g` on `C`
and `σ ≤ L` with `0 < L`, then for every `T : ℕ`,
`D_h(xStar, x T) ≤ ((L - σ) / L) ^ T * D_h(xStar, x 0)`. -/
theorem relStrongConvex_linear_rate {C : Set E} {h f g : E → ℝ} {L σ : ℝ}
    {x : ℕ → E} {xStar : E} (T : ℕ)
    (hL : 0 < L) (hσL : σ ≤ L) (hsmooth : IsRelativelySmooth C L h f)
    (hstrong : IsRelativelyStronglyConvex C σ h f) (hg : ConvexOn ℝ C g)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (fun u ↦ f u + g u) C xStar)
    (hx_mem : ∀ k ≤ T, x k ∈ C) (hh_diff : ∀ k ≤ T, DifferentiableAt ℝ h (x k))
    (hf_diff : ∀ k < T, DifferentiableAt ℝ f (x k))
    (hstep : ∀ k < T, IsBregmanProxGradStep C h f g L (x k) (x (k + 1))) :
    bregmanDivergence h xStar (x T) ≤
      ((L - σ) / L) ^ T * bregmanDivergence h xStar (x 0) := by
  induction T with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun k hk ↦ hx_mem k (hk.trans (Nat.le_succ n)))
      (fun k hk ↦ hh_diff k (hk.trans (Nat.le_succ n)))
      (fun k hk ↦ hf_diff k (hk.trans (Nat.lt_succ_self n)))
      (fun k hk ↦ hstep k (hk.trans (Nat.lt_succ_self n)))
    have hdesc := bregmanProxGrad_oneStep_descent hsmooth hstrong hg
      (hx_mem n (Nat.le_succ n)) hxStar (hstep n (Nat.lt_succ_self n))
      (hh_diff n (Nat.le_succ n)) (hh_diff (n + 1) le_rfl) (hf_diff n (Nat.lt_succ_self n))
    have hopt : f xStar + g xStar ≤ f (x (n + 1)) + g (x (n + 1)) :=
      hmin (hx_mem (n + 1) le_rfl)
    have hstep_D : bregmanDivergence h xStar (x (n + 1)) ≤
        ((L - σ) / L) * bregmanDivergence h xStar (x n) := by
      have hmul : L * bregmanDivergence h xStar (x (n + 1)) ≤
          (L - σ) * bregmanDivergence h xStar (x n) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀' hL]
      linarith
    have hq_nn : 0 ≤ (L - σ) / L := div_nonneg (sub_nonneg.mpr hσL) hL.le
    calc
      bregmanDivergence h xStar (x (n + 1))
          ≤ ((L - σ) / L) * bregmanDivergence h xStar (x n) := hstep_D
      _ ≤ ((L - σ) / L) * (((L - σ) / L) ^ n * bregmanDivergence h xStar (x 0)) :=
        mul_le_mul_of_nonneg_left hprev hq_nn
      _ = ((L - σ) / L) ^ (n + 1) * bregmanDivergence h xStar (x 0) := by
        rw [pow_succ', mul_assoc]

/-- Objective-value linear convergence corollary of `relStrongConvex_linear_rate`: for `1 ≤ T`,
`(f (x T) + g (x T)) - (f xStar + g xStar) ≤ L * ((L - σ) / L) ^ T * D_h(xStar, x 0)`. -/
theorem relStrongConvex_obj_linear_rate {C : Set E} {h f g : E → ℝ} {L σ : ℝ}
    {x : ℕ → E} {xStar : E} {T : ℕ}
    (hh_conv : ConvexOn ℝ C h) (hL : 0 < L) (hσL : σ ≤ L)
    (hsmooth : IsRelativelySmooth C L h f) (hstrong : IsRelativelyStronglyConvex C σ h f)
    (hg : ConvexOn ℝ C g) (hT : 1 ≤ T)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (fun u ↦ f u + g u) C xStar)
    (hx_mem : ∀ k ≤ T, x k ∈ C) (hh_diff : ∀ k ≤ T, DifferentiableAt ℝ h (x k))
    (hf_diff : ∀ k < T, DifferentiableAt ℝ f (x k))
    (hstep : ∀ k < T, IsBregmanProxGradStep C h f g L (x k) (x (k + 1))) :
    (f (x T) + g (x T)) - (f xStar + g xStar) ≤
      L * ((L - σ) / L) ^ T * bregmanDivergence h xStar (x 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hT)
  have hprev := relStrongConvex_linear_rate m hL hσL hsmooth hstrong hg hxStar hmin
    (fun k hk ↦ hx_mem k (hk.trans (Nat.le_succ m)))
    (fun k hk ↦ hh_diff k (hk.trans (Nat.le_succ m)))
    (fun k hk ↦ hf_diff k (hk.trans (Nat.lt_succ_self m)))
    (fun k hk ↦ hstep k (hk.trans (Nat.lt_succ_self m)))
  have hdesc := bregmanProxGrad_oneStep_descent hsmooth hstrong hg
    (hx_mem m (Nat.le_succ m)) hxStar (hstep m (Nat.lt_succ_self m))
    (hh_diff m (Nat.le_succ m)) (hh_diff (m + 1) le_rfl) (hf_diff m (Nat.lt_succ_self m))
  have hD_nn : 0 ≤ bregmanDivergence h xStar (x (m + 1)) := by
    have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq
      (strongConvexOn_zero.mpr hh_conv) hxStar (hx_mem (m + 1) le_rfl) (hh_diff (m + 1) le_rfl)
    simpa only [zero_div, zero_mul] using hq
  have hL_nn : 0 ≤ L * bregmanDivergence h xStar (x (m + 1)) := mul_nonneg hL.le hD_nn
  have hmul : (L - σ) * bregmanDivergence h xStar (x m) ≤
      (L - σ) * (((L - σ) / L) ^ m * bregmanDivergence h xStar (x 0)) :=
    mul_le_mul_of_nonneg_left hprev (sub_nonneg.mpr hσL)
  have heq : (L - σ) * (((L - σ) / L) ^ m * bregmanDivergence h xStar (x 0)) =
      L * ((L - σ) / L) ^ (m + 1) * bregmanDivergence h xStar (x 0) := by
    rw [pow_succ']
    field_simp [hL.ne']
  rw [Nat.succ_eq_add_one]
  linarith

end RelativeSmoothnessConvergence

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on any real inner product space: `x ↦ (L / 2) * ‖x‖ ^ 2` is `L`-relatively
smooth with respect to `x ↦ (1 / 2) * ‖x‖ ^ 2` on `Set.univ`. -/
theorem isRelativelySmooth_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : ℝ) :
    IsRelativelySmooth (Set.univ : Set H) L (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (fun x : H ↦ (L / 2 : ℝ) * ‖x‖ ^ 2) := by
  rw [isRelativelySmooth_iff]
  have h0 : (fun x : H ↦ L * ((1 / 2 : ℝ) * ‖x‖ ^ 2) - (L / 2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x
    ring
  rw [h0]
  exact convexOn_const 0 convex_univ

/-- Positive witness on any real inner product space: `x ↦ (σ / 2) * ‖x‖ ^ 2` is `σ`-relatively
strongly convex with respect to `x ↦ (1 / 2) * ‖x‖ ^ 2` on `Set.univ`. -/
theorem isRelativelyStronglyConvex_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (σ : ℝ) :
    IsRelativelyStronglyConvex (Set.univ : Set H) σ (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (fun x : H ↦ (σ / 2 : ℝ) * ‖x‖ ^ 2) := by
  rw [isRelativelyStronglyConvex_iff]
  have h0 : (fun x : H ↦ (σ / 2 : ℝ) * ‖x‖ ^ 2 - σ * ((1 / 2 : ℝ) * ‖x‖ ^ 2)) = fun _ ↦ 0 := by
    ext x
    ring
  rw [h0]
  exact convexOn_const 0 convex_univ

/-- Non-quadratic relative smoothness witness bridging to `Optimization.quarticKernel`:
on any nontrivial Hilbert space `H`, `x ↦ ‖x‖ ^ 4` is `4`-relatively smooth with respect to
`Optimization.quarticKernel`, while not relatively smooth with respect to `(1 / 2) * ‖x‖ ^ 2`. -/
theorem exists_relSmooth_quartic_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    IsRelativelySmooth (Set.univ : Set H) 4 Optimization.quarticKernel (fun x : H ↦ ‖x‖ ^ 4) ∧
      ∀ L : ℝ, ¬ IsRelativelySmooth (Set.univ : Set H) L
        (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun x : H ↦ ‖x‖ ^ 4) := by
  have hφ : ∀ x ∈ (Set.univ : Set H), DifferentiableAt ℝ Optimization.quarticKernel x :=
    fun x _ ↦ (Optimization.hasFDerivAt_quarticKernel x).differentiableAt
  have hq : ∀ x ∈ (Set.univ : Set H), DifferentiableAt ℝ (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x :=
    fun x _ ↦ (hasFDerivAt_half_norm_sq x).differentiableAt
  have hf4 : ∀ x ∈ (Set.univ : Set H), DifferentiableAt ℝ (fun y : H ↦ ‖y‖ ^ 4) x := by
    intro x _
    have hsq : DifferentiableAt ℝ (fun y : H ↦ ‖y‖ ^ 2) x := by
      have h := (hasFDerivAt_half_norm_sq x).const_mul 2
      have heq : (fun y : H ↦ 2 * ((1 / 2 : ℝ) * ‖y‖ ^ 2)) = fun y : H ↦ ‖y‖ ^ 2 := by
        ext y; ring
      rw [heq] at h
      exact h.differentiableAt
    have hpow : (fun y : H ↦ ‖y‖ ^ 4) = fun y : H ↦ (‖y‖ ^ 2) ^ 2 := by
      ext y; ring
    rw [hpow]
    exact hsq.pow 2
  have hw := Optimization.exists_relativeSmooth_witnesses (H := H)
  refine ⟨?_, fun L hL ↦ ?_⟩
  · rw [isRelativelySmooth_iff_isRelativelySmoothOn convex_univ hφ hf4]
    exact hw.1
  · rw [isRelativelySmooth_iff_isRelativelySmoothOn convex_univ hq hf4] at hL
    exact hw.2.2.1 L hL

/-- Sharpness witness: `x ↦ (1 / 2) * x ^ 2` on `ℝ` is not `σ`-relatively strongly convex with
respect to itself for any `1 < σ`. -/
theorem not_isRelativelyStronglyConvex_half_sq_of_gt {σ : ℝ} (hσ : 1 < σ) :
    ¬ IsRelativelyStronglyConvex (Set.univ : Set ℝ) σ (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2)
      (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) := by
  intro hconv
  rw [isRelativelyStronglyConvex_iff] at hconv
  have hineq := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hineq
  norm_num at hineq
  linarith

/-- Exact sharpness witness for `relStrongConvex_linear_rate`: for `0 < σ < L`,
`f(x) = (σ / 2) * x ^ 2`, `h(x) = (1 / 2) * x ^ 2`, `g = 0`, and `x_k = ((L - σ) / L) ^ k`,
every iterate is a Bregman proximal-gradient step and attains
`D_h(0, x_T) ≤ ((L - σ) / L) ^ T * D_h(0, x_0)`. -/
theorem exists_bregmanProxGrad_linear_rate_sharp_witness (L σ : ℝ) (hσ : 0 < σ) (hσL : σ < L) :
    let h : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let f : ℝ → ℝ := fun x ↦ (σ / 2 : ℝ) * x ^ 2
    let x : ℕ → ℝ := fun k ↦ ((L - σ) / L) ^ k
    IsRelativelySmooth (Set.univ : Set ℝ) L h f ∧
      IsRelativelyStronglyConvex (Set.univ : Set ℝ) σ h f ∧
      (∀ k : ℕ, IsBregmanProxGradStep (Set.univ : Set ℝ) h f (fun _ ↦ 0) L (x k) (x (k + 1))) ∧
      ∀ T : ℕ, bregmanDivergence h 0 (x T) ≤ ((L - σ) / L) ^ T * bregmanDivergence h 0 (x 0) := by
  intro h f x
  have hL : 0 < L := lt_trans hσ hσL
  have hh_conv : ConvexOn ℝ (Set.univ : Set ℝ) h := by
    have hu := Optimization.strongConvexOn_half_norm_sq (H := ℝ) convex_univ
    have heq : (fun y : ℝ ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) = h := by
      ext y; simp [h, Real.norm_eq_abs, sq_abs]
    rw [heq] at hu
    exact strongConvexOn_zero.mp (hu.mono zero_le_one)
  have hsmooth : IsRelativelySmooth (Set.univ : Set ℝ) L h f := by
    have h1 : IsRelativelySmooth (Set.univ : Set ℝ) σ h f := by
      simpa [h, f, Real.norm_eq_abs, sq_abs] using isRelativelySmooth_half_norm_sq (H := ℝ) σ
    exact h1.mono_param hh_conv hσL.le
  have hstrong : IsRelativelyStronglyConvex (Set.univ : Set ℝ) σ h f := by
    simpa [h, f, Real.norm_eq_abs, sq_abs] using isRelativelyStronglyConvex_half_norm_sq (H := ℝ) σ
  have hderiv_h : ∀ y : ℝ, HasFDerivAt h (ContinuousLinearMap.toSpanSingleton ℝ y) y := fun y ↦ by
    have hd : HasDerivAt h y y := by
      convert (hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ) using 1
      ring
    exact hd.hasFDerivAt
  have hderiv_f : ∀ y : ℝ, HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (σ * y)) y :=
    fun y ↦ by
      have hd : HasDerivAt f (σ * y) y := by
        convert (hasDerivAt_pow 2 y).const_mul (σ / 2 : ℝ) using 1
        ring
      exact hd.hasFDerivAt
  have hD_eq : ∀ u y : ℝ, bregmanDivergence h u y = (1 / 2 : ℝ) * (u - y) ^ 2 := fun u y ↦ by
    rw [(hderiv_h y).bregmanDivergence_eq]
    simp only [h, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hstep : ∀ k : ℕ, IsBregmanProxGradStep (Set.univ : Set ℝ) h f (fun _ ↦ 0) L
      (x k) (x (k + 1)) := fun k ↦ by
    rw [isBregmanProxGradStep_iff]
    refine ⟨mem_univ _, fun u _ ↦ ?_⟩
    change fderiv ℝ f (x k) (x (k + 1) - x k) + 0 + L * bregmanDivergence h (x (k + 1)) (x k) ≤
      fderiv ℝ f (x k) (u - x k) + 0 + L * bregmanDivergence h u (x k)
    rw [(hderiv_f (x k)).fderiv, hD_eq, hD_eq]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, add_zero]
    have hxk1 : x (k + 1) = ((L - σ) / L) * x k := by simp [x, pow_succ']
    rw [hxk1]
    have hquad :
        (u - x k) * (σ * x k) + L * ((1 / 2 : ℝ) * (u - x k) ^ 2) -
          (((L - σ) / L * x k - x k) * (σ * x k) +
            L * ((1 / 2 : ℝ) * ((L - σ) / L * x k - x k) ^ 2)) =
          (L / 2) * (u - (L - σ) / L * x k) ^ 2 := by
      field_simp [hL.ne']
      ring
    have hnn : 0 ≤ (L / 2) * (u - (L - σ) / L * x k) ^ 2 := by positivity
    linarith
  refine ⟨hsmooth, hstrong, hstep, fun T ↦ ?_⟩
  exact relStrongConvex_linear_rate T hL hσL.le hsmooth hstrong
    (convexOn_const 0 convex_univ) (mem_univ 0)
    (fun u _ ↦ by
      change f 0 + 0 ≤ f u + 0
      simp only [f, zero_pow two_ne_zero, mul_zero, add_zero]
      exact mul_nonneg (by positivity) (sq_nonneg u))
    (fun _ _ ↦ mem_univ _) (fun k _ ↦ (hderiv_h (x k)).differentiableAt)
    (fun k _ ↦ (hderiv_f (x k)).differentiableAt) (fun k _ ↦ hstep k)

/-- Non-vacuity witness for `IsProxMirrorStep` and `proxMirrorStep_oneStep_ineq` on
`C = Set.Icc (-1 : ℝ) 1` with Euclidean potential `h(x) = (1 / 2) * x ^ 2` and non-zero
subgradient `g(u) = u`. -/
theorem exists_proxMirrorStep_nontrivial_witness :
    let C : Set ℝ := Set.Icc (-1 : ℝ) 1
    let h : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let g : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    StrongConvexOn C 1 h ∧
      IsProxMirrorStep C h (1 / 2 : ℝ) (1 : ℝ) g (1 / 2 : ℝ) ∧
      bregmanDivergence h 0 (1 / 2 : ℝ) < bregmanDivergence h 0 (1 : ℝ) := by
  intro C h g
  have hstrong : StrongConvexOn C 1 h := by
    have hu := Optimization.strongConvexOn_half_norm_sq (H := ℝ) (convex_Icc (-1) 1)
    have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = h := by
      ext x; simp [h, Real.norm_eq_abs, sq_abs]
    rwa [heq] at hu
  have hderiv : ∀ y : ℝ, HasFDerivAt h (ContinuousLinearMap.toSpanSingleton ℝ y) y := fun y ↦ by
    have hd : HasDerivAt h y y := by
      convert (hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ) using 1
      ring
    exact hd.hasFDerivAt
  have hD : ∀ u y : ℝ, bregmanDivergence h u y = (1 / 2 : ℝ) * (u - y) ^ 2 := fun u y ↦ by
    rw [(hderiv y).bregmanDivergence_eq]
    simp only [h, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  refine ⟨hstrong, ?_, ?_⟩
  · rw [isProxMirrorStep_iff]
    refine ⟨by constructor <;> norm_num, fun u _ ↦ ?_⟩
    change (1 / 2 : ℝ) * g (1 / 2 : ℝ) + bregmanDivergence h (1 / 2 : ℝ) 1 ≤
      (1 / 2 : ℝ) * g u + bregmanDivergence h u 1
    rw [hD, hD]
    simp only [g, ContinuousLinearMap.id_apply]
    nlinarith [sq_nonneg (u - 1 / 2)]
  · rw [hD, hD]
    norm_num

end Witnesses

end Optimization.MirrorDescent
