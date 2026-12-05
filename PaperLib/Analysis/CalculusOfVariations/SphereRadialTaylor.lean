/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.HilbertSphereMorse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Radial Sphere Retraction, $C^{2,\alpha}$ Taylor Estimates, and 2D Unit-Vector Fields

This module develops quantitative second-order analytical estimates on the constrained Hilbert
$L^2$-sphere `PaperLib.CalculusOfVariations.hilbertSphere j μ`, proved under standard Lean axioms:

1. **Radial retraction curve (`PaperLib.CalculusOfVariations.radialCurve`,
   `PaperLib.CalculusOfVariations.radialCurve'`,
   `PaperLib.CalculusOfVariations.radialCurve''`)**: first and second $s$-derivatives
   (`PaperLib.CalculusOfVariations.hasDerivAt_radialCurve`,
   `PaperLib.CalculusOfVariations.hasDerivAt_radialCurve'`), sphere preservation, uniform
   $C^{2,\alpha}$ Taylor estimates on general balls `‖x‖ ≤ R_x`, `‖v‖ ≤ R_v` and symmetric
   parameter intervals `|s| ≤ s_max`
   (`PaperLib.CalculusOfVariations.radialCurve_comp_taylor_bounds`), and quadratic upper bound
   (`PaperLib.CalculusOfVariations.quad_taylor_upper_of_second_deriv_le`).
2. **2D continuous unit-vector fields
   (`PaperLib.CalculusOfVariations.exists_continuous_unit_field_twoDim`)**: piecewise spherical
   interpolation on $2$-dimensional inner product spaces producing a continuous unit-vector field
   `w` on `Icc a b` satisfying `L t (w t) ≤ 2 * ε₁`.
3. **Oblique tangent projection (`PaperLib.CalculusOfVariations.obliqueProj`,
   `PaperLib.CalculusOfVariations.obliqueProjCLM`)**: operator continuity, tangent displacement
   bound (`PaperLib.CalculusOfVariations.obliqueProj_sub_norm_le`), and local stability of
   `PaperLib.CalculusOfVariations.constrainedSecondDeriv`
   (`PaperLib.CalculusOfVariations.constrainedSecondDeriv_obliqueProj_sub_le`).

## Main declarations

- `PaperLib.CalculusOfVariations.isLocallyHolderDeriv_ball_bounds`: uniform ball bounds on first and
  second Fréchet derivatives from `PaperLib.CalculusOfVariations.IsLocallyHolderDeriv`.
- `PaperLib.CalculusOfVariations.radialCurve`, `PaperLib.CalculusOfVariations.radialCurve'`,
  `PaperLib.CalculusOfVariations.radialCurve''`,
  `PaperLib.CalculusOfVariations.radialCurve_def`,
  `PaperLib.CalculusOfVariations.radialCurve_zero`,
  `PaperLib.CalculusOfVariations.radialCurve'_zero`,
  `PaperLib.CalculusOfVariations.radialCurve''_zero`,
  `PaperLib.CalculusOfVariations.radialCurve_mem_sphere`,
  `PaperLib.CalculusOfVariations.hasDerivAt_radialCurve`,
  `PaperLib.CalculusOfVariations.hasDerivAt_radialCurve'`,
  `PaperLib.CalculusOfVariations.continuous_radialCurve_comp`,
  `PaperLib.CalculusOfVariations.radialCurve_comp_taylor_bounds`,
  `PaperLib.CalculusOfVariations.quad_taylor_upper_of_second_deriv_le`.
- `PaperLib.CalculusOfVariations.exists_continuous_unit_field_twoDim`: continuous unit-vector field
  on a $2$-dimensional inner product space satisfying `L t (w t) ≤ 2 * ε₁`.
- `PaperLib.CalculusOfVariations.obliqueProj`, `PaperLib.CalculusOfVariations.obliqueProj_def`,
  `PaperLib.CalculusOfVariations.obliqueProjCLM`,
  `PaperLib.CalculusOfVariations.obliqueProjCLM_def`,
  `PaperLib.CalculusOfVariations.obliqueProjCLM_apply`,
  `PaperLib.CalculusOfVariations.continuous_obliqueProjCLM`,
  `PaperLib.CalculusOfVariations.obliqueProj_sub_norm_le`,
  `PaperLib.CalculusOfVariations.constrainedSecondDeriv_obliqueProj_sub_le`.

## References

* J. Borthwick, X. Chang, L. Jeanjean, and N. Soave, *Bounded Palais--Smale sequences with
  Morse type information for some constrained functionals*, Trans. Amer. Math. Soc. **377**
  (2024), 4481--4517.
* G. Fang and N. Ghoussoub, *Morse-type information on Palais--Smale sequences obtained by
  minimax principles*, Comm. Pure Appl. Math. **47** (1994), 1595--1653.
* N. Ghoussoub, *Duality and Perturbation Methods in Critical Point Theory*, Cambridge Tracts in
  Mathematics **107**, Cambridge University Press, 1993.
* M. Struwe, *Variational Methods*, 2nd ed., Springer, Berlin, 1996.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace PaperLib.CalculusOfVariations

/-! ### Radial retraction curve on the Hilbert sphere and uniform second-order estimates -/

section RadialCurve

/-- Local $\alpha$-Hölder derivative bounds imply uniform Lipschitz/Hölder and $C^0$-operator
norm bounds on every closed ball `‖u‖ ≤ R` (`0 < R`). -/
theorem isLocallyHolderDeriv_ball_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} {α : ℝ} (hφ : IsLocallyHolderDeriv φ α)
    {R : ℝ} (hR : 0 < R) :
    ∃ M L₀ H₀ : ℝ, 0 < M ∧ 0 < L₀ ∧ 0 < H₀ ∧
      (∀ u₁ u₂, ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
        ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
          ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α) ∧
      (∀ u, ‖u‖ ≤ R → ‖fderiv ℝ φ u‖ ≤ L₀ ∧ ‖fderiv ℝ (fderiv ℝ φ) u‖ ≤ H₀) := by
  rcases hφ with ⟨hα_pos, -, -, hholder⟩
  obtain ⟨M, hM_pos, hM⟩ := hholder R hR
  let L₀ : ℝ := ‖fderiv ℝ φ 0‖ + M * R ^ α + 1
  let H₀ : ℝ := ‖fderiv ℝ (fderiv ℝ φ) 0‖ + M * R ^ α + 1
  refine ⟨M, L₀, H₀, hM_pos, by positivity, by positivity, hM, fun u hu ↦ ?_⟩
  have h0 := hM u 0 hu (by simp [hR.le])
  rw [sub_zero] at h0
  have hp : ‖u‖ ^ α ≤ R ^ α := Real.rpow_le_rpow (norm_nonneg u) hu hα_pos.le
  have hL : ‖fderiv ℝ φ u‖ ≤ L₀ := by
    have hn := norm_sub_norm_le (fderiv ℝ φ u) (fderiv ℝ φ 0)
    have hmul := mul_le_mul_of_nonneg_left hp hM_pos.le
    linarith [h0.1]
  have hH : ‖fderiv ℝ (fderiv ℝ φ) u‖ ≤ H₀ := by
    have hn := norm_sub_norm_le (fderiv ℝ (fderiv ℝ φ) u) (fderiv ℝ (fderiv ℝ φ) 0)
    have hmul := mul_le_mul_of_nonneg_left hp hM_pos.le
    linarith [h0.2]
  exact ⟨hL, hH⟩

private lemma abs_clm₂_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) : |B u v| ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
  have h1 := (B u).le_opNorm v
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg v))

private lemma bil_diff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B₁ B₂ : E →L[ℝ] E →L[ℝ] ℝ) (v₁ v₂ : E) :
    |B₁ v₁ v₁ - B₂ v₂ v₂| ≤
      ‖B₁ - B₂‖ * ‖v₁‖ ^ 2 + ‖B₂‖ * ‖v₁ - v₂‖ * (‖v₁‖ + ‖v₂‖) := by
  have hsplit : B₁ v₁ v₁ - B₂ v₂ v₂ =
      (B₁ - B₂) v₁ v₁ + B₂ (v₁ - v₂) v₁ + B₂ v₂ (v₁ - v₂) := by
    simp only [sub_apply, map_sub]; ring
  rw [hsplit]
  have t1 : |(B₁ - B₂) v₁ v₁| ≤ ‖B₁ - B₂‖ * ‖v₁‖ ^ 2 :=
    (abs_clm₂_le _ v₁ v₁).trans_eq (by ring)
  have t2 : |B₂ (v₁ - v₂) v₁| ≤ ‖B₂‖ * ‖v₁ - v₂‖ * ‖v₁‖ := abs_clm₂_le _ (v₁ - v₂) v₁
  have t3 : |B₂ v₂ (v₁ - v₂)| ≤ ‖B₂‖ * ‖v₂‖ * ‖v₁ - v₂‖ := abs_clm₂_le _ v₂ (v₁ - v₂)
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)).trans
    (le_of_eq (by ring))

private lemma norm_smul_add_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c₁ c₂ : ℝ) (x v : E) {R₁ R₂ B₁ B₂ : ℝ} (hc₁ : |c₁| ≤ B₁) (hx : ‖x‖ ≤ R₁)
    (hc₂ : |c₂| ≤ B₂) (hv : ‖v‖ ≤ R₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    ‖c₁ • x + c₂ • v‖ ≤ B₁ * R₁ + B₂ * R₂ := by
  have h := norm_add_le (c₁ • x) (c₂ • v)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h.trans (add_le_add (mul_le_mul hc₁ hx (norm_nonneg x) hB₁)
    (mul_le_mul hc₂ hv (norm_nonneg v) hB₂))

private noncomputable def radialScaleFun (t : ℝ) : ℝ := (1 + t) ^ (-(1 / 2 : ℝ))

private noncomputable def radialScaleDeriv (t : ℝ) : ℝ := -(1 / 2 : ℝ) * (1 + t) ^ (-(3 / 2 : ℝ))

private noncomputable def radialScaleSecond (t : ℝ) : ℝ := (3 / 4 : ℝ) * (1 + t) ^ (-(5 / 2 : ℝ))

private theorem hasDerivAt_radialScaleFun {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt radialScaleFun (radialScaleDeriv t) t := by
  have h2 := ((hasDerivAt_id t).const_add 1).rpow_const
    (p := -(1 / 2 : ℝ)) (Or.inl (by dsimp; linarith))
  exact h2.congr_deriv (by
    dsimp [radialScaleDeriv]; rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring)

private theorem hasDerivAt_radialScaleDeriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt radialScaleDeriv (radialScaleSecond t) t := by
  have h2 := (((hasDerivAt_id t).const_add 1).rpow_const
    (p := -(3 / 2 : ℝ)) (Or.inl (by dsimp; linarith))).const_mul (-(1 / 2 : ℝ))
  exact h2.congr_deriv (by
    dsimp [radialScaleSecond]; rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring)

private theorem rpow_neg_le_one_of_nonneg {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) :
    0 < (1 + t) ^ (-p) ∧ (1 + t) ^ (-p) ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (by linarith) (-p),
   Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr hp)⟩

private theorem radialScale_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 < radialScaleFun t ∧ radialScaleFun t ≤ 1 ∧ |radialScaleFun t - 1| ≤ (1 / 2 : ℝ) * t ∧
    |radialScaleDeriv t| ≤ 1 / 2 ∧
    |radialScaleDeriv t - (-(1 / 2 : ℝ))| ≤ (3 / 4 : ℝ) * t ∧
    |radialScaleSecond t| ≤ 3 / 4 := by
  obtain ⟨h0p, h0l⟩ := rpow_neg_le_one_of_nonneg ht (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hd_abs : ∀ x ∈ Ici (0 : ℝ), ‖radialScaleDeriv x‖ ≤ 1 / 2 := fun x hx ↦ by
    have hb := rpow_neg_le_one_of_nonneg hx (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.norm_eq_abs, radialScaleDeriv, abs_mul, abs_of_neg (by norm_num), neg_neg,
      abs_of_pos hb.1]
    linarith [hb.2]
  have hs_abs : ∀ x ∈ Ici (0 : ℝ), ‖radialScaleSecond x‖ ≤ 3 / 4 := fun x hx ↦ by
    have hb := rpow_neg_le_one_of_nonneg hx (by norm_num : (0 : ℝ) ≤ 5 / 2)
    rw [Real.norm_eq_abs, radialScaleSecond, abs_mul, abs_of_pos (by norm_num), abs_of_pos hb.1]
    linarith [hb.2]
  have hmv1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hasDerivAt_radialScaleFun hx).hasDerivWithinAt) hd_abs
    (convex_Ici 0) (mem_Ici.mpr le_rfl) ht
  have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hasDerivAt_radialScaleDeriv hx).hasDerivWithinAt) hs_abs
    (convex_Ici 0) (mem_Ici.mpr le_rfl) ht
  have hf0 : radialScaleFun 0 = 1 := by simp [radialScaleFun]
  have hd0 : radialScaleDeriv 0 = -(1 / 2 : ℝ) := by simp [radialScaleDeriv]
  rw [hf0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hmv1
  rw [hd0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hmv2
  exact ⟨h0p, h0l, by linarith, by simpa [Real.norm_eq_abs] using hd_abs t ht,
    by linarith, by simpa [Real.norm_eq_abs] using hs_abs t ht⟩

private noncomputable def radialCurveScale (a s : ℝ) : ℝ := radialScaleFun (a * s ^ 2)

private noncomputable def radialCurveScale' (a s : ℝ) : ℝ :=
  2 * a * s * radialScaleDeriv (a * s ^ 2)

private noncomputable def radialCurveScale'' (a s : ℝ) : ℝ :=
  2 * a * radialScaleDeriv (a * s ^ 2) + 4 * a ^ 2 * s ^ 2 * radialScaleSecond (a * s ^ 2)

private theorem hasDerivAt_radialCurveScale {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    HasDerivAt (radialCurveScale a) (radialCurveScale' a s) s := by
  have hsq : HasDerivAt (fun x : ℝ ↦ a * x ^ 2) (2 * a * s) s := by
    convert ((hasDerivAt_pow 2 s).const_mul a) using 1; ring
  have h := HasDerivAt.comp s
    (hasDerivAt_radialScaleFun (t := a * s ^ 2) (mul_nonneg ha (sq_nonneg s))) hsq
  change HasDerivAt (radialCurveScale a) (radialScaleDeriv (a * s ^ 2) * (2 * a * s)) s at h
  exact h.congr_deriv (by dsimp [radialCurveScale']; ring)

private theorem hasDerivAt_radialCurveScale' {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    HasDerivAt (radialCurveScale' a) (radialCurveScale'' a s) s := by
  have hsq : HasDerivAt (fun x : ℝ ↦ a * x ^ 2) (2 * a * s) s := by
    convert ((hasDerivAt_pow 2 s).const_mul a) using 1; ring
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * a * x) (2 * a) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * a)
  have hder := (hasDerivAt_radialScaleDeriv (t := a * s ^ 2) (mul_nonneg ha (sq_nonneg s))).comp
    s hsq
  have hmul := hlin.mul hder
  change HasDerivAt (radialCurveScale' a)
    (2 * a * radialScaleDeriv (a * s ^ 2) +
      2 * a * s * (radialScaleSecond (a * s ^ 2) * (2 * a * s))) s at hmul
  exact hmul.congr_deriv (by dsimp [radialCurveScale'']; ring)

section RadialCurveSpaces

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Radial sphere-retraction curve $\sigma(s) = (1 + \|j v\|_H^2 s^2 / \mu)^{-1/2}(x + s v)$
on `PaperLib.CalculusOfVariations.hilbertSphere j μ`. -/
noncomputable def radialCurve (j : E →L[ℝ] H) (μ : ℝ) (x v : E) (s : ℝ) : E :=
  (1 + (‖j v‖ ^ 2 / μ) * s ^ 2) ^ (-(1 / 2 : ℝ)) • (x + s • v)

private theorem radialCurve_eq_scale (j : E →L[ℝ] H) (μ : ℝ) (x v : E) (s : ℝ) :
    radialCurve j μ x v s = radialCurveScale (‖j v‖ ^ 2 / μ) s • (x + s • v) := rfl

/-- First $s$-derivative of `PaperLib.CalculusOfVariations.radialCurve`. -/
noncomputable def radialCurve' (j : E →L[ℝ] H) (μ : ℝ) (x v : E) (s : ℝ) : E :=
  (2 * (‖j v‖ ^ 2 / μ) * s *
      (-(1 / 2 : ℝ) * (1 + (‖j v‖ ^ 2 / μ) * s ^ 2) ^ (-(3 / 2 : ℝ)))) • (x + s • v) +
    (1 + (‖j v‖ ^ 2 / μ) * s ^ 2) ^ (-(1 / 2 : ℝ)) • v

private theorem radialCurve'_eq_scale (j : E →L[ℝ] H) (μ : ℝ) (x v : E) (s : ℝ) :
    radialCurve' j μ x v s =
      radialCurveScale' (‖j v‖ ^ 2 / μ) s • (x + s • v) +
        radialCurveScale (‖j v‖ ^ 2 / μ) s • v := rfl

/-- Second $s$-derivative of `PaperLib.CalculusOfVariations.radialCurve`. -/
noncomputable def radialCurve'' (j : E →L[ℝ] H) (μ : ℝ) (x v : E) (s : ℝ) : E :=
  (2 * (‖j v‖ ^ 2 / μ) *
        (-(1 / 2 : ℝ) * (1 + (‖j v‖ ^ 2 / μ) * s ^ 2) ^ (-(3 / 2 : ℝ))) +
      4 * (‖j v‖ ^ 2 / μ) ^ 2 * s ^ 2 *
        ((3 / 4 : ℝ) * (1 + (‖j v‖ ^ 2 / μ) * s ^ 2) ^ (-(5 / 2 : ℝ)))) • (x + s • v) +
    (2 * (2 * (‖j v‖ ^ 2 / μ) * s *
      (-(1 / 2 : ℝ) * (1 + (‖j v‖ ^ 2 / μ) * s ^ 2) ^ (-(3 / 2 : ℝ))))) • v

private theorem radialCurve''_eq_scale (j : E →L[ℝ] H) (μ : ℝ) (x v : E) (s : ℝ) :
    radialCurve'' j μ x v s =
      radialCurveScale'' (‖j v‖ ^ 2 / μ) s • (x + s • v) +
        (2 * radialCurveScale' (‖j v‖ ^ 2 / μ) s) • v := rfl

/-- At `s = 0`, `PaperLib.CalculusOfVariations.radialCurve j μ x v 0 = x`. -/
@[simp]
theorem radialCurve_zero (j : E →L[ℝ] H) (μ : ℝ) (x v : E) :
    radialCurve j μ x v 0 = x := by
  rw [radialCurve_eq_scale]
  simp [radialCurveScale, radialScaleFun]

/-- At `s = 0`, `PaperLib.CalculusOfVariations.radialCurve' j μ x v 0 = v`. -/
@[simp]
theorem radialCurve'_zero (j : E →L[ℝ] H) (μ : ℝ) (x v : E) :
    radialCurve' j μ x v 0 = v := by
  rw [radialCurve'_eq_scale]
  simp [radialCurveScale, radialCurveScale', radialScaleFun]

/-- At `s = 0`, `PaperLib.CalculusOfVariations.radialCurve'' j μ x v 0 = -(‖j v‖^2 / μ) • x`. -/
theorem radialCurve''_zero (j : E →L[ℝ] H) (μ : ℝ) (x v : E) :
    radialCurve'' j μ x v 0 = (-(‖j v‖ ^ 2 / μ)) • x := by
  rw [radialCurve''_eq_scale]
  dsimp [radialCurveScale'', radialCurveScale', radialScaleDeriv, radialScaleSecond]
  simp only [zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, Real.one_rpow, mul_one, zero_smul]
  congr 1; ring

/-- `PaperLib.CalculusOfVariations.radialCurve` remains on
`PaperLib.CalculusOfVariations.hilbertSphere j μ` when `x ∈ hilbertSphere j μ` and
`v ∈ hilbertSphereTangent j x`. -/
theorem radialCurve_mem_sphere {j : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ) {x v : E}
    (hx : x ∈ hilbertSphere j μ) (hv : v ∈ hilbertSphereTangent j x) (s : ℝ) :
    radialCurve j μ x v s ∈ hilbertSphere j μ := by
  rw [mem_hilbertSphere_iff] at hx ⊢
  have hnorm_sum : ‖j (x + s • v)‖ ^ 2 = μ * (1 + (‖j v‖ ^ 2 / μ) * s ^ 2) := by
    rw [map_add, map_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right,
      mem_hilbertSphereTangent_iff.mp hv, mul_zero, mul_zero, add_zero, hx, mul_pow, sq_abs]
    field_simp [hμ.ne']
  have hpos : 0 < 1 + (‖j v‖ ^ 2 / μ) * s ^ 2 := by
    have : 0 ≤ (‖j v‖ ^ 2 / μ) * s ^ 2 := mul_nonneg (div_nonneg (sq_nonneg _) hμ.le) (sq_nonneg _)
    linarith
  have hscale_sq : radialCurveScale (‖j v‖ ^ 2 / μ) s ^ 2 = (1 + (‖j v‖ ^ 2 / μ) * s ^ 2)⁻¹ := by
    rw [radialCurveScale, radialScaleFun, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num [Real.rpow_neg_one]
  rw [radialCurve_eq_scale, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hscale_sq,
    hnorm_sum]
  field_simp [hpos.ne']

/-- First $s$-derivative of `PaperLib.CalculusOfVariations.radialCurve` at every `s : ℝ`. -/
theorem hasDerivAt_radialCurve (j : E →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ) (x v : E) (s : ℝ) :
    HasDerivAt (radialCurve j μ x v) (radialCurve' j μ x v s) s := by
  have h1 := hasDerivAt_radialCurveScale (div_nonneg (sq_nonneg ‖j v‖) hμ.le) s
  have h2 : HasDerivAt (fun t : ℝ ↦ x + t • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  rw [show radialCurve j μ x v = fun s ↦ radialCurveScale (‖j v‖ ^ 2 / μ) s • (x + s • v) from
    funext (radialCurve_eq_scale j μ x v)]
  exact (h1.smul h2).congr_deriv (by rw [radialCurve'_eq_scale]; module)

/-- Second $s$-derivative of `PaperLib.CalculusOfVariations.radialCurve` (first derivative of
`PaperLib.CalculusOfVariations.radialCurve'`) at every `s : ℝ`. -/
theorem hasDerivAt_radialCurve' (j : E →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ) (x v : E) (s : ℝ) :
    HasDerivAt (radialCurve' j μ x v) (radialCurve'' j μ x v s) s := by
  have ha : 0 ≤ ‖j v‖ ^ 2 / μ := div_nonneg (sq_nonneg ‖j v‖) hμ.le
  have h2 : HasDerivAt (fun t : ℝ ↦ x + t • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hsum := ((hasDerivAt_radialCurveScale' ha s).smul h2).add
    ((hasDerivAt_radialCurveScale ha s).smul_const v)
  rw [show radialCurve' j μ x v = fun s ↦ radialCurveScale' (‖j v‖ ^ 2 / μ) s • (x + s • v) +
      radialCurveScale (‖j v‖ ^ 2 / μ) s • v from funext (radialCurve'_eq_scale j μ x v)]
  exact hsum.congr_deriv (by rw [radialCurve''_eq_scale]; module)

/-- Definitional equality for `PaperLib.CalculusOfVariations.radialCurve`. -/
theorem radialCurve_def (j : E →L[ℝ] H) (μ : ℝ) (x v : E) (s : ℝ) :
    radialCurve j μ x v s =
      (1 + (‖j v‖ ^ 2 / μ) * s ^ 2) ^ (-(1 / 2 : ℝ)) • (x + s • v) := by rfl

/-- Joint continuity of `PaperLib.CalculusOfVariations.radialCurve` composed with continuous
parameter maps. -/
theorem continuous_radialCurve_comp {X : Type*} [TopologicalSpace X]
    {j : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    {γ : X → E} (hγ : Continuous γ)
    {v : X → E} (hv : Continuous v)
    {s : X → ℝ} (hs : Continuous s) :
    Continuous (fun t ↦ radialCurve j μ (γ t) (v t) (s t)) := by
  have hbase_pos : ∀ t : X, 1 + (‖j (v t)‖ ^ 2 / μ) * (s t) ^ 2 ≠ 0 := fun t ↦ by
    have hnn : 0 ≤ (‖j (v t)‖ ^ 2 / μ) * (s t) ^ 2 :=
      mul_nonneg (div_nonneg (sq_nonneg _) hμ.le) (sq_nonneg _)
    linarith
  have hscale : Continuous (fun t : X ↦ radialCurveScale (‖j (v t)‖ ^ 2 / μ) (s t)) := by
    dsimp [radialCurveScale, radialScaleFun]
    refine Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (hbase_pos t)
  exact hscale.smul (hγ.add (hs.smul hv))

end RadialCurveSpaces

private theorem radialCurve_uniform_bounds {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ) {R_x R_v : ℝ} (hRx : 0 ≤ R_x) (hRv : 0 ≤ R_v) :
    ∃ C_R C_R' C_R'' B_R'' : ℝ, 0 < C_R ∧ 0 < C_R' ∧ 0 < C_R'' ∧ 0 < B_R'' ∧
      ∀ {x v : E}, ‖x‖ ≤ R_x → ‖v‖ ≤ R_v → ∀ {s : ℝ}, |s| ≤ 1 →
        ‖radialCurve j μ x v s - x‖ ≤ C_R * |s| ∧
        ‖radialCurve' j μ x v s - v‖ ≤ C_R' * |s| ∧
        ‖radialCurve'' j μ x v s - radialCurve'' j μ x v 0‖ ≤ C_R'' * |s| ∧
        ‖radialCurve'' j μ x v s‖ ≤ B_R'' := by
  let A : ℝ := (‖j‖ * R_v) ^ 2 / μ
  let B_sec : ℝ := A + (9 / 2) * A ^ 2
  refine ⟨(A / 2) * R_x + R_v + 1, A * R_x + (3 / 2) * A * R_v + 1,
    (9 / 2) * A ^ 2 * R_x + (B_sec + 2 * A) * R_v + 1, B_sec * (R_x + R_v) + 2 * A * R_v + 1,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro x v hx hv s hs1
  have ha_nn : 0 ≤ ‖j v‖ ^ 2 / μ := div_nonneg (sq_nonneg _) hμ.le
  have hjv : ‖j v‖ ≤ ‖j‖ * R_v :=
    (j.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg j))
  have ha_le : ‖j v‖ ^ 2 / μ ≤ A :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hjv 2) hμ.le
  set a := ‖j v‖ ^ 2 / μ
  have has_nn : 0 ≤ a * s ^ 2 := mul_nonneg ha_nn (sq_nonneg s)
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hs2_le : s ^ 2 ≤ |s| := by
    rw [← sq_abs]
    simpa [sq] using mul_le_mul_of_nonneg_left hs1 hs0
  obtain ⟨hσp, hσl, hσ_sub0, hd_bd, hd_sub, hsec_bd⟩ := radialScale_bounds has_nn
  have has_le : a * s ^ 2 ≤ A * |s| :=
    (mul_le_mul_of_nonneg_right ha_le (sq_nonneg s)).trans
      (mul_le_mul_of_nonneg_left hs2_le (by positivity))
  have hσ_sub : |radialCurveScale a s - 1| ≤ (A / 2) * |s| :=
    hσ_sub0.trans ((mul_le_mul_of_nonneg_left has_le (by norm_num)).trans_eq (by ring))
  have hσ'_bd : |radialCurveScale' a s| ≤ A * |s| := by
    rw [radialCurveScale', abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
      abs_of_nonneg ha_nn]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le zero_le_two)
      hs0) hd_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hσ''_sub : |radialCurveScale'' a s - (-a)| ≤ (9 / 2) * A ^ 2 * |s| := by
    have hdiff : radialCurveScale'' a s - (-a) =
        2 * a * (radialScaleDeriv (a * s ^ 2) - (-(1 / 2 : ℝ))) +
          4 * a ^ 2 * s ^ 2 * radialScaleSecond (a * s ^ 2) := by
      dsimp [radialCurveScale'']; ring
    have hm1 : |2 * a * (radialScaleDeriv (a * s ^ 2) - (-(1 / 2 : ℝ)))| ≤
        (3 / 2 : ℝ) * a ^ 2 * s ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg ha_nn]
      exact (mul_le_mul_of_nonneg_left hd_sub (by positivity)).trans_eq (by ring)
    have hm2 : |4 * a ^ 2 * s ^ 2 * radialScaleSecond (a * s ^ 2)| ≤ 3 * a ^ 2 * s ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg s)]
      exact (mul_le_mul_of_nonneg_left hsec_bd (by positivity)).trans_eq (by ring)
    have ha2 : a ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ha_nn ha_le 2
    rw [hdiff]
    exact ((abs_add_le _ _).trans (add_le_add hm1 hm2)).trans
      (((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha2 (by norm_num)) (sq_nonneg s))).trans
        (mul_le_mul_of_nonneg_left hs2_le (by positivity)))
  have hσ''_abs : |radialCurveScale'' a s| ≤ B_sec := by
    have h := abs_sub_le (radialCurveScale'' a s) (-a) 0
    simp only [sub_zero, abs_neg, abs_of_nonneg ha_nn] at h
    have hsB : (9 / 2) * A ^ 2 * |s| ≤ (9 / 2) * A ^ 2 := mul_le_of_le_one_right (by positivity) hs1
    dsimp [B_sec]
    linarith
  have hsσ'_abs : |s * radialCurveScale' a s| ≤ A * |s| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hσ'_bd hs0).trans
      ((mul_le_mul_of_nonneg_right hs1 (by positivity)).trans_eq (one_mul _))
  have h_c : ‖radialCurve j μ x v s - x‖ ≤ ((A / 2) * R_x + R_v + 1) * |s| := by
    rw [show radialCurve j μ x v s - x =
        (radialCurveScale a s - 1) • x + (s * radialCurveScale a s) • v by
      rw [radialCurve_eq_scale]; module]
    change 0 < radialCurveScale a s at hσp; change radialCurveScale a s ≤ 1 at hσl
    have hsσ : |s * radialCurveScale a s| ≤ |s| := by
      rw [abs_mul, abs_of_pos hσp]; exact mul_le_of_le_one_right hs0 hσl
    have h1 := norm_smul_add_smul_le _ _ x v hσ_sub hx hsσ hv (by positivity) hs0
    exact h1.trans (by
      calc (A / 2) * |s| * R_x + |s| * R_v = ((A / 2) * R_x + R_v) * |s| := by ring
        _ ≤ ((A / 2) * R_x + R_v + 1) * |s| := mul_le_mul_of_nonneg_right (by linarith) hs0)
  have h_c' : ‖radialCurve' j μ x v s - v‖ ≤ (A * R_x + (3 / 2) * A * R_v + 1) * |s| := by
    rw [show radialCurve' j μ x v s - v = radialCurveScale' a s • x +
        (s * radialCurveScale' a s + (radialCurveScale a s - 1)) • v by
      rw [radialCurve'_eq_scale]; module]
    have hb2 : |s * radialCurveScale' a s + (radialCurveScale a s - 1)| ≤ (A + A / 2) * |s| :=
      ((abs_add_le _ _).trans (add_le_add hsσ'_abs hσ_sub)).trans_eq (by ring)
    have h1 := norm_smul_add_smul_le _ _ x v hσ'_bd hx hb2 hv (by positivity) (by positivity)
    exact h1.trans (by
      calc A * |s| * R_x + (A + A / 2) * |s| * R_v
          = (A * R_x + (3 / 2) * A * R_v) * |s| := by ring
        _ ≤ (A * R_x + (3 / 2) * A * R_v + 1) * |s| :=
            mul_le_mul_of_nonneg_right (by linarith) hs0)
  have h_c'' : ‖radialCurve'' j μ x v s - radialCurve'' j μ x v 0‖ ≤
      ((9 / 2) * A ^ 2 * R_x + (B_sec + 2 * A) * R_v + 1) * |s| := by
    rw [show radialCurve'' j μ x v s - radialCurve'' j μ x v 0 =
        (radialCurveScale'' a s - (-a)) • x +
          (s * radialCurveScale'' a s + 2 * radialCurveScale' a s) • v by
      rw [radialCurve''_zero, radialCurve''_eq_scale]; module]
    have hb2 : |s * radialCurveScale'' a s + 2 * radialCurveScale' a s| ≤
        (B_sec + 2 * A) * |s| := by
      have ha1 : |s * radialCurveScale'' a s| ≤ B_sec * |s| :=
        calc |s * radialCurveScale'' a s| = |radialCurveScale'' a s| * |s| := by
              rw [abs_mul, mul_comm]
          _ ≤ B_sec * |s| := mul_le_mul_of_nonneg_right hσ''_abs hs0
      have ha2 : |2 * radialCurveScale' a s| ≤ 2 * A * |s| := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        exact (mul_le_mul_of_nonneg_left hσ'_bd zero_le_two).trans_eq (by ring)
      exact ((abs_add_le _ _).trans (add_le_add ha1 ha2)).trans_eq (by ring)
    have h1 := norm_smul_add_smul_le _ _ x v hσ''_sub hx hb2 hv (by positivity) (by positivity)
    exact h1.trans (by
      calc (9 / 2) * A ^ 2 * |s| * R_x + (B_sec + 2 * A) * |s| * R_v
          = ((9 / 2) * A ^ 2 * R_x + (B_sec + 2 * A) * R_v) * |s| := by ring
        _ ≤ ((9 / 2) * A ^ 2 * R_x + (B_sec + 2 * A) * R_v + 1) * |s| :=
            mul_le_mul_of_nonneg_right (by linarith) hs0)
  have h_bd : ‖radialCurve'' j μ x v s‖ ≤ B_sec * (R_x + R_v) + 2 * A * R_v + 1 := by
    rw [radialCurve''_eq_scale]
    have hxs : ‖x + s • v‖ ≤ R_x + R_v := by
      have h1 := norm_add_le x (s • v); rw [norm_smul, Real.norm_eq_abs] at h1
      linarith [mul_le_mul hs1 hv (norm_nonneg v) zero_le_one]
    have h2σ' : |2 * radialCurveScale' a s| ≤ 2 * A := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      exact (mul_le_mul_of_nonneg_left hσ'_bd zero_le_two).trans
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hs1) zero_le_two)
    have h1 := norm_smul_add_smul_le _ _ (x + s • v) v hσ''_abs hxs h2σ' hv
      (by positivity) (by positivity)
    linarith
  exact ⟨h_c, h_c', h_c'', h_bd⟩

/-- Uniform ball and $C^{2,\alpha}$ Taylor bounds along
`PaperLib.CalculusOfVariations.radialCurve` for an arbitrary operator `j : E →L[ℝ] H`, radii
`0 < R_x < R_x'` and `0 < R_v`, and symmetric parameter intervals `|s| ≤ s_max`. -/
theorem radialCurve_comp_taylor_bounds {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ)
    {φ : E → ℝ} {α : ℝ} (hφ : IsLocallyHolderDeriv φ α)
    {R_x R_x' R_v : ℝ} (hRx : 0 < R_x) (hRx' : R_x < R_x') (hRv : 0 < R_v) :
    ∃ (C_R C₂ B₂ s_max : ℝ), 0 < C_R ∧ 0 < C₂ ∧ 0 < B₂ ∧ 0 < s_max ∧ s_max ≤ 1 ∧
      (∀ x : E, ‖x‖ ≤ R_x → ∀ v : E, ‖v‖ ≤ R_v → ∀ s : ℝ, |s| ≤ s_max →
        ‖radialCurve j μ x v s - x‖ ≤ C_R * |s| ∧ ‖radialCurve j μ x v s‖ ≤ R_x') ∧
      (∀ x ∈ hilbertSphere j μ, ‖x‖ ≤ R_x →
        ∀ v ∈ hilbertSphereTangent j x, ‖v‖ ≤ R_v →
        let g : ℝ → ℝ := fun s ↦ φ (radialCurve j μ x v s)
        let g' : ℝ → ℝ := fun s ↦ fderiv ℝ φ (radialCurve j μ x v s) (radialCurve' j μ x v s)
        let g'' : ℝ → ℝ := fun s ↦
          fderiv ℝ (fderiv ℝ φ) (radialCurve j μ x v s)
            (radialCurve' j μ x v s) (radialCurve' j μ x v s) +
            fderiv ℝ φ (radialCurve j μ x v s) (radialCurve'' j μ x v s)
        (∀ s, HasDerivAt g (g' s) s) ∧ (∀ s, HasDerivAt g' (g'' s) s) ∧
        g' 0 = fderiv ℝ φ x v ∧ g'' 0 = constrainedSecondDeriv j φ x v v ∧
        |g'' 0| ≤ B₂ ∧ ∀ s : ℝ, |s| ≤ s_max → |g'' s - g'' 0| ≤ C₂ * |s| ^ α) := by
  have hα_pos := hφ.1; have hα_le := hφ.2.1; have hφ_c2 := hφ.2.2.1
  have hRx'_pos : 0 < R_x' := hRx.trans hRx'
  obtain ⟨M, L₀, H₀, hM_pos, hL₀_pos, hH₀_pos, hM, hLH⟩ :=
    isLocallyHolderDeriv_ball_bounds hφ hRx'_pos
  obtain ⟨C_R, C_R', C_R'', B_R'', hCR, hCR', hCR'', hBR'', hub⟩ :=
    radialCurve_uniform_bounds j hμ hRx.le hRv.le
  let B_v' : ℝ := R_v + C_R'
  let s_max : ℝ := min 1 ((R_x' - R_x) / C_R)
  have hs_max_pos : 0 < s_max := lt_min zero_lt_one (div_pos (sub_pos.mpr hRx') hCR)
  have hs_max_le : s_max ≤ 1 := min_le_left _ _
  let C₂ : ℝ := M * C_R ^ α * B_v' ^ 2 + H₀ * C_R' * (B_v' + R_v) +
    M * C_R ^ α * B_R'' + L₀ * C_R'' + 1
  let B₂ : ℝ := H₀ * R_v ^ 2 + L₀ * R_x * (‖j‖ * R_v) ^ 2 / μ + 1
  have hball : ∀ x : E, ‖x‖ ≤ R_x → ∀ v : E, ‖v‖ ≤ R_v → ∀ s : ℝ, |s| ≤ s_max →
      ‖radialCurve j μ x v s - x‖ ≤ C_R * |s| ∧ ‖radialCurve j μ x v s‖ ≤ R_x' := by
    intro x hx v hv s hs
    have h1 := (hub hx hv (hs.trans hs_max_le)).1
    have h2 : C_R * |s| ≤ R_x' - R_x :=
      (mul_le_mul_of_nonneg_left (hs.trans (min_le_right _ _)) hCR.le).trans_eq
        (by field_simp [hCR.ne'])
    have hn := norm_sub_le_norm_sub_add_norm_sub (radialCurve j μ x v s) x 0
    simp only [sub_zero] at hn; exact ⟨h1, by linarith⟩
  refine ⟨C_R, C₂, B₂, s_max, hCR, by positivity, by positivity, hs_max_pos, hs_max_le,
    hball, ?_⟩
  intro x hx_sph hx v _ hv g g' g''
  have hder₁ : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦
    ((hφ_c2.differentiable (by norm_num)).differentiableAt
      (x := radialCurve j μ x v s)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_radialCurve j hμ x v s)
  have hder₂ : ∀ s : ℝ, HasDerivAt g' (g'' s) s := fun s ↦
    ((((hφ_c2.contDiffAt (x := radialCurve j μ x v s)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_radialCurve j hμ x v s)).clm_apply (hasDerivAt_radialCurve' j hμ x v s)
  have hg'_0 : g' 0 = fderiv ℝ φ x v := by simp [g', radialCurve_zero, radialCurve'_zero]
  have hg''_0 : g'' 0 = constrainedSecondDeriv j φ x v v := by
    simp only [g'', radialCurve_zero, radialCurve'_zero, radialCurve''_zero,
      constrainedSecondDeriv_def, mem_hilbertSphere_iff.mp hx_sph, map_smul, smul_eq_mul,
      real_inner_self_eq_norm_sq]
    ring
  have hx1 : ‖x‖ ≤ R_x' := hx.trans hRx'.le
  have hg''_bd : |g'' 0| ≤ B₂ := by
    rw [hg''_0, constrainedSecondDeriv_def, mem_hilbertSphere_iff.mp hx_sph]
    have hterm1 : |fderiv ℝ (fderiv ℝ φ) x v v| ≤ H₀ * R_v ^ 2 := by
      have h1 := (abs_clm₂_le _ v v).trans
        (mul_le_mul (mul_le_mul (hLH x hx1).2 hv (norm_nonneg _) hH₀_pos.le)
          hv (norm_nonneg _) (mul_nonneg hH₀_pos.le hRv.le))
      exact h1.trans_eq (by ring)
    have hterm2 : |(fderiv ℝ φ x x / μ) * ⟪j v, j v⟫_ℝ| ≤ L₀ * R_x * (‖j‖ * R_v) ^ 2 / μ := by
      rw [real_inner_self_eq_norm_sq, abs_mul, abs_div, abs_of_pos hμ,
        abs_of_nonneg (sq_nonneg ‖j v‖)]
      have hb := (fderiv ℝ φ x).le_opNorm x; rw [Real.norm_eq_abs] at hb
      have hLx := hb.trans (mul_le_mul (hLH x hx1).1 hx (norm_nonneg x) hL₀_pos.le)
      have hjv : ‖j v‖ ≤ ‖j‖ * R_v :=
        (j.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg j))
      have hjv2 : ‖j v‖ ^ 2 ≤ (‖j‖ * R_v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hjv 2
      exact (mul_le_mul (div_le_div_of_nonneg_right hLx hμ.le) hjv2 (sq_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans (by dsimp [B₂]; linarith))
  refine ⟨hder₁, hder₂, hg'_0, hg''_0, hg''_bd, fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hs1 := hs.trans hs_max_le
  obtain ⟨hb_c, hb_c', hb_c'', hb_c''_bd⟩ := hub hx hv hs1
  have hγs_le := (hball x hx v hv s hs).2
  have hγ'_bd : ‖radialCurve' j μ x v s‖ ≤ B_v' := by
    have h1 := norm_sub_norm_le (radialCurve' j μ x v s) v
    have hcr' : C_R' * |s| ≤ C_R' := mul_le_of_le_one_right hCR'.le hs1
    linarith
  have hs_rpow : |s| ≤ |s| ^ α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hs0 hs1 hα_pos.le hα_le
  have hhold := hM (radialCurve j μ x v s) x hγs_le hx1
  have hdiff_pow : ‖radialCurve j μ x v s - x‖ ^ α ≤ C_R ^ α * |s| ^ α := by
    rw [← Real.mul_rpow hCR.le hs0]; exact Real.rpow_le_rpow (norm_nonneg _) hb_c hα_pos.le
  let γs := radialCurve j μ x v s; let γ's := radialCurve' j μ x v s
  let γ''s := radialCurve'' j μ x v s; let γ''0 := radialCurve'' j μ x v 0
  have hCr_pow_nn : 0 ≤ M * (C_R ^ α * |s| ^ α) :=
    mul_nonneg hM_pos.le (mul_nonneg (Real.rpow_nonneg hCR.le _) (Real.rpow_nonneg hs0 _))
  have hbil : |fderiv ℝ (fderiv ℝ φ) γs γ's γ's - fderiv ℝ (fderiv ℝ φ) x v v| ≤
      (M * C_R ^ α * B_v' ^ 2 + H₀ * C_R' * (B_v' + R_v)) * |s| ^ α := by
    have h1 := bil_diff_le (fderiv ℝ (fderiv ℝ φ) γs) (fderiv ℝ (fderiv ℝ φ) x) γ's v
    have tA : ‖fderiv ℝ (fderiv ℝ φ) γs - fderiv ℝ (fderiv ℝ φ) x‖ * ‖γ's‖ ^ 2 ≤
        M * C_R ^ α * B_v' ^ 2 * |s| ^ α := by
      have hfd := hhold.2.trans (mul_le_mul_of_nonneg_left hdiff_pow hM_pos.le)
      have hsq := pow_le_pow_left₀ (norm_nonneg γ's) hγ'_bd 2
      exact (mul_le_mul hfd hsq (sq_nonneg _) hCr_pow_nn).trans_eq (by ring)
    have tB : ‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖γ's - v‖ * (‖γ's‖ + ‖v‖) ≤
        H₀ * C_R' * (B_v' + R_v) * |s| ^ α := by
      have hmul := mul_le_mul (hLH x hx1).2
        (hb_c'.trans (mul_le_mul_of_nonneg_left hs_rpow hCR'.le)) (norm_nonneg _) hH₀_pos.le
      exact (mul_le_mul hmul (add_le_add hγ'_bd hv) (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg hH₀_pos.le (mul_nonneg hCR'.le (Real.rpow_nonneg hs0 _)))).trans_eq (by ring)
    exact (h1.trans (add_le_add tA tB)).trans_eq (by ring)
  have hlin1 : |(fderiv ℝ φ γs - fderiv ℝ φ x) γ''s| ≤ M * C_R ^ α * B_R'' * |s| ^ α := by
    have hb := (fderiv ℝ φ γs - fderiv ℝ φ x).le_opNorm γ''s; rw [Real.norm_eq_abs] at hb
    exact (hb.trans (mul_le_mul (hhold.1.trans (mul_le_mul_of_nonneg_left hdiff_pow hM_pos.le))
      hb_c''_bd (norm_nonneg _) hCr_pow_nn)).trans_eq (by ring)
  have hlin2 : |fderiv ℝ φ x (γ''s - γ''0)| ≤ L₀ * C_R'' * |s| ^ α := by
    have hb := (fderiv ℝ φ x).le_opNorm (γ''s - γ''0); rw [Real.norm_eq_abs] at hb
    exact (hb.trans (mul_le_mul (hLH x hx1).1 (hb_c''.trans
      (mul_le_mul_of_nonneg_left hs_rpow hCR''.le)) (norm_nonneg _) hL₀_pos.le)).trans_eq
      (by ring)
  have hsplit : g'' s - g'' 0 =
      (fderiv ℝ (fderiv ℝ φ) γs γ's γ's - fderiv ℝ (fderiv ℝ φ) x v v) +
        (fderiv ℝ φ γs - fderiv ℝ φ x) γ''s + fderiv ℝ φ x (γ''s - γ''0) := by
    simp only [g'', γs, γ's, γ''s, γ''0, radialCurve_zero, radialCurve'_zero, sub_apply, map_sub]
    ring
  rw [hsplit]
  have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hbil hlin1))
    hlin2)
  have hcoeff : M * C_R ^ α * B_v' ^ 2 + H₀ * C_R' * (B_v' + R_v) +
      M * C_R ^ α * B_R'' + L₀ * C_R'' ≤ C₂ := by dsimp [C₂]; linarith
  exact hsum.trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hs0 α)))

/-- Second-order Taylor upper bound from `g'' ≤ M₂` on `Icc 0 s_top`. -/
theorem quad_taylor_upper_of_second_deriv_le {g g' g'' : ℝ → ℝ} {s_top M₂ : ℝ}
    (hs_nn : 0 ≤ s_top) (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : ∀ s, HasDerivAt g' (g'' s) s) (hbound : ∀ s ∈ Icc 0 s_top, g'' s ≤ M₂)
    {s : ℝ} (hs : s ∈ Icc 0 s_top) :
    g s - g 0 ≤ g' 0 * s + (M₂ / 2) * s ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ g t - g 0 - g' 0 * t - (M₂ / 2) * t ^ 2
  let h' : ℝ → ℝ := fun t ↦ g' t - g' 0 - M₂ * t
  let h'' : ℝ → ℝ := fun t ↦ g'' t - M₂
  have hh_der : ∀ t, HasDerivAt h (h' t) t := fun t ↦
    ((((hg t).sub_const (g 0)).sub ((hasDerivAt_id t).const_mul (g' 0))).sub
      ((hasDerivAt_pow 2 t).const_mul (M₂ / 2))).congr_deriv (by dsimp [h']; ring)
  have hh'_der : ∀ t, HasDerivAt h' (h'' t) t := fun t ↦
    (((hg' t).sub_const (g' 0)).sub ((hasDerivAt_id t).const_mul M₂)).congr_deriv
      (by dsimp [h'']; ring)
  have hh'_anti : AntitoneOn h' (Icc 0 s_top) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := h'') (convex_Icc 0 s_top)
      (fun t _ ↦ (hh'_der t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh'_der t).hasDerivWithinAt)
      (fun t ht ↦ sub_nonpos.mpr (hbound t (interior_subset ht)))
  have hh_anti : AntitoneOn h (Icc 0 s_top) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := h') (convex_Icc 0 s_top)
      (fun t _ ↦ (hh_der t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_der t).hasDerivWithinAt)
      (fun t ht ↦ by
        simpa [h'] using hh'_anti (left_mem_Icc.mpr hs_nn) (interior_subset ht)
          (interior_subset ht).1)
  have hle := hh_anti (left_mem_Icc.mpr hs_nn) hs hs.1
  have h0 : h 0 = 0 := by simp [h]
  rw [h0] at hle
  dsimp [h] at hle
  linarith

end RadialCurve

/-! ### Continuous unit-vector fields on 2D spaces (Case 2) -/

section TwoDimUnitField

private theorem exists_unit_path_twoDim {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (hdim : Module.finrank ℝ W = 2) (v₁ v₂ : W)
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    ∃ p : C(Icc (0 : ℝ) 1, W),
      p ⟨0, left_mem_Icc.mpr zero_le_one⟩ = v₁ ∧
      p ⟨1, right_mem_Icc.mpr zero_le_one⟩ = v₂ ∧ (∀ s, ‖p s‖ = 1) ∧
      (0 < ⟪v₁, v₂⟫_ℝ → ∀ s, ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ p s = c₁ • v₁ + c₂ • v₂) := by
  by_cases hsum : v₁ + v₂ = 0
  · have hfd : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
    let K : Submodule ℝ W := Submodule.span ℝ {v₁}
    have hv₁_ne : v₁ ≠ 0 := fun h ↦ by simp [h] at hv₁
    have hK : Module.finrank ℝ K = 1 := finrank_span_singleton hv₁_ne
    have hsum_dim := K.finrank_add_finrank_orthogonal
    have : Module.finrank ℝ Kᗮ = 1 := by omega
    let bP := Module.finBasis ℝ Kᗮ
    let z : Kᗮ := bP ⟨0, by omega⟩
    have hz_ne : (z : W) ≠ 0 := fun h ↦ bP.ne_zero ⟨0, by omega⟩ (Subtype.ext h)
    let u : W := ‖(z : W)‖⁻¹ • (z : W)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hz_ne),
        inv_mul_cancel₀ (norm_pos_iff.mpr hz_ne).ne']
    have hu_orth : ⟪v₁, u⟫_ℝ = 0 := by
      rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2, mul_zero]
    let p : C(Icc (0 : ℝ) 1, W) :=
      ⟨fun s ↦ Real.cos (Real.pi * (s : ℝ)) • v₁ + Real.sin (Real.pi * (s : ℝ)) • u,
        by fun_prop⟩
    refine ⟨p, by simp [p], by simp [p, eq_neg_of_add_eq_zero_right hsum], fun s ↦ ?_,
      fun hpos ↦ ?_⟩
    · have hsq : ‖p s‖ ^ 2 = 1 := by
        dsimp [p]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          inner_smul_left, inner_smul_right, hu_orth, mul_zero, mul_zero, mul_zero, add_zero,
          mul_pow, mul_pow, sq_abs, sq_abs, hv₁, hu_norm, one_pow, mul_one, mul_one,
          Real.cos_sq_add_sin_sq]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (p s)])
    · rw [eq_neg_of_add_eq_zero_right hsum, inner_neg_right, real_inner_self_eq_norm_sq, hv₁]
        at hpos
      linarith
  · have hne : ∀ s : Icc (0 : ℝ) 1, (1 - (s : ℝ)) • v₁ + (s : ℝ) • v₂ ≠ 0 := fun s hs0 ↦ by
      have hn := congrArg norm (eq_neg_of_add_eq_zero_left hs0)
      rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hv₁, hv₂,
        mul_one, mul_one, abs_of_nonneg (sub_nonneg.mpr s.2.2), abs_of_nonneg s.2.1] at hn
      have hhalf : (1 / 2 : ℝ) • (v₁ + v₂) = 0 := by
        have h1 : (1 / 2 : ℝ) = 1 - (s : ℝ) := by linarith
        have h2 : (1 / 2 : ℝ) = (s : ℝ) := by linarith
        rw [smul_add]; nth_rw 1 [h1]; nth_rw 1 [h2]; exact hs0
      exact hsum ((smul_eq_zero.mp hhalf).resolve_left (by norm_num))
    let p : C(Icc (0 : ℝ) 1, W) :=
      ⟨fun s ↦ ‖(1 - (s : ℝ)) • v₁ + (s : ℝ) • v₂‖⁻¹ • ((1 - (s : ℝ)) • v₁ + (s : ℝ) • v₂),
        Continuous.smul ((Continuous.norm (by fun_prop)).inv₀
          fun s ↦ norm_ne_zero_iff.mpr (hne s)) (by fun_prop)⟩
    refine ⟨p, by simp [p, hv₁], by simp [p, hv₂], fun s ↦ ?_, fun _ s ↦ ?_⟩
    · have hpos := norm_pos_iff.mpr (hne s)
      dsimp [p]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    · exact ⟨_, _, mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sub_nonneg.mpr s.2.2),
        mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) s.2.1,
        by dsimp [p]; rw [smul_add, smul_smul, smul_smul]⟩

/-- Given a $2$-dimensional inner product space `W` and a continuous family
`L : C(Icc a b, W →L[ℝ] ℝ)`, there exists a continuous unit vector field `w` on `Icc a b` with
`L t (w t) ≤ 2 * ε₁`. -/
theorem exists_continuous_unit_field_twoDim
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (hdim : Module.finrank ℝ W = 2) {a b : ℝ} (hab : a < b)
    (L : C(Icc a b, W →L[ℝ] ℝ)) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ w : C(Icc a b, W), (∀ t : Icc a b, ‖w t‖ = 1) ∧ ∀ t : Icc a b, L t (w t) ≤ 2 * ε₁ := by
  have hfd : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  have hcomp : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let bW := Module.finBasis ℝ W
  have hb0_ne : bW ⟨0, by omega⟩ ≠ 0 := bW.ne_zero _
  let e₀ : W := ‖bW ⟨0, by omega⟩‖⁻¹ • bW ⟨0, by omega⟩
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hb0_ne),
      inv_mul_cancel₀ (norm_pos_iff.mpr hb0_ne).ne']
  have hL_uc : UniformContinuous (fun x : Icc a b ↦ L x) :=
    (isCompact_iff_compactSpace.mp isCompact_Icc).uniformContinuous_of_continuous L.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hL_uc ε₁ hε₁
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hδ_pos (sub_pos.mpr hab))
  let m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_step : (b - a) / m < δ := by
    have hba : 0 < b - a := sub_pos.mpr hab
    calc (b - a) / m = (b - a) * (1 / ((n : ℝ) + 1)) := by simp [m, div_eq_mul_inv]
      _ < (b - a) * (δ / (b - a)) := mul_lt_mul_of_pos_left hn hba
      _ = δ := by field_simp [hba.ne']
  let t_pt : ℕ → ℝ := fun k ↦ a + (k : ℝ) / m * (b - a)
  let t_fn : ℕ → Icc a b := fun k ↦ projIcc a b hab.le (t_pt k)
  have ht_pt_mem : ∀ k ≤ m, t_pt k ∈ Icc a b := fun k hk ↦ by
    have h0 : 0 ≤ (k : ℝ) / m := div_nonneg (Nat.cast_nonneg k) hm_pos.le
    have h1 : (k : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk)
    exact ⟨by dsimp [t_pt]; linarith [mul_nonneg h0 (sub_nonneg.mpr hab.le)],
      by dsimp [t_pt]; linarith [mul_le_of_le_one_left (sub_nonneg.mpr hab.le) h1]⟩
  have ht_fn_val : ∀ k ≤ m, (t_fn k : ℝ) = t_pt k := fun k hk ↦
    congrArg Subtype.val (projIcc_of_mem hab.le (ht_pt_mem k hk))
  let v : ℕ → W := fun k ↦
    if ε₁ ≤ ‖L (t_fn k)‖ then
      (-(‖L (t_fn k)‖⁻¹)) • ((InnerProductSpace.toDual ℝ W).symm (L (t_fn k)))
    else e₀
  have hv_norm : ∀ k : ℕ, ‖v k‖ = 1 := fun k ↦ by
    dsimp [v]; split_ifs with hge
    · have hpos := hε₁.trans_le hge
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hpos,
        LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hpos.ne']
    · exact he₀
  have hsmall_op : ∀ t₁ t₂ : Icc a b, ‖L t₁ - L t₂‖ < ε₁ → ∀ w : W, ‖w‖ = 1 →
      ‖L t₂‖ < ε₁ → L t₁ w ≤ 2 * ε₁ := fun t₁ t₂ hd w hw hlt ↦ by
    have h1 : L t₂ w ≤ ‖L t₂‖ := (le_abs_self _).trans <| by simpa [hw] using (L t₂).le_opNorm w
    have h2 : L t₁ w - L t₂ w ≤ ‖L t₁ - L t₂‖ := (le_abs_self _).trans <| by
      simpa [hw] using (L t₁ - L t₂).le_opNorm w
    linarith
  have hbuild : ∀ k : ℕ, k ≤ m →
      ∃ f : ℝ → W, ContinuousOn f (Icc a (t_pt k)) ∧ f (t_pt k) = v k ∧
        (∀ x ∈ Icc a (t_pt k), ‖f x‖ = 1) ∧
        (∀ x ∈ Icc a (t_pt k), L (projIcc a b hab.le x) (f x) ≤ 2 * ε₁) := by
    intro k
    induction k with
    | zero =>
      intro _
      have ht0 : t_pt 0 = a := by simp [t_pt]
      refine ⟨fun _ ↦ v 0, continuousOn_const, rfl, fun _ _ ↦ hv_norm 0, fun x hx ↦ ?_⟩
      have hxa : x = a := by linarith [hx.1, hx.2, ht0]
      have hproj : projIcc a b hab.le x = t_fn 0 := by
        ext; rw [hxa, ht_fn_val 0 (Nat.zero_le m), ht0]; simp [projIcc_left]
      rw [hproj]
      by_cases h0_lt : ‖L (t_fn 0)‖ < ε₁
      · exact hsmall_op (t_fn 0) (t_fn 0) (by simpa using hε₁) (v 0) (hv_norm 0) h0_lt
      · push Not at h0_lt
        let g₀ : W := (InnerProductSpace.toDual ℝ W).symm (L (t_fn 0))
        have hv0 : v 0 = (-(‖L (t_fn 0)‖⁻¹)) • g₀ := by simp [v, g₀, h0_lt]
        have hg_eval : L (t_fn 0) g₀ = ‖g₀‖ ^ 2 := by
          rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := W)
            (y := L (t_fn 0)) (x := g₀), real_inner_self_eq_norm_sq]
        rw [hv0, map_smul, smul_eq_mul, hg_eval]
        linarith [show 0 ≤ ‖L (t_fn 0)‖⁻¹ * ‖g₀‖ ^ 2 by positivity]
    | succ k ih =>
      intro hkm
      obtain ⟨f_prev, hf_cont, hf_end, hf_norm, hf_val⟩ := ih (Nat.le_of_succ_le hkm)
      have hseg_lt : t_pt k < t_pt (k + 1) := by
        dsimp [t_pt]
        rw [show a + ((k + 1 : ℕ) : ℝ) / m * (b - a) =
          (a + (k : ℝ) / m * (b - a)) + (1 : ℝ) / m * (b - a) by push_cast; ring]
        linarith [show 0 < (1 : ℝ) / m * (b - a) by positivity]
      obtain ⟨p, hp0, hp1, hp_norm, hp_cone⟩ :=
        exists_unit_path_twoDim hdim (v k) (v (k + 1)) (hv_norm k) (hv_norm (k + 1))
      let f_seg : ℝ → W := fun x ↦
        p (projIcc 0 1 zero_le_one ((x - t_pt k) / (t_pt (k + 1) - t_pt k)))
      have hfseg_start : f_seg (t_pt k) = v k := by
        dsimp [f_seg]
        rw [sub_self, zero_div, projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)]
        exact hp0
      have hfseg_end : f_seg (t_pt (k + 1)) = v (k + 1) := by
        dsimp [f_seg]
        rw [div_self (sub_ne_zero.mpr hseg_lt.ne'),
          projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)]
        exact hp1
      let f : ℝ → W := fun x ↦ if x ≤ t_pt k then f_prev x else f_seg x
      have hf_cont' : ContinuousOn f (Icc a (t_pt (k + 1))) := by
        refine ContinuousOn.if ?_ ?_
          (p.continuous.comp (continuous_projIcc.comp (by fun_prop))).continuousOn
        · intro x hx
          have hmem_fr : x ∈ frontier (Iic (t_pt k)) := hx.2
          rw [frontier_Iic] at hmem_fr
          rw [hmem_fr, hf_end, hfseg_start]
        · refine hf_cont.mono fun x hx ↦ ?_
          have hcl : closure {a : ℝ | a ≤ t_pt k} = Iic (t_pt k) := isClosed_Iic.closure_eq
          rw [hcl] at hx; exact ⟨hx.1.1, hx.2⟩
      refine ⟨f, hf_cont', by simp [f, not_le.mpr hseg_lt, hfseg_end], fun x hx ↦ ?_,
        fun x hx ↦ ?_⟩
      · dsimp [f]; split_ifs with hle
        · exact hf_norm x ⟨hx.1, hle⟩
        · exact hp_norm _
      · dsimp [f]; split_ifs with hle
        · exact hf_val x ⟨hx.1, hle⟩
        · have hx_sub : x ∈ Icc (t_pt k) (t_pt (k + 1)) := ⟨(not_le.mp hle).le, hx.2⟩
          let xI : Icc a b := projIcc a b hab.le x
          have hxI_val : (xI : ℝ) = x :=
            congrArg Subtype.val
              (projIcc_of_mem hab.le ⟨hx.1, hx.2.trans (ht_pt_mem (k + 1) hkm).2⟩)
          have hstep_len : t_pt (k + 1) - t_pt k = (b - a) / m := by dsimp [t_pt]; push_cast; ring
          have hdL0 : ‖L xI - L (t_fn k)‖ < ε₁ := by
            simpa [dist_eq_norm] using hδ <| by
              rw [Subtype.dist_eq, Real.dist_eq, hxI_val, ht_fn_val k (by omega),
                abs_of_nonneg (sub_nonneg.mpr hx_sub.1)]
              linarith [hx_sub.2]
          have hdL1 : ‖L xI - L (t_fn (k + 1))‖ < ε₁ := by
            simpa [dist_eq_norm] using hδ <| by
              rw [Subtype.dist_eq, Real.dist_eq, hxI_val, ht_fn_val (k + 1) hkm, abs_sub_comm,
                abs_of_nonneg (sub_nonneg.mpr hx_sub.2)]
              linarith [hx_sub.1]
          by_cases h0_lt : ‖L (t_fn k)‖ < ε₁
          · exact hsmall_op xI (t_fn k) hdL0 (f_seg x) (hp_norm _) h0_lt
          · by_cases h1_lt : ‖L (t_fn (k + 1))‖ < ε₁
            · exact hsmall_op xI (t_fn (k + 1)) hdL1 (f_seg x) (hp_norm _) h1_lt
            · push Not at h0_lt h1_lt
              let g₀ : W := (InnerProductSpace.toDual ℝ W).symm (L (t_fn k))
              let g₁ : W := (InnerProductSpace.toDual ℝ W).symm (L (t_fn (k + 1)))
              have hg₀_norm : ‖g₀‖ = ‖L (t_fn k)‖ := LinearIsometryEquiv.norm_map _ _
              have hg₁_norm : ‖g₁‖ = ‖L (t_fn (k + 1))‖ := LinearIsometryEquiv.norm_map _ _
              have hg_diff : ‖g₀ - g₁‖ < ε₁ := by
                have heq : g₀ - g₁ =
                    (InnerProductSpace.toDual ℝ W).symm (L (t_fn k) - L (t_fn (k + 1))) := by
                  simp [g₀, g₁]
                rw [heq, LinearIsometryEquiv.norm_map, norm_sub_rev]
                simpa [dist_eq_norm, norm_sub_rev] using hδ <| by
                  rw [Subtype.dist_eq, Real.dist_eq, ht_fn_val k (by omega),
                    ht_fn_val (k + 1) hkm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hseg_lt.le),
                    hstep_len]
                  exact hm_step
              have hinner_g : 0 < ⟪g₀, g₁⟫_ℝ := by
                have hid : 2 * ⟪g₀, g₁⟫_ℝ = ‖g₀‖ ^ 2 + ‖g₁‖ ^ 2 - ‖g₀ - g₁‖ ^ 2 := by
                  rw [norm_sub_sq_real]; ring
                have hsq1 : ε₁ ^ 2 ≤ ‖g₁‖ ^ 2 := pow_le_pow_left₀ hε₁.le (hg₁_norm ▸ h1_lt) 2
                have hsq2 : ‖g₀ - g₁‖ ^ 2 < ε₁ ^ 2 := by
                  rw [sq_lt_sq₀ (norm_nonneg _) hε₁.le]; exact hg_diff
                have hsq0 : 0 < ‖g₀‖ ^ 2 := sq_pos_of_pos (hε₁.trans_le (hg₀_norm ▸ h0_lt))
                linarith
              have hvk_eq : v k = (-(‖L (t_fn k)‖⁻¹)) • g₀ := by simp [v, g₀, h0_lt]
              have hvk1_eq : v (k + 1) = (-(‖L (t_fn (k + 1))‖⁻¹)) • g₁ := by
                simp [v, g₁, h1_lt]
              have hinner_v : 0 < ⟪v k, v (k + 1)⟫_ℝ := by
                rw [hvk_eq, hvk1_eq, real_inner_smul_left, real_inner_smul_right,
                  ← mul_assoc, neg_mul_neg]
                exact mul_pos (mul_pos (inv_pos.mpr (hε₁.trans_le h0_lt))
                  (inv_pos.mpr (hε₁.trans_le h1_lt))) hinner_g
              obtain ⟨c₁, c₂, hc₁, hc₂, hcone⟩ := hp_cone hinner_v _
              have hL0_vk : L (t_fn k) (v k) ≤ 0 := by
                have hg_eval : L (t_fn k) g₀ = ‖g₀‖ ^ 2 := by
                  rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := W) (y := L (t_fn k))
                    (x := g₀), real_inner_self_eq_norm_sq]
                rw [hvk_eq, map_smul, smul_eq_mul, hg_eval]
                linarith [show 0 ≤ ‖L (t_fn k)‖⁻¹ * ‖g₀‖ ^ 2 by positivity]
              have hL0_vk1 : L (t_fn k) (v (k + 1)) ≤ 0 := by
                have hg_eval : L (t_fn k) g₁ = ⟪g₀, g₁⟫_ℝ :=
                  (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := W) (y := L (t_fn k))
                    (x := g₁)).symm
                rw [hvk1_eq, map_smul, smul_eq_mul, hg_eval]
                linarith [mul_nonneg (inv_nonneg.mpr (norm_nonneg (L (t_fn (k + 1))))) hinner_g.le]
              have hL0_fx : L (t_fn k) (f_seg x) ≤ 0 := by
                change L (t_fn k) (p _) ≤ 0
                rw [hcone, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
                exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc₁ hL0_vk)
                  (mul_nonpos_of_nonneg_of_nonpos hc₂ hL0_vk1)
              have hnorm_seg : ‖f_seg x‖ = 1 := hp_norm _
              have h2 : L xI (f_seg x) - L (t_fn k) (f_seg x) ≤ ‖L xI - L (t_fn k)‖ :=
                (le_abs_self _).trans <| by
                  simpa [Real.norm_eq_abs, hnorm_seg] using (L xI - L (t_fn k)).le_opNorm (f_seg x)
              linarith
  obtain ⟨f, hf_cont, _, hf_norm, hf_val⟩ := hbuild m le_rfl
  have htm_eq : t_pt m = b := by dsimp [t_pt]; rw [div_self hm_pos.ne', one_mul]; ring
  rw [htm_eq] at hf_cont hf_norm hf_val
  refine ⟨⟨fun t ↦ f t.1, continuousOn_iff_continuous_domRestrict.mp hf_cont⟩,
    fun t ↦ hf_norm t.1 t.2, fun t ↦ ?_⟩
  have hproj : projIcc a b hab.le t.1 = t := projIcc_of_mem hab.le t.2
  have hv := hf_val t.1 t.2
  rwa [hproj] at hv

end TwoDimUnitField

/-! ### Oblique tangent projection and second-derivative stability -/

section ObliqueProjection

/-- Oblique projection `w - (⟪j x, j w⟫_ℝ / μ) • x` onto `hilbertSphereTangent j x`. -/
noncomputable def obliqueProj {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →L[ℝ] H) (μ : ℝ) (x w : E) : E :=
  w - (⟪j x, j w⟫_ℝ / μ) • x

/-- Continuous linear operator version of `PaperLib.CalculusOfVariations.obliqueProj j μ x`. -/
noncomputable def obliqueProjCLM {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →L[ℝ] H) (μ : ℝ) (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E -
    μ⁻¹ • ContinuousLinearMap.smulRightL ℝ E E ((innerSL ℝ (j x)).comp j) x

/-- Pointwise evaluation of `PaperLib.CalculusOfVariations.obliqueProjCLM`. -/
@[simp]
theorem obliqueProjCLM_apply {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →L[ℝ] H) (μ : ℝ) (x w : E) : obliqueProjCLM j μ x w = obliqueProj j μ x w := by
  dsimp [obliqueProjCLM, obliqueProj]
  rw [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_smul, div_eq_inv_mul, mul_comm]

/-- Continuity of `x ↦ PaperLib.CalculusOfVariations.obliqueProjCLM j μ x` in operator norm. -/
theorem continuous_obliqueProjCLM {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →L[ℝ] H) (μ : ℝ) : Continuous (obliqueProjCLM j μ) := by
  have h1 : Continuous (fun x : E ↦ (innerSL ℝ (j x)).comp j) :=
    (ContinuousLinearMap.compL ℝ E H ℝ |>.flip j).continuous.comp
      ((InnerProductSpace.toDualMap ℝ H).continuous.comp j.continuous)
  exact continuous_const.sub
    (((ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp₂ h1 continuous_id).const_smul μ⁻¹)

/-- Displacement estimate `‖obliqueProj j μ x w - w‖ ≤ (‖x‖ / μ) * ‖x - u‖` for unit
`w ∈ hilbertSphereTangent j u`. -/
theorem obliqueProj_sub_norm_le {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {j : E →L[ℝ] H} (hj : ‖j‖ ≤ 1) {μ : ℝ} (hμ : 0 < μ) {u x w : E}
    (hw : w ∈ hilbertSphereTangent j u) (hw_norm : ‖w‖ = 1) :
    ‖obliqueProj j μ x w - w‖ ≤ (‖x‖ / μ) * ‖x - u‖ := by
  have heq : obliqueProj j μ x w - w = (-(⟪j x, j w⟫_ℝ / μ)) • x := by
    dsimp [obliqueProj]; module
  have hin : ⟪j x, j w⟫_ℝ = ⟪j (x - u), j w⟫_ℝ := by
    rw [map_sub, inner_sub_left, mem_hilbertSphereTangent_iff.mp hw, sub_zero]
  have habs : |⟪j x, j w⟫_ℝ| ≤ ‖x - u‖ := by
    rw [hin]
    have hcs := abs_real_inner_le_norm (j (x - u)) (j w)
    have h1 : ‖j (x - u)‖ ≤ ‖x - u‖ :=
      (j.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hj)
    have h2 : ‖j w‖ ≤ 1 := (j.le_opNorm _).trans (by rw [hw_norm, mul_one]; exact hj)
    exact hcs.trans ((mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))
  rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hμ]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right habs hμ.le)
    (norm_nonneg x)).trans_eq (by ring)

/-- Definitional equality for `PaperLib.CalculusOfVariations.obliqueProj`. -/
theorem obliqueProj_def {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →L[ℝ] H) (μ : ℝ) (x w : E) :
    obliqueProj j μ x w = w - (⟪j x, j w⟫_ℝ / μ) • x := by rfl

/-- Definitional equality for `PaperLib.CalculusOfVariations.obliqueProjCLM`. -/
theorem obliqueProjCLM_def {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →L[ℝ] H) (μ : ℝ) (x : E) :
    obliqueProjCLM j μ x = ContinuousLinearMap.id ℝ E -
      μ⁻¹ • ContinuousLinearMap.smulRightL ℝ E E ((innerSL ℝ (j x)).comp j) x := by rfl

/-- Local stability of `PaperLib.CalculusOfVariations.constrainedSecondDeriv` under small sphere
perturbations and `PaperLib.CalculusOfVariations.obliqueProj`. -/
theorem constrainedSecondDeriv_obliqueProj_sub_le {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {j : E →L[ℝ] H} (hj : ‖j‖ ≤ 1) {μ : ℝ} (hμ : 0 < μ) {φ : E → ℝ} {α : ℝ}
    (hα_pos : 0 < α) {K M L₀ H₀ C_P C₃ η₀ : ℝ}
    (hM_pos : 0 < M) (hL₀_pos : 0 < L₀) (hH₀_pos : 0 < H₀) (hη₀_pos : 0 < η₀)
    (hη₀_rpow : η₀ ≤ η₀ ^ α)
    (hM : ∀ u₁ u₂, ‖u₁‖ ≤ K + 1 → ‖u₂‖ ≤ K + 1 →
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
        ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α)
    (hLH : ∀ u, ‖u‖ ≤ K + 1 → ‖fderiv ℝ φ u‖ ≤ L₀ ∧ ‖fderiv ℝ (fderiv ℝ φ) u‖ ≤ H₀)
    (hC₃ : 4 * M + 3 * H₀ * C_P +
      (4 * (M * (K + 1) + L₀) / μ + 3 * L₀ * (K + 1) * C_P / μ) ≤ C₃)
    {x u w : E} (hx_sph : x ∈ hilbertSphere j μ) (hu_sph : u ∈ hilbertSphere j μ)
    (hx_bd : ‖x‖ ≤ K + 1) (hu_bd : ‖u‖ ≤ K + 1) (hx_near : ‖x - u‖ ≤ η₀)
    (hw_n : ‖w‖ = 1) (hv'_sub : ‖obliqueProj j μ x w - w‖ ≤ C_P * η₀)
    (hv'_bd : ‖obliqueProj j μ x w‖ ≤ 2) :
    |constrainedSecondDeriv j φ x (obliqueProj j μ x w) (obliqueProj j μ x w) -
      constrainedSecondDeriv j φ u w w| ≤ C₃ * η₀ ^ α := by
  let v' := obliqueProj j μ x w
  have hHold := hM x u hx_bd hu_bd
  have hpow : ‖x - u‖ ^ α ≤ η₀ ^ α := Real.rpow_le_rpow (norm_nonneg _) hx_near hα_pos.le
  have hCP_nn : 0 ≤ C_P := by
    have : 0 ≤ C_P * η₀ := (norm_nonneg _).trans hv'_sub
    exact nonneg_of_mul_nonneg_left this hη₀_pos
  have hbil : |fderiv ℝ (fderiv ℝ φ) x v' v' - fderiv ℝ (fderiv ℝ φ) u w w| ≤
      (4 * M + 3 * H₀ * C_P) * η₀ ^ α := by
    have hb := bil_diff_le (fderiv ℝ (fderiv ℝ φ) x) (fderiv ℝ (fderiv ℝ φ) u) v' w
    have tA : ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) u‖ * ‖v'‖ ^ 2 ≤ 4 * M * η₀ ^ α := by
      have hsq : ‖v'‖ ^ 2 ≤ 4 := (pow_le_pow_left₀ (norm_nonneg _) hv'_bd 2).trans_eq (by norm_num)
      exact (mul_le_mul (hHold.2.trans (mul_le_mul_of_nonneg_left hpow hM_pos.le)) hsq
        (sq_nonneg _) (mul_nonneg hM_pos.le (Real.rpow_nonneg hη₀_pos.le _))).trans_eq (by ring)
    have tB : ‖fderiv ℝ (fderiv ℝ φ) u‖ * ‖v' - w‖ * (‖v'‖ + ‖w‖) ≤ 3 * H₀ * C_P * η₀ ^ α :=
      (mul_le_mul (mul_le_mul (hLH u hu_bd).2 (hv'_sub.trans (mul_le_mul_of_nonneg_left hη₀_rpow
        hCP_nn)) (norm_nonneg _) hH₀_pos.le) (by linarith : ‖v'‖ + ‖w‖ ≤ 3)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hH₀_pos.le
          (mul_nonneg hCP_nn (Real.rpow_nonneg hη₀_pos.le _)))).trans_eq (by ring)
    exact (hb.trans (add_le_add tA tB)).trans_eq (by ring)
  have hlag : |(fderiv ℝ φ x x / ‖j x‖ ^ 2) * ⟪j v', j v'⟫_ℝ -
      (fderiv ℝ φ u u / ‖j u‖ ^ 2) * ⟪j w, j w⟫_ℝ| ≤
      (4 * (M * (K + 1) + L₀) / μ + 3 * L₀ * (K + 1) * C_P / μ) * η₀ ^ α := by
    rw [mem_hilbertSphere_iff.mp hx_sph, mem_hilbertSphere_iff.mp hu_sph,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    rw [show (fderiv ℝ φ x x / μ) * ‖j v'‖ ^ 2 - (fderiv ℝ φ u u / μ) * ‖j w‖ ^ 2 =
      ((fderiv ℝ φ x x - fderiv ℝ φ u u) / μ) * ‖j v'‖ ^ 2 +
        (fderiv ℝ φ u u / μ) * (‖j v'‖ ^ 2 - ‖j w‖ ^ 2) by ring]
    have hK1 : 0 ≤ K + 1 := (norm_nonneg x).trans hx_bd
    have hd_val : |fderiv ℝ φ x x - fderiv ℝ φ u u| ≤ (M * (K + 1) + L₀) * η₀ ^ α := by
      rw [show fderiv ℝ φ x x - fderiv ℝ φ u u =
        (fderiv ℝ φ x - fderiv ℝ φ u) x + fderiv ℝ φ u (x - u) by
        rw [sub_apply, map_sub]; ring]
      have t1 := ((fderiv ℝ φ x - fderiv ℝ φ u).le_opNorm x).trans
        (mul_le_mul (hHold.1.trans (mul_le_mul_of_nonneg_left hpow hM_pos.le)) hx_bd
          (norm_nonneg _) (mul_nonneg hM_pos.le (Real.rpow_nonneg hη₀_pos.le _)))
      have t2 := ((fderiv ℝ φ u).le_opNorm (x - u)).trans
        (mul_le_mul (hLH u hu_bd).1 (hx_near.trans hη₀_rpow) (norm_nonneg _) hL₀_pos.le)
      rw [Real.norm_eq_abs] at t1 t2
      exact ((abs_add_le _ _).trans (add_le_add t1 t2)).trans_eq (by ring)
    have hjv'_sq : ‖j v'‖ ^ 2 ≤ 4 := by
      have h1 : ‖j v'‖ ≤ 2 := (j.le_opNorm v').trans
        ((mul_le_mul_of_nonneg_right hj (norm_nonneg v')).trans (by linarith))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by norm_num)
    have hj_diff : |‖j v'‖ ^ 2 - ‖j w‖ ^ 2| ≤ 3 * C_P * η₀ ^ α := by
      rw [show ‖j v'‖ ^ 2 - ‖j w‖ ^ 2 = (‖j v'‖ - ‖j w‖) * (‖j v'‖ + ‖j w‖) by ring, abs_mul]
      have h1 : |‖j v'‖ - ‖j w‖| ≤ C_P * η₀ ^ α := (abs_norm_sub_norm_le _ _).trans <| by
        rw [← map_sub]
        exact (j.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hj).trans
          (hv'_sub.trans (mul_le_mul_of_nonneg_left hη₀_rpow hCP_nn)))
      have h2 : |‖j v'‖ + ‖j w‖| ≤ 3 := by
        rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        have ha := (j.le_opNorm v').trans (mul_le_of_le_one_left (norm_nonneg _) hj)
        have hb := (j.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hj)
        linarith
      exact (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hCP_nn
        (Real.rpow_nonneg hη₀_pos.le _))).trans_eq (by ring)
    have hfu : |fderiv ℝ φ u u| ≤ L₀ * (K + 1) := by
      have hb := (fderiv ℝ φ u).le_opNorm u; rw [Real.norm_eq_abs] at hb
      exact hb.trans (mul_le_mul (hLH u hu_bd).1 hu_bd (norm_nonneg _) hL₀_pos.le)
    have ht1 : |((fderiv ℝ φ x x - fderiv ℝ φ u u) / μ) * ‖j v'‖ ^ 2| ≤
        (4 * (M * (K + 1) + L₀) / μ) * η₀ ^ α := by
      rw [abs_mul, abs_div, abs_of_pos hμ, abs_of_nonneg (sq_nonneg ‖j v'‖)]
      exact (mul_le_mul (div_le_div_of_nonneg_right hd_val hμ.le) hjv'_sq (sq_nonneg _)
        (by positivity)).trans_eq (by ring)
    have ht2 : |(fderiv ℝ φ u u / μ) * (‖j v'‖ ^ 2 - ‖j w‖ ^ 2)| ≤
        (3 * L₀ * (K + 1) * C_P / μ) * η₀ ^ α := by
      rw [abs_mul, abs_div, abs_of_pos hμ]
      exact (mul_le_mul (div_le_div_of_nonneg_right hfu hμ.le) hj_diff (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
  rw [show constrainedSecondDeriv j φ x v' v' - constrainedSecondDeriv j φ u w w =
    (fderiv ℝ (fderiv ℝ φ) x v' v' - fderiv ℝ (fderiv ℝ φ) u w w) -
      ((fderiv ℝ φ x x / ‖j x‖ ^ 2) * ⟪j v', j v'⟫_ℝ -
        (fderiv ℝ φ u u / ‖j u‖ ^ 2) * ⟪j w, j w⟫_ℝ) by
    rw [constrainedSecondDeriv_def, constrainedSecondDeriv_def]; ring]
  exact ((abs_sub _ _).trans (add_le_add hbil hlag)).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hC₃ (Real.rpow_nonneg hη₀_pos.le _)))

end ObliqueProjection

end PaperLib.CalculusOfVariations
