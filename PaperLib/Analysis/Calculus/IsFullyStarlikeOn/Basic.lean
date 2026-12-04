/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicMapping.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Fully Starlike Planar Mappings and Wirtinger Calculus for Poly-Analytic Functions

This module develops foundational definitions, Wirtinger differential identities, polar angular
derivative formulas, and PDE characterizations for planar mappings and poly-analytic functions on
top of canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms:

- Poly-analytic functions `∑ k ∈ range m, conj z ^ k * f k z` and reduced poly-analytic functions
  `∑ k ∈ range m, (‖z‖ ^ 2 : ℂ) ^ k * f k z` of order `m` on open planar domains, together with
  smoothness (`C^∞` / `C^1`) and evaluation at the origin.
- Angular maximum and minimum directional derivative characterizations of
  `Complex.maxDirectionalStretch` and `Complex.minDirectionalStretch`.
- Fully starlike mappings `PaperLib.Complex.IsFullyStarlikeOn` on concentric open disks
  `Metric.ball 0 r`, witnessed positively by the identity map and negatively by complex
  conjugation, together with the polar logarithmic and argument derivative identities.
- Explicit holomorphic and conjugate Wirtinger derivatives of poly-analytic and reduced
  poly-analytic functions.
- Iterated conjugate Wirtinger derivatives `∂^n F / ∂\bar{z}^n` and the necessary and sufficient
  `m`-fold Cauchy–Riemann PDE characterization `∂^m F / ∂\bar{z}^m = 0` for poly-analytic
  functions of order `m`.

## Main definitions

- `PaperLib.Complex.polyAnalyticFun`: poly-analytic representation
  `∑ k ∈ range m, conj z ^ k * f k z`.
- `PaperLib.Complex.reducedPolyAnalyticFun`: reduced poly-analytic representation
  `∑ k ∈ range m, (‖z‖ ^ 2 : ℂ) ^ k * f k z`.
- `PaperLib.Complex.IsFullyStarlikeOn`: fully starlike mappings on concentric disks, using
  canonical `Complex.IsSensePreservingOn`.
- `PaperLib.Complex.iteratedConjWirtingerDeriv`: iterated `n`-fold conjugate Wirtinger derivative
  `∂^n F / ∂\bar{z}^n`.

## Main results

- `PaperLib.Complex.reducedPolyAnalyticFun_eq_polyAnalyticFun`,
  `PaperLib.Complex.contDiffOn_infty_polyAnalyticFun`,
  `PaperLib.Complex.contDiffOn_reducedPolyAnalyticFun`: identification of reduced poly-analytic
  functions with poly-analytic functions and smoothness on open sets.
- `PaperLib.Complex.isGreatest_norm_dir_deriv`, `PaperLib.Complex.isLeast_norm_dir_deriv`:
  angular maximum and minimum characterizations of `Complex.maxDirectionalStretch` and
  `Complex.minDirectionalStretch`.
- `PaperLib.Complex.isFullyStarlikeOn_id`, `PaperLib.Complex.not_isFullyStarlikeOn_conj`: positive
  and negative witnesses for `PaperLib.Complex.IsFullyStarlikeOn`.
- `PaperLib.Complex.hasDerivAt_im_log_polar`, `PaperLib.Complex.hasDerivAt_arg_polar`: polar
  angular derivative identity
  `∂_t arg F(r e^{it}) = ∂_t Im(log F(r e^{it})) = Re((z F_z - \bar{z} F_{\bar{z}}) / F)`.
- `PaperLib.Complex.wirtingerDeriv_polyAnalyticFun`,
  `PaperLib.Complex.conjWirtingerDeriv_polyAnalyticFun`,
  `PaperLib.Complex.wirtingerDeriv_reducedPolyAnalyticFun`,
  `PaperLib.Complex.conjWirtingerDeriv_reducedPolyAnalyticFun`: explicit Wirtinger derivatives of
  poly-analytic and reduced poly-analytic functions.
- `PaperLib.Complex.iteratedConjWirtingerDeriv_polyAnalyticFun_eq_zero`,
  `PaperLib.Complex.exists_eqOn_polyAnalyticFun_iff_iteratedConjWirtingerDeriv_eq_zero`: necessary
  and sufficient PDE characterization `∂^m F / ∂\bar{z}^m = 0` for poly-analytic functions of
  order `m`.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company,
  ISBN 0-07-100276-6.
* [L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*][hormander2003] (2003), Classics in Mathematics,
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.

## Tags

polyanalytic, fully starlike, Wirtinger derivative, directional stretch, polar derivative
-/

public section

open Complex
open ComplexConjugate Filter Finset Metric Set Topology
open scoped ContDiff

namespace PaperLib.Complex

/-! ### Poly-analytic and reduced poly-analytic functions -/

/-- A poly-analytic function of order `m` constructed from analytic components `f : ℕ → ℂ → ℂ`,
given by `F(z) = ∑_{k=0}^{m-1} \bar{z}^k f_k(z)`. -/
def polyAnalyticFun (m : ℕ) (f : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ range m, (conj z) ^ k * f k z

/-- Pointwise unfolding formula for `PaperLib.Complex.polyAnalyticFun`. -/
lemma polyAnalyticFun_def (m : ℕ) (f : ℕ → ℂ → ℂ) (z : ℂ) :
    polyAnalyticFun m f z = ∑ k ∈ range m, (conj z) ^ k * f k z := by
  rfl

/-- A reduced poly-analytic function of order `m` constructed from analytic components
`f : ℕ → ℂ → ℂ`, given by `F(z) = ∑_{k=0}^{m-1} |z|^{2k} f_k(z)`. -/
noncomputable def reducedPolyAnalyticFun (m : ℕ) (f : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ range m, ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k * f k z

/-- Pointwise unfolding formula for `PaperLib.Complex.reducedPolyAnalyticFun`. -/
lemma reducedPolyAnalyticFun_def (m : ℕ) (f : ℕ → ℂ → ℂ) (z : ℂ) :
    reducedPolyAnalyticFun m f z = ∑ k ∈ range m, ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k * f k z := by
  rfl

/-- Every reduced poly-analytic function of order `m` is a poly-analytic function of order `m`
with `k`-th analytic component `z ↦ z^k f_k(z)`. -/
theorem reducedPolyAnalyticFun_eq_polyAnalyticFun (m : ℕ) (f : ℕ → ℂ → ℂ) (z : ℂ) :
    reducedPolyAnalyticFun m f z = polyAnalyticFun m (fun k w ↦ w ^ k * f k w) z := by
  rw [reducedPolyAnalyticFun_def, polyAnalyticFun_def]
  refine sum_congr rfl fun k _ ↦ ?_
  have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← normSq_eq_norm_sq, normSq_eq_conj_mul_self]
  rw [hnorm, mul_pow, mul_assoc]

private lemma reducedPolyAnalyticFun_eq_polyAnalyticFun_fun (m : ℕ) (f : ℕ → ℂ → ℂ) :
    reducedPolyAnalyticFun m f = polyAnalyticFun m (fun k w ↦ w ^ k * f k w) :=
  funext (reducedPolyAnalyticFun_eq_polyAnalyticFun m f)

private lemma sum_Ico_conj_zero_mul_eq_zero {m : ℕ} (g : ℕ → ℂ) :
    ∑ k ∈ Ico 1 m, (conj (0 : ℂ)) ^ k * g k = 0 := by
  refine sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (mem_Ico.mp hk).1; omega
  simp [zero_pow hk0]

/-- At `z = 0`, a poly-analytic function of order `m ≥ 1` evaluates to `f_0(0)`. -/
theorem polyAnalyticFun_zero {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℂ → ℂ) :
    polyAnalyticFun m f 0 = f 0 0 := by
  rw [polyAnalyticFun_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm,
    sum_Ico_conj_zero_mul_eq_zero]
  simp

/-- At `z = 0`, a reduced poly-analytic function of order `m ≥ 1` evaluates to `f_0(0)`. -/
theorem reducedPolyAnalyticFun_zero {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℂ → ℂ) :
    reducedPolyAnalyticFun m f 0 = f 0 0 := by
  rw [reducedPolyAnalyticFun_eq_polyAnalyticFun, polyAnalyticFun_zero hm]
  simp

/-- If each analytic component `f_k` is complex-differentiable on an open set `Ω`, then the
poly-analytic function `polyAnalyticFun m f` is smooth (`C^∞`) over `ℝ` on `Ω`. -/
theorem contDiffOn_infty_polyAnalyticFun {Ω : Set ℂ} (hΩ : IsOpen Ω) {m : ℕ} {f : ℕ → ℂ → ℂ}
    (hf : ∀ k ∈ range m, DifferentiableOn ℂ (f k) Ω) :
    ContDiffOn ℝ ∞ (polyAnalyticFun m f) Ω := by
  have hfun : polyAnalyticFun m f = fun z ↦ ∑ k ∈ range m, (conj z) ^ k * f k z := rfl
  rw [hfun]
  refine ContDiffOn.sum fun k hk ↦ ?_
  have hconj : ContDiffOn ℝ ∞ (fun z : ℂ ↦ (conj z) ^ k) Ω :=
    (conjCLE.contDiff.pow k).contDiffOn
  have hfk : ContDiffOn ℝ ∞ (f k) Ω :=
    ((((hf k hk).analyticOnNhd hΩ).contDiffOn hΩ.uniqueDiffOn).restrict_scalars ℝ).of_le le_top
  exact hconj.mul hfk

/-- If each analytic component `f_k` is complex-differentiable on an open set `Ω`, then the
poly-analytic function `polyAnalyticFun m f` is continuously real-differentiable (`C^1`) on `Ω`. -/
theorem contDiffOn_polyAnalyticFun {Ω : Set ℂ} (hΩ : IsOpen Ω) {m : ℕ} {f : ℕ → ℂ → ℂ}
    (hf : ∀ k ∈ range m, DifferentiableOn ℂ (f k) Ω) :
    ContDiffOn ℝ 1 (polyAnalyticFun m f) Ω :=
  (contDiffOn_infty_polyAnalyticFun hΩ hf).of_le (WithTop.coe_le_coe.mpr le_top)

/-- If each analytic component `f_k` is complex-differentiable on an open set `Ω`, then the
reduced poly-analytic function `reducedPolyAnalyticFun m f` is `C^1` over `ℝ` on `Ω`. -/
theorem contDiffOn_reducedPolyAnalyticFun {Ω : Set ℂ} (hΩ : IsOpen Ω) {m : ℕ} {f : ℕ → ℂ → ℂ}
    (hf : ∀ k ∈ range m, DifferentiableOn ℂ (f k) Ω) :
    ContDiffOn ℝ 1 (reducedPolyAnalyticFun m f) Ω := by
  rw [reducedPolyAnalyticFun_eq_polyAnalyticFun_fun]
  refine contDiffOn_polyAnalyticFun hΩ fun k hk ↦ ?_
  exact (differentiableOn_id.pow k).mul (hf k hk)

/-! ### Extremal directional stretch, fully starlike mappings, and polar angular derivative -/

private lemma norm_dir_deriv_eq_planar (F : ℂ → ℂ) (z : ℂ) (θ : ℝ) :
    ‖exp (I * θ) * TauCeti.wirtingerDeriv F z 1 +
        exp (-I * θ) * TauCeti.conjWirtingerDeriv F z 1‖ =
      ‖planarWirtingerDeriv F z + exp (-2 * I * (θ : ℂ)) * planarWirtingerDerivBar F z‖ := by
  rw [← planarWirtingerDeriv_apply, ← planarWirtingerDerivBar_apply]
  have hfac : exp (I * (θ : ℂ)) * planarWirtingerDeriv F z +
      exp (-I * (θ : ℂ)) * planarWirtingerDerivBar F z =
      exp (I * (θ : ℂ)) *
        (planarWirtingerDeriv F z + exp (-2 * I * (θ : ℂ)) * planarWirtingerDerivBar F z) := by
    rw [mul_add, ← mul_assoc, ← exp_add]
    have hexp : I * (θ : ℂ) + -2 * I * (θ : ℂ) = -I * (θ : ℂ) := by ring
    rw [hexp]
  have hnorm : ‖exp (I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm, norm_exp_ofReal_mul_I]
  rw [hfac, norm_mul, hnorm, one_mul]

/-- The maximal directional stretch `Complex.maxDirectionalStretch F z` equals the maximum of the
directional derivative modulus `|e^{iθ} F_z(z) + e^{-iθ} F_{\bar{z}}(z)|` over `θ ∈ [0, 2π]`. -/
theorem isGreatest_norm_dir_deriv (F : ℂ → ℂ) (z : ℂ) :
    IsGreatest
      ((fun θ : ℝ ↦
        ‖exp (I * θ) * TauCeti.wirtingerDeriv F z 1 +
          exp (-I * θ) * TauCeti.conjWirtingerDeriv F z 1‖) '' Icc 0 (2 * Real.pi))
      (maxDirectionalStretch F z) := by
  have hfun : (fun θ : ℝ ↦
      ‖exp (I * θ) * TauCeti.wirtingerDeriv F z 1 +
        exp (-I * θ) * TauCeti.conjWirtingerDeriv F z 1‖) =
      fun θ : ℝ ↦
        ‖planarWirtingerDeriv F z + exp (-2 * I * (θ : ℂ)) * planarWirtingerDerivBar F z‖ :=
    funext (norm_dir_deriv_eq_planar F z)
  rw [hfun]
  exact isGreatest_norm_add_exp_mul_planarWirtingerDerivBar F z

/-- The minimal directional stretch `Complex.minDirectionalStretch F z` equals the minimum of the
directional derivative modulus `|e^{iθ} F_z(z) + e^{-iθ} F_{\bar{z}}(z)|` over `θ ∈ [0, 2π]`. -/
theorem isLeast_norm_dir_deriv (F : ℂ → ℂ) (z : ℂ) :
    IsLeast
      ((fun θ : ℝ ↦
        ‖exp (I * θ) * TauCeti.wirtingerDeriv F z 1 +
          exp (-I * θ) * TauCeti.conjWirtingerDeriv F z 1‖) '' Icc 0 (2 * Real.pi))
      (minDirectionalStretch F z) := by
  have hfun : (fun θ : ℝ ↦
      ‖exp (I * θ) * TauCeti.wirtingerDeriv F z 1 +
        exp (-I * θ) * TauCeti.conjWirtingerDeriv F z 1‖) =
      fun θ : ℝ ↦
        ‖planarWirtingerDeriv F z + exp (-2 * I * (θ : ℂ)) * planarWirtingerDerivBar F z‖ :=
    funext (norm_dir_deriv_eq_planar F z)
  rw [hfun]
  exact isLeast_norm_add_exp_mul_planarWirtingerDerivBar F z

/-- A function `F : ℂ → ℂ` is *fully starlike* on the open disk `ball 0 r` if it is `C^1` and
sense-preserving on `ball 0 r`, maps `0` to `0` while remaining nonzero on `ball 0 r \ {0}`, maps
every concentric subdisk `ball 0 r₀` (`0 < r₀ < r`) onto a domain starlike with respect to `0`, and
satisfies the angular starlikeness inequality
`Re((z F_z(z) - \bar{z} F_{\bar{z}}(z)) / F(z)) > 0` for all `z ∈ ball 0 r \ {0}`. -/
structure IsFullyStarlikeOn (F : ℂ → ℂ) (r : ℝ) : Prop where
  /-- `F` is continuously real-differentiable on `ball 0 r`. -/
  contDiffOn : ContDiffOn ℝ 1 F (ball 0 r)
  /-- `F` is sense-preserving on `ball 0 r`. -/
  sensePreserving : IsSensePreservingOn F (ball 0 r)
  /-- `F(0) = 0`. -/
  map_zero : F 0 = 0
  /-- `F(z) ≠ 0` for `z ∈ ball 0 r \ {0}`. -/
  ne_zero : ∀ z ∈ ball 0 r, z ≠ 0 → F z ≠ 0
  /-- Each concentric subdisk `ball 0 r₀` (`0 < r₀ < r`) maps to a set starlike with respect to
  `0`. -/
  starConvex_image_ball : ∀ r₀ ∈ Ioo (0 : ℝ) r, StarConvex ℝ (0 : ℂ) (F '' ball 0 r₀)
  /-- Radial starlikeness condition `Re((z F_z(z) - \bar{z} F_{\bar{z}}(z)) / F(z)) > 0`. -/
  radial_re_pos : ∀ z ∈ ball 0 r, z ≠ 0 →
    0 < ((z * TauCeti.wirtingerDeriv F z 1 -
      conj z * TauCeti.conjWirtingerDeriv F z 1) / F z).re

/-- Definitional characterization of `PaperLib.Complex.IsFullyStarlikeOn`. -/
lemma isFullyStarlikeOn_iff {F : ℂ → ℂ} {r : ℝ} :
    IsFullyStarlikeOn F r ↔
      ContDiffOn ℝ 1 F (ball 0 r) ∧
      IsSensePreservingOn F (ball 0 r) ∧
      F 0 = 0 ∧
      (∀ z ∈ ball 0 r, z ≠ 0 → F z ≠ 0) ∧
      (∀ r₀ ∈ Ioo (0 : ℝ) r, StarConvex ℝ (0 : ℂ) (F '' ball 0 r₀)) ∧
      (∀ z ∈ ball 0 r, z ≠ 0 →
        0 < ((z * TauCeti.wirtingerDeriv F z 1 -
          conj z * TauCeti.conjWirtingerDeriv F z 1) / F z).re) :=
  ⟨fun h ↦ ⟨h.contDiffOn, h.sensePreserving, h.map_zero, h.ne_zero,
    h.starConvex_image_ball, h.radial_re_pos⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- The identity map on `ℂ` is fully starlike on every open disk `ball 0 r`. -/
theorem isFullyStarlikeOn_id (r : ℝ) : IsFullyStarlikeOn id r where
  contDiffOn := contDiff_id.contDiffOn
  sensePreserving := isSensePreservingOn_id (ball 0 r)
  map_zero := rfl
  ne_zero := fun _ _ hz ↦ hz
  starConvex_image_ball := fun r₀ hr₀ ↦ by
    rw [image_id]
    exact (convex_ball (0 : ℂ) r₀).starConvex (mem_ball_self hr₀.1)
  radial_re_pos := fun z _ hz ↦ by
    rw [← planarWirtingerDeriv_apply, ← planarWirtingerDerivBar_apply,
      planarWirtingerDeriv_id', planarWirtingerDerivBar_id']
    simp [div_self hz]

/-- Complex conjugation is not fully starlike on any open disk `ball 0 r` of positive radius. -/
theorem not_isFullyStarlikeOn_conj {r : ℝ} (hr : 0 < r) : ¬ IsFullyStarlikeOn conj r :=
  fun h ↦ not_isSensePreservingOn_conj (nonempty_ball.mpr hr) h.sensePreserving

private lemma hasDerivAt_polar_circle (r t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (r : ℂ) * exp (I * τ)) (I * ((r : ℂ) * exp (I * t))) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ I * (τ : ℂ)) I t := by
    simpa [mul_one] using ofRealCLM.hasDerivAt.const_mul I
  have hexp : HasDerivAt (fun τ : ℝ ↦ exp (I * (τ : ℂ))) (exp (I * (t : ℂ)) * I) t := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (hasDerivAt_exp (I * (t : ℂ))).scomp t hlin
  convert hexp.const_mul (r : ℂ) using 1
  ring

/-- Polar logarithmic derivative identity: at `z = r e^{it}`, if `F` is real-differentiable at `z`
and `F(z)` lies in the slit plane `Complex.slitPlane`, then the angular derivative of
`τ ↦ Im(log(F(r e^{iτ})))` at `τ = t` equals
`Re((z F_z(z) - \bar{z} F_{\bar{z}}(z)) / F(z))`. -/
theorem hasDerivAt_im_log_polar {F : ℂ → ℂ} {r t : ℝ}
    (hF : DifferentiableAt ℝ F ((r : ℂ) * exp (I * t)))
    (hslit : F ((r : ℂ) * exp (I * t)) ∈ slitPlane) :
    HasDerivAt (fun τ : ℝ ↦ (log (F ((r : ℂ) * exp (I * τ)))).im)
      (((((r : ℂ) * exp (I * t)) * TauCeti.wirtingerDeriv F ((r : ℂ) * exp (I * t)) 1 -
        conj ((r : ℂ) * exp (I * t)) *
          TauCeti.conjWirtingerDeriv F ((r : ℂ) * exp (I * t)) 1) /
        F ((r : ℂ) * exp (I * t))).re) t := by
  set z : ℂ := (r : ℂ) * exp (I * t)
  have hFγ : HasDerivAt (fun τ : ℝ ↦ F ((r : ℂ) * exp (I * τ)))
      (I * (z * TauCeti.wirtingerDeriv F z 1 - conj z * TauCeti.conjWirtingerDeriv F z 1)) t := by
    have hcomp : HasDerivAt (fun τ : ℝ ↦ F ((r : ℂ) * exp (I * τ))) (fderiv ℝ F z (I * z)) t :=
      hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_polar_circle r t)
    have hfderiv : fderiv ℝ F z (I * z) =
        I * (z * TauCeti.wirtingerDeriv F z 1 - conj z * TauCeti.conjWirtingerDeriv F z 1) := by
      rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
        planarWirtingerDeriv_apply, planarWirtingerDerivBar_apply, map_mul, conj_I]
      ring
    rwa [hfderiv] at hcomp
  have hlog : HasDerivAt (fun τ : ℝ ↦ log (F ((r : ℂ) * exp (I * τ))))
      (I * ((z * TauCeti.wirtingerDeriv F z 1 -
        conj z * TauCeti.conjWirtingerDeriv F z 1) / F z)) t := by
    have hs := (hasDerivAt_log hslit).scomp t hFγ
    simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_assoc] using hs
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  simpa only [Function.comp_def, imCLM_apply, I_mul_im] using him

/-- Polar argument derivative identity: at `z = r e^{it}`, if `F` is real-differentiable at `z`
and `F(z)` lies in `Complex.slitPlane`, then the angular derivative of `τ ↦ arg(F(r e^{iτ}))` at
`τ = t` equals `Re((z F_z(z) - \bar{z} F_{\bar{z}}(z)) / F(z))`. -/
theorem hasDerivAt_arg_polar {F : ℂ → ℂ} {r t : ℝ}
    (hF : DifferentiableAt ℝ F ((r : ℂ) * exp (I * t)))
    (hslit : F ((r : ℂ) * exp (I * t)) ∈ slitPlane) :
    HasDerivAt (fun τ : ℝ ↦ arg (F ((r : ℂ) * exp (I * τ))))
      (((((r : ℂ) * exp (I * t)) * TauCeti.wirtingerDeriv F ((r : ℂ) * exp (I * t)) 1 -
        conj ((r : ℂ) * exp (I * t)) *
          TauCeti.conjWirtingerDeriv F ((r : ℂ) * exp (I * t)) 1) /
        F ((r : ℂ) * exp (I * t))).re) t := by
  have heq : (fun τ : ℝ ↦ arg (F ((r : ℂ) * exp (I * τ)))) =
      fun τ : ℝ ↦ (log (F ((r : ℂ) * exp (I * τ)))).im :=
    funext fun τ ↦ (log_im _).symm
  rw [heq]
  exact hasDerivAt_im_log_polar hF hslit

/-! ### Wirtinger derivatives of poly-analytic and reduced poly-analytic functions -/

private lemma wirtingerDeriv_conj_apply_one (z : ℂ) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ conj w) z 1 = 0 := by
  rw [← planarWirtingerDeriv_apply]
  exact planarWirtingerDeriv_conj z

private lemma conjWirtingerDeriv_conj_apply_one (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ conj w) z 1 = 1 := by
  rw [← planarWirtingerDerivBar_apply]
  exact planarWirtingerDerivBar_conj z

private lemma differentiableAt_real_conj (z : ℂ) : DifferentiableAt ℝ (fun w : ℂ ↦ conj w) z :=
  conjCLE.differentiableAt

private lemma differentiableAt_real_conj_pow (z : ℂ) (k : ℕ) :
    DifferentiableAt ℝ (fun w : ℂ ↦ (conj w) ^ k) z :=
  (differentiableAt_real_conj z).pow k

private lemma wirtingerDeriv_conj_pow_apply_one (z : ℂ) (k : ℕ) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ (conj w) ^ k) z 1 = 0 := by
  induction k with
  | zero =>
    have h1 : (fun w : ℂ ↦ (conj w) ^ 0) = fun _ : ℂ ↦ (1 : ℂ) := by ext; simp
    rw [h1, TauCeti.wirtingerDeriv_apply, fderiv_const_apply]
    simp
  | succ k ih =>
    have hpow : (fun w : ℂ ↦ (conj w) ^ (k + 1)) = fun w : ℂ ↦ (conj w) • (conj w) ^ k := by
      ext w; simp [pow_succ']
    rw [hpow, TauCeti.wirtingerDeriv_smul_apply (differentiableAt_real_conj z)
      (differentiableAt_real_conj_pow z k) 1, ih, wirtingerDeriv_conj_apply_one]
    simp

private lemma conjWirtingerDeriv_conj_pow_apply_one (z : ℂ) (k : ℕ) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (conj w) ^ k) z 1 = k * (conj z) ^ (k - 1) := by
  have h := TauCeti.conjWirtingerDeriv_fun_pow (differentiableAt_real_conj z) k
  have h1 := DFunLike.congr_fun h 1
  simp only [smul_apply, smul_eq_mul, conjWirtingerDeriv_conj_apply_one,
    mul_one] at h1
  exact h1

/-- The holomorphic Wirtinger derivative of a poly-analytic function `F(z) = ∑_{k=0}^{m-1}
\bar{z}^k f_k(z)` at a point `z` where each `f_k` is complex-differentiable is
`F_z(z) = ∑_{k=0}^{m-1} \bar{z}^k f_k'(z)`. -/
theorem wirtingerDeriv_polyAnalyticFun {m : ℕ} {f : ℕ → ℂ → ℂ} {z : ℂ}
    (hf : ∀ k ∈ range m, DifferentiableAt ℂ (f k) z) :
    TauCeti.wirtingerDeriv (polyAnalyticFun m f) z 1 =
      ∑ k ∈ range m, (conj z) ^ k * deriv (f k) z := by
  have hterm : ∀ k ∈ range m, DifferentiableAt ℝ (fun w : ℂ ↦ (conj w) ^ k * f k w) z :=
    fun k hk ↦ (differentiableAt_real_conj_pow z k).mul ((hf k hk).restrictScalars ℝ)
  have hfun : polyAnalyticFun m f = fun w ↦ ∑ k ∈ range m, (conj w) ^ k * f k w := rfl
  rw [hfun]
  have hsum : fderiv ℝ (fun w ↦ ∑ k ∈ range m, (conj w) ^ k * f k w) z =
      ∑ k ∈ range m, fderiv ℝ (fun w ↦ (conj w) ^ k * f k w) z := fderiv_fun_sum hterm
  have hterm_eq : ∀ k ∈ range m,
      TauCeti.wirtingerDeriv (fun w : ℂ ↦ (conj w) ^ k * f k w) z 1 =
        (conj z) ^ k * deriv (f k) z := by
    intro k hk
    have hmul : (fun w : ℂ ↦ (conj w) ^ k * f k w) = fun w : ℂ ↦ (conj w) ^ k • f k w := rfl
    rw [hmul, TauCeti.wirtingerDeriv_smul_apply (differentiableAt_real_conj_pow z k)
      ((hf k hk).restrictScalars ℝ) 1, wirtingerDeriv_conj_pow_apply_one]
    have hdf : TauCeti.wirtingerDeriv (f k) z 1 = deriv (f k) z := by
      rw [← planarWirtingerDeriv_apply]
      exact planarWirtingerDeriv_of_differentiableAt (hf k hk)
    rw [hdf, smul_eq_mul, smul_eq_mul, zero_mul, add_zero]
  simp only [TauCeti.wirtingerDeriv_apply, hsum, sum_apply, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  simpa only [TauCeti.wirtingerDeriv_apply] using hterm_eq k hk

/-- The conjugate Wirtinger derivative of a poly-analytic function `F(z) = ∑_{k=0}^{m-1}
\bar{z}^k f_k(z)` at a point `z` where each `f_k` is complex-differentiable is
`F_{\bar{z}}(z) = ∑_{k=1}^{m-1} k \bar{z}^{k-1} f_k(z)`. -/
theorem conjWirtingerDeriv_polyAnalyticFun {m : ℕ} {f : ℕ → ℂ → ℂ} {z : ℂ}
    (hf : ∀ k ∈ range m, DifferentiableAt ℂ (f k) z) :
    TauCeti.conjWirtingerDeriv (polyAnalyticFun m f) z 1 =
      ∑ k ∈ Ico 1 m, (k : ℂ) * (conj z) ^ (k - 1) * f k z := by
  have hterm : ∀ k ∈ range m, DifferentiableAt ℝ (fun w : ℂ ↦ (conj w) ^ k * f k w) z :=
    fun k hk ↦ (differentiableAt_real_conj_pow z k).mul ((hf k hk).restrictScalars ℝ)
  have hfun : polyAnalyticFun m f = fun w ↦ ∑ k ∈ range m, (conj w) ^ k * f k w := rfl
  rw [hfun]
  have hsum := DFunLike.congr_fun (TauCeti.conjWirtingerDeriv_fun_sum hterm) 1
  simp only [sum_apply] at hsum
  rw [hsum]
  have hterm_eq : ∀ k ∈ range m,
      TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (conj w) ^ k * f k w) z 1 =
        (k : ℂ) * (conj z) ^ (k - 1) * f k z := by
    intro k hk
    have hmul : (fun w : ℂ ↦ (conj w) ^ k * f k w) = fun w : ℂ ↦ (conj w) ^ k • f k w := rfl
    rw [hmul, TauCeti.conjWirtingerDeriv_smul_apply (differentiableAt_real_conj_pow z k)
      ((hf k hk).restrictScalars ℝ) 1, (hf k hk).conjWirtingerDeriv_eq_zero,
      conjWirtingerDeriv_conj_pow_apply_one]
    simp [smul_eq_mul]
  rw [sum_congr rfl hterm_eq]
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
    simp

/-- At the origin `z = 0`, the holomorphic Wirtinger derivative of a poly-analytic function of
order `m ≥ 1` equals `f_0'(0)`. -/
theorem wirtingerDeriv_polyAnalyticFun_zero {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℂ → ℂ}
    (hf : ∀ k ∈ range m, DifferentiableAt ℂ (f k) 0) :
    TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = deriv (f 0) 0 := by
  rw [wirtingerDeriv_polyAnalyticFun hf, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hm, sum_Ico_conj_zero_mul_eq_zero]
  simp

private lemma differentiableAt_pow_mul {m : ℕ} {f : ℕ → ℂ → ℂ} {z : ℂ}
    (hf : ∀ k ∈ range m, DifferentiableAt ℂ (f k) z) :
    ∀ k ∈ range m, DifferentiableAt ℂ (fun w : ℂ ↦ w ^ k * f k w) z := fun k hk ↦
  ((differentiableAt_id : DifferentiableAt ℂ (fun w : ℂ ↦ w) z).pow k).mul (hf k hk)

/-- The holomorphic Wirtinger derivative of a reduced poly-analytic function
`F(z) = ∑_{k=0}^{m-1} |z|^{2k} f_k(z)` at a point `z` where each `f_k` is
complex-differentiable. -/
theorem wirtingerDeriv_reducedPolyAnalyticFun {m : ℕ} {f : ℕ → ℂ → ℂ} {z : ℂ}
    (hf : ∀ k ∈ range m, DifferentiableAt ℂ (f k) z) :
    TauCeti.wirtingerDeriv (reducedPolyAnalyticFun m f) z 1 =
      ∑ k ∈ range m, (conj z) ^ k * ((k : ℂ) * z ^ (k - 1) * f k z + z ^ k * deriv (f k) z) := by
  rw [reducedPolyAnalyticFun_eq_polyAnalyticFun_fun,
    wirtingerDeriv_polyAnalyticFun (differentiableAt_pow_mul hf)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hd : HasDerivAt (fun w : ℂ ↦ w ^ k * f k w)
      ((k : ℂ) * z ^ (k - 1) * f k z + z ^ k * deriv (f k) z) z :=
    (hasDerivAt_pow k z).mul (hf k hk).hasDerivAt
  rw [hd.deriv]

/-- The conjugate Wirtinger derivative of a reduced poly-analytic function
`F(z) = ∑_{k=0}^{m-1} |z|^{2k} f_k(z)` at a point `z` where each `f_k` is
complex-differentiable. -/
theorem conjWirtingerDeriv_reducedPolyAnalyticFun {m : ℕ} {f : ℕ → ℂ → ℂ} {z : ℂ}
    (hf : ∀ k ∈ range m, DifferentiableAt ℂ (f k) z) :
    TauCeti.conjWirtingerDeriv (reducedPolyAnalyticFun m f) z 1 =
      ∑ k ∈ Ico 1 m, (k : ℂ) * (conj z) ^ (k - 1) * (z ^ k * f k z) := by
  rw [reducedPolyAnalyticFun_eq_polyAnalyticFun_fun,
    conjWirtingerDeriv_polyAnalyticFun (differentiableAt_pow_mul hf)]

/-- At the origin `z = 0`, the holomorphic Wirtinger derivative of a reduced poly-analytic
function of order `m ≥ 1` equals `f_0'(0)`. -/
theorem wirtingerDeriv_reducedPolyAnalyticFun_zero {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℂ → ℂ}
    (hf : ∀ k ∈ range m, DifferentiableAt ℂ (f k) 0) :
    TauCeti.wirtingerDeriv (reducedPolyAnalyticFun m f) 0 1 = deriv (f 0) 0 := by
  rw [reducedPolyAnalyticFun_eq_polyAnalyticFun_fun,
    wirtingerDeriv_polyAnalyticFun_zero hm (differentiableAt_pow_mul hf)]
  simp

/-! ### Iterated conjugate Wirtinger derivative and PDE characterization -/

/-- Iterated `n`-fold conjugate Wirtinger derivative `∂^n F / ∂\bar{z}^n` of a function
`F : ℂ → ℂ`. -/
noncomputable def iteratedConjWirtingerDeriv : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, F, z => F z
  | n + 1, F, z => TauCeti.conjWirtingerDeriv (iteratedConjWirtingerDeriv n F) z 1

/-- Zero-fold conjugate Wirtinger derivative is the function itself. -/
@[simp]
lemma iteratedConjWirtingerDeriv_zero (F : ℂ → ℂ) (z : ℂ) :
    iteratedConjWirtingerDeriv 0 F z = F z := by
  rfl

/-- Successor formula for the iterated conjugate Wirtinger derivative. -/
@[simp]
lemma iteratedConjWirtingerDeriv_succ (n : ℕ) (F : ℂ → ℂ) (z : ℂ) :
    iteratedConjWirtingerDeriv (n + 1) F z =
      TauCeti.conjWirtingerDeriv (iteratedConjWirtingerDeriv n F) z 1 := by
  rfl

/-- Applying `n + 1` conjugate Wirtinger derivatives equals applying `n` conjugate Wirtinger
derivatives to `w ↦ F_{\bar{z}}(w)`. -/
theorem iteratedConjWirtingerDeriv_succ_right (n : ℕ) (F : ℂ → ℂ) :
    iteratedConjWirtingerDeriv (n + 1) F =
      iteratedConjWirtingerDeriv n (fun w ↦ TauCeti.conjWirtingerDeriv F w 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext z
    rw [iteratedConjWirtingerDeriv_succ, ih, iteratedConjWirtingerDeriv_succ]

private lemma eqOn_iteratedConjWirtingerDeriv {Ω : Set ℂ} (hΩ : IsOpen Ω) {F₁ F₂ : ℂ → ℂ}
    (heq : EqOn F₁ F₂ Ω) (n : ℕ) :
    EqOn (iteratedConjWirtingerDeriv n F₁) (iteratedConjWirtingerDeriv n F₂) Ω := by
  induction n with
  | zero => exact heq
  | succ n ih =>
    intro z hz
    rw [iteratedConjWirtingerDeriv_succ, iteratedConjWirtingerDeriv_succ,
      ← planarWirtingerDerivBar_apply, ← planarWirtingerDerivBar_apply]
    exact (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) ih).planarWirtingerDerivBar

/-- Any poly-analytic function of order `m` on an open set `Ω` satisfies the characteristic PDE
`∂^m F / ∂\bar{z}^m = 0` on `Ω`. -/
theorem iteratedConjWirtingerDeriv_polyAnalyticFun_eq_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    ∀ (m : ℕ) {f : ℕ → ℂ → ℂ},
      (∀ k ∈ range m, DifferentiableOn ℂ (f k) Ω) →
      ∀ z ∈ Ω, iteratedConjWirtingerDeriv m (polyAnalyticFun m f) z = 0
  | 0, _, _, z, _ => by
    simp [polyAnalyticFun_def]
  | m + 1, f, hf, z, hz => by
    have hstep : EqOn (fun w ↦ TauCeti.conjWirtingerDeriv (polyAnalyticFun (m + 1) f) w 1)
        (polyAnalyticFun m (fun k w ↦ ((k + 1 : ℕ) : ℂ) * f (k + 1) w)) Ω := by
      intro w hw
      dsimp only
      have hfw : ∀ k ∈ range (m + 1), DifferentiableAt ℂ (f k) w := fun k hk ↦
        (hf k hk w hw).differentiableAt (hΩ.mem_nhds hw)
      rw [conjWirtingerDeriv_polyAnalyticFun hfw, polyAnalyticFun_def,
        Finset.sum_Ico_eq_sum_range]
      simp only [add_comm 1, add_tsub_cancel_right]
      refine sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [iteratedConjWirtingerDeriv_succ_right, eqOn_iteratedConjWirtingerDeriv hΩ hstep m hz]
    refine iteratedConjWirtingerDeriv_polyAnalyticFun_eq_zero hΩ m (fun k hk ↦ ?_) z hz
    have hk' : k + 1 ∈ range (m + 1) := mem_range.mpr (Nat.add_lt_add_right (mem_range.mp hk) 1)
    exact DifferentiableOn.const_mul (hf (k + 1) hk') _

/-- Necessary and sufficient PDE characterization of poly-analytic functions: a `C^m` function
`F : ℂ → ℂ` on an open set `Ω ⊆ ℂ` agrees on `Ω` with a poly-analytic function of order `m`
with holomorphic components if and only if `∂^m F / ∂\bar{z}^m = 0` everywhere on `Ω`. -/
theorem exists_eqOn_polyAnalyticFun_iff_iteratedConjWirtingerDeriv_eq_zero
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {m : ℕ} {F : ℂ → ℂ}
    (hF : ContDiffOn ℝ m F Ω) :
    (∃ f : ℕ → ℂ → ℂ, (∀ k ∈ range m, DifferentiableOn ℂ (f k) Ω) ∧
      EqOn F (polyAnalyticFun m f) Ω) ↔
      ∀ z ∈ Ω, iteratedConjWirtingerDeriv m F z = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, heq⟩ z hz
    rw [eqOn_iteratedConjWirtingerDeriv hΩ heq m hz]
    exact iteratedConjWirtingerDeriv_polyAnalyticFun_eq_zero hΩ m hf z hz
  · induction m generalizing F with
    | zero =>
      intro hzero
      refine ⟨fun _ _ ↦ 0, by simp, fun z hz ↦ ?_⟩
      simpa [polyAnalyticFun_def] using hzero z hz
    | succ m ih =>
      intro hzero
      -- Step 1: Apply the induction hypothesis to `∂_{\bar z} F`, which is `C^m` on `Ω`.
      have hG_smooth : ContDiffOn ℝ m (fun w ↦ TauCeti.conjWirtingerDeriv F w 1) Ω :=
        hF.conjWirtingerDeriv_apply_of_isOpen hΩ (by norm_cast) 1
      have hG_zero : ∀ z ∈ Ω,
          iteratedConjWirtingerDeriv m (fun w ↦ TauCeti.conjWirtingerDeriv F w 1) z = 0 := by
        intro z hz
        rw [← iteratedConjWirtingerDeriv_succ_right]
        exact hzero z hz
      obtain ⟨g, hg_diff, hg_eq⟩ := ih hG_smooth hG_zero
      -- Step 2: Construct a poly-analytic primitive `P` with `∂_{\bar z} P = ∂_{\bar z} F` on `Ω`.
      let fTail : ℕ → ℂ → ℂ := fun j w ↦
        match j with
        | 0 => 0
        | k + 1 => g k w / ((k + 1 : ℕ) : ℂ)
      have hfTail_diff : ∀ j ∈ range (m + 1), DifferentiableOn ℂ (fTail j) Ω := by
        intro j hj
        cases j with
        | zero => exact differentiableOn_const 0
        | succ k =>
          have hk : k ∈ range m := mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hj))
          exact (hg_diff k hk).div_const _
      let P : ℂ → ℂ := polyAnalyticFun (m + 1) fTail
      have hP_smooth : ContDiffOn ℝ 1 P Ω := contDiffOn_polyAnalyticFun hΩ hfTail_diff
      have hP_dbar : ∀ z ∈ Ω,
          TauCeti.conjWirtingerDeriv P z 1 = TauCeti.conjWirtingerDeriv F z 1 := by
        intro z hz
        have hfTail_at : ∀ j ∈ range (m + 1), DifferentiableAt ℂ (fTail j) z :=
          fun j hj ↦ (hfTail_diff j hj z hz).differentiableAt (hΩ.mem_nhds hz)
        have hgz : TauCeti.conjWirtingerDeriv F z 1 = polyAnalyticFun m g z := hg_eq hz
        rw [conjWirtingerDeriv_polyAnalyticFun hfTail_at, hgz, polyAnalyticFun_def,
          Finset.sum_Ico_eq_sum_range]
        refine sum_congr rfl fun k _ ↦ ?_
        have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hidx : 1 + k = k + 1 := Nat.add_comm 1 k
        rw [hidx]
        dsimp only [fTail, Nat.add_sub_cancel]
        calc
          ((k + 1 : ℕ) : ℂ) * (conj z) ^ k * (g k z / ((k + 1 : ℕ) : ℂ))
              = (conj z) ^ k * (((k + 1 : ℕ) : ℂ) * (g k z / ((k + 1 : ℕ) : ℂ))) := by ring
          _ = (conj z) ^ k * g k z := by rw [mul_div_cancel₀ _ hk_ne]
      -- Step 3: Show `H = F - P` has vanishing `∂_{\bar z} H`, hence is holomorphic on `Ω`.
      let H : ℂ → ℂ := fun w ↦ F w - P w
      have hH_holo : DifferentiableOn ℂ H Ω := by
        intro z hz
        have hF_diffAt : DifferentiableAt ℝ F z :=
          ((hF.differentiableOn (by norm_cast)) z hz).differentiableAt (hΩ.mem_nhds hz)
        have hP_diffAt : DifferentiableAt ℝ P z :=
          ((hP_smooth.differentiableOn one_ne_zero) z hz).differentiableAt (hΩ.mem_nhds hz)
        have hdbar : planarWirtingerDerivBar H z = 0 := by
          rw [planarWirtingerDerivBar_apply]
          have hsub :=
            DFunLike.congr_fun (TauCeti.conjWirtingerDeriv_fun_sub hF_diffAt hP_diffAt) 1
          simp only [sub_apply] at hsub
          change TauCeti.conjWirtingerDeriv (fun w ↦ F w - P w) z 1 = 0
          rw [hsub, hP_dbar z hz, sub_self]
        exact ((differentiableAt_iff_planarWirtingerDerivBar_eq_zero
          (hF_diffAt.sub hP_diffAt)).mpr hdbar).differentiableWithinAt
      let f : ℕ → ℂ → ℂ := fun j w ↦
        match j with
        | 0 => H w
        | k + 1 => fTail (k + 1) w
      refine ⟨f, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact hH_holo
        | succ k => exact hfTail_diff (k + 1) hj
      · intro z _
        have hP_val : P z = ∑ j ∈ Ico 1 (m + 1), (conj z) ^ j * fTail j z := by
          change polyAnalyticFun (m + 1) fTail z = _
          rw [polyAnalyticFun_def, Finset.range_eq_Ico,
            Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
          simp [fTail]
        rw [polyAnalyticFun_def, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
        have htail : ∑ j ∈ Ico 1 (m + 1), (conj z) ^ j * f j z =
            ∑ j ∈ Ico 1 (m + 1), (conj z) ^ j * fTail j z := by
          refine sum_congr rfl fun j hj ↦ ?_
          cases j with
          | zero => have := (mem_Ico.mp hj).1; omega
          | succ k => rfl
        rw [htail, ← hP_val]
        simp [f, H]

end PaperLib.Complex
