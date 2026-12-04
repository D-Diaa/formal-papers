/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ZerothOrder.ZerothOrderOracle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Complex-Step Calculus, Spherical Moments, and Localized Unit-Ball Divergence

Foundational calculus and geometric-integration infrastructure for complex-step numerical
differentiation and randomized zeroth-order optimization:

1. **Isotropic spherical moments and localized unit-ball divergence**: unconditional spherical
   vector reconstruction `d • ∫ s, ⟪x, s⟫ • s ∂uniformSphereMeasure E = x`, first-moment bound
   `∫ s, |⟪x, s⟫| ∂uniformSphereMeasure E ≤ ‖x‖ / √d`, and a radial-cutoff localized unit-ball
   divergence theorem valid on any open ball `ball (0 : E) R` with `1 < R`.
2. **Univariate holomorphic real-restriction and Cauchy–Taylor complex-step bounds**: smoothness
   and reality of iterated derivatives along the real axis, the complex-step derivative limit
   `(φ (h * I)).im / h → deriv f 0`, and explicit geometric-tail Cauchy–Taylor remainder bounds of
   orders `O(δ ^ 2)`, `O(δ ^ 3)`, `O(δ ^ 4)`, and `O(|δ| ^ 5)`.
3. **Coordinate-free complex lifting and multivariate Cauchy–Riemann identities**: complex lifting
   `complexLift ιC x y = ιC x + I • ιC y` along a continuous `ℝ`-linear map `ιC : E →L[ℝ] EC`,
   the canonical `ℓ² → ℓ^∞` embedding `euclideanToComplexPi`, and Fréchet-level multivariate
   Cauchy–Riemann identities linking real and imaginary partial derivatives.

## Main declarations

* `Optimization.smul_integral_inner_smul_uniformSphereMeasure`,
  `Optimization.integral_abs_inner_uniformSphereMeasure_le`,
  `Optimization.integral_ball_inner_grad_eq_toSphere_of_one_lt`: spherical vector reconstruction,
  first-moment bound, and localized unit-ball divergence theorem on `ball (0 : E) R` (`1 < R`).
* `Optimization.contDiffOn_of_differentiableOn_ball_ofReal_eq`,
  `Optimization.iteratedDeriv_eq_ofReal_iteratedDeriv_zero`,
  `Optimization.tendsto_im_complexStep_div`,
  `Optimization.abs_re_complexStep_sub_quadratic_le`,
  `Optimization.abs_im_complexStep_sub_cubic_le`,
  `Optimization.exists_complexStep_taylor_bounds_of_lt`: real-restriction smoothness, iterated
  derivative reality, and Cauchy–Taylor complex-step remainder bounds.
* `Optimization.complexLift`, `Optimization.euclideanToComplexPi`,
  `Optimization.hasFDerivAt_re_complexLift_left`, `Optimization.hasFDerivAt_im_complexLift_right`,
  `Optimization.fderiv_re_complexLift_left_eq_im_right`: coordinate-free complex lifting,
  `EuclideanSpace ℝ ι →L[ℝ] (ι → ℂ)` embedding, and multivariate Cauchy–Riemann identities.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Optimization

/-! ### Section 1: Isotropic spherical reconstruction and localized unit-ball divergence -/

section SphericalAndDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_uniformSphereMeasure_of_continuous {α : Type*} [NormedAddCommGroup α]
    {f : sphere (0 : E) 1 → α} (hf : Continuous f) :
    Integrable f (TauCeti.Probability.uniformSphereMeasure E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Isotropic spherical reconstruction: scaling the uniform-sphere expectation of `⟪x, s⟫ • s` by
`finrank ℝ E` recovers `x` unconditionally (including on a zero-dimensional space). -/
theorem smul_integral_inner_smul_uniformSphereMeasure (x : E) :
    ((finrank ℝ E : ℝ) •
      ∫ s : sphere (0 : E) 1, ⟪x, (s : E)⟫ • (s : E)
        ∂TauCeti.Probability.uniformSphereMeasure E) = x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  have hd : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  let m := TauCeti.Probability.uniformSphereMeasure E
  have hint : Integrable (fun s : sphere (0 : E) 1 ↦ ⟪x, (s : E)⟫ • (s : E)) m :=
    integrable_uniformSphereMeasure_of_continuous
      ((continuous_const.inner continuous_subtype_val).smul continuous_subtype_val)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [real_inner_smul_left, real_inner_comm, ← integral_inner hint]
  have hcongr : (∫ s : sphere (0 : E) 1, ⟪v, ⟪x, (s : E)⟫ • (s : E)⟫ ∂m) =
      ∫ s : sphere (0 : E) 1, ⟪x, (s : E)⟫ * ⟪v, (s : E)⟫ ∂m :=
    integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only; rw [real_inner_smul_right])
  rw [hcongr, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
    mul_div_cancel₀ _ hd]

/-- Isotropic spherical absolute first-moment bound
`∫ s, |⟪x, s⟫| ∂uniformSphereMeasure E ≤ ‖x‖ / √(finrank ℝ E)`. -/
theorem integral_abs_inner_uniformSphereMeasure_le (x : E) :
    ∫ s : sphere (0 : E) 1, |⟪x, (s : E)⟫| ∂TauCeti.Probability.uniformSphereMeasure E ≤
      ‖x‖ / Real.sqrt (finrank ℝ E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim x 0]
  let m := TauCeti.Probability.uniformSphereMeasure E
  set d := (finrank ℝ E : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  set c := ∫ s : sphere (0 : E) 1, |⟪x, (s : E)⟫| ∂m
  have h1 : Integrable (fun s : sphere (0 : E) 1 ↦ |⟪x, (s : E)⟫|) m :=
    integrable_uniformSphereMeasure_of_continuous
      (continuous_const.inner continuous_subtype_val).abs
  have h2 : Integrable (fun s : sphere (0 : E) 1 ↦ ⟪x, (s : E)⟫ ^ 2) m :=
    integrable_uniformSphereMeasure_of_continuous
      ((continuous_const.inner continuous_subtype_val).pow 2)
  have hvar : 0 ≤ ∫ s : sphere (0 : E) 1, (|⟪x, (s : E)⟫| - c) ^ 2 ∂m :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun s : sphere (0 : E) 1 ↦ (|⟪x, (s : E)⟫| - c) ^ 2) =
      fun s : sphere (0 : E) 1 ↦ (⟪x, (s : E)⟫ ^ 2 - 2 * c * |⟪x, (s : E)⟫|) + c ^ 2 := by
    ext s; rw [sub_sq, sq_abs]; ring
  have hsub : Integrable (fun s : sphere (0 : E) 1 ↦ ⟪x, (s : E)⟫ ^ 2 - 2 * c * |⟪x, (s : E)⟫|)
      m := h2.sub (h1.const_mul (2 * c))
  rw [hexp, integral_add hsub (integrable_const (c ^ 2)),
    integral_sub h2 (h1.const_mul (2 * c)), integral_const_mul,
    PaperLib.Optimization.integral_inner_sq_uniformSphereMeasure x, integral_const, probReal_univ,
    one_smul] at hvar
  have hc_sq : c ^ 2 ≤ (‖x‖ / Real.sqrt d) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hd_nn]; dsimp only [c, d] at hvar ⊢; linarith
  have hrhs_nn : 0 ≤ ‖x‖ / Real.sqrt d := div_nonneg (norm_nonneg x) (Real.sqrt_nonneg d)
  nlinarith [sq_nonneg (c - ‖x‖ / Real.sqrt d)]

/-- **Localized unit-ball divergence theorem:** if `1 < R` and `h : E → ℝ` has continuous gradient
`g : E → E` on the open ball `ball (0 : E) R`, then for every direction `v : E`,
`∫ u in ball 0 1, ⟪g u, v⟫ ∂volume = ∫ s : sphere 0 1, ⟪(s : E), v⟫ * h s ∂volume.toSphere`. -/
theorem integral_ball_inner_grad_eq_toSphere_of_one_lt {R : ℝ} (hR : 1 < R) {h : E → ℝ}
    {g : E → E} (hg : ContinuousOn g (ball (0 : E) R))
    (hh : ∀ u ∈ ball (0 : E) R, HasFDerivAt h (innerSL ℝ (g u)) u) (v : E) :
    ∫ u in ball (0 : E) 1, ⟪g u, v⟫ ∂(volume : Measure E) =
      ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫ * h (s : E) ∂(volume : Measure E).toSphere := by
  let r₁ : ℝ := (1 + R) / 2
  let r₂ : ℝ := (1 + 3 * R) / 4
  have hr₁_gt : 1 < r₁ := by dsimp [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂R : r₂ < R := by dsimp [r₂]; linarith
  have hdiff_pos : 0 < r₂ - r₁ := sub_pos.2 hr₁₂
  let χ : E → ℝ := fun u ↦ Real.smoothTransition ((r₂ - ‖u‖) / (r₂ - r₁))
  let η : ℝ → ℝ := fun r ↦ -(r₂ - r₁)⁻¹ * deriv Real.smoothTransition ((r₂ - r) / (r₂ - r₁))
  let htilde : E → ℝ := fun u ↦ χ u * h u
  let gtilde : E → E := fun u ↦ χ u • g u + (η ‖u‖ * h u * ‖u‖⁻¹) • u
  have hχ_one : ∀ {u : E}, ‖u‖ < r₁ → χ u = 1 := fun {u} hu ↦
    Real.smoothTransition.one_of_one_le ((one_le_div hdiff_pos).2 (by linarith))
  have hη_zero_lt : ∀ {r : ℝ}, r < r₁ → η r = 0 := fun {r} hr ↦ by
    have hgt : 1 < (r₂ - r) / (r₂ - r₁) := (one_lt_div hdiff_pos).2 (by linarith)
    simp [η, Real.smoothTransition.deriv_of_one_lt hgt]
  have hχ_zero : ∀ {u : E}, r₂ < ‖u‖ → χ u = 0 := fun {u} hu ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hdiff_pos.le)
  have hη_zero_gt : ∀ {r : ℝ}, r₂ < r → η r = 0 := fun {r} hr ↦ by
    have hlt : (r₂ - r) / (r₂ - r₁) < 0 := div_neg_of_neg_of_pos (by linarith) hdiff_pos
    simp [η, Real.smoothTransition.deriv_of_neg hlt]
  have hη_cont : Continuous η :=
    continuous_const.mul (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
      ((continuous_const.sub continuous_id).div_const (r₂ - r₁)))
  have hχ_cont : Continuous χ := (Real.smoothTransition.contDiff (n := 1)).continuous.comp
    ((continuous_const.sub continuous_norm).div_const (r₂ - r₁))
  have hh_contOn : ContinuousOn h (ball (0 : E) R) := fun u hu ↦
    (hh u hu).continuousAt.continuousWithinAt
  have hgtilde_cont : Continuous gtilde := by
    rw [continuous_iff_continuousAt]; intro u
    rcases lt_or_ge ‖u‖ r₁ with hu1 | hu1
    · have hev : gtilde =ᶠ[𝓝 u] g := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu1] with w hw
        simp [gtilde, hχ_one hw, hη_zero_lt hw]
      exact (hg.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hu1.trans
        (hr₁₂.trans hr₂R))))).congr hev.symm
    · rcases lt_or_ge ‖u‖ R with huR | huR
      · have hu0 : ‖u‖ ≠ 0 := (by linarith : 0 < ‖u‖).ne'
        have hub : u ∈ ball (0 : E) R := mem_ball_zero_iff.2 huR
        exact (hχ_cont.continuousAt.smul (hg.continuousAt (isOpen_ball.mem_nhds hub))).add
          ((((hη_cont.comp continuous_norm).continuousAt.mul
            (hh_contOn.continuousAt (isOpen_ball.mem_nhds hub))).mul
            (continuous_norm.continuousAt.inv₀ hu0)).smul continuous_id.continuousAt)
      · have hev : gtilde =ᶠ[𝓝 u] fun _ ↦ 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
            (hr₂R.trans_le huR)] with w hw
          simp [gtilde, hχ_zero hw, hη_zero_gt hw]
        exact continuousAt_const.congr hev.symm
  have hhtilde_deriv : ∀ u : E, HasFDerivAt htilde (innerSL ℝ (gtilde u)) u := fun u ↦ by
    rcases lt_or_ge ‖u‖ r₁ with hu1 | hu1
    · have hub : u ∈ ball (0 : E) R := mem_ball_zero_iff.2 (hu1.trans (hr₁₂.trans hr₂R))
      have hev : htilde =ᶠ[𝓝 u] h := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu1] with w hw
        simp [htilde, hχ_one hw]
      rw [show gtilde u = g u by simp [gtilde, hχ_one hu1, hη_zero_lt hu1]]
      exact (hh u hub).congr_of_eventuallyEq hev
    · rcases lt_or_ge ‖u‖ R with huR | huR
      · have hu_ne : u ≠ 0 := norm_pos_iff.1 (by linarith)
        have hub : u ∈ ball (0 : E) R := mem_ball_zero_iff.2 huR
        have hlin : HasDerivAt (fun r : ℝ ↦ (r₂ - r) / (r₂ - r₁)) (-(r₂ - r₁)⁻¹) ‖u‖ := by
          simpa [div_eq_mul_inv, mul_comm] using
            ((hasDerivAt_const ‖u‖ r₂).sub (hasDerivAt_id ‖u‖)).div_const (r₂ - r₁)
        have hrad : HasDerivAt (fun r : ℝ ↦ Real.smoothTransition ((r₂ - r) / (r₂ - r₁)))
            (η ‖u‖) ‖u‖ := by convert hlin.smoothTransition using 1; dsimp only [η]; ring
        have hχ_d : HasFDerivAt χ ((η ‖u‖ * ‖u‖⁻¹) • innerSL ℝ u) u := by
          simpa [χ, smul_smul, Function.comp_def] using
            hrad.comp_hasFDerivAt u (TauCeti.hasFDerivAt_norm_of_ne hu_ne)
        refine (hχ_d.mul (hh u hub)).congr_fderiv ?_
        ext w; simp only [gtilde, map_add, map_smul, add_apply,
          smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
      · have hu2 : r₂ < ‖u‖ := hr₂R.trans_le huR
        have hev : htilde =ᶠ[𝓝 u] fun _ ↦ 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hu2] with w hw
          simp [htilde, hχ_zero hw]
        rw [show gtilde u = 0 by simp [gtilde, hχ_zero hu2, hη_zero_gt hu2], map_zero]
        exact (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hev
  have hLHS : ∫ u in ball (0 : E) 1, ⟪gtilde u, v⟫ ∂(volume : Measure E) =
      ∫ u in ball (0 : E) 1, ⟪g u, v⟫ ∂(volume : Measure E) :=
    setIntegral_congr_fun measurableSet_ball fun u hu ↦ by
      have hu1 : ‖u‖ < r₁ := (mem_ball_zero_iff.1 hu).trans hr₁_gt
      simp [gtilde, hχ_one hu1, hη_zero_lt hu1]
  have hRHS : ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫ * htilde (s : E) ∂(volume : Measure E).toSphere =
      ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫ * h (s : E) ∂(volume : Measure E).toSphere :=
    integral_congr_ae (Eventually.of_forall fun s ↦ by
      have hs1 : ‖(s : E)‖ < r₁ := by rw [norm_eq_of_mem_sphere s]; exact hr₁_gt
      simp [htilde, hχ_one hs1])
  rw [← hLHS,
    PaperLib.Optimization.integral_ball_inner_grad_eq_toSphere hhtilde_deriv hgtilde_cont v, hRHS]

end SphericalAndDivergence

/-! ### Section 2: Univariate holomorphic real-restriction and Cauchy–Taylor complex-step bounds -/

section UnivariateComplexStep

/-- If `φ : ℂ → ℂ` is complex differentiable on `ball 0 R` and restricts to a real function `f` on
`(-R, R)`, then `f` is `C^∞` on `Ioo (-R) R`. -/
theorem contDiffOn_of_differentiableOn_ball_ofReal_eq {R : ℝ} {φ : ℂ → ℂ} {f : ℝ → ℝ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo (-R) R) := by
  have hφR : ContDiffOn ℝ (⊤ : ℕ∞) φ (ball (0 : ℂ) R) :=
    (hφ.contDiffOn isOpen_ball).restrict_scalars ℝ
  have hmaps : MapsTo (fun t : ℝ ↦ (t : ℂ)) (Ioo (-R) R) (ball (0 : ℂ) R) := fun t ht ↦ by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ht
  refine (Complex.reCLM.contDiff.comp_contDiffOn
    (hφR.comp Complex.ofRealCLM.contDiff.contDiffOn hmaps)).congr fun t ht ↦ ?_
  simp [hreal t (abs_lt.2 ht)]

private lemma differentiableOn_iteratedDeriv_ball {R : ℝ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R)) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k φ) (ball (0 : ℂ) R)
  | 0 => by simpa using hφ
  | k + 1 => by
      rw [iteratedDeriv_succ]
      exact (differentiableOn_iteratedDeriv_ball hφ k).deriv isOpen_ball

private lemma iteratedDeriv_eq_ofReal_iteratedDeriv_on_Ioo {R : ℝ} {φ : ℂ → ℂ} {f : ℝ → ℝ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ)) :
    ∀ k : ℕ, ∀ t : ℝ, |t| < R → iteratedDeriv k φ (t : ℂ) = ((iteratedDeriv k f t : ℝ) : ℂ)
  | 0, t, ht => by simpa using hreal t ht
  | k + 1, t, ht => by
      have ih := iteratedDeriv_eq_ofReal_iteratedDeriv_on_Ioo hφ hreal k
      have hk := differentiableOn_iteratedDeriv_ball hφ k
      have ht_mem : (t : ℂ) ∈ ball (0 : ℂ) R := by
        simpa [mem_ball_zero_iff, Complex.norm_real] using ht
      have hdat := (hk.differentiableAt (isOpen_ball.mem_nhds ht_mem)).hasDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ iteratedDeriv k φ (s : ℂ))
          (deriv (iteratedDeriv k φ) (t : ℂ)) t := by
        simpa [Function.comp_def] using
          (hdat.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
            (Complex.ofRealCLM.hasDerivAt (x := t))
      have hev : (fun s : ℝ ↦ iteratedDeriv k φ (s : ℂ)) =ᶠ[𝓝 t]
          fun s : ℝ ↦ ((iteratedDeriv k f s : ℝ) : ℂ) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
        exact ih s hs
      have hline' := hline.congr_of_eventuallyEq hev.symm
      have hre : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k φ) (t : ℂ)).re t := by
        simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hline'
      have him : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (deriv (iteratedDeriv k φ) (t : ℂ)).im t := by
        simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hline'
      rw [iteratedDeriv_succ, iteratedDeriv_succ, hre.deriv]
      exact Complex.ext rfl (by simpa using him.deriv.symm)

/-- Every complex iterated derivative at `0` of a holomorphic extension `φ` of `f : ℝ → ℝ` on
`ball 0 R` (`0 < R`) equals the cast of the corresponding real iterated derivative of `f`. -/
theorem iteratedDeriv_eq_ofReal_iteratedDeriv_zero {R : ℝ} (hR : 0 < R) {φ : ℂ → ℂ} {f : ℝ → ℝ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ)) (k : ℕ) :
    iteratedDeriv k φ 0 = ((iteratedDeriv k f 0 : ℝ) : ℂ) := by
  simpa using iteratedDeriv_eq_ofReal_iteratedDeriv_on_Ioo hφ hreal k 0 (by simpa using hR)

/-- The real part of `iteratedDeriv k φ 0` equals `iteratedDeriv k f 0` when `φ` extends `f`. -/
theorem re_iteratedDeriv_eq_iteratedDeriv_zero {R : ℝ} (hR : 0 < R) {φ : ℂ → ℂ} {f : ℝ → ℝ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ)) (k : ℕ) :
    (iteratedDeriv k φ 0).re = iteratedDeriv k f 0 := by
  rw [iteratedDeriv_eq_ofReal_iteratedDeriv_zero hR hφ hreal k, Complex.ofReal_re]

/-- The imaginary part of `iteratedDeriv k φ 0` vanishes when `φ` extends `f : ℝ → ℝ`. -/
theorem im_iteratedDeriv_eq_zero_of_ofReal_eq {R : ℝ} (hR : 0 < R) {φ : ℂ → ℂ} {f : ℝ → ℝ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ)) (k : ℕ) : (iteratedDeriv k φ 0).im = 0 := by
  rw [iteratedDeriv_eq_ofReal_iteratedDeriv_zero hR hφ hreal k, Complex.ofReal_im]

/-- First-order specialization: `deriv φ 0 = ((deriv f 0 : ℝ) : ℂ)` when `φ` extends `f`. -/
theorem deriv_eq_ofReal_deriv_zero {R : ℝ} (hR : 0 < R) {φ : ℂ → ℂ} {f : ℝ → ℝ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ)) :
    deriv φ 0 = ((deriv f 0 : ℝ) : ℂ) := by
  simpa [iteratedDeriv_one] using iteratedDeriv_eq_ofReal_iteratedDeriv_zero hR hφ hreal 1

/-- **Complex-step derivative limit:** if `(φ 0).im = 0` and `HasDerivAt φ (d : ℂ) 0` for `d : ℝ`,
then `(φ (h * I)).im / h → d` as `h → 0` with `h ≠ 0`. -/
theorem tendsto_im_complexStep_div {φ : ℂ → ℂ} {d : ℝ} (hφ0 : (φ 0).im = 0)
    (hd : HasDerivAt φ (d : ℂ) 0) :
    Tendsto (fun h : ℝ ↦ (φ ((h : ℂ) * Complex.I)).im / h) (𝓝[≠] 0) (𝓝 d) := by
  have hpath : HasDerivAt (fun h : ℝ ↦ (h : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
  have hd' : HasDerivAt φ (d : ℂ) (((0 : ℝ) : ℂ) * Complex.I) := by simpa using hd
  have hcomp : HasDerivAt (fun h : ℝ ↦ φ ((h : ℂ) * Complex.I)) ((d : ℂ) * Complex.I) 0 := by
    simpa [Function.comp_def, mul_comm] using hd'.scomp (0 : ℝ) hpath
  have him : HasDerivAt (fun h : ℝ ↦ (φ ((h : ℂ) * Complex.I)).im) d 0 := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
  simpa [hφ0, smul_eq_mul, inv_mul_eq_div] using hasDerivAt_iff_tendsto_slope_zero.1 him

/-- Complex-step derivative limit for a holomorphic extension `φ` of `f : ℝ → ℝ` on `ball 0 R`. -/
theorem tendsto_im_complexStep_div_of_differentiableOn_ball {R : ℝ} (hR : 0 < R) {φ : ℂ → ℂ}
    {f : ℝ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ)) :
    Tendsto (fun h : ℝ ↦ (φ ((h : ℂ) * Complex.I)).im / h) (𝓝[≠] 0) (𝓝 (deriv f 0)) := by
  have h0 : (φ 0).im = 0 := by simpa using congrArg Complex.im (hreal 0 (by simpa using hR))
  have hd : HasDerivAt φ ((deriv f 0 : ℝ) : ℂ) 0 := by
    rw [← deriv_eq_ofReal_deriv_zero hR hφ hreal]
    exact (hφ.differentiableAt (ball_mem_nhds 0 hR)).hasDerivAt
  exact tendsto_im_complexStep_div h0 hd

private lemma abs_hasSum_shift_le_geometric {u : ℕ → ℝ} {S M q : ℝ} (N : ℕ)
    (hu : HasSum u S) (hq0 : 0 ≤ q) (hq1 : q < 1) (hbnd : ∀ k : ℕ, |u k| ≤ M * q ^ k) :
    |S - ∑ k ∈ Finset.range N, u k| ≤ M * q ^ N / (1 - q) := by
  have htail : HasSum (fun n : ℕ ↦ u (n + N)) (S - ∑ k ∈ Finset.range N, u k) :=
    (hasSum_nat_add_iff' N).2 hu
  have hgeom : HasSum (fun n : ℕ ↦ M * q ^ N * q ^ n) (M * q ^ N * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left (M * q ^ N)
  have hle : ∀ s : Finset ℕ, |∑ n ∈ s, u (n + N)| ≤ ∑ n ∈ s, M * q ^ N * q ^ n := fun s ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun n _ ↦
      (hbnd (n + N)).trans_eq (by rw [pow_add]; ring)
  rw [div_eq_mul_inv]
  exact le_of_tendsto_of_tendsto htail.abs hgeom (Filter.Eventually.of_forall hle)

private def taylorRealCoeff (f : ℝ → ℝ) (δ : ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * iteratedDeriv k f 0 * δ ^ k

private lemma complexStep_taylor_setup {r R M δ : ℝ} (hr : 0 < r) (hrR : r < R)
    {φ : ℂ → ℂ} {f : ℝ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ))
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖φ z‖ ≤ M) (hδr : |δ| < r) :
    HasSum (fun k : ℕ ↦ (taylorRealCoeff f δ k : ℂ) * Complex.I ^ k)
      (φ ((δ : ℂ) * Complex.I)) ∧
    ∀ k : ℕ, ‖(taylorRealCoeff f δ k : ℂ) * Complex.I ^ k‖ ≤ M * (|δ| / r) ^ k := by
  have hR_pos : 0 < R := hr.trans hrR
  set z : ℂ := (δ : ℂ) * Complex.I
  have hz_ball : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; simpa [z] using hδr.trans hrR
  have hsum0 := Complex.hasSum_taylorSeries_on_ball hφ hz_ball
  have hterm_eq : (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (z - 0) ^ k • iteratedDeriv k φ 0) =
      fun k : ℕ ↦ (taylorRealCoeff f δ k : ℂ) * Complex.I ^ k := by
    ext k
    rw [sub_zero, iteratedDeriv_eq_ofReal_iteratedDeriv_zero hR_pos hφ hreal k]
    simp only [z, taylorRealCoeff, smul_eq_mul, mul_pow, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_pow]
    ring
  rw [hterm_eq] at hsum0
  refine ⟨hsum0, fun k ↦ ?_⟩
  have hf_cl : DiffContOnCl ℂ φ (ball (0 : ℂ) r) :=
    ⟨hφ.mono (ball_subset_ball hrR.le),
      hφ.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hrR))⟩
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hf_cl hM
  rw [iteratedDeriv_eq_ofReal_iteratedDeriv_zero hR_pos hφ hreal k, Complex.norm_real,
    Real.norm_eq_abs] at hcauchy
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  rw [norm_mul, Complex.norm_real, norm_pow, Complex.norm_I, one_pow, mul_one, Real.norm_eq_abs,
    taylorRealCoeff, abs_mul, abs_mul, abs_inv, abs_of_pos hfac_pos, abs_pow]
  calc (k.factorial : ℝ)⁻¹ * |iteratedDeriv k f 0| * |δ| ^ k
      ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * M / r ^ k) * |δ| ^ k := by gcongr
    _ = M * (|δ| / r) ^ k := by
        have hfac_ne : (k.factorial : ℝ) ≠ 0 := hfac_pos.ne'
        have hrk_ne : r ^ k ≠ 0 := (pow_pos hr k).ne'
        rw [div_pow]; field_simp

private lemma abs_re_complexStep_sub_quadratic_le_abs {r R M δ : ℝ} (hr : 0 < r) (hrR : r < R)
    {φ : ℂ → ℂ} {f : ℝ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ))
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖φ z‖ ≤ M) (hδr : |δ| < r) :
    |(φ ((δ : ℂ) * Complex.I)).re - (f 0 - δ ^ 2 / 2 * iteratedDeriv 2 f 0)| ≤
      M * (|δ| / r) ^ 4 / (1 - |δ| / r) := by
  obtain ⟨hsum, hbnd⟩ := complexStep_taylor_setup hr hrR hφ hreal hM hδr
  have hinit : (∑ k ∈ Finset.range 4, ((taylorRealCoeff f δ k : ℂ) * Complex.I ^ k).re) =
      f 0 - δ ^ 2 / 2 * iteratedDeriv 2 f 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Complex.re_ofReal_mul]
    norm_num [pow_succ, Complex.I_sq, taylorRealCoeff, Nat.factorial]
    ring
  rw [← hinit]
  exact abs_hasSum_shift_le_geometric 4 (Complex.reCLM.hasSum hsum)
    (div_nonneg (abs_nonneg δ) hr.le) ((div_lt_one hr).2 hδr) fun k ↦
    (Complex.abs_re_le_norm _).trans (hbnd k)

private lemma abs_im_complexStep_sub_cubic_le_abs {r R M δ : ℝ} (hr : 0 < r) (hrR : r < R)
    {φ : ℂ → ℂ} {f : ℝ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ))
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖φ z‖ ≤ M) (hδr : |δ| < r) :
    |(φ ((δ : ℂ) * Complex.I)).im - (δ * deriv f 0 - δ ^ 3 / 6 * iteratedDeriv 3 f 0)| ≤
      M * (|δ| / r) ^ 5 / (1 - |δ| / r) := by
  obtain ⟨hsum, hbnd⟩ := complexStep_taylor_setup hr hrR hφ hreal hM hδr
  have hinit : (∑ k ∈ Finset.range 5, ((taylorRealCoeff f δ k : ℂ) * Complex.I ^ k).im) =
      δ * deriv f 0 - δ ^ 3 / 6 * iteratedDeriv 3 f 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Complex.im_ofReal_mul]
    norm_num [pow_succ, Complex.I_sq, taylorRealCoeff, Nat.factorial, iteratedDeriv_one]
    ring
  rw [← hinit]
  exact abs_hasSum_shift_le_geometric 5 (Complex.imCLM.hasSum hsum)
    (div_nonneg (abs_nonneg δ) hr.le) ((div_lt_one hr).2 hδr) fun k ↦
    (Complex.abs_im_le_norm _).trans (hbnd k)

/-- Zeroth-order Cauchy–Taylor remainder bound for `(φ (δ * I)).re` on `0 ≤ δ < r < R`. -/
theorem abs_re_complexStep_sub_const_le {r R M δ : ℝ} (hr : 0 < r) (hrR : r < R)
    {φ : ℂ → ℂ} {f : ℝ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ))
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖φ z‖ ≤ M) (hδ0 : 0 ≤ δ) (hδr : δ < r) :
    |(φ ((δ : ℂ) * Complex.I)).re - f 0| ≤ M * (δ / r) ^ 2 / (1 - δ / r) := by
  have hδ_abs : |δ| < r := by rwa [abs_of_nonneg hδ0]
  obtain ⟨hsum, hbnd⟩ := complexStep_taylor_setup hr hrR hφ hreal hM hδ_abs
  have hinit : (∑ k ∈ Finset.range 2, ((taylorRealCoeff f δ k : ℂ) * Complex.I ^ k).re) = f 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Complex.re_ofReal_mul]
    norm_num [pow_succ, taylorRealCoeff, Nat.factorial]
  rw [← hinit]
  have h := abs_hasSum_shift_le_geometric 2 (Complex.reCLM.hasSum hsum)
    (div_nonneg (abs_nonneg δ) hr.le) ((div_lt_one hr).2 hδ_abs) fun k ↦
    (Complex.abs_re_le_norm _).trans (hbnd k)
  rwa [abs_of_nonneg hδ0] at h

/-- First-order Cauchy–Taylor remainder bound for `(φ (δ * I)).im` on `0 ≤ δ < r < R`. -/
theorem abs_im_complexStep_sub_linear_le {r R M δ : ℝ} (hr : 0 < r) (hrR : r < R)
    {φ : ℂ → ℂ} {f : ℝ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ))
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖φ z‖ ≤ M) (hδ0 : 0 ≤ δ) (hδr : δ < r) :
    |(φ ((δ : ℂ) * Complex.I)).im - δ * deriv f 0| ≤ M * (δ / r) ^ 3 / (1 - δ / r) := by
  have hδ_abs : |δ| < r := by rwa [abs_of_nonneg hδ0]
  obtain ⟨hsum, hbnd⟩ := complexStep_taylor_setup hr hrR hφ hreal hM hδ_abs
  have hinit : (∑ k ∈ Finset.range 3, ((taylorRealCoeff f δ k : ℂ) * Complex.I ^ k).im) =
      δ * deriv f 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Complex.im_ofReal_mul]
    norm_num [pow_succ, Complex.I_sq, taylorRealCoeff, Nat.factorial, iteratedDeriv_one]
    ring
  rw [← hinit]
  have h := abs_hasSum_shift_le_geometric 3 (Complex.imCLM.hasSum hsum)
    (div_nonneg (abs_nonneg δ) hr.le) ((div_lt_one hr).2 hδ_abs) fun k ↦
    (Complex.abs_im_le_norm _).trans (hbnd k)
  rwa [abs_of_nonneg hδ0] at h

/-- **Quartic Cauchy–Taylor remainder bound for `(φ (δ * I)).re`** on `0 ≤ δ < r < R`. -/
theorem abs_re_complexStep_sub_quadratic_le {r R M δ : ℝ} (hr : 0 < r) (hrR : r < R)
    {φ : ℂ → ℂ} {f : ℝ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ))
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖φ z‖ ≤ M) (hδ0 : 0 ≤ δ) (hδr : δ < r) :
    |(φ ((δ : ℂ) * Complex.I)).re - (f 0 - δ ^ 2 / 2 * iteratedDeriv 2 f 0)| ≤
      M * (δ / r) ^ 4 / (1 - δ / r) := by
  have h := abs_re_complexStep_sub_quadratic_le_abs hr hrR hφ hreal hM (by rwa [abs_of_nonneg hδ0])
  rwa [abs_of_nonneg hδ0] at h

/-- **Quintic Cauchy–Taylor remainder bound for `(φ (δ * I)).im`** on `0 ≤ δ < r < R`. -/
theorem abs_im_complexStep_sub_cubic_le {r R M δ : ℝ} (hr : 0 < r) (hrR : r < R)
    {φ : ℂ → ℂ} {f : ℝ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ))
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖φ z‖ ≤ M) (hδ0 : 0 ≤ δ) (hδr : δ < r) :
    |(φ ((δ : ℂ) * Complex.I)).im - (δ * deriv f 0 - δ ^ 3 / 6 * iteratedDeriv 3 f 0)| ≤
      M * (δ / r) ^ 5 / (1 - δ / r) := by
  have h := abs_im_complexStep_sub_cubic_le_abs hr hrR hφ hreal hM (by rwa [abs_of_nonneg hδ0])
  rwa [abs_of_nonneg hδ0] at h

/-- Sub-radius corollary for `(φ (δ * I)).re` with uniform denominator `1 - δ₀ / r` on
`0 ≤ δ ≤ δ₀ < r`. -/
theorem abs_re_complexStep_sub_quadratic_le_of_le {r R M δ δ₀ : ℝ} (hr : 0 < r) (hrR : r < R)
    {φ : ℂ → ℂ} {f : ℝ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ))
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖φ z‖ ≤ M) (hδ0 : 0 ≤ δ) (hδ : δ ≤ δ₀) (hδ₀ : δ₀ < r) :
    |(φ ((δ : ℂ) * Complex.I)).re - (f 0 - δ ^ 2 / 2 * iteratedDeriv 2 f 0)| ≤
      M * (δ / r) ^ 4 / (1 - δ₀ / r) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (r : ℂ) (by simp [abs_of_pos hr]))
  refine (abs_re_complexStep_sub_quadratic_le hr hrR hφ hreal hM hδ0 (hδ.trans_lt hδ₀)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.2 ((div_lt_one hr).2 hδ₀))
    (sub_le_sub_left (div_le_div_of_nonneg_right hδ hr.le) 1)

/-- Sub-radius corollary for `(φ (δ * I)).im` with uniform denominator `1 - δ₀ / r` on
`0 ≤ δ ≤ δ₀ < r`. -/
theorem abs_im_complexStep_sub_cubic_le_of_le {r R M δ δ₀ : ℝ} (hr : 0 < r) (hrR : r < R)
    {φ : ℂ → ℂ} {f : ℝ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ))
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖φ z‖ ≤ M) (hδ0 : 0 ≤ δ) (hδ : δ ≤ δ₀) (hδ₀ : δ₀ < r) :
    |(φ ((δ : ℂ) * Complex.I)).im - (δ * deriv f 0 - δ ^ 3 / 6 * iteratedDeriv 3 f 0)| ≤
      M * (δ / r) ^ 5 / (1 - δ₀ / r) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (r : ℂ) (by simp [abs_of_pos hr]))
  refine (abs_im_complexStep_sub_cubic_le hr hrR hφ hreal hM hδ0 (hδ.trans_lt hδ₀)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.2 ((div_lt_one hr).2 hδ₀))
    (sub_le_sub_left (div_le_div_of_nonneg_right hδ hr.le) 1)

/-- Compact sub-radius remainder bound without an external bound hypothesis `M`: for any
`0 ≤ δ₀ < R`, there exists `C ≥ 0` bounding the real quadratic and imaginary cubic complex-step
remainders by `C * δ ^ 4` and `C * |δ| ^ 5` on `|δ| ≤ δ₀`. -/
theorem exists_complexStep_taylor_bounds_of_lt {R δ₀ : ℝ} (hR : 0 < R) (hδ₀_nn : 0 ≤ δ₀)
    (hδ₀ : δ₀ < R) {φ : ℂ → ℂ} {f : ℝ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ)) :
    ∃ C ≥ 0, ∀ δ : ℝ, |δ| ≤ δ₀ →
      |(φ ((δ : ℂ) * Complex.I)).re - (f 0 - δ ^ 2 / 2 * iteratedDeriv 2 f 0)| ≤ C * δ ^ 4 ∧
      |(φ ((δ : ℂ) * Complex.I)).im - (δ * deriv f 0 - δ ^ 3 / 6 * iteratedDeriv 3 f 0)| ≤
        C * |δ| ^ 5 := by
  let r : ℝ := (δ₀ + R) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hδ₀r : δ₀ < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hφ.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hrR)))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (r : ℂ) (by simp [abs_of_pos hr]))
  have hden : 0 < 1 - δ₀ / r := sub_pos.2 ((div_lt_one hr).2 hδ₀r)
  let C : ℝ := max (M / (r ^ 4 * (1 - δ₀ / r))) (M / (r ^ 5 * (1 - δ₀ / r)))
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun δ hδ ↦ ?_⟩
  have hδr : |δ| < r := hδ.trans_lt hδ₀r
  have hden_le : 1 - δ₀ / r ≤ 1 - |δ| / r :=
    sub_le_sub_left (div_le_div_of_nonneg_right hδ hr.le) 1
  have habs4 : |δ| ^ 4 = δ ^ 4 := by
    calc |δ| ^ 4 = (|δ| ^ 2) ^ 2 := by ring
      _ = δ ^ 4 := by rw [sq_abs]; ring
  refine ⟨?_, ?_⟩
  · calc |(φ ((δ : ℂ) * Complex.I)).re - (f 0 - δ ^ 2 / 2 * iteratedDeriv 2 f 0)|
        ≤ M * (|δ| / r) ^ 4 / (1 - δ₀ / r) :=
          (abs_re_complexStep_sub_quadratic_le_abs hr hrR hφ hreal hM hδr).trans
            (div_le_div_of_nonneg_left (by positivity) hden hden_le)
      _ = M / (r ^ 4 * (1 - δ₀ / r)) * δ ^ 4 := by rw [div_pow, habs4]; field_simp
      _ ≤ C * δ ^ 4 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · calc |(φ ((δ : ℂ) * Complex.I)).im - (δ * deriv f 0 - δ ^ 3 / 6 * iteratedDeriv 3 f 0)|
        ≤ M * (|δ| / r) ^ 5 / (1 - δ₀ / r) :=
          (abs_im_complexStep_sub_cubic_le_abs hr hrR hφ hreal hM hδr).trans
            (div_le_div_of_nonneg_left (by positivity) hden hden_le)
      _ = M / (r ^ 5 * (1 - δ₀ / r)) * |δ| ^ 5 := by rw [div_pow]; field_simp
      _ ≤ C * |δ| ^ 5 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma mul_abs_le_of_lt_min {C ε δ R : ℝ} (hC0 : 0 ≤ C)
    (hδ : |δ| < min (R / 4) (ε / (C + 1))) : |δ| ≤ R / 4 ∧ C * |δ| ≤ ε := by
  have hpos : 0 < C + 1 := by linarith
  refine ⟨hδ.le.trans (min_le_left _ _), (mul_le_mul_of_nonneg_right (by linarith)
    (abs_nonneg δ)).trans ((mul_le_mul_of_nonneg_left (hδ.le.trans (min_le_right _ _))
      hpos.le).trans_eq (mul_div_cancel₀ ε hpos.ne'))⟩

/-- Asymptotic `o(|δ| ^ 3)` complex-step real-part expansion at `0`, requiring no external bound
`M` (proved by Cauchy estimates on `sphere (0 : ℂ) (R / 2)`). -/
theorem eventually_abs_re_complexStep_sub_quadratic_le {R : ℝ} (hR : 0 < R) {φ : ℂ → ℂ}
    {f : ℝ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝 0,
      |(φ ((δ : ℂ) * Complex.I)).re - (f 0 - δ ^ 2 / 2 * iteratedDeriv 2 f 0)| ≤ ε * |δ| ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := exists_complexStep_taylor_bounds_of_lt hR (by positivity : 0 ≤ R / 4)
    (by linarith : R / 4 < R) hφ hreal
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
    (lt_min (by positivity : 0 < R / 4) (div_pos hε (by linarith : 0 < C + 1)))] with δ hδ
  obtain ⟨hδR, hCδ⟩ := mul_abs_le_of_lt_min hC0 (by simpa [mem_ball_zero_iff] using hδ)
  have habs4 : δ ^ 4 = |δ| * |δ| ^ 3 := by
    calc δ ^ 4 = (|δ| ^ 2) ^ 2 := by rw [sq_abs]; ring
      _ = |δ| * |δ| ^ 3 := by ring
  calc |(φ ((δ : ℂ) * Complex.I)).re - (f 0 - δ ^ 2 / 2 * iteratedDeriv 2 f 0)|
      ≤ C * δ ^ 4 := (hC δ hδR).1
    _ = (C * |δ|) * |δ| ^ 3 := by rw [habs4]; ring
    _ ≤ ε * |δ| ^ 3 := mul_le_mul_of_nonneg_right hCδ (by positivity)

/-- Asymptotic `o(δ ^ 4)` complex-step imaginary-part expansion at `0`, requiring no external bound
`M` (proved by Cauchy estimates on `sphere (0 : ℂ) (R / 2)`). -/
theorem eventually_abs_im_complexStep_sub_cubic_le {R : ℝ} (hR : 0 < R) {φ : ℂ → ℂ}
    {f : ℝ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) R))
    (hreal : ∀ t : ℝ, |t| < R → φ (t : ℂ) = (f t : ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝 0,
      |(φ ((δ : ℂ) * Complex.I)).im - (δ * deriv f 0 - δ ^ 3 / 6 * iteratedDeriv 3 f 0)| ≤
        ε * δ ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := exists_complexStep_taylor_bounds_of_lt hR (by positivity : 0 ≤ R / 4)
    (by linarith : R / 4 < R) hφ hreal
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
    (lt_min (by positivity : 0 < R / 4) (div_pos hε (by linarith : 0 < C + 1)))] with δ hδ
  obtain ⟨hδR, hCδ⟩ := mul_abs_le_of_lt_min hC0 (by simpa [mem_ball_zero_iff] using hδ)
  have habs5 : |δ| ^ 5 = |δ| * δ ^ 4 := by
    calc |δ| ^ 5 = |δ| * (|δ| ^ 2) ^ 2 := by ring
      _ = |δ| * δ ^ 4 := by rw [sq_abs]; ring
  calc |(φ ((δ : ℂ) * Complex.I)).im - (δ * deriv f 0 - δ ^ 3 / 6 * iteratedDeriv 3 f 0)|
      ≤ C * |δ| ^ 5 := (hC δ hδR).2
    _ = (C * |δ|) * δ ^ 4 := by rw [habs5]; ring
    _ ≤ ε * δ ^ 4 := mul_le_mul_of_nonneg_right hCδ (by positivity)

end UnivariateComplexStep

/-! ### Section 3: Coordinate-free complex lifting and multivariate Cauchy–Riemann -/

section ComplexLiftAndCauchyRiemann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℂ EC]

/-- Coordinate-free complex lifting `ιC x + I • ιC y` of a real pair `(x, y) : E × E` into a
complex normed space `EC` along a continuous `ℝ`-linear embedding `ιC : E →L[ℝ] EC`. -/
def complexLift (ιC : E →L[ℝ] EC) (x y : E) : EC :=
  ιC x + Complex.I • ιC y

/-- Defining formula for `Optimization.complexLift`. -/
theorem complexLift_def (ιC : E →L[ℝ] EC) (x y : E) :
    complexLift ιC x y = ιC x + Complex.I • ιC y := by rfl

@[simp, grind =] theorem complexLift_zero_right (ιC : E →L[ℝ] EC) (x : E) :
    complexLift ιC x 0 = ιC x := by simp [complexLift]

@[simp, grind =] theorem complexLift_zero_left (ιC : E →L[ℝ] EC) (y : E) :
    complexLift ιC 0 y = Complex.I • ιC y := by simp [complexLift]

/-- Complex-line decomposition: `ιC x + z • ιC u = complexLift ιC (x + z.re • u) (z.im • u)`. -/
theorem add_smul_eq_complexLift (ιC : E →L[ℝ] EC) (z : ℂ) (x u : E) :
    ιC x + z • ιC u = complexLift ιC (x + z.re • u) (z.im • u) := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  conv_lhs => rw [hz]
  rw [add_smul, mul_comm (z.im : ℂ) Complex.I, mul_smul, Complex.coe_smul, Complex.coe_smul,
    ← ιC.map_smul, ← ιC.map_smul, ← add_assoc, ← ιC.map_add, complexLift_def]

/-- Real-line specialization: `ιC x + (t : ℂ) • ιC u = ιC (x + t • u)`. -/
theorem add_ofReal_smul_eq_apply (ιC : E →L[ℝ] EC) (t : ℝ) (x u : E) :
    ιC x + (t : ℂ) • ιC u = ιC (x + t • u) := by rw [add_smul_eq_complexLift]; simp

/-- Purely imaginary complex-step specialization:
`ιC x + ((δ : ℂ) * I) • ιC u = complexLift ιC x (δ • u)`. -/
theorem add_ofReal_mul_I_smul_eq_complexLift (ιC : E →L[ℝ] EC) (δ : ℝ) (x u : E) :
    ιC x + ((δ : ℂ) * Complex.I) • ιC u = complexLift ιC x (δ • u) := by
  simp [add_smul_eq_complexLift]

/-- Operator-norm bound `‖complexLift ιC x y‖ ≤ ‖ιC‖ * (‖x‖ + ‖y‖)`. -/
theorem norm_complexLift_le (ιC : E →L[ℝ] EC) (x y : E) :
    ‖complexLift ιC x y‖ ≤ ‖ιC‖ * (‖x‖ + ‖y‖) := by
  calc ‖ιC x + Complex.I • ιC y‖ ≤ ‖ιC x‖ + ‖Complex.I • ιC y‖ := norm_add_le _ _
    _ = ‖ιC x‖ + ‖ιC y‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ ‖ιC‖ * ‖x‖ + ‖ιC‖ * ‖y‖ := add_le_add (ιC.le_opNorm x) (ιC.le_opNorm y)
    _ = ‖ιC‖ * (‖x‖ + ‖y‖) := by ring

/-- Canonical continuous `ℝ`-linear embedding of `EuclideanSpace ℝ ι` into `ι → ℂ`. -/
def euclideanToComplexPi (ι : Type*) : EuclideanSpace ℝ ι →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i : ι ↦
    Complex.ofRealCLM.comp (PiLp.proj (p := 2) (β := fun _ ↦ ℝ) i)

/-- Defining formula for `Optimization.euclideanToComplexPi`. -/
theorem euclideanToComplexPi_def (ι : Type*) :
    euclideanToComplexPi ι = ContinuousLinearMap.pi fun i : ι ↦
      Complex.ofRealCLM.comp (PiLp.proj (p := 2) (β := fun _ ↦ ℝ) i) := by rfl

@[simp, grind =] theorem euclideanToComplexPi_apply (ι : Type*)
    (x : EuclideanSpace ℝ ι) (i : ι) : euclideanToComplexPi ι x i = (x.ofLp i : ℂ) := by rfl

@[simp, grind =] theorem re_complexLift_euclideanToComplexPi (ι : Type*) [Fintype ι]
    (x y : EuclideanSpace ℝ ι) (i : ι) :
    (complexLift (euclideanToComplexPi ι) x y i).re = x.ofLp i := by simp [complexLift_def]

@[simp, grind =] theorem im_complexLift_euclideanToComplexPi (ι : Type*) [Fintype ι]
    (x y : EuclideanSpace ℝ ι) (i : ι) :
    (complexLift (euclideanToComplexPi ι) x y i).im = y.ofLp i := by simp [complexLift_def]

/-- The `ℓ^2 → ℓ^∞` embedding `euclideanToComplexPi ι` is norm-nonexpansive on vectors. -/
theorem norm_euclideanToComplexPi_apply_le (ι : Type*) [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖euclideanToComplexPi ι x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i ↦ by
    rw [euclideanToComplexPi_apply, Complex.norm_real]; exact PiLp.norm_apply_le x i

/-- The operator norm of `euclideanToComplexPi ι` is at most `1`. -/
theorem norm_euclideanToComplexPi_le (ι : Type*) [Fintype ι] :
    ‖euclideanToComplexPi ι‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_euclideanToComplexPi_apply_le ι x

/-- Partial Fréchet derivative of `x' ↦ (F (complexLift ιC x' y)).re` at `x`. -/
theorem hasFDerivAt_re_complexLift_left {ιC : E →L[ℝ] EC} {F : EC → ℂ} {L : EC →L[ℂ] ℂ}
    {x y : E} (hF : HasFDerivAt F L (complexLift ιC x y)) :
    HasFDerivAt (fun x' ↦ (F (complexLift ιC x' y)).re)
      (Complex.reCLM.comp ((L.restrictScalars ℝ).comp ιC)) x :=
  Complex.reCLM.hasFDerivAt.comp x
    ((hF.restrictScalars ℝ).comp x (ιC.hasFDerivAt.add_const (Complex.I • ιC y)))

/-- Partial Fréchet derivative of `x' ↦ (F (complexLift ιC x' y)).im` at `x`. -/
theorem hasFDerivAt_im_complexLift_left {ιC : E →L[ℝ] EC} {F : EC → ℂ} {L : EC →L[ℂ] ℂ}
    {x y : E} (hF : HasFDerivAt F L (complexLift ιC x y)) :
    HasFDerivAt (fun x' ↦ (F (complexLift ιC x' y)).im)
      (Complex.imCLM.comp ((L.restrictScalars ℝ).comp ιC)) x :=
  Complex.imCLM.hasFDerivAt.comp x
    ((hF.restrictScalars ℝ).comp x (ιC.hasFDerivAt.add_const (Complex.I • ιC y)))

/-- **Coordinate-free Cauchy–Riemann (`D_y Im = D_x Re`):** the partial Fréchet derivative of
`y' ↦ (F (complexLift ιC x y')).im` at `y` equals `Complex.reCLM ∘ L ∘ ιC`. -/
theorem hasFDerivAt_im_complexLift_right {ιC : E →L[ℝ] EC} {F : EC → ℂ} {L : EC →L[ℂ] ℂ}
    {x y : E} (hF : HasFDerivAt F L (complexLift ιC x y)) :
    HasFDerivAt (fun y' ↦ (F (complexLift ιC x y')).im)
      (Complex.reCLM.comp ((L.restrictScalars ℝ).comp ιC)) y := by
  let J : EC →L[ℝ] EC := (Complex.I • ContinuousLinearMap.id ℂ EC).restrictScalars ℝ
  have hy_lift : HasFDerivAt (fun y' : E ↦ complexLift ιC x y') (J.comp ιC) y := by
    simpa [complexLift, J, Function.comp_def] using
      ((J.comp ιC).hasFDerivAt (x := y)).const_add (ιC x)
  refine (Complex.imCLM.hasFDerivAt.comp y ((hF.restrictScalars ℝ).comp y hy_lift)).congr_fderiv ?_
  ext v
  simp only [J, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    smul_apply, ContinuousLinearMap.id_apply, L.map_smul Complex.I (ιC v),
    smul_eq_mul, Complex.imCLM_apply, Complex.reCLM_apply, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_add]

/-- **Coordinate-free Cauchy–Riemann (`D_y Re = -D_x Im`):** the partial Fréchet derivative of
`y' ↦ (F (complexLift ιC x y')).re` at `y` equals `-Complex.imCLM ∘ L ∘ ιC`. -/
theorem hasFDerivAt_re_complexLift_right {ιC : E →L[ℝ] EC} {F : EC → ℂ} {L : EC →L[ℂ] ℂ}
    {x y : E} (hF : HasFDerivAt F L (complexLift ιC x y)) :
    HasFDerivAt (fun y' ↦ (F (complexLift ιC x y')).re)
      (-Complex.imCLM.comp ((L.restrictScalars ℝ).comp ιC)) y := by
  let J : EC →L[ℝ] EC := (Complex.I • ContinuousLinearMap.id ℂ EC).restrictScalars ℝ
  have hy_lift : HasFDerivAt (fun y' : E ↦ complexLift ιC x y') (J.comp ιC) y := by
    simpa [complexLift, J, Function.comp_def] using
      ((J.comp ιC).hasFDerivAt (x := y)).const_add (ιC x)
  refine (Complex.reCLM.hasFDerivAt.comp y ((hF.restrictScalars ℝ).comp y hy_lift)).congr_fderiv ?_
  ext v
  simp only [J, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    neg_apply, smul_apply, ContinuousLinearMap.id_apply,
    L.map_smul Complex.I (ιC v), smul_eq_mul, Complex.imCLM_apply, Complex.reCLM_apply,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]

/-- Operator-level first Cauchy–Riemann identity
`fderiv ℝ (x' ↦ (F (complexLift ιC x' y)).re) x = fderiv ℝ (y' ↦ (F (complexLift ιC x y')).im) y`.
-/
theorem fderiv_re_complexLift_left_eq_im_right {ιC : E →L[ℝ] EC} {F : EC → ℂ} {x y : E}
    (hF : DifferentiableAt ℂ F (complexLift ιC x y)) :
    fderiv ℝ (fun x' ↦ (F (complexLift ιC x' y)).re) x =
      fderiv ℝ (fun y' ↦ (F (complexLift ιC x y')).im) y :=
  (hasFDerivAt_re_complexLift_left hF.hasFDerivAt).fderiv.trans
    (hasFDerivAt_im_complexLift_right hF.hasFDerivAt).fderiv.symm

/-- Operator-level second Cauchy–Riemann identity
`fderiv ℝ (y' ↦ (F (complexLift ιC x y')).re) y = -fderiv ℝ (x' ↦ (F (complexLift ιC x' y)).im) x`.
-/
theorem fderiv_re_complexLift_right_eq_neg_im_left {ιC : E →L[ℝ] EC} {F : EC → ℂ} {x y : E}
    (hF : DifferentiableAt ℂ F (complexLift ιC x y)) :
    fderiv ℝ (fun y' ↦ (F (complexLift ιC x y')).re) y =
      -fderiv ℝ (fun x' ↦ (F (complexLift ιC x' y)).im) x :=
  (hasFDerivAt_re_complexLift_right hF.hasFDerivAt).fderiv.trans
    (congrArg Neg.neg (hasFDerivAt_im_complexLift_left hF.hasFDerivAt).fderiv).symm

end ComplexLiftAndCauchyRiemann

end Optimization

end
