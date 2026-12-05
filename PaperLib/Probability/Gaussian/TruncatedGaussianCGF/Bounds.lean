/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import PaperLib.Probability.Gaussian.TruncatedGaussianCGF.Properties
public import PaperLib.Probability.Gaussian.TruncatedGaussianCGF.TailBounds

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Truncated Isotropic Gaussians: CGF and Fenchel--Legendre Conjugate Bounds

This module proves quantitative quadratic upper and lower bounds for both the cumulant generating
function (CGF) and the Fenchel--Legendre conjugate of an isotropic multivariate Gaussian
distribution `𝒩(0, v I_E)` (`v > 0`) conditioned on `Metric.closedBall (0 : E) R`, following
Azizian--Iutzeler--Malick--Mertikopoulos (ICML 2024, Lemma F.2), together with coordinate-space
and `HasLaw` specializations, a non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`, and dual-ball
sharpness, proved under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.truncatedGaussianCGF_bounds`,
  `PaperLib.ProbabilityTheory.truncatedGaussianConjugate_bounds`,
  `PaperLib.ProbabilityTheory.truncatedGaussianConjugate_toReal_bounds`: main CGF and
  Fenchel--Legendre conjugate bounds on the primal and dual balls.
* `PaperLib.ProbabilityTheory.isotropicGaussianVar_euclideanSpace_eq_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.truncatedGaussianCGF_and_conjugate_bounds_hasLaw`: coordinate-space
  and random-vector formulation via `ProbabilityTheory.multivariateGaussian` and `HasLaw`.
* `PaperLib.ProbabilityTheory.truncatedGaussianCGF_nonvacuity_fin_one`,
  `PaperLib.ProbabilityTheory.truncatedGaussianConjugate_eq_top_of_norm_gt`: non-vacuity witness
  and conjugate-domain sharpness outside `closedBall 0 R`.

## References

* W. Azizian, F. Iutzeler, J. Malick, and P. Mertikopoulos, *The Rate of Convergence of
  Differentially Private Stochastic Gradient Methods*, ICML 2024, Lemma F.2.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, doi:10.1093/acprof:oso/9780199535255.001.0001.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  doi:10.1017/9781108231596.

## Tags

Gaussian measure, truncated Gaussian, cumulant generating function, Fenchel--Legendre conjugate
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ContDiff ENNReal Gradient MatrixOrder RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 6. Main CGF and Fenchel--Legendre Conjugate Bounds -/

section MainBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Main Theorem (Part i): Truncated Gaussian CGF bounds**
(Azizian--Iutzeler--Malick--Mertikopoulos, ICML 2024, Lemma F.2).
For `v > 0`, `R ≥ 4 √v √((d + 3) log 2 + log (d + 1))`, and any `p : E` with `‖p‖ ≤ R / (2 * v)`,
`(1 - ε(v, R)) * (v * ‖p‖^2 / 2) ≤ H(p) ≤ (1 + ε(v, R)) * (v * ‖p‖^2 / 2)`. -/
theorem truncatedGaussianCGF_bounds {v R : ℝ} (hv : 0 < v)
    (hR_lb : 4 * Real.sqrt v *
      Real.sqrt (((Module.finrank ℝ E : ℝ) + 3) * Real.log 2 +
        Real.log ((Module.finrank ℝ E : ℝ) + 1)) ≤ R)
    {p : E} (hp : ‖p‖ ≤ R / (2 * v)) :
    0 < R ∧
      (1 - truncatedGaussianError E v R) * (v * ‖p‖ ^ 2 / 2) ≤
        truncatedGaussianCGF E v R p ∧
      truncatedGaussianCGF E v R p ≤
        (1 + truncatedGaussianError E v R) * (v * ‖p‖ ^ 2 / 2) := by
  have hR : 0 < R := pos_radius_of_threshold hv hR_lb
  refine ⟨hR, ?_⟩
  by_cases hd0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hp0 : p = 0 := Subsingleton.elim p 0
    subst hp0
    simp [truncatedGaussianCGF_zero hv hR]
  · have hd : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr hd0
    obtain ⟨_, hε₀_le, _, _⟩ := stdGaussian_shiftedBall_measure_ge hd hv hR_lb
    let ε₀ : ℝ := (Module.finrank ℝ E : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 2) *
      Real.exp (-R ^ 2 / (16 * v))
    let g : ℝ → ℝ := fun s ↦ truncatedGaussianCGF E v R (s • p)
    have hftc := truncatedGaussianCGF_eq_integral_secondDeriv (E := E) hv hR p
    have hcd : ContDiff ℝ 2 g := contDiff_truncatedGaussianCGF_slice (E := E) hv hR p
    have hcd1 : ContDiff ℝ 1 (deriv g) :=
      ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hcd).2.2
    have hcont_g'' : Continuous (deriv (deriv g)) := hcd1.continuous_deriv le_rfl
    have hint_g'' : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * deriv (deriv g) t) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul hcont_g'').continuousOn.intervalIntegrable
    have hint_const : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ ↦ (1 - t) * c) volume 0 1 :=
      fun c ↦
        ((continuous_const.sub continuous_id).mul continuous_const).continuousOn.intervalIntegrable
    have hval_half : (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 2 / 2) (1 - t) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
            (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          exact hsub.congr_deriv (by norm_num)
        have hpow := hlin.pow 2
        have hmul := ((hpow.neg).div_const 2)
        exact hmul.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (continuous_const.sub continuous_id).continuousOn.intervalIntegrable]
      norm_num
    have hlow_int :
        (1 - ε₀) * (v * ‖p‖ ^ 2 / 2) ≤ truncatedGaussianCGF E v R p := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (hint_const ((1 - ε₀) * v * ‖p‖ ^ 2)) hint_g'' fun t ht ↦ by
        have hbd := (secondDeriv_truncatedGaussianCGF_slice_bounds (E := E) hd hv hR_lb hp ht).1
        exact mul_le_mul_of_nonneg_left hbd (by linarith [ht.2])
      rw [intervalIntegral.integral_mul_const, hval_half] at hmono
      rw [hftc]
      linarith
    have hhigh_int :
        truncatedGaussianCGF E v R p ≤ (1 + ε₀) * (v * ‖p‖ ^ 2 / 2) := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        hint_g'' (hint_const ((1 + ε₀) * v * ‖p‖ ^ 2)) fun t ht ↦ by
        have hbd := (secondDeriv_truncatedGaussianCGF_slice_bounds (E := E) hd hv hR_lb hp ht).2
        exact mul_le_mul_of_nonneg_left hbd (by linarith [ht.2])
      rw [intervalIntegral.integral_mul_const, hval_half] at hmono
      rw [hftc]
      linarith
    have herr_half : ε₀ ≤ truncatedGaussianError E v R := by
      linarith [truncatedGaussianError_pos E v R]
    have hquad_nn : 0 ≤ v * ‖p‖ ^ 2 / 2 := by positivity
    refine ⟨?_, ?_⟩
    · calc
        (1 - truncatedGaussianError E v R) * (v * ‖p‖ ^ 2 / 2)
            ≤ (1 - ε₀) * (v * ‖p‖ ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right (by linarith) hquad_nn
        _ ≤ truncatedGaussianCGF E v R p := hlow_int
    · calc
        truncatedGaussianCGF E v R p ≤ (1 + ε₀) * (v * ‖p‖ ^ 2 / 2) := hhigh_int
        _ ≤ (1 + truncatedGaussianError E v R) * (v * ‖p‖ ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right (by linarith) hquad_nn

/-- **Main Theorem (Part ii): Fenchel--Legendre conjugate bounds** (Azizian--Iutzeler--Malick--
Mertikopoulos, ICML 2024, Lemma F.2). For `v > 0`, `R ≥ 4 √v √((d + 3) log 2 + log (d + 1))`,
and any `u : E` with `‖u‖ ≤ R / 4`, the dual supremum is bounded above,
`L(u) ∈ [0, ∞)` is finite, and
`(1 - 2 ε(v, R)) * (‖u‖^2 / (2 v)) ≤ L(u) ≤ (1 + 2 ε(v, R)) * (‖u‖^2 / (2 v))`. -/
theorem truncatedGaussianConjugate_bounds {v R : ℝ} (hv : 0 < v)
    (hR_lb : 4 * Real.sqrt v *
      Real.sqrt (((Module.finrank ℝ E : ℝ) + 3) * Real.log 2 +
        Real.log ((Module.finrank ℝ E : ℝ) + 1)) ≤ R)
    {u : E} (hu : ‖u‖ ≤ R / 4) :
    0 < R ∧
      BddAbove (Set.range fun p : E ↦ ⟪p, u⟫_ℝ - truncatedGaussianCGF E v R p) ∧
      (0 : EReal) ≤ truncatedGaussianConjugate E v R u ∧
      truncatedGaussianConjugate E v R u < ⊤ ∧
      (((1 - 2 * truncatedGaussianError E v R) * (‖u‖ ^ 2 / (2 * v)) : ℝ) : EReal) ≤
        truncatedGaussianConjugate E v R u ∧
      truncatedGaussianConjugate E v R u ≤
        (((1 + 2 * truncatedGaussianError E v R) * (‖u‖ ^ 2 / (2 * v)) : ℝ) : EReal) := by
  have hR : 0 < R := pos_radius_of_threshold hv hR_lb
  refine ⟨hR, ?_⟩
  by_cases hd0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hu0 : u = 0 := Subsingleton.elim u 0
    subst hu0
    have hrange : (Set.range fun p : E ↦ ⟪p, (0 : E)⟫_ℝ - truncatedGaussianCGF E v R p) = {0} := by
      ext y
      simp only [Set.mem_range, inner_zero_right, zero_sub, Set.mem_singleton_iff]
      constructor
      · rintro ⟨p, rfl⟩
        rw [Subsingleton.elim p 0, truncatedGaussianCGF_zero hv hR, neg_zero]
      · rintro rfl
        exact ⟨0, by rw [truncatedGaussianCGF_zero hv hR, neg_zero]⟩
    have hL0 : truncatedGaussianConjugate E v R 0 = 0 := by
      rw [truncatedGaussianConjugate_eq_iSup]
      have hfun : (fun p : E ↦ ((⟪p, (0 : E)⟫_ℝ - truncatedGaussianCGF E v R p : ℝ) : EReal)) =
          fun _ ↦ (0 : EReal) := by
        ext p
        rw [Subsingleton.elim p 0, inner_zero_left, truncatedGaussianCGF_zero hv hR, sub_zero]
        rfl
      rw [hfun]
      exact iSup_const
    rw [hrange, hL0]
    refine ⟨bddAbove_singleton, le_rfl, EReal.zero_lt_top, ?_, ?_⟩ <;> simp
  · have hd : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr hd0
    obtain ⟨_, hε₀_le_half, h_half_le, _⟩ := stdGaussian_shiftedBall_measure_ge hd hv hR_lb
    let ε : ℝ := truncatedGaussianError E v R
    let ε₀ : ℝ := (Module.finrank ℝ E : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 2) *
      Real.exp (-R ^ 2 / (16 * v))
    have hε₀_nn : 0 ≤ ε₀ := by positivity
    have hε₀_half : ε₀ ≤ 1 / 2 := hε₀_le_half.trans h_half_le
    have h1_sub_pos : 0 < 1 - ε₀ := by linarith
    have hcgf_tight : ∀ q : E, ‖q‖ ≤ R / (2 * v) →
        (1 - ε₀) * (v * ‖q‖ ^ 2 / 2) ≤ truncatedGaussianCGF E v R q ∧
          truncatedGaussianCGF E v R q ≤ (1 + ε₀) * (v * ‖q‖ ^ 2 / 2) := by
      intro q hq
      let g : ℝ → ℝ := fun s ↦ truncatedGaussianCGF E v R (s • q)
      have hftc := truncatedGaussianCGF_eq_integral_secondDeriv (E := E) hv hR q
      have hcd : ContDiff ℝ 2 g := contDiff_truncatedGaussianCGF_slice (E := E) hv hR q
      have hcd1 : ContDiff ℝ 1 (deriv g) :=
        ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hcd).2.2
      have hcont_g'' : Continuous (deriv (deriv g)) := hcd1.continuous_deriv le_rfl
      have hint_g'' : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * deriv (deriv g) t) volume 0 1 :=
        ((continuous_const.sub continuous_id).mul hcont_g'').continuousOn.intervalIntegrable
      have hint_const : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ ↦ (1 - t) * c) volume 0 1 :=
        fun c ↦ ((continuous_const.sub continuous_id).mul
          continuous_const).continuousOn.intervalIntegrable
      have hval_half : (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
        have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 2 / 2) (1 - t) t := fun t _ ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
            ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
          exact (((hlin.pow 2).neg).div_const 2).congr_deriv
            (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (continuous_const.sub continuous_id).continuousOn.intervalIntegrable]
        norm_num
      constructor
      · have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
          (hint_const ((1 - ε₀) * v * ‖q‖ ^ 2)) hint_g'' fun t ht ↦ by
          have hbd := (secondDeriv_truncatedGaussianCGF_slice_bounds (E := E) hd hv hR_lb hq ht).1
          exact mul_le_mul_of_nonneg_left hbd (by linarith [ht.2])
        rw [intervalIntegral.integral_mul_const, hval_half] at hmono
        rw [hftc]; linarith
      · have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
          hint_g'' (hint_const ((1 + ε₀) * v * ‖q‖ ^ 2)) fun t ht ↦ by
          have hbd := (secondDeriv_truncatedGaussianCGF_slice_bounds (E := E) hd hv hR_lb hq ht).2
          exact mul_le_mul_of_nonneg_left hbd (by linarith [ht.2])
        rw [intervalIntegral.integral_mul_const, hval_half] at hmono
        rw [hftc]; linarith
    have hreduce : ∀ p : E, R / (2 * v) < ‖p‖ →
        ∃ p₀ : E, ‖p₀‖ = R / (2 * v) ∧
          ⟪p, u⟫_ℝ - truncatedGaussianCGF E v R p ≤ ⟪p₀, u⟫_ℝ - truncatedGaussianCGF E v R p₀ := by
      intro p hp_gt
      have hrad_pos : 0 < R / (2 * v) := div_pos hR (by positivity)
      let t : ℝ := ‖p‖ / (R / (2 * v))
      have ht_gt1 : 1 < t := (one_lt_div hrad_pos).2 hp_gt
      let p₀ : E := t⁻¹ • p
      have hp₀_norm : ‖p₀‖ = R / (2 * v) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
        dsimp only [t]
        field_simp [hrad_pos.ne', (hrad_pos.trans hp_gt).ne']
      have hp_eq : p = t • p₀ := by
        simp [p₀, smul_smul, mul_inv_cancel₀ (by linarith : t ≠ 0)]
      let ψ : ℝ → ℝ := fun s ↦ truncatedGaussianCGF E v R (s • p₀) - ⟪s • p₀, u⟫_ℝ
      have hψ_conv : ConvexOn ℝ Set.univ ψ := by
        refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
        have hH := (convexOn_truncatedGaussianCGF (E := E) hv hR).2 (Set.mem_univ (s₁ • p₀))
          (Set.mem_univ (s₂ • p₀)) ha.le hb.le hab
        have hlin : (a • s₁ + b • s₂) • p₀ = a • (s₁ • p₀) + b • (s₂ • p₀) := by
          simp only [smul_eq_mul, add_smul, smul_smul]
        have h1 : ⟪a • (s₁ • p₀) + b • (s₂ • p₀), u⟫_ℝ =
            a * ⟪s₁ • p₀, u⟫_ℝ + b * ⟪s₂ • p₀, u⟫_ℝ := by
          rw [inner_add_left]
          congr 1 <;> rw [real_inner_smul_left]
        dsimp only [ψ]
        rw [hlin, h1]
        simp only [smul_eq_mul] at hH ⊢
        linarith [hH]
      have hψ_deriv : HasDerivAt ψ (⟪∇ (truncatedGaussianCGF E v R) p₀ - u, p₀⟫_ℝ) 1 := by
        have hH_deriv : HasDerivAt (fun s : ℝ ↦ truncatedGaussianCGF E v R (s • p₀))
            ⟪∇ (truncatedGaussianCGF E v R) p₀, p₀⟫_ℝ 1 := by
          have hfd : HasFDerivAt (truncatedGaussianCGF E v R)
              (innerSL ℝ (∇ (truncatedGaussianCGF E v R) p₀)) ((1 : ℝ) • p₀) := by
            rw [one_smul, gradient_truncatedGaussianCGF hv hR p₀]
            exact hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_truncatedGaussianCGF hv hR p₀)
          have hline : HasDerivAt (fun s : ℝ ↦ s • p₀) p₀ (1 : ℝ) := by
            simpa using (hasDerivAt_id (1 : ℝ)).smul_const p₀
          have hcomp := hfd.comp_hasDerivAt (1 : ℝ) hline
          rw [innerSL_apply_apply ℝ] at hcomp
          exact hcomp
        have hlin_deriv : HasDerivAt (fun s : ℝ ↦ ⟪s • p₀, u⟫_ℝ) ⟪p₀, u⟫_ℝ 1 := by
          have h : (fun s : ℝ ↦ ⟪s • p₀, u⟫_ℝ) = fun s : ℝ ↦ s * ⟪p₀, u⟫_ℝ := by
            ext s; rw [real_inner_smul_left]
          rw [h]
          simpa using (hasDerivAt_id (1 : ℝ)).mul_const ⟪p₀, u⟫_ℝ
        have hsub := hH_deriv.sub hlin_deriv
        refine hsub.congr_deriv ?_
        rw [inner_sub_left, real_inner_comm p₀ u]
      have hgrad_bd := norm_gradient_truncatedGaussianCGF_sub_smul_le (E := E) hd hv hR_lb hp₀_norm
      have hψ_pos : 0 < deriv ψ 1 := by
        rw [hψ_deriv.deriv]
        have hdecomp : ⟪∇ (truncatedGaussianCGF E v R) p₀ - u, p₀⟫_ℝ =
            v * ‖p₀‖ ^ 2 - ⟪u, p₀⟫_ℝ +
              ⟪∇ (truncatedGaussianCGF E v R) p₀ - v • p₀, p₀⟫_ℝ := by
          have h1 : ∇ (truncatedGaussianCGF E v R) p₀ - u =
              v • p₀ - u + (∇ (truncatedGaussianCGF E v R) p₀ - v • p₀) := by abel
          rw [h1, inner_add_left, inner_sub_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq]
        have hcs1 : ⟪u, p₀⟫_ℝ ≤ ‖u‖ * ‖p₀‖ :=
          (le_abs_self _).trans (abs_real_inner_le_norm u p₀)
        have hcs2 : -⟪∇ (truncatedGaussianCGF E v R) p₀ - v • p₀, p₀⟫_ℝ ≤
            ‖∇ (truncatedGaussianCGF E v R) p₀ - v • p₀‖ * ‖p₀‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have hgap : ‖∇ (truncatedGaussianCGF E v R) p₀ - v • p₀‖ < R / 4 :=
          hgrad_bd.1.trans_lt hgrad_bd.2
        have hvp : v * ‖p₀‖ = R / 2 := by
          rw [hp₀_norm]; field_simp [hv.ne']
        have hpos_margin : 0 < R / 2 - ‖u‖ - ‖∇ (truncatedGaussianCGF E v R) p₀ - v • p₀‖ := by
          linarith
        have hmul_margin :
            0 < ‖p₀‖ * (R / 2 - ‖u‖ - ‖∇ (truncatedGaussianCGF E v R) p₀ - v • p₀‖) :=
          mul_pos (by rw [hp₀_norm]; exact hrad_pos) hpos_margin
        calc
          0 < ‖p₀‖ * (R / 2 - ‖u‖ - ‖∇ (truncatedGaussianCGF E v R) p₀ - v • p₀‖) := hmul_margin
          _ = v * ‖p₀‖ ^ 2 - ‖u‖ * ‖p₀‖ - ‖∇ (truncatedGaussianCGF E v R) p₀ - v • p₀‖ * ‖p₀‖ := by
                rw [sq, ← mul_assoc, hvp]; ring
          _ ≤ ⟪∇ (truncatedGaussianCGF E v R) p₀ - u, p₀⟫_ℝ := by linarith [hdecomp, hcs1, hcs2]
      have hslope := hψ_conv.deriv_le_slope (Set.mem_univ (1 : ℝ)) (Set.mem_univ t) ht_gt1
        hψ_deriv.differentiableAt
      rw [slope_def_field, le_div_iff₀ (by linarith)] at hslope
      have hψ_le : ψ 1 ≤ ψ t := by
        nlinarith [hψ_pos]
      dsimp only [ψ] at hψ_le
      rw [one_smul, ← hp_eq] at hψ_le
      exact ⟨p₀, hp₀_norm, by linarith⟩
    have hptwise_ub : ∀ p : E,
        ⟪p, u⟫_ℝ - truncatedGaussianCGF E v R p ≤ ‖u‖ ^ 2 / (2 * (1 - ε₀) * v) := by
      intro p
      have hq_exists : ∃ q : E, ‖q‖ ≤ R / (2 * v) ∧
          ⟪p, u⟫_ℝ - truncatedGaussianCGF E v R p ≤
            ⟪q, u⟫_ℝ - truncatedGaussianCGF E v R q := by
        by_cases hp_le : ‖p‖ ≤ R / (2 * v)
        · exact ⟨p, hp_le, le_rfl⟩
        · obtain ⟨p₀, hp₀_norm, hle⟩ := hreduce p (lt_of_not_ge hp_le)
          exact ⟨p₀, hp₀_norm.le, hle⟩
      obtain ⟨q, hq_le, hp_le_q⟩ := hq_exists
      have hq_cgf := (hcgf_tight q hq_le).1
      have hsq_nonneg : 0 ≤ ((1 - ε₀) * v / 2) *
          ‖q - ((1 - ε₀) * v)⁻¹ • u‖ ^ 2 := by positivity
      have hcomplete : ⟪q, u⟫_ℝ - (1 - ε₀) * (v * ‖q‖ ^ 2 / 2) =
          ‖u‖ ^ 2 / (2 * (1 - ε₀) * v) -
            ((1 - ε₀) * v / 2) * ‖q - ((1 - ε₀) * v)⁻¹ • u‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
          real_inner_smul_right]
        field_simp [h1_sub_pos.ne', hv.ne']
        ring
      linarith
    have hbdd : BddAbove (Set.range fun p : E ↦ ⟪p, u⟫_ℝ - truncatedGaussianCGF E v R p) :=
      ⟨‖u‖ ^ 2 / (2 * (1 - ε₀) * v), by rintro _ ⟨p, rfl⟩; exact hptwise_ub p⟩
    have hnonneg_conj : (0 : EReal) ≤ truncatedGaussianConjugate E v R u := by
      rw [truncatedGaussianConjugate_eq_iSup]
      refine le_iSup_of_le (0 : E) ?_
      simp [truncatedGaussianCGF_zero hv hR]
    have hsup_le_ub : truncatedGaussianConjugate E v R u ≤
        ((‖u‖ ^ 2 / (2 * (1 - ε₀) * v) : ℝ) : EReal) := by
      rw [truncatedGaussianConjugate_eq_iSup]
      exact iSup_le fun p ↦ EReal.coe_le_coe_iff.2 (hptwise_ub p)
    have hlt_top : truncatedGaussianConjugate E v R u < ⊤ :=
      lt_of_le_of_lt hsup_le_ub (EReal.coe_lt_top _)
    have hub_final : ‖u‖ ^ 2 / (2 * (1 - ε₀) * v) ≤ (1 + 2 * ε) * (‖u‖ ^ 2 / (2 * v)) := by
      have hinv : (1 - ε₀)⁻¹ ≤ 1 + 2 * ε := by
        have h1 : (1 - ε₀)⁻¹ = 1 + ε₀ / (1 - ε₀) := by field_simp [h1_sub_pos.ne']; ring
        have h2 : ε₀ / (1 - ε₀) ≤ 2 * ε₀ := by
          rw [div_le_iff₀ h1_sub_pos]; nlinarith
        have h3 : 2 * ε₀ ≤ 2 * ε := by linarith
        linarith
      calc
        ‖u‖ ^ 2 / (2 * (1 - ε₀) * v) = (1 - ε₀)⁻¹ * (‖u‖ ^ 2 / (2 * v)) := by
              field_simp [h1_sub_pos.ne', hv.ne']
        _ ≤ (1 + 2 * ε) * (‖u‖ ^ 2 / (2 * v)) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
    let p_star : E := ((1 + ε₀) * v)⁻¹ • u
    have hp_star_norm : ‖p_star‖ ≤ R / (2 * v) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      have h1 : ((1 + ε₀) * v)⁻¹ ≤ v⁻¹ := by
        rw [inv_le_inv₀ (by positivity) hv]
        nlinarith
      calc
        ((1 + ε₀) * v)⁻¹ * ‖u‖ ≤ v⁻¹ * (R / 4) :=
              mul_le_mul h1 hu (norm_nonneg u) (inv_nonneg.mpr (by positivity))
        _ = R / (4 * v) := by field_simp [hv.ne']
        _ ≤ R / (2 * v) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
    have hp_star_cgf := (hcgf_tight p_star hp_star_norm).2
    have hval_star : ⟪p_star, u⟫_ℝ - (1 + ε₀) * (v * ‖p_star‖ ^ 2 / 2) =
        (1 + ε₀)⁻¹ * (‖u‖ ^ 2 / (2 * v)) := by
      dsimp only [p_star]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      field_simp [hv.ne', (by positivity : (0 : ℝ) < 1 + ε₀)]
      ring
    have hinv_lb : 1 - 2 * ε ≤ (1 + ε₀)⁻¹ := by
      have h1 : 1 - ε₀ ≤ (1 + ε₀)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ε₀]
      have h2 : ε₀ ≤ ε := by linarith [truncatedGaussianError_pos E v R]
      linarith
    have hlb_final : (1 - 2 * ε) * (‖u‖ ^ 2 / (2 * v)) ≤
        ⟪p_star, u⟫_ℝ - truncatedGaussianCGF E v R p_star := by
      calc
        (1 - 2 * ε) * (‖u‖ ^ 2 / (2 * v))
            ≤ (1 + ε₀)⁻¹ * (‖u‖ ^ 2 / (2 * v)) :=
              mul_le_mul_of_nonneg_right hinv_lb (by positivity)
        _ = ⟪p_star, u⟫_ℝ - (1 + ε₀) * (v * ‖p_star‖ ^ 2 / 2) := hval_star.symm
        _ ≤ ⟪p_star, u⟫_ℝ - truncatedGaussianCGF E v R p_star := by linarith
    have hconj_lb : (((1 - 2 * ε) * (‖u‖ ^ 2 / (2 * v)) : ℝ) : EReal) ≤
        truncatedGaussianConjugate E v R u := by
      rw [truncatedGaussianConjugate_eq_iSup]
      exact le_iSup_of_le p_star (EReal.coe_le_coe_iff.2 hlb_final)
    have hconj_ub : truncatedGaussianConjugate E v R u ≤
        (((1 + 2 * ε) * (‖u‖ ^ 2 / (2 * v)) : ℝ) : EReal) :=
      hsup_le_ub.trans (EReal.coe_le_coe_iff.2 hub_final)
    exact ⟨hbdd, hnonneg_conj, hlt_top, hconj_lb, hconj_ub⟩

/-- Real-valued supremum form of `PaperLib.ProbabilityTheory.truncatedGaussianConjugate_bounds`. -/
theorem truncatedGaussianConjugate_toReal_bounds {v R : ℝ} (hv : 0 < v)
    (hR_lb : 4 * Real.sqrt v *
      Real.sqrt (((Module.finrank ℝ E : ℝ) + 3) * Real.log 2 +
        Real.log ((Module.finrank ℝ E : ℝ) + 1)) ≤ R)
    {u : E} (hu : ‖u‖ ≤ R / 4) :
    (1 - 2 * truncatedGaussianError E v R) * (‖u‖ ^ 2 / (2 * v)) ≤
        ⨆ p : E, (⟪p, u⟫_ℝ - truncatedGaussianCGF E v R p) ∧
      ⨆ p : E, (⟪p, u⟫_ℝ - truncatedGaussianCGF E v R p) ≤
        (1 + 2 * truncatedGaussianError E v R) * (‖u‖ ^ 2 / (2 * v)) := by
  obtain ⟨_, hbdd, -, -, hlb, hub⟩ := truncatedGaussianConjugate_bounds (E := E) hv hR_lb hu
  have hconj_le : truncatedGaussianConjugate E v R u ≤
      ((⨆ p : E, (⟪p, u⟫_ℝ - truncatedGaussianCGF E v R p) : ℝ) : EReal) := by
    rw [truncatedGaussianConjugate_eq_iSup]
    exact iSup_le fun p ↦ EReal.coe_le_coe_iff.2 (le_ciSup hbdd p)
  refine ⟨EReal.coe_le_coe_iff.1 (hlb.trans hconj_le), ciSup_le fun p ↦ ?_⟩
  have hp_le : ((⟪p, u⟫_ℝ - truncatedGaussianCGF E v R p : ℝ) : EReal) ≤
      truncatedGaussianConjugate E v R u := by
    rw [truncatedGaussianConjugate_eq_iSup]
    exact le_iSup (fun q : E ↦ ((⟪q, u⟫_ℝ - truncatedGaussianCGF E v R q : ℝ) : EReal)) p
  exact EReal.coe_le_coe_iff.1 (hp_le.trans hub)

end MainBounds

/-! ### 7. Coordinate-Space Specialization and Non-Vacuity / Sharpness Witnesses -/

section CoordinateSpecializationAndWitnesses

/-- On `EuclideanSpace ℝ (Fin d)`, `isotropicGaussianVar _ v` coincides with
`ProbabilityTheory.multivariateGaussian 0 (v • 1)` for every `0 ≤ v`. -/
theorem isotropicGaussianVar_euclideanSpace_eq_multivariateGaussian (d : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    isotropicGaussianVar (EuclideanSpace ℝ (Fin d)) v =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (v • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hpsd1 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ v • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.nonneg_iff_posSemidef.2 (Matrix.PosSemidef.one.smul hv)
  have hpsd2 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ Real.sqrt v • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.nonneg_iff_posSemidef.2 (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg v))
  have hsqrt : CFC.sqrt (v • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      Real.sqrt v • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine (CFC.sqrt_eq_iff (v • (1 : Matrix (Fin d) (Fin d) ℝ))
      (Real.sqrt v • (1 : Matrix (Fin d) (Fin d) ℝ)) hpsd1 hpsd2).2 ?_
    rw [smul_mul_smul_comm, mul_one, Real.mul_self_sqrt hv]
  rw [isotropicGaussianVar_def, multivariateGaussian, hsqrt]
  congr 1
  ext x
  rw [zero_add, map_smul, map_one, smul_apply, one_apply_eq_self]

/-- Random-vector `EuclideanSpace ℝ (Fin d)` / `HasLaw` specialization of the truncated Gaussian
CGF and Fenchel--Legendre conjugate bounds. -/
theorem truncatedGaussianCGF_and_conjugate_bounds_hasLaw {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {W : Ω → EuclideanSpace ℝ (Fin d)} {W_tilde : Ω' → EuclideanSpace ℝ (Fin d)}
    {v R : ℝ} (hv : 0 < v)
    (hR_lb : 4 * Real.sqrt v *
      Real.sqrt (((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1)) ≤ R)
    (hW : HasLaw W (multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hW_tilde : HasLaw W_tilde
      ((P.map W)[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R]) P') :
    let H := fun p : EuclideanSpace ℝ (Fin d) ↦
      Real.log (∫ ω' : Ω', Real.exp ⟪p, W_tilde ω'⟫_ℝ ∂P')
    let L := fun u : EuclideanSpace ℝ (Fin d) ↦
      ⨆ p : EuclideanSpace ℝ (Fin d), (⟪p, u⟫_ℝ - H p)
    let ε := Real.exp (-R ^ 2 / (16 * v)) * (2 : ℝ) ^ (d + 3) * ((d : ℝ) + 1)
    (∀ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ R / (2 * v) →
      (1 - ε) * (v * ‖p‖ ^ 2 / 2) ≤ H p ∧ H p ≤ (1 + ε) * (v * ‖p‖ ^ 2 / 2)) ∧
    (∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ R / 4 →
      BddAbove (Set.range fun p : EuclideanSpace ℝ (Fin d) ↦ ⟪p, u⟫_ℝ - H p) ∧
      (1 - 2 * ε) * (‖u‖ ^ 2 / (2 * v)) ≤ L u ∧
      L u ≤ (1 + 2 * ε) * (‖u‖ ^ 2 / (2 * v))) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
    finrank_euclideanSpace_fin
  have hR_lb' : 4 * Real.sqrt v *
      Real.sqrt (((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + 3) * Real.log 2 +
        Real.log ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + 1)) ≤ R := by
    simpa [hfin] using hR_lb
  have hR : 0 < R := pos_radius_of_threshold hv hR_lb'
  have hlaw_tilde : HasLaw W_tilde (truncatedGaussianBall (EuclideanSpace ℝ (Fin d)) v R) P' := by
    refine ⟨hW_tilde.aemeasurable, ?_⟩
    rw [hW_tilde.map_eq, hW.map_eq,
      ← isotropicGaussianVar_euclideanSpace_eq_multivariateGaussian d hv.le,
      truncatedGaussianBall_def]
  have hH_eq : ∀ p : EuclideanSpace ℝ (Fin d),
      Real.log (∫ ω' : Ω', Real.exp ⟪p, W_tilde ω'⟫_ℝ ∂P') =
        truncatedGaussianCGF (EuclideanSpace ℝ (Fin d)) v R p := fun p ↦ by
    rw [truncatedGaussianCGF_def, ← hlaw_tilde.map_eq,
      integral_map hlaw_tilde.aemeasurable (by fun_prop)]
  have hε_eq : truncatedGaussianError (EuclideanSpace ℝ (Fin d)) v R =
      Real.exp (-R ^ 2 / (16 * v)) * (2 : ℝ) ^ (d + 3) * ((d : ℝ) + 1) := by
    rw [truncatedGaussianError_def, hfin]
  refine ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩
  · dsimp only
    rw [hH_eq p, ← hε_eq]
    exact ⟨(truncatedGaussianCGF_bounds hv hR_lb' hp).2.1,
      (truncatedGaussianCGF_bounds hv hR_lb' hp).2.2⟩
  · dsimp only
    simp_rw [hH_eq]
    rw [← hε_eq]
    exact ⟨(truncatedGaussianConjugate_bounds hv hR_lb' hu).2.1,
      (truncatedGaussianConjugate_toReal_bounds hv hR_lb' hu).1,
      (truncatedGaussianConjugate_toReal_bounds hv hR_lb' hu).2⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` with `v = 1` and `R = 12`:
the threshold inequality holds unconditionally, `ε(1, 12) < 1 / 16`, and the primal and dual
bounds yield strictly positive lower bounds at `p = 1` and `u = 1`. -/
theorem truncatedGaussianCGF_nonvacuity_fin_one :
    let E := EuclideanSpace ℝ (Fin 1)
    let p : E := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    4 * Real.sqrt 1 *
        Real.sqrt (((Module.finrank ℝ E : ℝ) + 3) * Real.log 2 +
          Real.log ((Module.finrank ℝ E : ℝ) + 1)) ≤ 12 ∧
      truncatedGaussianError E 1 12 < 1 / 16 ∧
      ‖p‖ ≤ 12 / (2 * 1) ∧ ‖p‖ ≤ 12 / 4 ∧
      0 < (1 - truncatedGaussianError E 1 12) * (1 * ‖p‖ ^ 2 / 2) ∧
      (1 - truncatedGaussianError E 1 12) * (1 * ‖p‖ ^ 2 / 2) ≤ truncatedGaussianCGF E 1 12 p ∧
      0 < (1 - 2 * truncatedGaussianError E 1 12) * (‖p‖ ^ 2 / (2 * 1)) ∧
      (((1 - 2 * truncatedGaussianError E 1 12) * (‖p‖ ^ 2 / (2 * 1)) : ℝ) : EReal) ≤
        truncatedGaussianConjugate E 1 12 p := by
  let E := EuclideanSpace ℝ (Fin 1)
  let p : E := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
  have hfin : Module.finrank ℝ E = 1 := finrank_euclideanSpace_fin
  have hlog2_lt : 5 * Real.log 2 < 4 := by
    rw [show (5 : ℝ) * Real.log 2 = ((5 : ℕ) : ℝ) * Real.log 2 by norm_num,
      ← Real.log_pow, Real.log_lt_iff_lt_exp (by positivity)]
    have hsum : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / i.factorial) ≤ Real.exp 1 :=
      Real.sum_le_exp_of_nonneg (by norm_num) 4
    have hval : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / i.factorial) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    rw [hval] at hsum
    have hexp4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp4]
    have hpow : (8 / 3 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := by gcongr
    linarith [show (2 : ℝ) ^ 5 < (8 / 3 : ℝ) ^ 4 by norm_num]
  have hR_lb : 4 * Real.sqrt 1 *
      Real.sqrt (((Module.finrank ℝ E : ℝ) + 3) * Real.log 2 +
        Real.log ((Module.finrank ℝ E : ℝ) + 1)) ≤ 12 := by
    rw [hfin, Real.sqrt_one, mul_one]
    push_cast
    have harg : ((1 : ℝ) + 3) * Real.log 2 + Real.log ((1 : ℝ) + 1) = 5 * Real.log 2 := by
      norm_num; ring
    rw [harg]
    have hsqrt : Real.sqrt (5 * Real.log 2) ≤ 2 := by
      have h1 : Real.sqrt (5 * Real.log 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hlog2_lt.le
      have h2 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    linarith
  have herr_lt : truncatedGaussianError E 1 12 < 1 / 16 := by
    rw [truncatedGaussianError_def, hfin]
    have h2_lt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpow9 : (512 : ℝ) < Real.exp 9 := by
      have hexp9 : Real.exp 9 = (Real.exp 1) ^ 9 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp9]
      have h1 : (2 : ℝ) ^ 9 < (Real.exp 1) ^ 9 := by gcongr
      linarith [show (2 : ℝ) ^ 9 = 512 by norm_num]
    have hexp_neg : Real.exp (-12 ^ 2 / (16 * 1)) < 1 / 512 := by
      rw [show (-12 ^ 2 / (16 * 1) : ℝ) = -9 by norm_num, Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by positivity) hpow9
    norm_num at hexp_neg ⊢
    linarith
  have hp_norm : ‖p‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [p]
  have hp_prim : ‖p‖ ≤ 12 / (2 * 1) := by linarith [hp_norm]
  have hp_dual : ‖p‖ ≤ 12 / 4 := by linarith [hp_norm]
  have hcgf := truncatedGaussianCGF_bounds (E := E) (v := 1) (R := 12) one_pos hR_lb hp_prim
  have hconj := truncatedGaussianConjugate_bounds (E := E) (v := 1) (R := 12) one_pos hR_lb hp_dual
  have hpos1 : 0 < (1 - truncatedGaussianError E 1 12) * (1 * ‖p‖ ^ 2 / 2) := by
    rw [hp_norm]; norm_num; linarith
  have hpos2 : 0 < (1 - 2 * truncatedGaussianError E 1 12) * (‖p‖ ^ 2 / (2 * 1)) := by
    rw [hp_norm]; norm_num; linarith
  exact ⟨hR_lb, herr_lt, hp_prim, hp_dual, hpos1, hcgf.2.1, hpos2, hconj.2.2.2.2.1⟩

/-- Sharpness of the dual ball domain: whenever `dim E ≥ 1`, `v > 0`, `R > 0`, and `‖u‖ > R`,
`p ↦ ⟪p, u⟫ - H(p)` is unbounded above and `L(u) = ⊤`. -/
theorem truncatedGaussianConjugate_eq_top_of_norm_gt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (_hd : 1 ≤ Module.finrank ℝ E) {v R : ℝ} (hv : 0 < v) (hR : 0 < R) {u : E} (hu : R < ‖u‖) :
    ¬ BddAbove (Set.range fun p : E ↦ ⟪p, u⟫_ℝ - truncatedGaussianCGF E v R p) ∧
      truncatedGaussianConjugate E v R u = ⊤ := by
  have hH_le : ∀ p : E, truncatedGaussianCGF E v R p ≤ R * ‖p‖ := fun p ↦ by
    rw [truncatedGaussianCGF_def, ← truncatedGaussianMGF_def,
      Real.log_le_iff_le_exp (truncatedGaussianMGF_pos hv hR p)]
    exact (truncatedGaussianMGF_bounds hv hR p).2
  have hunbdd : ¬ BddAbove (Set.range fun p : E ↦ ⟪p, u⟫_ℝ - truncatedGaussianCGF E v R p) := by
    rintro ⟨M, hM⟩
    have hu_pos : 0 < ‖u‖ := hR.trans hu
    have hgap_pos : 0 < ‖u‖ * (‖u‖ - R) := mul_pos hu_pos (sub_pos.mpr hu)
    let t : ℝ := max 1 ((|M| + 1) / (‖u‖ * (‖u‖ - R)))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ht_gt : |M| / (‖u‖ * (‖u‖ - R)) < t := by
      have h1 : |M| / (‖u‖ * (‖u‖ - R)) < (|M| + 1) / (‖u‖ * (‖u‖ - R)) :=
        div_lt_div_of_pos_right (by linarith) hgap_pos
      exact h1.trans_le (le_max_right _ _)
    have hmem := hM ⟨t • u, rfl⟩
    have hval : M < ⟪t • u, u⟫_ℝ - truncatedGaussianCGF E v R (t • u) := by
      have hH_tu := hH_le (t • u)
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hH_tu
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hdiff : t * (‖u‖ * (‖u‖ - R)) = t * ‖u‖ ^ 2 - R * (t * ‖u‖) := by ring
      have hlt : |M| < t * (‖u‖ * (‖u‖ - R)) := (div_lt_iff₀ hgap_pos).1 ht_gt
      linarith [le_abs_self M, hdiff]
    linarith
  refine ⟨hunbdd, ?_⟩
  rw [truncatedGaussianConjugate_eq_iSup, iSup_eq_top]
  intro b hb
  induction b using EReal.rec with
  | bot => exact ⟨0, EReal.bot_lt_coe _⟩
  | coe x =>
    by_contra hnot
    push Not at hnot
    have hM : BddAbove (Set.range fun p : E ↦ ⟪p, u⟫_ℝ - truncatedGaussianCGF E v R p) := by
      refine ⟨x, ?_⟩
      rintro _ ⟨p, rfl⟩
      exact EReal.coe_le_coe_iff.1 (hnot p)
    exact hunbdd hM
  | top => exact absurd hb (lt_irrefl _)

end CoordinateSpecializationAndWitnesses

end PaperLib.ProbabilityTheory
