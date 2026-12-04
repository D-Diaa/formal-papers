/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Norm
import TauCeti.Probability.Moments.Variance

/-!
# Spherical and Uniform-Ball Projection Moments and Paley–Zygmund Anti-Concentration

This module develops first- and second-order linear-projection moments under the uniform laws on
the unit sphere and unit ball of a finite-dimensional real inner product space `E`, together with a
general Paley–Zygmund anti-concentration inequality and its specialization to uniform ball
projections.

## Main declarations (`namespace NonsmoothOptimization`)

- `integral_abs_inner_uniformSphereMeasure_le`: upper bound
  `∫ u, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E ≤ ‖g‖ / √(finrank ℝ E)` by Cauchy–Schwarz /
  variance nonnegativity.
- `integral_abs_inner_stdGaussian`: exact Gaussian projection first moment
  `∫ x, |⟪g, x⟫_ℝ| ∂stdGaussian E = √(2 / π) * ‖g‖`.
- `div_sqrt_finrank_le_integral_abs_inner_uniformSphereMeasure`: spherical projection lower
  bound `√(2 / π) * ‖g‖ / √(finrank ℝ E) ≤ ∫ u, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E` in
  positive dimension.
- `integral_abs_inner_uniformSphereMeasure_eq_norm_mul`,
  `exists_const_forall_integral_abs_inner_uniformSphereMeasure`,
  `exists_const_integral_abs_inner_uniformSphereMeasure`: rotational scaling and existence of a
  dimension-only constant `c ∈ [1 / 20, 1]` satisfying
  `∫ u, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E = c * ‖g‖ / √(finrank ℝ E)`.
- `integral_abs_inner_uniformBallMeasure_eq`,
  `div_sqrt_finrank_le_integral_abs_inner_uniformBallMeasure`,
  `integral_inner_sq_uniformBallMeasure`: polar–beta reduction for the uniform unit ball
  absolute first moment, the `‖g‖ / (4 * √(finrank ℝ E))` lower bound, and the exact second
  moment `‖g‖ ^ 2 / (finrank ℝ E + 2)`.
- `paley_zygmund_nonneg`, `measureReal_abs_inner_uniformBallMeasure_ge`: general Paley–Zygmund
  lower tail inequality on probability spaces and the `(1 / 32 : ℝ)` anti-concentration lower
  bound for `|⟪g, v⟫_ℝ| ≥ ‖g‖ / (8 * √(finrank ℝ E))` on the unit ball.
- `integral_abs_inner_uniformSphereMeasure_real`, `integral_abs_inner_uniformBallMeasure_real`,
  `integral_inner_sq_uniformBallMeasure_real`,
  `measureReal_abs_inner_uniformBallMeasure_real_one`: concrete `d = 1` (`E = ℝ`) evaluations.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real TauCeti.Probability
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace NonsmoothOptimization

section SphericalAndBallMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For any vector `g` in a finite-dimensional real inner product space `E`, the expected absolute
value of the linear projection `⟪g, u⟫_ℝ` of a uniform unit vector `u` is at most
`‖g‖ / √(finrank ℝ E)`. -/
theorem integral_abs_inner_uniformSphereMeasure_le (g : E) :
    ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E ≤
      ‖g‖ / Real.sqrt (Module.finrank ℝ E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    simp [hzero, Subsingleton.elim g 0]
  · have hf : MemLp (fun u : sphere (0 : E) 1 ↦ |⟪g, (u : E)⟫_ℝ|) 2
        (uniformSphereMeasure E) := by
      refine MemLp.of_bound (by fun_prop) ‖g‖ (.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      simpa [mem_sphere_zero_iff_norm.mp u.2] using abs_real_inner_le_norm g (u : E)
    have hle := MeasureTheory.integral_le_sqrt_integral_sq hf
    have hsq : ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ^ 2 ∂uniformSphereMeasure E =
        ‖g‖ ^ 2 / (Module.finrank ℝ E : ℝ) := by
      calc
        ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ^ 2 ∂uniformSphereMeasure E
            = ∫ u : sphere (0 : E) 1, ⟪g, (u : E)⟫_ℝ * ⟪g, (u : E)⟫_ℝ
                ∂uniformSphereMeasure E := by
          congr 1
          ext u
          rw [sq_abs, sq]
        _ = ‖g‖ ^ 2 / (Module.finrank ℝ E : ℝ) := by
          rw [integral_inner_mul_inner_uniformSphereMeasure, real_inner_self_eq_norm_sq]
    calc
      ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E
          ≤ Real.sqrt (∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ^ 2 ∂uniformSphereMeasure E) :=
        hle
      _ = Real.sqrt (‖g‖ ^ 2 / (Module.finrank ℝ E : ℝ)) := by rw [hsq]
      _ = ‖g‖ / Real.sqrt (Module.finrank ℝ E) := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg g)]

/-- For any vector `g` in a finite-dimensional real inner product space `E`, the standard Gaussian
expectation of `|⟪g, x⟫_ℝ|` equals `√(2 / π) * ‖g‖`. -/
theorem integral_abs_inner_stdGaussian (g : E) :
    ∫ x, |⟪g, x⟫_ℝ| ∂stdGaussian E = Real.sqrt (2 / Real.pi) * ‖g‖ := by
  let L : StrongDual ℝ E := innerSL ℝ g
  have hmap : (stdGaussian E).map L = gaussianReal 0 (‖g‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
  have hint : ∫ x, |⟪g, x⟫_ℝ| ∂stdGaussian E =
      ∫ y : ℝ, |y| ∂((stdGaussian E).map L) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp [L]
  rw [hint, hmap, integral_abs_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
  rw [show 2 * ‖g‖ ^ 2 / Real.pi = (2 / Real.pi) * ‖g‖ ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg g)]

/-- In positive dimension, the expected absolute linear projection of a uniform unit vector is at
least `√(2 / π) * ‖g‖ / √(finrank ℝ E)`. -/
theorem div_sqrt_finrank_le_integral_abs_inner_uniformSphereMeasure [Nontrivial E] (g : E) :
    (Real.sqrt (2 / Real.pi) * ‖g‖) / Real.sqrt (Module.finrank ℝ E) ≤
      ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E := by
  let p : Seminorm ℝ E := (normSeminorm ℝ ℝ).comp (innerSL ℝ g).toLinearMap
  have hp (x : E) : p x = |⟪g, x⟫_ℝ| := by simp [p]
  have h := p.div_sqrt_finrank_le_integral_seminorm_uniformSphereMeasure
  simpa only [hp, integral_abs_inner_stdGaussian] using h

/-- Rotational invariance of the expected absolute linear projection on the unit sphere: for any
unit vector `e` and any `g : E`, the spherical expectation of `|⟪g, u⟫_ℝ|` equals `‖g‖` times the
spherical expectation of `|⟪e, u⟫_ℝ|`. -/
theorem integral_abs_inner_uniformSphereMeasure_eq_norm_mul {e : E} (he : ‖e‖ = 1) (g : E) :
    ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E =
      ‖g‖ * ∫ u : sphere (0 : E) 1, |⟪e, (u : E)⟫_ℝ| ∂uniformSphereMeasure E := by
  have hnorm : ‖‖g‖ • e‖ = ‖g‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg g), he, mul_one]
  let f : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (‖g‖ • e - g))ᗮ
  have hfg : f (‖g‖ • e) = g := Submodule.reflection_sub hnorm
  let fs : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map f (fun x hx ↦ by simpa using hx)
  have hfs : Measurable fs := f.continuous.measurable.subtype_map _
  calc
    ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E
        = ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂((uniformSphereMeasure E).map fs) := by
      rw [f.map_uniformSphereMeasure]
    _ = ∫ u : sphere (0 : E) 1, |⟪g, (fs u : E)⟫_ℝ| ∂uniformSphereMeasure E := by
      rw [integral_map hfs.aemeasurable (by fun_prop)]
    _ = ∫ u : sphere (0 : E) 1, |⟪‖g‖ • e, (u : E)⟫_ℝ| ∂uniformSphereMeasure E := by
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      simp only [fs, Subtype.map_coe]
      conv_lhs => rw [← hfg]
      rw [f.inner_map_map]
    _ = ‖g‖ * ∫ u : sphere (0 : E) 1, |⟪e, (u : E)⟫_ℝ| ∂uniformSphereMeasure E := by
      simp_rw [real_inner_smul_left, abs_mul, abs_of_nonneg (norm_nonneg g), integral_const_mul]

/-- In positive dimension, there exists a constant `c ∈ [1 / 20, 1]` depending only on `E` such
that for every `g : E`,
`∫ u, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E = c * ‖g‖ / √(finrank ℝ E)`. -/
theorem exists_const_forall_integral_abs_inner_uniformSphereMeasure [Nontrivial E] :
    ∃ c ∈ Set.Icc (1 / 20 : ℝ) 1, ∀ g : E,
      ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E =
        c * ‖g‖ / Real.sqrt (Module.finrank ℝ E) := by
  let e : E := stdOrthonormalBasis ℝ E ⟨0, Module.finrank_pos⟩
  have he : ‖e‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 _
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 Module.finrank_pos
  have hsd_pos : 0 < Real.sqrt (Module.finrank ℝ E) := Real.sqrt_pos.2 hd_pos
  let c : ℝ :=
    (∫ u : sphere (0 : E) 1, |⟪e, (u : E)⟫_ℝ| ∂uniformSphereMeasure E) *
      Real.sqrt (Module.finrank ℝ E)
  have hc_le : c ≤ 1 := by
    have hup := integral_abs_inner_uniformSphereMeasure_le e
    rw [he] at hup
    exact (le_div_iff₀ hsd_pos).mp hup
  have hc_ge : (1 / 20 : ℝ) ≤ c := by
    have hlow := div_sqrt_finrank_le_integral_abs_inner_uniformSphereMeasure e
    rw [he, mul_one] at hlow
    have hsqrt_le : Real.sqrt (2 / Real.pi) ≤ c := (div_le_iff₀ hsd_pos).mp hlow
    have hpi : (1 / 20 : ℝ) ^ 2 ≤ 2 / Real.pi := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hhalf : (1 / 2 : ℝ) < 2 / Real.pi := by
        rw [lt_div_iff₀ Real.pi_pos]
        linarith
      linarith [show (1 / 20 : ℝ) ^ 2 ≤ 1 / 2 by norm_num]
    exact (Real.le_sqrt_of_sq_le hpi).trans hsqrt_le
  refine ⟨c, ⟨hc_ge, hc_le⟩, fun g ↦ ?_⟩
  rw [integral_abs_inner_uniformSphereMeasure_eq_norm_mul he g]
  dsimp [c]
  field_simp [hsd_pos.ne']

/-- In positive dimension, for every `g : E`, there exists `c ∈ [1 / 20, 1]` such that
`∫ u, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E = c * ‖g‖ / √(finrank ℝ E)`. -/
theorem exists_const_integral_abs_inner_uniformSphereMeasure [Nontrivial E] (g : E) :
    ∃ c ∈ Set.Icc (1 / 20 : ℝ) 1,
      ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E =
        c * ‖g‖ / Real.sqrt (Module.finrank ℝ E) := by
  obtain ⟨c, hc, hce⟩ := exists_const_forall_integral_abs_inner_uniformSphereMeasure (E := E)
  exact ⟨c, hc, hce g⟩

/-- In positive dimension, the expected absolute linear projection on the unit ball equals
`d / (d + 1)` times the corresponding expectation on the unit sphere, where `d = finrank ℝ E`. -/
theorem integral_abs_inner_uniformBallMeasure_eq [Nontrivial E] (g : E) :
    ∫ v, |⟪g, v⟫_ℝ| ∂uniformBallMeasure (0 : E) 1 =
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) *
        ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e : sphere (0 : E) 1 :=
    ⟨NormedSpace.normalize v₀, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hv₀)⟩
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 Module.finrank_pos
  have hbeta_prob : IsProbabilityMeasure (betaMeasure (Module.finrank ℝ E) 1) :=
    isProbabilityMeasureBeta hd one_pos
  have hball_prob : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hjoint := map_sphereDirection_prod_uniformBallMeasure e (0 : E) one_pos
  simp only [sub_zero, div_one] at hjoint
  let Φ : E → sphere (0 : E) 1 × ℝ := fun v ↦ (TauCeti.sphereDirection e v, ‖v‖)
  have hΦ : Measurable Φ := (TauCeti.measurable_sphereDirection e).prodMk measurable_norm
  have hpt (v : E) : |⟪g, v⟫_ℝ| = |⟪g, (TauCeti.sphereDirection e v : E)⟫_ℝ| * ‖v‖ := by
    conv_lhs => rw [← TauCeti.norm_smul_sphereDirection e v]
    rw [real_inner_smul_right, abs_mul, abs_of_nonneg (norm_nonneg v), mul_comm]
  calc
    ∫ v, |⟪g, v⟫_ℝ| ∂uniformBallMeasure (0 : E) 1
        = ∫ v, |⟪g, (TauCeti.sphereDirection e v : E)⟫_ℝ| * ‖v‖
            ∂uniformBallMeasure (0 : E) 1 :=
      integral_congr_ae (.of_forall hpt)
    _ = ∫ z : sphere (0 : E) 1 × ℝ, |⟪g, (z.1 : E)⟫_ℝ| * z.2
          ∂((uniformBallMeasure (0 : E) 1).map Φ) := by
      rw [integral_map hΦ.aemeasurable (by fun_prop)]
    _ = ∫ z : sphere (0 : E) 1 × ℝ, |⟪g, (z.1 : E)⟫_ℝ| * z.2
          ∂((uniformSphereMeasure E).prod (betaMeasure (Module.finrank ℝ E) 1)) := by
      rw [hjoint]
    _ = (∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E) *
          ∫ r, r ∂betaMeasure (Module.finrank ℝ E) 1 := by
      exact integral_prod_mul (L := ℝ) (fun u : sphere (0 : E) 1 ↦ |⟪g, (u : E)⟫_ℝ|) id
    _ = ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) *
          ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E := by
      rw [integral_id_betaMeasure hd one_pos, mul_comm]

private lemma one_div_sqrt_two_le_sqrt_two_div_pi :
    (1 / Real.sqrt 2 : ℝ) ≤ Real.sqrt (2 / Real.pi) := by
  have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 ≤ 2 / Real.pi := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma div_two_mul_sqrt_two_le_integral_abs_inner_uniformBallMeasure [Nontrivial E]
    (g : E) :
    ‖g‖ / (2 * Real.sqrt 2 * Real.sqrt (Module.finrank ℝ E)) ≤
      ∫ v, |⟪g, v⟫_ℝ| ∂uniformBallMeasure (0 : E) 1 := by
  have hd1 : (1 : ℝ) ≤ Module.finrank ℝ E := Nat.one_le_cast.2 Module.finrank_pos
  have hratio : (1 / 2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hsphere :
      (1 / Real.sqrt 2) * ‖g‖ / Real.sqrt (Module.finrank ℝ E) ≤
        ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E := by
    have h := div_sqrt_finrank_le_integral_abs_inner_uniformSphereMeasure g
    refine le_trans ?_ h
    gcongr
    exact one_div_sqrt_two_le_sqrt_two_div_pi
  have hsph_nonneg :
      0 ≤ ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [integral_abs_inner_uniformBallMeasure_eq]
  calc
    ‖g‖ / (2 * Real.sqrt 2 * Real.sqrt (Module.finrank ℝ E))
        = (1 / 2 : ℝ) * ((1 / Real.sqrt 2) * ‖g‖ / Real.sqrt (Module.finrank ℝ E)) := by
      ring
    _ ≤ (1 / 2 : ℝ) *
          ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E := by
      gcongr
    _ ≤ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) *
          ∫ u : sphere (0 : E) 1, |⟪g, (u : E)⟫_ℝ| ∂uniformSphereMeasure E := by
      gcongr

/-- In positive dimension, the expected absolute linear projection of a uniform point in the unit
ball is at least `‖g‖ / (4 * √(finrank ℝ E))`. -/
theorem div_sqrt_finrank_le_integral_abs_inner_uniformBallMeasure [Nontrivial E] (g : E) :
    ‖g‖ / (4 * Real.sqrt (Module.finrank ℝ E)) ≤
      ∫ v, |⟪g, v⟫_ℝ| ∂uniformBallMeasure (0 : E) 1 := by
  refine le_trans ?_ (div_two_mul_sqrt_two_le_integral_abs_inner_uniformBallMeasure g)
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 Module.finrank_pos
  have hsqrt_d : 0 < Real.sqrt (Module.finrank ℝ E) := Real.sqrt_pos.2 hd_pos
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hdenom : 2 * Real.sqrt 2 * Real.sqrt (Module.finrank ℝ E) ≤
      4 * Real.sqrt (Module.finrank ℝ E) := by nlinarith
  have hpos : 0 < 2 * Real.sqrt 2 * Real.sqrt (Module.finrank ℝ E) := by positivity
  exact div_le_div_of_nonneg_left (norm_nonneg g) hpos hdenom

/-- The second moment of the linear projection `⟪g, v⟫_ℝ` under the uniform law on the unit ball
equals `‖g‖ ^ 2 / (finrank ℝ E + 2)`. -/
theorem integral_inner_sq_uniformBallMeasure (g : E) :
    ∫ v, ⟪g, v⟫_ℝ ^ 2 ∂uniformBallMeasure (0 : E) 1 =
      ‖g‖ ^ 2 / ((Module.finrank ℝ E : ℝ) + 2) := by
  have hball_prob : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hmem : MemLp id 2 (uniformBallMeasure (0 : E) 1) := memLp_id_uniformBallMeasure (0 : E) 1 2
  have hcov := congrArg (fun B ↦ B g g) (covarianceBilin_uniformBallMeasure (E := E) 0 zero_le_one)
  rw [covarianceBilin_apply hmem] at hcov
  have hmean : (uniformBallMeasure (0 : E) 1)[id] = 0 :=
    integral_id_uniformBallMeasure (0 : E) zero_le_one
  have hinner : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) g g = ‖g‖ ^ 2 := by
    rw [innerSL_apply_apply (𝕜 := ℝ) g g, real_inner_self_eq_norm_sq]
  simp only [hmean, sub_zero, ← sq, smul_apply, smul_eq_mul, hinner, one_pow] at hcov
  simpa [div_eq_mul_inv, mul_comm] using hcov

end SphericalAndBallMoments

section PaleyZygmund

/-- **Paley–Zygmund inequality.** On a probability space `(Ω, μ)`, any square-integrable
nonnegative random variable `X` and threshold `θ ∈ [0, 1]` satisfy
`(1 - θ) ^ 2 * (∫ ω, X ω ∂μ) ^ 2 ≤ (∫ ω, X ω ^ 2 ∂μ) * μ.real {ω | θ * ∫ ω', X ω' ∂μ ≤ X ω}`. -/
theorem paley_zygmund_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX0 : 0 ≤ X) (hX : MemLp X 2 μ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∫ ω, X ω ∂μ) ^ 2 ≤
      (∫ ω, X ω ^ 2 ∂μ) * μ.real {ω | θ * ∫ ω', X ω' ∂μ ≤ X ω} := by
  set m : ℝ := ∫ ω, X ω ∂μ
  set S : Set Ω := {ω | θ * m ≤ X ω}
  have hm0 : 0 ≤ m := integral_nonneg hX0
  have hS : NullMeasurableSet S μ := hX.aemeasurable.nullMeasurable measurableSet_Ici
  have hX_int : Integrable X μ := hX.integrable one_le_two
  have hInd_X : Integrable (S.indicator X) μ := hX_int.indicator₀ hS
  have hpt : ∀ ω, X ω ≤ θ * m + S.indicator X ω := fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      linarith [mul_nonneg hθ0 hm0]
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact le_of_lt (lt_of_not_ge hω)
  have hm_le : m ≤ θ * m + ∫ ω, S.indicator X ω ∂μ := by
    calc
      m = ∫ ω, X ω ∂μ := rfl
      _ ≤ ∫ ω, (θ * m + S.indicator X ω) ∂μ :=
        integral_mono hX_int ((integrable_const _).add hInd_X) hpt
      _ = θ * m + ∫ ω, S.indicator X ω ∂μ := by
        rw [integral_add (integrable_const _) hInd_X, integral_const, probReal_univ, smul_eq_mul,
          one_mul]
  have hsub : (1 - θ) * m ≤ ∫ ω, S.indicator X ω ∂μ := by linarith
  let ind : Ω → ℝ := S.indicator fun _ ↦ 1
  have hind0 : 0 ≤ᵐ[μ] ind := .of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hind_meas : AEStronglyMeasurable ind μ := aestronglyMeasurable_const.indicator₀ hS
  have hind_memLp : MemLp ind (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact MemLp.of_bound hind_meas 1 (.of_forall fun ω ↦ by
      by_cases hω : ω ∈ S <;> simp [ind, hω])
  have hX_memLp : MemLp X (ENNReal.ofReal 2) μ := by
    simpa [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] using hX
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hX0) hind0 hX_memLp hind_memLp
  have hprod_eq : (fun ω ↦ X ω * ind ω) = S.indicator X := by
    ext ω
    by_cases hω : ω ∈ S <;> simp [ind, hω]
  have hind_sq : (fun ω ↦ ind ω ^ (2 : ℝ)) = ind := by
    ext ω
    by_cases hω : ω ∈ S <;> simp [ind, hω]
  have hX_sq : (fun ω ↦ X ω ^ (2 : ℝ)) = fun ω ↦ X ω ^ 2 := by
    ext ω
    exact Real.rpow_two (X ω)
  have hind_int : ∫ ω, ind ω ∂μ = μ.real S := by
    rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, mul_one]
  rw [hprod_eq, hind_sq, hX_sq, hind_int] at hholder
  have hnonneg : 0 ≤ (1 - θ) * m := mul_nonneg (sub_nonneg.2 hθ1) hm0
  have hsq : ((1 - θ) * m) ^ 2 ≤
      ((∫ ω, X ω ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ.real S) ^ (1 / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hnonneg (hsub.trans hholder) 2
  have hE2_nonneg : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  rw [mul_pow, mul_pow] at hsq
  have hE2_sq : ((∫ ω, X ω ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 = ∫ ω, X ω ^ 2 ∂μ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hE2_nonneg]
    norm_num
  have hS_sq : ((μ.real S) ^ (1 / 2 : ℝ)) ^ 2 = μ.real S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]
    norm_num
  rwa [hE2_sq, hS_sq] at hsq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In positive dimension, the linear projection `|⟪g, v⟫_ℝ|` of a uniform point `v` in the unit
ball exceeds `‖g‖ / (8 * √(finrank ℝ E))` with probability at least `1 / 32`. -/
theorem measureReal_abs_inner_uniformBallMeasure_ge [Nontrivial E] (g : E) :
    (1 / 32 : ℝ) ≤ (uniformBallMeasure (0 : E) 1).real
      {v : E | ‖g‖ / (8 * Real.sqrt (Module.finrank ℝ E)) ≤ |⟪g, v⟫_ℝ|} := by
  have hball_prob : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  by_cases hg : g = 0
  · subst hg
    have huniv : {v : E | ‖(0 : E)‖ / (8 * Real.sqrt (Module.finrank ℝ E)) ≤ |⟪(0 : E), v⟫_ℝ|} =
        Set.univ := by
      ext v
      simp
    rw [huniv, probReal_univ]
    norm_num
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg
    have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 Module.finrank_pos
    have hsqrt_d : 0 < Real.sqrt (Module.finrank ℝ E) := Real.sqrt_pos.2 hd_pos
    set X : E → ℝ := fun v ↦ |⟪g, v⟫_ℝ|
    set m : ℝ := ∫ v, X v ∂uniformBallMeasure (0 : E) 1
    have hX0 : 0 ≤ X := fun _ ↦ abs_nonneg _
    have hX_mem : MemLp X 2 (uniformBallMeasure (0 : E) 1) := by
      have hid : MemLp id 2 (uniformBallMeasure (0 : E) 1) := memLp_id_uniformBallMeasure 0 1 2
      simpa [X, Real.norm_eq_abs, innerSL_apply_apply] using (hid.continuousLinearMap_comp
        (innerSL ℝ g)).norm
    have hpz := paley_zygmund_nonneg hX0 hX_mem (θ := 1 / 2) (by norm_num) (by norm_num)
    have hm_low : ‖g‖ / (2 * Real.sqrt 2 * Real.sqrt (Module.finrank ℝ E)) ≤ m :=
      div_two_mul_sqrt_two_le_integral_abs_inner_uniformBallMeasure g
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hset_sub : {v : E | (1 / 2 : ℝ) * m ≤ X v} ⊆
        {v : E | ‖g‖ / (8 * Real.sqrt (Module.finrank ℝ E)) ≤ |⟪g, v⟫_ℝ|} := by
      intro v hv
      simp only [Set.mem_ofPred_eq, X] at hv ⊢
      have hthr : ‖g‖ / (8 * Real.sqrt (Module.finrank ℝ E)) ≤ (1 / 2 : ℝ) * m := by
        calc
          ‖g‖ / (8 * Real.sqrt (Module.finrank ℝ E))
              ≤ ‖g‖ / (4 * Real.sqrt 2 * Real.sqrt (Module.finrank ℝ E)) := by
            gcongr
            linarith
          _ = (1 / 2 : ℝ) * (‖g‖ / (2 * Real.sqrt 2 * Real.sqrt (Module.finrank ℝ E))) := by ring
          _ ≤ (1 / 2 : ℝ) * m := by gcongr
      exact hthr.trans hv
    have hmeas_mono : (uniformBallMeasure (0 : E) 1).real {v : E | (1 / 2 : ℝ) * m ≤ X v} ≤
        (uniformBallMeasure (0 : E) 1).real
          {v : E | ‖g‖ / (8 * Real.sqrt (Module.finrank ℝ E)) ≤ |⟪g, v⟫_ℝ|} :=
      measureReal_mono hset_sub
    have hX2 : ∫ v, X v ^ 2 ∂uniformBallMeasure (0 : E) 1 =
        ‖g‖ ^ 2 / ((Module.finrank ℝ E : ℝ) + 2) := by
      simp_rw [X, sq_abs, integral_inner_sq_uniformBallMeasure]
    have hlhs : ‖g‖ ^ 2 / (32 * (Module.finrank ℝ E : ℝ)) ≤ (1 - 1 / 2 : ℝ) ^ 2 * m ^ 2 := by
      have hm2 : (‖g‖ / (2 * Real.sqrt 2 * Real.sqrt (Module.finrank ℝ E))) ^ 2 ≤ m ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_low 2
      have hsq_eq : (1 - 1 / 2 : ℝ) ^ 2 *
          (‖g‖ / (2 * Real.sqrt 2 * Real.sqrt (Module.finrank ℝ E))) ^ 2 =
          ‖g‖ ^ 2 / (32 * (Module.finrank ℝ E : ℝ)) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hd_pos.le]
        ring
      calc
        ‖g‖ ^ 2 / (32 * (Module.finrank ℝ E : ℝ))
            = (1 - 1 / 2 : ℝ) ^ 2 *
                (‖g‖ / (2 * Real.sqrt 2 * Real.sqrt (Module.finrank ℝ E))) ^ 2 := hsq_eq.symm
        _ ≤ (1 - 1 / 2 : ℝ) ^ 2 * m ^ 2 := by gcongr
    have hcomb : ‖g‖ ^ 2 / (32 * (Module.finrank ℝ E : ℝ)) ≤
        (‖g‖ ^ 2 / ((Module.finrank ℝ E : ℝ) + 2)) *
          (uniformBallMeasure (0 : E) 1).real
            {v : E | ‖g‖ / (8 * Real.sqrt (Module.finrank ℝ E)) ≤ |⟪g, v⟫_ℝ|} := by
      calc
        ‖g‖ ^ 2 / (32 * (Module.finrank ℝ E : ℝ))
            ≤ (1 - 1 / 2 : ℝ) ^ 2 * m ^ 2 := hlhs
        _ ≤ (∫ v, X v ^ 2 ∂uniformBallMeasure (0 : E) 1) *
              (uniformBallMeasure (0 : E) 1).real {v : E | (1 / 2 : ℝ) * m ≤ X v} := hpz
        _ ≤ (‖g‖ ^ 2 / ((Module.finrank ℝ E : ℝ) + 2)) *
              (uniformBallMeasure (0 : E) 1).real
                {v : E | ‖g‖ / (8 * Real.sqrt (Module.finrank ℝ E)) ≤ |⟪g, v⟫_ℝ|} := by
          rw [hX2]
          exact mul_le_mul_of_nonneg_left hmeas_mono (by positivity)
    have hcoeff : 0 < ‖g‖ ^ 2 / ((Module.finrank ℝ E : ℝ) + 2) := by positivity
    have hratio : (‖g‖ ^ 2 / ((Module.finrank ℝ E : ℝ) + 2)) * (1 / 32 : ℝ) ≤
        ‖g‖ ^ 2 / (32 * (Module.finrank ℝ E : ℝ)) := by
      rw [mul_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hg_pos]
    exact le_of_mul_le_mul_left (hratio.trans hcomb) hcoeff

end PaleyZygmund

section Witnesses

/-- In dimension `d = 1` (`E = ℝ`), the expected absolute linear projection of a uniform point on
the unit sphere equals `|g|`. -/
theorem integral_abs_inner_uniformSphereMeasure_real (g : ℝ) :
    ∫ u : sphere (0 : ℝ) 1, |⟪g, (u : ℝ)⟫_ℝ| ∂uniformSphereMeasure ℝ = |g| := by
  have hpt (u : sphere (0 : ℝ) 1) : |⟪g, (u : ℝ)⟫_ℝ| = |g| := by
    have hu : |(u : ℝ)| = 1 := by
      rw [← Real.norm_eq_abs]
      exact norm_eq_of_mem_sphere u
    simp [RCLike.inner_apply, abs_mul, hu]
  simp_rw [hpt]
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- In dimension `d = 1` (`E = ℝ`), the expected absolute linear projection of a uniform point in
the unit ball equals `|g| / 2`. -/
theorem integral_abs_inner_uniformBallMeasure_real (g : ℝ) :
    ∫ v : ℝ, |⟪g, v⟫_ℝ| ∂uniformBallMeasure (0 : ℝ) 1 = |g| / 2 := by
  rw [integral_abs_inner_uniformBallMeasure_eq, integral_abs_inner_uniformSphereMeasure_real]
  simp [Module.finrank_self]
  ring

/-- In dimension `d = 1` (`E = ℝ`), the second moment of a linear projection under the uniform law
on the unit ball equals `g ^ 2 / 3`. -/
theorem integral_inner_sq_uniformBallMeasure_real (g : ℝ) :
    ∫ v : ℝ, ⟪g, v⟫_ℝ ^ 2 ∂uniformBallMeasure (0 : ℝ) 1 = g ^ 2 / 3 := by
  rw [integral_inner_sq_uniformBallMeasure]
  simp [Module.finrank_self, Real.norm_eq_abs, sq_abs]
  norm_num

/-- In dimension `d = 1` (`E = ℝ`), the unit-ball anti-concentration probability at `g = 1`
satisfies `(1 / 32 : ℝ) ≤ (uniformBallMeasure (0 : ℝ) 1).real {v : ℝ | 1 / 8 ≤ |v|}`. -/
theorem measureReal_abs_inner_uniformBallMeasure_real_one :
    (1 / 32 : ℝ) ≤ (uniformBallMeasure (0 : ℝ) 1).real {v : ℝ | 1 / 8 ≤ |v|} := by
  have h := measureReal_abs_inner_uniformBallMeasure_ge (E := ℝ) 1
  simpa [Module.finrank_self, Real.norm_eq_abs] using h

end Witnesses

end NonsmoothOptimization
