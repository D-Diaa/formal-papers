/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BourgainSpace.PeriodicSobolev
public import PaperLib.Analysis.PDE.BallDirichletModes

import PaperLib.Analysis.Fourier.BandLimited
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Three-Dimensional Radial Ball Dirichlet Eigenmodes and Quartic Correlations

This module develops the spectral theory of radial Dirichlet Laplacian eigenfunctions on an
arbitrary Euclidean three-ball $B_a(0) \subset \mathbb{R}^3$ ($a > 0$) and their quartic
correlation integrals:

1. **Three-dimensional radial ball integration**: exact reduction of radial integrals over open and
   closed Euclidean three-balls to one-dimensional integrals $4\pi \int_0^a r^2 f(r)\,\mathrm{d}r$.
2. **Smooth radial Dirichlet eigenmodes**: globally $C^\infty$ entire radial eigenprofiles
   $e^{\mathrm{ext}}_{a,n}$ built from `Real.ballHarmonicMode`, their exact `Real.sinc` and
   $\sin(n\pi\|x\|/a)/\|x\|$ formulas, pointwise Helmholtz equation
   $\Delta e^{\mathrm{ext}}_{a,n} = -(n\pi/a)^2 e^{\mathrm{ext}}_{a,n}$, boundary vanishing on
   $\partial B_a(0)$, weak $H^1_0(B_a(0))$ realization, global continuity of the ball-truncated
   modes $e_{a,n}$, $L^2(B_a(0))$ orthonormality, and radial $L^2$ completeness.
3. **Quartic radial correlation tensor**: the symmetric four-mode integral
   $\gamma_a(n_0, n_1, n_2, n_3) = \int_{B_a} e_{a,n_0} e_{a,n_1} e_{a,n_2} e_{a,n_3}$, its exact
   one-dimensional sine-quotient formula, the full-line sinc-product integral identity, the
   uniform upper bound $|\gamma_a(n_0, n_1, n_2, n_3)| \le C_a \min(n_0, n_1, n_2, n_3)$, and the
   comparable-frequency diagonal lower bound $c_a n \le \gamma_a(n, n, m, m)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MeasureTheory.integrableOn_ball_three_radial`,
  `MeasureTheory.setIntegral_ball_three_radial`,
  `MeasureTheory.setIntegral_closedBall_three_radial`
* `MeasureTheory.radialBallEigenprofile`, `MeasureTheory.contDiff_radialBallEigenprofile`,
  `MeasureTheory.laplacian_radialBallEigenprofile`,
  `MeasureTheory.radialBallEigenprofile_eq_sinc`,
  `MeasureTheory.radialBallEigenprofile_eq_sin_div_norm`,
  `MeasureTheory.radialBallEigenprofile_sphere_eq_zero`,
  `MeasureTheory.exists_w1p0_radialBallEigenprofile`
* `MeasureTheory.radialBallDirichletMode`, `MeasureTheory.continuous_radialBallDirichletMode`,
  `MeasureTheory.radialBallModeLp`, `MeasureTheory.radialBallModeComplexLp`,
  `MeasureTheory.orthonormal_radialBallModeLp`,
  `MeasureTheory.orthonormal_radialBallModeComplexLp`,
  `MeasureTheory.ae_eq_zero_of_radial_inner_radialBallModeLp_eq_zero`
* `MeasureTheory.integral_mul_sinc_eq`, `MeasureTheory.setIntegral_Ioi_sin_mul_sin_div_sq`,
  `MeasureTheory.radialBallCorrelation`, `MeasureTheory.radialBallCorrelation_eq_integral_Ioo`,
  `MeasureTheory.abs_radialBallCorrelation_le_min`,
  `MeasureTheory.le_radialBallCorrelation_diag`
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Complex Filter InnerProductSpace Metric Module Real Set Topology
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### 1. Three-Dimensional Radial Ball Integration -/

section RadialBallIntegral

private lemma gamma_three_div_two : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

private lemma sphere_two_area :
    2 * Real.pi ^ ((3 : ℝ) / 2) / Real.Gamma ((3 : ℝ) / 2) = 4 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpow : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hpi, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [gamma_three_div_two, hpow]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
  field_simp [hsq]
  ring

private lemma ball_three_ae_eq_closedBall (x₀ : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    (Metric.ball x₀ r : Set (EuclideanSpace ℝ (Fin 3))) =ᵐ[volume] Metric.closedBall x₀ r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simp at this⟩
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr ball_subset_closedBall]; simp,
    by rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume x₀ r⟩

/-- Integrability of a radial function $x \mapsto f(\|x\|)$ on the open three-ball $B_a(0)$ is
equivalent to one-dimensional integrability of $r \mapsto r^2 \cdot f(r)$ on $(0, a)$. -/
theorem integrableOn_ball_three_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : ℝ} :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ f ‖x‖) (Metric.ball 0 a) volume ↔
      IntegrableOn (fun r : ℝ ↦ r ^ 2 • f r) (Ioo 0 a) volume := by
  have h := TauCeti.integrableOn_fun_norm_sub_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (f := f) (c := 0) (r := a)
  simpa [sub_zero, finrank_euclideanSpace_fin] using h

/-- Spherical-coordinate reduction on the open Euclidean three-ball:
$\int_{\|x\| < a} f(\|x\|)\,\mathrm{d}x = 4\pi \int_0^a r^2 f(r)\,\mathrm{d}r$ for $a \ge 0$. -/
theorem setIntegral_ball_three_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {a : ℝ} (ha : 0 ≤ a)
    (hf : IntegrableOn (fun r : ℝ ↦ r ^ 2 • f r) (Ioo 0 a) volume) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) a, f ‖x‖ =
      (4 * Real.pi) • ∫ r in (0 : ℝ)..a, r ^ 2 • f r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simp at this⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have hball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ f ‖x‖)
        (Metric.ball 0 a) volume := integrableOn_ball_three_radial.2 hf
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hball, finrank_euclideanSpace_fin]
    have hsphere : ∀ r ∈ Ioo (0 : ℝ) a,
        r ^ 2 • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          f ‖r • (θ : EuclideanSpace ℝ (Fin 3))‖
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
        (4 * Real.pi) • (r ^ 2 • f r) := by
      intro r hr
      have hnorm : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖r • (θ : EuclideanSpace ℝ (Fin 3))‖ = r := fun θ ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.1.le]
      rw [integral_congr_ae (ae_of_all _ fun θ ↦ congrArg f (hnorm θ)),
        MeasureTheory.integral_const, measureReal_def, TauCeti.toSphere_volume_apply_univ,
        finrank_euclideanSpace_fin]
      have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h3, sphere_two_area, ENNReal.toReal_ofReal (by positivity), smul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioo hsphere, integral_smul,
      intervalIntegral.integral_of_le ha_pos.le, integral_Ioc_eq_integral_Ioo]

/-- Spherical-coordinate reduction on the closed Euclidean three-ball:
$\int_{\|x\| \le a} f(\|x\|)\,\mathrm{d}x = 4\pi \int_0^a r^2 f(r)\,\mathrm{d}r$ for $a \ge 0$. -/
theorem setIntegral_closedBall_three_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {a : ℝ} (ha : 0 ≤ a)
    (hf : IntegrableOn (fun r : ℝ ↦ r ^ 2 • f r) (Ioo 0 a) volume) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) a, f ‖x‖ =
      (4 * Real.pi) • ∫ r in (0 : ℝ)..a, r ^ 2 • f r := by
  rw [← setIntegral_congr_set (ball_three_ae_eq_closedBall 0 a),
    setIntegral_ball_three_radial ha hf]

end RadialBallIntegral

/-! ### 2. Smooth Radial Dirichlet Eigenmodes on $B_a(0) \subset \mathbb{R}^3$ -/

section Eigenmodes

/-- Globally smooth radial Dirichlet eigenprofile on $\mathbb{R}^3$ at positive scale
$a_+ = \mathrm{posScale}(a)$ and mode index $n \in \mathbb{N}$:
$e^{\mathrm{ext}}_{a,n}(x) = \frac{n\pi}{2 a_+ \sqrt{2 a_+}}\,u_{0, n\pi / a_+, 1}(x)$. -/
def radialBallEigenprofile (a : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((n : ℝ) * Real.pi / (2 * posScale a * Real.sqrt (2 * posScale a))) *
    Real.ballHarmonicMode 0 ((n : ℝ) * Real.pi / posScale a) (1 : MvPolynomial (Fin 3) ℝ) x

/-- Unfolding formula for `MeasureTheory.radialBallEigenprofile`. -/
theorem radialBallEigenprofile_def (a : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    radialBallEigenprofile a n x =
      ((n : ℝ) * Real.pi / (2 * posScale a * Real.sqrt (2 * posScale a))) *
        Real.ballHarmonicMode 0 ((n : ℝ) * Real.pi / posScale a)
          (1 : MvPolynomial (Fin 3) ℝ) x := rfl

/-- Mode $n = 0$ vanishes identically. -/
@[simp, grind =]
theorem radialBallEigenprofile_zero_mode (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    radialBallEigenprofile a 0 x = 0 := by
  simp [radialBallEigenprofile_def]

/-- Global $C^\infty$ smoothness of `MeasureTheory.radialBallEigenprofile` on $\mathbb{R}^3$. -/
@[fun_prop]
theorem contDiff_radialBallEigenprofile (a : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (radialBallEigenprofile a n) :=
  contDiff_const.mul (Real.contDiff_ballHarmonicMode 0 _ _)

private lemma one_mem_harmonicSubmodule_three :
    (1 : MvPolynomial (Fin 3) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ 0 := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff]
  exact ⟨MvPolynomial.isHomogeneous_one _ _, by simp [MvPolynomial.laplacian_apply]⟩

/-- Pointwise Helmholtz eigenvalue identity on $\mathbb{R}^3$: for $a > 0$,
$\Delta e^{\mathrm{ext}}_{a,n}(x) = -(n\pi / a)^2 e^{\mathrm{ext}}_{a,n}(x)$. -/
theorem laplacian_radialBallEigenprofile {a : ℝ} (ha : 0 < a) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian (radialBallEigenprofile a n) x =
      -(((n : ℝ) * Real.pi / a) ^ 2) * radialBallEigenprofile a n x := by
  set c : ℝ := (n : ℝ) * Real.pi / (2 * posScale a * Real.sqrt (2 * posScale a))
  set s : ℝ := (n : ℝ) * Real.pi / posScale a
  have hfun : radialBallEigenprofile a n =
      Real.ballHarmonicMode 0 s (c • (1 : MvPolynomial (Fin 3) ℝ)) :=
    funext fun y ↦ (Real.ballHarmonicMode_smul 0 s c 1 y).symm
  rw [hfun,
    Laplacian.laplacian_ballHarmonicMode s (Submodule.smul_mem _ c one_mem_harmonicSubmodule_three)
      x]
  dsimp only [s]
  rw [posScale_of_pos ha]

/-- Value of `MeasureTheory.radialBallEigenprofile` at the origin $x = 0$. -/
@[simp, grind =]
theorem radialBallEigenprofile_origin (a : ℝ) (n : ℕ) :
    radialBallEigenprofile a n 0 =
      (n : ℝ) * Real.pi / (posScale a * Real.sqrt (2 * Real.pi * posScale a)) := by
  have hr : 0 < posScale a := posScale_pos a
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [radialBallEigenprofile_def, Real.ballHarmonicMode_def, norm_zero, zero_pow two_ne_zero,
    mul_zero, map_one, mul_one]
  have h12 : ((0 : ℕ) : ℝ) + (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 := by norm_num
  rw [h12, Real.besselJOrderReduced_zero, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring,
    gamma_three_div_two, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
  have hsa : Real.sqrt (posScale a) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
  field_simp [hr.ne', hsp, hsa, hs2]

/-- Exact `Real.sinc` representation valid for **every** $x \in \mathbb{R}^3$ (including $x = 0$)
and every $n \in \mathbb{N}$:
$e^{\mathrm{ext}}_{a,n}(x) = \frac{n\pi}{a_+ \sqrt{2\pi a_+}}\,
\mathrm{sinc}\!\left(\frac{n\pi \|x\|}{a_+}\right)$. -/
theorem radialBallEigenprofile_eq_sinc (a : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    radialBallEigenprofile a n x =
      ((n : ℝ) * Real.pi / (posScale a * Real.sqrt (2 * Real.pi * posScale a))) *
        Real.sinc ((n : ℝ) * Real.pi * ‖x‖ / posScale a) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hr : 0 < posScale a := posScale_pos a
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  set s : ℝ := (n : ℝ) * Real.pi / posScale a
  have hs : 0 < s := div_pos (mul_pos hn_pos hpi) hr
  have hsph := Real.ballHarmonicMode_fin_three_spherical hs one_mem_harmonicSubmodule_three hx
  rw [Nat.cast_zero, zero_add, map_one, mul_one, Real.besselJ_one_half (mul_pos hs hnx)] at hsph
  rw [radialBallEigenprofile_def, hsph, Real.rpow_neg (half_pos hs).le, Real.rpow_neg hnx.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have harg : (n : ℝ) * Real.pi * ‖x‖ / posScale a = s * ‖x‖ := by dsimp only [s]; ring
  rw [harg, Real.sinc_of_ne_zero (mul_pos hs hnx).ne']
  have hsq : ((n : ℝ) * Real.pi / (2 * posScale a * Real.sqrt (2 * posScale a))) *
      ((Real.sqrt (s / 2))⁻¹ * (Real.sqrt ‖x‖)⁻¹ * Real.sqrt (2 / (Real.pi * (s * ‖x‖)))) =
      1 / (Real.sqrt (2 * Real.pi * posScale a) * ‖x‖) := by
    have hlhs : 0 ≤ ((n : ℝ) * Real.pi / (2 * posScale a * Real.sqrt (2 * posScale a))) *
        ((Real.sqrt (s / 2))⁻¹ * (Real.sqrt ‖x‖)⁻¹ * Real.sqrt (2 / (Real.pi * (s * ‖x‖)))) := by
      positivity
    have hrhs : 0 ≤ 1 / (Real.sqrt (2 * Real.pi * posScale a) * ‖x‖) := by positivity
    rw [← sq_eq_sq₀ hlhs hrhs]
    simp only [mul_pow, div_pow, inv_pow]
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * posScale a), Real.sq_sqrt (half_pos hs).le,
      Real.sq_sqrt hnx.le, Real.sq_sqrt (by positivity : 0 ≤ 2 / (Real.pi * (s * ‖x‖))),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * posScale a)]
    dsimp only [s]
    field_simp [hr.ne', hpi.ne', hn_pos.ne', hnx.ne']
  calc ((n : ℝ) * Real.pi / (2 * posScale a * Real.sqrt (2 * posScale a))) *
        ((Real.sqrt (s / 2))⁻¹ * (Real.sqrt ‖x‖)⁻¹ *
          (Real.sqrt (2 / (Real.pi * (s * ‖x‖))) * Real.sin (s * ‖x‖)))
      = (((n : ℝ) * Real.pi / (2 * posScale a * Real.sqrt (2 * posScale a))) *
          ((Real.sqrt (s / 2))⁻¹ * (Real.sqrt ‖x‖)⁻¹ *
            Real.sqrt (2 / (Real.pi * (s * ‖x‖))))) * Real.sin (s * ‖x‖) := by ring
    _ = (1 / (Real.sqrt (2 * Real.pi * posScale a) * ‖x‖)) * Real.sin (s * ‖x‖) := by rw [hsq]
    _ = ((n : ℝ) * Real.pi / (posScale a * Real.sqrt (2 * Real.pi * posScale a))) *
          (Real.sin (s * ‖x‖) / (s * ‖x‖)) := by
        dsimp only [s]
        field_simp [hr.ne', hpi.ne', hn_pos.ne', hnx.ne']

/-- Away from the origin ($x \neq 0$) and for $a > 0$,
$e^{\mathrm{ext}}_{a,n}(x) = \frac{1}{\sqrt{2\pi a}} \frac{\sin(n\pi \|x\| / a)}{\|x\|}$. -/
theorem radialBallEigenprofile_eq_sin_div_norm {a : ℝ} (ha : 0 < a) (n : ℕ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    radialBallEigenprofile a n x =
      (1 / Real.sqrt (2 * Real.pi * a)) *
        (Real.sin ((n : ℝ) * Real.pi * ‖x‖ / a) / ‖x‖) := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [radialBallEigenprofile_eq_sinc, posScale_of_pos ha,
    Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hn' hpi) hnx) ha.ne')]
  field_simp [ha.ne', hpi, hn', hnx]

/-- Specialization at radius $a = \pi$ away from the origin:
$e^{\mathrm{ext}}_{\pi, n}(x) = \frac{1}{\sqrt{2}\pi} \frac{\sin(n \|x\|)}{\|x\|}$. -/
theorem radialBallEigenprofile_pi_eq_sin_div_norm (n : ℕ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    radialBallEigenprofile Real.pi n x =
      (1 / (Real.sqrt 2 * Real.pi)) * (Real.sin ((n : ℝ) * ‖x‖) / ‖x‖) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [radialBallEigenprofile_eq_sin_div_norm hpi n hx,
    show (n : ℝ) * Real.pi * ‖x‖ / Real.pi = (n : ℝ) * ‖x‖ by field_simp [hpi.ne'],
    show 2 * Real.pi * Real.pi = 2 * Real.pi ^ 2 by ring,
    Real.sqrt_mul zero_le_two, Real.sqrt_sq hpi.le]

/-- Boundary vanishing on the sphere $\|x\| = a_+$:
$e^{\mathrm{ext}}_{a,n}(x) = 0$ whenever $\|x\| = \mathrm{posScale}(a)$. -/
theorem radialBallEigenprofile_sphere_eq_zero (a : ℝ) (n : ℕ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = posScale a) :
    radialBallEigenprofile a n x = 0 := by
  have hr : 0 < posScale a := posScale_pos a
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have harg : (n : ℝ) * Real.pi * ‖x‖ / posScale a = (n : ℝ) * Real.pi := by
    rw [hx]; field_simp [hr.ne']
  have hne : (n : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hn) Real.pi_pos.ne'
  rw [radialBallEigenprofile_eq_sinc, harg, Real.sinc_of_ne_zero hne, Real.sin_nat_mul_pi,
    zero_div, mul_zero]

/-- Weak $H^1_0(B_a(0))$ Dirichlet eigenfunction realization of `radialBallEigenprofile a n`
for $a > 0$ and $n \ge 1$, with Dirichlet eigenvalue $(n\pi / a)^2$. -/
theorem exists_w1p0_radialBallEigenprofile {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ u : TauCeti.W1p0 volume (Real.openBallOpens 3 a) 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume (Real.openBallOpens 3 a) 2)
          =ᵐ[volume.restrict (Real.openBallOpens 3 a : Set (EuclideanSpace ℝ (Fin 3)))]
        radialBallEigenprofile a n ∧
      ∀ v : TauCeti.W1p0 volume (Real.openBallOpens 3 a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u : TauCeti.W1p volume (Real.openBallOpens 3 a) 2)
            (v : TauCeti.W1p volume (Real.openBallOpens 3 a) 2) =
          ((n : ℝ) * Real.pi / a) ^ 2 *
            ⟪TauCeti.W1p.value (u : TauCeti.W1p volume (Real.openBallOpens 3 a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (Real.openBallOpens 3 a) 2)⟫_ℝ := by
  have hbnd : Bornology.IsBounded (Real.openBallOpens 3 a : Set (EuclideanSpace ℝ (Fin 3))) :=
    Metric.isBounded_ball
  refine TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq (mu := volume)
    hbnd ((contDiff_radialBallEigenprofile a n).of_le (by norm_num)).contDiffOn
    (contDiff_radialBallEigenprofile a n).continuous.continuousOn (fun x hx ↦ ?_)
    (fun x _ ↦ laplacian_radialBallEigenprofile ha n x)
  have hnorm : ‖x‖ = posScale a := by
    rw [posScale_of_pos ha]
    simpa [mem_sphere_zero_iff_norm] using Metric.frontier_ball_subset_sphere hx
  exact radialBallEigenprofile_sphere_eq_zero a n hnorm

/-- Ball-supported radial Dirichlet eigenmode on $\mathbb{R}^3$:
$e_{a,n}(x) = \mathbf{1}_{\|x\| \le a_+}\,e^{\mathrm{ext}}_{a,n}(x)$. -/
def radialBallDirichletMode (a : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ‖x‖ ≤ posScale a then radialBallEigenprofile a n x else 0

/-- Unfolding formula for `MeasureTheory.radialBallDirichletMode`. -/
theorem radialBallDirichletMode_def (a : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    radialBallDirichletMode a n x =
      if ‖x‖ ≤ posScale a then radialBallEigenprofile a n x else 0 := rfl

/-- Inside the closed ball $\|x\| \le \mathrm{posScale}(a)$, `radialBallDirichletMode` agrees with
`radialBallEigenprofile`. -/
@[simp, grind =]
theorem radialBallDirichletMode_of_norm_le {a : ℝ} {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ ≤ posScale a) :
    radialBallDirichletMode a n x = radialBallEigenprofile a n x := by
  simp [radialBallDirichletMode_def, hx]

/-- Outside the closed ball $\|x\| > \mathrm{posScale}(a)$, `radialBallDirichletMode` vanishes. -/
@[simp, grind =]
theorem radialBallDirichletMode_of_lt_norm {a : ℝ} {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : posScale a < ‖x‖) :
    radialBallDirichletMode a n x = 0 := by
  simp [radialBallDirichletMode_def, not_le.2 hx]

/-- Mode $n = 0$ vanishes identically. -/
@[simp, grind =]
theorem radialBallDirichletMode_zero_mode (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    radialBallDirichletMode a 0 x = 0 := by
  simp [radialBallDirichletMode_def]

/-- Because `radialBallEigenprofile a n` vanishes on $\|x\| = a_+$, the ball-truncated mode
`radialBallDirichletMode a n` is globally continuous on all of $\mathbb{R}^3$. -/
@[fun_prop]
theorem continuous_radialBallDirichletMode (a : ℝ) (n : ℕ) :
    Continuous (radialBallDirichletMode a n) := by
  refine Continuous.if_le (contDiff_radialBallEigenprofile a n).continuous continuous_const
    continuous_norm continuous_const fun x hx ↦ ?_
  exact radialBallEigenprofile_sphere_eq_zero a n hx

/-- Uniform pointwise bound $|e_{a,n}(x)| \le \frac{n\pi}{a_+ \sqrt{2\pi a_+}}$ on
$\mathbb{R}^3$. -/
theorem abs_radialBallDirichletMode_le (a : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    |radialBallDirichletMode a n x| ≤
      (n : ℝ) * Real.pi / (posScale a * Real.sqrt (2 * Real.pi * posScale a)) := by
  have hr : 0 < posScale a := posScale_pos a
  have hconst : 0 ≤ (n : ℝ) * Real.pi / (posScale a * Real.sqrt (2 * Real.pi * posScale a)) := by
    positivity
  by_cases hx : ‖x‖ ≤ posScale a
  · rw [radialBallDirichletMode_of_norm_le hx, radialBallEigenprofile_eq_sinc, abs_mul,
      abs_of_nonneg hconst]
    exact mul_le_of_le_one_right hconst (Real.abs_sinc_le_one _)
  · rw [radialBallDirichletMode_of_lt_norm (lt_of_not_ge hx), abs_zero]
    exact hconst

end Eigenmodes

/-! ### 3. $L^2(B_a)$ Orthonormality and Radial Completeness -/

section Orthonormality

/-- Square-integrability of `radialBallDirichletMode a n` on the closed three-ball
`closedBall 0 (posScale a)`. -/
theorem memLp_radialBallDirichletMode (a : ℝ) (n : ℕ) :
    MemLp (radialBallDirichletMode a n) 2
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a))) := by
  have hlt : (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (Metric.closedBall 0 (posScale a)) < ⊤ :=
    Metric.isBounded_closedBall.measure_lt_top
  have : IsFiniteMeasure
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a))) :=
    ⟨by simpa using hlt⟩
  refine MemLp.of_bound (continuous_radialBallDirichletMode a n).aestronglyMeasurable
    ((n : ℝ) * Real.pi / (posScale a * Real.sqrt (2 * Real.pi * posScale a)))
    (Eventually.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_radialBallDirichletMode_le a n x

/-- Square-integrability of the complexified radial Dirichlet mode on `closedBall 0 (posScale a)`.
-/
theorem memLp_complex_radialBallDirichletMode (a : ℝ) (n : ℕ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (radialBallDirichletMode a n x : ℂ)) 2
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a))) :=
  Complex.ofRealCLM.comp_memLp' (memLp_radialBallDirichletMode a n)

/-- The $(k + 1)$-th real radial Dirichlet eigenmode in $L^2(B_{a_+}(0); \mathbb{R})$. -/
def radialBallModeLp (a : ℝ) (k : ℕ) :
    Lp ℝ 2 (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a))) :=
  (memLp_radialBallDirichletMode a (k + 1)).toLp (radialBallDirichletMode a (k + 1))

/-- Almost-everywhere representative of `radialBallModeLp`. -/
theorem coeFn_radialBallModeLp (a : ℝ) (k : ℕ) :
    ⇑(radialBallModeLp a k)
      =ᵐ[volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a))]
      radialBallDirichletMode a (k + 1) :=
  (memLp_radialBallDirichletMode a (k + 1)).coeFn_toLp

/-- The $(k + 1)$-th complex radial Dirichlet eigenmode in $L^2(B_{a_+}(0); \mathbb{C})$. -/
def radialBallModeComplexLp (a : ℝ) (k : ℕ) :
    Lp ℂ 2 (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a))) :=
  (memLp_complex_radialBallDirichletMode a (k + 1)).toLp
    (fun x ↦ (radialBallDirichletMode a (k + 1) x : ℂ))

/-- Almost-everywhere representative of `radialBallModeComplexLp`. -/
theorem coeFn_radialBallModeComplexLp (a : ℝ) (k : ℕ) :
    ⇑(radialBallModeComplexLp a k)
      =ᵐ[volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a))]
      fun x ↦ (radialBallDirichletMode a (k + 1) x : ℂ) :=
  (memLp_complex_radialBallDirichletMode a (k + 1)).coeFn_toLp

/-- Exact $L^2(B_{a_+}(0))$ inner product of `radialBallDirichletMode`:
$\int_{\|x\| \le a_+} e_{a, m+1}(x)\,e_{a, n+1}(x)\,\mathrm{d}x = \delta_{m, n}$. -/
theorem setIntegral_radialBallDirichletMode_mul (a : ℝ) (m n : ℕ) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a),
      radialBallDirichletMode a (m + 1) x * radialBallDirichletMode a (n + 1) x =
      if m = n then 1 else 0 := by
  have hr : 0 < posScale a := posScale_pos a
  have hpi : 0 < Real.pi := Real.pi_pos
  let f : ℝ → ℝ := fun r ↦
    (((m + 1 : ℕ) : ℝ) * Real.pi / (posScale a * Real.sqrt (2 * Real.pi * posScale a)) *
      Real.sinc (((m + 1 : ℕ) : ℝ) * Real.pi * r / posScale a)) *
    (((n + 1 : ℕ) : ℝ) * Real.pi / (posScale a * Real.sqrt (2 * Real.pi * posScale a)) *
      Real.sinc (((n + 1 : ℕ) : ℝ) * Real.pi * r / posScale a))
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_int : IntegrableOn (fun r : ℝ ↦ r ^ 2 • f r) (Ioo 0 (posScale a)) volume :=
    ((continuous_pow 2).smul hf_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hcongr : EqOn
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        radialBallDirichletMode a (m + 1) x * radialBallDirichletMode a (n + 1) x)
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ f ‖x‖)
      (Metric.closedBall 0 (posScale a)) := by
    intro x hx
    have hnx : ‖x‖ ≤ posScale a := by simpa [mem_closedBall, dist_zero_right] using hx
    simp only [f, radialBallDirichletMode_of_norm_le hnx, radialBallEigenprofile_eq_sinc]
  rw [setIntegral_congr_fun measurableSet_closedBall hcongr,
    setIntegral_closedBall_three_radial hr.le hf_int, smul_eq_mul]
  have hrad : ∀ r ∈ uIoc 0 (posScale a), r ^ 2 • f r =
      (1 / (2 * Real.pi * posScale a)) *
        (Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * r / posScale a) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * r / posScale a)) := by
    rw [uIoc_of_le hr.le]
    intro r hr_mem
    have hr0 : 0 < r := hr_mem.1
    have hsingle (k : ℕ) :
        ((k + 1 : ℕ) : ℝ) * Real.pi / (posScale a * Real.sqrt (2 * Real.pi * posScale a)) *
          Real.sinc (((k + 1 : ℕ) : ℝ) * Real.pi * r / posScale a) =
        Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * r / posScale a) /
          (Real.sqrt (2 * Real.pi * posScale a) * r) := by
      have hne : ((k + 1 : ℕ) : ℝ) * Real.pi * r / posScale a ≠ 0 := by positivity
      rw [Real.sinc_of_ne_zero hne]
      have hs_ne : Real.sqrt (2 * Real.pi * posScale a) ≠ 0 :=
        (Real.sqrt_pos.2 (by positivity)).ne'
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
      field_simp [hr.ne', hpi.ne', hr0.ne', hs_ne, hk_ne]
    dsimp only [f]
    rw [smul_eq_mul, hsingle m, hsingle n]
    have hden : (Real.sqrt (2 * Real.pi * posScale a) * r) *
        (Real.sqrt (2 * Real.pi * posScale a) * r) = (2 * Real.pi * posScale a) * r ^ 2 := by
      calc (Real.sqrt (2 * Real.pi * posScale a) * r) *
            (Real.sqrt (2 * Real.pi * posScale a) * r)
          = Real.sqrt (2 * Real.pi * posScale a) ^ 2 * r ^ 2 := by ring
        _ = (2 * Real.pi * posScale a) * r ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    rw [div_mul_div_comm, hden]
    field_simp [hr.ne', hpi.ne', hr0.ne']
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ hrad),
    intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun θ ↦ Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)
  have hcomp : (fun r : ℝ ↦
      Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * r / posScale a) *
        Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * r / posScale a)) =
      fun r : ℝ ↦ g ((Real.pi / posScale a) * r) := by
    ext r; dsimp only [g]; congr 2 <;> ring
  rw [hcomp, intervalIntegral.integral_comp_mul_left (f := g)
      (div_ne_zero hpi.ne' hr.ne'), mul_zero,
    show Real.pi / posScale a * posScale a = Real.pi by field_simp [hr.ne'], smul_eq_mul,
    show ∫ θ in (0 : ℝ)..Real.pi, g θ = if m = n then Real.pi / 2 else 0 by
      simpa [g, Nat.cast_succ] using TauCeti.integral_sin_succ_mul_sin_succ m n]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]; field_simp [hr.ne', hpi.ne']; ring
  · simp [hmn]

/-- The real radial Dirichlet eigenmodes $\{e_{a, k+1}\}_{k \in \mathbb{N}}$ form an orthonormal
system in $L^2(B_{a_+}(0); \mathbb{R})$. -/
theorem orthonormal_radialBallModeLp (a : ℝ) :
    Orthonormal ℝ (radialBallModeLp a) := by
  classical
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hcongr : ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a),
      inner ℝ (radialBallModeLp a m x) (radialBallModeLp a n x) =
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a),
        radialBallDirichletMode a (m + 1) x * radialBallDirichletMode a (n + 1) x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_radialBallModeLp a m, coeFn_radialBallModeLp a n] with x hm hn
    rw [hm, hn, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcongr, setIntegral_radialBallDirichletMode_mul]

/-- The complex radial Dirichlet eigenmodes $\{e_{a, k+1}\}_{k \in \mathbb{N}}$ form an orthonormal
system in $L^2(B_{a_+}(0); \mathbb{C})$. -/
theorem orthonormal_radialBallModeComplexLp (a : ℝ) :
    Orthonormal ℂ (radialBallModeComplexLp a) := by
  classical
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hcongr : ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a),
      inner ℂ (radialBallModeComplexLp a m x) (radialBallModeComplexLp a n x) =
      ((∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a),
        radialBallDirichletMode a (m + 1) x * radialBallDirichletMode a (n + 1) x : ℝ) : ℂ) := by
    rw [show ((∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a),
          radialBallDirichletMode a (m + 1) x * radialBallDirichletMode a (n + 1) x : ℝ) : ℂ) =
        RCLike.ofReal (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a),
          radialBallDirichletMode a (m + 1) x * radialBallDirichletMode a (n + 1) x) from rfl,
      ← integral_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_radialBallModeComplexLp a m, coeFn_radialBallModeComplexLp a n]
      with x hm hn
    rw [hm, hn, RCLike.inner_apply, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, mul_comm]
    rfl
  rw [hcongr, setIntegral_radialBallDirichletMode_mul]
  split_ifs <;> simp

/-- Radial $L^2$ completeness: if a radial profile $g \colon \mathbb{R} \to \mathbb{R}$ defines a
square-integrable radial function $x \mapsto g(\|x\|)$ on $B_a(0)$ ($a > 0$) that is orthogonal to
every radial Dirichlet eigenmode $e_{a, k+1}$ ($k \in \mathbb{N}$), then $x \mapsto g(\|x\|)$
vanishes almost everywhere on $B_a(0)$. -/
theorem ae_eq_zero_of_radial_inner_radialBallModeLp_eq_zero {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hg_lp : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x‖) 2
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) a)))
    (horth : ∀ k : ℕ,
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) a,
        g ‖x‖ * radialBallDirichletMode a (k + 1) x = 0) :
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x‖)
      =ᵐ[volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) a)] 0 := by
  have hsq_cb : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ (g ‖x‖) ^ 2)
      (Metric.closedBall 0 a) volume := hg_lp.integrable_sq
  have hsq_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ (g ‖x‖) ^ 2)
      (Metric.ball 0 a) volume := hsq_cb.mono_set Metric.ball_subset_closedBall
  have hsq_1d : IntegrableOn (fun r : ℝ ↦ r ^ 2 • (g r) ^ 2) (Ioo 0 a) volume :=
    integrableOn_ball_three_radial.1 hsq_ball
  have hrg_lp : MemLp (fun r : ℝ ↦ r * g r) 2 (volume.restrict (Ioc 0 a)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine (memLp_two_iff_integrable_sq
      ((measurable_id.mul hg_meas).aestronglyMeasurable)).2 ?_
    simpa [IntegrableOn, mul_pow, smul_eq_mul] using hsq_1d
  have hsin0 : ∀ k : ℕ, 0 < k →
      ∫ r in (0 : ℝ)..a, (r * g r) * Real.sin ((k : ℝ) * Real.pi * (r - 0) / (a - 0)) = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hprod_cb : IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x‖ * radialBallDirichletMode a (m + 1) x)
        (Metric.closedBall 0 a) volume := by
      have hm := memLp_radialBallDirichletMode a (m + 1)
      rw [posScale_of_pos ha] at hm
      exact hg_lp.integrable_mul hm
    let h1d : ℝ → ℝ := fun r ↦ g r *
      (((m + 1 : ℕ) * Real.pi / (a * Real.sqrt (2 * Real.pi * a))) *
        Real.sinc (((m + 1 : ℕ) : ℝ) * Real.pi * r / a))
    have hprod_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ h1d ‖x‖)
        (Metric.ball 0 a) volume := by
      refine (hprod_cb.mono_set Metric.ball_subset_closedBall).congr_fun (fun x hx ↦ ?_)
        measurableSet_ball
      have hnx : ‖x‖ ≤ posScale a := by
        rw [posScale_of_pos ha]
        exact (mem_ball_zero_iff.1 hx).le
      simp only [h1d, radialBallDirichletMode_of_norm_le hnx, radialBallEigenprofile_eq_sinc,
        posScale_of_pos ha]
    have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ 2 • h1d r) (Ioo 0 a) volume :=
      integrableOn_ball_three_radial.1 hprod_ball
    have h0 := horth m
    have hcongr_cb : EqOn
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x‖ * radialBallDirichletMode a (m + 1) x)
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ h1d ‖x‖) (Metric.closedBall 0 a) := by
      intro x hx
      have hnx : ‖x‖ ≤ posScale a := by
        rw [posScale_of_pos ha]; simpa [mem_closedBall, dist_zero_right] using hx
      simp only [h1d, radialBallDirichletMode_of_norm_le hnx, radialBallEigenprofile_eq_sinc,
        posScale_of_pos ha]
    rw [setIntegral_congr_fun measurableSet_closedBall hcongr_cb,
      setIntegral_closedBall_three_radial ha.le hrad_int, smul_eq_mul] at h0
    have hrewrite : ∀ r ∈ uIoc 0 a, r ^ 2 • h1d r =
        (1 / Real.sqrt (2 * Real.pi * a)) *
          ((r * g r) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * (r - 0) / (a - 0))) := by
      rw [uIoc_of_le ha.le]
      intro r hr
      have hr0 : 0 < r := hr.1
      have hne : ((m + 1 : ℕ) : ℝ) * Real.pi * r / a ≠ 0 := by positivity
      dsimp only [h1d]
      rw [smul_eq_mul, sub_zero, sub_zero, Real.sinc_of_ne_zero hne]
      have hs_ne : Real.sqrt (2 * Real.pi * a) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
      field_simp [ha.ne', Real.pi_pos.ne', hr0.ne', hs_ne, hm_ne]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hrewrite),
      intervalIntegral.integral_const_mul, ← mul_assoc] at h0
    have hc_ne : (4 * Real.pi) * (1 / Real.sqrt (2 * Real.pi * a)) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h0).resolve_left hc_ne
  have hae1d :=
    TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hrg_lp.integrable one_le_two) hsin0
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae1d
  have hzero_int : ∫ r in (0 : ℝ)..a, r ^ 2 • (g r) ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_imp_of_ae_restrict hae1d] with r hr hr_mem
    have hrg0 : r * g r = 0 := hr hr_mem
    calc r ^ 2 • (g r) ^ 2 = (r * g r) ^ 2 := by rw [smul_eq_mul]; ring
      _ = 0 := by rw [hrg0]; ring
  have hball_sq0 : ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) a, (g ‖x‖) ^ 2 = 0 := by
    rw [setIntegral_closedBall_three_radial ha.le hsq_1d, hzero_int, smul_zero]
  have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_cb).1 hball_sq0
  filter_upwards [hae_sq] with x hx
  exact sq_eq_zero_iff.1 hx

end Orthonormality

/-! ### 4. Sinc-Product Integral and Quartic Radial Correlation Tensor -/

section Correlation

private lemma two_mul_sin_mul_sin (x y : ℝ) :
    2 * Real.sin x * Real.sin y = Real.cos (x - y) - Real.cos (x + y) := by
  rw [Real.cos_sub, Real.cos_add]; ring

private lemma two_mul_sin_mul_cos (x y : ℝ) :
    2 * Real.sin x * Real.cos y = Real.sin (x + y) + Real.sin (x - y) := by
  rw [Real.sin_add, Real.sin_sub]; ring

private lemma scaled_sinc_sq_integrable (c : ℝ) :
    Integrable (fun r : ℝ ↦ c ^ 2 * Real.sinc (c * r) ^ 2) volume := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have h := (memLp_two_sinc.integrable_sq).comp_mul_left' hc
    simpa [Real.norm_eq_abs, sq_abs] using h.const_mul (c ^ 2)

private lemma integral_scaled_sinc_sq (c : ℝ) :
    ∫ r : ℝ, c ^ 2 * Real.sinc (c * r) ^ 2 = |c| * Real.pi := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [integral_const_mul, Measure.integral_comp_mul_left (fun u ↦ Real.sinc u ^ 2) c,
      integral_sinc_sq, smul_eq_mul, abs_inv]
    have hpos : 0 < |c| := abs_pos.2 hc
    have hsq : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
    rw [hsq]
    field_simp [hpos.ne']

private lemma mul_sinc_eq_sub_sinc_sq (A B r : ℝ) :
    (A * Real.sinc (A * r)) * (B * Real.sinc (B * r)) =
      ((A + B) / 2) ^ 2 * Real.sinc (((A + B) / 2) * r) ^ 2 -
        ((A - B) / 2) ^ 2 * Real.sinc (((A - B) / 2) * r) ^ 2 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp; ring
  have hterm (c : ℝ) : c ^ 2 * Real.sinc (c * r) ^ 2 = Real.sin (c * r) ^ 2 / r ^ 2 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hc hr)]
      field_simp [hc, hr]
  have hsingle (c : ℝ) : c * Real.sinc (c * r) = Real.sin (c * r) / r := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hc hr)]
      field_simp [hc, hr]
  rw [hsingle A, hsingle B, hterm ((A + B) / 2), hterm ((A - B) / 2)]
  have htrig : Real.sin (((A + B) / 2) * r) ^ 2 - Real.sin (((A - B) / 2) * r) ^ 2 =
      Real.sin (A * r) * Real.sin (B * r) := by
    have h1 := Real.cos_two_mul (((A + B) / 2) * r)
    have h2 := Real.cos_two_mul (((A - B) / 2) * r)
    have hs1 := Real.sin_sq (((A + B) / 2) * r)
    have hs2 := Real.sin_sq (((A - B) / 2) * r)
    have hc1 : 2 * (((A + B) / 2) * r) = A * r + B * r := by ring
    have hc2 : 2 * (((A - B) / 2) * r) = A * r - B * r := by ring
    rw [hc1] at h1
    rw [hc2] at h2
    have hprod := two_mul_sin_mul_sin (A * r) (B * r)
    linarith [Real.cos_sq' (((A + B) / 2) * r), Real.cos_sq' (((A - B) / 2) * r)]
  rw [← sub_div, htrig, div_mul_div_comm, sq]

/-- Exact full-line sinc-product integral: for all $A, B \in \mathbb{R}$,
$\int_{\mathbb{R}} (A\,\mathrm{sinc}(A r))(B\,\mathrm{sinc}(B r))\,\mathrm{d}r =
\frac{\pi}{2}(|A + B| - |A - B|)$. -/
theorem integral_mul_sinc_eq (A B : ℝ) :
    ∫ r : ℝ, (A * Real.sinc (A * r)) * (B * Real.sinc (B * r)) =
      (Real.pi / 2) * (|A + B| - |A - B|) := by
  have hfun : (fun r : ℝ ↦ (A * Real.sinc (A * r)) * (B * Real.sinc (B * r))) =
      fun r : ℝ ↦ ((A + B) / 2) ^ 2 * Real.sinc (((A + B) / 2) * r) ^ 2 -
        ((A - B) / 2) ^ 2 * Real.sinc (((A - B) / 2) * r) ^ 2 :=
    funext (mul_sinc_eq_sub_sinc_sq A B)
  rw [hfun, integral_sub (scaled_sinc_sq_integrable _) (scaled_sinc_sq_integrable _),
    integral_scaled_sinc_sq, integral_scaled_sinc_sq, abs_div, abs_div,
    show |(2 : ℝ)| = 2 by norm_num]
  ring

private lemma integrable_mul_sinc (A B : ℝ) :
    Integrable (fun r : ℝ ↦ (A * Real.sinc (A * r)) * (B * Real.sinc (B * r))) volume := by
  have hfun : (fun r : ℝ ↦ (A * Real.sinc (A * r)) * (B * Real.sinc (B * r))) =
      fun r : ℝ ↦ ((A + B) / 2) ^ 2 * Real.sinc (((A + B) / 2) * r) ^ 2 -
        ((A - B) / 2) ^ 2 * Real.sinc (((A - B) / 2) * r) ^ 2 :=
    funext (mul_sinc_eq_sub_sinc_sq A B)
  rw [hfun]
  exact (scaled_sinc_sq_integrable _).sub (scaled_sinc_sq_integrable _)

/-- Exact half-line sine-quotient integral: for all $A, B \in \mathbb{R}$,
$\int_0^\infty \frac{\sin(A r)\sin(B r)}{r^2}\,\mathrm{d}r =
\frac{\pi}{4}(|A + B| - |A - B|)$. -/
theorem setIntegral_Ioi_sin_mul_sin_div_sq (A B : ℝ) :
    ∫ r in Ioi (0 : ℝ), Real.sin (A * r) * Real.sin (B * r) / r ^ 2 =
      (Real.pi / 4) * (|A + B| - |A - B|) := by
  let g : ℝ → ℝ := fun r ↦ (A * Real.sinc (A * r)) * (B * Real.sinc (B * r))
  have hcongr : EqOn (fun r : ℝ ↦ Real.sin (A * r) * Real.sin (B * r) / r ^ 2) g (Ioi 0) := by
    intro r hr
    have hr0 : r ≠ 0 := hr.ne'
    dsimp only [g]
    have hsingle (c : ℝ) : c * Real.sinc (c * r) = Real.sin (c * r) / r := by
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hc hr0)]; field_simp [hc, hr0]
    rw [hsingle A, hsingle B, div_mul_div_comm, sq]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have heven : ∀ r : ℝ, g (-r) = g r := by
    intro r; dsimp only [g]; simp [mul_neg, Real.sinc_neg]
  have hfull : ∫ r : ℝ, g r = 2 * ∫ r in Ioi (0 : ℝ), g r := by
    have hcomp := integral_comp_abs (f := g)
    have habs : (fun x : ℝ ↦ g |x|) = g := funext fun x ↦ by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx, heven]
    simpa [habs] using hcomp
  have hg := integral_mul_sinc_eq A B
  dsimp only [g] at hfull
  linarith

/-- Quartic radial correlation coefficient on $B_{a_+}(0) \subset \mathbb{R}^3$:
$\gamma_a(n_0, n_1, n_2, n_3) = \int_{\|x\| \le a_+} \prod_{j=0}^3 e_{a, n_j}(x)\,\mathrm{d}x$. -/
def radialBallCorrelation (a : ℝ) (n₀ n₁ n₂ n₃ : ℕ) : ℝ :=
  ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a),
    radialBallDirichletMode a n₀ x * radialBallDirichletMode a n₁ x *
      radialBallDirichletMode a n₂ x * radialBallDirichletMode a n₃ x

/-- Unfolding formula for `MeasureTheory.radialBallCorrelation`. -/
theorem radialBallCorrelation_def (a : ℝ) (n₀ n₁ n₂ n₃ : ℕ) :
    radialBallCorrelation a n₀ n₁ n₂ n₃ =
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (posScale a),
        radialBallDirichletMode a n₀ x * radialBallDirichletMode a n₁ x *
          radialBallDirichletMode a n₂ x * radialBallDirichletMode a n₃ x := rfl

/-- Vanishing of `radialBallCorrelation` whenever the first index is $0$. -/
@[simp, grind =]
theorem radialBallCorrelation_zero_first (a : ℝ) (n₁ n₂ n₃ : ℕ) :
    radialBallCorrelation a 0 n₁ n₂ n₃ = 0 := by
  simp [radialBallCorrelation_def]

/-- Symmetry of `radialBallCorrelation` in the first two indices. -/
theorem radialBallCorrelation_swap01 (a : ℝ) (n₀ n₁ n₂ n₃ : ℕ) :
    radialBallCorrelation a n₁ n₀ n₂ n₃ = radialBallCorrelation a n₀ n₁ n₂ n₃ := by
  simp only [radialBallCorrelation_def]
  congr 1; ext x; ring

/-- Symmetry of `radialBallCorrelation` in the middle two indices. -/
theorem radialBallCorrelation_swap12 (a : ℝ) (n₀ n₁ n₂ n₃ : ℕ) :
    radialBallCorrelation a n₀ n₂ n₁ n₃ = radialBallCorrelation a n₀ n₁ n₂ n₃ := by
  simp only [radialBallCorrelation_def]
  congr 1; ext x; ring

/-- Symmetry of `radialBallCorrelation` in the last two indices. -/
theorem radialBallCorrelation_swap23 (a : ℝ) (n₀ n₁ n₂ n₃ : ℕ) :
    radialBallCorrelation a n₀ n₁ n₃ n₂ = radialBallCorrelation a n₀ n₁ n₂ n₃ := by
  simp only [radialBallCorrelation_def]
  congr 1; ext x; ring

/-- Nonnegativity of diagonal correlations $\gamma_a(n, n, m, m) \ge 0$. -/
theorem radialBallCorrelation_diag_nonneg (a : ℝ) (n m : ℕ) :
    0 ≤ radialBallCorrelation a n n m m := by
  rw [radialBallCorrelation_def]
  refine setIntegral_nonneg measurableSet_closedBall fun x _ ↦ ?_
  have h : radialBallDirichletMode a n x * radialBallDirichletMode a n x *
      radialBallDirichletMode a m x * radialBallDirichletMode a m x =
      (radialBallDirichletMode a n x * radialBallDirichletMode a m x) ^ 2 := by ring
  rw [h]
  exact sq_nonneg _

/-- Exact one-dimensional sine-quotient integral formula for `radialBallCorrelation`:
$\gamma_a(n_0, n_1, n_2, n_3) = \frac{1}{a_+^3} \int_0^\pi
\frac{\sin(n_0 u)\sin(n_1 u)\sin(n_2 u)\sin(n_3 u)}{u^2}\,\mathrm{d}u$. -/
theorem radialBallCorrelation_eq_integral_Ioo (a : ℝ) (n₀ n₁ n₂ n₃ : ℕ) :
    radialBallCorrelation a n₀ n₁ n₂ n₃ =
      (posScale a) ^ (-3 : ℤ) *
        ∫ u in Ioo (0 : ℝ) Real.pi,
          Real.sin ((n₀ : ℝ) * u) * Real.sin ((n₁ : ℝ) * u) *
            Real.sin ((n₂ : ℝ) * u) * Real.sin ((n₃ : ℝ) * u) / u ^ 2 := by
  have hr : 0 < posScale a := posScale_pos a
  have hpi : 0 < Real.pi := Real.pi_pos
  let f : ℝ → ℝ := fun r ↦
    ((n₀ : ℝ) * Real.pi / (posScale a * Real.sqrt (2 * Real.pi * posScale a)) *
      Real.sinc ((n₀ : ℝ) * Real.pi * r / posScale a)) *
    ((n₁ : ℝ) * Real.pi / (posScale a * Real.sqrt (2 * Real.pi * posScale a)) *
      Real.sinc ((n₁ : ℝ) * Real.pi * r / posScale a)) *
    ((n₂ : ℝ) * Real.pi / (posScale a * Real.sqrt (2 * Real.pi * posScale a)) *
      Real.sinc ((n₂ : ℝ) * Real.pi * r / posScale a)) *
    ((n₃ : ℝ) * Real.pi / (posScale a * Real.sqrt (2 * Real.pi * posScale a)) *
      Real.sinc ((n₃ : ℝ) * Real.pi * r / posScale a))
  have hf_int : IntegrableOn (fun r : ℝ ↦ r ^ 2 • f r) (Ioo 0 (posScale a)) volume :=
    ((continuous_pow 2).smul (by dsimp only [f]; fun_prop)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hcb : EqOn
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        radialBallDirichletMode a n₀ x * radialBallDirichletMode a n₁ x *
          radialBallDirichletMode a n₂ x * radialBallDirichletMode a n₃ x)
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ f ‖x‖) (Metric.closedBall 0 (posScale a)) := by
    intro x hx
    have hnx : ‖x‖ ≤ posScale a := by simpa [mem_closedBall, dist_zero_right] using hx
    simp only [f, radialBallDirichletMode_of_norm_le hnx, radialBallEigenprofile_eq_sinc]
  rw [radialBallCorrelation_def, setIntegral_congr_fun measurableSet_closedBall hcb,
    setIntegral_closedBall_three_radial hr.le hf_int, smul_eq_mul]
  let g : ℝ → ℝ := fun u ↦ ((n₀ : ℝ) * Real.sinc ((n₀ : ℝ) * u)) *
    ((n₁ : ℝ) * Real.sinc ((n₁ : ℝ) * u)) * Real.sin ((n₂ : ℝ) * u) * Real.sin ((n₃ : ℝ) * u)
  have h1d : ∀ r ∈ uIoc 0 (posScale a), r ^ 2 • f r =
      (1 / (4 * (posScale a) ^ 4)) * g ((Real.pi / posScale a) * r) := by
    rw [uIoc_of_le hr.le]
    intro r hr_mem
    have hr0 : 0 < r := hr_mem.1
    set sqA : ℝ := Real.sqrt (2 * Real.pi * posScale a)
    have hsqA_pos : 0 < sqA := Real.sqrt_pos.2 (by positivity)
    have hsqA2 : sqA ^ 2 = 2 * Real.pi * posScale a := Real.sq_sqrt (by positivity)
    have hsqA4 : sqA ^ 4 = 4 * Real.pi ^ 2 * (posScale a) ^ 2 := by
      calc sqA ^ 4 = (sqA ^ 2) ^ 2 := by ring
        _ = (2 * Real.pi * posScale a) ^ 2 := by rw [hsqA2]
        _ = 4 * Real.pi ^ 2 * (posScale a) ^ 2 := by ring
    have hsinc_sin (k : ℕ) :
        (k : ℝ) * Real.pi / (posScale a * sqA) *
          Real.sinc ((k : ℝ) * Real.pi * r / posScale a) =
        Real.sin ((k : ℝ) * ((Real.pi / posScale a) * r)) / (sqA * r) := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have hne : (k : ℝ) * Real.pi * r / posScale a ≠ 0 := by
          have : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
          positivity
        rw [Real.sinc_of_ne_zero hne,
          show (k : ℝ) * Real.pi * r / posScale a = (k : ℝ) * ((Real.pi / posScale a) * r) by ring]
        field_simp [hr.ne', hpi.ne', hr0.ne', hsqA_pos.ne', Nat.cast_ne_zero.2 hk]
    change r ^ 2 * (((n₀ : ℝ) * Real.pi / (posScale a * sqA) *
        Real.sinc ((n₀ : ℝ) * Real.pi * r / posScale a)) *
      ((n₁ : ℝ) * Real.pi / (posScale a * sqA) *
        Real.sinc ((n₁ : ℝ) * Real.pi * r / posScale a)) *
      ((n₂ : ℝ) * Real.pi / (posScale a * sqA) *
        Real.sinc ((n₂ : ℝ) * Real.pi * r / posScale a)) *
      ((n₃ : ℝ) * Real.pi / (posScale a * sqA) *
        Real.sinc ((n₃ : ℝ) * Real.pi * r / posScale a))) =
      (1 / (4 * (posScale a) ^ 4)) * g ((Real.pi / posScale a) * r)
    rw [hsinc_sin n₂, hsinc_sin n₃]
    dsimp only [g]
    rw [show (n₀ : ℝ) * Real.pi * r / posScale a = (n₀ : ℝ) * ((Real.pi / posScale a) * r) by ring,
      show (n₁ : ℝ) * Real.pi * r / posScale a = (n₁ : ℝ) * ((Real.pi / posScale a) * r) by ring]
    set u : ℝ := (Real.pi / posScale a) * r
    set s0 : ℝ := Real.sinc ((n₀ : ℝ) * u)
    set s1 : ℝ := Real.sinc ((n₁ : ℝ) * u)
    set sn2 : ℝ := Real.sin ((n₂ : ℝ) * u)
    set sn3 : ℝ := Real.sin ((n₃ : ℝ) * u)
    field_simp [hr.ne', hpi.ne', hr0.ne', hsqA_pos.ne']
    linear_combination (n₀ : ℝ) * s0 * (n₁ : ℝ) * s1 * sn2 * sn3 * (-hsqA4)
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ h1d),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := g) (div_ne_zero hpi.ne' hr.ne'),
    mul_zero, show Real.pi / posScale a * posScale a = Real.pi by field_simp [hr.ne'],
    smul_eq_mul, intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo]
  have hg_congr : EqOn g
      (fun u : ℝ ↦ Real.sin ((n₀ : ℝ) * u) * Real.sin ((n₁ : ℝ) * u) *
        Real.sin ((n₂ : ℝ) * u) * Real.sin ((n₃ : ℝ) * u) / u ^ 2) (Ioo 0 Real.pi) := by
    intro u hu
    have hu0 : u ≠ 0 := hu.1.ne'
    have hsingle (k : ℕ) : (k : ℝ) * Real.sinc ((k : ℝ) * u) = Real.sin ((k : ℝ) * u) / u := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hk) hu0)]
        field_simp [Nat.cast_ne_zero.2 hk, hu0]
    dsimp only [g]
    rw [hsingle n₀, hsingle n₁]
    field_simp [hu0]
  rw [setIntegral_congr_fun measurableSet_Ioo hg_congr, zpow_neg, zpow_ofNat]
  set I : ℝ := ∫ u in Ioo (0 : ℝ) Real.pi,
    Real.sin ((n₀ : ℝ) * u) * Real.sin ((n₁ : ℝ) * u) *
      Real.sin ((n₂ : ℝ) * u) * Real.sin ((n₃ : ℝ) * u) / u ^ 2
  field_simp [hr.ne', hpi.ne']

private lemma abs_phi_lipschitz (A B C : ℝ) :
    |(|A + B + C| - |A + B - C|) - (|A - B + C| - |A - B - C|)| ≤ 4 * |B| := by
  have h1 : |(|A + B + C| - |A - B + C|)| ≤ |(A + B + C) - (A - B + C)| :=
    abs_abs_sub_abs_le_abs_sub _ _
  have h2 : |(|A - B - C| - |A + B - C|)| ≤ |(A - B - C) - (A + B - C)| :=
    abs_abs_sub_abs_le_abs_sub _ _
  have hrew : (|A + B + C| - |A + B - C|) - (|A - B + C| - |A - B - C|) =
      (|A + B + C| - |A - B + C|) + (|A - B - C| - |A + B - C|) := by ring
  rw [hrew]
  refine (abs_add_le _ _).trans ?_
  have he1 : (A + B + C) - (A - B + C) = 2 * B := by ring
  have he2 : (A - B - C) - (A + B - C) = -(2 * B) := by ring
  rw [he1, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h1
  rw [he2, abs_neg, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h2
  linarith

private lemma abs_radialBallCorrelation_le_first (a : ℝ) (n₀ n₁ n₂ n₃ : ℕ) :
    |radialBallCorrelation a n₀ n₁ n₂ n₃| ≤
      ((Real.pi / 2 + Real.pi⁻¹) / (posScale a) ^ 3) * (n₀ : ℝ) := by
  have hr : 0 < posScale a := posScale_pos a
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases eq_or_ne n₀ 0 with rfl | hn₀
  · simp
  have hn₀_one : (1 : ℝ) ≤ n₀ := by exact_mod_cast Nat.pos_of_ne_zero hn₀
  rw [radialBallCorrelation_eq_integral_Ioo, zpow_neg, zpow_ofNat, abs_mul,
    abs_of_pos (inv_pos.2 (pow_pos hr 3))]
  let h : ℝ → ℝ := fun u ↦ ((n₀ : ℝ) * Real.sinc ((n₀ : ℝ) * u)) *
    ((n₁ : ℝ) * Real.sinc ((n₁ : ℝ) * u)) * Real.sin ((n₂ : ℝ) * u) * Real.sin ((n₃ : ℝ) * u)
  have hh_eq : EqOn
      (fun u : ℝ ↦ Real.sin ((n₀ : ℝ) * u) * Real.sin ((n₁ : ℝ) * u) *
        Real.sin ((n₂ : ℝ) * u) * Real.sin ((n₃ : ℝ) * u) / u ^ 2) h (Ioi 0) := by
    intro u hu
    have hu0 : u ≠ 0 := hu.ne'
    have hsingle (k : ℕ) : (k : ℝ) * Real.sinc ((k : ℝ) * u) = Real.sin ((k : ℝ) * u) / u := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hk) hu0)]
        field_simp [Nat.cast_ne_zero.2 hk, hu0]
    dsimp only [h]
    rw [hsingle n₀, hsingle n₁]
    field_simp [hu0]
  let m₁ : ℝ := (n₂ : ℝ) - (n₃ : ℝ)
  let m₂ : ℝ := (n₂ : ℝ) + (n₃ : ℝ)
  let p1 : ℝ → ℝ := fun u ↦ ((m₁ + (n₀ : ℝ)) * Real.sinc ((m₁ + (n₀ : ℝ)) * u)) *
    ((n₁ : ℝ) * Real.sinc ((n₁ : ℝ) * u))
  let p2 : ℝ → ℝ := fun u ↦ ((m₁ - (n₀ : ℝ)) * Real.sinc ((m₁ - (n₀ : ℝ)) * u)) *
    ((n₁ : ℝ) * Real.sinc ((n₁ : ℝ) * u))
  let p3 : ℝ → ℝ := fun u ↦ ((m₂ + (n₀ : ℝ)) * Real.sinc ((m₂ + (n₀ : ℝ)) * u)) *
    ((n₁ : ℝ) * Real.sinc ((n₁ : ℝ) * u))
  let p4 : ℝ → ℝ := fun u ↦ ((m₂ - (n₀ : ℝ)) * Real.sinc ((m₂ - (n₀ : ℝ)) * u)) *
    ((n₁ : ℝ) * Real.sinc ((n₁ : ℝ) * u))
  have hh_decomp : ∀ u : ℝ, h u = (1 / 4 : ℝ) * ((p1 u - p2 u) - (p3 u - p4 u)) := by
    intro u
    rcases eq_or_ne u 0 with rfl | hu0
    · dsimp only [h, p1, p2, p3, p4, m₁, m₂]; simp; ring
    · have hsingle (c : ℝ) : c * Real.sinc (c * u) = Real.sin (c * u) / u := by
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · rw [Real.sinc_of_ne_zero (mul_ne_zero hc hu0)]; field_simp [hc, hu0]
      dsimp only [h, p1, p2, p3, p4]
      rw [hsingle (n₀ : ℝ), hsingle (n₁ : ℝ), hsingle (m₁ + (n₀ : ℝ)), hsingle (m₁ - (n₀ : ℝ)),
        hsingle (m₂ + (n₀ : ℝ)), hsingle (m₂ - (n₀ : ℝ))]
      have htrig : Real.sin ((n₀ : ℝ) * u) * Real.sin ((n₂ : ℝ) * u) * Real.sin ((n₃ : ℝ) * u) =
          (1 / 4 : ℝ) * ((Real.sin ((m₁ + (n₀ : ℝ)) * u) - Real.sin ((m₁ - (n₀ : ℝ)) * u)) -
            (Real.sin ((m₂ + (n₀ : ℝ)) * u) - Real.sin ((m₂ - (n₀ : ℝ)) * u))) := by
        have hs1 := two_mul_sin_mul_sin ((n₂ : ℝ) * u) ((n₃ : ℝ) * u)
        have hc1 := two_mul_sin_mul_cos ((n₀ : ℝ) * u) (m₁ * u)
        have hc2 := two_mul_sin_mul_cos ((n₀ : ℝ) * u) (m₂ * u)
        rw [show (n₂ : ℝ) * u - (n₃ : ℝ) * u = m₁ * u by dsimp [m₁]; ring,
          show (n₂ : ℝ) * u + (n₃ : ℝ) * u = m₂ * u by dsimp [m₂]; ring] at hs1
        rw [show (n₀ : ℝ) * u + m₁ * u = (m₁ + (n₀ : ℝ)) * u by ring,
          show (n₀ : ℝ) * u - m₁ * u = -((m₁ - (n₀ : ℝ)) * u) by ring, Real.sin_neg] at hc1
        rw [show (n₀ : ℝ) * u + m₂ * u = (m₂ + (n₀ : ℝ)) * u by ring,
          show (n₀ : ℝ) * u - m₂ * u = -((m₂ - (n₀ : ℝ)) * u) by ring, Real.sin_neg] at hc2
        linear_combination (1 / 2 : ℝ) * Real.sin ((n₀ : ℝ) * u) * hs1 +
          (1 / 4 : ℝ) * hc1 - (1 / 4 : ℝ) * hc2
      calc (Real.sin ((n₀ : ℝ) * u) / u) * (Real.sin ((n₁ : ℝ) * u) / u) *
              Real.sin ((n₂ : ℝ) * u) * Real.sin ((n₃ : ℝ) * u)
          = (Real.sin ((n₀ : ℝ) * u) * Real.sin ((n₂ : ℝ) * u) * Real.sin ((n₃ : ℝ) * u)) *
              (Real.sin ((n₁ : ℝ) * u) / u ^ 2) := by ring
        _ = ((1 / 4 : ℝ) * ((Real.sin ((m₁ + (n₀ : ℝ)) * u) - Real.sin ((m₁ - (n₀ : ℝ)) * u)) -
              (Real.sin ((m₂ + (n₀ : ℝ)) * u) - Real.sin ((m₂ - (n₀ : ℝ)) * u)))) *
              (Real.sin ((n₁ : ℝ) * u) / u ^ 2) := by rw [htrig]
        _ = (1 / 4 : ℝ) *
              ((Real.sin ((m₁ + (n₀ : ℝ)) * u) / u * (Real.sin ((n₁ : ℝ) * u) / u) -
                Real.sin ((m₁ - (n₀ : ℝ)) * u) / u * (Real.sin ((n₁ : ℝ) * u) / u)) -
               (Real.sin ((m₂ + (n₀ : ℝ)) * u) / u * (Real.sin ((n₁ : ℝ) * u) / u) -
                Real.sin ((m₂ - (n₀ : ℝ)) * u) / u * (Real.sin ((n₁ : ℝ) * u) / u))) := by ring
  have hp1 : Integrable p1 volume := integrable_mul_sinc _ _
  have hp2 : Integrable p2 volume := integrable_mul_sinc _ _
  have hp3 : Integrable p3 volume := integrable_mul_sinc _ _
  have hp4 : Integrable p4 volume := integrable_mul_sinc _ _
  have hh_int : Integrable h volume := by
    rw [funext hh_decomp]
    exact ((hp1.sub hp2).sub (hp3.sub hp4)).const_mul (1 / 4)
  have hh_even : ∀ u : ℝ, h (-u) = h u := by
    intro u; dsimp only [h]; simp [mul_neg, Real.sinc_neg]
  have hh_Ioi : |∫ u in Ioi (0 : ℝ), h u| ≤ (Real.pi / 2) * (n₀ : ℝ) := by
    have hfull : ∫ u : ℝ, h u = 2 * ∫ u in Ioi (0 : ℝ), h u := by
      have hcomp := integral_comp_abs (f := h)
      have habs : (fun x : ℝ ↦ h |x|) = h := funext fun x ↦ by
        rcases le_or_gt 0 x with hx | hx
        · rw [abs_of_nonneg hx]
        · rw [abs_of_neg hx, hh_even]
      simpa [habs] using hcomp
    have hval : ∫ u : ℝ, h u = (Real.pi / 8) *
        (((|m₁ + (n₀ : ℝ) + (n₁ : ℝ)| - |m₁ + (n₀ : ℝ) - (n₁ : ℝ)|) -
          (|m₁ - (n₀ : ℝ) + (n₁ : ℝ)| - |m₁ - (n₀ : ℝ) - (n₁ : ℝ)|)) -
         ((|m₂ + (n₀ : ℝ) + (n₁ : ℝ)| - |m₂ + (n₀ : ℝ) - (n₁ : ℝ)|) -
          (|m₂ - (n₀ : ℝ) + (n₁ : ℝ)| - |m₂ - (n₀ : ℝ) - (n₁ : ℝ)|))) := by
      have hi12 : ∫ u : ℝ, (p1 u - p2 u) = (∫ u : ℝ, p1 u) - ∫ u : ℝ, p2 u :=
        integral_sub hp1 hp2
      have hi34 : ∫ u : ℝ, (p3 u - p4 u) = (∫ u : ℝ, p3 u) - ∫ u : ℝ, p4 u :=
        integral_sub hp3 hp4
      have hi_all : ∫ u : ℝ, ((p1 u - p2 u) - (p3 u - p4 u)) =
          (∫ u : ℝ, (p1 u - p2 u)) - ∫ u : ℝ, (p3 u - p4 u) :=
        integral_sub (hp1.sub hp2) (hp3.sub hp4)
      rw [funext hh_decomp, integral_const_mul, hi_all, hi12, hi34]
      dsimp only [p1, p2, p3, p4]
      rw [integral_mul_sinc_eq, integral_mul_sinc_eq, integral_mul_sinc_eq, integral_mul_sinc_eq]
      ring
    have hb1 := abs_phi_lipschitz m₁ (n₀ : ℝ) (n₁ : ℝ)
    have hb2 := abs_phi_lipschitz m₂ (n₀ : ℝ) (n₁ : ℝ)
    have habs_n0 : |(n₀ : ℝ)| = (n₀ : ℝ) := abs_of_nonneg (Nat.cast_nonneg n₀)
    rw [habs_n0] at hb1 hb2
    have habs_full : |∫ u : ℝ, h u| ≤ Real.pi * (n₀ : ℝ) := by
      rw [hval, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 8)]
      have htri := abs_sub
        ((|m₁ + (n₀ : ℝ) + (n₁ : ℝ)| - |m₁ + (n₀ : ℝ) - (n₁ : ℝ)|) -
          (|m₁ - (n₀ : ℝ) + (n₁ : ℝ)| - |m₁ - (n₀ : ℝ) - (n₁ : ℝ)|))
        ((|m₂ + (n₀ : ℝ) + (n₁ : ℝ)| - |m₂ + (n₀ : ℝ) - (n₁ : ℝ)|) -
          (|m₂ - (n₀ : ℝ) + (n₁ : ℝ)| - |m₂ - (n₀ : ℝ) - (n₁ : ℝ)|))
      nlinarith
    have h2 : |2 * ∫ u in Ioi (0 : ℝ), h u| = 2 * |∫ u in Ioi (0 : ℝ), h u| := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    linarith [hfull ▸ habs_full, h2]
  have hsplit : ∫ u in Ioi (0 : ℝ), h u =
      (∫ u in Ioo (0 : ℝ) Real.pi, h u) + ∫ u in Ioi Real.pi, h u := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hh_int.integrableOn
        hh_int.integrableOn, Ioc_union_Ioi_eq_Ioi hpi.le]
  have htail_dom : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioi Real.pi) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hpi
  have htail : |∫ u in Ioi Real.pi, h u| ≤ Real.pi⁻¹ := by
    have hbound : ∀ u ∈ Ioi Real.pi, ‖h u‖ ≤ u ^ (-2 : ℝ) := by
      intro u hu
      have hu_pos : 0 < u := hpi.trans hu
      rw [← hh_eq (hpi.trans hu), Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg u),
        Real.rpow_neg hu_pos.le, Real.rpow_two, inv_eq_one_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg u)
      rw [abs_mul, abs_mul, abs_mul]
      have hs0 := Real.abs_sin_le_one ((n₀ : ℝ) * u)
      have hs1 := Real.abs_sin_le_one ((n₁ : ℝ) * u)
      have hs2 := Real.abs_sin_le_one ((n₂ : ℝ) * u)
      have hs3 := Real.abs_sin_le_one ((n₃ : ℝ) * u)
      calc |Real.sin ((n₀ : ℝ) * u)| * |Real.sin ((n₁ : ℝ) * u)| *
              |Real.sin ((n₂ : ℝ) * u)| * |Real.sin ((n₃ : ℝ) * u)|
          ≤ 1 * 1 * 1 * 1 := by gcongr
        _ = 1 := by ring
    have hint_norm := norm_integral_le_of_norm_le htail_dom
      (ae_restrict_of_forall_mem measurableSet_Ioi hbound)
    have hval_tail : ∫ u in Ioi Real.pi, u ^ (-2 : ℝ) = Real.pi⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) hpi]
      have : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
      ring
    rw [Real.norm_eq_abs, hval_tail] at hint_norm
    exact hint_norm
  have hIoo_eq : ∫ u in Ioo (0 : ℝ) Real.pi,
      Real.sin ((n₀ : ℝ) * u) * Real.sin ((n₁ : ℝ) * u) *
        Real.sin ((n₂ : ℝ) * u) * Real.sin ((n₃ : ℝ) * u) / u ^ 2 =
      ∫ u in Ioo (0 : ℝ) Real.pi, h u :=
    setIntegral_congr_fun measurableSet_Ioo (hh_eq.mono Ioo_subset_Ioi_self)
  rw [hIoo_eq]
  have hIoo_bound : |∫ u in Ioo (0 : ℝ) Real.pi, h u| ≤
      (Real.pi / 2 + Real.pi⁻¹) * (n₀ : ℝ) := by
    have hsub : ∫ u in Ioo (0 : ℝ) Real.pi, h u =
        (∫ u in Ioi (0 : ℝ), h u) - ∫ u in Ioi Real.pi, h u := by linarith [hsplit]
    have htri := abs_sub (∫ u in Ioi (0 : ℝ), h u) (∫ u in Ioi Real.pi, h u)
    have hpi_le : Real.pi⁻¹ ≤ Real.pi⁻¹ * (n₀ : ℝ) :=
      le_mul_of_one_le_right (inv_nonneg.2 hpi.le) hn₀_one
    linarith [hsub ▸ htri]
  calc ((posScale a) ^ 3)⁻¹ * |∫ u in Ioo (0 : ℝ) Real.pi, h u|
      ≤ ((posScale a) ^ 3)⁻¹ * ((Real.pi / 2 + Real.pi⁻¹) * (n₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hIoo_bound (by positivity)
    _ = ((Real.pi / 2 + Real.pi⁻¹) / (posScale a) ^ 3) * (n₀ : ℝ) := by ring

/-- **Uniform quartic correlation bound** on $B_{a_+}(0) \subset \mathbb{R}^3$: for all
$n_0, n_1, n_2, n_3 \in \mathbb{N}$,
$|\gamma_a(n_0, n_1, n_2, n_3)| \le \frac{\pi / 2 + \pi^{-1}}{a_+^3}
\min(n_0, n_1, n_2, n_3)$. -/
theorem abs_radialBallCorrelation_le_min (a : ℝ) (n₀ n₁ n₂ n₃ : ℕ) :
    |radialBallCorrelation a n₀ n₁ n₂ n₃| ≤
      ((Real.pi / 2 + Real.pi⁻¹) / (posScale a) ^ 3) *
        (min (min n₀ n₁) (min n₂ n₃) : ℕ) := by
  set m := min (min n₀ n₁) (min n₂ n₃)
  have hm : m = n₀ ∨ m = n₁ ∨ m = n₂ ∨ m = n₃ := by omega
  rcases hm with h | h | h | h
  · rw [h]; exact abs_radialBallCorrelation_le_first a n₀ n₁ n₂ n₃
  · rw [h, ← radialBallCorrelation_swap01]
    exact abs_radialBallCorrelation_le_first a n₁ n₀ n₂ n₃
  · rw [h, ← radialBallCorrelation_swap12, ← radialBallCorrelation_swap01]
    exact abs_radialBallCorrelation_le_first a n₂ n₀ n₁ n₃
  · rw [h, ← radialBallCorrelation_swap23, ← radialBallCorrelation_swap12,
      ← radialBallCorrelation_swap01]
    exact abs_radialBallCorrelation_le_first a n₃ n₀ n₁ n₂

/-- **Comparable-frequency diagonal lower bound** on $B_{a_+}(0) \subset \mathbb{R}^3$: whenever
$n / 2 \le m$, $\frac{\pi^2 - 4}{8 \pi a_+^3}\,n \le \gamma_a(n, n, m, m)$. -/
theorem le_radialBallCorrelation_diag (a : ℝ) {n m : ℕ} (hnm : (n : ℝ) / 2 ≤ (m : ℝ)) :
    ((Real.pi ^ 2 - 4) / (8 * Real.pi * (posScale a) ^ 3)) * (n : ℝ) ≤
      radialBallCorrelation a n n m m := by
  have hr : 0 < posScale a := posScale_pos a
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hm_pos : 0 < m := by
    by_contra hm0
    push Not at hm0
    have hm_zero : m = 0 := Nat.le_zero.1 hm0
    subst hm_zero
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    linarith
  let h : ℝ → ℝ := fun u ↦ ((n : ℝ) * Real.sinc ((n : ℝ) * u)) ^ 2 * Real.sin ((m : ℝ) * u) ^ 2
  let q1 : ℝ → ℝ := fun u ↦ ((n : ℝ) * Real.sinc ((n : ℝ) * u)) *
    ((n : ℝ) * Real.sinc ((n : ℝ) * u))
  let q2 : ℝ → ℝ := fun u ↦ ((n : ℝ) * Real.sinc ((n : ℝ) * u)) *
    (((n : ℝ) + 2 * (m : ℝ)) * Real.sinc (((n : ℝ) + 2 * (m : ℝ)) * u))
  let q3 : ℝ → ℝ := fun u ↦ ((n : ℝ) * Real.sinc ((n : ℝ) * u)) *
    (((n : ℝ) - 2 * (m : ℝ)) * Real.sinc (((n : ℝ) - 2 * (m : ℝ)) * u))
  have hh_decomp : ∀ u : ℝ, h u = (1 / 2 : ℝ) * q1 u - (1 / 4 : ℝ) * (q2 u + q3 u) := by
    intro u
    rcases eq_or_ne u 0 with rfl | hu0
    · dsimp only [h, q1, q2, q3]; simp; ring
    · have hsingle (c : ℝ) : c * Real.sinc (c * u) = Real.sin (c * u) / u := by
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · rw [Real.sinc_of_ne_zero (mul_ne_zero hc hu0)]; field_simp [hc, hu0]
      dsimp only [h, q1, q2, q3]
      rw [hsingle (n : ℝ), hsingle ((n : ℝ) + 2 * (m : ℝ)), hsingle ((n : ℝ) - 2 * (m : ℝ))]
      have htrig : Real.sin ((n : ℝ) * u) * Real.sin ((m : ℝ) * u) ^ 2 =
          (1 / 2 : ℝ) * Real.sin ((n : ℝ) * u) -
            (1 / 4 : ℝ) * (Real.sin (((n : ℝ) + 2 * (m : ℝ)) * u) +
              Real.sin (((n : ℝ) - 2 * (m : ℝ)) * u)) := by
        have hcos2 : 2 * Real.sin ((m : ℝ) * u) ^ 2 = 1 - Real.cos (2 * ((m : ℝ) * u)) := by
          have hc := Real.cos_two_mul ((m : ℝ) * u)
          have hs := Real.sin_sq ((m : ℝ) * u)
          linarith [Real.cos_sq' ((m : ℝ) * u)]
        have hsc := two_mul_sin_mul_cos ((n : ℝ) * u) (2 * ((m : ℝ) * u))
        rw [show (n : ℝ) * u + 2 * ((m : ℝ) * u) = ((n : ℝ) + 2 * (m : ℝ)) * u by ring,
          show (n : ℝ) * u - 2 * ((m : ℝ) * u) = ((n : ℝ) - 2 * (m : ℝ)) * u by ring] at hsc
        linear_combination (1 / 2 : ℝ) * Real.sin ((n : ℝ) * u) * hcos2 - (1 / 4 : ℝ) * hsc
      calc (Real.sin ((n : ℝ) * u) / u) ^ 2 * Real.sin ((m : ℝ) * u) ^ 2
          = (Real.sin ((n : ℝ) * u) / u ^ 2) *
              (Real.sin ((n : ℝ) * u) * Real.sin ((m : ℝ) * u) ^ 2) := by ring
        _ = (Real.sin ((n : ℝ) * u) / u ^ 2) *
              ((1 / 2 : ℝ) * Real.sin ((n : ℝ) * u) -
                (1 / 4 : ℝ) * (Real.sin (((n : ℝ) + 2 * (m : ℝ)) * u) +
                  Real.sin (((n : ℝ) - 2 * (m : ℝ)) * u))) := by rw [htrig]
        _ = (1 / 2 : ℝ) * (Real.sin ((n : ℝ) * u) / u * (Real.sin ((n : ℝ) * u) / u)) -
              (1 / 4 : ℝ) * (Real.sin ((n : ℝ) * u) / u *
                (Real.sin (((n : ℝ) + 2 * (m : ℝ)) * u) / u) +
              Real.sin ((n : ℝ) * u) / u *
                (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * u) / u)) := by ring
  have hq1 : Integrable q1 volume := integrable_mul_sinc _ _
  have hq2 : Integrable q2 volume := integrable_mul_sinc _ _
  have hq3 : Integrable q3 volume := integrable_mul_sinc _ _
  have hh_int : Integrable h volume := by
    rw [funext hh_decomp]
    exact (hq1.const_mul (1 / 2)).sub ((hq2.add hq3).const_mul (1 / 4))
  have hh_even : ∀ u : ℝ, h (-u) = h u := by
    intro u; dsimp only [h]; simp [mul_neg, Real.sinc_neg, Real.sin_neg]
  have hh_full : ∫ u : ℝ, h u = (Real.pi / 2) * min (n : ℝ) (m : ℝ) := by
    have hi_sub : ∫ u : ℝ, ((1 / 2 : ℝ) * q1 u - (1 / 4 : ℝ) * (q2 u + q3 u)) =
        (∫ u : ℝ, (1 / 2 : ℝ) * q1 u) - ∫ u : ℝ, (1 / 4 : ℝ) * (q2 u + q3 u) :=
      integral_sub (hq1.const_mul (1 / 2)) ((hq2.add hq3).const_mul (1 / 4))
    have hi_add : ∫ u : ℝ, (q2 u + q3 u) = (∫ u : ℝ, q2 u) + ∫ u : ℝ, q3 u :=
      integral_add hq2 hq3
    rw [funext hh_decomp, hi_sub, integral_const_mul, integral_const_mul, hi_add]
    dsimp only [q1, q2, q3]
    rw [integral_mul_sinc_eq, integral_mul_sinc_eq, integral_mul_sinc_eq]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [show (n : ℝ) - (n : ℝ) = 0 by ring, abs_zero, sub_zero,
      abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) + (n : ℝ)),
      abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) + ((n : ℝ) + 2 * (m : ℝ))),
      show (n : ℝ) - ((n : ℝ) + 2 * (m : ℝ)) = -(2 * (m : ℝ)) by ring, abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ 2 * (m : ℝ)),
      show (n : ℝ) - ((n : ℝ) - 2 * (m : ℝ)) = 2 * (m : ℝ) by ring,
      abs_of_nonneg (by linarith : 0 ≤ 2 * (m : ℝ)),
      show (n : ℝ) + ((n : ℝ) - 2 * (m : ℝ)) = 2 * ((n : ℝ) - (m : ℝ)) by ring,
      abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    rcases le_or_gt (n : ℝ) (m : ℝ) with hle | hgt
    · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hgt.le, abs_of_pos (by linarith)]; ring
  have hh_Ioi : ∫ u in Ioi (0 : ℝ), h u = (Real.pi / 4) * min (n : ℝ) (m : ℝ) := by
    have hcomp := integral_comp_abs (f := h)
    have habs : (fun x : ℝ ↦ h |x|) = h := funext fun x ↦ by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx, hh_even]
    have h2 : ∫ u : ℝ, h u = 2 * ∫ u in Ioi (0 : ℝ), h u := by simpa [habs] using hcomp
    linarith
  have hsplit : ∫ u in Ioi (0 : ℝ), h u =
      (∫ u in Ioo (0 : ℝ) Real.pi, h u) + ∫ u in Ioi Real.pi, h u := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hh_int.integrableOn
        hh_int.integrableOn, Ioc_union_Ioi_eq_Ioi hpi.le]
  have htail_le : ∫ u in Ioi Real.pi, h u ≤ Real.pi⁻¹ := by
    have htail_dom : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioi Real.pi) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hpi
    have hbound : ∀ u ∈ Ioi Real.pi, h u ≤ u ^ (-2 : ℝ) := by
      intro u hu
      have hu_pos : 0 < u := hpi.trans hu
      have hsingle : (n : ℝ) * Real.sinc ((n : ℝ) * u) = Real.sin ((n : ℝ) * u) / u := by
        rw [Real.sinc_of_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hn) hu_pos.ne')]
        field_simp [Nat.cast_ne_zero.2 hn, hu_pos.ne']
      dsimp only [h]
      rw [hsingle, div_pow, Real.rpow_neg hu_pos.le, Real.rpow_two, inv_eq_one_div,
        div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg u)
      have hs1 : Real.sin ((n : ℝ) * u) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      have hs2 : Real.sin ((m : ℝ) * u) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      nlinarith [sq_nonneg (Real.sin ((m : ℝ) * u))]
    have hmono := setIntegral_mono_on hh_int.integrableOn htail_dom measurableSet_Ioi hbound
    have hval_tail : ∫ u in Ioi Real.pi, u ^ (-2 : ℝ) = Real.pi⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) hpi]
      have : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [this, Real.rpow_neg_one]; ring
    linarith
  have hIoo_eq : ∫ u in Ioo (0 : ℝ) Real.pi,
      Real.sin ((n : ℝ) * u) * Real.sin ((n : ℝ) * u) *
        Real.sin ((m : ℝ) * u) * Real.sin ((m : ℝ) * u) / u ^ 2 =
      ∫ u in Ioo (0 : ℝ) Real.pi, h u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : u ≠ 0 := hu.1.ne'
    have hsingle : (n : ℝ) * Real.sinc ((n : ℝ) * u) = Real.sin ((n : ℝ) * u) / u := by
      rw [Real.sinc_of_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hn) hu0)]
      field_simp [Nat.cast_ne_zero.2 hn, hu0]
    dsimp only [h]
    rw [hsingle]
    field_simp [hu0]
  rw [radialBallCorrelation_eq_integral_Ioo, zpow_neg, zpow_ofNat, hIoo_eq]
  have hlow_Ioo : ((Real.pi ^ 2 - 4) / (8 * Real.pi)) * (n : ℝ) ≤
      ∫ u in Ioo (0 : ℝ) Real.pi, h u := by
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    by_cases hn1 : n = 1
    · subst hn1
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      have hmin1 : min (1 : ℝ) (m : ℝ) = 1 := min_eq_left hm1
      rw [Nat.cast_one, mul_one]
      rw [Nat.cast_one, hmin1, mul_one] at hh_Ioi
      have hineq : (Real.pi ^ 2 - 4) / (8 * Real.pi) ≤ Real.pi / 4 - Real.pi⁻¹ := by
        have hdiff : (Real.pi / 4 - Real.pi⁻¹) - (Real.pi ^ 2 - 4) / (8 * Real.pi) =
            (Real.pi ^ 2 - 4) / (8 * Real.pi) := by field_simp [hpi.ne']; ring
        have hpos : 0 < (Real.pi ^ 2 - 4) / (8 * Real.pi) :=
          div_pos (by nlinarith) (by positivity)
        linarith
      linarith
    · have hn2 : 2 ≤ n := by omega
      have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hmin_le : (n : ℝ) / 2 ≤ min (n : ℝ) (m : ℝ) :=
        le_min (by linarith [Nat.cast_nonneg (α := ℝ) n]) hnm
      have hinv_le : Real.pi⁻¹ ≤ (n : ℝ) / (2 * Real.pi) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hpi (by positivity)]
        nlinarith
      have hmain : (Real.pi / 4) * ((n : ℝ) / 2) - (n : ℝ) / (2 * Real.pi) =
          ((Real.pi ^ 2 - 4) / (8 * Real.pi)) * (n : ℝ) := by
        field_simp [hpi.ne']; ring
      nlinarith
  calc ((Real.pi ^ 2 - 4) / (8 * Real.pi * (posScale a) ^ 3)) * (n : ℝ)
      = ((posScale a) ^ 3)⁻¹ * (((Real.pi ^ 2 - 4) / (8 * Real.pi)) * (n : ℝ)) := by ring
    _ ≤ ((posScale a) ^ 3)⁻¹ * ∫ u in Ioo (0 : ℝ) Real.pi, h u :=
        mul_le_mul_of_nonneg_left hlow_Ioo (by positivity)

end Correlation

end MeasureTheory
