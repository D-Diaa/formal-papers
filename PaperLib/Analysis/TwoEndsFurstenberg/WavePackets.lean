module

public import PaperLib.Analysis.TwoEndsFurstenberg.FuRenGaussian

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier Wave Packets and Annulus $L^2$ Bounds for Fu–Ren Incidence

This module constructs the Gaussian frequency-space wave packets `Metric.ptSum` and
`Metric.tubeSum` and proves the core Fourier-analytic estimates used in the proof (under standard
Lean axioms) of the
Fu–Ren (2024, Theorem 1.5) planar point–tube incidence theorem:

- `Metric.incidence_le_integral_norm_mul`: lower bound on `∫ ‖ptSum‖ * ‖tubeSum‖` in terms of
  `Metric.slopeTubeIncidences`.
- `Metric.integral_low_freq_le`: low-frequency bound on `{‖ξ‖ < R}`.
- `Metric.integral_annulus_ptSum_sq_le`: high-frequency $L^2$ bound for `ptSum` on dyadic annuli
  using Katz–Tao shell summation.
- `Metric.integral_annulus_tubeSum_sq_le`: high-frequency $L^2$ bound for `tubeSum` on dyadic
  annuli via angular slope-bin decoupling.

## Source correspondence

- `\label{thm:fu_ren_planar_tube_incidence}`: `Metric.incidence_le_integral_norm_mul`,
  `Metric.integral_low_freq_le`, `Metric.integral_annulus_ptSum_sq_le`,
  `Metric.integral_annulus_tubeSum_sq_le`.
-/

@[expose] public section

open Set MeasureTheory Complex Real
open scoped BigOperators InnerProductSpace

namespace Metric

/-! ### Frequency-space test functions and Steps 1–5 -/

section WavePacketBounds

private lemma inner_plane_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_plane_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Fourier-side point wave packet for `p ∈ P` at scale `η`. -/
private noncomputable def ptHat (η : ℝ) (p ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((η ^ 2 * Real.exp (-π * η ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
    cexp (((-2 * π * ⟪p, ξ⟫_ℝ : ℝ) : ℂ) * I)

/-- Fourier-side tube wave packet for line parameter `ℓ = (m, b) ∈ L` at scale `η`. -/
private noncomputable def tubeHat (η : ℝ) (ℓ ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((4 * η * Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 -
      π * η ^ 2 * ⟪ξ, slopeV (ℓ 0)⟫_ℝ ^ 2) : ℝ) : ℂ) *
    cexp (((-2 * π * ⟪slopeBase (ℓ 1), ξ⟫_ℝ : ℝ) : ℂ) * I)

/-- Sum of Fourier-side Gaussian point wave packets over a finite point set `P` at scale `η`. -/
noncomputable def ptSum (η : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ p ∈ P,
    ((η ^ 2 * Real.exp (-π * η ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
      cexp (((-2 * π * ⟪p, ξ⟫_ℝ : ℝ) : ℂ) * I)

/-- Definitional unfolding of `Metric.ptSum`. -/
lemma ptSum_def (η : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    ptSum η P ξ = ∑ p ∈ P,
      ((η ^ 2 * Real.exp (-π * η ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        cexp (((-2 * π * ⟪p, ξ⟫_ℝ : ℝ) : ℂ) * I) := rfl

@[simp]
lemma ptSum_empty (η : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ptSum η ∅ ξ = 0 := by
  simp [ptSum]

/-- Sum of Fourier-side Gaussian tube wave packets over a finite line set `L` at scale `η`. -/
noncomputable def tubeSum (η : ℝ) (L : Finset (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ ℓ ∈ L,
    ((4 * η * Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 -
        π * η ^ 2 * ⟪ξ, slopeV (ℓ 0)⟫_ℝ ^ 2) : ℝ) : ℂ) *
      cexp (((-2 * π * ⟪slopeBase (ℓ 1), ξ⟫_ℝ : ℝ) : ℂ) * I)

/-- Definitional unfolding of `Metric.tubeSum`. -/
lemma tubeSum_def (η : ℝ) (L : Finset (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    tubeSum η L ξ = ∑ ℓ ∈ L,
      ((4 * η * Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 -
          π * η ^ 2 * ⟪ξ, slopeV (ℓ 0)⟫_ℝ ^ 2) : ℝ) : ℂ) *
        cexp (((-2 * π * ⟪slopeBase (ℓ 1), ξ⟫_ℝ : ℝ) : ℂ) * I) := rfl

@[simp]
lemma tubeSum_empty (η : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : tubeSum η ∅ ξ = 0 := by
  simp [tubeSum]

private lemma norm_ptHat (η : ℝ) (hη : 0 < η) (p ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖ptHat η p ξ‖ = η ^ 2 * Real.exp (-π * η ^ 2 * ‖ξ‖ ^ 2) := by
  rw [ptHat, norm_mul, Complex.norm_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I,
    mul_one]

private lemma norm_tubeHat (η : ℝ) (hη : 0 < η) (ℓ ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖tubeHat η ℓ ξ‖ = 4 * η *
      Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 - π * η ^ 2 * ⟪ξ, slopeV (ℓ 0)⟫_ℝ ^ 2) := by
  rw [tubeHat, norm_mul, Complex.norm_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I,
    mul_one]

lemma continuous_ptSum (η : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Continuous (ptSum η P) := by
  unfold ptSum; fun_prop

lemma continuous_tubeSum (η : ℝ) (L : Finset (EuclideanSpace ℝ (Fin 2))) :
    Continuous (tubeSum η L) := by
  unfold tubeSum; fun_prop

private lemma ptHat_mul_conj_tubeHat_slopeRot (η : ℝ) (p ℓ : EuclideanSpace ℝ (Fin 2))
    (q : ℝ × ℝ) :
    ptHat η p (slopeRot (ℓ 0) (planePairEquiv.symm q)) *
        starRingEnd ℂ (tubeHat η ℓ (slopeRot (ℓ 0) (planePairEquiv.symm q))) =
      ((4 * η ^ 3 : ℝ) : ℂ) *
        cexp (-(((π * (16 + η ^ 2)) * q.1 ^ 2 + 2 * 0 * q.1 * q.2 +
            (2 * π * η ^ 2) * q.2 ^ 2 : ℝ) : ℂ) +
          ((((-2 * π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ) * q.1 +
            (-2 * π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ) * q.2 : ℝ) : ℂ) * I)) := by
  set ξ := slopeRot (ℓ 0) (planePairEquiv.symm q)
  have hnorm : ‖ξ‖ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    rw [LinearIsometryEquiv.norm_map, norm_sq_plane_eq, planePairEquiv_symm_apply_zero,
      planePairEquiv_symm_apply_one]
  have hu : ⟪ξ, slopeU (ℓ 0)⟫_ℝ = q.1 := inner_slopeRot_u _ _
  have hv : ⟪ξ, slopeV (ℓ 0)⟫_ℝ = q.2 := inner_slopeRot_v _ _
  have hdiff : ⟪p, ξ⟫_ℝ - ⟪slopeBase (ℓ 1), ξ⟫_ℝ =
      ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ * q.1 +
        ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ * q.2 := by
    rw [← inner_sub_left]; exact inner_slopeRot_eq (ℓ 0) (planePairEquiv.symm q) _
  simp only [ptHat, tubeHat, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, hnorm, hu, hv]
  have hre_comb :
      ((η ^ 2 * Real.exp (-π * η ^ 2 * (q.1 ^ 2 + q.2 ^ 2)) : ℝ) : ℂ) *
        cexp (((-2 * π * ⟪p, ξ⟫_ℝ : ℝ) : ℂ) * I) *
        (((4 * η * Real.exp (-16 * π * q.1 ^ 2 - π * η ^ 2 * q.2 ^ 2) : ℝ) : ℂ) *
          cexp (((-2 * π * ⟪slopeBase (ℓ 1), ξ⟫_ℝ : ℝ) : ℂ) * -I)) =
      ((4 * η ^ 3 : ℝ) : ℂ) *
        (((Real.exp (-π * η ^ 2 * (q.1 ^ 2 + q.2 ^ 2)) *
            Real.exp (-16 * π * q.1 ^ 2 - π * η ^ 2 * q.2 ^ 2) : ℝ) : ℂ) *
          (cexp (((-2 * π * ⟪p, ξ⟫_ℝ : ℝ) : ℂ) * I) *
            cexp (((-2 * π * ⟪slopeBase (ℓ 1), ξ⟫_ℝ : ℝ) : ℂ) * -I))) := by
    push_cast; ring
  rw [hre_comb]; congr 1
  rw [← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h1 : -π * η ^ 2 * (q.1 ^ 2 + q.2 ^ 2) + (-16 * π * q.1 ^ 2 - π * η ^ 2 * q.2 ^ 2) =
      -(π * (16 + η ^ 2) * q.1 ^ 2 + 2 * 0 * q.1 * q.2 + 2 * π * η ^ 2 * q.2 ^ 2) := by ring
  have h2_real : (-2 * π * ⟪p, ξ⟫_ℝ) - (-2 * π * ⟪slopeBase (ℓ 1), ξ⟫_ℝ) =
      (-2 * π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ) * q.1 +
        (-2 * π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ) * q.2 := by
    have : (-2 * π * ⟪p, ξ⟫_ℝ) - (-2 * π * ⟪slopeBase (ℓ 1), ξ⟫_ℝ) =
        -2 * π * (⟪p, ξ⟫_ℝ - ⟪slopeBase (ℓ 1), ξ⟫_ℝ) := by ring
    rw [this, hdiff]; ring
  have h2 : ((-2 * π * ⟪p, ξ⟫_ℝ : ℝ) : ℂ) * I + ((-2 * π * ⟪slopeBase (ℓ 1), ξ⟫_ℝ : ℝ) : ℂ) * -I =
      ((((-2 * π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ) * q.1 +
        (-2 * π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ) * q.2 : ℝ) : ℂ) * I) := by
    rw [mul_neg, ← sub_eq_add_neg, ← sub_mul, ← Complex.ofReal_sub, h2_real]
  rw [h1, Complex.ofReal_neg, add_assoc, h2]

private lemma integrable_ptHat_mul_conj_tubeHat {η : ℝ} (hη : 0 < η)
    (p ℓ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ptHat η p ξ * starRingEnd ℂ (tubeHat η ℓ ξ)) := by
  rw [integrable_comp_slopeRot_planePair (ℓ 0)]
  have hEq : (fun q : ℝ × ℝ ↦
      ptHat η p (slopeRot (ℓ 0) (planePairEquiv.symm q)) *
        starRingEnd ℂ (tubeHat η ℓ (slopeRot (ℓ 0) (planePairEquiv.symm q)))) =
      fun q : ℝ × ℝ ↦ ((4 * η ^ 3 : ℝ) : ℂ) *
        cexp (-(((π * (16 + η ^ 2)) * q.1 ^ 2 + 2 * 0 * q.1 * q.2 +
            (2 * π * η ^ 2) * q.2 ^ 2 : ℝ) : ℂ) +
          ((((-2 * π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ) * q.1 +
            (-2 * π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ) * q.2 : ℝ) : ℂ) * I)) :=
    funext (ptHat_mul_conj_tubeHat_slopeRot η p ℓ)
  rw [hEq]
  have hΔ : 0 < 2 * π * η ^ 2 - 0 ^ 2 / (π * (16 + η ^ 2)) := by
    rw [zero_pow two_ne_zero, zero_div, sub_zero]; positivity
  exact (integrable_cexp_quad2d (by positivity) hΔ _ _).const_mul _

/-- Exact pairwise integral evaluation (Step 1): every pair `(p, ℓ)` gives a positive real value. -/
private lemma integral_ptHat_mul_conj_tubeHat {η : ℝ} (hη : 0 < η)
    (p ℓ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), ptHat η p ξ * starRingEnd ℂ (tubeHat η ℓ ξ) =
      ((4 * η ^ 2 / √(2 * (16 + η ^ 2)) *
        Real.exp (-π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ ^ 2 / (16 + η ^ 2) -
          π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ ^ 2 / (2 * η ^ 2)) : ℝ) : ℂ) := by
  rw [slopeRot_symm_planePair_integral (ℓ 0)]
  have hEq : (fun q : ℝ × ℝ ↦
      ptHat η p (slopeRot (ℓ 0) (planePairEquiv.symm q)) *
        starRingEnd ℂ (tubeHat η ℓ (slopeRot (ℓ 0) (planePairEquiv.symm q)))) =
      fun q : ℝ × ℝ ↦ ((4 * η ^ 3 : ℝ) : ℂ) *
        cexp (-(((π * (16 + η ^ 2)) * q.1 ^ 2 + 2 * 0 * q.1 * q.2 +
            (2 * π * η ^ 2) * q.2 ^ 2 : ℝ) : ℂ) +
          ((((-2 * π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ) * q.1 +
            (-2 * π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ) * q.2 : ℝ) : ℂ) * I)) :=
    funext (ptHat_mul_conj_tubeHat_slopeRot η p ℓ)
  have hΔ : 0 < 2 * π * η ^ 2 - 0 ^ 2 / (π * (16 + η ^ 2)) := by
    rw [zero_pow two_ne_zero, zero_div, sub_zero]; positivity
  rw [hEq, integral_const_mul, integral_cexp_quad2d (by positivity) hΔ _ _, ← Complex.ofReal_mul]
  congr 1
  simp only [zero_pow two_ne_zero, zero_div, sub_zero, zero_mul]
  have hsqrt : √(π * (16 + η ^ 2) * (2 * π * η ^ 2)) = π * η * √(2 * (16 + η ^ 2)) := by
    rw [show π * (16 + η ^ 2) * (2 * π * η ^ 2) = (π * η) ^ 2 * (2 * (16 + η ^ 2)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt, ← mul_assoc]
  congr 1
  · have hrad : √(2 * (16 + η ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [Real.pi_ne_zero, hη.ne', hrad]
  · congr 1
    have h16 : (16 + η ^ 2 : ℝ) ≠ 0 := by positivity
    have he1 : -(-2 * π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ) ^ 2 / (4 * (π * (16 + η ^ 2))) =
        -π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ ^ 2 / (16 + η ^ 2) := by
      field_simp [Real.pi_ne_zero, h16]; ring
    have he2 : (-2 * π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ) ^ 2 / (4 * (2 * π * η ^ 2)) =
        π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ ^ 2 / (2 * η ^ 2) := by
      field_simp [Real.pi_ne_zero, hη.ne']; ring
    rw [he1, he2]

lemma integrable_norm_ptSum_mul_tubeSum {η : ℝ} (hη : 0 < η)
    (P L : Finset (EuclideanSpace ℝ (Fin 2))) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖) := by
  have hF : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ‖ptSum η P ξ‖ ≤ η ^ 2 * (P.card : ℝ) * Real.exp (-π * η ^ 2 * ‖ξ‖ ^ 2) := fun ξ ↦ by
    calc ‖ptSum η P ξ‖ ≤ ∑ p ∈ P, ‖ptHat η p ξ‖ := norm_sum_le _ _
      _ = ∑ _p ∈ P, η ^ 2 * Real.exp (-π * η ^ 2 * ‖ξ‖ ^ 2) :=
          Finset.sum_congr rfl fun p _ ↦ norm_ptHat η hη p ξ
      _ = η ^ 2 * (P.card : ℝ) * Real.exp (-π * η ^ 2 * ‖ξ‖ ^ 2) := by simp; ring
  have hG : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖tubeSum η L ξ‖ ≤ 4 * η * (L.card : ℝ) := fun ξ ↦ by
    calc ‖tubeSum η L ξ‖ ≤ ∑ ℓ ∈ L, ‖tubeHat η ℓ ξ‖ := norm_sum_le _ _
      _ ≤ ∑ _ℓ ∈ L, 4 * η := Finset.sum_le_sum fun ℓ _ ↦ by
          rw [norm_tubeHat η hη]
          exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
            have h1 : 0 ≤ 16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 := by positivity
            have h2 : 0 ≤ π * η ^ 2 * ⟪ξ, slopeV (ℓ 0)⟫_ℝ ^ 2 := by positivity
            linarith))
      _ = 4 * η * (L.card : ℝ) := by simp [mul_comm]
  have hgauss : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-π * η ^ 2 * ‖ξ‖ ^ 2)) := by
    rw [integrable_comp_slopeRot_planePair 0]
    have hEq : (fun q : ℝ × ℝ ↦
        Real.exp (-π * η ^ 2 * ‖slopeRot 0 (planePairEquiv.symm q)‖ ^ 2)) =
        fun q : ℝ × ℝ ↦ Real.exp (-(π * η ^ 2) * q.1 ^ 2) *
          Real.exp (-(π * η ^ 2) * q.2 ^ 2) := by
      ext q
      rw [LinearIsometryEquiv.norm_map, norm_sq_plane_eq, planePairEquiv_symm_apply_zero,
        planePairEquiv_symm_apply_one, ← Real.exp_add]
      congr 1; ring
    rw [hEq, Measure.volume_eq_prod]
    exact (integrable_exp_neg_mul_sq (by positivity)).mul_prod
      (integrable_exp_neg_mul_sq (by positivity))
  refine Integrable.mono'
    (hgauss.const_mul (4 * η ^ 3 * (P.card : ℝ) * (L.card : ℝ)))
    ((continuous_ptSum η P).norm.mul (continuous_tubeSum η L).norm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖
      ≤ (η ^ 2 * (P.card : ℝ) * Real.exp (-π * η ^ 2 * ‖ξ‖ ^ 2)) * (4 * η * (L.card : ℝ)) :=
        mul_le_mul (hF ξ) (hG ξ) (norm_nonneg _) (by positivity)
    _ = 4 * η ^ 3 * (P.card : ℝ) * (L.card : ℝ) * Real.exp (-π * η ^ 2 * ‖ξ‖ ^ 2) := by ring

/-- Step 1 incidence lower bound: for `P, L ⊆ closedBall 0 1` and `0 < η < 1`,
`(4 / √34) * exp(-3π / 4) * η^2 * I_η(P, L) ≤ ∫ ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖`. -/
lemma incidence_le_integral_norm_mul {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {P L : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : ∀ p ∈ P, p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hL : ∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    4 / √34 * Real.exp (-3 * π / 4) * η ^ 2 * (slopeTubeIncidences η P L : ℝ) ≤
      ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖ := by
  classical
  have hprod_eq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ptSum η P ξ * starRingEnd ℂ (tubeSum η L ξ)) =
      fun ξ ↦ ∑ p ∈ P, ∑ ℓ ∈ L, ptHat η p ξ * starRingEnd ℂ (tubeHat η ℓ ξ) := by
    ext ξ; simp only [ptSum, tubeSum, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hnorm_eq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖) =
      fun ξ ↦ ‖ptSum η P ξ * starRingEnd ℂ (tubeSum η L ξ)‖ := by
    ext ξ; rw [norm_mul, Complex.norm_conj]
  have hsum_val : ∫ ξ : EuclideanSpace ℝ (Fin 2), ptSum η P ξ * starRingEnd ℂ (tubeSum η L ξ) =
      ((∑ p ∈ P, ∑ ℓ ∈ L, 4 * η ^ 2 / √(2 * (16 + η ^ 2)) *
        Real.exp (-π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ ^ 2 / (16 + η ^ 2) -
          π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ ^ 2 / (2 * η ^ 2)) : ℝ) : ℂ) := by
    rw [hprod_eq, integral_finsetSum P fun p _ ↦ integrable_finsetSum L fun ℓ _ ↦
        integrable_ptHat_mul_conj_tubeHat hη0 p ℓ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum L fun ℓ _ ↦ integrable_ptHat_mul_conj_tubeHat hη0 p ℓ,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ integral_ptHat_mul_conj_tubeHat hη0 p ℓ
  have hterm_nonneg : ∀ p ∈ P, ∀ ℓ ∈ L,
      0 ≤ 4 * η ^ 2 / √(2 * (16 + η ^ 2)) *
        Real.exp (-π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ ^ 2 / (16 + η ^ 2) -
          π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ ^ 2 / (2 * η ^ 2)) :=
    fun _ _ _ _ ↦ by positivity
  have hinc_le : 4 / √34 * Real.exp (-3 * π / 4) * η ^ 2 * (slopeTubeIncidences η P L : ℝ) ≤
      ∑ p ∈ P, ∑ ℓ ∈ L, 4 * η ^ 2 / √(2 * (16 + η ^ 2)) *
        Real.exp (-π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ ^ 2 / (16 + η ^ 2) -
          π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ ^ 2 / (2 * η ^ 2)) := by
    rw [slopeTubeIncidences_def, ← Finset.sum_product']
    have hsub : (P ×ˢ L).filter (fun q ↦ q.1 ∈ Metric.cthickening η (slopeLine q.2)) ⊆ P ×ˢ L :=
      Finset.filter_subset _ _
    have hterm_ge : ∀ q ∈ (P ×ˢ L).filter (fun q ↦ q.1 ∈ Metric.cthickening η (slopeLine q.2)),
        4 / √34 * Real.exp (-3 * π / 4) * η ^ 2 ≤
          4 * η ^ 2 / √(2 * (16 + η ^ 2)) *
            Real.exp (-π * ⟪q.1 - slopeBase (q.2 1), slopeU (q.2 0)⟫_ℝ ^ 2 / (16 + η ^ 2) -
              π * ⟪q.1 - slopeBase (q.2 1), slopeV (q.2 0)⟫_ℝ ^ 2 / (2 * η ^ 2)) := by
      intro ⟨p, ℓ⟩ hq
      obtain ⟨hpl, hmem⟩ := Finset.mem_filter.mp hq
      obtain ⟨hpP, hℓL⟩ := Finset.mem_product.mp hpl
      have hp1 : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hP p hpP
      have hℓ1 : ‖ℓ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hL ℓ hℓL
      have hℓb : |ℓ 1| ≤ 1 :=
        (show |ℓ 1| ≤ ‖ℓ‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ℓ 1).trans hℓ1
      have hbase : ‖slopeBase (ℓ 1)‖ ≤ 1 := by
        have hsq : ‖slopeBase (ℓ 1)‖ ^ 2 = (ℓ 1) ^ 2 := by
          rw [norm_sq_plane_eq]; change 0 ^ 2 + (ℓ 1) ^ 2 = (ℓ 1) ^ 2; ring
        have hsq1 : (ℓ 1) ^ 2 ≤ 1 := by nlinarith [sq_abs (ℓ 1), abs_nonneg (ℓ 1)]
        nlinarith [norm_nonneg (slopeBase (ℓ 1))]
      have hdiff_norm : ‖p - slopeBase (ℓ 1)‖ ≤ 2 :=
        (norm_sub_le p (slopeBase (ℓ 1))).trans (by linarith)
      have hu_bound : |⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ| ≤ 2 := by
        calc |⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ|
            ≤ ‖p - slopeBase (ℓ 1)‖ * ‖slopeU (ℓ 0)‖ := abs_real_inner_le_norm _ _
          _ = ‖p - slopeBase (ℓ 1)‖ := by rw [norm_slopeU, mul_one]
          _ ≤ 2 := hdiff_norm
      have hv_eq : |⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ| =
          Metric.infDist p (slopeLine ℓ) := by
        rw [infDist_slopeLine_eq, inner_plane_eq]
        change |(p 0 - 0) * (-ℓ 0 / √(1 + ℓ 0 ^ 2)) + (p 1 - ℓ 1) * (1 / √(1 + ℓ 0 ^ 2))| =
          |p 1 - (ℓ 0 * p 0 + ℓ 1)| / √(1 + ℓ 0 ^ 2)
        rw [show (p 0 - 0) * (-ℓ 0 / √(1 + ℓ 0 ^ 2)) + (p 1 - ℓ 1) * (1 / √(1 + ℓ 0 ^ 2)) =
            (p 1 - (ℓ 0 * p 0 + ℓ 1)) / √(1 + ℓ 0 ^ 2) by ring,
          abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      have hv_bound : |⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ| ≤ η := by
        rw [hv_eq, infDist_slopeLine_eq, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        exact (mem_cthickening_slopeLine_iff hη0.le).mp hmem
      have hu_sq : ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ ^ 2 ≤ 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ]
      have hv_sq : ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ]
      have hpre : 4 / √34 * η ^ 2 ≤ 4 * η ^ 2 / √(2 * (16 + η ^ 2)) := by
        have hsqrt_le : √(2 * (16 + η ^ 2)) ≤ √34 :=
          Real.sqrt_le_sqrt (by nlinarith)
        rw [show 4 / √34 * η ^ 2 = 4 * η ^ 2 / √34 by ring]
        exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
      have hexp : Real.exp (-3 * π / 4) ≤
          Real.exp (-π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ ^ 2 / (16 + η ^ 2) -
            π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ ^ 2 / (2 * η ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have h1 : π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ ^ 2 / (16 + η ^ 2) ≤ π / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
        have h2 : π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ ^ 2 / (2 * η ^ 2) ≤ π / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
        have h1' : -π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ ^ 2 / (16 + η ^ 2) =
            -(π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ ^ 2 / (16 + η ^ 2)) := by ring
        linarith
      calc 4 / √34 * Real.exp (-3 * π / 4) * η ^ 2
          = (4 / √34 * η ^ 2) * Real.exp (-3 * π / 4) := by ring
        _ ≤ (4 * η ^ 2 / √(2 * (16 + η ^ 2))) *
              Real.exp (-π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ ^ 2 / (16 + η ^ 2) -
                π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ ^ 2 / (2 * η ^ 2)) :=
            mul_le_mul hpre hexp (Real.exp_nonneg _) (by positivity)
    calc 4 / √34 * Real.exp (-3 * π / 4) * η ^ 2 *
          (((P ×ˢ L).filter (fun q ↦ q.1 ∈ Metric.cthickening η (slopeLine q.2))).card : ℝ)
        = ∑ _q ∈ (P ×ˢ L).filter (fun q ↦ q.1 ∈ Metric.cthickening η (slopeLine q.2)),
            4 / √34 * Real.exp (-3 * π / 4) * η ^ 2 := by simp [mul_comm]
      _ ≤ ∑ q ∈ (P ×ˢ L).filter (fun q ↦ q.1 ∈ Metric.cthickening η (slopeLine q.2)),
            4 * η ^ 2 / √(2 * (16 + η ^ 2)) *
              Real.exp (-π * ⟪q.1 - slopeBase (q.2 1), slopeU (q.2 0)⟫_ℝ ^ 2 / (16 + η ^ 2) -
                π * ⟪q.1 - slopeBase (q.2 1), slopeV (q.2 0)⟫_ℝ ^ 2 / (2 * η ^ 2)) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ q ∈ P ×ˢ L, 4 * η ^ 2 / √(2 * (16 + η ^ 2)) *
            Real.exp (-π * ⟪q.1 - slopeBase (q.2 1), slopeU (q.2 0)⟫_ℝ ^ 2 / (16 + η ^ 2) -
              π * ⟪q.1 - slopeBase (q.2 1), slopeV (q.2 0)⟫_ℝ ^ 2 / (2 * η ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ ↦
            hterm_nonneg q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2
  have hsum_nn : 0 ≤ ∑ p ∈ P, ∑ ℓ ∈ L, 4 * η ^ 2 / √(2 * (16 + η ^ 2)) *
      Real.exp (-π * ⟪p - slopeBase (ℓ 1), slopeU (ℓ 0)⟫_ℝ ^ 2 / (16 + η ^ 2) -
        π * ⟪p - slopeBase (ℓ 1), slopeV (ℓ 0)⟫_ℝ ^ 2 / (2 * η ^ 2)) :=
    Finset.sum_nonneg fun p hp ↦ Finset.sum_nonneg fun ℓ hℓ ↦ hterm_nonneg p hp ℓ hℓ
  calc 4 / √34 * Real.exp (-3 * π / 4) * η ^ 2 * (slopeTubeIncidences η P L : ℝ)
      ≤ ‖∫ ξ : EuclideanSpace ℝ (Fin 2), ptSum η P ξ * starRingEnd ℂ (tubeSum η L ξ)‖ := by
        rw [hsum_val, Complex.norm_of_nonneg hsum_nn]; exact hinc_le
    _ ≤ ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ptSum η P ξ * starRingEnd ℂ (tubeSum η L ξ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖ := by
        rw [← hnorm_eq]

/-- Step 3 (Low-frequency bound): for `0 < η`, `0 < R`,
`∫_{‖ξ‖ < R} ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖ ≤ exp(π) * η^3 * R * (#P * #L)`. -/
lemma integral_low_freq_le {η R : ℝ} (hη : 0 < η) (hR : 0 < R)
    (P L : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ < R}, ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖ ≤
      Real.exp π * η ^ 3 * R * ((P.card : ℝ) * (L.card : ℝ)) := by
  have hF_le : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ptSum η P ξ‖ ≤ η ^ 2 * (P.card : ℝ) := fun ξ ↦ by
    calc ‖ptSum η P ξ‖ ≤ ∑ p ∈ P, ‖ptHat η p ξ‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ P, η ^ 2 := Finset.sum_le_sum fun p _ ↦ by
          rw [norm_ptHat η hη]
          exact mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (by
              have : 0 ≤ π * η ^ 2 * ‖ξ‖ ^ 2 := by positivity
              linarith))
      _ = η ^ 2 * (P.card : ℝ) := by simp [mul_comm]
  have hG_le : ∀ ξ ∈ {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ < R},
      ‖tubeSum η L ξ‖ ≤ ∑ ℓ ∈ L, 4 * η * Real.exp π *
        Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 - π * ‖ξ‖ ^ 2 / R ^ 2) := by
    intro ξ hξ
    have hξR : ‖ξ‖ < R := hξ
    have h1 : 1 ≤ Real.exp π * Real.exp (-π * ‖ξ‖ ^ 2 / R ^ 2) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have hsq : ‖ξ‖ ^ 2 / R ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith [norm_nonneg ξ])
      have hdiv : -π * ‖ξ‖ ^ 2 / R ^ 2 = -(π * (‖ξ‖ ^ 2 / R ^ 2)) := by ring
      nlinarith [Real.pi_pos]
    calc ‖tubeSum η L ξ‖ ≤ ∑ ℓ ∈ L, ‖tubeHat η ℓ ξ‖ := norm_sum_le _ _
      _ ≤ ∑ ℓ ∈ L, 4 * η * Real.exp π *
            Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 - π * ‖ξ‖ ^ 2 / R ^ 2) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          rw [norm_tubeHat η hη]
          have hv : Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 -
                π * η ^ 2 * ⟪ξ, slopeV (ℓ 0)⟫_ℝ ^ 2) ≤
              Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2) :=
            Real.exp_le_exp.mpr (by
              have : 0 ≤ π * η ^ 2 * ⟪ξ, slopeV (ℓ 0)⟫_ℝ ^ 2 := by positivity
              linarith)
          calc 4 * η * Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 -
                  π * η ^ 2 * ⟪ξ, slopeV (ℓ 0)⟫_ℝ ^ 2)
              ≤ 4 * η * Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2) :=
                mul_le_mul_of_nonneg_left hv (by positivity)
            _ ≤ 4 * η * Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2) *
                  (Real.exp π * Real.exp (-π * ‖ξ‖ ^ 2 / R ^ 2)) :=
                le_mul_of_one_le_right (by positivity) h1
            _ = 4 * η * Real.exp π *
                  Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 - π * ‖ξ‖ ^ 2 / R ^ 2) := by
                rw [show 4 * η * Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2) *
                    (Real.exp π * Real.exp (-π * ‖ξ‖ ^ 2 / R ^ 2)) =
                    4 * η * Real.exp π * (Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2) *
                      Real.exp (-π * ‖ξ‖ ^ 2 / R ^ 2)) by ring, ← Real.exp_add]
                congr 2; ring
  have hsingle_int : ∀ ℓ : EuclideanSpace ℝ (Fin 2),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        4 * η * Real.exp π *
          Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 - π * ‖ξ‖ ^ 2 / R ^ 2)) := by
    intro ℓ
    rw [integrable_comp_slopeRot_planePair (ℓ 0)]
    have hEq : (fun q : ℝ × ℝ ↦
        4 * η * Real.exp π *
          Real.exp (-16 * π * ⟪slopeRot (ℓ 0) (planePairEquiv.symm q), slopeU (ℓ 0)⟫_ℝ ^ 2 -
            π * ‖slopeRot (ℓ 0) (planePairEquiv.symm q)‖ ^ 2 / R ^ 2)) =
        fun q : ℝ × ℝ ↦ (4 * η * Real.exp π) *
          (Real.exp (-(16 * π + π / R ^ 2) * q.1 ^ 2) * Real.exp (-(π / R ^ 2) * q.2 ^ 2)) := by
      ext q
      rw [inner_slopeRot_u, LinearIsometryEquiv.norm_map, norm_sq_plane_eq,
        planePairEquiv_symm_apply_zero, planePairEquiv_symm_apply_one, ← Real.exp_add]
      congr 2; ring
    rw [hEq, Measure.volume_eq_prod]
    exact ((integrable_exp_neg_mul_sq (by positivity)).mul_prod
      (integrable_exp_neg_mul_sq (by positivity))).const_mul _
  have hsingle_val : ∀ ℓ : EuclideanSpace ℝ (Fin 2),
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        4 * η * Real.exp π *
          Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 - π * ‖ξ‖ ^ 2 / R ^ 2) ≤
        Real.exp π * η * R := by
    intro ℓ
    rw [slopeRot_symm_planePair_integral (ℓ 0)]
    have hEq : (fun q : ℝ × ℝ ↦
        4 * η * Real.exp π *
          Real.exp (-16 * π * ⟪slopeRot (ℓ 0) (planePairEquiv.symm q), slopeU (ℓ 0)⟫_ℝ ^ 2 -
            π * ‖slopeRot (ℓ 0) (planePairEquiv.symm q)‖ ^ 2 / R ^ 2)) =
        fun q : ℝ × ℝ ↦ (4 * η * Real.exp π) *
          (Real.exp (-(16 * π + π / R ^ 2) * q.1 ^ 2) * Real.exp (-(π / R ^ 2) * q.2 ^ 2)) := by
      ext q
      rw [inner_slopeRot_u, LinearIsometryEquiv.norm_map, norm_sq_plane_eq,
        planePairEquiv_symm_apply_zero, planePairEquiv_symm_apply_one, ← Real.exp_add]
      congr 2; ring
    rw [hEq, integral_const_mul, Measure.volume_eq_prod]
    have hprod_mul : ∫ p : ℝ × ℝ,
        Real.exp (-(16 * π + π / R ^ 2) * p.1 ^ 2) * Real.exp (-(π / R ^ 2) * p.2 ^ 2)
        ∂volume.prod volume =
        (∫ x : ℝ, Real.exp (-(16 * π + π / R ^ 2) * x ^ 2)) *
          (∫ y : ℝ, Real.exp (-(π / R ^ 2) * y ^ 2)) :=
      integral_prod_mul (fun x : ℝ ↦ Real.exp (-(16 * π + π / R ^ 2) * x ^ 2))
        (fun y : ℝ ↦ Real.exp (-(π / R ^ 2) * y ^ 2))
    rw [hprod_mul, integral_gaussian, integral_gaussian]
    have h1 : √(π / (16 * π + π / R ^ 2)) ≤ 1 / 4 := by
      have hle : π / (16 * π + π / R ^ 2) ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : 0 ≤ π / R ^ 2 := by positivity
        nlinarith [Real.pi_pos]
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
    have h2 : √(π / (π / R ^ 2)) = R := by
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ Real.pi_ne_zero, Real.sqrt_sq hR.le]
    rw [h2]
    calc 4 * η * Real.exp π * (√(π / (16 * π + π / R ^ 2)) * R)
        ≤ 4 * η * Real.exp π * ((1 / 4) * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hR.le) (by positivity)
      _ = Real.exp π * η * R := by ring
  have hmaj_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      η ^ 2 * (P.card : ℝ) * ∑ ℓ ∈ L, 4 * η * Real.exp π *
        Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 - π * ‖ξ‖ ^ 2 / R ^ 2)) :=
    (integrable_finsetSum L fun ℓ _ ↦ hsingle_int ℓ).const_mul _
  have hmeas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ < R} :=
    isOpen_lt continuous_norm continuous_const |>.measurableSet
  have hint_lhs : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖)
      {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ < R} := by
    refine Integrable.mono' hmaj_int.integrableOn ?_ ?_
    · exact (((continuous_ptSum η P).norm.mul (continuous_tubeSum η L).norm).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem hmeas] with ξ hξ
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (hF_le ξ) (hG_le ξ hξ) (norm_nonneg _) (by positivity)
  calc ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ < R}, ‖ptSum η P ξ‖ * ‖tubeSum η L ξ‖
      ≤ ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ < R},
          η ^ 2 * (P.card : ℝ) * ∑ ℓ ∈ L, 4 * η * Real.exp π *
            Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 - π * ‖ξ‖ ^ 2 / R ^ 2) := by
        refine setIntegral_mono_on hint_lhs hmaj_int.integrableOn hmeas fun ξ hξ ↦ ?_
        exact mul_le_mul (hF_le ξ) (hG_le ξ hξ) (norm_nonneg _) (by positivity)
    _ ≤ ∫ ξ : EuclideanSpace ℝ (Fin 2),
          η ^ 2 * (P.card : ℝ) * ∑ ℓ ∈ L, 4 * η * Real.exp π *
            Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 - π * ‖ξ‖ ^ 2 / R ^ 2) := by
        refine setIntegral_le_integral hmaj_int (Filter.Eventually.of_forall fun ξ ↦ ?_)
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦ by positivity)
    _ = η ^ 2 * (P.card : ℝ) * ∑ ℓ ∈ L, ∫ ξ : EuclideanSpace ℝ (Fin 2),
          4 * η * Real.exp π *
            Real.exp (-16 * π * ⟪ξ, slopeU (ℓ 0)⟫_ℝ ^ 2 - π * ‖ξ‖ ^ 2 / R ^ 2) := by
        rw [integral_const_mul, integral_finsetSum L fun ℓ _ ↦ hsingle_int ℓ]
    _ ≤ η ^ 2 * (P.card : ℝ) * ∑ _ℓ ∈ L, Real.exp π * η * R :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ hsingle_val ℓ) (by positivity)
    _ = Real.exp π * η ^ 3 * R * ((P.card : ℝ) * (L.card : ℝ)) := by simp; ring

private lemma integral_exp_neg_div_sq_mul_expSum_sq {ρ : ℝ} (hρ : 0 < ρ)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-π * ‖ξ‖ ^ 2 / ρ ^ 2) *
          ‖∑ p ∈ P, cexp (((-2 * π * ⟪p, ξ⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2) ∧
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
        Real.exp (-π * ‖ξ‖ ^ 2 / ρ ^ 2) *
          ‖∑ p ∈ P, cexp (((-2 * π * ⟪p, ξ⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 =
      ρ ^ 2 * ∑ p ∈ P, ∑ p' ∈ P, Real.exp (-π * ρ ^ 2 * dist p p' ^ 2) := by
  let S : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun ξ ↦ ∑ p ∈ P, cexp (((-2 * π * ⟪p, ξ⟫_ℝ : ℝ) : ℂ) * I)
  have hS_sq_expand : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ((Real.exp (-π * ‖ξ‖ ^ 2 / ρ ^ 2) * ‖S ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ P, ∑ p' ∈ P, cexp (-(((π / ρ ^ 2 : ℝ) : ℂ)) * (‖ξ‖ : ℂ) ^ 2 +
          (((-2 * π : ℝ) : ℂ) * I) * (⟪p - p', ξ⟫_ℝ : ℂ)) := fun ξ ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    dsimp only [S]
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [Complex.ofReal_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [inner_sub_left]; push_cast; ring
  have hpi_rho : 0 < (((π / ρ ^ 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
  have hpair_int : ∀ p p' : EuclideanSpace ℝ (Fin 2),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        cexp (-(((π / ρ ^ 2 : ℝ) : ℂ)) * (‖ξ‖ : ℂ) ^ 2 +
          (((-2 * π : ℝ) : ℂ) * I) * (⟪p - p', ξ⟫_ℝ : ℂ))) := fun p p' ↦
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hpi_rho (((-2 * π : ℝ) : ℂ) * I) (p - p')
  have hpair_val : ∀ p p' : EuclideanSpace ℝ (Fin 2),
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        cexp (-(((π / ρ ^ 2 : ℝ) : ℂ)) * (‖ξ‖ : ℂ) ^ 2 +
          (((-2 * π : ℝ) : ℂ) * I) * (⟪p - p', ξ⟫_ℝ : ℂ)) =
        ((ρ ^ 2 * Real.exp (-π * ρ ^ 2 * dist p p' ^ 2) : ℝ) : ℂ) := fun p p' ↦ by
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hpi_rho]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    rw [hfin]
    have hpow : ((π : ℂ) / ((π / ρ ^ 2 : ℝ) : ℂ)) ^ ((2 : ℕ) / 2 : ℂ) = ((ρ ^ 2 : ℝ) : ℂ) := by
      rw [show ((2 : ℕ) / 2 : ℂ) = 1 by norm_num, Complex.cpow_one]
      push_cast; field_simp [Real.pi_ne_zero, hρ.ne']
    rw [hpow, Complex.ofReal_mul (ρ ^ 2) (Real.exp (-π * ρ ^ 2 * dist p p' ^ 2)),
      Complex.ofReal_exp]
    congr 2; rw [dist_eq_norm, mul_pow, I_sq, mul_neg_one]; push_cast
    field_simp [Real.pi_ne_zero, hρ.ne']; ring
  have hreal_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-π * ‖ξ‖ ^ 2 / ρ ^ 2) * ‖S ξ‖ ^ 2) := by
    have hC : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ((Real.exp (-π * ‖ξ‖ ^ 2 / ρ ^ 2) * ‖S ξ‖ ^ 2 : ℝ) : ℂ)) := by
      simp_rw [hS_sq_expand]
      exact integrable_finsetSum P fun p _ ↦ integrable_finsetSum P fun p' _ ↦ hpair_int p p'
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.integrable_comp hC
  refine ⟨hreal_int, ?_⟩
  apply Complex.ofReal_injective
  have hcast : ((∫ ξ : EuclideanSpace ℝ (Fin 2),
      Real.exp (-π * ‖ξ‖ ^ 2 / ρ ^ 2) * ‖S ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        ((Real.exp (-π * ‖ξ‖ ^ 2 / ρ ^ 2) * ‖S ξ‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.ofRealCLM.integral_comp_comm hreal_int).symm
  rw [hcast]
  simp_rw [hS_sq_expand]
  rw [integral_finsetSum P fun p _ ↦ integrable_finsetSum P fun p' _ ↦ hpair_int p p']
  simp_rw [integral_finsetSum P fun p' _ ↦ hpair_int _ p', hpair_val]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]

/-- Step 4 (`∫_{A_k} ‖ptSum‖^2`): for `d ≤ 2`, `0 < η`, `0 < ρ`, and Katz–Tao `(η, d, K_P)`
set `P`, on `A = {ρ ≤ ‖ξ‖ < 2ρ}`, `∫_A ‖ptSum η P ξ‖^2` satisfies the Gaussian-decoupled bound. -/
lemma integral_annulus_ptSum_sq_le {d η K_P ρ : ℝ}
    (hd2 : d ≤ 2) (hη : 0 < η) (hρ : 0 < ρ)
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hKT : Metric.IsKatzTaoSet η d K_P (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | ρ ≤ ‖ξ‖ ∧ ‖ξ‖ < 2 * ρ}, ‖ptSum η P ξ‖ ^ 2 ≤
      3 * Real.exp (4 * π) * K_P * η ^ 4 * ρ ^ 2 * Real.exp (-2 * π * η ^ 2 * ρ ^ 2) *
        (max η ρ⁻¹ / η) ^ d * (P.card : ℝ) := by
  set A : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ρ ≤ ‖ξ‖ ∧ ‖ξ‖ < 2 * ρ}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  let S : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun ξ ↦ ∑ p ∈ P, cexp (((-2 * π * ⟪p, ξ⟫_ℝ : ℝ) : ℂ) * I)
  have hpt_eq : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ‖ptSum η P ξ‖ ^ 2 = η ^ 4 * Real.exp (-2 * π * η ^ 2 * ‖ξ‖ ^ 2) * ‖S ξ‖ ^ 2 := fun ξ ↦ by
    have hfac : ptSum η P ξ = ((η ^ 2 * Real.exp (-π * η ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * S ξ := by
      simp only [ptSum, S, Finset.mul_sum]
    rw [hfac, norm_mul, mul_pow, Complex.norm_of_nonneg (by positivity), mul_pow,
      ← Real.exp_nat_mul]
    congr 1; ring_nf
  have hdom : ∀ ξ ∈ A, ‖ptSum η P ξ‖ ^ 2 ≤
      η ^ 4 * Real.exp (-2 * π * η ^ 2 * ρ ^ 2) * Real.exp (4 * π) *
        (Real.exp (-π * ‖ξ‖ ^ 2 / ρ ^ 2) * ‖S ξ‖ ^ 2) := by
    intro ξ ⟨hlo, hhi⟩
    rw [hpt_eq ξ]
    have h1 : Real.exp (-2 * π * η ^ 2 * ‖ξ‖ ^ 2) ≤ Real.exp (-2 * π * η ^ 2 * ρ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hsq : ρ ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hρ.le hlo 2
      have hpos : 0 ≤ 2 * π * η ^ 2 := by positivity
      nlinarith
    have h2 : 1 ≤ Real.exp (4 * π) * Real.exp (-π * ‖ξ‖ ^ 2 / ρ ^ 2) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have hsq : ‖ξ‖ ^ 2 / ρ ^ 2 ≤ 4 :=
        (div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg ξ])
      have hdiv : -π * ‖ξ‖ ^ 2 / ρ ^ 2 = -(π * (‖ξ‖ ^ 2 / ρ ^ 2)) := by ring
      nlinarith [Real.pi_pos]
    calc η ^ 4 * Real.exp (-2 * π * η ^ 2 * ‖ξ‖ ^ 2) * ‖S ξ‖ ^ 2
        ≤ η ^ 4 * Real.exp (-2 * π * η ^ 2 * ρ ^ 2) * ‖S ξ‖ ^ 2 := by gcongr
      _ ≤ η ^ 4 * Real.exp (-2 * π * η ^ 2 * ρ ^ 2) * ‖S ξ‖ ^ 2 *
            (Real.exp (4 * π) * Real.exp (-π * ‖ξ‖ ^ 2 / ρ ^ 2)) :=
          le_mul_of_one_le_right (by positivity) h2
      _ = η ^ 4 * Real.exp (-2 * π * η ^ 2 * ρ ^ 2) * Real.exp (4 * π) *
            (Real.exp (-π * ‖ξ‖ ^ 2 / ρ ^ 2) * ‖S ξ‖ ^ 2) := by ring
  obtain ⟨hreal_int, hreal_val⟩ := integral_exp_neg_div_sq_mul_expSum_sq hρ P
  set s : ℝ := max η ρ⁻¹
  have hηs : η ≤ s := le_max_left _ _
  have hρs : ρ⁻¹ ≤ s := le_max_right _ _
  have hs_pos : 0 < s := hη.trans_le hηs
  have hinner_le : ∀ p ∈ P, ∑ p' ∈ P, Real.exp (-π * ρ ^ 2 * dist p p' ^ 2) ≤
      3 * K_P * (s / η) ^ d := by
    intro p _
    have hpt : ∀ p' ∈ P, Real.exp (-π * ρ ^ 2 * dist p p' ^ 2) ≤
        Real.exp (-π * (dist p' p / s) ^ 2) := fun p' _ ↦ by
      rw [dist_comm]
      apply Real.exp_le_exp.mpr
      have hdiv : dist p' p / s ≤ ρ * dist p' p := by
        rw [div_le_iff₀ hs_pos]
        calc dist p' p = ρ * dist p' p * ρ⁻¹ := by field_simp [hρ.ne']
          _ ≤ ρ * dist p' p * s := mul_le_mul_of_nonneg_left hρs (by positivity)
      have hsq : (dist p' p / s) ^ 2 ≤ ρ ^ 2 * dist p' p ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hdiv 2
      nlinarith [Real.pi_pos]
    calc ∑ p' ∈ P, Real.exp (-π * ρ ^ 2 * dist p p' ^ 2)
        ≤ ∑ p' ∈ P, Real.exp (-π * (dist p' p / s) ^ 2) := Finset.sum_le_sum hpt
      _ ≤ (1 + 16 / π ^ 2) * K_P * (s / η) ^ d :=
          sum_exp_neg_div_sq_le_of_isKatzTaoSet hd2 hη hηs Real.pi_pos hKT p
      _ ≤ 3 * K_P * (s / η) ^ d := by
          have hpi : 1 + 16 / π ^ 2 ≤ 3 := by
            have h3 : (3 : ℝ) < π := Real.pi_gt_three
            have h9 : (9 : ℝ) ≤ π ^ 2 := by nlinarith
            have : 16 / π ^ 2 ≤ 16 / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h9
            linarith
          have hK0 : 0 ≤ K_P := by
            have h0 := hKT.ncard_inter_closedBall_le 0 le_rfl
            rw [div_self hη.ne', Real.one_rpow, mul_one] at h0
            exact (Nat.cast_nonneg _).trans h0
          gcongr
  have hint_lhs : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ptSum η P ξ‖ ^ 2) A := by
    have hmaj := hreal_int.const_mul
      (η ^ 4 * Real.exp (-2 * π * η ^ 2 * ρ ^ 2) * Real.exp (4 * π))
    refine Integrable.mono' hmaj.integrableOn
      ((continuous_ptSum η P).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA_meas] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdom ξ hξ
  calc ∫ ξ in A, ‖ptSum η P ξ‖ ^ 2
      ≤ ∫ ξ in A, η ^ 4 * Real.exp (-2 * π * η ^ 2 * ρ ^ 2) * Real.exp (4 * π) *
          (Real.exp (-π * ‖ξ‖ ^ 2 / ρ ^ 2) * ‖S ξ‖ ^ 2) :=
        setIntegral_mono_on hint_lhs (hreal_int.const_mul _).integrableOn hA_meas hdom
    _ ≤ ∫ ξ : EuclideanSpace ℝ (Fin 2),
          η ^ 4 * Real.exp (-2 * π * η ^ 2 * ρ ^ 2) * Real.exp (4 * π) *
            (Real.exp (-π * ‖ξ‖ ^ 2 / ρ ^ 2) * ‖S ξ‖ ^ 2) :=
        setIntegral_le_integral (hreal_int.const_mul _)
          (Filter.Eventually.of_forall fun ξ ↦ by positivity)
    _ = η ^ 4 * Real.exp (-2 * π * η ^ 2 * ρ ^ 2) * Real.exp (4 * π) *
          (ρ ^ 2 * ∑ p ∈ P, ∑ p' ∈ P, Real.exp (-π * ρ ^ 2 * dist p p' ^ 2)) := by
        rw [integral_const_mul, hreal_val]
    _ ≤ η ^ 4 * Real.exp (-2 * π * η ^ 2 * ρ ^ 2) * Real.exp (4 * π) *
          (ρ ^ 2 * ∑ _p ∈ P, 3 * K_P * (s / η) ^ d) := by
        gcongr with p hp
        exact hinner_le p hp
    _ = 3 * Real.exp (4 * π) * K_P * η ^ 4 * ρ ^ 2 * Real.exp (-2 * π * η ^ 2 * ρ ^ 2) *
          (s / η) ^ d * (P.card : ℝ) := by simp; ring

/-! ### Step 5: Annulus $L^2$ bound for `tubeSum` via slope-bin decoupling -/

/-- Weighted tube wave packet in slope bin centered at `m0` with radial Gaussian cutoff at scale
`ρ`. -/
private noncomputable def binTubePsi (η ρ m0 : ℝ) (ℓ ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((Real.exp (π * ⟪ξ, slopeU m0⟫_ℝ ^ 2 - 2 * π * ‖ξ‖ ^ 2 / ρ ^ 2) : ℝ) : ℂ) *
    tubeHat η ℓ ξ

private lemma binTubePsi_mul_conj_slopeRot (η ρ m0 : ℝ) (ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin 2))
    (q : ℝ × ℝ) :
    binTubePsi η ρ m0 ℓ₁ (slopeRot m0 (planePairEquiv.symm q)) *
        starRingEnd ℂ (binTubePsi η ρ m0 ℓ₂ (slopeRot m0 (planePairEquiv.symm q))) =
      let α₁ := ⟪slopeU m0, slopeU (ℓ₁ 0)⟫_ℝ
      let β₁ := ⟪slopeV m0, slopeU (ℓ₁ 0)⟫_ℝ
      let α₂ := ⟪slopeU m0, slopeU (ℓ₂ 0)⟫_ℝ
      let β₂ := ⟪slopeV m0, slopeU (ℓ₂ 0)⟫_ℝ
      let a := 16 * π * (α₁ ^ 2 + α₂ ^ 2) + π * η ^ 2 * (β₁ ^ 2 + β₂ ^ 2) +
          4 * π / ρ ^ 2 - 2 * π
      let b := (16 * π - π * η ^ 2) * (α₁ * β₁ + α₂ * β₂)
      let c := 16 * π * (β₁ ^ 2 + β₂ ^ 2) + π * η ^ 2 * (α₁ ^ 2 + α₂ ^ 2) + 4 * π / ρ ^ 2
      let ys := -2 * π * ⟪slopeBase (ℓ₁ 1) - slopeBase (ℓ₂ 1), slopeU m0⟫_ℝ
      let yt := -2 * π * ⟪slopeBase (ℓ₁ 1) - slopeBase (ℓ₂ 1), slopeV m0⟫_ℝ
      ((16 * η ^ 2 : ℝ) : ℂ) *
        cexp (-((a * q.1 ^ 2 + 2 * b * q.1 * q.2 + c * q.2 ^ 2 : ℝ) : ℂ) +
          (((ys * q.1 + yt * q.2 : ℝ) : ℂ) * I)) := by
  set ξ := slopeRot m0 (planePairEquiv.symm q)
  have hnorm : ‖ξ‖ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    rw [LinearIsometryEquiv.norm_map, norm_sq_plane_eq, planePairEquiv_symm_apply_zero,
      planePairEquiv_symm_apply_one]
  have hu0 : ⟪ξ, slopeU m0⟫_ℝ = q.1 := inner_slopeRot_u _ _
  have hu_of : ∀ m : ℝ,
      ⟪ξ, slopeU m⟫_ℝ = ⟪slopeU m0, slopeU m⟫_ℝ * q.1 + ⟪slopeV m0, slopeU m⟫_ℝ * q.2 := by
    intro m
    rw [real_inner_comm, inner_slopeRot_eq m0 (planePairEquiv.symm q) (slopeU m),
      real_inner_comm (slopeU m) (slopeU m0), real_inner_comm (slopeU m) (slopeV m0),
      planePairEquiv_symm_apply_zero, planePairEquiv_symm_apply_one]
  have hv_sq_of : ∀ m : ℝ,
      ⟪ξ, slopeV m⟫_ℝ ^ 2 =
        ⟪slopeV m0, slopeU m⟫_ℝ ^ 2 * q.1 ^ 2 -
          2 * ⟪slopeU m0, slopeU m⟫_ℝ * ⟪slopeV m0, slopeU m⟫_ℝ * q.1 * q.2 +
          ⟪slopeU m0, slopeU m⟫_ℝ ^ 2 * q.2 ^ 2 := by
    intro m
    have hsum : ⟪ξ, slopeU m⟫_ℝ ^ 2 + ⟪ξ, slopeV m⟫_ℝ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
      rw [inner_slopeU_sq_add_v_sq, hnorm]
    have hunit : ⟪slopeU m0, slopeU m⟫_ℝ ^ 2 + ⟪slopeV m0, slopeU m⟫_ℝ ^ 2 = 1 :=
      inner_slopeU_slopeU_sq_add_v_sq m0 m
    rw [hu_of m] at hsum
    nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  have hdiff : ⟪slopeBase (ℓ₁ 1), ξ⟫_ℝ - ⟪slopeBase (ℓ₂ 1), ξ⟫_ℝ =
      ⟪slopeBase (ℓ₁ 1) - slopeBase (ℓ₂ 1), slopeU m0⟫_ℝ * q.1 +
        ⟪slopeBase (ℓ₁ 1) - slopeBase (ℓ₂ 1), slopeV m0⟫_ℝ * q.2 := by
    rw [← inner_sub_left]; exact inner_slopeRot_eq m0 (planePairEquiv.symm q) _
  dsimp only
  simp only [binTubePsi, tubeHat, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, hnorm, hu0]
  set E1 : ℝ := π * q.1 ^ 2 - 2 * π * (q.1 ^ 2 + q.2 ^ 2) / ρ ^ 2
  set E2 : ℝ := -16 * π * ⟪ξ, slopeU (ℓ₁ 0)⟫_ℝ ^ 2 - π * η ^ 2 * ⟪ξ, slopeV (ℓ₁ 0)⟫_ℝ ^ 2
  set E3 : ℝ := -16 * π * ⟪ξ, slopeU (ℓ₂ 0)⟫_ℝ ^ 2 - π * η ^ 2 * ⟪ξ, slopeV (ℓ₂ 0)⟫_ℝ ^ 2
  have hre_comb :
      ((Real.exp E1 : ℝ) : ℂ) * (((4 * η * Real.exp E2 : ℝ) : ℂ) *
        cexp (((-2 * π * ⟪slopeBase (ℓ₁ 1), ξ⟫_ℝ : ℝ) : ℂ) * I)) *
      (((Real.exp E1 : ℝ) : ℂ) * (((4 * η * Real.exp E3 : ℝ) : ℂ) *
        cexp (((-2 * π * ⟪slopeBase (ℓ₂ 1), ξ⟫_ℝ : ℝ) : ℂ) * -I))) =
      ((16 * η ^ 2 : ℝ) : ℂ) *
        ((((Real.exp E1 * Real.exp E2) * (Real.exp E1 * Real.exp E3) : ℝ) : ℂ) *
          (cexp (((-2 * π * ⟪slopeBase (ℓ₁ 1), ξ⟫_ℝ : ℝ) : ℂ) * I) *
            cexp (((-2 * π * ⟪slopeBase (ℓ₂ 1), ξ⟫_ℝ : ℝ) : ℂ) * -I))) := by
    push_cast; ring
  rw [hre_comb]; congr 1
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  have hreal_exp : (E1 + E2) + (E1 + E3) =
      -((16 * π * (⟪slopeU m0, slopeU (ℓ₁ 0)⟫_ℝ ^ 2 + ⟪slopeU m0, slopeU (ℓ₂ 0)⟫_ℝ ^ 2) +
          π * η ^ 2 * (⟪slopeV m0, slopeU (ℓ₁ 0)⟫_ℝ ^ 2 + ⟪slopeV m0, slopeU (ℓ₂ 0)⟫_ℝ ^ 2) +
          4 * π / ρ ^ 2 - 2 * π) * q.1 ^ 2 +
        2 * ((16 * π - π * η ^ 2) *
          (⟪slopeU m0, slopeU (ℓ₁ 0)⟫_ℝ * ⟪slopeV m0, slopeU (ℓ₁ 0)⟫_ℝ +
            ⟪slopeU m0, slopeU (ℓ₂ 0)⟫_ℝ * ⟪slopeV m0, slopeU (ℓ₂ 0)⟫_ℝ)) * q.1 * q.2 +
        (16 * π * (⟪slopeV m0, slopeU (ℓ₁ 0)⟫_ℝ ^ 2 + ⟪slopeV m0, slopeU (ℓ₂ 0)⟫_ℝ ^ 2) +
          π * η ^ 2 * (⟪slopeU m0, slopeU (ℓ₁ 0)⟫_ℝ ^ 2 + ⟪slopeU m0, slopeU (ℓ₂ 0)⟫_ℝ ^ 2) +
          4 * π / ρ ^ 2) * q.2 ^ 2) := by
    simp only [E1, E2, E3, hu_of (ℓ₁ 0), hu_of (ℓ₂ 0), hv_sq_of (ℓ₁ 0), hv_sq_of (ℓ₂ 0)]
    ring
  have him_real : (-2 * π * ⟪slopeBase (ℓ₁ 1), ξ⟫_ℝ) - (-2 * π * ⟪slopeBase (ℓ₂ 1), ξ⟫_ℝ) =
      (-2 * π * ⟪slopeBase (ℓ₁ 1) - slopeBase (ℓ₂ 1), slopeU m0⟫_ℝ) * q.1 +
        (-2 * π * ⟪slopeBase (ℓ₁ 1) - slopeBase (ℓ₂ 1), slopeV m0⟫_ℝ) * q.2 := by
    have : (-2 * π * ⟪slopeBase (ℓ₁ 1), ξ⟫_ℝ) - (-2 * π * ⟪slopeBase (ℓ₂ 1), ξ⟫_ℝ) =
        -2 * π * (⟪slopeBase (ℓ₁ 1), ξ⟫_ℝ - ⟪slopeBase (ℓ₂ 1), ξ⟫_ℝ) := by ring
    rw [this, hdiff]; ring
  have him : ((-2 * π * ⟪slopeBase (ℓ₁ 1), ξ⟫_ℝ : ℝ) : ℂ) * I +
      ((-2 * π * ⟪slopeBase (ℓ₂ 1), ξ⟫_ℝ : ℝ) : ℂ) * -I =
      ((((-2 * π * ⟪slopeBase (ℓ₁ 1) - slopeBase (ℓ₂ 1), slopeU m0⟫_ℝ) * q.1 +
        (-2 * π * ⟪slopeBase (ℓ₁ 1) - slopeBase (ℓ₂ 1), slopeV m0⟫_ℝ) * q.2 : ℝ) : ℂ) * I) := by
    rw [mul_neg, ← sub_eq_add_neg, ← sub_mul, ← Complex.ofReal_sub, him_real]
  rw [hreal_exp, Complex.ofReal_neg, add_assoc, him]

/-- Auxiliary algebraic bounds on the quadratic-form coefficients `(a, b, c, Δ)` of
`binTubePsi_mul_conj_slopeRot` for two tubes in the same slope bin `|ℓ_i 0 - m0| ≤ 1 / (2ρ)`. -/
private lemma binTubePsi_quad_bounds {η ρ α₁ β₁ α₂ β₂ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hρ : 1 ≤ ρ)
    (hu1 : α₁ ^ 2 + β₁ ^ 2 = 1) (hu2 : α₂ ^ 2 + β₂ ^ 2 = 1)
    (hβ1_abs : |β₁| ≤ 1 / (2 * ρ)) (hβ2_abs : |β₂| ≤ 1 / (2 * ρ)) :
    let a := 16 * π * (α₁ ^ 2 + α₂ ^ 2) + π * η ^ 2 * (β₁ ^ 2 + β₂ ^ 2) +
      4 * π / ρ ^ 2 - 2 * π
    let b := (16 * π - π * η ^ 2) * (α₁ * β₁ + α₂ * β₂)
    let c := 16 * π * (β₁ ^ 2 + β₂ ^ 2) + π * η ^ 2 * (α₁ ^ 2 + α₂ ^ 2) + 4 * π / ρ ^ 2
    let Δ := c - b ^ 2 / a
    let s := max η ρ⁻¹
    22 * π ≤ a ∧ |b| ≤ 16 * π ∧ π * s ^ 2 ≤ Δ ∧ Δ ≤ 14 * π * s ^ 2 := by
  intro a b c Δ s
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hβ1_sq : β₁ ^ 2 ≤ 1 / (4 * ρ ^ 2) := by
    have := pow_le_pow_left₀ (abs_nonneg β₁) hβ1_abs 2
    rw [sq_abs] at this; convert this using 1; ring
  have hβ2_sq : β₂ ^ 2 ≤ 1 / (4 * ρ ^ 2) := by
    have := pow_le_pow_left₀ (abs_nonneg β₂) hβ2_abs 2
    rw [sq_abs] at this; convert this using 1; ring
  have hβ_sum : β₁ ^ 2 + β₂ ^ 2 ≤ 1 / (2 * ρ ^ 2) := by
    have hhalf : 1 / (4 * ρ ^ 2) + 1 / (4 * ρ ^ 2) = 1 / (2 * ρ ^ 2) := by ring
    linarith
  have hβ1_q : β₁ ^ 2 ≤ 1 / 4 := hβ1_sq.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 ≤ ρ ^ 2 := by nlinarith
    linarith)
  have hβ2_q : β₂ ^ 2 ≤ 1 / 4 := hβ2_sq.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 ≤ ρ ^ 2 := by nlinarith
    linarith)
  have hα_lo : (3 / 2 : ℝ) ≤ α₁ ^ 2 + α₂ ^ 2 := by linarith
  have hα_hi : α₁ ^ 2 + α₂ ^ 2 ≤ 2 := by linarith [sq_nonneg β₁, sq_nonneg β₂]
  have hηsq : η ^ 2 ≤ 1 := by
    have := mul_le_mul hη1.le hη1.le hη0.le zero_le_one
    linarith [sq η]
  have h24 : 24 * π ≤ 16 * π * (α₁ ^ 2 + α₂ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hα_lo (show (0 : ℝ) ≤ 16 * π by positivity)
    linarith
  have ha_ge : 22 * π ≤ a := by
    have h1 : 0 ≤ π * η ^ 2 * (β₁ ^ 2 + β₂ ^ 2) := by positivity
    have h2 : 0 ≤ 4 * π / ρ ^ 2 := by positivity
    dsimp only [a]; linarith
  have ha_pos : 0 < a := by linarith [Real.pi_pos]
  have ha_ge_frac : (11 / 12) * (16 * π * (α₁ ^ 2 + α₂ ^ 2)) ≤ a := by
    have h1 : 0 ≤ π * η ^ 2 * (β₁ ^ 2 + β₂ ^ 2) := by positivity
    have h2 : 0 ≤ 4 * π / ρ ^ 2 := by positivity
    dsimp only [a]; linarith
  have hb_abs : |b| ≤ 16 * π := by
    have h1 : |α₁| ≤ 1 := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg β₁])
    have h2 : |α₂| ≤ 1 := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg β₂])
    have hβ1_half : |β₁| ≤ 1 / 2 := hβ1_abs.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hβ2_half : |β₂| ≤ 1 / 2 := hβ2_abs.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hab : |α₁ * β₁ + α₂ * β₂| ≤ 1 := by
      calc |α₁ * β₁ + α₂ * β₂| ≤ |α₁ * β₁| + |α₂ * β₂| := abs_add_le _ _
        _ = |α₁| * |β₁| + |α₂| * |β₂| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (1 / 2) + 1 * (1 / 2) :=
            add_le_add (mul_le_mul h1 hβ1_half (abs_nonneg _) zero_le_one)
              (mul_le_mul h2 hβ2_half (abs_nonneg _) zero_le_one)
        _ = 1 := by norm_num
    have hcoef : |16 * π - π * η ^ 2| ≤ 16 * π := by
      have hpi_η : π * η ^ 2 ≤ π := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hηsq Real.pi_pos.le
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      exact sub_le_self _ (by positivity)
    dsimp only [b]; rw [abs_mul]
    calc |16 * π - π * η ^ 2| * |α₁ * β₁ + α₂ * β₂| ≤ (16 * π) * 1 :=
          mul_le_mul hcoef hab (abs_nonneg _) (by positivity)
      _ = 16 * π := mul_one _
  have hb_div_a : b ^ 2 / a ≤ (12 / 11) * (16 * π * (β₁ ^ 2 + β₂ ^ 2)) := by
    have hcs : (α₁ * β₁ + α₂ * β₂) ^ 2 ≤ (α₁ ^ 2 + α₂ ^ 2) * (β₁ ^ 2 + β₂ ^ 2) := by
      have hsq : 0 ≤ (α₁ * β₂ - α₂ * β₁) ^ 2 := sq_nonneg _
      have hid : (α₁ ^ 2 + α₂ ^ 2) * (β₁ ^ 2 + β₂ ^ 2) - (α₁ * β₁ + α₂ * β₂) ^ 2 =
          (α₁ * β₂ - α₂ * β₁) ^ 2 := by ring
      linarith
    have hc1 : (16 * π - π * η ^ 2) ^ 2 ≤ (16 * π) ^ 2 := by
      have hpi_η : π * η ^ 2 ≤ π := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hηsq Real.pi_pos.le
      exact pow_le_pow_left₀ (by linarith [Real.pi_pos]) (sub_le_self _ (by positivity)) 2
    rw [div_le_iff₀ ha_pos]
    calc b ^ 2 = (16 * π - π * η ^ 2) ^ 2 * (α₁ * β₁ + α₂ * β₂) ^ 2 := by ring
      _ ≤ (16 * π) ^ 2 * ((α₁ ^ 2 + α₂ ^ 2) * (β₁ ^ 2 + β₂ ^ 2)) :=
          mul_le_mul hc1 hcs (sq_nonneg _) (by positivity)
      _ = (12 / 11) * (16 * π * (β₁ ^ 2 + β₂ ^ 2)) *
            ((11 / 12) * (16 * π * (α₁ ^ 2 + α₂ ^ 2))) := by ring
      _ ≤ (12 / 11) * (16 * π * (β₁ ^ 2 + β₂ ^ 2)) * a :=
          mul_le_mul_of_nonneg_left ha_ge_frac (by positivity)
  have hΔ_ge : 3 * π / ρ ^ 2 + π * η ^ 2 ≤ Δ := by
    have hloss : (1 / 11) * (16 * π * (β₁ ^ 2 + β₂ ^ 2)) ≤ 8 * π / (11 * ρ ^ 2) := by
      have : 16 * π * (β₁ ^ 2 + β₂ ^ 2) ≤ 16 * π * (1 / (2 * ρ ^ 2)) :=
        mul_le_mul_of_nonneg_left hβ_sum (by positivity)
      have hring : (1 / 11) * (16 * π * (1 / (2 * ρ ^ 2))) = 8 * π / (11 * ρ ^ 2) := by ring
      linarith
    have hα_term : (3 / 2) * π * η ^ 2 ≤ π * η ^ 2 * (α₁ ^ 2 + α₂ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hα_lo (show (0 : ℝ) ≤ π * η ^ 2 by positivity)
      linarith
    have hfrac : 3 * π / ρ ^ 2 ≤ 4 * π / ρ ^ 2 - 8 * π / (11 * ρ ^ 2) := by
      have : 0 < π / ρ ^ 2 := by positivity
      have hring : 4 * π / ρ ^ 2 - 8 * π / (11 * ρ ^ 2) - 3 * π / ρ ^ 2 =
          3 / 11 * (π / ρ ^ 2) := by ring
      linarith
    have hpiη_nn : 0 ≤ π * η ^ 2 := by positivity
    dsimp only [Δ, c]; linarith
  have hs_sq : s ^ 2 ≤ ρ⁻¹ ^ 2 + η ^ 2 := by
    dsimp only [s]
    rcases le_total η ρ⁻¹ with hle | hle
    · rw [max_eq_right hle]; linarith [sq_nonneg η]
    · rw [max_eq_left hle]; linarith [sq_nonneg ρ⁻¹]
  have hΔ_s : π * s ^ 2 ≤ Δ := by
    have hinv : ρ⁻¹ ^ 2 = 1 / ρ ^ 2 := by rw [inv_pow, one_div]
    have hpos : 0 < π / ρ ^ 2 := by positivity
    have h1 : π * (ρ⁻¹ ^ 2 + η ^ 2) ≤ 3 * π / ρ ^ 2 + π * η ^ 2 := by
      rw [hinv]
      have hring : 3 * π / ρ ^ 2 + π * η ^ 2 - π * (1 / ρ ^ 2 + η ^ 2) =
          2 * (π / ρ ^ 2) := by ring
      linarith
    have h2 : π * s ^ 2 ≤ π * (ρ⁻¹ ^ 2 + η ^ 2) :=
      mul_le_mul_of_nonneg_left hs_sq Real.pi_pos.le
    linarith
  have hΔ_hi : Δ ≤ 14 * π * s ^ 2 := by
    have hΔ_le_c : Δ ≤ c := sub_le_self c (div_nonneg (sq_nonneg b) ha_pos.le)
    have hinv : 1 / ρ ^ 2 ≤ s ^ 2 := by
      rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
    have hηs : η ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hη0.le (le_max_left _ _) 2
    have hc1 : 16 * π * (β₁ ^ 2 + β₂ ^ 2) ≤ 8 * π * s ^ 2 := by
      calc 16 * π * (β₁ ^ 2 + β₂ ^ 2) ≤ 16 * π * (1 / (2 * ρ ^ 2)) :=
            mul_le_mul_of_nonneg_left hβ_sum (by positivity)
        _ = 8 * π * (1 / ρ ^ 2) := by ring
        _ ≤ 8 * π * s ^ 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
    have hc2 : π * η ^ 2 * (α₁ ^ 2 + α₂ ^ 2) ≤ 2 * π * s ^ 2 := by
      calc π * η ^ 2 * (α₁ ^ 2 + α₂ ^ 2) ≤ π * η ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left hα_hi (by positivity)
        _ = 2 * π * η ^ 2 := by ring
        _ ≤ 2 * π * s ^ 2 := mul_le_mul_of_nonneg_left hηs (by positivity)
    have hc3 : 4 * π / ρ ^ 2 ≤ 4 * π * s ^ 2 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
    dsimp only [c] at hΔ_le_c; linarith
  exact ⟨ha_ge, hb_abs, hΔ_s, hΔ_hi⟩

/-- Pairwise overlap bound for two tubes in the same slope bin `|ℓ_i 0 - m0| ≤ 1 / (2ρ)`:
integrability and real-valued Gaussian decay in `|ℓ₁ 1 - ℓ₂ 1| / max η ρ⁻¹`. -/
private lemma binTubePsi_pair_integral_bound {η ρ m0 : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hρ : 1 ≤ ρ) (hm0 : |m0| ≤ 1)
    {ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin 2)}
    (h1 : |ℓ₁ 0 - m0| ≤ 1 / (2 * ρ)) (h2 : |ℓ₂ 0 - m0| ≤ 1 / (2 * ρ)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        binTubePsi η ρ m0 ℓ₁ ξ * starRingEnd ℂ (binTubePsi η ρ m0 ℓ₂ ξ)) ∧
      (∫ ξ : EuclideanSpace ℝ (Fin 2),
          binTubePsi η ρ m0 ℓ₁ ξ * starRingEnd ℂ (binTubePsi η ρ m0 ℓ₂ ξ)).re ≤
        4 * η ^ 2 / max η ρ⁻¹ *
          Real.exp (-(1 / 150) * (|ℓ₁ 1 - ℓ₂ 1| / max η ρ⁻¹) ^ 2) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hβ_le : ∀ m : ℝ, |m - m0| ≤ 1 / (2 * ρ) →
      |⟪slopeV m0, slopeU m⟫_ℝ| ≤ 1 / (2 * ρ) := fun m hm ↦ by
    rw [inner_slopeV_slopeU, abs_div,
      abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))]
    have hden1 : 1 ≤ √(1 + m0 ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg m0])
    have hden2 : 1 ≤ √(1 + m ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg m])
    have hden : 1 ≤ √(1 + m0 ^ 2) * √(1 + m ^ 2) := by
      simpa only [one_mul] using mul_le_mul hden1 hden2 zero_le_one (zero_le_one.trans hden1)
    exact (div_le_self (abs_nonneg _) hden).trans hm
  set α₁ : ℝ := ⟪slopeU m0, slopeU (ℓ₁ 0)⟫_ℝ
  set β₁ : ℝ := ⟪slopeV m0, slopeU (ℓ₁ 0)⟫_ℝ
  set α₂ : ℝ := ⟪slopeU m0, slopeU (ℓ₂ 0)⟫_ℝ
  set β₂ : ℝ := ⟪slopeV m0, slopeU (ℓ₂ 0)⟫_ℝ
  set a : ℝ := 16 * π * (α₁ ^ 2 + α₂ ^ 2) + π * η ^ 2 * (β₁ ^ 2 + β₂ ^ 2) +
      4 * π / ρ ^ 2 - 2 * π
  set b : ℝ := (16 * π - π * η ^ 2) * (α₁ * β₁ + α₂ * β₂)
  set c : ℝ := 16 * π * (β₁ ^ 2 + β₂ ^ 2) + π * η ^ 2 * (α₁ ^ 2 + α₂ ^ 2) + 4 * π / ρ ^ 2
  set Δ : ℝ := c - b ^ 2 / a
  set s : ℝ := max η ρ⁻¹
  obtain ⟨ha_ge, hb_abs, hΔ_s, hΔ_hi⟩ :=
    binTubePsi_quad_bounds hη0 hη1 hρ (inner_slopeU_slopeU_sq_add_v_sq m0 (ℓ₁ 0))
      (inner_slopeU_slopeU_sq_add_v_sq m0 (ℓ₂ 0)) (hβ_le _ h1) (hβ_le _ h2)
  have hs_pos : 0 < s := hη0.trans_le (le_max_left _ _)
  have ha_pos : 0 < a := by linarith [Real.pi_pos]
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_s
  set ys : ℝ := -2 * π * ⟪slopeBase (ℓ₁ 1) - slopeBase (ℓ₂ 1), slopeU m0⟫_ℝ
  set yt : ℝ := -2 * π * ⟪slopeBase (ℓ₁ 1) - slopeBase (ℓ₂ 1), slopeV m0⟫_ℝ
  have hEq_rot : (fun q : ℝ × ℝ ↦
      binTubePsi η ρ m0 ℓ₁ (slopeRot m0 (planePairEquiv.symm q)) *
        starRingEnd ℂ (binTubePsi η ρ m0 ℓ₂ (slopeRot m0 (planePairEquiv.symm q)))) =
      fun q : ℝ × ℝ ↦ ((16 * η ^ 2 : ℝ) : ℂ) *
        cexp (-((a * q.1 ^ 2 + 2 * b * q.1 * q.2 + c * q.2 ^ 2 : ℝ) : ℂ) +
          (((ys * q.1 + yt * q.2 : ℝ) : ℂ) * I)) :=
    funext (binTubePsi_mul_conj_slopeRot η ρ m0 ℓ₁ ℓ₂)
  refine ⟨?_, ?_⟩
  · rw [integrable_comp_slopeRot_planePair m0, hEq_rot]
    exact (integrable_cexp_quad2d ha_pos hΔ_pos ys yt).const_mul _
  · rw [slopeRot_symm_planePair_integral m0, hEq_rot, integral_const_mul,
      integral_cexp_quad2d ha_pos hΔ_pos ys yt, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsqrt_ge : 4 * π * s ≤ √(a * Δ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hprod : (22 * π) * (π * s ^ 2) ≤ a * Δ :=
        mul_le_mul ha_ge hΔ_s (by positivity) ha_pos.le
      have hps : 0 ≤ π ^ 2 * s ^ 2 := by positivity
      have hring : (4 * π * s) ^ 2 = 16 * (π ^ 2 * s ^ 2) := by ring
      have hring2 : (22 * π) * (π * s ^ 2) = 22 * (π ^ 2 * s ^ 2) := by ring
      linarith
    have hpre : 16 * η ^ 2 * (π / √(a * Δ)) ≤ 4 * η ^ 2 / s := by
      have hdiv : π / √(a * Δ) ≤ 1 / (4 * s) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos ha_pos hΔ_pos)) (by positivity)]
        linarith
      calc 16 * η ^ 2 * (π / √(a * Δ)) ≤ 16 * η ^ 2 * (1 / (4 * s)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 4 * η ^ 2 / s := by field_simp [hs_pos.ne']; ring
    have hba_le : |b / a| ≤ 8 / 11 := by
      rw [abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos]; linarith
    have hys_eq : ys = -2 * π * ((ℓ₁ 1 - ℓ₂ 1) * (m0 / √(1 + m0 ^ 2))) := by
      dsimp only [ys]; rw [inner_plane_eq]
      change -2 * π * ((0 - 0) * (1 / √(1 + m0 ^ 2)) + (ℓ₁ 1 - ℓ₂ 1) * (m0 / √(1 + m0 ^ 2))) = _
      ring
    have hyt_eq : yt = -2 * π * ((ℓ₁ 1 - ℓ₂ 1) * (1 / √(1 + m0 ^ 2))) := by
      dsimp only [yt]; rw [inner_plane_eq]
      change -2 * π * ((0 - 0) * (-m0 / √(1 + m0 ^ 2)) + (ℓ₁ 1 - ℓ₂ 1) * (1 / √(1 + m0 ^ 2))) = _
      ring
    have hys_le_yt : |ys| ≤ |yt| := by
      simp only [hys_eq, hyt_eq, abs_mul, abs_div, abs_neg, abs_one]
      have h1 : |m0| / |√(1 + m0 ^ 2)| ≤ 1 / |√(1 + m0 ^ 2)| :=
        div_le_div_of_nonneg_right hm0 (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (by positivity)
    have hyt_ge : √2 * π * |ℓ₁ 1 - ℓ₂ 1| ≤ |yt| := by
      simp only [hyt_eq, abs_mul, abs_div, abs_neg, abs_one,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num), abs_of_pos Real.pi_pos,
        abs_of_pos (Real.sqrt_pos.mpr (show 0 < 1 + m0 ^ 2 by positivity))]
      have hm2 : 1 + m0 ^ 2 ≤ 2 := by
        have hsq : m0 ^ 2 ≤ 1 := by
          simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg m0) hm0 2
        linarith
      have hinv : 1 / √2 ≤ 1 / √(1 + m0 ^ 2) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hm2)
      calc √2 * π * |ℓ₁ 1 - ℓ₂ 1| = 2 * π * (|ℓ₁ 1 - ℓ₂ 1| * (1 / √2)) := by
            have hrt2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
            field_simp [hrt2]
            rw [Real.sq_sqrt zero_le_two]; ring
        _ ≤ 2 * π * (|ℓ₁ 1 - ℓ₂ 1| * (1 / √(1 + m0 ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinv (abs_nonneg _)) (by positivity)
    have hcomb_ge : (3 * √2 * π / 11) * |ℓ₁ 1 - ℓ₂ 1| ≤ |yt - b / a * ys| := by
      have htri : |yt| - |b / a * ys| ≤ |yt - b / a * ys| := abs_sub_abs_le_abs_sub yt (b / a * ys)
      have hba_ys : |b / a * ys| ≤ (8 / 11) * |yt| := by
        rw [abs_mul]; exact mul_le_mul hba_le hys_le_yt (abs_nonneg _) (by norm_num)
      linarith
    have hexp : Real.exp (-ys ^ 2 / (4 * a) - (yt - b / a * ys) ^ 2 / (4 * Δ)) ≤
        Real.exp (-(1 / 150) * (|ℓ₁ 1 - ℓ₂ 1| / s) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hys_nn : 0 ≤ ys ^ 2 / (4 * a) := by positivity
      have hnum : (18 * π ^ 2 / 121) * |ℓ₁ 1 - ℓ₂ 1| ^ 2 ≤ (yt - b / a * ys) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hcomb_ge 2
        rw [sq_abs] at hsq
        have heq : (3 * √2 * π / 11 * |ℓ₁ 1 - ℓ₂ 1|) ^ 2 =
            (18 * π ^ 2 / 121) * |ℓ₁ 1 - ℓ₂ 1| ^ 2 := by
          ring_nf; rw [Real.sq_sqrt zero_le_two]; ring
        linarith
      have hquot : (1 / 150) * (|ℓ₁ 1 - ℓ₂ 1| / s) ^ 2 ≤ (yt - b / a * ys) ^ 2 / (4 * Δ) := by
        have h1 : (18 * π ^ 2 / 121) * |ℓ₁ 1 - ℓ₂ 1| ^ 2 / (56 * π * s ^ 2) ≤
            (yt - b / a * ys) ^ 2 / (4 * Δ) := by
          calc (18 * π ^ 2 / 121) * |ℓ₁ 1 - ℓ₂ 1| ^ 2 / (56 * π * s ^ 2)
              ≤ (18 * π ^ 2 / 121) * |ℓ₁ 1 - ℓ₂ 1| ^ 2 / (4 * Δ) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
            _ ≤ (yt - b / a * ys) ^ 2 / (4 * Δ) :=
                div_le_div_of_nonneg_right hnum (by positivity)
        have hconst : (1 / 150 : ℝ) * (|ℓ₁ 1 - ℓ₂ 1| / s) ^ 2 ≤
            (18 * π ^ 2 / 121) * |ℓ₁ 1 - ℓ₂ 1| ^ 2 / (56 * π * s ^ 2) := by
          have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
          have hsimp : (18 * π ^ 2 / 121) * |ℓ₁ 1 - ℓ₂ 1| ^ 2 / (56 * π * s ^ 2) =
              (9 * π / 3388) * (|ℓ₁ 1 - ℓ₂ 1| / s) ^ 2 := by
            field_simp [Real.pi_ne_zero, hs_pos.ne']; ring
          rw [hsimp]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        exact hconst.trans h1
      have hneg : -ys ^ 2 / (4 * a) = -(ys ^ 2 / (4 * a)) := by ring
      linarith
    rw [← mul_assoc]
    exact mul_le_mul hpre hexp (Real.exp_nonneg _) (by positivity)

private noncomputable def slopeBinIdx (M : ℕ) (hM : 0 < M) (ℓ : EuclideanSpace ℝ (Fin 2)) :
    Fin (2 * M) :=
  ⟨min (2 * M - 1) ⌊(ℓ 0 + 1) * (M : ℝ)⌋₊, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)⟩

private lemma abs_sub_slopeBinCenter_le {M : ℕ} (hM : 0 < M) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hM_lo : ρ ≤ (M : ℝ)) {ℓ : EuclideanSpace ℝ (Fin 2)}
    (hℓ : ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    |ℓ 0 - slopeBinCenter M (slopeBinIdx M hM ℓ)| ≤ 1 / (2 * ρ) := by
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hℓ1 : ‖ℓ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hℓ
  have hℓ0_abs : |ℓ 0| ≤ 1 :=
    (show |ℓ 0| ≤ ‖ℓ‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ℓ 0).trans hℓ1
  have hℓ0_lo : -1 ≤ ℓ 0 := (abs_le.mp hℓ0_abs).1
  have hℓ0_hi : ℓ 0 ≤ 1 := (abs_le.mp hℓ0_abs).2
  set j : Fin (2 * M) := slopeBinIdx M hM ℓ
  have hval : (j : ℕ) = min (2 * M - 1) ⌊(ℓ 0 + 1) * (M : ℝ)⌋₊ := rfl
  have hdiff_M : |ℓ 0 - slopeBinCenter M j| ≤ 1 / (2 * (M : ℝ)) := by
    have ht0 : 0 ≤ (ℓ 0 + 1) * (M : ℝ) := by nlinarith
    have ht_hi : (ℓ 0 + 1) * (M : ℝ) ≤ 2 * (M : ℝ) := by nlinarith
    rw [slopeBinCenter_def, abs_le]
    by_cases hfl : ⌊(ℓ 0 + 1) * (M : ℝ)⌋₊ ≤ 2 * M - 1
    · have hj_eq : (j : ℕ) = ⌊(ℓ 0 + 1) * (M : ℝ)⌋₊ := by rw [hval, min_eq_right hfl]
      have hlo : (j : ℝ) ≤ (ℓ 0 + 1) * (M : ℝ) := by rw [hj_eq]; exact Nat.floor_le ht0
      have hhi : (ℓ 0 + 1) * (M : ℝ) < (j : ℝ) + 1 := by
        rw [hj_eq]; exact Nat.lt_floor_add_one _
      constructor
      · have : -(1 / (2 * (M : ℝ))) = (-1 / 2) / (M : ℝ) := by ring
        rw [show ℓ 0 - (-1 + ((j : ℝ) + 1 / 2) / (M : ℝ)) =
            ((ℓ 0 + 1) * (M : ℝ) - ((j : ℝ) + 1 / 2)) / (M : ℝ) by
              field_simp [hM_rpos.ne']; ring, this]
        exact div_le_div_of_nonneg_right (by linarith) hM_rpos.le
      · have : 1 / (2 * (M : ℝ)) = (1 / 2) / (M : ℝ) := by ring
        rw [show ℓ 0 - (-1 + ((j : ℝ) + 1 / 2) / (M : ℝ)) =
            ((ℓ 0 + 1) * (M : ℝ) - ((j : ℝ) + 1 / 2)) / (M : ℝ) by
              field_simp [hM_rpos.ne']; ring, this]
        exact div_le_div_of_nonneg_right (by linarith) hM_rpos.le
    · push Not at hfl
      have hj_eq : (j : ℕ) = 2 * M - 1 := by rw [hval, min_eq_left hfl.le]
      have hj_real : (j : ℝ) = 2 * (M : ℝ) - 1 := by
        rw [hj_eq, Nat.cast_sub (by omega : 1 ≤ 2 * M)]; push_cast; ring
      have hfl_ge : 2 * M ≤ ⌊(ℓ 0 + 1) * (M : ℝ)⌋₊ := by omega
      have ht_ge : (2 * M : ℝ) ≤ (ℓ 0 + 1) * (M : ℝ) := by
        have : ((2 * M : ℕ) : ℝ) ≤ (⌊(ℓ 0 + 1) * (M : ℝ)⌋₊ : ℝ) := by exact_mod_cast hfl_ge
        push_cast at this
        exact this.trans (Nat.floor_le ht0)
      have hℓ0_eq : ℓ 0 = 1 := by nlinarith
      rw [hℓ0_eq, hj_real]
      have heq : 1 - (-1 + (2 * (M : ℝ) - 1 + 1 / 2) / (M : ℝ)) = 1 / (2 * (M : ℝ)) := by
        field_simp [hM_rpos.ne']; ring
      rw [heq]
      constructor <;> linarith [show 0 < 1 / (2 * (M : ℝ)) by positivity]
  exact hdiff_M.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))

private lemma integral_binTubePsi_sum_sq_le {d η K_L ρ m0 : ℝ}
    (hd2 : d ≤ 2) (hη0 : 0 < η) (hη1 : η < 1) (hρ : 1 ≤ ρ) (hm0 : |m0| ≤ 1)
    {L Lbin : Finset (EuclideanSpace ℝ (Fin 2))} (hsub : Lbin ⊆ L)
    (hclose : ∀ ℓ ∈ Lbin, |ℓ 0 - m0| ≤ 1 / (2 * ρ))
    (hKT : Metric.IsKatzTaoSet η d K_L (L : Set (EuclideanSpace ℝ (Fin 2)))) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖∑ ℓ ∈ Lbin, binTubePsi η ρ m0 ℓ ξ‖ ^ 2) ∧
    ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖∑ ℓ ∈ Lbin, binTubePsi η ρ m0 ℓ ξ‖ ^ 2 ≤
      7500000 * K_L * η ^ 2 * (max η ρ⁻¹)⁻¹ * (max η ρ⁻¹ / η) ^ d * (Lbin.card : ℝ) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  set s : ℝ := max η ρ⁻¹
  have hηs : η ≤ s := le_max_left _ _
  have hρs : ρ⁻¹ ≤ s := le_max_right _ _
  have hs_pos : 0 < s := hη0.trans_le hηs
  have hK0 : 0 ≤ K_L := by
    have h0 := hKT.ncard_inter_closedBall_le 0 le_rfl
    rw [div_self hη0.ne', Real.one_rpow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦ ∑ ℓ ∈ Lbin, binTubePsi η ρ m0 ℓ ξ
  have hpair : ∀ ℓ₁ ∈ Lbin, ∀ ℓ₂ ∈ Lbin,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          binTubePsi η ρ m0 ℓ₁ ξ * starRingEnd ℂ (binTubePsi η ρ m0 ℓ₂ ξ)) ∧
        (∫ ξ : EuclideanSpace ℝ (Fin 2),
            binTubePsi η ρ m0 ℓ₁ ξ * starRingEnd ℂ (binTubePsi η ρ m0 ℓ₂ ξ)).re ≤
          4 * η ^ 2 / s * Real.exp (-(1 / 150) * (|ℓ₁ 1 - ℓ₂ 1| / s) ^ 2) := fun ℓ₁ h1 ℓ₂ h2 ↦
    binTubePsi_pair_integral_bound hη0 hη1 hρ hm0 (hclose ℓ₁ h1) (hclose ℓ₂ h2)
  have hexpand : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ((‖G ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ ℓ₁ ∈ Lbin, ∑ ℓ₂ ∈ Lbin,
          binTubePsi η ρ m0 ℓ₁ ξ * starRingEnd ℂ (binTubePsi η ρ m0 ℓ₂ ξ) := fun ξ ↦ by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    dsimp only [G]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
    rw [Finset.mul_sum]
  have hC_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ((‖G ξ‖ ^ 2 : ℝ) : ℂ)) := by
    simp_rw [hexpand]
    exact integrable_finsetSum Lbin fun ℓ₁ h1 ↦
      integrable_finsetSum Lbin fun ℓ₂ h2 ↦ (hpair ℓ₁ h1 ℓ₂ h2).1
  have hR_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖G ξ‖ ^ 2) := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.integrable_comp hC_int
  refine ⟨hR_int, ?_⟩
  have hval_re : ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖G ξ‖ ^ 2 =
      ∑ ℓ₁ ∈ Lbin, ∑ ℓ₂ ∈ Lbin,
        (∫ ξ : EuclideanSpace ℝ (Fin 2),
          binTubePsi η ρ m0 ℓ₁ ξ * starRingEnd ℂ (binTubePsi η ρ m0 ℓ₂ ξ)).re := by
    have h1 : ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖G ξ‖ ^ 2 =
        (∫ ξ : EuclideanSpace ℝ (Fin 2), ((‖G ξ‖ ^ 2 : ℝ) : ℂ)).re := by
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
        Complex.reCLM.integral_comp_comm hC_int
    rw [h1]
    simp_rw [hexpand]
    rw [integral_finsetSum Lbin fun ℓ₁ h1 ↦ integrable_finsetSum Lbin fun ℓ₂ h2 ↦
        (hpair ℓ₁ h1 ℓ₂ h2).1, Complex.re_sum]
    refine Finset.sum_congr rfl fun ℓ₁ h1 ↦ ?_
    rw [integral_finsetSum Lbin fun ℓ₂ h2 ↦ (hpair ℓ₁ h1 ℓ₂ h2).1, Complex.re_sum]
  rw [hval_re]
  have hexp1 : Real.exp (1 / 150 : ℝ) ≤ 11 / 10 := by
    have := Real.exp_bound (x := (1 / 150 : ℝ)) (by norm_num) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, div_one, zero_add, Nat.cast_one] at this
    have hlt := (abs_le.mp this).2
    norm_num at hlt; linarith
  have hinner : ∀ ℓ₁ ∈ Lbin,
      ∑ ℓ₂ ∈ Lbin,
        (∫ ξ : EuclideanSpace ℝ (Fin 2),
          binTubePsi η ρ m0 ℓ₁ ξ * starRingEnd ℂ (binTubePsi η ρ m0 ℓ₂ ξ)).re ≤
        7500000 * K_L * η ^ 2 * s⁻¹ * (s / η) ^ d := by
    intro ℓ₁ h1
    have hterm : ∀ ℓ₂ ∈ Lbin,
        (∫ ξ : EuclideanSpace ℝ (Fin 2),
          binTubePsi η ρ m0 ℓ₁ ξ * starRingEnd ℂ (binTubePsi η ρ m0 ℓ₂ ξ)).re ≤
          4 * Real.exp (1 / 150) * η ^ 2 * s⁻¹ *
            Real.exp (-(1 / 300) * (dist ℓ₂ ℓ₁ / s) ^ 2) := by
      intro ℓ₂ h2
      refine (hpair ℓ₁ h1 ℓ₂ h2).2.trans ?_
      have h0_diff : |ℓ₁ 0 - ℓ₂ 0| ≤ s := by
        have htri : |ℓ₁ 0 - ℓ₂ 0| ≤ |ℓ₁ 0 - m0| + |ℓ₂ 0 - m0| := by
          have := abs_sub_le (ℓ₁ 0) m0 (ℓ₂ 0)
          rwa [abs_sub_comm m0 (ℓ₂ 0)] at this
        have hsum : |ℓ₁ 0 - m0| + |ℓ₂ 0 - m0| ≤ 1 / ρ := by
          have ha := hclose ℓ₁ h1
          have hb := hclose ℓ₂ h2
          have heq : 1 / (2 * ρ) + 1 / (2 * ρ) = 1 / ρ := by field_simp [hρ_pos.ne']; ring
          linarith
        exact (htri.trans hsum).trans (by rwa [one_div])
      have hdist_le : dist ℓ₂ ℓ₁ ≤ s + |ℓ₁ 1 - ℓ₂ 1| := by
        have hsq : dist ℓ₂ ℓ₁ ^ 2 = (ℓ₁ 0 - ℓ₂ 0) ^ 2 + (ℓ₁ 1 - ℓ₂ 1) ^ 2 := by
          rw [dist_comm, dist_eq_norm, norm_sq_plane_eq]; rfl
        have hsq_le : dist ℓ₂ ℓ₁ ^ 2 ≤ (s + |ℓ₁ 1 - ℓ₂ 1|) ^ 2 := by
          have h0sq : (ℓ₁ 0 - ℓ₂ 0) ^ 2 ≤ s ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0_diff 2
          nlinarith [sq_abs (ℓ₁ 1 - ℓ₂ 1), abs_nonneg (ℓ₁ 1 - ℓ₂ 1), hs_pos]
        nlinarith [dist_nonneg (x := ℓ₂) (y := ℓ₁), abs_nonneg (ℓ₁ 1 - ℓ₂ 1), hs_pos]
      have hratio : (dist ℓ₂ ℓ₁ / s) ^ 2 / 2 - 1 ≤ (|ℓ₁ 1 - ℓ₂ 1| / s) ^ 2 := by
        have h1' : dist ℓ₂ ℓ₁ / s ≤ 1 + |ℓ₁ 1 - ℓ₂ 1| / s := by
          rw [div_le_iff₀ hs_pos]
          calc dist ℓ₂ ℓ₁ ≤ s + |ℓ₁ 1 - ℓ₂ 1| := hdist_le
            _ = (1 + |ℓ₁ 1 - ℓ₂ 1| / s) * s := by field_simp [hs_pos.ne']
        have hsq := pow_le_pow_left₀ (div_nonneg dist_nonneg hs_pos.le) h1' 2
        nlinarith [sq_nonneg (1 - |ℓ₁ 1 - ℓ₂ 1| / s)]
      have hexp_le : Real.exp (-(1 / 150) * (|ℓ₁ 1 - ℓ₂ 1| / s) ^ 2) ≤
          Real.exp (1 / 150) * Real.exp (-(1 / 300) * (dist ℓ₂ ℓ₁ / s) ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc 4 * η ^ 2 / s * Real.exp (-(1 / 150) * (|ℓ₁ 1 - ℓ₂ 1| / s) ^ 2)
          ≤ 4 * η ^ 2 / s * (Real.exp (1 / 150) *
              Real.exp (-(1 / 300) * (dist ℓ₂ ℓ₁ / s) ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 4 * Real.exp (1 / 150) * η ^ 2 * s⁻¹ *
              Real.exp (-(1 / 300) * (dist ℓ₂ ℓ₁ / s) ^ 2) := by rw [div_eq_mul_inv]; ring
    calc ∑ ℓ₂ ∈ Lbin,
          (∫ ξ : EuclideanSpace ℝ (Fin 2),
            binTubePsi η ρ m0 ℓ₁ ξ * starRingEnd ℂ (binTubePsi η ρ m0 ℓ₂ ξ)).re
        ≤ ∑ ℓ₂ ∈ Lbin, 4 * Real.exp (1 / 150) * η ^ 2 * s⁻¹ *
            Real.exp (-(1 / 300) * (dist ℓ₂ ℓ₁ / s) ^ 2) := Finset.sum_le_sum hterm
      _ = 4 * Real.exp (1 / 150) * η ^ 2 * s⁻¹ *
            ∑ ℓ₂ ∈ Lbin, Real.exp (-(1 / 300) * (dist ℓ₂ ℓ₁ / s) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * Real.exp (1 / 150) * η ^ 2 * s⁻¹ *
            ∑ ℓ₂ ∈ L, Real.exp (-(1 / 300) * (dist ℓ₂ ℓ₁ / s) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            hsub fun _ _ _ ↦ Real.exp_nonneg _) (by positivity)
      _ ≤ 4 * Real.exp (1 / 150) * η ^ 2 * s⁻¹ *
            ((1 + 16 / (1 / 300 : ℝ) ^ 2) * K_L * (s / η) ^ d) :=
          mul_le_mul_of_nonneg_left
            (sum_exp_neg_div_sq_le_of_isKatzTaoSet hd2 hη0 hηs (by norm_num) hKT ℓ₁)
            (by positivity)
      _ ≤ 7500000 * K_L * η ^ 2 * s⁻¹ * (s / η) ^ d := by
          have hconst : 4 * Real.exp (1 / 150) * (1 + 16 / (1 / 300 : ℝ) ^ 2) ≤ 7500000 := by
            have hval : (1 + 16 / (1 / 300 : ℝ) ^ 2 : ℝ) = 1440001 := by norm_num
            rw [hval]; linarith
          have hfac : 0 ≤ K_L * η ^ 2 * s⁻¹ * (s / η) ^ d := by positivity
          calc 4 * Real.exp (1 / 150) * η ^ 2 * s⁻¹ *
                ((1 + 16 / (1 / 300 : ℝ) ^ 2) * K_L * (s / η) ^ d)
              = (4 * Real.exp (1 / 150) * (1 + 16 / (1 / 300 : ℝ) ^ 2)) *
                  (K_L * η ^ 2 * s⁻¹ * (s / η) ^ d) := by ring
            _ ≤ 7500000 * (K_L * η ^ 2 * s⁻¹ * (s / η) ^ d) :=
                mul_le_mul_of_nonneg_right hconst hfac
            _ = 7500000 * K_L * η ^ 2 * s⁻¹ * (s / η) ^ d := by ring
  calc ∑ ℓ₁ ∈ Lbin, ∑ ℓ₂ ∈ Lbin,
        (∫ ξ : EuclideanSpace ℝ (Fin 2),
          binTubePsi η ρ m0 ℓ₁ ξ * starRingEnd ℂ (binTubePsi η ρ m0 ℓ₂ ξ)).re
      ≤ ∑ _ℓ₁ ∈ Lbin, 7500000 * K_L * η ^ 2 * s⁻¹ * (s / η) ^ d :=
        Finset.sum_le_sum hinner
    _ = 7500000 * K_L * η ^ 2 * s⁻¹ * (s / η) ^ d * (Lbin.card : ℝ) := by simp; ring

/-- Step 5 (`∫_{A_k} ‖tubeSum‖^2`): for `d ≤ 2`, `0 < η < 1`, `1 ≤ ρ`, and a Katz–Tao
`(η, d, K_L)`-set `L ⊆ closedBall 0 1`, on `A = {ρ ≤ ‖ξ‖ < 2ρ}`,
`∫_A ‖tubeSum η L ξ‖^2 ≤ 3e8 * exp(16π) * K_L * η^2 * s⁻¹ * (s / η)^d * #L`
where `s = max η ρ⁻¹`. -/
lemma integral_annulus_tubeSum_sq_le {d η K_L ρ : ℝ}
    (hd2 : d ≤ 2) (hη0 : 0 < η) (hη1 : η < 1) (hρ : 1 ≤ ρ)
    {L : Finset (EuclideanSpace ℝ (Fin 2))}
    (hL : ∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hKT : Metric.IsKatzTaoSet η d K_L (L : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | ρ ≤ ‖ξ‖ ∧ ‖ξ‖ < 2 * ρ}, ‖tubeSum η L ξ‖ ^ 2 ≤
      300000000 * Real.exp (16 * π) * K_L * η ^ 2 * (max η ρ⁻¹)⁻¹ *
        (max η ρ⁻¹ / η) ^ d * (L.card : ℝ) := by
  classical
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  set A : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ρ ≤ ‖ξ‖ ∧ ‖ξ‖ < 2 * ρ}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  set M : ℕ := ⌈ρ⌉₊
  have hM_lo : ρ ≤ (M : ℝ) := Nat.le_ceil ρ
  have hM_pos : 0 < M := Nat.ceil_pos.mpr hρ_pos
  have hM_hi : (M : ℝ) ≤ 2 * ρ := by
    have hlt : (M : ℝ) < ρ + 1 := Nat.ceil_lt_add_one hρ_pos.le; linarith
  let Lbin : Fin (2 * M) → Finset (EuclideanSpace ℝ (Fin 2)) := fun j ↦
    L.filter fun ℓ ↦ slopeBinIdx M hM_pos ℓ = j
  let Gbin : Fin (2 * M) → EuclideanSpace ℝ (Fin 2) → ℂ := fun j ξ ↦
    ∑ ℓ ∈ Lbin j, binTubePsi η ρ (slopeBinCenter M j) ℓ ξ
  have hpt_dom : ∀ ξ ∈ A, ‖tubeSum η L ξ‖ ^ 2 ≤
      40 * Real.exp (16 * π) * ∑ j : Fin (2 * M), ‖Gbin j ξ‖ ^ 2 := by
    intro ξ ⟨hlo, hhi⟩
    have hdecomp : tubeSum η L ξ = ∑ j : Fin (2 * M),
        ((Real.exp (-π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2 +
            2 * π * ‖ξ‖ ^ 2 / ρ ^ 2) : ℝ) : ℂ) * Gbin j ξ := by
      unfold tubeSum
      rw [← Finset.sum_fiberwise_of_maps_to (g := slopeBinIdx M hM_pos) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Gbin, Lbin]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [binTubePsi, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have h0 : (-π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2 + 2 * π * ‖ξ‖ ^ 2 / ρ ^ 2) +
          (π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2 - 2 * π * ‖ξ‖ ^ 2 / ρ ^ 2) = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]; rfl
    have hcs : ‖tubeSum η L ξ‖ ^ 2 ≤
        (∑ j : Fin (2 * M), Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2) *
            Real.exp (4 * π * ‖ξ‖ ^ 2 / ρ ^ 2)) *
          (∑ j : Fin (2 * M), ‖Gbin j ξ‖ ^ 2) := by
      have htri : ‖tubeSum η L ξ‖ ≤ ∑ j : Fin (2 * M),
          Real.exp (-π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2 + 2 * π * ‖ξ‖ ^ 2 / ρ ^ 2) *
            ‖Gbin j ξ‖ := by
        rw [hdecomp]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
      refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
      refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 * M)))
        (fun j ↦ Real.exp (-π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2 +
          2 * π * ‖ξ‖ ^ 2 / ρ ^ 2)) (fun j ↦ ‖Gbin j ξ‖)).trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hrad_le : Real.exp (4 * π * ‖ξ‖ ^ 2 / ρ ^ 2) ≤ Real.exp (16 * π) := by
      apply Real.exp_le_exp.mpr
      have hsq : ‖ξ‖ ^ 2 / ρ ^ 2 ≤ 4 :=
        (div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg ξ])
      have : 4 * π * ‖ξ‖ ^ 2 / ρ ^ 2 = 4 * π * (‖ξ‖ ^ 2 / ρ ^ 2) := by ring
      nlinarith [Real.pi_pos]
    have hw_sum : ∑ j : Fin (2 * M),
        Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2) *
          Real.exp (4 * π * ‖ξ‖ ^ 2 / ρ ^ 2) ≤ 40 * Real.exp (16 * π) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul (sum_exp_slopeBin_weight_le hρ hM_lo hM_hi hlo) hrad_le
        (Real.exp_nonneg _) (by positivity)
    exact hcs.trans (mul_le_mul_of_nonneg_right hw_sum
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  set s : ℝ := max η ρ⁻¹
  have hbin_int_and_val : ∀ j : Fin (2 * M),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖Gbin j ξ‖ ^ 2) ∧
      ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖Gbin j ξ‖ ^ 2 ≤
        7500000 * K_L * η ^ 2 * s⁻¹ * (s / η) ^ d * ((Lbin j).card : ℝ) := fun j ↦
    integral_binTubePsi_sum_sq_le hd2 hη0 hη1 hρ (abs_slopeBinCenter_le_one hM_pos j)
      (Finset.filter_subset _ _) (fun ℓ hℓ ↦ by
        obtain ⟨hℓL, hj⟩ := Finset.mem_filter.mp hℓ
        rw [← hj]
        exact abs_sub_slopeBinCenter_le hM_pos hρ_pos hM_lo (hL ℓ hℓL)) hKT
  have hmaj_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      40 * Real.exp (16 * π) * ∑ j : Fin (2 * M), ‖Gbin j ξ‖ ^ 2) :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hbin_int_and_val j).1).const_mul _
  have hint_lhs : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖tubeSum η L ξ‖ ^ 2) A := by
    refine Integrable.mono' hmaj_int.integrableOn
      ((continuous_tubeSum η L).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA_meas] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_dom ξ hξ
  have hcard_sum : ∑ j : Fin (2 * M), ((Lbin j).card : ℝ) = (L.card : ℝ) := by
    have hnat : ∑ j : Fin (2 * M), (Lbin j).card = L.card := by
      simpa only [Lbin, Finset.card_eq_sum_ones] using
        Finset.sum_fiberwise_of_maps_to (g := slopeBinIdx M hM_pos) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℕ))
    exact_mod_cast hnat
  calc ∫ ξ in A, ‖tubeSum η L ξ‖ ^ 2
      ≤ ∫ ξ in A, 40 * Real.exp (16 * π) * ∑ j : Fin (2 * M), ‖Gbin j ξ‖ ^ 2 :=
        setIntegral_mono_on hint_lhs hmaj_int.integrableOn hA_meas hpt_dom
    _ ≤ ∫ ξ : EuclideanSpace ℝ (Fin 2),
          40 * Real.exp (16 * π) * ∑ j : Fin (2 * M), ‖Gbin j ξ‖ ^ 2 :=
        setIntegral_le_integral hmaj_int (Filter.Eventually.of_forall fun ξ ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ = 40 * Real.exp (16 * π) *
          ∑ j : Fin (2 * M), ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖Gbin j ξ‖ ^ 2 := by
        rw [integral_const_mul,
          integral_finsetSum Finset.univ fun j _ ↦ (hbin_int_and_val j).1]
    _ ≤ 40 * Real.exp (16 * π) *
          ∑ j : Fin (2 * M), 7500000 * K_L * η ^ 2 * s⁻¹ * (s / η) ^ d * ((Lbin j).card : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ (hbin_int_and_val j).2) (by positivity)
    _ = 300000000 * Real.exp (16 * π) * K_L * η ^ 2 * s⁻¹ * (s / η) ^ d *
          ∑ j : Fin (2 * M), ((Lbin j).card : ℝ) := by
        rw [← Finset.mul_sum]; ring
    _ = 300000000 * Real.exp (16 * π) * K_L * η ^ 2 * s⁻¹ * (s / η) ^ d * (L.card : ℝ) := by
        rw [hcard_sum]

end WavePacketBounds

end Metric
