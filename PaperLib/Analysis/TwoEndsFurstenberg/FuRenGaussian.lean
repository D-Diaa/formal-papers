module

public import PaperLib.Analysis.TwoEndsFurstenberg.SlopeLineIncidence
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Planar Slope-Rotated Gaussian Integrals and Katz–Tao Shell Summation

This module collects the planar Euclidean coordinate rotations, exact 2D positive-definite
Gaussian Fourier integral formulas, Katz–Tao Gaussian shell-summation estimates, and angular
Gaussian weight bounds used in the standard Lean axioms high-low $L^2$ proof of the Fu–Ren planar
point–tube
incidence theorem.

## Main declarations

- `Metric.planePairEquiv`, `Metric.slopeRot`, `Metric.slopeU`, `Metric.slopeV`, `Metric.slopeBase`:
  planar volume-preserving coordinate identification and slope-aligned orthonormal frames.
- `Metric.integrable_cexp_quad2d`, `Metric.integral_cexp_quad2d`: integrability and exact value of
  the 2D positive-definite real-quadratic Gaussian integral with purely imaginary linear phase.
- `Metric.sum_exp_neg_div_sq_le_of_isKatzTaoSet`: shell summation of a Gaussian kernel over a
  Katz–Tao $(\eta, d, K)$-set in $\mathbb{R}^2$ for $d \le 2$.
- `Metric.sum_exp_slopeBin_weight_le`: uniform $O(1)$ bound on the sum of angular Gaussian weights
  over $2\lceil \rho \rceil$ slope bins on $\{\|\xi\| \ge \rho\}$.

## Source correspondence

- `\label{thm:fu_ren_planar_tube_incidence}`: `Metric.integral_cexp_quad2d`,
  `Metric.sum_exp_neg_div_sq_le_of_isKatzTaoSet`, `Metric.sum_exp_slopeBin_weight_le`.
-/

@[expose] public section

open Set MeasureTheory Complex Real
open scoped BigOperators InnerProductSpace

namespace Metric

/-! ### Orthonormal basis coordinates and 2D Gaussian integral helpers -/

section GaussianPlane

/-- Measurable equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℝ × ℝ`. -/
noncomputable def planePairEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

/-- Definitional unfolding of `Metric.planePairEquiv`. -/
lemma planePairEquiv_def :
    planePairEquiv =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow := rfl

lemma volume_preserving_planePairEquiv :
    MeasurePreserving planePairEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

@[simp]
lemma planePairEquiv_symm_apply_zero (p : ℝ × ℝ) :
    planePairEquiv.symm p 0 = p.1 := rfl

@[simp]
lemma planePairEquiv_symm_apply_one (p : ℝ × ℝ) :
    planePairEquiv.symm p 1 = p.2 := rfl

/-- Rotation-by-slope linear isometry on $\mathbb{R}^2$ sending $(s, t)$ to
$s u_m + t v_m$ where $u_m = (1 + m^2)^{-1/2}(1, m)$ and $v_m = (1 + m^2)^{-1/2}(-m, 1)$. -/
noncomputable def slopeRot (m : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let d := √(1 + m ^ 2)
  { toFun := fun x ↦ WithLp.toLp 2 ![(x 0 - m * x 1) / d, (m * x 0 + x 1) / d]
    invFun := fun y ↦ WithLp.toLp 2 ![(y 0 + m * y 1) / d, (-m * y 0 + y 1) / d]
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
    left_inv := fun x ↦ by
      have hd : d ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
      have hpos : 0 < 1 + m ^ 2 := by positivity
      ext i; fin_cases i
      · change ((x 0 - m * x 1) / d + m * ((m * x 0 + x 1) / d)) / d = x 0
        have : ((x 0 - m * x 1) / d + m * ((m * x 0 + x 1) / d)) / d =
            (1 + m ^ 2) * x 0 / d ^ 2 := by ring
        rw [this, hd, mul_div_cancel_left₀ _ hpos.ne']
      · change (-m * ((x 0 - m * x 1) / d) + (m * x 0 + x 1) / d) / d = x 1
        have : (-m * ((x 0 - m * x 1) / d) + (m * x 0 + x 1) / d) / d =
            (1 + m ^ 2) * x 1 / d ^ 2 := by ring
        rw [this, hd, mul_div_cancel_left₀ _ hpos.ne']
    right_inv := fun y ↦ by
      have hd : d ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
      have hpos : 0 < 1 + m ^ 2 := by positivity
      ext i; fin_cases i
      · change ((y 0 + m * y 1) / d - m * ((-m * y 0 + y 1) / d)) / d = y 0
        have : ((y 0 + m * y 1) / d - m * ((-m * y 0 + y 1) / d)) / d =
            (1 + m ^ 2) * y 0 / d ^ 2 := by ring
        rw [this, hd, mul_div_cancel_left₀ _ hpos.ne']
      · change (m * ((y 0 + m * y 1) / d) + (-m * y 0 + y 1) / d) / d = y 1
        have : (m * ((y 0 + m * y 1) / d) + (-m * y 0 + y 1) / d) / d =
            (1 + m ^ 2) * y 1 / d ^ 2 := by ring
        rw [this, hd, mul_div_cancel_left₀ _ hpos.ne']
    norm_map' := fun x ↦ by
      change ‖(WithLp.toLp 2 ![(x 0 - m * x 1) / d, (m * x 0 + x 1) / d] :
          EuclideanSpace ℝ (Fin 2))‖ = ‖x‖
      have hd : d ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
      have hpos : 0 < 1 + m ^ 2 := by positivity
      have hsq : ‖(WithLp.toLp 2 ![(x 0 - m * x 1) / d, (m * x 0 + x 1) / d] :
          EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        change ((x 0 - m * x 1) / d) ^ 2 + ((m * x 0 + x 1) / d) ^ 2 = x 0 ^ 2 + x 1 ^ 2
        have : ((x 0 - m * x 1) / d) ^ 2 + ((m * x 0 + x 1) / d) ^ 2 =
            (1 + m ^ 2) * (x 0 ^ 2 + x 1 ^ 2) / d ^ 2 := by ring
        rw [this, hd, mul_div_cancel_left₀ _ hpos.ne']
      nlinarith [norm_nonneg x,
        norm_nonneg (WithLp.toLp 2 ![(x 0 - m * x 1) / d, (m * x 0 + x 1) / d] :
          EuclideanSpace ℝ (Fin 2))] }

/-- Coordinate formula for `Metric.slopeRot`. -/
lemma slopeRot_apply (m : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    slopeRot m x =
      WithLp.toLp 2 ![(x 0 - m * x 1) / √(1 + m ^ 2), (m * x 0 + x 1) / √(1 + m ^ 2)] := rfl

/-- Coordinate formula for `(Metric.slopeRot m).symm`. -/
lemma slopeRot_symm_apply (m : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (slopeRot m).symm y =
      WithLp.toLp 2 ![(y 0 + m * y 1) / √(1 + m ^ 2), (-m * y 0 + y 1) / √(1 + m ^ 2)] := rfl

/-- Unit direction vector $u_m = (1 + m^2)^{-1/2}(1, m)$ along slope $m$. -/
noncomputable def slopeU (m : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / √(1 + m ^ 2), m / √(1 + m ^ 2)]

/-- Definitional unfolding of `Metric.slopeU`. -/
lemma slopeU_def (m : ℝ) :
    slopeU m = WithLp.toLp 2 ![1 / √(1 + m ^ 2), m / √(1 + m ^ 2)] := rfl

@[simp]
lemma slopeU_apply_zero (m : ℝ) : slopeU m 0 = 1 / √(1 + m ^ 2) := rfl

@[simp]
lemma slopeU_apply_one (m : ℝ) : slopeU m 1 = m / √(1 + m ^ 2) := rfl

/-- Unit normal vector $v_m = (1 + m^2)^{-1/2}(-m, 1)$ orthogonal to slope $m$. -/
noncomputable def slopeV (m : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-m / √(1 + m ^ 2), 1 / √(1 + m ^ 2)]

/-- Definitional unfolding of `Metric.slopeV`. -/
lemma slopeV_def (m : ℝ) :
    slopeV m = WithLp.toLp 2 ![-m / √(1 + m ^ 2), 1 / √(1 + m ^ 2)] := rfl

@[simp]
lemma slopeV_apply_zero (m : ℝ) : slopeV m 0 = -m / √(1 + m ^ 2) := rfl

@[simp]
lemma slopeV_apply_one (m : ℝ) : slopeV m 1 = 1 / √(1 + m ^ 2) := rfl

/-- Vertical intercept base point $(0, b)$ in $\mathbb{R}^2$. -/
noncomputable def slopeBase (b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, b]

/-- Definitional unfolding of `Metric.slopeBase`. -/
lemma slopeBase_def (b : ℝ) : slopeBase b = WithLp.toLp 2 ![0, b] := rfl

@[simp]
lemma slopeBase_apply_zero (b : ℝ) : slopeBase b 0 = 0 := rfl

@[simp]
lemma slopeBase_apply_one (b : ℝ) : slopeBase b 1 = b := rfl

private lemma inner_plane_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_plane_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

@[simp]
lemma norm_slopeU (m : ℝ) : ‖slopeU m‖ = 1 := by
  have hd : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < 1 + m ^ 2 := by positivity
  have hsq : ‖slopeU m‖ ^ 2 = 1 := by
    rw [norm_sq_plane_eq]
    change (1 / √(1 + m ^ 2)) ^ 2 + (m / √(1 + m ^ 2)) ^ 2 = 1
    have : (1 / √(1 + m ^ 2)) ^ 2 + (m / √(1 + m ^ 2)) ^ 2 =
        (1 + m ^ 2) / √(1 + m ^ 2) ^ 2 := by ring
    rw [this, hd, div_self hpos.ne']
  nlinarith [norm_nonneg (slopeU m)]

@[simp]
lemma norm_slopeV (m : ℝ) : ‖slopeV m‖ = 1 := by
  have hd : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < 1 + m ^ 2 := by positivity
  have hsq : ‖slopeV m‖ ^ 2 = 1 := by
    rw [norm_sq_plane_eq]
    change (-m / √(1 + m ^ 2)) ^ 2 + (1 / √(1 + m ^ 2)) ^ 2 = 1
    have : (-m / √(1 + m ^ 2)) ^ 2 + (1 / √(1 + m ^ 2)) ^ 2 =
        (1 + m ^ 2) / √(1 + m ^ 2) ^ 2 := by ring
    rw [this, hd, div_self hpos.ne']
  nlinarith [norm_nonneg (slopeV m)]

@[simp]
lemma inner_slopeRot_u (m : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪slopeRot m x, slopeU m⟫_ℝ = x 0 := by
  rw [inner_plane_eq]
  change (x 0 - m * x 1) / √(1 + m ^ 2) * (1 / √(1 + m ^ 2)) +
      (m * x 0 + x 1) / √(1 + m ^ 2) * (m / √(1 + m ^ 2)) = x 0
  have hd : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < 1 + m ^ 2 := by positivity
  have : (x 0 - m * x 1) / √(1 + m ^ 2) * (1 / √(1 + m ^ 2)) +
      (m * x 0 + x 1) / √(1 + m ^ 2) * (m / √(1 + m ^ 2)) =
      (1 + m ^ 2) * x 0 / √(1 + m ^ 2) ^ 2 := by ring
  rw [this, hd, mul_div_cancel_left₀ _ hpos.ne']

@[simp]
lemma inner_slopeRot_v (m : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪slopeRot m x, slopeV m⟫_ℝ = x 1 := by
  rw [inner_plane_eq]
  change (x 0 - m * x 1) / √(1 + m ^ 2) * (-m / √(1 + m ^ 2)) +
      (m * x 0 + x 1) / √(1 + m ^ 2) * (1 / √(1 + m ^ 2)) = x 1
  have hd : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < 1 + m ^ 2 := by positivity
  have : (x 0 - m * x 1) / √(1 + m ^ 2) * (-m / √(1 + m ^ 2)) +
      (m * x 0 + x 1) / √(1 + m ^ 2) * (1 / √(1 + m ^ 2)) =
      (1 + m ^ 2) * x 1 / √(1 + m ^ 2) ^ 2 := by ring
  rw [this, hd, mul_div_cancel_left₀ _ hpos.ne']

lemma inner_slopeRot_eq (m : ℝ) (x w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, slopeRot m x⟫_ℝ = ⟪w, slopeU m⟫_ℝ * x 0 + ⟪w, slopeV m⟫_ℝ * x 1 := by
  rw [inner_plane_eq, inner_plane_eq, inner_plane_eq]
  change w 0 * ((x 0 - m * x 1) / √(1 + m ^ 2)) + w 1 * ((m * x 0 + x 1) / √(1 + m ^ 2)) =
    (w 0 * (1 / √(1 + m ^ 2)) + w 1 * (m / √(1 + m ^ 2))) * x 0 +
      (w 0 * (-m / √(1 + m ^ 2)) + w 1 * (1 / √(1 + m ^ 2))) * x 1
  ring

lemma inner_slopeU_slopeU (m₁ m₂ : ℝ) :
    ⟪slopeU m₁, slopeU m₂⟫_ℝ = (1 + m₁ * m₂) / (√(1 + m₁ ^ 2) * √(1 + m₂ ^ 2)) := by
  rw [inner_plane_eq]
  change (1 / √(1 + m₁ ^ 2)) * (1 / √(1 + m₂ ^ 2)) +
    (m₁ / √(1 + m₁ ^ 2)) * (m₂ / √(1 + m₂ ^ 2)) = _
  ring

lemma inner_slopeV_slopeU (m₁ m₂ : ℝ) :
    ⟪slopeV m₁, slopeU m₂⟫_ℝ = (m₂ - m₁) / (√(1 + m₁ ^ 2) * √(1 + m₂ ^ 2)) := by
  rw [inner_plane_eq]
  change (-m₁ / √(1 + m₁ ^ 2)) * (1 / √(1 + m₂ ^ 2)) +
    (1 / √(1 + m₁ ^ 2)) * (m₂ / √(1 + m₂ ^ 2)) = _
  ring

lemma inner_slopeU_sq_add_v_sq (m : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ⟪ξ, slopeU m⟫_ℝ ^ 2 + ⟪ξ, slopeV m⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
  have hd : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < 1 + m ^ 2 := by positivity
  rw [inner_plane_eq, inner_plane_eq, norm_sq_plane_eq]
  change (ξ 0 * (1 / √(1 + m ^ 2)) + ξ 1 * (m / √(1 + m ^ 2))) ^ 2 +
      (ξ 0 * (-m / √(1 + m ^ 2)) + ξ 1 * (1 / √(1 + m ^ 2))) ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2
  have : (ξ 0 * (1 / √(1 + m ^ 2)) + ξ 1 * (m / √(1 + m ^ 2))) ^ 2 +
      (ξ 0 * (-m / √(1 + m ^ 2)) + ξ 1 * (1 / √(1 + m ^ 2))) ^ 2 =
      (1 + m ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2) / √(1 + m ^ 2) ^ 2 := by ring
  rw [this, hd, mul_div_cancel_left₀ _ hpos.ne']

lemma inner_slopeU_slopeU_sq_add_v_sq (m₁ m₂ : ℝ) :
    ⟪slopeU m₁, slopeU m₂⟫_ℝ ^ 2 + ⟪slopeV m₁, slopeU m₂⟫_ℝ ^ 2 = 1 := by
  rw [real_inner_comm (slopeU m₂) (slopeU m₁), real_inner_comm (slopeU m₂) (slopeV m₁),
    inner_slopeU_sq_add_v_sq, norm_slopeU, one_pow]

lemma slopeRot_symm_planePair_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ) (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), f ξ =
      ∫ p : ℝ × ℝ, f (slopeRot m (planePairEquiv.symm p)) := by
  rw [← (slopeRot m).measurePreserving.integral_comp (slopeRot m).toHomeomorph.measurableEmbedding,
    ← volume_preserving_planePairEquiv.symm.integral_comp
      planePairEquiv.symm.measurableEmbedding]

lemma integrable_comp_slopeRot_planePair {E : Type*} [NormedAddCommGroup E]
    (m : ℝ) {f : EuclideanSpace ℝ (Fin 2) → E} :
    Integrable f ↔ Integrable (fun p : ℝ × ℝ ↦ f (slopeRot m (planePairEquiv.symm p))) := by
  rw [← (slopeRot m).measurePreserving.integrable_comp_emb
      (slopeRot m).toHomeomorph.measurableEmbedding,
    ← volume_preserving_planePairEquiv.symm.integrable_comp_emb
      planePairEquiv.symm.measurableEmbedding]
  rfl

/-- Exact 1D real-quadratic Gaussian integral with purely imaginary linear term. -/
private lemma integral_cexp_neg_real_sq_add_imag {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∫ x : ℝ, cexp (-(a : ℂ) * (x : ℂ) ^ 2 + (y : ℂ) * I * (x : ℂ)) =
      ((√(π / a) * Real.exp (-y ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  have hre : (-(a : ℂ)).re < 0 := by simpa using ha
  have h1 := integral_cexp_quadratic hre ((y : ℂ) * I) 0
  simp only [add_zero, neg_neg, zero_sub] at h1
  rw [h1]
  have hpi : ((π : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((√(π / a) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  have hexp : cexp (-(((y : ℂ) * I) ^ 2 / (4 * -(a : ℂ)))) =
      ((Real.exp (-y ^ 2 / (4 * a)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    rw [mul_pow, I_sq, mul_neg_one]
    push_cast
    field_simp [ha.ne']
  rw [hpi, hexp, Complex.ofReal_mul]

/-- Integrability of a 2D positive-definite real-quadratic Gaussian with imaginary linear phase. -/
lemma integrable_cexp_quad2d {a b c : ℝ} (ha : 0 < a) (hΔ : 0 < c - b ^ 2 / a)
    (ys yt : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      cexp (-((a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2 : ℝ) : ℂ) +
        (((ys * p.1 + yt * p.2 : ℝ) : ℂ) * I))) := by
  set Δ : ℝ := c - b ^ 2 / a
  have hΔ_pos : 0 < Δ := hΔ
  have hquad : ∀ s t : ℝ,
      a * s ^ 2 + 2 * b * s * t + c * t ^ 2 = a * (s + b / a * t) ^ 2 + Δ * t ^ 2 := fun s t ↦ by
    simp only [Δ]; field_simp [ha.ne']; ring
  have hnorm : ∀ p : ℝ × ℝ,
      ‖cexp (-((a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2 : ℝ) : ℂ) +
        (((ys * p.1 + yt * p.2 : ℝ) : ℂ) * I))‖ =
        Real.exp (-a * (p.1 + b / a * p.2) ^ 2) * Real.exp (-Δ * p.2 ^ 2) := fun p ↦ by
    rw [Complex.norm_exp, ← Real.exp_add]
    have hre : (-((a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2 : ℝ) : ℂ) +
        (((ys * p.1 + yt * p.2 : ℝ) : ℂ) * I)).re =
        -(a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2) := by
      rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
    rw [hre, hquad p.1 p.2]; congr 1; ring
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      cexp (-((a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2 : ℝ) : ℂ) +
        (((ys * p.1 + yt * p.2 : ℝ) : ℂ) * I))) := by fun_prop
  refine Integrable.mono'
    (g := fun p : ℝ × ℝ ↦ Real.exp (-a * (p.1 + b / a * p.2) ^ 2) * Real.exp (-Δ * p.2 ^ 2))
    ?_ hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ (hnorm p).le)
  rw [Measure.volume_eq_prod,
    integrable_prod_iff' (by fun_prop : Continuous _).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun t ↦ by
    simpa only using ((integrable_exp_neg_mul_sq ha).comp_add_right (b / a * t)).mul_const
      (Real.exp (-Δ * t ^ 2)), ?_⟩
  have heq : (fun t : ℝ ↦ ∫ s : ℝ, ‖Real.exp (-a * (s + b / a * t) ^ 2) *
      Real.exp (-Δ * t ^ 2)‖) = fun t : ℝ ↦ √(π / a) * Real.exp (-Δ * t ^ 2) := by
    ext t
    simp_rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
      integral_mul_const, integral_add_right_eq_self (fun s : ℝ ↦ Real.exp (-a * s ^ 2)),
      integral_gaussian]
  rw [heq]
  exact (integrable_exp_neg_mul_sq hΔ_pos).const_mul _

/-- Exact 2D Gaussian integral for a positive-definite real quadratic form
$a s^2 + 2 b s t + c t^2$ ($a > 0$, $\Delta := c - b^2/a > 0$) with oscillatory phase
$\exp(i (y_s s + y_t t))$. -/
lemma integral_cexp_quad2d {a b c : ℝ} (ha : 0 < a) (hΔ : 0 < c - b ^ 2 / a)
    (ys yt : ℝ) :
    ∫ p : ℝ × ℝ,
        cexp (-((a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2 : ℝ) : ℂ) +
          (((ys * p.1 + yt * p.2 : ℝ) : ℂ) * I)) =
      ((π / √(a * (c - b ^ 2 / a)) *
          Real.exp (-ys ^ 2 / (4 * a) -
            (yt - b / a * ys) ^ 2 / (4 * (c - b ^ 2 / a))) : ℝ) : ℂ) := by
  set Δ : ℝ := c - b ^ 2 / a
  have hΔ_pos : 0 < Δ := hΔ
  have hint := integrable_cexp_quad2d ha hΔ ys yt
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod_symm _ hint]
  have hinner : ∀ t : ℝ,
      ∫ s : ℝ, cexp (-((a * s ^ 2 + 2 * b * s * t + c * t ^ 2 : ℝ) : ℂ) +
          (((ys * s + yt * t : ℝ) : ℂ) * I)) =
        ((√(π / a) * Real.exp (-ys ^ 2 / (4 * a)) : ℝ) : ℂ) *
          cexp (-(Δ : ℂ) * (t : ℂ) ^ 2 + ((yt - b / a * ys : ℝ) : ℂ) * I * (t : ℂ)) := by
    intro t
    have hsplit : ∀ s : ℝ,
        cexp (-((a * s ^ 2 + 2 * b * s * t + c * t ^ 2 : ℝ) : ℂ) +
            (((ys * s + yt * t : ℝ) : ℂ) * I)) =
          cexp (-(Δ : ℂ) * (t : ℂ) ^ 2 + ((yt - b / a * ys : ℝ) : ℂ) * I * (t : ℂ)) *
            cexp (-(a : ℂ) * ((s + b / a * t : ℝ) : ℂ) ^ 2 +
              (ys : ℂ) * I * ((s + b / a * t : ℝ) : ℂ)) := fun s ↦ by
      rw [← Complex.exp_add]
      congr 1
      simp only [Δ]
      push_cast
      field_simp [ha.ne']
      ring
    simp_rw [hsplit, integral_const_mul,
      integral_add_right_eq_self (fun s : ℝ ↦ cexp (-(a : ℂ) * (s : ℂ) ^ 2 +
        (ys : ℂ) * I * (s : ℂ))),
      integral_cexp_neg_real_sq_add_imag ha ys, mul_comm]
  simp_rw [hinner, integral_const_mul, integral_cexp_neg_real_sq_add_imag hΔ_pos]
  rw [← Complex.ofReal_mul]
  congr 1
  have hsqrt : √(π / a) * √(π / Δ) = π / √(a * Δ) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le, div_mul_div_comm,
      Real.mul_self_sqrt Real.pi_pos.le, ← Real.sqrt_mul ha.le]
  calc √(π / a) * Real.exp (-ys ^ 2 / (4 * a)) *
        (√(π / Δ) * Real.exp (-(yt - b / a * ys) ^ 2 / (4 * Δ)))
      = (√(π / a) * √(π / Δ)) *
          (Real.exp (-ys ^ 2 / (4 * a)) * Real.exp (-(yt - b / a * ys) ^ 2 / (4 * Δ))) := by ring
    _ = π / √(a * Δ) * Real.exp (-ys ^ 2 / (4 * a) - (yt - b / a * ys) ^ 2 / (4 * Δ)) := by
        rw [hsqrt, ← Real.exp_add]; congr 2; ring

end GaussianPlane

/-! ### Elementary series, Katz–Tao shell summation, and angular Gaussian weight bounds -/

section SeriesAndKatzTao

/-- Elementary telescoping bound $\sum_{m=1}^{N} 1 / m^2 \le 2$. -/
lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ m ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases n with _ | k
    · norm_num
    · have hstep : ∑ m ∈ Finset.Ico 1 (k + 2 + 1), (1 : ℝ) / (m : ℝ) ^ 2 ≤
          2 - 1 / ((k + 2 : ℕ) : ℝ) := by
        clear ih
        induction k with
        | zero => norm_num [Finset.sum_Ico_succ_top]
        | succ j ihj =>
          rw [Finset.sum_Ico_succ_top (by omega)]
          have h1 : (1 : ℝ) / ((j + 3 : ℕ) : ℝ) ^ 2 ≤
              1 / ((j + 2 : ℕ) : ℝ) - 1 / ((j + 3 : ℕ) : ℝ) := by
            have h2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
            have h3 : (0 : ℝ) < ((j + 3 : ℕ) : ℝ) := by positivity
            rw [div_sub_div _ _ h2.ne' h3.ne', div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast; nlinarith
          linarith
      have hpos : (0 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) := by positivity
      linarith

/-- General Gaussian tail sum: $\sum_{m=0}^{N-1} (m + 1)^2 \exp(-c m^2) \le 1 + 16 / c^2$ for
$c > 0$. -/
lemma sum_sq_mul_exp_neg_mul_sq_le {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ 2 * Real.exp (-c * (m : ℝ) ^ 2) ≤
      1 + 16 / c ^ 2 := by
  rcases N with _ | M
  · simp only [Finset.range_zero, neg_mul, Finset.sum_empty]; positivity
  · rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos M)]
    have h0 : ((0 : ℕ) + 1 : ℝ) ^ 2 * Real.exp (-c * (0 : ℕ) ^ 2) = 1 := by simp
    rw [h0]
    have hterm : ∀ m ∈ Finset.Ico 1 (M + 1),
        ((m : ℝ) + 1) ^ 2 * Real.exp (-c * (m : ℝ) ^ 2) ≤ (8 / c ^ 2) * (1 / (m : ℝ) ^ 2) := by
      intro m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hexp : c ^ 2 * (m : ℝ) ^ 4 / 2 ≤ Real.exp (c * (m : ℝ) ^ 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ c * (m : ℝ) ^ 2 by positivity) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        nlinarith [show (c * (m : ℝ) ^ 2) ^ 2 / 2 = c ^ 2 * (m : ℝ) ^ 4 / 2 by ring,
          show 0 ≤ c * (m : ℝ) ^ 2 by positivity]
      have hnum : ((m : ℝ) + 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
      rw [show -c * (m : ℝ) ^ 2 = -(c * (m : ℝ) ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      calc ((m : ℝ) + 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := hnum
        _ = (8 / c ^ 2 * (1 / (m : ℝ) ^ 2)) * (c ^ 2 * (m : ℝ) ^ 4 / 2) := by
            field_simp [hc.ne', hm_pos.ne']; ring
        _ ≤ (8 / c ^ 2 * (1 / (m : ℝ) ^ 2)) * Real.exp (c * (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have hsum : ∑ m ∈ Finset.Ico 1 (M + 1),
        ((m : ℝ) + 1) ^ 2 * Real.exp (-c * (m : ℝ) ^ 2) ≤ 16 / c ^ 2 :=
      (Finset.sum_le_sum hterm).trans <| by
        rw [← Finset.mul_sum]
        calc 8 / c ^ 2 * ∑ m ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / (m : ℝ) ^ 2
            ≤ 8 / c ^ 2 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M) (by positivity)
          _ = 16 / c ^ 2 := by ring
    linarith

/-- Shell summation of a Gaussian kernel over a Katz–Tao $(\eta, d, K)$-set at scale $s \ge \eta$:
for $d \le 2$, $c > 0$, $0 < \eta \le s$, and any center $x \in \mathbb{R}^2$,
$\sum_{y \in S} \exp(-c (\mathrm{dist}(y, x) / s)^2) \le (1 + 16 / c^2) K (s / \eta)^d$. -/
lemma sum_exp_neg_div_sq_le_of_isKatzTaoSet
    {d η K s c : ℝ} (hd2 : d ≤ 2) (hη : 0 < η) (hηs : η ≤ s) (hc : 0 < c)
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hKT : Metric.IsKatzTaoSet η d K (S : Set (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ y ∈ S, Real.exp (-c * (dist y x / s) ^ 2) ≤ (1 + 16 / c ^ 2) * K * (s / η) ^ d := by
  classical
  have hs : 0 < s := hη.trans_le hηs
  let shell : EuclideanSpace ℝ (Fin 2) → ℕ := fun y ↦ ⌊dist y x / s⌋₊
  let M : ℕ := (S.image shell).sup id + 1
  have hmaps : ∀ y ∈ S, shell y ∈ Finset.range M := fun y hy ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_image_of_mem shell hy)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hK0 : 0 ≤ K := by
    have h0 := hKT.ncard_inter_closedBall_le x le_rfl
    rw [div_self hη.ne', Real.one_rpow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  have hshell_le : ∀ m : ℕ,
      ∑ y ∈ S.filter (fun y ↦ shell y = m), Real.exp (-c * (dist y x / s) ^ 2) ≤
        K * (s / η) ^ d * (((m : ℝ) + 1) ^ 2 * Real.exp (-c * (m : ℝ) ^ 2)) := by
    intro m
    have hpt : ∀ y ∈ S.filter (fun y ↦ shell y = m),
        Real.exp (-c * (dist y x / s) ^ 2) ≤ Real.exp (-c * (m : ℝ) ^ 2) := fun y hy ↦ by
      have hm : (m : ℝ) ≤ dist y x / s := by
        rw [← (Finset.mem_filter.mp hy).2]
        exact Nat.floor_le (div_nonneg dist_nonneg hs.le)
      have hsq : (m : ℝ) ^ 2 ≤ (dist y x / s) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hsub : ((S.filter fun y ↦ shell y = m : Finset _) : Set _) ⊆
        (S : Set _) ∩ Metric.closedBall x (((m : ℝ) + 1) * s) := by
      intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter] at hy
      refine ⟨hy.1, ?_⟩
      rw [Metric.mem_closedBall]
      have hlt : dist y x / s < (m : ℝ) + 1 := by
        rw [← hy.2]; exact Nat.lt_floor_add_one _
      exact ((div_lt_iff₀ hs).mp hlt).le
    have hcard : ((S.filter fun y ↦ shell y = m).card : ℝ) ≤
        K * ((((m : ℝ) + 1) * s) / η) ^ d := by
      have hnc : ((S.filter fun y ↦ shell y = m).card : ℝ) ≤
          (((S : Set _) ∩ Metric.closedBall x (((m : ℝ) + 1) * s)).ncard : ℝ) := by
        rw [← Set.ncard_coe_finset]
        exact_mod_cast Set.ncard_le_ncard hsub (S.finite_toSet.inter_of_left _)
      exact hnc.trans (hKT.ncard_inter_closedBall_le x (by nlinarith [Nat.cast_nonneg (α := ℝ) m]))
    have hpow : ((((m : ℝ) + 1) * s) / η) ^ d ≤ ((m : ℝ) + 1) ^ 2 * (s / η) ^ d := by
      rw [mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      calc ((m : ℝ) + 1) ^ d ≤ ((m : ℝ) + 1) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 hd2
        _ = ((m : ℝ) + 1) ^ 2 := by norm_cast
    calc ∑ y ∈ S.filter (fun y ↦ shell y = m), Real.exp (-c * (dist y x / s) ^ 2)
        ≤ ∑ _y ∈ S.filter (fun y ↦ shell y = m), Real.exp (-c * (m : ℝ) ^ 2) :=
          Finset.sum_le_sum hpt
      _ = ((S.filter fun y ↦ shell y = m).card : ℝ) * Real.exp (-c * (m : ℝ) ^ 2) := by simp
      _ ≤ (K * ((((m : ℝ) + 1) * s) / η) ^ d) * Real.exp (-c * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ ≤ (K * (((m : ℝ) + 1) ^ 2 * (s / η) ^ d)) * Real.exp (-c * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK0) (Real.exp_nonneg _)
      _ = K * (s / η) ^ d * (((m : ℝ) + 1) ^ 2 * Real.exp (-c * (m : ℝ) ^ 2)) := by ring
  calc ∑ m ∈ Finset.range M,
        ∑ y ∈ S.filter (fun y ↦ shell y = m), Real.exp (-c * (dist y x / s) ^ 2)
      ≤ ∑ m ∈ Finset.range M,
          K * (s / η) ^ d * (((m : ℝ) + 1) ^ 2 * Real.exp (-c * (m : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun m _ ↦ hshell_le m
    _ = K * (s / η) ^ d * ∑ m ∈ Finset.range M,
          ((m : ℝ) + 1) ^ 2 * Real.exp (-c * (m : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ K * (s / η) ^ d * (1 + 16 / c ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_sq_mul_exp_neg_mul_sq_le hc M) (by positivity)
    _ = (1 + 16 / c ^ 2) * K * (s / η) ^ d := by ring

/-- Center slope of the $j$-th bin in the uniform partition of $[-1, 1]$ into $2M$ subintervals of
width $1/M$. -/
noncomputable def slopeBinCenter (M : ℕ) (j : Fin (2 * M)) : ℝ :=
  -1 + ((j : ℝ) + 1 / 2) / (M : ℝ)

/-- Definitional unfolding of `Metric.slopeBinCenter`. -/
lemma slopeBinCenter_def (M : ℕ) (j : Fin (2 * M)) :
    slopeBinCenter M j = -1 + ((j : ℝ) + 1 / 2) / (M : ℝ) := rfl

lemma abs_slopeBinCenter_le_one {M : ℕ} (hM : 0 < M) (j : Fin (2 * M)) :
    |slopeBinCenter M j| ≤ 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj_lt : (j : ℝ) + 1 ≤ 2 * (M : ℝ) := by
    have : (j : ℕ) + 1 ≤ 2 * M := j.isLt
    exact_mod_cast this
  rw [slopeBinCenter_def, abs_le]
  constructor
  · have : (0 : ℝ) ≤ ((j : ℝ) + 1 / 2) / (M : ℝ) := by positivity
    linarith
  · have : ((j : ℝ) + 1 / 2) / (M : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hM_pos]; linarith
    linarith

private lemma inner_slopeU_slopeBinCenter_sq_ge {M : ℕ} (hM : 0 < M)
    (ξ : EuclideanSpace ℝ (Fin 2)) (j : Fin (2 * M)) :
    (ξ 0 + slopeBinCenter M j * ξ 1) ^ 2 / 2 ≤ ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2 := by
  set m := slopeBinCenter M j
  have hm1 : |m| ≤ 1 := abs_slopeBinCenter_le_one hM j
  have hm2 : m ^ 2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  have hden : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hden_le : 1 + m ^ 2 ≤ 2 := by linarith
  rw [inner_plane_eq]
  have heq : ξ 0 * (1 / √(1 + m ^ 2)) + ξ 1 * (m / √(1 + m ^ 2)) =
      (ξ 0 + m * ξ 1) / √(1 + m ^ 2) := by ring
  change (ξ 0 * (1 / √(1 + m ^ 2)) + ξ 1 * (m / √(1 + m ^ 2))) ^ 2 ≥ _
  rw [ge_iff_le, heq, div_pow, hden]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le

private lemma sum_exp_slopeBin_weight_le_horizontal {ρ : ℝ} (hρ : 1 ≤ ρ) {M : ℕ}
    (hM_pos : 0 < M) (hM_hi : (M : ℝ) ≤ 2 * ρ) {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ρ ≤ ‖ξ‖) (hcase : |ξ 1| ≤ |ξ 0| / 2) :
    ∑ j : Fin (2 * M), Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2) ≤ 40 := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hξ0_sq : 4 / 5 * ρ ^ 2 ≤ ξ 0 ^ 2 := by
    have hsq : ρ ^ 2 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by
      rw [← norm_sq_plane_eq]; exact pow_le_pow_left₀ hρ_pos.le hξ 2
    have h1 : ξ 1 ^ 2 ≤ ξ 0 ^ 2 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg (ξ 1)) hcase 2
      rw [sq_abs, div_pow, sq_abs] at this; linarith
    linarith
  have hterm : ∀ j : Fin (2 * M),
      Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2) ≤
        Real.exp (-π / 5 * ρ ^ 2) := fun j ↦ by
    apply Real.exp_le_exp.mpr
    have hm1 : |slopeBinCenter M j| ≤ 1 := abs_slopeBinCenter_le_one hM_pos j
    have habs : |ξ 0| / 2 ≤ |ξ 0 + slopeBinCenter M j * ξ 1| := by
      have htri : |ξ 0| - |slopeBinCenter M j * ξ 1| ≤ |ξ 0 + slopeBinCenter M j * ξ 1| := by
        have := abs_sub_abs_le_abs_sub (ξ 0) (-(slopeBinCenter M j * ξ 1))
        simpa [sub_neg_eq_add, abs_neg] using this
      have hmul : |slopeBinCenter M j * ξ 1| ≤ |ξ 1| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hm1
      linarith
    have hsq_sum : (ξ 0 ^ 2) / 4 ≤ (ξ 0 + slopeBinCenter M j * ξ 1) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) habs 2
      rw [div_pow, sq_abs, sq_abs] at this; linarith
    have hsq_in : ρ ^ 2 / 10 ≤ ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2 := by
      have := inner_slopeU_slopeBinCenter_sq_ge hM_pos ξ j; linarith
    nlinarith [Real.pi_pos]
  calc ∑ j : Fin (2 * M), Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2)
      ≤ ∑ _j : Fin (2 * M), Real.exp (-π / 5 * ρ ^ 2) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 2 * (M : ℝ) * Real.exp (-π / 5 * ρ ^ 2) := by simp [mul_assoc]
    _ ≤ 4 * ρ * Real.exp (-π / 5 * ρ ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    _ ≤ 40 := by
        have hexp : π / 5 * ρ ^ 2 ≤ Real.exp (π / 5 * ρ ^ 2) := by
          linarith [Real.add_one_le_exp (π / 5 * ρ ^ 2)]
        have h1 : 4 * ρ * Real.exp (-π / 5 * ρ ^ 2) = 4 * ρ / Real.exp (π / 5 * ρ ^ 2) := by
          rw [show -π / 5 * ρ ^ 2 = -(π / 5 * ρ ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
        rw [h1, div_le_iff₀ (Real.exp_pos _)]
        have hpi : (3 : ℝ) < π := Real.pi_gt_three
        have hρ2 : ρ ≤ ρ ^ 2 := by nlinarith
        nlinarith

private lemma sum_exp_slopeBin_tail_le {M : ℕ} {ξ : EuclideanSpace ℝ (Fin 2)} {tStar : ℝ}
    (hdist : ∀ j : Fin (2 * M),
      ((j : ℝ) - tStar) ^ 2 / 40 ≤ ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2)
    {S : Finset (Fin (2 * M))} {f : Fin (2 * M) → ℕ}
    (hf_pos : ∀ j ∈ S, 1 ≤ f j) (hf_inj : Set.InjOn f S)
    (hf_le : ∀ j ∈ S, (f j : ℝ) ^ 2 ≤ ((j : ℝ) - tStar) ^ 2) :
    ∑ j ∈ S, Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2) ≤ 40 / 3 := by
  let N : ℕ := (S.image f).sup id + 1
  have hf_mem : ∀ j ∈ S, f j ∈ Finset.Ico 1 (N + 1) := by
    intro j hj
    rw [Finset.mem_Ico]
    exact ⟨hf_pos j hj, Nat.lt_succ_of_le (Nat.le_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_image_of_mem f hj)))⟩
  have hpt : ∀ j ∈ S,
      Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2) ≤
        (20 / 3) * (1 / (f j : ℝ) ^ 2) := fun j hj ↦ by
    have hf1 : (1 : ℝ) ≤ (f j : ℝ) := by exact_mod_cast hf_pos j hj
    have h1 : Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2) ≤
        Real.exp (-(π / 20) * (f j : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have := hdist j
      have := hf_le j hj
      nlinarith [Real.pi_pos]
    refine h1.trans ?_
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have hx2 : 0 < (f j : ℝ) ^ 2 := by positivity
    have hlin : (3 / 20) * (f j : ℝ) ^ 2 ≤ Real.exp ((π / 20) * (f j : ℝ) ^ 2) := by
      have := Real.add_one_le_exp ((π / 20) * (f j : ℝ) ^ 2); nlinarith
    rw [show -(π / 20) * (f j : ℝ) ^ 2 = -((π / 20) * (f j : ℝ) ^ 2) by ring, Real.exp_neg,
      ← one_div, div_le_iff₀ (Real.exp_pos _)]
    calc (1 : ℝ) = (20 / 3 * (1 / (f j : ℝ) ^ 2)) * ((3 / 20) * (f j : ℝ) ^ 2) := by
          field_simp [hx2.ne']
      _ ≤ (20 / 3 * (1 / (f j : ℝ) ^ 2)) * Real.exp ((π / 20) * (f j : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
  calc ∑ j ∈ S, Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2)
      ≤ ∑ j ∈ S, (20 / 3) * (1 / (f j : ℝ) ^ 2) := Finset.sum_le_sum hpt
    _ = (20 / 3) * ∑ j ∈ S, (1 : ℝ) / (f j : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (20 / 3) * ∑ m ∈ S.image f, (1 : ℝ) / (m : ℝ) ^ 2 := by rw [Finset.sum_image hf_inj]
    _ ≤ (20 / 3) * ∑ m ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ ↦ by positivity) (by positivity)
        intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        exact hf_mem j hj
    _ ≤ (20 / 3) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two N) (by positivity)
    _ = 40 / 3 := by ring

private lemma sum_exp_slopeBin_weight_le_vertical {ρ : ℝ} (hρ : 1 ≤ ρ) {M : ℕ}
    (hM_pos : 0 < M) (hM_hi : (M : ℝ) ≤ 2 * ρ) {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ρ ≤ ‖ξ‖) (hcase : |ξ 0| / 2 < |ξ 1|) :
    ∑ j : Fin (2 * M), Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2) ≤ 40 := by
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hξ1_sq : ρ ^ 2 / 5 ≤ ξ 1 ^ 2 := by
    have hsq : ρ ^ 2 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by
      rw [← norm_sq_plane_eq]; exact pow_le_pow_left₀ hρ_pos.le hξ 2
    have h0 : ξ 0 ^ 2 ≤ 4 * ξ 1 ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hcase.le 2
      rw [div_pow, sq_abs, sq_abs] at this; linarith
    linarith
  have hξ1_ne : ξ 1 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hξ1_sq; nlinarith [sq_pos_of_pos hρ_pos]
  set mStar : ℝ := -(ξ 0 / ξ 1)
  set tStar : ℝ := (mStar + 1) * (M : ℝ) - 1 / 2
  have hdist_sharp : ∀ j : Fin (2 * M),
      ((j : ℝ) - tStar) ^ 2 / 40 ≤ ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2 := fun j ↦ by
    have hdiff : ξ 0 + slopeBinCenter M j * ξ 1 = ξ 1 * ((j : ℝ) - tStar) / (M : ℝ) := by
      simp only [slopeBinCenter_def, tStar, mStar]
      field_simp [hM_rpos.ne', hξ1_ne]; ring
    have hsq : (ξ 0 + slopeBinCenter M j * ξ 1) ^ 2 / 2 =
        ξ 1 ^ 2 * ((j : ℝ) - tStar) ^ 2 / (2 * (M : ℝ) ^ 2) := by
      rw [hdiff]; ring
    refine le_trans ?_ (inner_slopeU_slopeBinCenter_sq_ge hM_pos ξ j)
    rw [hsq]
    have hM2 : (M : ℝ) ^ 2 ≤ 4 * ρ ^ 2 := by nlinarith
    have hratio : (1 : ℝ) / 40 ≤ ξ 1 ^ 2 / (2 * (M : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    calc ((j : ℝ) - tStar) ^ 2 / 40
        = (1 / 40) * ((j : ℝ) - tStar) ^ 2 := by ring
      _ ≤ (ξ 1 ^ 2 / (2 * (M : ℝ) ^ 2)) * ((j : ℝ) - tStar) ^ 2 :=
          mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
      _ = ξ 1 ^ 2 * ((j : ℝ) - tStar) ^ 2 / (2 * (M : ℝ) ^ 2) := by ring
  set k0 : ℤ := ⌊tStar⌋
  have hk0_le : (k0 : ℝ) ≤ tStar := Int.floor_le tStar
  have hk0_lt : tStar < (k0 : ℝ) + 1 := Int.lt_floor_add_one tStar
  let S_near : Finset (Fin (2 * M)) := Finset.univ.filter fun j ↦
    k0 - 1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ k0 + 1
  let S_hi : Finset (Fin (2 * M)) := Finset.univ.filter fun j ↦ k0 + 2 ≤ (j : ℤ)
  let S_lo : Finset (Fin (2 * M)) := Finset.univ.filter fun j ↦ (j : ℤ) ≤ k0 - 2
  have hcover : (Finset.univ : Finset (Fin (2 * M))) = S_near ∪ (S_hi ∪ S_lo) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
      S_near, S_hi, S_lo]; omega
  have hdisj1 : Disjoint S_near (S_hi ∪ S_lo) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_union, Finset.mem_filter, S_near, S_hi, S_lo] at hj1 hj2; omega
  have hdisj2 : Disjoint S_hi S_lo := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_filter, S_hi, S_lo] at hj1 hj2; omega
  have hnear_sum : ∑ j ∈ S_near,
      Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2) ≤ 3 := by
    have hcard : S_near.card ≤ 3 := by
      have hinj : ∀ j ∈ S_near, ((j : ℤ) - (k0 - 1)).toNat ∈ Finset.range 3 := by
        intro j hj; simp only [Finset.mem_filter, S_near] at hj; rw [Finset.mem_range]; omega
      simpa using Finset.card_le_card_of_injOn
        (fun j : Fin (2 * M) ↦ ((j : ℤ) - (k0 - 1)).toNat) hinj (by
          intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb
          dsimp only at hab; apply Fin.ext; omega)
    calc ∑ j ∈ S_near, Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2)
        ≤ ∑ _j ∈ S_near, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
            Real.exp_le_one_iff.mpr (by
              have : 0 ≤ 2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2 := by positivity
              linarith)
      _ = (S_near.card : ℝ) := by simp
      _ ≤ 3 := by exact_mod_cast hcard
  have hhi_sum : ∑ j ∈ S_hi,
      Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2) ≤ 40 / 3 := by
    refine sum_exp_slopeBin_tail_le hdist_sharp (f := fun j ↦ ((j : ℤ) - (k0 + 1)).toNat) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, S_hi] at hj; omega
    · intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp only at hab; apply Fin.ext; omega
    · intro j hj; simp only [Finset.mem_filter, S_hi] at hj
      have hnn : 0 ≤ (j : ℤ) - (k0 + 1) := by omega
      have hcast : ((((j : ℤ) - (k0 + 1)).toNat : ℕ) : ℝ) = (j : ℝ) - ((k0 : ℝ) + 1) := by
        have hz : ((((j : ℤ) - (k0 + 1)).toNat : ℕ) : ℤ) = (j : ℤ) - (k0 + 1) :=
          Int.toNat_of_nonneg hnn
        have hr := congrArg (Int.cast (R := ℝ)) hz
        push_cast at hr; exact hr
      rw [hcast]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hlo_sum : ∑ j ∈ S_lo,
      Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2) ≤ 40 / 3 := by
    refine sum_exp_slopeBin_tail_le hdist_sharp (f := fun j ↦ (k0 - 1 - (j : ℤ)).toNat) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, S_lo] at hj; omega
    · intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp only at hab; apply Fin.ext; omega
    · intro j hj; simp only [Finset.mem_filter, S_lo] at hj
      have hnn : 0 ≤ k0 - 1 - (j : ℤ) := by omega
      have hcast : (((k0 - 1 - (j : ℤ)).toNat : ℕ) : ℝ) = (k0 : ℝ) - 1 - (j : ℝ) := by
        have hz : (((k0 - 1 - (j : ℤ)).toNat : ℕ) : ℤ) = k0 - 1 - (j : ℤ) :=
          Int.toNat_of_nonneg hnn
        have hr := congrArg (Int.cast (R := ℝ)) hz
        push_cast at hr; exact hr
      rw [hcast]
      have h := pow_le_pow_left₀ (by linarith) (show (k0 : ℝ) - 1 - (j : ℝ) ≤ tStar - (j : ℝ) by
        linarith) 2
      nlinarith
  rw [hcover, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  linarith

/-- Uniform $O(1)$ bound on the sum of angular Gaussian weights over the $2M$ slope bins at
frequencies $\|\xi\| \ge \rho \ge 1$ with $M = \lceil \rho \rceil$:
$\sum_{j=0}^{2M-1} \exp(-2\pi \langle \xi, u_{m_j} \rangle^2) \le 40$. -/
lemma sum_exp_slopeBin_weight_le {ρ : ℝ} (hρ : 1 ≤ ρ) {M : ℕ}
    (hM_lo : ρ ≤ (M : ℝ)) (hM_hi : (M : ℝ) ≤ 2 * ρ)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ρ ≤ ‖ξ‖) :
    ∑ j : Fin (2 * M), Real.exp (-2 * π * ⟪ξ, slopeU (slopeBinCenter M j)⟫_ℝ ^ 2) ≤ 40 := by
  have hM_pos : 0 < M := by
    by_contra h
    have h0 : M = 0 := Nat.eq_zero_of_not_pos h
    subst h0; simp at hM_lo; linarith
  by_cases hcase : |ξ 1| ≤ |ξ 0| / 2
  · exact sum_exp_slopeBin_weight_le_horizontal hρ hM_pos hM_hi hξ hcase
  · exact sum_exp_slopeBin_weight_le_vertical hρ hM_pos hM_hi hξ (not_le.mp hcase)

end SeriesAndKatzTao

end Metric
