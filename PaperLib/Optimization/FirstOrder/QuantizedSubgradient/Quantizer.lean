module

public import PaperLib.Optimization.SlidingMode.Quantization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign

/-!
# Centered Scalar, Radial Hilbert, and Coordinatewise Uniform Quantizers

This module formalizes uniform floor-midpoint quantization centered at a reference point `x'`
across three canonical geometries used in quantized distributed optimization and control:

1. **Centered scalar uniform quantizer (`PaperLib.Optimization.centeredUniformQuantize1D`)**:
   floor-midpoint uniform quantization on `ℝ` around `x'` built from `Real.sign` and
   `SlidingMode.quantizationStep`, together with the half-step bound identity
   `SlidingMode.quantizationBound ℓ b = ℓ / 2 ^ (b + 1)`, fixed-point preservation at `x'`,
   translation equivariance, odd reflection symmetry around `x'`, the tight half-step error bound
   `|Q(x', x) - x| ≤ ℓ / 2 ^ (b + 1)` for `0 < ℓ`, exact midpoint attainment at
   `x = x' + ℓ / 2 ^ (b + 1)`, and a counterexample at `ℓ = 0` showing that `0 < ℓ` cannot be
   relaxed to `0 ≤ ℓ`.
2. **Radial uniform quantizer (`PaperLib.Optimization.radialUniformQuantize`)**: polar
   quantization on any real normed vector space `E`, establishing translation equivariance,
   `ℝ`-linear-isometry equivariance (`PaperLib.Optimization.map_radialUniformQuantize`), exact
   reduction to `centeredUniformQuantize1D` on `ℝ`, the dimension-free error bound
   `‖Q(x', x) - x‖ ≤ ℓ / 2 ^ (b + 1)` for `0 < ℓ`, and midpoint attainment on every nontrivial
   normed space `E`.
3. **Coordinatewise Euclidean uniform quantizer (`PaperLib.Optimization.coordUniformQuantize`)**:
   componentwise uniform quantization on `EuclideanSpace ℝ ι`, establishing coordinatewise bounds,
   the sharp Euclidean bound `‖Q(x', x) - x‖ ≤ √|ι| * (ℓ / 2 ^ (b + 1))`, coincidence with
   `radialUniformQuantize` when `Unique ι`, and diagonal midpoint attainment for every finite `ι`.

## Main definitions

* `PaperLib.Optimization.centeredUniformQuantize1D`: centered scalar floor-midpoint uniform
  quantizer on `ℝ`.
* `PaperLib.Optimization.radialUniformQuantize`: radial uniform quantizer on a real normed space.
* `PaperLib.Optimization.coordUniformQuantize`: coordinatewise uniform quantizer on
  `EuclideanSpace ℝ ι`.

## Main results

* `PaperLib.Optimization.quantizationBound_eq_div_pow_succ`,
  `PaperLib.Optimization.centeredUniformQuantize1D_add_right`,
  `PaperLib.Optimization.centeredUniformQuantize1D_sub_center_neg`,
  `PaperLib.Optimization.abs_centeredUniformQuantize1D_sub_le`,
  `PaperLib.Optimization.exists_abs_centeredUniformQuantize1D_sub_eq`,
  `PaperLib.Optimization.exists_abs_centeredUniformQuantize1D_zero_gt`.
* `PaperLib.Optimization.map_radialUniformQuantize`,
  `PaperLib.Optimization.radialUniformQuantize_real_eq`,
  `PaperLib.Optimization.norm_radialUniformQuantize_sub_le`,
  `PaperLib.Optimization.exists_norm_radialUniformQuantize_sub_eq`.
* `PaperLib.Optimization.abs_coordUniformQuantize_sub_le`,
  `PaperLib.Optimization.norm_coordUniformQuantize_sub_le`,
  `PaperLib.Optimization.coordUniformQuantize_eq_radialUniformQuantize_of_unique`,
  `PaperLib.Optimization.exists_norm_coordUniformQuantize_sub_eq`.

## References

* Y. Nesterov, *Introductory Lectures on Convex Optimization*, Applied Optimization, Vol. 87,
  Springer, 2004, `doi:10.1007/978-1-4419-8853-9`.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, CMS Books in Mathematics, Springer, 2017, `doi:10.1007/978-3-319-48311-5`.
* A. Nedić, A. Olshevsky, A. Ozdaglar, and J. N. Tsitsiklis, *Distributed subgradient methods
  and quantization effects*, Proc. 47th IEEE Conference on Decision and Control (CDC), 2008,
  `doi:10.1109/cdc.2008.4738860`.
* S. M. Dibaji, H. Ishii, and R. Tempo, *Resilient randomized quantized consensus*, Proc. 2016
  American Control Conference (ACC), 2016, `doi:10.1109/acc.2016.7526165`.
-/

public section

namespace PaperLib.Optimization

section CenteredScalarQuantizer

/-- The half-LSB quantization error bound `SlidingMode.quantizationBound ℓ b` equals
`ℓ / 2 ^ (b + 1)`. -/
theorem quantizationBound_eq_div_pow_succ (ℓ : ℝ) (b : ℕ) :
    SlidingMode.quantizationBound ℓ b = ℓ / (2 : ℝ) ^ (b + 1) := by
  rw [SlidingMode.quantizationBound_def, pow_succ]
  ring

private lemma sign_mul_abs (u : ℝ) : Real.sign u * |u| = u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.sign_of_neg hu, abs_of_neg hu, neg_one_mul, neg_neg]
  · simp
  · rw [Real.sign_of_pos hu, abs_of_pos hu, one_mul]

private lemma abs_sign_le_one (u : ℝ) : |Real.sign u| ≤ 1 := by
  rcases Real.sign_apply_eq u with h | h | h <;> rw [h] <;> norm_num

/-- Centered scalar floor-midpoint uniform quantizer with range `ℓ`, bit depth `b`, and reference
center `x'`, mapping `x` to `x' + Real.sign (x - x') * Δ * ⌊|x - x'| / Δ + 1 / 2⌋` where
`Δ = SlidingMode.quantizationStep ℓ b`. -/
noncomputable def centeredUniformQuantize1D (ℓ : ℝ) (b : ℕ) (x' x : ℝ) : ℝ :=
  x' + Real.sign (x - x') * SlidingMode.quantizationStep ℓ b *
    (⌊|x - x'| / SlidingMode.quantizationStep ℓ b + 1 / 2⌋ : ℝ)

/-- Definitional unfolding of `PaperLib.Optimization.centeredUniformQuantize1D`. -/
theorem centeredUniformQuantize1D_def (ℓ : ℝ) (b : ℕ) (x' x : ℝ) :
    centeredUniformQuantize1D ℓ b x' x =
      x' + Real.sign (x - x') * SlidingMode.quantizationStep ℓ b *
        (⌊|x - x'| / SlidingMode.quantizationStep ℓ b + 1 / 2⌋ : ℝ) := by rfl

@[simp, grind =]
theorem centeredUniformQuantize1D_self (ℓ : ℝ) (b : ℕ) (x' : ℝ) :
    centeredUniformQuantize1D ℓ b x' x' = x' := by
  simp [centeredUniformQuantize1D_def]

/-- Translation equivariance of `centeredUniformQuantize1D` under a common shift `c`. -/
theorem centeredUniformQuantize1D_add_right (ℓ : ℝ) (b : ℕ) (x' x c : ℝ) :
    centeredUniformQuantize1D ℓ b (x' + c) (x + c) =
      centeredUniformQuantize1D ℓ b x' x + c := by
  rw [centeredUniformQuantize1D_def, centeredUniformQuantize1D_def, add_sub_add_right_eq_sub]
  ring

/-- Global sign-reflection equivariance of `centeredUniformQuantize1D`. -/
theorem centeredUniformQuantize1D_neg (ℓ : ℝ) (b : ℕ) (x' x : ℝ) :
    centeredUniformQuantize1D ℓ b (-x') (-x) = -centeredUniformQuantize1D ℓ b x' x := by
  have hsub : -x - -x' = -(x - x') := by ring
  rw [centeredUniformQuantize1D_def, centeredUniformQuantize1D_def, hsub, Real.sign_neg, abs_neg]
  ring

/-- Odd reflection symmetry of `centeredUniformQuantize1D` around its reference center `x'`. -/
theorem centeredUniformQuantize1D_sub_center_neg (ℓ : ℝ) (b : ℕ) (x' u : ℝ) :
    centeredUniformQuantize1D ℓ b x' (x' - u) - x' =
      -(centeredUniformQuantize1D ℓ b x' (x' + u) - x') := by
  have h1 : x' - u - x' = -u := by ring
  have h2 : x' + u - x' = u := by ring
  rw [centeredUniformQuantize1D_def, centeredUniformQuantize1D_def, h1, h2, Real.sign_neg, abs_neg]
  ring

private lemma abs_floor_add_half_sub_le (r : ℝ) :
    |(⌊r + 1 / 2⌋ : ℝ) - r| ≤ 1 / 2 := by
  have hle : (⌊r + 1 / 2⌋ : ℝ) ≤ r + 1 / 2 := Int.floor_le (r + 1 / 2)
  have hlt : r + 1 / 2 < (⌊r + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (r + 1 / 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Tight half-step quantization error bound for `centeredUniformQuantize1D`: for every `0 < ℓ`,
bit depth `b`, center `x'`, and input `x`, the quantization error is at most
`SlidingMode.quantizationBound ℓ b`. -/
theorem abs_centeredUniformQuantize1D_sub_le {ℓ : ℝ} (hℓ : 0 < ℓ) (b : ℕ) (x' x : ℝ) :
    |centeredUniformQuantize1D ℓ b x' x - x| ≤ SlidingMode.quantizationBound ℓ b := by
  set Δ := SlidingMode.quantizationStep ℓ b with hΔ_def
  have hΔ : 0 < Δ := SlidingMode.quantizationStep_pos hℓ b
  set u := x - x' with hu_def
  have hu : u = Real.sign u * (|u| / Δ) * Δ := by
    have hdiv : |u| / Δ * Δ = |u| := div_mul_cancel₀ |u| hΔ.ne'
    calc
      u = Real.sign u * |u| := (sign_mul_abs u).symm
      _ = Real.sign u * (|u| / Δ * Δ) := by rw [hdiv]
      _ = Real.sign u * (|u| / Δ) * Δ := by ring
  have hdiff :
      centeredUniformQuantize1D ℓ b x' x - x =
        Real.sign u * Δ * ((⌊|u| / Δ + 1 / 2⌋ : ℝ) - |u| / Δ) := by
    rw [centeredUniformQuantize1D_def, ← hΔ_def, ← hu_def]
    calc
      x' + Real.sign u * Δ * (⌊|u| / Δ + 1 / 2⌋ : ℝ) - x
          = Real.sign u * Δ * (⌊|u| / Δ + 1 / 2⌋ : ℝ) - u := by
            rw [hu_def]; ring
      _ = Real.sign u * Δ * (⌊|u| / Δ + 1 / 2⌋ : ℝ) - Real.sign u * (|u| / Δ) * Δ :=
            congrArg (Real.sign u * Δ * (⌊|u| / Δ + 1 / 2⌋ : ℝ) - ·) hu
      _ = Real.sign u * Δ * ((⌊|u| / Δ + 1 / 2⌋ : ℝ) - |u| / Δ) := by ring
  rw [hdiff, abs_mul, abs_mul, abs_of_pos hΔ, SlidingMode.quantizationBound_eq_half_step, ← hΔ_def]
  have h1 : |Real.sign u| * Δ ≤ Δ :=
    mul_le_of_le_one_left hΔ.le (abs_sign_le_one u)
  have h2 : |Real.sign u| * Δ * |(⌊|u| / Δ + 1 / 2⌋ : ℝ) - |u| / Δ| ≤ Δ * (1 / 2) :=
    mul_le_mul h1 (abs_floor_add_half_sub_le (|u| / Δ)) (abs_nonneg _) hΔ.le
  linarith

/-- Explicit `ℓ / 2 ^ (b + 1)` form of the scalar uniform quantization error bound. -/
theorem abs_centeredUniformQuantize1D_sub_le_div_pow_succ {ℓ : ℝ} (hℓ : 0 < ℓ) (b : ℕ)
    (x' x : ℝ) :
    |centeredUniformQuantize1D ℓ b x' x - x| ≤ ℓ / (2 : ℝ) ^ (b + 1) := by
  rw [← quantizationBound_eq_div_pow_succ]
  exact abs_centeredUniformQuantize1D_sub_le hℓ b x' x

/-- At the cell midpoint `x' + SlidingMode.quantizationBound ℓ b` (`0 < ℓ`), the scalar uniform
quantizer attains the exact half-step error `SlidingMode.quantizationBound ℓ b`. -/
theorem abs_centeredUniformQuantize1D_add_quantizationBound_sub {ℓ : ℝ} (hℓ : 0 < ℓ) (b : ℕ)
    (x' : ℝ) :
    |centeredUniformQuantize1D ℓ b x' (x' + SlidingMode.quantizationBound ℓ b) -
        (x' + SlidingMode.quantizationBound ℓ b)| =
      SlidingMode.quantizationBound ℓ b := by
  set Δ := SlidingMode.quantizationStep ℓ b with hΔ_def
  set δ := SlidingMode.quantizationBound ℓ b with hδ_def
  have hΔ : 0 < Δ := SlidingMode.quantizationStep_pos hℓ b
  have hδ : 0 < δ := SlidingMode.quantizationBound_pos hℓ b
  have hδ_eq : δ = (1 / 2 : ℝ) * Δ := by
    rw [hδ_def, SlidingMode.quantizationBound_eq_half_step, ← hΔ_def]
  have hsub : x' + δ - x' = δ := by ring
  have hratio : |δ| / Δ + 1 / 2 = 1 := by
    rw [abs_of_pos hδ, hδ_eq]
    field_simp [hΔ.ne']
    ring
  rw [centeredUniformQuantize1D_def, ← hΔ_def, hsub, Real.sign_of_pos hδ, hratio, Int.floor_one,
    Int.cast_one]
  have herr : x' + 1 * Δ * 1 - (x' + δ) = δ := by
    rw [hδ_eq]; ring
  rw [herr, abs_of_pos hδ]

/-- Sharpness of the scalar half-step quantization bound: for every `0 < ℓ`, bit depth `b`, and
center `x'`, there exists `x : ℝ` attaining `|centeredUniformQuantize1D ℓ b x' x - x| =
SlidingMode.quantizationBound ℓ b`. -/
theorem exists_abs_centeredUniformQuantize1D_sub_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (b : ℕ) (x' : ℝ) :
    ∃ x : ℝ, |centeredUniformQuantize1D ℓ b x' x - x| = SlidingMode.quantizationBound ℓ b :=
  ⟨x' + SlidingMode.quantizationBound ℓ b,
    abs_centeredUniformQuantize1D_add_quantizationBound_sub hℓ b x'⟩

/-- Strict positivity `0 < ℓ` in `abs_centeredUniformQuantize1D_sub_le` cannot be weakened to
`0 ≤ ℓ`: at `ℓ = 0`, the half-step bound vanishes whereas `x = x' + 1` incurs unit quantization
error. -/
theorem exists_abs_centeredUniformQuantize1D_zero_gt (b : ℕ) (x' : ℝ) :
    ∃ x : ℝ, SlidingMode.quantizationBound 0 b < |centeredUniformQuantize1D 0 b x' x - x| := by
  refine ⟨x' + 1, ?_⟩
  have hstep : SlidingMode.quantizationStep 0 b = 0 := by
    rw [SlidingMode.quantizationStep_def, zero_div]
  have hbnd : SlidingMode.quantizationBound 0 b = 0 := by
    rw [SlidingMode.quantizationBound_eq_half_step, hstep, mul_zero]
  rw [hbnd, centeredUniformQuantize1D_def, hstep]
  have hdiff : x' + Real.sign (x' + 1 - x') * 0 * (⌊|x' + 1 - x'| / 0 + 1 / 2⌋ : ℝ) - (x' + 1) =
      -1 := by ring
  rw [hdiff]
  norm_num

end CenteredScalarQuantizer

section RadialQuantizer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial uniform quantizer on a real normed space `E` with range `ℓ`, bit depth `b`, and
reference center `x'`, quantizing the radial distance `‖x - x'‖` along the unit direction
`‖x - x'‖⁻¹ • (x - x')` (and returning `x'` at `x = x'`). -/
noncomputable def radialUniformQuantize (ℓ : ℝ) (b : ℕ) (x' x : E) : E :=
  x' + ((SlidingMode.quantizationStep ℓ b *
    (⌊‖x - x'‖ / SlidingMode.quantizationStep ℓ b + 1 / 2⌋ : ℝ)) * ‖x - x'‖⁻¹) • (x - x')

/-- Definitional unfolding of `PaperLib.Optimization.radialUniformQuantize`. -/
theorem radialUniformQuantize_def (ℓ : ℝ) (b : ℕ) (x' x : E) :
    radialUniformQuantize ℓ b x' x =
      x' + ((SlidingMode.quantizationStep ℓ b *
        (⌊‖x - x'‖ / SlidingMode.quantizationStep ℓ b + 1 / 2⌋ : ℝ)) * ‖x - x'‖⁻¹) •
          (x - x') := by rfl

@[simp, grind =]
theorem radialUniformQuantize_self (ℓ : ℝ) (b : ℕ) (x' : E) :
    radialUniformQuantize ℓ b x' x' = x' := by
  simp [radialUniformQuantize_def]

/-- Translation equivariance of `radialUniformQuantize` under any vector shift `c : E`. -/
theorem radialUniformQuantize_add_const (ℓ : ℝ) (b : ℕ) (x' x c : E) :
    radialUniformQuantize ℓ b (x' + c) (x + c) = radialUniformQuantize ℓ b x' x + c := by
  rw [radialUniformQuantize_def, radialUniformQuantize_def, add_sub_add_right_eq_sub,
    add_right_comm]

/-- Every `ℝ`-linear isometry `f : E →ₗᵢ[ℝ] F` intertwines `radialUniformQuantize`. -/
theorem map_radialUniformQuantize
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →ₗᵢ[ℝ] F) (ℓ : ℝ) (b : ℕ) (x' x : E) :
    f (radialUniformQuantize ℓ b x' x) = radialUniformQuantize ℓ b (f x') (f x) := by
  rw [radialUniformQuantize_def, radialUniformQuantize_def, map_add, map_smul, map_sub,
    ← map_sub, f.norm_map]

/-- Global sign-reflection equivariance of `radialUniformQuantize`. -/
theorem radialUniformQuantize_neg (ℓ : ℝ) (b : ℕ) (x' x : E) :
    radialUniformQuantize ℓ b (-x') (-x) = -radialUniformQuantize ℓ b x' x :=
  (map_radialUniformQuantize (LinearIsometryEquiv.neg ℝ (E := E)).toLinearIsometry
    ℓ b x' x).symm

/-- Odd reflection symmetry of `radialUniformQuantize` around its reference center `x'`. -/
theorem radialUniformQuantize_sub_center_neg (ℓ : ℝ) (b : ℕ) (x' u : E) :
    radialUniformQuantize ℓ b x' (x' - u) - x' =
      -(radialUniformQuantize ℓ b x' (x' + u) - x') := by
  have h1 : x' - u - x' = -u := sub_sub_cancel_left x' u
  have h2 : x' + u - x' = u := add_sub_cancel_left x' u
  rw [radialUniformQuantize_def, radialUniformQuantize_def, add_sub_cancel_left,
    add_sub_cancel_left, h1, h2, norm_neg, smul_neg]

/-- On `ℝ`, `radialUniformQuantize` coincides identically with `centeredUniformQuantize1D`. -/
theorem radialUniformQuantize_real_eq (ℓ : ℝ) (b : ℕ) (x' x : ℝ) :
    radialUniformQuantize ℓ b x' x = centeredUniformQuantize1D ℓ b x' x := by
  rcases eq_or_ne x x' with rfl | hne
  · simp
  · have hu : x - x' ≠ 0 := sub_ne_zero.mpr hne
    have habs : |x - x'| ≠ 0 := abs_ne_zero.mpr hu
    rw [radialUniformQuantize_def, centeredUniformQuantize1D_def, Real.norm_eq_abs, smul_eq_mul]
    have hdir : |x - x'|⁻¹ * (x - x') = Real.sign (x - x') := by
      calc
        |x - x'|⁻¹ * (x - x') = |x - x'|⁻¹ * (Real.sign (x - x') * |x - x'|) := by
          rw [sign_mul_abs]
        _ = Real.sign (x - x') * (|x - x'|⁻¹ * |x - x'|) := by ring
        _ = Real.sign (x - x') := by rw [inv_mul_cancel₀ habs, mul_one]
    calc
      x' + SlidingMode.quantizationStep ℓ b *
            (⌊|x - x'| / SlidingMode.quantizationStep ℓ b + 1 / 2⌋ : ℝ) * |x - x'|⁻¹ * (x - x')
          = x' + (|x - x'|⁻¹ * (x - x')) * SlidingMode.quantizationStep ℓ b *
              (⌊|x - x'| / SlidingMode.quantizationStep ℓ b + 1 / 2⌋ : ℝ) := by ring
      _ = x' + Real.sign (x - x') * SlidingMode.quantizationStep ℓ b *
            (⌊|x - x'| / SlidingMode.quantizationStep ℓ b + 1 / 2⌋ : ℝ) := by rw [hdir]

/-- Dimension-free radial quantization error bound: for every real normed space `E`, `0 < ℓ`, bit
depth `b`, and `x', x : E`, `‖radialUniformQuantize ℓ b x' x - x‖ ≤
SlidingMode.quantizationBound ℓ b`. -/
theorem norm_radialUniformQuantize_sub_le {ℓ : ℝ} (hℓ : 0 < ℓ) (b : ℕ) (x' x : E) :
    ‖radialUniformQuantize ℓ b x' x - x‖ ≤ SlidingMode.quantizationBound ℓ b := by
  rcases eq_or_ne x x' with rfl | hne
  · simp [(SlidingMode.quantizationBound_pos hℓ b).le]
  · set u := x - x' with hu_def
    have hu : u ≠ 0 := sub_ne_zero.mpr hne
    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set c := SlidingMode.quantizationStep ℓ b *
      (⌊‖u‖ / SlidingMode.quantizationStep ℓ b + 1 / 2⌋ : ℝ) with hc_def
    have hsub : radialUniformQuantize ℓ b x' x - x = (c * ‖u‖⁻¹ - 1) • u := by
      rw [radialUniformQuantize_def, ← hu_def, ← hc_def, sub_smul, one_smul]
      abel_nf
      rw [hu_def]
      abel
    have hmul : |c * ‖u‖⁻¹ - 1| * ‖u‖ = |c - ‖u‖| := by
      have h1 : (c * ‖u‖⁻¹ - 1) * ‖u‖ = c - ‖u‖ := by
        rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hnu.ne', mul_one]
      rw [← h1, abs_mul, abs_of_pos hnu]
    rw [hsub, norm_smul, Real.norm_eq_abs, hmul]
    have h1d : c - ‖u‖ = centeredUniformQuantize1D ℓ b 0 ‖u‖ - ‖u‖ := by
      rw [centeredUniformQuantize1D_def, sub_zero, zero_add, Real.sign_of_pos hnu,
        abs_of_pos hnu, one_mul, hc_def]
    rw [h1d]
    exact abs_centeredUniformQuantize1D_sub_le hℓ b 0 ‖u‖

/-- Explicit `ℓ / 2 ^ (b + 1)` form of the dimension-free radial quantization error bound. -/
theorem norm_radialUniformQuantize_sub_le_div_pow_succ {ℓ : ℝ} (hℓ : 0 < ℓ) (b : ℕ) (x' x : E) :
    ‖radialUniformQuantize ℓ b x' x - x‖ ≤ ℓ / (2 : ℝ) ^ (b + 1) := by
  rw [← quantizationBound_eq_div_pow_succ]
  exact norm_radialUniformQuantize_sub_le hℓ b x' x

/-- Sharpness of the radial quantization bound on any nontrivial real normed space `E`: for every
`0 < ℓ`, bit depth `b`, and center `x' : E`, there exists `x : E` attaining
`‖radialUniformQuantize ℓ b x' x - x‖ = SlidingMode.quantizationBound ℓ b`. -/
theorem exists_norm_radialUniformQuantize_sub_eq [Nontrivial E] {ℓ : ℝ} (hℓ : 0 < ℓ) (b : ℕ)
    (x' : E) :
    ∃ x : E, ‖radialUniformQuantize ℓ b x' x - x‖ = SlidingMode.quantizationBound ℓ b := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnv, inv_mul_cancel₀ hnv.ne']
  set Δ := SlidingMode.quantizationStep ℓ b with hΔ_def
  set δ := SlidingMode.quantizationBound ℓ b with hδ_def
  have hΔ : 0 < Δ := SlidingMode.quantizationStep_pos hℓ b
  have hδ : 0 < δ := SlidingMode.quantizationBound_pos hℓ b
  have hδ_eq : δ = (1 / 2 : ℝ) * Δ := by
    rw [hδ_def, SlidingMode.quantizationBound_eq_half_step, ← hΔ_def]
  refine ⟨x' + δ • e, ?_⟩
  have hdiff : x' + δ • e - x' = δ • e := add_sub_cancel_left x' (δ • e)
  have hnorm : ‖δ • e‖ = δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ, he, mul_one]
  have hratio : δ / Δ + 1 / 2 = 1 := by
    rw [hδ_eq]
    field_simp [hΔ.ne']
    ring
  rw [radialUniformQuantize_def, ← hΔ_def, hdiff, hnorm, hratio, Int.floor_one, Int.cast_one,
    mul_one, smul_smul, mul_assoc, inv_mul_cancel₀ hδ.ne', mul_one]
  have herr : x' + Δ • e - (x' + δ • e) = δ • e := by
    calc
      x' + Δ • e - (x' + δ • e) = (Δ - δ) • e := by rw [sub_smul]; abel
      _ = δ • e := by congr 1; linarith [hδ_eq]
  rw [herr, hnorm]

end RadialQuantizer

section CoordQuantizer

section Basic

variable {ι : Type*}

/-- Coordinatewise uniform quantizer on `EuclideanSpace ℝ ι`, applying
`centeredUniformQuantize1D ℓ b` independently to each coordinate `i : ι`. -/
noncomputable def coordUniformQuantize (ℓ : ℝ) (b : ℕ) (x' x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ centeredUniformQuantize1D ℓ b (x'.ofLp i) (x.ofLp i))

/-- Definitional unfolding of `PaperLib.Optimization.coordUniformQuantize`. -/
theorem coordUniformQuantize_def (ℓ : ℝ) (b : ℕ) (x' x : EuclideanSpace ℝ ι) :
    coordUniformQuantize ℓ b x' x =
      WithLp.toLp 2 (fun i ↦ centeredUniformQuantize1D ℓ b (x'.ofLp i) (x.ofLp i)) := by rfl

@[simp, grind =]
theorem coordUniformQuantize_ofLp_apply (ℓ : ℝ) (b : ℕ) (x' x : EuclideanSpace ℝ ι) (i : ι) :
    (coordUniformQuantize ℓ b x' x).ofLp i =
      centeredUniformQuantize1D ℓ b (x'.ofLp i) (x.ofLp i) := by rfl

@[simp, grind =]
theorem coordUniformQuantize_self (ℓ : ℝ) (b : ℕ) (x' : EuclideanSpace ℝ ι) :
    coordUniformQuantize ℓ b x' x' = x' := by
  ext i
  simp

/-- Translation equivariance of `coordUniformQuantize` on `EuclideanSpace ℝ ι`. -/
theorem coordUniformQuantize_add_const (ℓ : ℝ) (b : ℕ) (x' x c : EuclideanSpace ℝ ι) :
    coordUniformQuantize ℓ b (x' + c) (x + c) = coordUniformQuantize ℓ b x' x + c := by
  ext i
  exact centeredUniformQuantize1D_add_right ℓ b (x'.ofLp i) (x.ofLp i) (c.ofLp i)

/-- Componentwise half-step quantization error bound for `coordUniformQuantize`:
`|(coordUniformQuantize ℓ b x' x).ofLp i - x.ofLp i| ≤ SlidingMode.quantizationBound ℓ b`. -/
theorem abs_coordUniformQuantize_sub_le {ℓ : ℝ} (hℓ : 0 < ℓ) (b : ℕ)
    (x' x : EuclideanSpace ℝ ι) (i : ι) :
    |(coordUniformQuantize ℓ b x' x).ofLp i - x.ofLp i| ≤ SlidingMode.quantizationBound ℓ b := by
  rw [coordUniformQuantize_ofLp_apply]
  exact abs_centeredUniformQuantize1D_sub_le hℓ b (x'.ofLp i) (x.ofLp i)

/-- Componentwise half-step quantization error bound written on the difference vector
`(coordUniformQuantize ℓ b x' x - x).ofLp i`. -/
theorem abs_ofLp_coordUniformQuantize_sub_le {ℓ : ℝ} (hℓ : 0 < ℓ) (b : ℕ)
    (x' x : EuclideanSpace ℝ ι) (i : ι) :
    |(coordUniformQuantize ℓ b x' x - x).ofLp i| ≤ SlidingMode.quantizationBound ℓ b := by
  simpa only [WithLp.ofLp_sub, Pi.sub_apply] using
    abs_coordUniformQuantize_sub_le hℓ b x' x i

end Basic

section EuclideanNorm

variable {ι : Type*} [Fintype ι]

/-- Euclidean `ℓ₂` quantization error bound for `coordUniformQuantize`: for `0 < ℓ`,
`‖coordUniformQuantize ℓ b x' x - x‖ ≤ √|ι| * SlidingMode.quantizationBound ℓ b`. -/
theorem norm_coordUniformQuantize_sub_le {ℓ : ℝ} (hℓ : 0 < ℓ) (b : ℕ)
    (x' x : EuclideanSpace ℝ ι) :
    ‖coordUniformQuantize ℓ b x' x - x‖ ≤
      Real.sqrt (Fintype.card ι) * SlidingMode.quantizationBound ℓ b := by
  set δ := SlidingMode.quantizationBound ℓ b
  have hδ : 0 ≤ δ := (SlidingMode.quantizationBound_pos hℓ b).le
  have hsum :
      ∑ i : ι, ‖(coordUniformQuantize ℓ b x' x - x).ofLp i‖ ^ 2 ≤
        (Fintype.card ι : ℝ) * δ ^ 2 := by
    calc
      ∑ i : ι, ‖(coordUniformQuantize ℓ b x' x - x).ofLp i‖ ^ 2
          ≤ ∑ _i : ι, δ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_ofLp_coordUniformQuantize_sub_le hℓ b x' x i) 2
      _ = (Fintype.card ι : ℝ) * δ ^ 2 := by simp
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ i : ι, ‖(coordUniformQuantize ℓ b x' x - x).ofLp i‖ ^ 2)
        ≤ Real.sqrt ((Fintype.card ι : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card ι) * Real.sqrt (δ ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg _) (δ ^ 2)
    _ = Real.sqrt (Fintype.card ι) * δ := by rw [Real.sqrt_sq hδ]

/-- Explicit `√|ι| * (ℓ / 2 ^ (b + 1))` form of the Euclidean quantization error bound for
`coordUniformQuantize`. -/
theorem norm_coordUniformQuantize_sub_le_div_pow_succ {ℓ : ℝ} (hℓ : 0 < ℓ) (b : ℕ)
    (x' x : EuclideanSpace ℝ ι) :
    ‖coordUniformQuantize ℓ b x' x - x‖ ≤
      Real.sqrt (Fintype.card ι) * (ℓ / (2 : ℝ) ^ (b + 1)) := by
  rw [← quantizationBound_eq_div_pow_succ]
  exact norm_coordUniformQuantize_sub_le hℓ b x' x

/-- On a one-dimensional Euclidean space (`Unique ι`), `coordUniformQuantize` coincides identically
with `radialUniformQuantize`. -/
theorem coordUniformQuantize_eq_radialUniformQuantize_of_unique [Unique ι] (ℓ : ℝ) (b : ℕ)
    (x' x : EuclideanSpace ℝ ι) :
    coordUniformQuantize ℓ b x' x = radialUniformQuantize ℓ b x' x := by
  have hnorm : ‖x - x'‖ = |x.ofLp default - x'.ofLp default| := by
    rw [EuclideanSpace.norm_eq, Finset.univ_unique, Finset.sum_singleton, Real.norm_eq_abs,
      Real.sqrt_sq_eq_abs, abs_abs, WithLp.ofLp_sub, Pi.sub_apply]
  ext i
  rw [Unique.eq_default i, coordUniformQuantize_ofLp_apply, ← radialUniformQuantize_real_eq,
    radialUniformQuantize_def, radialUniformQuantize_def, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sub, Pi.sub_apply, hnorm, Real.norm_eq_abs]

/-- Sharpness of the `√|ι|` Euclidean quantization error bound on any finite index set `ι`: for
every `0 < ℓ`, bit depth `b`, and center `x' : EuclideanSpace ℝ ι`, the diagonal midpoint attains
`‖coordUniformQuantize ℓ b x' x - x‖ = √|ι| * SlidingMode.quantizationBound ℓ b`. -/
theorem exists_norm_coordUniformQuantize_sub_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (b : ℕ)
    (x' : EuclideanSpace ℝ ι) :
    ∃ x : EuclideanSpace ℝ ι,
      ‖coordUniformQuantize ℓ b x' x - x‖ =
        Real.sqrt (Fintype.card ι) * SlidingMode.quantizationBound ℓ b := by
  set δ := SlidingMode.quantizationBound ℓ b
  have hδ : 0 ≤ δ := (SlidingMode.quantizationBound_pos hℓ b).le
  refine ⟨WithLp.toLp 2 (fun i ↦ x'.ofLp i + δ), ?_⟩
  have hcoord : ∀ i : ι,
      ‖(coordUniformQuantize ℓ b x' (WithLp.toLp 2 (fun j ↦ x'.ofLp j + δ)) -
          WithLp.toLp 2 (fun j ↦ x'.ofLp j + δ)).ofLp i‖ ^ 2 = δ ^ 2 := fun i ↦ by
    rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply, coordUniformQuantize_ofLp_apply,
      WithLp.ofLp_toLp, abs_centeredUniformQuantize1D_add_quantizationBound_sub hℓ b (x'.ofLp i)]
  rw [EuclideanSpace.norm_eq, Finset.sum_congr rfl fun i _ ↦ hcoord i, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _) (δ ^ 2), Real.sqrt_sq hδ]

end EuclideanNorm

end CoordQuantizer

end PaperLib.Optimization
