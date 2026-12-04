module

public import PaperLib.Dynamics.Teichmuller.QuadraticDifferential
public import PaperLib.Geometry.Manifold.PoincareHopf.DiskIndex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Pseudo-Anosov Prong Saddle Fixed-Point Indices, Equi-Cycle Permutations, and Pole-Free Covers

This module develops three reusable components for fixed-point index computations of surface
homeomorphisms and pseudo-Anosov maps:

1. **Local `(2k + 2)`-prong affine saddle normal forms and fixed-point indices (`namespace
   Dynamics`)**: Lifting the planar hyperbolic stretch `(x, y) ↦ (r x, r⁻¹ y)` (`1 < r`) along
   the branched covering `z ↦ z ^ (k + 1)` yields the continuous orientation-preserving affine
   saddle maps `Dynamics.affineSaddlePos k r j : ℂ → ℂ` (for separatrix rotation shift `j : ℤ`)
   together with their orientation-reversing counterparts `Dynamics.affineSaddleRevPos k r`
   (fixing the positive real separatrix) and `Dynamics.affineSaddleRevNeg k r` (reversing
   orientation with half-prong rotation `π / (k + 1)`). We establish global continuity, the exact
   `(k + 1)`-power branched-cover lift identities, uniqueness of the fixed point `0`, and exact
   values of both the boundary circle mapping degree `ContinuousMap.circleDegree` and the
   intrinsic local Poincaré–Hopf index `PaperLib.PoincareHopf.vectorFieldIndex` at `0` for
   `z ↦ φ z - z`:
   * `1 - 2 * (k + 1)` for `affineSaddlePos k r j` when `(k + 1 : ℤ) ∣ j`;
   * `1` for `affineSaddlePos k r j` when `¬ (k + 1 : ℤ) ∣ j`;
   * `-1` for `affineSaddleRevPos k r`;
   * `1` for `affineSaddleRevNeg k r`.

2. **Equi-cycle permutation theorem (`namespace Equiv.Perm`)**:
   If a permutation `σ : Equiv.Perm α` satisfies `∀ m x, (σ ^ m) x = x → σ ^ m = 1`, then every
   `x : α` has minimal period `orderOf σ`, and when `α` is finite, `orderOf σ ∣ Fintype.card α`.

3. **Pole-free orientation double-cover stratum bounds (`namespace Dynamics`)**:
   For an admissible quadratic stratum profile `(g, μ)` (`Dynamics.IsAdmissibleQuadStratum g μ`)
   with `∀ s, 0 < μ s`, we prove `oddSingularityCard μ ≤ 4 * g - 4`,
   `doubleCoverGenus g μ ≤ 4 * g - 3`, `2 * (doubleCoverGenus g μ - g) ≤ 6 * g - 6`,
   `Fintype.card (LiftedSingularity μ) ≤ 4 * g - 4`,
   `doubleCoverGenus g μ = 4 * g - 3 ↔ ∀ s, μ s = 1`, and `0 < liftedAbelianOrder μ x`, together
   with concrete genus-`2` witnesses.

## Main declarations

- `Dynamics.saddleRadius`, `Dynamics.saddleDeflection`, `Dynamics.saddleAngle`,
  `Dynamics.affineSaddlePos`, `Dynamics.affineSaddleRevPos`, `Dynamics.affineSaddleRevNeg`:
  polar amplitude, angular deflection, lifted angle, and global `(2k + 2)`-prong affine saddle
  normal forms on `ℂ`.
- `Dynamics.continuous_affineSaddlePos`, `Dynamics.continuous_affineSaddleRevPos`,
  `Dynamics.continuous_affineSaddleRevNeg`, `Dynamics.affineSaddlePos_pow_succ`,
  `Dynamics.affineSaddleRevPos_pow_succ`, `Dynamics.affineSaddleRevNeg_pow_succ`,
  `Dynamics.affineSaddlePos_eq_self_iff`, `Dynamics.affineSaddleRevPos_eq_self_iff`,
  `Dynamics.affineSaddleRevNeg_eq_self_iff`: continuity, branched-cover lift identities, and unique
  fixed point at `0`.
- `Dynamics.normalizeCircleField`, `Dynamics.normalizeCircleField_def`,
  `Dynamics.normalizeCircleField_apply`, `Dynamics.circleDegree_normalize_eq_of_homotopy`,
  `Dynamics.circleDegree_normalize_eq_of_linear_ne_zero`, `Dynamics.circleDegree_eq_normalize`,
  `Dynamics.vectorFieldIndex_zero_eq_normalize`, `Dynamics.circleDegree_normalize_neg_id`,
  `Dynamics.circleDegree_normalize_zpow`, `Dynamics.circleDegree_affineSaddlePos_zero_rot`,
  `Dynamics.vectorFieldIndex_affineSaddlePos_zero_rot`,
  `Dynamics.circleDegree_affineSaddlePos_nonzero_rot`,
  `Dynamics.vectorFieldIndex_affineSaddlePos_nonzero_rot`,
  `Dynamics.circleDegree_affineSaddleRevPos`, `Dynamics.vectorFieldIndex_affineSaddleRevPos`,
  `Dynamics.circleDegree_affineSaddleRevNeg`, `Dynamics.vectorFieldIndex_affineSaddleRevNeg`:
  circle field normalization helpers, boundary circle degrees, and Poincaré–Hopf indices.
- `Equiv.Perm.minimalPeriod_eq_orderOf_of_fixedPt_imp_eq_one`,
  `Equiv.Perm.orderOf_dvd_card_of_fixedPt_imp_eq_one`,
  `Equiv.Perm.equiCycleTwoThreeCycles`, `Equiv.Perm.equiCycle_witness_fin_six`,
  `Equiv.Perm.not_fixedPt_imp_eq_one_swap_fin_three`: equi-cycle permutation theorem and witnesses.
- `Dynamics.two_mul_doubleCoverGenus_sub_two_mul_eq`, `Dynamics.two_le_genus_of_pos`,
  `Dynamics.oddSingularityCard_le_of_pos`, `Dynamics.doubleCoverGenus_le_of_pos`,
  `Dynamics.two_mul_doubleCoverGenus_sub_le_of_pos`, `Dynamics.card_liftedSingularity_le_of_pos`,
  `Dynamics.doubleCoverGenus_eq_four_mul_sub_three_iff`, `Dynamics.liftedAbelianOrder_pos_of_pos`,
  `Dynamics.genusTwoQuadrupleOneOrder`, `Dynamics.poleFree_doubleCover_genus_two_witness`:
  pole-free orientation double-cover stratum bounds, equality characterization, and witnesses.
-/

@[expose] public section

open Real PaperLib.PoincareHopf
open scoped ComplexConjugate Manifold

/-! ### Section 1: Local `(2k + 2)`-prong affine saddle normal forms and fixed-point indices -/

namespace Dynamics

section AffineSaddleDefs

/-- Radial scaling factor for a `(2k + 2)`-prong affine saddle with stretch `lam > 1` at angle
`θ`: `(lam ^ 2 * cos ((k + 1) * θ) ^ 2 + lam⁻¹ ^ 2 * sin ((k + 1) * θ) ^ 2) ^ (1 / (2 * (k + 1)))`.
-/
noncomputable def saddleRadius (k : ℕ) (lam θ : ℝ) : ℝ :=
  (lam ^ 2 * Real.cos ((k + 1 : ℝ) * θ) ^ 2 +
    lam⁻¹ ^ 2 * Real.sin ((k + 1 : ℝ) * θ) ^ 2) ^ ((1 : ℝ) / (2 * (k + 1 : ℝ)))

/-- Definitional expansion of `Dynamics.saddleRadius`. -/
theorem saddleRadius_def (k : ℕ) (lam θ : ℝ) :
    saddleRadius k lam θ =
      (lam ^ 2 * Real.cos ((k + 1 : ℝ) * θ) ^ 2 +
        lam⁻¹ ^ 2 * Real.sin ((k + 1 : ℝ) * θ) ^ 2) ^ ((1 : ℝ) / (2 * (k + 1 : ℝ))) :=
  rfl

/-- Angular deflection induced by `(x, y) ↦ (lam * x, lam⁻¹ * y)` on the unit circle at angle `φ`:
`arctan (((lam⁻¹ - lam) * sin φ * cos φ) / (lam * cos φ ^ 2 + lam⁻¹ * sin φ ^ 2))`. -/
noncomputable def saddleDeflection (lam φ : ℝ) : ℝ :=
  Real.arctan (((lam⁻¹ - lam) * Real.sin φ * Real.cos φ) /
    (lam * Real.cos φ ^ 2 + lam⁻¹ * Real.sin φ ^ 2))

/-- Definitional expansion of `Dynamics.saddleDeflection`. -/
theorem saddleDeflection_def (lam φ : ℝ) :
    saddleDeflection lam φ =
      Real.arctan (((lam⁻¹ - lam) * Real.sin φ * Real.cos φ) /
        (lam * Real.cos φ ^ 2 + lam⁻¹ * Real.sin φ ^ 2)) :=
  rfl

/-- Lifted output angle `θ + saddleDeflection lam ((k + 1) * θ) / (k + 1)` of a `(2k + 2)`-prong
affine saddle with zero prong rotation. -/
noncomputable def saddleAngle (k : ℕ) (lam θ : ℝ) : ℝ :=
  θ + saddleDeflection lam ((k + 1 : ℝ) * θ) / (k + 1 : ℝ)

/-- Definitional expansion of `Dynamics.saddleAngle`. -/
theorem saddleAngle_def (k : ℕ) (lam θ : ℝ) :
    saddleAngle k lam θ = θ + saddleDeflection lam ((k + 1 : ℝ) * θ) / (k + 1 : ℝ) :=
  rfl

/-- Orientation-preserving `(2k + 2)`-prong affine saddle normal form on `ℂ` with stretch
`lam > 1` and prong rotation index `j : ℤ` (rotating by `2π j / (k + 1)`). Defined globally
without `Complex.arg` branch cuts via `u = z / ‖z‖` and `w = u ^ (k + 1)`. -/
noncomputable def affineSaddlePos (k : ℕ) (lam : ℝ) (j : ℤ) (z : ℂ) : ℂ :=
  if z = 0 then 0
  else
    let u : ℂ := z / (‖z‖ : ℂ)
    let w : ℂ := u ^ (k + 1)
    let rad : ℝ := (lam ^ 2 * w.re ^ 2 + lam⁻¹ ^ 2 * w.im ^ 2) ^ ((1 : ℝ) / (2 * (k + 1 : ℝ)))
    let defl : ℝ :=
      Real.arctan (((lam⁻¹ - lam) * w.im * w.re) / (lam * w.re ^ 2 + lam⁻¹ * w.im ^ 2))
    ((‖z‖ * rad : ℝ) : ℂ) * u *
      Complex.exp (Complex.I * ((defl + 2 * π * (j : ℝ)) / (k + 1 : ℝ)))

/-- Definitional expansion of `Dynamics.affineSaddlePos`. -/
theorem affineSaddlePos_def (k : ℕ) (lam : ℝ) (j : ℤ) (z : ℂ) :
    affineSaddlePos k lam j z =
      if z = 0 then 0
      else
        let u : ℂ := z / (‖z‖ : ℂ)
        let w : ℂ := u ^ (k + 1)
        let rad : ℝ :=
          (lam ^ 2 * w.re ^ 2 + lam⁻¹ ^ 2 * w.im ^ 2) ^ ((1 : ℝ) / (2 * (k + 1 : ℝ)))
        let defl : ℝ :=
          Real.arctan (((lam⁻¹ - lam) * w.im * w.re) / (lam * w.re ^ 2 + lam⁻¹ * w.im ^ 2))
        ((‖z‖ * rad : ℝ) : ℂ) * u *
          Complex.exp (Complex.I * ((defl + 2 * π * (j : ℝ)) / (k + 1 : ℝ))) :=
  rfl

/-- Orientation-reversing `(2k + 2)`-prong affine saddle normal form fixing the positive real
separatrix: `z ↦ conj (affineSaddlePos k lam 0 z)`. -/
noncomputable def affineSaddleRevPos (k : ℕ) (lam : ℝ) (z : ℂ) : ℂ :=
  conj (affineSaddlePos k lam 0 z)

/-- Orientation-reversing `(2k + 2)`-prong affine saddle normal form with half-prong rotation
`e^{iπ/(k+1)}`: `z ↦ e^{iπ/(k+1)} conj (affineSaddlePos k lam 0 z)`. -/
noncomputable def affineSaddleRevNeg (k : ℕ) (lam : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((π / (k + 1 : ℝ) : ℝ) : ℂ)) * conj (affineSaddlePos k lam 0 z)

/-- Definitional expansion of `Dynamics.affineSaddleRevPos`. -/
theorem affineSaddleRevPos_def (k : ℕ) (lam : ℝ) (z : ℂ) :
    affineSaddleRevPos k lam z = conj (affineSaddlePos k lam 0 z) := rfl

/-- Definitional expansion of `Dynamics.affineSaddleRevNeg`. -/
theorem affineSaddleRevNeg_def (k : ℕ) (lam : ℝ) (z : ℂ) :
    affineSaddleRevNeg k lam z =
      Complex.exp (Complex.I * ((π / (k + 1 : ℝ) : ℝ) : ℂ)) * conj (affineSaddlePos k lam 0 z) :=
  rfl

@[simp, grind =]
theorem affineSaddlePos_zero (k : ℕ) (lam : ℝ) (j : ℤ) : affineSaddlePos k lam j 0 = 0 := by
  simp [affineSaddlePos]

@[simp, grind =]
theorem affineSaddleRevPos_zero (k : ℕ) (lam : ℝ) : affineSaddleRevPos k lam 0 = 0 := by
  simp [affineSaddleRevPos]

@[simp, grind =]
theorem affineSaddleRevNeg_zero (k : ℕ) (lam : ℝ) : affineSaddleRevNeg k lam 0 = 0 := by
  simp [affineSaddleRevNeg]

end AffineSaddleDefs

section AffineSaddleAlgebra

private lemma exp_I_re_im (t : ℝ) :
    (Complex.exp (Complex.I * (t : ℂ))).re = Real.cos t ∧
      (Complex.exp (Complex.I * (t : ℂ))).im = Real.sin t := by
  rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add, and_self]

private lemma weighted_cos_sin_sq_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    0 < a * Real.cos φ ^ 2 + b * Real.sin φ ^ 2 := by
  have hmin : 0 < min a b := lt_min ha hb
  have h1 : min a b * Real.cos φ ^ 2 ≤ a * Real.cos φ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min a b * Real.sin φ ^ 2 ≤ b * Real.sin φ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  nlinarith [Real.cos_sq_add_sin_sq φ]

private lemma saddle_denom_pos {lam : ℝ} (hlam : 1 < lam) (φ : ℝ) :
    0 < lam * Real.cos φ ^ 2 + lam⁻¹ * Real.sin φ ^ 2 :=
  weighted_cos_sin_sq_pos (by linarith) (inv_pos.mpr (by linarith)) φ

private lemma saddle_sq_pos {lam : ℝ} (hlam : 1 < lam) (φ : ℝ) :
    0 < lam ^ 2 * Real.cos φ ^ 2 + lam⁻¹ ^ 2 * Real.sin φ ^ 2 :=
  weighted_cos_sin_sq_pos (sq_pos_of_pos (by linarith))
    (sq_pos_of_pos (inv_pos.mpr (by linarith))) φ

private lemma saddle_pythagorean (lam φ : ℝ) :
    (lam * Real.cos φ ^ 2 + lam⁻¹ * Real.sin φ ^ 2) ^ 2 +
      ((lam⁻¹ - lam) * Real.sin φ * Real.cos φ) ^ 2 =
      lam ^ 2 * Real.cos φ ^ 2 + lam⁻¹ ^ 2 * Real.sin φ ^ 2 := by
  linear_combination (lam ^ 2 * Real.cos φ ^ 2 + lam⁻¹ ^ 2 * Real.sin φ ^ 2) *
    Real.cos_sq_add_sin_sq φ

/-- Positive radial scaling: `0 < saddleRadius k lam θ` whenever `1 < lam`. -/
theorem saddleRadius_pos (k : ℕ) {lam : ℝ} (hlam : 1 < lam) (θ : ℝ) :
    0 < saddleRadius k lam θ :=
  Real.rpow_pos_of_pos (saddle_sq_pos hlam _) _

/-- Uniform lower bound `lam⁻¹ ≤ saddleRadius k lam θ` whenever `1 < lam`. -/
theorem inv_le_saddleRadius (k : ℕ) {lam : ℝ} (hlam : 1 < lam) (θ : ℝ) :
    lam⁻¹ ≤ saddleRadius k lam θ := by
  have hlampos : 0 < lam := by linarith
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlampos
  have hinv_le_sq : lam⁻¹ ^ 2 ≤ lam ^ 2 := by
    have : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam.le
    nlinarith
  have hbase_ge : lam⁻¹ ^ 2 ≤ lam ^ 2 * Real.cos ((k + 1 : ℝ) * θ) ^ 2 +
      lam⁻¹ ^ 2 * Real.sin ((k + 1 : ℝ) * θ) ^ 2 := by
    have : lam⁻¹ ^ 2 * Real.cos ((k + 1 : ℝ) * θ) ^ 2 ≤
        lam ^ 2 * Real.cos ((k + 1 : ℝ) * θ) ^ 2 :=
      mul_le_mul_of_nonneg_right hinv_le_sq (sq_nonneg _)
    nlinarith [Real.cos_sq_add_sin_sq ((k + 1 : ℝ) * θ)]
  have hexp_le : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc lam⁻¹ = lam⁻¹ ^ (1 : ℝ) := (Real.rpow_one lam⁻¹).symm
    _ ≤ lam⁻¹ ^ ((1 : ℝ) / (k + 1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hinv_pos (inv_le_one_of_one_le₀ hlam.le) hexp_le
    _ = (lam⁻¹ ^ 2) ^ ((1 : ℝ) / (2 * (k + 1 : ℝ))) := by
      rw [← Real.rpow_two lam⁻¹, ← Real.rpow_mul hinv_pos.le]; congr 1; field_simp
    _ ≤ saddleRadius k lam θ := Real.rpow_le_rpow (sq_nonneg _) hbase_ge (by positivity)

private lemma saddle_polar_identity {lam : ℝ} (hlam : 1 < lam) (φ : ℝ) :
    ((Real.sqrt (lam ^ 2 * Real.cos φ ^ 2 + lam⁻¹ ^ 2 * Real.sin φ ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((φ + saddleDeflection lam φ : ℝ) : ℂ)) =
      (lam * Real.cos φ : ℝ) + Complex.I * (lam⁻¹ * Real.sin φ : ℝ) := by
  set A := lam * Real.cos φ ^ 2 + lam⁻¹ * Real.sin φ ^ 2
  set B := (lam⁻¹ - lam) * Real.sin φ * Real.cos φ
  set R := Real.sqrt (lam ^ 2 * Real.cos φ ^ 2 + lam⁻¹ ^ 2 * Real.sin φ ^ 2)
  have hA : 0 < A := saddle_denom_pos hlam φ
  have hRpos : 0 < R := Real.sqrt_pos.mpr (saddle_sq_pos hlam φ)
  have hsqrt : Real.sqrt (1 + (B / A) ^ 2) = R / A := by
    rw [show 1 + (B / A) ^ 2 = (A ^ 2 + B ^ 2) / A ^ 2 by field_simp [hA.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq hA.le, saddle_pythagorean]
  have hcos_d : Real.cos (saddleDeflection lam φ) = A / R := by
    rw [saddleDeflection_def]; change Real.cos (Real.arctan (B / A)) = A / R
    rw [Real.cos_arctan, hsqrt]; field_simp [hA.ne', hRpos.ne']
  have hsin_d : Real.sin (saddleDeflection lam φ) = B / R := by
    rw [saddleDeflection_def]; change Real.sin (Real.arctan (B / A)) = B / R
    rw [Real.sin_arctan, hsqrt]; field_simp [hA.ne', hRpos.ne']
  have hsc : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  apply Complex.ext
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      (exp_I_re_im _).1, Real.cos_add, hcos_d, hsin_d]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    field_simp [hRpos.ne']; simp only [A, B]; linear_combination lam * Real.cos φ * hsc
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      (exp_I_re_im _).2, Real.sin_add, hcos_d, hsin_d]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    field_simp [hRpos.ne']; simp only [A, B]
    have hlam_inv : lam⁻¹ * lam = 1 := inv_mul_cancel₀ (by linarith)
    calc (Real.sin φ * (lam * Real.cos φ ^ 2 + lam⁻¹ * Real.sin φ ^ 2) +
          Real.cos φ * ((lam⁻¹ - lam) * Real.sin φ * Real.cos φ)) * lam
        = Real.sin φ * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (lam⁻¹ * lam) := by ring
      _ = Real.sin φ := by rw [hsc, hlam_inv, mul_one, mul_one]

/-- Polar evaluation of `Dynamics.affineSaddlePos` at `r * exp (I * θ)` (`0 < r`). -/
theorem affineSaddlePos_polar (k : ℕ) (lam : ℝ) (j : ℤ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    affineSaddlePos k lam j ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      ((r * saddleRadius k lam θ : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((saddleAngle k lam θ + 2 * π * (j : ℝ) / (k + 1 : ℝ) : ℝ) : ℂ)) := by
  set e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have he_norm : ‖e‖ = 1 := by
    rw [show e = Complex.exp ((θ : ℂ) * Complex.I) by simp [e, mul_comm],
      Complex.norm_exp_ofReal_mul_I]
  have hz_norm : ‖(r : ℂ) * e‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, he_norm, mul_one]
  have hz_ne : (r : ℂ) * e ≠ 0 := fun h0 ↦ by
    have := congrArg norm h0; rw [hz_norm, norm_zero] at this; linarith
  have hu : ((r : ℂ) * e) / (‖(r : ℂ) * e‖ : ℂ) = e := by
    rw [hz_norm, mul_div_cancel_left₀ e (Complex.ofReal_ne_zero.mpr hr.ne')]
  have hpow : e ^ (k + 1) = Complex.exp (Complex.I * (((k + 1 : ℝ) * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  unfold affineSaddlePos
  rw [ite_eq_right hz_ne]
  dsimp only
  rw [hu, hz_norm, hpow, (exp_I_re_im _).1, (exp_I_re_im _).2, mul_assoc]
  rw [← saddleRadius_def, ← saddleDeflection_def]
  congr 1
  rw [← Complex.exp_add]; congr 1; rw [saddleAngle_def]; push_cast; ring

/-- Evaluation of `Dynamics.affineSaddlePos` on `Circle.exp θ`. -/
theorem affineSaddlePos_circleExp (k : ℕ) (lam : ℝ) (j : ℤ) (θ : ℝ) :
    affineSaddlePos k lam j (Circle.exp θ : ℂ) =
      ((saddleRadius k lam θ : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((saddleAngle k lam θ + 2 * π * (j : ℝ) / (k + 1 : ℝ) : ℝ) : ℂ)) := by
  have hce : (Circle.exp θ : ℂ) = ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Circle.coe_exp, Complex.ofReal_one, one_mul, mul_comm]
  rw [hce, affineSaddlePos_polar k lam j zero_lt_one θ, one_mul]

/-- Evaluation of `Dynamics.affineSaddleRevPos` on `Circle.exp θ`. -/
theorem affineSaddleRevPos_circleExp (k : ℕ) (lam : ℝ) (θ : ℝ) :
    affineSaddleRevPos k lam (Circle.exp θ : ℂ) =
      ((saddleRadius k lam θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-(saddleAngle k lam θ) : ℝ) : ℂ)) := by
  rw [affineSaddleRevPos_def, affineSaddlePos_circleExp, Int.cast_zero, mul_zero, zero_div,
    add_zero, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring

/-- Evaluation of `Dynamics.affineSaddleRevNeg` on `Circle.exp θ`. -/
theorem affineSaddleRevNeg_circleExp (k : ℕ) (lam : ℝ) (θ : ℝ) :
    affineSaddleRevNeg k lam (Circle.exp θ : ℂ) =
      ((saddleRadius k lam θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((π / (k + 1 : ℝ) - saddleAngle k lam θ : ℝ) : ℂ)) := by
  rw [affineSaddleRevNeg_def, ← affineSaddleRevPos_def, affineSaddleRevPos_circleExp,
    mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- When `(k + 1 : ℤ) ∣ j`, the prong rotation is trivial and `affineSaddlePos k lam j` agrees with
`affineSaddlePos k lam 0`. -/
theorem affineSaddlePos_eq_zero_rot (k : ℕ) (lam : ℝ) {j : ℤ} (hj : (k + 1 : ℤ) ∣ j) (z : ℂ) :
    affineSaddlePos k lam j z = affineSaddlePos k lam 0 z := by
  rcases hj with ⟨q, rfl⟩
  by_cases hz : z = 0
  · simp [hz]
  · unfold affineSaddlePos
    rw [ite_eq_right hz, ite_eq_right hz]
    dsimp only
    congr 1
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    have hkC : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast hk
    set d := Real.arctan (((lam⁻¹ - lam) * ((z / (‖z‖ : ℂ)) ^ (k + 1)).im *
      ((z / (‖z‖ : ℂ)) ^ (k + 1)).re) / (lam * ((z / (‖z‖ : ℂ)) ^ (k + 1)).re ^ 2 +
      lam⁻¹ * ((z / (‖z‖ : ℂ)) ^ (k + 1)).im ^ 2))
    have hsplit : Complex.I * ((d + 2 * π * (((k + 1 : ℤ) * q : ℤ) : ℝ)) / (k + 1 : ℝ) : ℂ) =
        Complex.I * ((d + 2 * π * ((0 : ℤ) : ℝ)) / (k + 1 : ℝ) : ℂ) +
          (q : ℤ) * (2 * π * Complex.I) := by
      push_cast; field_simp [hkC]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exists_polar_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    ∃ θ : ℝ, z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  have hnorm : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr hnorm⟩)
  refine ⟨θ, ?_⟩
  have hcoe : Complex.exp (Complex.I * (θ : ℂ)) = z / (‖z‖ : ℂ) := by
    have h1 := congrArg Subtype.val hθ; rw [Circle.coe_exp] at h1; simpa [mul_comm] using h1
  rw [hcoe, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

/-- **Branched-cover lift identity for `affineSaddlePos`.** Raising `affineSaddlePos k lam j z` to
the `(k + 1)`-st power recovers the hyperbolic planar stretch `(x, y) ↦ (lam * x, lam⁻¹ * y)`
applied to `z ^ (k + 1)`. -/
theorem affineSaddlePos_pow_succ (k : ℕ) {lam : ℝ} (hlam : 1 < lam) (j : ℤ) (z : ℂ) :
    (affineSaddlePos k lam j z) ^ (k + 1) =
      ((lam * (z ^ (k + 1)).re : ℝ) : ℂ) + Complex.I * ((lam⁻¹ * (z ^ (k + 1)).im : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · subst hz; simp [zero_pow (Nat.succ_ne_zero k)]
  · obtain ⟨θ, hθ⟩ := exists_polar_of_ne_zero hz
    set r : ℝ := ‖z‖
    have hr : 0 < r := norm_pos_iff.mpr hz
    rw [hθ, affineSaddlePos_polar k lam j hr θ, mul_pow, ← Complex.ofReal_pow, mul_pow,
      ← Complex.exp_nat_mul]
    have hrad_pow : saddleRadius k lam θ ^ (k + 1) =
        Real.sqrt (lam ^ 2 * Real.cos ((k + 1 : ℝ) * θ) ^ 2 +
          lam⁻¹ ^ 2 * Real.sin ((k + 1 : ℝ) * θ) ^ 2) := by
      rw [saddleRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (saddle_sq_pos hlam _).le,
        Real.sqrt_eq_rpow]
      congr 1; push_cast; field_simp
    have hexp_pow : Complex.exp (((k + 1 : ℕ) : ℂ) *
        (Complex.I * ((saddleAngle k lam θ + 2 * π * (j : ℝ) / (k + 1 : ℝ) : ℝ) : ℂ))) =
        Complex.exp (Complex.I *
          (((k + 1 : ℝ) * θ + saddleDeflection lam ((k + 1 : ℝ) * θ) : ℝ) : ℂ)) := by
      have hkC : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (k + 1 : ℝ) ≠ 0)
      have harg : ((k + 1 : ℕ) : ℂ) *
          (Complex.I * ((saddleAngle k lam θ + 2 * π * (j : ℝ) / (k + 1 : ℝ) : ℝ) : ℂ)) =
          Complex.I * (((k + 1 : ℝ) * θ + saddleDeflection lam ((k + 1 : ℝ) * θ) : ℝ) : ℂ) +
            (j : ℤ) * (2 * π * Complex.I) := by
        rw [saddleAngle_def]; push_cast; field_simp [hkC]
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hrad_pow, hexp_pow, Complex.ofReal_mul, mul_assoc, saddle_polar_identity hlam]
    have hzpow : ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k + 1) =
        ((r ^ (k + 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (((k + 1 : ℝ) * θ : ℝ) : ℂ)) := by
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
    rw [hzpow, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, zero_mul, add_zero, (exp_I_re_im _).1, (exp_I_re_im _).2]
    push_cast; ring

/-- **Branched-cover lift identity for `affineSaddleRevPos`.** Raising `affineSaddleRevPos k lam z`
to the `(k + 1)`-st power recovers `(x, y) ↦ (lam * x, -lam⁻¹ * y)` applied to `z ^ (k + 1)`. -/
theorem affineSaddleRevPos_pow_succ (k : ℕ) {lam : ℝ} (hlam : 1 < lam) (z : ℂ) :
    (affineSaddleRevPos k lam z) ^ (k + 1) =
      ((lam * (z ^ (k + 1)).re : ℝ) : ℂ) - Complex.I * ((lam⁻¹ * (z ^ (k + 1)).im : ℝ) : ℂ) := by
  rw [affineSaddleRevPos_def, ← map_pow, affineSaddlePos_pow_succ k hlam 0 z,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- **Branched-cover lift identity for `affineSaddleRevNeg`.** Raising `affineSaddleRevNeg k lam z`
to the `(k + 1)`-st power recovers `(x, y) ↦ (-lam * x, lam⁻¹ * y)` applied to `z ^ (k + 1)`. -/
theorem affineSaddleRevNeg_pow_succ (k : ℕ) {lam : ℝ} (hlam : 1 < lam) (z : ℂ) :
    (affineSaddleRevNeg k lam z) ^ (k + 1) =
      -((lam * (z ^ (k + 1)).re : ℝ) : ℂ) + Complex.I * ((lam⁻¹ * (z ^ (k + 1)).im : ℝ) : ℂ) := by
  rw [affineSaddleRevNeg_def, mul_pow, ← Complex.exp_nat_mul]
  have hkC : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (k + 1 : ℝ) ≠ 0)
  have hpi : ((k + 1 : ℕ) : ℂ) * (Complex.I * ((π / (k + 1 : ℝ) : ℝ) : ℂ)) = π * Complex.I := by
    push_cast; field_simp [hkC]
  rw [hpi, Complex.exp_pi_mul_I, ← affineSaddleRevPos_def, affineSaddleRevPos_pow_succ k hlam z]
  ring

private lemma unit_weighted_sq_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {w : ℂ} (hw : ‖w‖ = 1) :
    0 < a * w.re ^ 2 + b * w.im ^ 2 := by
  have hreim : w.re ^ 2 + w.im ^ 2 = 1 := by
    have hsq := Complex.sq_norm w; rw [hw, one_pow, Complex.normSq_apply] at hsq
    linarith [sq w.re, sq w.im]
  have hmin : 0 < min a b := lt_min ha hb
  have h1 : min a b * w.re ^ 2 ≤ a * w.re ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min a b * w.im ^ 2 ≤ b * w.im ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  nlinarith

private lemma unit_rad_le {k : ℕ} {lam : ℝ} (hlam : 1 < lam) {w : ℂ} (hw : ‖w‖ = 1) :
    (lam ^ 2 * w.re ^ 2 + lam⁻¹ ^ 2 * w.im ^ 2) ^ ((1 : ℝ) / (2 * (k + 1 : ℝ))) ≤
      lam ^ ((1 : ℝ) / (k + 1 : ℝ)) := by
  have hlampos : 0 < lam := by linarith
  have hinv_le : lam⁻¹ ≤ lam := (inv_le_one_of_one_le₀ hlam.le).trans hlam.le
  have hinv_sq : lam⁻¹ ^ 2 ≤ lam ^ 2 := by nlinarith [inv_pos.mpr hlampos]
  have hreim : w.re ^ 2 + w.im ^ 2 = 1 := by
    have hsq := Complex.sq_norm w; rw [hw, one_pow, Complex.normSq_apply] at hsq
    linarith [sq w.re, sq w.im]
  have hsum_le : lam ^ 2 * w.re ^ 2 + lam⁻¹ ^ 2 * w.im ^ 2 ≤ lam ^ 2 := by
    have := mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg w.im); nlinarith
  calc
    (lam ^ 2 * w.re ^ 2 + lam⁻¹ ^ 2 * w.im ^ 2) ^ ((1 : ℝ) / (2 * (k + 1 : ℝ)))
        ≤ (lam ^ 2) ^ ((1 : ℝ) / (2 * (k + 1 : ℝ))) :=
      Real.rpow_le_rpow (by positivity) hsum_le (by positivity)
    _ = lam ^ ((1 : ℝ) / (k + 1 : ℝ)) := by
      rw [← Real.rpow_two lam, ← Real.rpow_mul hlampos.le]; congr 1; field_simp

/-- Global continuity of `Dynamics.affineSaddlePos k lam j` for `1 < lam`. -/
theorem continuous_affineSaddlePos (k : ℕ) {lam : ℝ} (hlam : 1 < lam) (j : ℤ) :
    Continuous (affineSaddlePos k lam j) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, affineSaddlePos_zero, Metric.tendsto_nhds]
    intro ε hε
    set M : ℝ := lam ^ ((1 : ℝ) / (k + 1 : ℝ))
    have hMpos : 0 < M := Real.rpow_pos_of_pos (by linarith) _
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (div_pos hε hMpos)] with w hw
    rw [dist_eq_norm, sub_zero]
    by_cases hw0 : w = 0
    · simp [hw0, hε]
    · have hu_norm : ‖w / (‖w‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
          div_self (norm_ne_zero_iff.mpr hw0)]
      have hup_norm : ‖(w / (‖w‖ : ℂ)) ^ (k + 1)‖ = 1 := by rw [norm_pow, hu_norm, one_pow]
      set rad : ℝ := (lam ^ 2 * ((w / (‖w‖ : ℂ)) ^ (k + 1)).re ^ 2 +
        lam⁻¹ ^ 2 * ((w / (‖w‖ : ℂ)) ^ (k + 1)).im ^ 2) ^ ((1 : ℝ) / (2 * (k + 1 : ℝ)))
      have hrad_nn : 0 ≤ rad := Real.rpow_nonneg (by positivity) _
      have hnorm_val : ‖affineSaddlePos k lam j w‖ = ‖w‖ * rad := by
        unfold affineSaddlePos; rw [ite_eq_right hw0]; dsimp only
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg w) hrad_nn), hu_norm, mul_one]
        set d : ℝ := Real.arctan (((lam⁻¹ - lam) * ((w / (‖w‖ : ℂ)) ^ (k + 1)).im *
          ((w / (‖w‖ : ℂ)) ^ (k + 1)).re) / (lam * ((w / (‖w‖ : ℂ)) ^ (k + 1)).re ^ 2 +
          lam⁻¹ * ((w / (‖w‖ : ℂ)) ^ (k + 1)).im ^ 2))
        have hexp1 : ‖Complex.exp (Complex.I * (((d : ℂ) + 2 * ↑π * ↑↑j) / ↑(k + 1)))‖ = 1 := by
          have harg : Complex.I * (((d : ℂ) + 2 * ↑π * ↑↑j) / ↑(k + 1)) =
              (((d + 2 * π * (j : ℝ)) / (k + 1 : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        simpa [Nat.cast_add, Nat.cast_one] using congrArg (‖w‖ * rad * ·) hexp1
      rw [hnorm_val]
      have hwlt : ‖w‖ < ε / M := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      calc ‖w‖ * rad ≤ ‖w‖ * M :=
          mul_le_mul_of_nonneg_left (unit_rad_le hlam hup_norm) (norm_nonneg w)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hwlt hMpos
        _ = ε := div_mul_cancel₀ ε hMpos.ne'
  · have hopen : IsOpen {w : ℂ | w ≠ 0} := isOpen_ne
    have huc : ContinuousOn (fun w : ℂ ↦ w / (‖w‖ : ℂ)) {w : ℂ | w ≠ 0} :=
      continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
        fun w hw ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    have hwc : ContinuousOn (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ (k + 1)) {w : ℂ | w ≠ 0} :=
      huc.pow (k + 1)
    have hre : ContinuousOn (fun w : ℂ ↦ ((w / (‖w‖ : ℂ)) ^ (k + 1)).re) {w : ℂ | w ≠ 0} :=
      Complex.continuous_re.comp_continuousOn hwc
    have him : ContinuousOn (fun w : ℂ ↦ ((w / (‖w‖ : ℂ)) ^ (k + 1)).im) {w : ℂ | w ≠ 0} :=
      Complex.continuous_im.comp_continuousOn hwc
    have hwnorm : ∀ w ∈ {w : ℂ | w ≠ 0}, ‖(w / (‖w‖ : ℂ)) ^ (k + 1)‖ = 1 := fun w hw ↦ by
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        div_self (norm_ne_zero_iff.mpr hw), one_pow]
    have hlampos : 0 < lam := by linarith
    have hrad_c : ContinuousOn (fun w : ℂ ↦
        (lam ^ 2 * ((w / (‖w‖ : ℂ)) ^ (k + 1)).re ^ 2 +
          lam⁻¹ ^ 2 * ((w / (‖w‖ : ℂ)) ^ (k + 1)).im ^ 2) ^ ((1 : ℝ) / (2 * (k + 1 : ℝ))))
        {w : ℂ | w ≠ 0} :=
      ((continuousOn_const.mul (hre.pow 2)).add (continuousOn_const.mul (him.pow 2))).rpow_const
        fun w hw ↦ Or.inl (unit_weighted_sq_pos (sq_pos_of_pos hlampos)
          (sq_pos_of_pos (inv_pos.mpr hlampos)) (hwnorm w hw)).ne'
    have hdef_c : ContinuousOn (fun w : ℂ ↦
        Real.arctan (((lam⁻¹ - lam) * ((w / (‖w‖ : ℂ)) ^ (k + 1)).im *
          ((w / (‖w‖ : ℂ)) ^ (k + 1)).re) / (lam * ((w / (‖w‖ : ℂ)) ^ (k + 1)).re ^ 2 +
          lam⁻¹ * ((w / (‖w‖ : ℂ)) ^ (k + 1)).im ^ 2))) {w : ℂ | w ≠ 0} :=
      Real.continuous_arctan.comp_continuousOn <|
        ((continuousOn_const.mul him).mul hre).div
          ((continuousOn_const.mul (hre.pow 2)).add (continuousOn_const.mul (him.pow 2)))
          fun w hw ↦ (unit_weighted_sq_pos hlampos (inv_pos.mpr hlampos) (hwnorm w hw)).ne'
    have hbody_c : ContinuousOn (fun w : ℂ ↦
        ((‖w‖ * ((lam ^ 2 * ((w / (‖w‖ : ℂ)) ^ (k + 1)).re ^ 2 +
          lam⁻¹ ^ 2 * ((w / (‖w‖ : ℂ)) ^ (k + 1)).im ^ 2) ^
            ((1 : ℝ) / (2 * (k + 1 : ℝ)))) : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) *
          Complex.exp (Complex.I *
            ((Real.arctan (((lam⁻¹ - lam) * ((w / (‖w‖ : ℂ)) ^ (k + 1)).im *
              ((w / (‖w‖ : ℂ)) ^ (k + 1)).re) / (lam * ((w / (‖w‖ : ℂ)) ^ (k + 1)).re ^ 2 +
              lam⁻¹ * ((w / (‖w‖ : ℂ)) ^ (k + 1)).im ^ 2)) + 2 * π * (j : ℝ)) /
              (k + 1 : ℝ)))) {w : ℂ | w ≠ 0} :=
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuous_norm.continuousOn.mul hrad_c)).mul huc).mul <|
        Complex.continuous_exp.comp_continuousOn <|
          continuousOn_const.mul
            (((Complex.continuous_ofReal.comp_continuousOn hdef_c).add
              continuousOn_const).div_const _)
    refine (hbody_c.continuousAt (hopen.mem_nhds hz)).congr ?_
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp only [affineSaddlePos, ite_eq_right hw]

/-- Global continuity of `Dynamics.affineSaddleRevPos k lam` for `1 < lam`. -/
theorem continuous_affineSaddleRevPos (k : ℕ) {lam : ℝ} (hlam : 1 < lam) :
    Continuous (affineSaddleRevPos k lam) :=
  Complex.continuous_conj.comp (continuous_affineSaddlePos k hlam 0)

/-- Global continuity of `Dynamics.affineSaddleRevNeg k lam` for `1 < lam`. -/
theorem continuous_affineSaddleRevNeg (k : ℕ) {lam : ℝ} (hlam : 1 < lam) :
    Continuous (affineSaddleRevNeg k lam) :=
  continuous_const.mul (Complex.continuous_conj.comp (continuous_affineSaddlePos k hlam 0))

/-- Unique fixed point of `affineSaddlePos k lam j`: `affineSaddlePos k lam j z = z ↔ z = 0`. -/
theorem affineSaddlePos_eq_self_iff (k : ℕ) {lam : ℝ} (hlam : 1 < lam) (j : ℤ) (z : ℂ) :
    affineSaddlePos k lam j z = z ↔ z = 0 := by
  refine ⟨fun hfix ↦ ?_, fun h ↦ h ▸ affineSaddlePos_zero k lam j⟩
  have hpow := congrArg (· ^ (k + 1)) hfix
  rw [affineSaddlePos_pow_succ k hlam j z] at hpow
  have hre := congrArg Complex.re hpow
  have him := congrArg Complex.im hpow
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at hre
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add] at him
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  exact eq_zero_of_pow_eq_zero (Complex.ext
    ((mul_eq_zero.mp (by linarith : (lam - 1) * (z ^ (k + 1)).re = 0)).resolve_left (by linarith))
    ((mul_eq_zero.mp (by linarith : (1 - lam⁻¹) * (z ^ (k + 1)).im = 0)).resolve_left
      (by linarith)))

/-- Unique fixed point of `affineSaddleRevPos k lam`: `affineSaddleRevPos k lam z = z ↔ z = 0`. -/
theorem affineSaddleRevPos_eq_self_iff (k : ℕ) {lam : ℝ} (hlam : 1 < lam) (z : ℂ) :
    affineSaddleRevPos k lam z = z ↔ z = 0 := by
  refine ⟨fun hfix ↦ ?_, fun h ↦ h ▸ affineSaddleRevPos_zero k lam⟩
  have hpow := congrArg (· ^ (k + 1)) hfix
  rw [affineSaddleRevPos_pow_succ k hlam z] at hpow
  have hre := congrArg Complex.re hpow
  have him := congrArg Complex.im hpow
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero] at hre
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_sub] at him
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr (by linarith)
  exact eq_zero_of_pow_eq_zero (Complex.ext
    ((mul_eq_zero.mp (by linarith : (lam - 1) * (z ^ (k + 1)).re = 0)).resolve_left (by linarith))
    ((mul_eq_zero.mp (by linarith : (1 + lam⁻¹) * (z ^ (k + 1)).im = 0)).resolve_left
      (by linarith)))

/-- Unique fixed point of `affineSaddleRevNeg k lam`: `affineSaddleRevNeg k lam z = z ↔ z = 0`. -/
theorem affineSaddleRevNeg_eq_self_iff (k : ℕ) {lam : ℝ} (hlam : 1 < lam) (z : ℂ) :
    affineSaddleRevNeg k lam z = z ↔ z = 0 := by
  refine ⟨fun hfix ↦ ?_, fun h ↦ h ▸ affineSaddleRevNeg_zero k lam⟩
  have hpow := congrArg (· ^ (k + 1)) hfix
  rw [affineSaddleRevNeg_pow_succ k hlam z] at hpow
  have hre := congrArg Complex.re hpow
  have him := congrArg Complex.im hpow
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at hre
  simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, neg_zero, zero_add] at him
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  exact eq_zero_of_pow_eq_zero (Complex.ext
    ((mul_eq_zero.mp (by linarith : (1 + lam) * (z ^ (k + 1)).re = 0)).resolve_left (by linarith))
    ((mul_eq_zero.mp (by linarith : (1 - lam⁻¹) * (z ^ (k + 1)).im = 0)).resolve_left
      (by linarith)))

end AffineSaddleAlgebra

section AffineSaddleIndices

/-- Normalized unit-circle continuous map `w ↦ g w / ‖g w‖` induced by a continuous
nowhere-vanishing planar field `g : Circle → ℂ`. -/
noncomputable def normalizeCircleField (g : Circle → ℂ) (hg : Continuous g)
    (hne : ∀ w : Circle, g w ≠ 0) : C(Circle, Circle) :=
  ⟨fun w ↦ ⟨(‖g w‖⁻¹ : ℝ) • g w, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne w))])⟩,
    Continuous.subtype_mk (((continuous_norm.comp hg).inv₀ fun w ↦
      norm_ne_zero_iff.mpr (hne w)).smul hg) _⟩

/-- Definitional expansion of `Dynamics.normalizeCircleField`. -/
theorem normalizeCircleField_def (g : Circle → ℂ) (hg : Continuous g)
    (hne : ∀ w : Circle, g w ≠ 0) :
    normalizeCircleField g hg hne =
      ⟨fun w ↦ ⟨(‖g w‖⁻¹ : ℝ) • g w, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne w))])⟩,
        Continuous.subtype_mk (((continuous_norm.comp hg).inv₀ fun w ↦
          norm_ne_zero_iff.mpr (hne w)).smul hg) _⟩ := rfl

/-- Evaluation of `Dynamics.normalizeCircleField` on `w : Circle` in `ℂ`. -/
@[simp, grind =]
theorem normalizeCircleField_apply (g : Circle → ℂ) (hg : Continuous g)
    (hne : ∀ w : Circle, g w ≠ 0) (w : Circle) :
    ((normalizeCircleField g hg hne w : Circle) : ℂ) = (‖g w‖⁻¹ : ℝ) • g w := rfl

/-- **Homotopy invariance of normalized circle degree.** Two continuous nowhere-vanishing fields
`g₀, g₁ : Circle → ℂ` linked by a continuous nowhere-vanishing homotopy `H : I × Circle → ℂ` have
equal normalized circle mapping degrees. -/
theorem circleDegree_normalize_eq_of_homotopy {g₀ g₁ : Circle → ℂ}
    (hg₀ : Continuous g₀) (hg₁ : Continuous g₁) (hne₀ : ∀ w, g₀ w ≠ 0) (hne₁ : ∀ w, g₁ w ≠ 0)
    (H : unitInterval × Circle → ℂ) (hHcont : Continuous H) (hHne : ∀ p, H p ≠ 0)
    (hH0 : ∀ w, H (0, w) = g₀ w) (hH1 : ∀ w, H (1, w) = g₁ w) :
    (normalizeCircleField g₀ hg₀ hne₀).circleDegree =
      (normalizeCircleField g₁ hg₁ hne₁).circleDegree := by
  refine ContinuousMap.circleDegree_eq_of_homotopic ⟨{
    toFun := fun p ↦ ⟨(‖H p‖⁻¹ : ℝ) • H p, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hHne p))])⟩
    continuous_toFun := Continuous.subtype_mk
      (((continuous_norm.comp hHcont).inv₀ fun p ↦ norm_ne_zero_iff.mpr (hHne p)).smul hHcont) _
    map_zero_left := fun w ↦ Subtype.ext (by
      change (‖H (0, w)‖⁻¹ : ℝ) • H (0, w) = (‖g₀ w‖⁻¹ : ℝ) • g₀ w; rw [hH0 w])
    map_one_left := fun w ↦ Subtype.ext (by
      change (‖H (1, w)‖⁻¹ : ℝ) • H (1, w) = (‖g₁ w‖⁻¹ : ℝ) • g₁ w; rw [hH1 w])
  }⟩

/-- **Linear homotopy invariance of normalized circle degree.** If the straight-line homotopy
`(1 - t) • g₀ w + t • g₁ w` never vanishes on `I × Circle`, then `g₀` and `g₁` have equal
normalized circle mapping degrees. -/
theorem circleDegree_normalize_eq_of_linear_ne_zero {g₀ g₁ : Circle → ℂ}
    (hg₀ : Continuous g₀) (hg₁ : Continuous g₁) (hne₀ : ∀ w, g₀ w ≠ 0) (hne₁ : ∀ w, g₁ w ≠ 0)
    (hlin : ∀ (t : unitInterval) (w : Circle), (1 - (t : ℝ)) • g₀ w + (t : ℝ) • g₁ w ≠ 0) :
    (normalizeCircleField g₀ hg₀ hne₀).circleDegree =
      (normalizeCircleField g₁ hg₁ hne₁).circleDegree :=
  circleDegree_normalize_eq_of_homotopy hg₀ hg₁ hne₀ hne₁
    (fun p ↦ (1 - (p.1 : ℝ)) • g₀ p.2 + (p.1 : ℝ) • g₁ p.2)
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hg₀.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hg₁.comp continuous_snd)))
    (fun ⟨t, w⟩ ↦ hlin t w) (fun w ↦ by simp) (fun w ↦ by simp)

/-- **Characterization of the circle degree of an arbitrary normalization `u : C(Circle, Circle)`**
agreeing pointwise with `(‖g w‖⁻¹ : ℝ) • g w`. -/
theorem circleDegree_eq_normalize {g : Circle → ℂ} (hg : Continuous g)
    (hne : ∀ w : Circle, g w ≠ 0) (u : C(Circle, Circle))
    (hu : ∀ w : Circle, (u w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w) :
    u.circleDegree = (normalizeCircleField g hg hne).circleDegree := by
  have heq : u = normalizeCircleField g hg hne := by ext w; exact hu w
  rw [heq]

/-- **Poincaré–Hopf index at `0` via normalized boundary circle degree.** If `g : ℂ → ℂ` is
continuous and vanishes only at `0`, its intrinsic `vectorFieldIndex` at `0` equals the
`circleDegree` of `normalizeCircleField` on `Circle`. -/
theorem vectorFieldIndex_zero_eq_normalize {g : ℂ → ℂ} (hg : Continuous g)
    (hzero : ∀ z : ℂ, g z = 0 ↔ z = 0) :
    vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model hg) (0 : ℂ) =
      (normalizeCircleField (fun w : Circle ↦ g (w : ℂ)) (hg.comp continuous_subtype_val)
        (fun w hw ↦ Circle.coe_ne_zero w ((hzero (w : ℂ)).mp hw))).circleDegree := by
  have h := PaperLib.PoincareHopf.circleDegree_eq_sum_vectorFieldIndex hg (Z := {0})
    (fun z ↦ by simp [hzero z]) (fun z hz ↦ by simp at hz; simp [hz])
    (normalizeCircleField (fun w : Circle ↦ g (w : ℂ)) (hg.comp continuous_subtype_val)
      (fun w hw ↦ Circle.coe_ne_zero w ((hzero (w : ℂ)).mp hw)))
    (fun _ ↦ rfl)
  simpa using h.symm

/-- Normalized circle degree of the antipodal field `w ↦ -(w : ℂ)` is `1`. -/
theorem circleDegree_normalize_neg_id :
    (normalizeCircleField (fun w : Circle ↦ -(w : ℂ))
      continuous_subtype_val.neg (fun w ↦ neg_ne_zero.mpr (Circle.coe_ne_zero w))).circleDegree =
      1 := by
  have heq : normalizeCircleField (fun w : Circle ↦ -(w : ℂ))
      continuous_subtype_val.neg (fun w ↦ neg_ne_zero.mpr (Circle.coe_ne_zero w)) =
      -(ContinuousMap.id Circle) := by
    ext w; change (‖-(w : ℂ)‖⁻¹ : ℝ) • (-(w : ℂ)) = -(w : ℂ)
    rw [norm_neg, Circle.norm_coe, inv_one, one_smul]
  rw [heq, ContinuousMap.circleDegree_neg, ContinuousMap.circleDegree_id]

/-- Normalized circle degree of the integer power field `w ↦ ((w ^ n : Circle) : ℂ)` is `n`. -/
theorem circleDegree_normalize_zpow (n : ℤ) :
    (normalizeCircleField (fun w : Circle ↦ ((w ^ n : Circle) : ℂ))
      (continuous_subtype_val.comp (continuous_zpow n))
      (fun w ↦ Circle.coe_ne_zero (w ^ n))).circleDegree = n := by
  have heq : normalizeCircleField (fun w : Circle ↦ ((w ^ n : Circle) : ℂ))
      (continuous_subtype_val.comp (continuous_zpow n))
      (fun w ↦ Circle.coe_ne_zero (w ^ n)) = Circle.zpowContinuousMap n := by
    ext w; simp
  rw [heq, ContinuousMap.circleDegree_zpowContinuousMap]

/-- **Boundary circle degree of `affineSaddlePos` with zero prong rotation.** When `(k + 1 : ℤ) ∣ j`
and `1 < lam`, the normalized displacement map `w ↦ (affineSaddlePos k lam j w - w) / ‖...‖` on
`Circle` has mapping degree `1 - 2 * (k + 1)`. -/
theorem circleDegree_affineSaddlePos_zero_rot (k : ℕ) {lam : ℝ} (hlam : 1 < lam) {j : ℤ}
    (hj : (k + 1 : ℤ) ∣ j) (u : C(Circle, Circle))
    (hu : ∀ w : Circle, (u w : ℂ) =
      (‖affineSaddlePos k lam j w - w‖⁻¹ : ℝ) • (affineSaddlePos k lam j w - w)) :
    u.circleDegree = 1 - 2 * (k + 1 : ℤ) := by
  have hg₀ : Continuous (fun w : Circle ↦ affineSaddlePos k lam j w - w) :=
    ((continuous_affineSaddlePos k hlam j).comp continuous_subtype_val).sub continuous_subtype_val
  have hne₀ : ∀ w : Circle, affineSaddlePos k lam j w - w ≠ 0 := fun w h ↦
    Circle.coe_ne_zero w ((affineSaddlePos_eq_self_iff k hlam j w).mp (sub_eq_zero.mp h))
  rw [circleDegree_eq_normalize hg₀ hne₀ u hu]
  set n : ℤ := 1 - 2 * (k + 1 : ℤ)
  have hg₁ : Continuous (fun w : Circle ↦ ((w ^ n : Circle) : ℂ)) :=
    continuous_subtype_val.comp (continuous_zpow n)
  have hne₁ : ∀ w : Circle, ((w ^ n : Circle) : ℂ) ≠ 0 := fun w ↦ Circle.coe_ne_zero (w ^ n)
  rw [← circleDegree_normalize_zpow n]
  refine circleDegree_normalize_eq_of_linear_ne_zero hg₀ hg₁ hne₀ hne₁ fun t w hzero ↦ ?_
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have h01 : 0 < 1 - (t : ℝ) ∨ 0 < (t : ℝ) := by
    by_cases ht : (t : ℝ) = 0
    · left; linarith
    · right; exact lt_of_le_of_ne ht0 (Ne.symm ht)
  set φ : ℝ := (k + 1 : ℝ) * θ
  set R : ℝ := saddleRadius k lam θ
  set δ : ℝ := saddleDeflection lam φ / (k + 1 : ℝ)
  have hRpos : 0 < R := saddleRadius_pos k hlam θ
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hpos0 : affineSaddlePos k lam j (Circle.exp θ : ℂ) =
      ((R : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ + δ : ℝ) : ℂ)) := by
    rw [affineSaddlePos_eq_zero_rot k lam hj, affineSaddlePos_circleExp, Int.cast_zero, mul_zero,
      zero_div, add_zero, saddleAngle_def]
  have hce : (Circle.exp θ : ℂ) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Circle.coe_exp, mul_comm]
  have hpow_n : (((Circle.exp θ) ^ n : Circle) : ℂ) =
      Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((-(2 * φ) : ℝ) : ℂ)) := by
    rw [← Circle.exp_intCast_mul, Circle.coe_exp, ← Complex.exp_add]
    congr 1; simp only [n, φ]; push_cast; ring
  have hfact : Complex.exp (Complex.I * (θ : ℂ)) *
      ((1 - (t : ℝ)) • (((R : ℝ) : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) - 1) +
        (t : ℝ) • Complex.exp (Complex.I * ((-(2 * φ) : ℝ) : ℂ))) = 0 := by
    have hmul : Complex.exp (Complex.I * (θ : ℂ)) *
        ((1 - (t : ℝ)) • (((R : ℝ) : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) - 1) +
          (t : ℝ) • Complex.exp (Complex.I * ((-(2 * φ) : ℝ) : ℂ))) =
        (1 - (t : ℝ)) • (affineSaddlePos k lam j (Circle.exp θ : ℂ) - (Circle.exp θ : ℂ)) +
          (t : ℝ) • (((Circle.exp θ) ^ n : Circle) : ℂ) := by
      rw [hpos0, hce, hpow_n, Complex.real_smul, Complex.real_smul, Complex.real_smul,
        Complex.real_smul]
      have hexp : Complex.exp (Complex.I * ((θ + δ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (δ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hmul]; exact hzero
  have hcomb : (1 - (t : ℝ)) • (((R : ℝ) : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) - 1) +
      (t : ℝ) • Complex.exp (Complex.I * ((-(2 * φ) : ℝ) : ℂ)) = 0 :=
    (mul_eq_zero.mp hfact).resolve_left (Complex.exp_ne_zero _)
  have hcomb_im := congrArg Complex.im hcomb
  have hcomb_re := congrArg Complex.re hcomb
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im, Complex.one_im, sub_zero,
    (exp_I_re_im _).2, Real.sin_neg, Complex.zero_im] at hcomb_im
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.one_re,
    (exp_I_re_im _).1, Real.cos_neg, Complex.zero_re] at hcomb_re
  have hδ_lt : δ < π / 2 := by
    have h1 : saddleDeflection lam φ < π / 2 := Real.arctan_lt_pi_div_two _
    have h2 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith
    by_cases hs : 0 ≤ saddleDeflection lam φ
    · have : δ ≤ saddleDeflection lam φ / 1 := div_le_div_of_nonneg_left hs zero_lt_one h2
      linarith [div_one (saddleDeflection lam φ)]
    · have : δ < 0 := div_neg_of_neg_of_pos (lt_of_not_ge hs) hkpos
      linarith [Real.pi_pos]
  have hδ_gt : -(π / 2) < δ := by
    have h1 : -(π / 2) < saddleDeflection lam φ := Real.neg_pi_div_two_lt_arctan _
    have h2 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith
    by_cases hs : 0 ≤ saddleDeflection lam φ
    · have : 0 ≤ δ := div_nonneg hs hkpos.le; linarith [Real.pi_pos]
    · have hneg : saddleDeflection lam φ < 0 := lt_of_not_ge hs
      have hdiv : saddleDeflection lam φ ≤ δ := by rw [le_div_iff₀ hkpos]; nlinarith
      linarith
  have hinv_lt : lam⁻¹ < lam := (inv_lt_one_of_one_lt₀ hlam).trans hlam
  have hden : 0 < lam * Real.cos φ ^ 2 + lam⁻¹ * Real.sin φ ^ 2 := saddle_denom_pos hlam φ
  rcases lt_trichotomy (Real.sin (2 * φ)) 0 with hsin_neg | hsin_zero | hsin_pos
  · have hsc_neg : Real.sin φ * Real.cos φ < 0 := by linarith [Real.sin_two_mul φ]
    have hδ_pos : 0 < δ := by
      apply div_pos _ hkpos; rw [saddleDeflection_def, Real.arctan_pos]
      exact div_pos (by rw [mul_assoc]; exact mul_pos_of_neg_of_neg (sub_neg.mpr hinv_lt) hsc_neg)
        hden
    have h1 : 0 < R * Real.sin δ :=
      mul_pos hRpos (Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos]))
    have h2 : 0 < -Real.sin (2 * φ) := neg_pos.mpr hsin_neg
    rcases h01 with h1t | h2t <;> nlinarith
  · have hsc0 : Real.sin φ * Real.cos φ = 0 := by linarith [Real.sin_two_mul φ]
    have hδ0 : δ = 0 := by
      simp only [δ, saddleDeflection_def]
      rw [mul_assoc, hsc0, mul_zero, zero_div, Real.arctan_zero, zero_div]
    rw [hδ0, Real.cos_zero, mul_one] at hcomb_re
    rcases mul_eq_zero.mp hsc0 with hsin0 | hcos0
    · have hcos2 : Real.cos φ ^ 2 = 1 := by
        have hsc := Real.cos_sq_add_sin_sq φ; rw [hsin0] at hsc; linarith
      have hcos2φ : Real.cos (2 * φ) = 1 := by rw [Real.cos_two_mul, hcos2]; ring
      have hR_gt : 1 < R := by
        simp only [R, saddleRadius_def]
        change 1 < (lam ^ 2 * Real.cos φ ^ 2 + lam⁻¹ ^ 2 * Real.sin φ ^ 2) ^
          ((1 : ℝ) / (2 * (k + 1 : ℝ)))
        rw [hcos2, hsin0, zero_pow two_ne_zero, mul_zero, add_zero, mul_one]
        exact Real.one_lt_rpow (by nlinarith) (by positivity)
      rw [hcos2φ] at hcomb_re
      rcases h01 with h1t | h2t <;> nlinarith
    · have hsin2 : Real.sin φ ^ 2 = 1 := by
        have hsc := Real.cos_sq_add_sin_sq φ; rw [hcos0] at hsc; linarith
      have hcos2φ : Real.cos (2 * φ) = -1 := by rw [Real.cos_two_mul, hcos0]; ring
      have hR_lt : R < 1 := by
        simp only [R, saddleRadius_def]
        change (lam ^ 2 * Real.cos φ ^ 2 + lam⁻¹ ^ 2 * Real.sin φ ^ 2) ^
          ((1 : ℝ) / (2 * (k + 1 : ℝ))) < 1
        rw [hcos0, hsin2, zero_pow two_ne_zero, mul_zero, zero_add, mul_one]
        have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr (by linarith)
        have hinv_lt1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
        exact Real.rpow_lt_one (sq_nonneg _) (by nlinarith) (by positivity)
      rw [hcos2φ] at hcomb_re
      rcases h01 with h1t | h2t <;> nlinarith
  · have hsc_pos : 0 < Real.sin φ * Real.cos φ := by linarith [Real.sin_two_mul φ]
    have hδ_neg : δ < 0 := by
      apply div_neg_of_neg_of_pos _ hkpos; rw [saddleDeflection_def, Real.arctan_lt_zero]
      exact div_neg_of_neg_of_pos
        (by rw [mul_assoc]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hinv_lt) hsc_pos) hden
    have hsinδ_neg : Real.sin δ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hδ_neg) (by linarith [Real.pi_pos])
      rw [Real.sin_neg] at this; linarith
    have h1 : R * Real.sin δ < 0 := mul_neg_of_pos_of_neg hRpos hsinδ_neg
    have h2 : -Real.sin (2 * φ) < 0 := neg_neg_of_pos hsin_pos
    rcases h01 with h1t | h2t <;> nlinarith

/-- **Intrinsic Poincaré–Hopf fixed-point index of `affineSaddlePos` with zero prong rotation.**
When `(k + 1 : ℤ) ∣ j` and `1 < lam`, the local index of `z ↦ affineSaddlePos k lam j z - z` at
`0` equals `1 - 2 * (k + 1)`. -/
theorem vectorFieldIndex_affineSaddlePos_zero_rot (k : ℕ) {lam : ℝ} (hlam : 1 < lam) {j : ℤ}
    (hj : (k + 1 : ℤ) ∣ j) :
    vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun z : ℂ ↦ ((affineSaddlePos k lam j z - z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z))
        (continuous_totalSpaceMk_model ((continuous_affineSaddlePos k hlam j).sub continuous_id))
        (0 : ℂ) =
      1 - 2 * (k + 1 : ℤ) := by
  rw [vectorFieldIndex_zero_eq_normalize ((continuous_affineSaddlePos k hlam j).sub continuous_id)
    (fun z ↦ by
      change affineSaddlePos k lam j z - z = 0 ↔ z = 0
      rw [sub_eq_zero]; exact affineSaddlePos_eq_self_iff k hlam j z)]
  exact circleDegree_affineSaddlePos_zero_rot k hlam hj _ (fun _ ↦ rfl)

/-- **Boundary circle degree of `affineSaddlePos` with nonzero prong rotation.** When
`¬ (k + 1 : ℤ) ∣ j` and `1 < lam`, the normalized displacement map on `Circle` has mapping degree
`1`. -/
theorem circleDegree_affineSaddlePos_nonzero_rot (k : ℕ) {lam : ℝ} (hlam : 1 < lam) {j : ℤ}
    (hj : ¬ (k + 1 : ℤ) ∣ j) (u : C(Circle, Circle))
    (hu : ∀ w : Circle, (u w : ℂ) =
      (‖affineSaddlePos k lam j w - w‖⁻¹ : ℝ) • (affineSaddlePos k lam j w - w)) :
    u.circleDegree = 1 := by
  have hg₀ : Continuous (fun w : Circle ↦ affineSaddlePos k lam j w - w) :=
    ((continuous_affineSaddlePos k hlam j).comp continuous_subtype_val).sub continuous_subtype_val
  have hne₀ : ∀ w : Circle, affineSaddlePos k lam j w - w ≠ 0 := fun w h ↦
    Circle.coe_ne_zero w ((affineSaddlePos_eq_self_iff k hlam j w).mp (sub_eq_zero.mp h))
  rw [circleDegree_eq_normalize hg₀ hne₀ u hu, ← circleDegree_normalize_neg_id]
  refine circleDegree_normalize_eq_of_linear_ne_zero hg₀ continuous_subtype_val.neg hne₀
    (fun w ↦ neg_ne_zero.mpr (Circle.coe_ne_zero w)) fun t w hzero ↦ ?_
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  have hsimp : (1 - (t : ℝ)) • affineSaddlePos k lam j (Circle.exp θ : ℂ) = (Circle.exp θ : ℂ) := by
    change (1 - (t : ℝ)) • (affineSaddlePos k lam j (Circle.exp θ : ℂ) - (Circle.exp θ : ℂ)) +
      (t : ℝ) • (-(Circle.exp θ : ℂ)) = 0 at hzero
    rw [Complex.real_smul, Complex.real_smul] at hzero
    rw [Complex.real_smul]; push_cast at hzero ⊢; linear_combination hzero
  rw [affineSaddlePos_circleExp, Circle.coe_exp] at hsimp
  have ht1_nn : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hR_pos : 0 < saddleRadius k lam θ := saddleRadius_pos k hlam θ
  set α : ℝ := saddleDeflection lam ((k + 1 : ℝ) * θ) / (k + 1 : ℝ) +
    2 * π * (j : ℝ) / (k + 1 : ℝ)
  have hnorm_eq : (1 - (t : ℝ)) * saddleRadius k lam θ = 1 := by
    have hn := congrArg norm hsimp
    rw [norm_smul, Real.norm_of_nonneg ht1_nn, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR_pos.le,
      show Complex.I * ((saddleAngle k lam θ + 2 * π * (j : ℝ) / (k + 1 : ℝ) : ℝ) : ℂ) =
        ((saddleAngle k lam θ + 2 * π * (j : ℝ) / (k + 1 : ℝ) : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one] at hn
    exact hn
  have hexp_eq : Complex.exp (Complex.I * (α : ℂ)) = 1 := by
    have hsplit_exp : Complex.exp (Complex.I *
        ((saddleAngle k lam θ + 2 * π * (j : ℝ) / (k + 1 : ℝ) : ℝ) : ℂ)) =
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (Complex.I * (α : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [α, saddleAngle_def]; push_cast; ring
    have hmul : (((1 - (t : ℝ)) * saddleRadius k lam θ : ℝ) : ℂ) *
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (Complex.I * (α : ℂ))) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← hsplit_exp, Complex.ofReal_mul, mul_assoc]
      simpa only [Complex.real_smul] using hsimp
    rw [hnorm_eq, Complex.ofReal_one, one_mul] at hmul
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hmul.trans (mul_one _).symm)
  have hexpC : Circle.exp α = 1 := by
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_one, mul_comm (α : ℂ) Complex.I]
    exact hexp_eq
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hexpC
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hmul_k : saddleDeflection lam ((k + 1 : ℝ) * θ) + 2 * π * (j : ℝ) =
      (m : ℝ) * (2 * π) * (k + 1 : ℝ) := by
    have h1 := congrArg (· * (k + 1 : ℝ)) hm; dsimp only [α] at h1
    field_simp [hkpos.ne'] at h1; linarith
  have hdiff : saddleDeflection lam ((k + 1 : ℝ) * θ) =
      (((k + 1 : ℤ) * m - j : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
  have hne_int : (k + 1 : ℤ) * m - j ≠ 0 := fun h0 ↦
    hj ⟨m, by have : ((k : ℤ) + 1) * m = j := sub_eq_zero.mp h0; linarith⟩
  have habs_ge : (1 : ℝ) ≤ |(((k + 1 : ℤ) * m - j : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne_int
  have habs_def : |saddleDeflection lam ((k + 1 : ℝ) * θ)| < π / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at habs_def
  nlinarith [Real.pi_pos]

/-- **Intrinsic Poincaré–Hopf fixed-point index of `affineSaddlePos` with nonzero prong rotation.**
When `¬ (k + 1 : ℤ) ∣ j` and `1 < lam`, the local index of `z ↦ affineSaddlePos k lam j z - z` at
`0` equals `1`. -/
theorem vectorFieldIndex_affineSaddlePos_nonzero_rot (k : ℕ) {lam : ℝ} (hlam : 1 < lam) {j : ℤ}
    (hj : ¬ (k + 1 : ℤ) ∣ j) :
    vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun z : ℂ ↦ ((affineSaddlePos k lam j z - z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z))
        (continuous_totalSpaceMk_model ((continuous_affineSaddlePos k hlam j).sub continuous_id))
        (0 : ℂ) = 1 := by
  rw [vectorFieldIndex_zero_eq_normalize ((continuous_affineSaddlePos k hlam j).sub continuous_id)
    (fun z ↦ by
      change affineSaddlePos k lam j z - z = 0 ↔ z = 0
      rw [sub_eq_zero]; exact affineSaddlePos_eq_self_iff k hlam j z)]
  exact circleDegree_affineSaddlePos_nonzero_rot k hlam hj _ (fun _ ↦ rfl)

/-- **Boundary circle degree of `affineSaddleRevPos`.** For every `k : ℕ` and `1 < lam`, the
normalized displacement map `w ↦ (affineSaddleRevPos k lam w - w) / ‖...‖` on `Circle` has mapping
degree `-1`. -/
theorem circleDegree_affineSaddleRevPos (k : ℕ) {lam : ℝ} (hlam : 1 < lam) (u : C(Circle, Circle))
    (hu : ∀ w : Circle, (u w : ℂ) =
      (‖affineSaddleRevPos k lam w - w‖⁻¹ : ℝ) • (affineSaddleRevPos k lam w - w)) :
    u.circleDegree = -1 := by
  have hg₀ : Continuous (fun w : Circle ↦ affineSaddleRevPos k lam w - w) :=
    ((continuous_affineSaddleRevPos k hlam).comp continuous_subtype_val).sub continuous_subtype_val
  have hne₀ : ∀ w : Circle, affineSaddleRevPos k lam w - w ≠ 0 := fun w h ↦
    Circle.coe_ne_zero w ((affineSaddleRevPos_eq_self_iff k hlam w).mp (sub_eq_zero.mp h))
  rw [circleDegree_eq_normalize hg₀ hne₀ u hu]
  set c : ℝ := 2 * lam
  have hc_pos : 0 < c := by linarith
  have hrev_cont : Continuous (fun w : Circle ↦ affineSaddleRevPos k lam w) :=
    (continuous_affineSaddleRevPos k hlam).comp continuous_subtype_val
  have hg₁ : Continuous (fun w : Circle ↦ c • affineSaddleRevPos k lam w - w) :=
    ((continuous_const (y := c)).smul hrev_cont).sub continuous_subtype_val
  have hg₂ : Continuous (fun w : Circle ↦ c • affineSaddleRevPos k lam w) :=
    (continuous_const (y := c)).smul hrev_cont
  have hnorm_rev : ∀ w : Circle, lam⁻¹ ≤ ‖affineSaddleRevPos k lam w‖ := fun w ↦ by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    rw [affineSaddleRevPos_circleExp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (saddleRadius_pos k hlam θ).le,
      show Complex.I * ((-(saddleAngle k lam θ) : ℝ) : ℂ) =
        ((-(saddleAngle k lam θ) : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact inv_le_saddleRadius k hlam θ
  have hnorm_scaled : ∀ w : Circle, 2 ≤ ‖c • affineSaddleRevPos k lam w‖ := fun w ↦ by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hinv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    calc
      (2 : ℝ) = 2 * lam * lam⁻¹ := by rw [mul_assoc, hinv, mul_one]
      _ ≤ c * ‖affineSaddleRevPos k lam w‖ := mul_le_mul_of_nonneg_left (hnorm_rev w) hc_pos.le
  have hne₁ : ∀ w : Circle, c • affineSaddleRevPos k lam w - w ≠ 0 := fun w h ↦ by
    have hn := congrArg norm (sub_eq_zero.mp h); rw [Circle.norm_coe] at hn
    linarith [hnorm_scaled w]
  have hne₂ : ∀ w : Circle, c • affineSaddleRevPos k lam w ≠ 0 := fun w h ↦ by
    have hn := congrArg norm h; rw [norm_zero] at hn; linarith [hnorm_scaled w]
  have hstep1 : (normalizeCircleField _ hg₀ hne₀).circleDegree =
      (normalizeCircleField _ hg₁ hne₁).circleDegree := by
    refine circleDegree_normalize_eq_of_homotopy hg₀ hg₁ hne₀ hne₁
      (fun p ↦ (1 + (p.1 : ℝ) * (c - 1)) • affineSaddleRevPos k lam p.2 - p.2)
      (((continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
        continuous_const)).smul (hrev_cont.comp continuous_snd)).sub
        (continuous_subtype_val.comp continuous_snd))
      (fun ⟨t, w⟩ h ↦ ?_) (fun w ↦ by simp) (fun w ↦ by simp)
    set s : ℝ := 1 + (t : ℝ) * (c - 1)
    have hs_ge : 1 ≤ s := by have := t.2.1; nlinarith
    have hfix : (s : ℂ) * affineSaddleRevPos k lam w = (w : ℂ) := by
      rw [← Complex.real_smul]; exact sub_eq_zero.mp h
    have hpow := congrArg (· ^ (k + 1)) hfix
    rw [mul_pow, ← Complex.ofReal_pow, affineSaddleRevPos_pow_succ k hlam w] at hpow
    have hre := congrArg Complex.re hpow
    have him := congrArg Complex.im hpow
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.I_re, Complex.I_im, mul_zero] at hre
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.sub_im, Complex.I_re, Complex.I_im, one_mul, zero_sub] at him
    have hspow_ge : 1 ≤ s ^ (k + 1) := one_le_pow₀ hs_ge
    have hre0 : ((w : ℂ) ^ (k + 1)).re = 0 := by
      have hmul : (s ^ (k + 1) * lam - 1) * ((w : ℂ) ^ (k + 1)).re = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (by nlinarith)
    have him0 : ((w : ℂ) ^ (k + 1)).im = 0 := by
      have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr (by linarith)
      have hmul : (1 + s ^ (k + 1) * lam⁻¹) * ((w : ℂ) ^ (k + 1)).im = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (by nlinarith)
    exact Circle.coe_ne_zero w (eq_zero_of_pow_eq_zero (Complex.ext hre0 him0))
  have hstep2 : (normalizeCircleField _ hg₁ hne₁).circleDegree =
      (normalizeCircleField _ hg₂ hne₂).circleDegree := by
    refine circleDegree_normalize_eq_of_homotopy hg₁ hg₂ hne₁ hne₂
      (fun p ↦ c • affineSaddleRevPos k lam p.2 - (1 - (p.1 : ℝ)) • (p.2 : ℂ))
      ((hg₂.comp continuous_snd).sub
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)))
      (fun ⟨t, w⟩ h ↦ ?_) (fun w ↦ by simp) (fun w ↦ by simp)
    have hfix : c • affineSaddleRevPos k lam w = (1 - (t : ℝ)) • (w : ℂ) := sub_eq_zero.mp h
    have hn := congrArg norm hfix
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le,
      Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Circle.norm_coe, mul_one] at hn
    have hsc := hnorm_scaled w
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le] at hsc
    linarith [t.2.1]
  have hstep3 : (normalizeCircleField _ hg₂ hne₂).circleDegree = -1 := by
    have hcont_F : Continuous (fun θ : ℝ ↦ -saddleAngle k lam θ) := by
      refine Continuous.neg (continuous_id.add (Continuous.div_const ?_ _))
      exact Real.continuous_arctan.comp <|
        ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div
          ((continuous_const.mul ((Real.continuous_cos.comp
              (continuous_const.mul continuous_id)).pow 2)).add
            (continuous_const.mul ((Real.continuous_sin.comp
              (continuous_const.mul continuous_id)).pow 2))) fun θ ↦ (saddle_denom_pos hlam _).ne'
    have hlift : (normalizeCircleField _ hg₂ hne₂).IsCircleLift (fun θ ↦ -saddleAngle k lam θ) := by
      rw [ContinuousMap.isCircleLift_iff]
      refine ⟨hcont_F, fun θ ↦ ?_⟩
      apply Subtype.ext
      change (Circle.exp (-saddleAngle k lam θ) : ℂ) =
        (‖c • affineSaddleRevPos k lam (Circle.exp θ : ℂ)‖⁻¹ : ℝ) •
          (c • affineSaddleRevPos k lam (Circle.exp θ : ℂ))
      rw [affineSaddleRevPos_circleExp, norm_smul, Real.norm_of_nonneg hc_pos.le, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (saddleRadius_pos k hlam θ).le,
        show Complex.I * ((-(saddleAngle k lam θ) : ℝ) : ℂ) =
          ((-(saddleAngle k lam θ) : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Circle.coe_exp]
      have hpos : 0 < c * saddleRadius k lam θ := mul_pos hc_pos (saddleRadius_pos k hlam θ)
      have hcoef : (c * saddleRadius k lam θ)⁻¹ * c * saddleRadius k lam θ = 1 := by
        rw [mul_assoc, inv_mul_cancel₀ hpos.ne']
      rw [smul_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hcoef,
        Complex.ofReal_one, one_mul]
    refine ContinuousMap.circleDegree_eq_of_isCircleLift hlift ?_
    have h0 : saddleDeflection lam ((k + 1 : ℝ) * 0) = 0 := by simp [saddleDeflection_def]
    have h2pi : saddleDeflection lam ((k + 1 : ℝ) * (2 * π)) = 0 := by
      have hsin : Real.sin ((k + 1 : ℝ) * (2 * π)) = 0 := by
        rw [show (k + 1 : ℝ) * (2 * π) = (((2 * (k + 1) : ℕ) : ℝ)) * π by push_cast; ring,
          Real.sin_nat_mul_pi]
      simp [saddleDeflection_def, hsin]
    simp only [saddleAngle_def, h0, h2pi, zero_div, add_zero]; ring
  rw [hstep1, hstep2, hstep3]

/-- **Intrinsic Poincaré–Hopf fixed-point index of `affineSaddleRevPos`.** For every `k : ℕ` and
`1 < lam`, the local index of `z ↦ affineSaddleRevPos k lam z - z` at `0` equals `-1`. -/
theorem vectorFieldIndex_affineSaddleRevPos (k : ℕ) {lam : ℝ} (hlam : 1 < lam) :
    vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun z : ℂ ↦ ((affineSaddleRevPos k lam z - z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z))
        (continuous_totalSpaceMk_model ((continuous_affineSaddleRevPos k hlam).sub continuous_id))
        (0 : ℂ) = -1 := by
  rw [vectorFieldIndex_zero_eq_normalize ((continuous_affineSaddleRevPos k hlam).sub continuous_id)
    (fun z ↦ by
      change affineSaddleRevPos k lam z - z = 0 ↔ z = 0
      rw [sub_eq_zero]; exact affineSaddleRevPos_eq_self_iff k hlam z)]
  exact circleDegree_affineSaddleRevPos k hlam _ (fun _ ↦ rfl)

/-- **Boundary circle degree of `affineSaddleRevNeg`.** For every `k : ℕ` and `1 < lam`, the
normalized displacement map `w ↦ (affineSaddleRevNeg k lam w - w) / ‖...‖` on `Circle` has mapping
degree `1`. -/
theorem circleDegree_affineSaddleRevNeg (k : ℕ) {lam : ℝ} (hlam : 1 < lam) (u : C(Circle, Circle))
    (hu : ∀ w : Circle, (u w : ℂ) =
      (‖affineSaddleRevNeg k lam w - w‖⁻¹ : ℝ) • (affineSaddleRevNeg k lam w - w)) :
    u.circleDegree = 1 := by
  have hg₀ : Continuous (fun w : Circle ↦ affineSaddleRevNeg k lam w - w) :=
    ((continuous_affineSaddleRevNeg k hlam).comp continuous_subtype_val).sub continuous_subtype_val
  have hne₀ : ∀ w : Circle, affineSaddleRevNeg k lam w - w ≠ 0 := fun w h ↦
    Circle.coe_ne_zero w ((affineSaddleRevNeg_eq_self_iff k hlam w).mp (sub_eq_zero.mp h))
  rw [circleDegree_eq_normalize hg₀ hne₀ u hu, ← circleDegree_normalize_neg_id]
  refine circleDegree_normalize_eq_of_linear_ne_zero hg₀ continuous_subtype_val.neg hne₀
    (fun w ↦ neg_ne_zero.mpr (Circle.coe_ne_zero w)) fun t w hzero ↦ ?_
  set s : ℝ := 1 - (t : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr t.2.2
  have hs1 : s ≤ 1 := by linarith [t.2.1]
  have hfix : (s : ℂ) * affineSaddleRevNeg k lam w = (w : ℂ) := by
    change s • (affineSaddleRevNeg k lam w - (w : ℂ)) + (t : ℝ) • (-(w : ℂ)) = 0 at hzero
    rw [Complex.real_smul, Complex.real_smul] at hzero
    push_cast [s] at hzero ⊢; linear_combination hzero
  have hpow := congrArg (· ^ (k + 1)) hfix
  rw [mul_pow, ← Complex.ofReal_pow, affineSaddleRevNeg_pow_succ k hlam w] at hpow
  have hre := congrArg Complex.re hpow
  have him := congrArg Complex.im hpow
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.neg_re, Complex.I_re, Complex.I_im, mul_zero, add_zero] at hre
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.add_im, Complex.neg_im, Complex.I_re, Complex.I_im, one_mul, neg_zero, zero_add] at him
  have hspow_nn : 0 ≤ s ^ (k + 1) := pow_nonneg hs0 _
  have hspow_le : s ^ (k + 1) ≤ 1 := pow_le_one₀ hs0 hs1
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hre_coeff : 1 + s ^ (k + 1) * lam > 0 := by nlinarith
  have hre0 : ((w : ℂ) ^ (k + 1)).re = 0 := by
    have : (1 + s ^ (k + 1) * lam) * ((w : ℂ) ^ (k + 1)).re = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hre_coeff.ne'
  have him_coeff : 1 - s ^ (k + 1) * lam⁻¹ > 0 := by nlinarith
  have him0 : ((w : ℂ) ^ (k + 1)).im = 0 := by
    have : (1 - s ^ (k + 1) * lam⁻¹) * ((w : ℂ) ^ (k + 1)).im = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left him_coeff.ne'
  exact Circle.coe_ne_zero w (eq_zero_of_pow_eq_zero (Complex.ext hre0 him0))

/-- **Intrinsic Poincaré–Hopf fixed-point index of `affineSaddleRevNeg`.** For every `k : ℕ` and
`1 < lam`, the local index of `z ↦ affineSaddleRevNeg k lam z - z` at `0` equals `1`. -/
theorem vectorFieldIndex_affineSaddleRevNeg (k : ℕ) {lam : ℝ} (hlam : 1 < lam) :
    vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun z : ℂ ↦ ((affineSaddleRevNeg k lam z - z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z))
        (continuous_totalSpaceMk_model ((continuous_affineSaddleRevNeg k hlam).sub continuous_id))
        (0 : ℂ) = 1 := by
  rw [vectorFieldIndex_zero_eq_normalize ((continuous_affineSaddleRevNeg k hlam).sub continuous_id)
    (fun z ↦ by
      change affineSaddleRevNeg k lam z - z = 0 ↔ z = 0
      rw [sub_eq_zero]; exact affineSaddleRevNeg_eq_self_iff k hlam z)]
  exact circleDegree_affineSaddleRevNeg k hlam _ (fun _ ↦ rfl)

end AffineSaddleIndices

end Dynamics

/-! ### Section 2: Equi-cycle permutation theorem -/

namespace Equiv.Perm

section EquiCycle

/-- **Uniform minimal period for permutations without proper fixed-point powers.** If every power
`σ ^ m` fixing a point `x : α` is the identity `1`, then every `x : α` has minimal period equal to
`orderOf σ`. -/
theorem minimalPeriod_eq_orderOf_of_fixedPt_imp_eq_one {α : Type*} (σ : Equiv.Perm α)
    (hfix : ∀ (m : ℕ) (x : α), (σ ^ m) x = x → σ ^ m = 1) (x : α) :
    Function.minimalPeriod σ x = orderOf σ := by
  have hdvd₁ : Function.minimalPeriod σ x ∣ orderOf σ :=
    Function.IsPeriodicPt.minimalPeriod_dvd <| by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, pow_orderOf_eq_one,
        Perm.one_apply]
  have hdvd₂ : orderOf σ ∣ Function.minimalPeriod σ x :=
    orderOf_dvd_of_pow_eq_one <| hfix (Function.minimalPeriod σ x) x <| by
      rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  exact Nat.dvd_antisymm hdvd₁ hdvd₂

/-- **Equi-cycle divisibility theorem.** If `σ : Equiv.Perm α` on a finite type `α` satisfies that
every power fixing a point is the identity, then `orderOf σ ∣ Fintype.card α`. -/
theorem orderOf_dvd_card_of_fixedPt_imp_eq_one {α : Type*} [Fintype α] (σ : Equiv.Perm α)
    (hfix : ∀ (m : ℕ) (x : α), (σ ^ m) x = x → σ ^ m = 1) :
    orderOf σ ∣ Fintype.card α := by
  classical
  let s : Setoid α := SameCycle.setoid σ
  let Q := Quotient s
  let _ : Fintype Q := Fintype.ofFinite Q
  have hord_pos : 0 < orderOf σ := orderOf_pos σ
  have hfiber : ∀ q : Q, (Finset.univ.filter fun y : α ↦ Quotient.mk s y = q).card = orderOf σ := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hper : Function.minimalPeriod σ x = orderOf σ :=
      minimalPeriod_eq_orderOf_of_fixedPt_imp_eq_one σ hfix x
    have hbij : Finset.image (fun i : Fin (orderOf σ) ↦ (σ ^ i.1) x) Finset.univ =
        Finset.univ.filter (fun y : α ↦ Quotient.mk s y = Quotient.mk s x) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        exact Quotient.sound ⟨-(i.1 : ℤ), by simp [zpow_neg, zpow_natCast]⟩
      · intro hq
        obtain ⟨n, hn⟩ := (Quotient.exact hq).symm.exists_nat_pow_eq
        refine ⟨⟨n % orderOf σ, Nat.mod_lt n hord_pos⟩, ?_⟩
        change (σ ^ (n % orderOf σ)) x = y
        rw [← hn, Perm.coe_pow, Perm.coe_pow, ← hper, Function.iterate_mod_minimalPeriod_eq]
    rw [← hbij, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have h1 : σ^[i.1] x = σ^[j.1] x := by simpa [Perm.coe_pow] using hij
      exact Fin.ext <| (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (hper.symm ▸ i.2) (hper.symm ▸ j.2)).mp h1
  have hcard : Fintype.card α =
      ∑ q : Q, (Finset.univ.filter fun y : α ↦ Quotient.mk s y = q).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [hcard]
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact dvd_mul_left (orderOf σ) (Fintype.card Q)

/-- Concrete positive witness on `Fin 6`: the product of two disjoint `3`-cycles `(0 1 2)(3 4 5)`.
-/
def equiCycleTwoThreeCycles : Equiv.Perm (Fin 6) where
  toFun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3
  invFun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 3 | 5 => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp, grind =]
theorem equiCycleTwoThreeCycles_apply_zero : equiCycleTwoThreeCycles 0 = 1 := rfl

@[simp, grind =]
theorem equiCycleTwoThreeCycles_apply_three : equiCycleTwoThreeCycles 3 = 4 := rfl

/-- Positive witness on `Fin 6`: `equiCycleTwoThreeCycles` satisfies the equi-cycle fixed-point
condition, has `orderOf = 3`, and `3 ∣ Fintype.card (Fin 6)`. -/
theorem equiCycle_witness_fin_six :
    (∀ (m : ℕ) (x : Fin 6), (equiCycleTwoThreeCycles ^ m) x = x →
        equiCycleTwoThreeCycles ^ m = 1) ∧
      orderOf equiCycleTwoThreeCycles = 3 ∧
      orderOf equiCycleTwoThreeCycles ∣ Fintype.card (Fin 6) := by
  have hcube : equiCycleTwoThreeCycles ^ 3 = 1 := by ext i; fin_cases i <;> rfl
  have hne1 : equiCycleTwoThreeCycles ≠ 1 := by
    intro h; have := congrArg (fun σ : Equiv.Perm (Fin 6) ↦ σ 0) h; simp at this
  have hord : orderOf equiCycleTwoThreeCycles = 3 := orderOf_eq_prime hcube hne1
  have hfix : ∀ (m : ℕ) (x : Fin 6), (equiCycleTwoThreeCycles ^ m) x = x →
      equiCycleTwoThreeCycles ^ m = 1 := by
    intro m x hmx
    have hmod : equiCycleTwoThreeCycles ^ m = equiCycleTwoThreeCycles ^ (m % 3) := by
      have := Nat.div_add_mod m 3
      conv_lhs => rw [← this, pow_add, pow_mul, hcube, one_pow, one_mul]
    rw [hmod] at hmx ⊢
    have hlt : m % 3 < 3 := Nat.mod_lt m (by decide)
    interval_cases (m % 3)
    · rfl
    · exfalso; fin_cases x <;> simp [equiCycleTwoThreeCycles] at hmx
    · exfalso; fin_cases x <;> simp [sq, equiCycleTwoThreeCycles] at hmx
  exact ⟨hfix, hord, orderOf_dvd_card_of_fixedPt_imp_eq_one equiCycleTwoThreeCycles hfix⟩

/-- Negative sharpness witness on `Fin 3`: `Equiv.swap (0 : Fin 3) 1` has `orderOf = 2`, does not
divide `Fintype.card (Fin 3) = 3`, and violates the fixed-point condition at `x = 2`. -/
theorem not_fixedPt_imp_eq_one_swap_fin_three :
    ¬ (∀ (m : ℕ) (x : Fin 3), ((Equiv.swap (0 : Fin 3) 1) ^ m) x = x →
        (Equiv.swap (0 : Fin 3) 1) ^ m = 1) ∧
      ¬ orderOf (Equiv.swap (0 : Fin 3) 1) ∣ Fintype.card (Fin 3) := by
  have hsq : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1 := by rw [sq]; exact Equiv.swap_mul_self _ _
  have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by
    intro h; have := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h; simp at this
  have hord : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := orderOf_eq_prime hsq hne
  refine ⟨fun h ↦ hne ?_, ?_⟩
  · have hfix2 : ((Equiv.swap (0 : Fin 3) 1) ^ 1) 2 = 2 := by
      rw [pow_one]; exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simpa using h 1 2 hfix2
  · rw [hord, Fintype.card_fin]; decide

end EquiCycle

end Equiv.Perm

/-! ### Section 3: Pole-free orientation double-cover stratum bounds -/

namespace Dynamics

section PoleFreeDoubleCover

variable {S : Type*} [Fintype S]

/-- **Anti-invariant homology rank identity in `ℕ`.** For any admissible quadratic stratum profile
`(g, μ)` with `1 ≤ g`, the anti-invariant first Betti rank `2 * doubleCoverGenus g μ - 2 * g`
equals `2 * g - 2 + oddSingularityCard μ`. -/
theorem two_mul_doubleCoverGenus_sub_two_mul_eq {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) (hg : 1 ≤ g) :
    2 * doubleCoverGenus g μ - 2 * g = 2 * g - 2 + oddSingularityCard μ := by
  have hrh := riemann_hurwitz_doubleCoverGenus_nat hadm
  omega

/-- Every pole-free admissible quadratic stratum profile (`∀ s, 0 < μ s`) has genus `2 ≤ g`. -/
theorem two_le_genus_of_pos {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) (hpos : ∀ s, 0 < μ s) : 2 ≤ g := by
  have hsum_nonneg : 0 ≤ ∑ s : S, μ s := Finset.sum_nonneg fun s _ ↦ (hpos s).le
  have hsum_eq : ∑ s : S, μ s = 4 * (g : ℤ) - 4 := (isAdmissibleQuadStratum_iff.mp hadm).2.1
  rcases eq_or_ne g 0 with rfl | hg0
  · omega
  · rcases eq_or_ne g 1 with rfl | hg1
    · exfalso
      have hsum0 : ∑ s : S, μ s = 0 := by omega
      have hcard1 := one_le_card_of_isAdmissibleQuadStratum hadm
      obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card S)
      have hge : μ s₀ ≤ ∑ s : S, μ s :=
        Finset.single_le_sum (fun s _ ↦ (hpos s).le) (Finset.mem_univ s₀)
      linarith [hpos s₀]
    · omega

private lemma card_odd_add_two_even_le_of_pos {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) (hpos : ∀ s, 0 < μ s) :
    (oddSingularityCard μ : ℤ) + 2 * (evenSingularityCard μ : ℤ) ≤ 4 * (g : ℤ) - 4 := by
  have hsum_eq : ∑ s : S, μ s = 4 * (g : ℤ) - 4 := (isAdmissibleQuadStratum_iff.mp hadm).2.1
  have hpart : ∑ s : S, μ s =
      (∑ s ∈ oddSingularityFinset μ, μ s) + (∑ s ∈ evenSingularityFinset μ, μ s) := by
    have hcomp : evenSingularityFinset μ = Finset.univ.filter fun s : S ↦ ¬ Odd (μ s) := by
      ext s
      rw [mem_evenSingularityFinset_iff, Finset.mem_filter, and_iff_right (Finset.mem_univ s),
        Int.not_odd_iff_even]
    rw [oddSingularityFinset_def, hcomp,
      Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S) (fun s ↦ Odd (μ s))]
  have hodd_le : (oddSingularityCard μ : ℤ) ≤ ∑ s ∈ oddSingularityFinset μ, μ s := by
    rw [oddSingularityCard_def, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact Finset.sum_le_sum fun s _ ↦ by linarith [hpos s]
  have heven_le : 2 * (evenSingularityCard μ : ℤ) ≤ ∑ s ∈ evenSingularityFinset μ, μ s := by
    rw [evenSingularityCard_def, mul_comm, ← Int.nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun s hs ↦ by
      rcases mem_evenSingularityFinset_iff.mp hs with ⟨k, hk⟩; have := hpos s; omega
  linarith

/-- **Pole-free odd-singularity bound.** If `(g, μ)` is an admissible quadratic stratum profile
with `∀ s, 0 < μ s`, then `oddSingularityCard μ ≤ 4 * g - 4`. -/
theorem oddSingularityCard_le_of_pos {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) (hpos : ∀ s, 0 < μ s) :
    oddSingularityCard μ ≤ 4 * g - 4 := by
  have h := card_odd_add_two_even_le_of_pos hadm hpos
  have hg2 := two_le_genus_of_pos hadm hpos; omega

/-- **Pole-free orientation double-cover genus bound.** If `(g, μ)` is an admissible quadratic
stratum profile with `∀ s, 0 < μ s`, then `doubleCoverGenus g μ ≤ 4 * g - 3`. -/
theorem doubleCoverGenus_le_of_pos {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) (hpos : ∀ s, 0 < μ s) :
    doubleCoverGenus g μ ≤ 4 * g - 3 := by
  have hrh := riemann_hurwitz_doubleCoverGenus_nat hadm
  have hodd := oddSingularityCard_le_of_pos hadm hpos
  have hg2 := two_le_genus_of_pos hadm hpos; omega

/-- **Pole-free anti-invariant homology rank bound.** If `(g, μ)` is an admissible quadratic
stratum profile with `∀ s, 0 < μ s`, then `2 * (doubleCoverGenus g μ - g) ≤ 6 * g - 6`. -/
theorem two_mul_doubleCoverGenus_sub_le_of_pos {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) (hpos : ∀ s, 0 < μ s) :
    2 * (doubleCoverGenus g μ - g) ≤ 6 * g - 6 := by
  have hgenus := doubleCoverGenus_le_of_pos hadm hpos
  have hg2 := two_le_genus_of_pos hadm hpos; omega

/-- **Pole-free lifted singularity cardinality bound.** If `(g, μ)` is an admissible quadratic
stratum profile with `∀ s, 0 < μ s`, then `Fintype.card (LiftedSingularity μ) ≤ 4 * g - 4`. -/
theorem card_liftedSingularity_le_of_pos {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) (hpos : ∀ s, 0 < μ s) :
    Fintype.card (LiftedSingularity μ) ≤ 4 * g - 4 := by
  have hcard := card_liftedSingularity μ
  have h := card_odd_add_two_even_le_of_pos hadm hpos
  have hg2 := two_le_genus_of_pos hadm hpos; omega

/-- **Equality characterization for the pole-free double-cover genus bound.** Under `∀ s, 0 < μ s`,
`doubleCoverGenus g μ = 4 * g - 3` holds if and only if every singularity is a simple zero
(`∀ s, μ s = 1`). -/
theorem doubleCoverGenus_eq_four_mul_sub_three_iff {g : ℕ} {μ : S → ℤ}
    (hadm : IsAdmissibleQuadStratum g μ) (hpos : ∀ s, 0 < μ s) :
    doubleCoverGenus g μ = 4 * g - 3 ↔ ∀ s : S, μ s = 1 := by
  have hrh := riemann_hurwitz_doubleCoverGenus_nat hadm
  have hg2 := two_le_genus_of_pos hadm hpos
  have hsum_eq : ∑ s : S, μ s = 4 * (g : ℤ) - 4 := (isAdmissibleQuadStratum_iff.mp hadm).2.1
  constructor
  · intro heq s
    have hodd_eq : oddSingularityCard μ = 4 * g - 4 := by omega
    have hle := card_odd_add_two_even_le_of_pos hadm hpos
    have heven0 : evenSingularityCard μ = 0 := by omega
    have hpart := oddSingularityCard_add_evenSingularityCard μ
    have hcard_eq : (Fintype.card S : ℤ) = 4 * (g : ℤ) - 4 := by omega
    have hsum_ones : ∑ _t : S, (1 : ℤ) = 4 * (g : ℤ) - 4 := by simp [hcard_eq]
    have hall : ∀ t ∈ (Finset.univ : Finset S), (1 : ℤ) = μ t :=
      (Finset.sum_eq_sum_iff_of_le fun t _ ↦ by linarith [hpos t]).mp (hsum_ones.trans hsum_eq.symm)
    exact (hall s (Finset.mem_univ s)).symm
  · intro hall
    have hodd_all : oddSingularityFinset μ = Finset.univ := by
      ext s; simp [mem_oddSingularityFinset_iff, hall s]
    have hodd_card : (oddSingularityCard μ : ℤ) = 4 * (g : ℤ) - 4 := by
      rw [oddSingularityCard_def, hodd_all, Finset.card_univ]
      have h1 : ∑ _s : S, (1 : ℤ) = 4 * (g : ℤ) - 4 := by simpa [hall] using hsum_eq
      simpa using h1
    omega

/-- **Strict positivity of lifted Abelian orders for pole-free profiles.** If `∀ s, 0 < μ s`, then
every lifted singularity on the orientation double cover is a genuine zero of the lifted Abelian
differential (`0 < liftedAbelianOrder μ x`). -/
theorem liftedAbelianOrder_pos_of_pos {S : Type*} {μ : S → ℤ} (hpos : ∀ s, 0 < μ s)
    (x : LiftedSingularity μ) : 0 < liftedAbelianOrder μ x := by
  have hcoe := coe_liftedAbelianOrder (fun s ↦ by linarith [hpos s]) x
  rcases x with ⟨s, _⟩ | ⟨⟨s, ⟨k, hk⟩⟩, _⟩ <;>
    [simp only [liftedAbelianOrderInt_inl] at hcoe;
     simp only [liftedAbelianOrderInt_inr] at hcoe] <;>
    have h1 : (1 : ℤ) ≤ μ s := hpos s <;> omega

/-- Principal pole-free genus-`2` quadratic stratum profile `Q(1, 1, 1, 1)` on `Fin 4`. -/
def genusTwoQuadrupleOneOrder : Fin 4 → ℤ := fun _ ↦ 1

@[simp, grind =]
theorem genusTwoQuadrupleOneOrder_apply (i : Fin 4) : genusTwoQuadrupleOneOrder i = 1 := rfl

/-- `Q(1, 1, 1, 1)` at genus `2` is an admissible pole-free quadratic stratum profile attaining the
sharp upper bounds `doubleCoverGenus = 5 = 4 * 2 - 3`, `oddSingularityCard = 4 = 4 * 2 - 4`, and
`Fintype.card (LiftedSingularity _) = 4 = 4 * 2 - 4`, while `Q(1, 1, 2)` (`genusTwoTripleQuadOrder`)
is pole-free with strict inequality `doubleCoverGenus = 4 < 5`. -/
theorem poleFree_doubleCover_genus_two_witness :
    IsAdmissibleQuadStratum 2 genusTwoQuadrupleOneOrder ∧
      (∀ i : Fin 4, 0 < genusTwoQuadrupleOneOrder i) ∧
      doubleCoverGenus 2 genusTwoQuadrupleOneOrder = 5 ∧
      oddSingularityCard genusTwoQuadrupleOneOrder = 4 ∧
      Fintype.card (LiftedSingularity genusTwoQuadrupleOneOrder) = 4 ∧
      (∀ i : Fin 3, 0 < genusTwoTripleQuadOrder i) ∧
      doubleCoverGenus 2 genusTwoTripleQuadOrder = 4 ∧
      ¬ (∀ i : Fin 3, genusTwoTripleQuadOrder i = 1) := by
  have hadm1 : IsAdmissibleQuadStratum 2 genusTwoQuadrupleOneOrder := by
    rw [isAdmissibleQuadStratum_iff]
    exact ⟨fun _ ↦ by norm_num [genusTwoQuadrupleOneOrder_apply], by simp, by simp⟩
  have hpos1 : ∀ i : Fin 4, 0 < genusTwoQuadrupleOneOrder i := fun _ ↦ by simp
  have hg1 : doubleCoverGenus 2 genusTwoQuadrupleOneOrder = 5 :=
    (doubleCoverGenus_eq_four_mul_sub_three_iff hadm1 hpos1).mpr fun _ ↦ rfl
  have hodd1 : oddSingularityCard genusTwoQuadrupleOneOrder = 4 := by
    have := riemann_hurwitz_doubleCoverGenus_nat hadm1; omega
  have hcard1 : Fintype.card (LiftedSingularity genusTwoQuadrupleOneOrder) = 4 := by
    have h1 := card_liftedSingularity_add_oddSingularityCard genusTwoQuadrupleOneOrder
    rw [hodd1, Fintype.card_fin] at h1; omega
  exact ⟨hadm1, hpos1, hg1, hodd1, hcard1, fun i ↦ by fin_cases i <;> simp,
    doubleCoverGenus_genusTwoTripleQuadOrder, fun h ↦ by have h2 := h 2; simp at h2⟩

end PoleFreeDoubleCover

end Dynamics

end
