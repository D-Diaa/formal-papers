/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Landau–Coulomb Projection Kernel and Diffusion Matrix

Foundational definitions and algebraic/analytic properties of the $d$-dimensional Landau–Coulomb
collision kernel and nonlocal diffusion matrix on `EuclideanSpace ℝ (Fin d)` in Lean under
standard Lean axioms:

1. **Normalization constant**: `PDE.landauConst d = ((d - 1) d ω_d)⁻¹`, with
   `landauConst 3 = (8π)⁻¹`.
2. **Orthogonal tangential projection**: `PDE.tangentProjMatrix d z = Id - z ⊗ z / ‖z‖²`,
   with symmetry, idempotency, null direction along `z`, quadratic form, trace `d - 1`, operator
   contraction `‖P(z) ξ‖ ≤ ‖ξ‖`, and entry bound `|P_{ij}(z)| ≤ 1`.
3. **Landau–Coulomb matrix kernel**: `PDE.landauKernel d z = c_d ‖z‖^{2-d} P(z)`, with
   even symmetry `K_d(-z) = K_d(z)`, radial homogeneity `K_d(r z) = r^{2-d} K_d(z)`, positive
   semidefiniteness, operator/entry bounds, trace identity `Tr(K_d(z)) = (d - 2) G_d(z)`, and
   Borel measurability.
4. **Landau–Coulomb diffusion matrix**: `PDE.landauMatrix d u x` defined entrywise by
   `∫ y, u y * K_d(x - y)_{ij}`, with linearity, symmetry, quadratic form and positive
   semidefiniteness for nonnegative `u`, trace identity `Tr(A[u](x)) = (d - 2) (G_d * u)(x)`,
   entrywise integrability on `L¹(ℝ^d) ∩ L^p(ℝ^d)` (`p > d/2`) and `L¹(ℝ^d) ∩ L^∞(ℝ^d)`, and
   dilation covariance `A[u(r ·)](x) = r⁻² A[u](r x)`.
5. **Non-vacuity and sharpness witnesses**: unit-ball indicator witness establishing strict
   positivity of `⟪e₀, A[1_{B₁}](2 e₀) e₀⟫`, null-direction saturation `⟪z, K_d(z) z⟫ = 0`, and
   nonvanishing of `K_2(0)` showing sharpness of `3 ≤ d` at the pole.

## Main declarations

* `PDE.landauConst`, `PDE.landauConst_def`, `PDE.landauConst_pos`,
  `PDE.landauConst_nonneg`, `PDE.landauConst_three`
* `PDE.tangentProjMatrix`, `PDE.tangentProjMatrix_def`,
  `PDE.tangentProjMatrix_apply`, `PDE.tangentProjMatrix_zero`,
  `PDE.tangentProjMatrix_neg`, `PDE.tangentProjMatrix_smul`,
  `PDE.tangentProjMatrix_isSymm`, `PDE.tangentProjMatrix_toEuclideanLin`,
  `PDE.inner_tangentProjMatrix_toEuclideanLin`,
  `PDE.inner_tangentProjMatrix_nonneg`, `PDE.tangentProjMatrix_posSemidef`,
  `PDE.tangentProjMatrix_toEuclideanLin_self`,
  `PDE.tangentProjMatrix_mulVec_self`, `PDE.tangentProjMatrix_mul_self`,
  `PDE.trace_tangentProjMatrix`, `PDE.norm_sq_tangentProjMatrix_toEuclideanLin`,
  `PDE.norm_tangentProjMatrix_toEuclideanLin_le`,
  `PDE.abs_tangentProjMatrix_apply_le`
* `PDE.landauKernel`, `PDE.landauKernel_def`, `PDE.landauKernel_apply`,
  `PDE.landauKernel_zero`, `PDE.landauKernel_neg`,
  `PDE.landauKernel_smul`, `PDE.landauKernel_isSymm`,
  `PDE.landauKernel_toEuclideanLin`, `PDE.inner_landauKernel_toEuclideanLin`,
  `PDE.inner_landauKernel_nonneg`, `PDE.landauKernel_posSemidef`,
  `PDE.abs_landauKernel_apply_le`, `PDE.norm_landauKernel_toEuclideanLin_le`,
  `PDE.trace_landauKernel_eq`, `PDE.trace_landauKernel`,
  `PDE.measurable_landauKernel`
* `PDE.landauMatrix`, `PDE.landauMatrix_def`, `PDE.landauMatrix_apply`,
  `PDE.landauMatrix_zero`, `PDE.landauMatrix_const_mul`,
  `PDE.landauMatrix_add`, `PDE.landauMatrix_isSymm`,
  `PDE.inner_landauMatrix_toEuclideanLin`,
  `PDE.inner_landauMatrix_toEuclideanLin_apply`,
  `PDE.inner_landauMatrix_toEuclideanLin_nonneg`,
  `PDE.inner_landauMatrix_toEuclideanLin_nonneg_ae`,
  `PDE.landauMatrix_posSemidef`, `PDE.trace_landauMatrix`,
  `PDE.integrable_mul_landauKernel_of_memLp`,
  `PDE.integrable_mul_landauKernel_of_bounded`, `PDE.landauMatrix_comp_smul`
* `PDE.landauMatrix_indicator_unitBall_witness`,
  `PDE.inner_landauKernel_self_eq_zero`, `PDE.landauKernel_two_zero_ne_zero`
-/

@[expose] public section

noncomputable section

namespace PDE

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

private lemma posSemidef_of_isSymm_of_inner_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : M.IsSymm)
    (hNonneg : ∀ ξ : EuclideanSpace ℝ (Fin d), 0 ≤ inner ℝ ξ (M.toEuclideanLin ξ)) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun x ↦ ?_
  have h := hNonneg (WithLp.toLp 2 x)
  simpa only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, star_trivial, mul_comm] using h

/-! ### 1. Landau–Coulomb Normalization Constant -/

section LandauConst

/-- Normalization constant `c_d = ((d - 1) * d * ω_d)⁻¹` of the `d`-dimensional Landau–Coulomb
collision kernel, where `ω_d = volume.real (ball 0 1)` is the volume of the Euclidean unit ball in
`ℝ^d`. -/
def landauConst (d : ℕ) : ℝ :=
  (((d : ℝ) - 1) * d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹

/-- Defining formula for `landauConst d`. -/
theorem landauConst_def (d : ℕ) :
    landauConst d =
      (((d : ℝ) - 1) * d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ := rfl

/-- In dimension `d ≥ 2`, the Landau normalization constant `landauConst d` is strictly positive. -/
theorem landauConst_pos {d : ℕ} (hd : 2 ≤ d) : 0 < landauConst d := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd0 : (0 : ℝ) < d := by positivity
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    TauCeti.volume_real_unitBall_pos d
  rw [landauConst_def]
  exact inv_pos.mpr (mul_pos (mul_pos hd1 hd0) hω)

/-- In dimension `d ≥ 2`, `landauConst d` is nonnegative. -/
theorem landauConst_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ landauConst d :=
  (landauConst_pos hd).le

/-- Three-dimensional specialization `landauConst 3 = (8 * Real.pi)⁻¹`. -/
theorem landauConst_three : landauConst 3 = (8 * Real.pi)⁻¹ := by
  have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [landauConst_def, hvol]
  norm_num
  ring

end LandauConst

/-! ### 2. Orthogonal Tangential Projection Matrix -/

section TangentProjMatrix

/-- Orthogonal tangential projection matrix `P(z) = I - (z ⊗ z) / ‖z‖²` on `ℝ^d`. Under Lean's
zero-division convention `a / 0 = 0`, this evaluates to the identity matrix `1` at `z = 0`. -/
def tangentProjMatrix (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.of fun i j ↦ z i * z j / ‖z‖ ^ 2

/-- Defining formula for `tangentProjMatrix d z`. -/
theorem tangentProjMatrix_def (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    tangentProjMatrix d z =
      (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.of fun i j ↦ z i * z j / ‖z‖ ^ 2 := rfl

@[simp, grind =]
theorem tangentProjMatrix_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    tangentProjMatrix d z i j = (if i = j then 1 else 0) - z i * z j / ‖z‖ ^ 2 := by
  simp [tangentProjMatrix_def, Matrix.one_apply]

@[simp]
theorem tangentProjMatrix_zero (d : ℕ) : tangentProjMatrix d 0 = 1 := by
  ext i j
  simp [Matrix.one_apply]

@[simp]
theorem tangentProjMatrix_neg (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    tangentProjMatrix d (-z) = tangentProjMatrix d z := by
  ext i j
  simp

/-- Scale invariance of `tangentProjMatrix` under nonzero scalar dilation `r • z`. -/
theorem tangentProjMatrix_smul {d : ℕ} {r : ℝ} (hr : r ≠ 0) (z : EuclideanSpace ℝ (Fin d)) :
    tangentProjMatrix d (r • z) = tangentProjMatrix d z := by
  ext i j
  simp only [tangentProjMatrix_apply, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  congr 1
  calc (r * z i) * (r * z j) / (r ^ 2 * ‖z‖ ^ 2)
      = (r ^ 2 * (z i * z j)) / (r ^ 2 * ‖z‖ ^ 2) := by ring
    _ = z i * z j / ‖z‖ ^ 2 := mul_div_mul_left _ _ hr2

/-- `tangentProjMatrix d z` is symmetric for every `z : EuclideanSpace ℝ (Fin d)`. -/
theorem tangentProjMatrix_isSymm (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    (tangentProjMatrix d z).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [tangentProjMatrix_apply, eq_comm, mul_comm (z j) (z i)]

/-- Linear action of `tangentProjMatrix d z` on `EuclideanSpace ℝ (Fin d)`:
`P(z) ξ = ξ - (⟪z, ξ⟫ / ‖z‖²) z`. -/
theorem tangentProjMatrix_toEuclideanLin (d : ℕ) (z ξ : EuclideanSpace ℝ (Fin d)) :
    (tangentProjMatrix d z).toEuclideanLin ξ = ξ - (inner ℝ z ξ / ‖z‖ ^ 2) • z := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, tangentProjMatrix_apply,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  have hsum : ∑ x : Fin d, z i * z x / ‖z‖ ^ 2 * ξ x =
      (∑ x : Fin d, ξ x * z x) / ‖z‖ ^ 2 * z i := by
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  exact hsum

/-- Quadratic form of `tangentProjMatrix d z`:
`⟪ξ, P(z) ξ⟫ = ‖ξ‖² - ⟪z, ξ⟫² / ‖z‖²`. -/
theorem inner_tangentProjMatrix_toEuclideanLin (d : ℕ) (z ξ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ ξ ((tangentProjMatrix d z).toEuclideanLin ξ) =
      ‖ξ‖ ^ 2 - (inner ℝ z ξ) ^ 2 / ‖z‖ ^ 2 := by
  rw [tangentProjMatrix_toEuclideanLin, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_smul_right, real_inner_comm ξ z, div_mul_eq_mul_div, ← sq]

/-- Positive semidefiniteness of the quadratic form `⟪ξ, P(z) ξ⟫ ≥ 0` for all `z, ξ`. -/
theorem inner_tangentProjMatrix_nonneg (d : ℕ) (z ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ inner ℝ ξ ((tangentProjMatrix d z).toEuclideanLin ξ) := by
  rw [inner_tangentProjMatrix_toEuclideanLin, sub_nonneg]
  refine div_le_of_le_mul₀ (sq_nonneg _) (sq_nonneg _) ?_
  have hcs : (inner ℝ z ξ) ^ 2 ≤ (‖z‖ * ‖ξ‖) ^ 2 := by
    rw [← sq_abs (inner ℝ z ξ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z ξ) 2
  nlinarith

/-- `tangentProjMatrix d z` is positive semidefinite as a matrix on `Fin d` for every `z`. -/
theorem tangentProjMatrix_posSemidef (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    (tangentProjMatrix d z).PosSemidef :=
  posSemidef_of_isSymm_of_inner_nonneg (tangentProjMatrix_isSymm d z)
    (inner_tangentProjMatrix_nonneg d z)

/-- `tangentProjMatrix d z` annihilates `z` under `toEuclideanLin`. -/
theorem tangentProjMatrix_toEuclideanLin_self (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    (tangentProjMatrix d z).toEuclideanLin z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hzn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    rw [tangentProjMatrix_toEuclideanLin, real_inner_self_eq_norm_sq, div_self hzn, one_smul,
      sub_self]

/-- For nonzero `z`, `Matrix.mulVec (tangentProjMatrix d z) z.ofLp = 0`. -/
theorem tangentProjMatrix_mulVec_self {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    Matrix.mulVec (tangentProjMatrix d z) z.ofLp = 0 := by
  have hzn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h := tangentProjMatrix_toEuclideanLin d z z
  rw [real_inner_self_eq_norm_sq, div_self hzn, one_smul, sub_self,
    Matrix.toLpLin_apply] at h
  exact congrArg WithLp.ofLp h

/-- For nonzero `z`, `tangentProjMatrix d z` is idempotent: `P(z) * P(z) = P(z)`. -/
theorem tangentProjMatrix_mul_self {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    tangentProjMatrix d z * tangentProjMatrix d z = tangentProjMatrix d z := by
  have hzn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun ξ ↦ ?_)
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, tangentProjMatrix_toEuclideanLin,
    tangentProjMatrix_toEuclideanLin]
  have hdot : inner ℝ z (ξ - (inner ℝ z ξ / ‖z‖ ^ 2) • z) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hzn, sub_self]
  rw [hdot, zero_div, zero_smul, sub_zero]

/-- For nonzero `z`, the matrix trace of `tangentProjMatrix d z` equals `(d : ℝ) - 1`. -/
theorem trace_tangentProjMatrix {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    (tangentProjMatrix d z).trace = (d : ℝ) - 1 := by
  have hzn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hnorm_sq : ∑ i : Fin d, z i * z i = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  simp only [Matrix.trace, Matrix.diag_apply, tangentProjMatrix_apply, ↓reduceIte,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.sum_div, hnorm_sq, div_self hzn]

/-- Exact squared Euclidean norm of `(tangentProjMatrix d z).toEuclideanLin ξ`. -/
theorem norm_sq_tangentProjMatrix_toEuclideanLin (d : ℕ) (z ξ : EuclideanSpace ℝ (Fin d)) :
    ‖(tangentProjMatrix d z).toEuclideanLin ξ‖ ^ 2 =
      ‖ξ‖ ^ 2 - (inner ℝ z ξ) ^ 2 / ‖z‖ ^ 2 := by
  rw [tangentProjMatrix_toEuclideanLin]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hzn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm ξ z]
    field_simp [hzn]
    ring

/-- Operator contraction bound: `‖(tangentProjMatrix d z).toEuclideanLin ξ‖ ≤ ‖ξ‖`. -/
theorem norm_tangentProjMatrix_toEuclideanLin_le (d : ℕ) (z ξ : EuclideanSpace ℝ (Fin d)) :
    ‖(tangentProjMatrix d z).toEuclideanLin ξ‖ ≤ ‖ξ‖ := by
  have hsq : ‖(tangentProjMatrix d z).toEuclideanLin ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [norm_sq_tangentProjMatrix_toEuclideanLin]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith [norm_nonneg ((tangentProjMatrix d z).toEuclideanLin ξ), norm_nonneg ξ]

/-- Entrywise bound `|tangentProjMatrix d z i j| ≤ 1` for all `z` and coordinates `i, j`. -/
theorem abs_tangentProjMatrix_apply_le (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |tangentProjMatrix d z i j| ≤ 1 := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hei : ‖ei‖ = 1 := by simp [ei]
  have hej : ‖ej‖ = 1 := by simp [ej]
  have hij : tangentProjMatrix d z i j =
      inner ℝ ei ((tangentProjMatrix d z).toEuclideanLin ej) := by
    simp [ei, ej, PiLp.inner_apply, Matrix.toLpLin_apply]
  rw [hij]
  calc |inner ℝ ei ((tangentProjMatrix d z).toEuclideanLin ej)|
      ≤ ‖ei‖ * ‖(tangentProjMatrix d z).toEuclideanLin ej‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖ej‖ := by
        rw [hei]
        exact mul_le_mul_of_nonneg_left (norm_tangentProjMatrix_toEuclideanLin_le d z ej)
          zero_le_one
    _ = 1 := by rw [hej, mul_one]

end TangentProjMatrix

/-! ### 3. Landau–Coulomb Matrix Kernel -/

section LandauKernel

/-- The `d`-dimensional Landau–Coulomb matrix kernel
`K_d(z) = c_d ‖z‖^{2 - d} (I - (z ⊗ z) / ‖z‖²)` on `EuclideanSpace ℝ (Fin d)`. -/
def landauKernel (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (landauConst d * ‖z‖ ^ (2 - (d : ℝ))) • tangentProjMatrix d z

/-- Defining formula for `landauKernel d z`. -/
theorem landauKernel_def (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    landauKernel d z = (landauConst d * ‖z‖ ^ (2 - (d : ℝ))) • tangentProjMatrix d z := rfl

@[simp, grind =]
theorem landauKernel_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    landauKernel d z i j = (landauConst d * ‖z‖ ^ (2 - (d : ℝ))) * tangentProjMatrix d z i j :=
  rfl

@[simp]
theorem landauKernel_zero {d : ℕ} (hd : 3 ≤ d) : landauKernel d 0 = 0 := by
  have hexp : 2 - (d : ℝ) ≠ 0 := by
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simp [landauKernel_def, Real.zero_rpow hexp]

@[simp]
theorem landauKernel_neg (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    landauKernel d (-z) = landauKernel d z := by
  simp [landauKernel_def]

/-- Radial homogeneity of `landauKernel` under positive scaling `r > 0`:
`K_d(r • z) = r ^ (2 - d) • K_d(z)`. -/
theorem landauKernel_smul {d : ℕ} {r : ℝ} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin d)) :
    landauKernel d (r • z) = (r ^ (2 - (d : ℝ))) • landauKernel d z := by
  rw [landauKernel_def, landauKernel_def, tangentProjMatrix_smul hr.ne', norm_smul,
    Real.norm_eq_abs, abs_of_pos hr, Real.mul_rpow hr.le (norm_nonneg z), smul_smul]
  congr 1
  ring

/-- `landauKernel d z` is symmetric for every `z : EuclideanSpace ℝ (Fin d)`. -/
theorem landauKernel_isSymm (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    (landauKernel d z).IsSymm :=
  (tangentProjMatrix_isSymm d z).smul _

/-- Linear action of `landauKernel d z` on `EuclideanSpace ℝ (Fin d)`. -/
theorem landauKernel_toEuclideanLin (d : ℕ) (z ξ : EuclideanSpace ℝ (Fin d)) :
    (landauKernel d z).toEuclideanLin ξ =
      (landauConst d * ‖z‖ ^ (2 - (d : ℝ))) • (ξ - (inner ℝ z ξ / ‖z‖ ^ 2) • z) := by
  rw [landauKernel_def, map_smul, LinearMap.smul_apply, tangentProjMatrix_toEuclideanLin]

/-- Quadratic form of `landauKernel d z`:
`⟪ξ, K_d(z) ξ⟫ = c_d ‖z‖^{2 - d} (‖ξ‖² - ⟪z, ξ⟫² / ‖z‖²)`. -/
theorem inner_landauKernel_toEuclideanLin (d : ℕ) (z ξ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ ξ ((landauKernel d z).toEuclideanLin ξ) =
      landauConst d * ‖z‖ ^ (2 - (d : ℝ)) * (‖ξ‖ ^ 2 - (inner ℝ z ξ) ^ 2 / ‖z‖ ^ 2) := by
  rw [landauKernel_toEuclideanLin, real_inner_smul_right, ← tangentProjMatrix_toEuclideanLin,
    inner_tangentProjMatrix_toEuclideanLin]

/-- Nonnegativity of the quadratic form `⟪ξ, K_d(z) ξ⟫ ≥ 0` in dimension `d ≥ 2`. -/
theorem inner_landauKernel_nonneg {d : ℕ} (hd : 2 ≤ d) (z ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ inner ℝ ξ ((landauKernel d z).toEuclideanLin ξ) := by
  rw [landauKernel_def, map_smul, LinearMap.smul_apply, real_inner_smul_right]
  exact mul_nonneg (mul_nonneg (landauConst_nonneg hd) (Real.rpow_nonneg (norm_nonneg z) _))
    (inner_tangentProjMatrix_nonneg d z ξ)

/-- In dimension `d ≥ 2`, `landauKernel d z` is positive semidefinite for every `z`. -/
theorem landauKernel_posSemidef {d : ℕ} (hd : 2 ≤ d) (z : EuclideanSpace ℝ (Fin d)) :
    (landauKernel d z).PosSemidef :=
  posSemidef_of_isSymm_of_inner_nonneg (landauKernel_isSymm d z)
    (inner_landauKernel_nonneg hd z)

/-- Entrywise bound `|K_d(z)_{ij}| ≤ c_d ‖z‖^{2 - d}` in dimension `d ≥ 2`. -/
theorem abs_landauKernel_apply_le {d : ℕ} (hd : 2 ≤ d) (z : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    |landauKernel d z i j| ≤ landauConst d * ‖z‖ ^ (2 - (d : ℝ)) := by
  have hc : 0 ≤ landauConst d * ‖z‖ ^ (2 - (d : ℝ)) :=
    mul_nonneg (landauConst_nonneg hd) (Real.rpow_nonneg (norm_nonneg z) _)
  rw [landauKernel_apply, abs_mul, abs_of_nonneg hc]
  exact mul_le_of_le_one_right hc (abs_tangentProjMatrix_apply_le d z i j)

/-- Operator norm bound `‖K_d(z) ξ‖ ≤ c_d ‖z‖^{2 - d} ‖ξ‖` in dimension `d ≥ 2`. -/
theorem norm_landauKernel_toEuclideanLin_le {d : ℕ} (hd : 2 ≤ d)
    (z ξ : EuclideanSpace ℝ (Fin d)) :
    ‖(landauKernel d z).toEuclideanLin ξ‖ ≤ landauConst d * ‖z‖ ^ (2 - (d : ℝ)) * ‖ξ‖ := by
  have hc : 0 ≤ landauConst d * ‖z‖ ^ (2 - (d : ℝ)) :=
    mul_nonneg (landauConst_nonneg hd) (Real.rpow_nonneg (norm_nonneg z) _)
  rw [landauKernel_def, map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (norm_tangentProjMatrix_toEuclideanLin_le d z ξ) hc

/-- Trace formula `Tr(K_d(z)) = (d ω_d)⁻¹ ‖z‖^{2 - d}` for `d ≥ 3` and `z ≠ 0`. -/
theorem trace_landauKernel_eq {d : ℕ} (hd : 3 ≤ d) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    (landauKernel d z).trace =
      ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * ‖z‖ ^ (2 - (d : ℝ)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hω : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (TauCeti.volume_real_unitBall_pos d).ne'
  rw [landauKernel_def, Matrix.trace_smul, smul_eq_mul, trace_tangentProjMatrix hz,
    landauConst_def]
  field_simp [hd1, hd0, hω]

/-- Trace relation `Tr(K_d(z)) = (d - 2) G_d(z)` linking the Landau kernel to
`TauCeti.newtonianKernel` for `d ≥ 3` and `z ≠ 0`. -/
theorem trace_landauKernel {d : ℕ} (hd : 3 ≤ d) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    (landauKernel d z).trace = ((d : ℝ) - 2) * TauCeti.newtonianKernel d z := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hω : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (TauCeti.volume_real_unitBall_pos d).ne'
  rw [trace_landauKernel_eq hd hz, TauCeti.newtonianKernel_def]
  field_simp [hd2, hd0, hω]

/-- `landauKernel d` is Borel measurable from `EuclideanSpace ℝ (Fin d)` to
`Matrix (Fin d) (Fin d) ℝ`. -/
theorem measurable_landauKernel (d : ℕ) : Measurable (landauKernel d) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ landauKernel d z i j) =
      fun z ↦ (landauConst d * ‖z‖ ^ (2 - (d : ℝ))) *
        ((if i = j then 1 else 0) - EuclideanSpace.proj i z * EuclideanSpace.proj j z / ‖z‖ ^ 2) :=
    funext fun z ↦ by simp [landauKernel_apply, tangentProjMatrix_apply]
  rw [hfn]
  fun_prop

end LandauKernel

/-! ### 4. Landau–Coulomb Diffusion Matrix -/

section LandauMatrix

/-- The `d`-dimensional Landau–Coulomb diffusion matrix `A[u](x)` associated with a scalar
density `u : EuclideanSpace ℝ (Fin d) → ℝ`, defined entrywise by
`A_{ij}[u](x) = ∫ y, u(y) K_{d,ij}(x - y)`. -/
def landauMatrix (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ y, u y * landauKernel d (x - y) i j

/-- Defining formula for `landauMatrix d u x`. -/
theorem landauMatrix_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    landauMatrix d u x = Matrix.of fun i j ↦ ∫ y, u y * landauKernel d (x - y) i j := rfl

@[simp, grind =]
theorem landauMatrix_apply (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    landauMatrix d u x i j = ∫ y, u y * landauKernel d (x - y) i j := rfl

@[simp]
theorem landauMatrix_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    landauMatrix d (fun _ ↦ 0) x = 0 := by
  ext i j
  simp

@[simp]
theorem landauMatrix_const_mul (d : ℕ) (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    landauMatrix d (fun y ↦ c * u y) x = c • landauMatrix d u x := by
  ext i j
  simp only [landauMatrix_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Additivity of `landauMatrix` for densities with integrable kernel products at `x`. -/
theorem landauMatrix_add {d : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (h₁ : ∀ i j, Integrable (fun y ↦ u₁ y * landauKernel d (x - y) i j))
    (h₂ : ∀ i j, Integrable (fun y ↦ u₂ y * landauKernel d (x - y) i j)) :
    landauMatrix d (fun y ↦ u₁ y + u₂ y) x = landauMatrix d u₁ x + landauMatrix d u₂ x := by
  ext i j
  simp only [landauMatrix_apply, Matrix.add_apply, add_mul]
  exact integral_add (h₁ i j) (h₂ i j)

/-- Symmetry of `landauMatrix d u x` for arbitrary `u` and `x`. -/
theorem landauMatrix_isSymm (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (landauMatrix d u x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [landauMatrix_apply]
    congr 1
    ext y
    rw [(landauKernel_isSymm d (x - y)).apply i j]

/-- Bilinear form identity `⟪ξ, A[u](x) η⟫ = ∫ y, u(y) ⟪ξ, K_d(x - y) η⟫` whenever every entry
`y ↦ u(y) K_{d,ij}(x - y)` is integrable. -/
theorem inner_landauMatrix_toEuclideanLin_apply {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hint : ∀ i j, Integrable (fun y ↦ u y * landauKernel d (x - y) i j))
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    inner ℝ ξ ((landauMatrix d u x).toEuclideanLin η) =
      ∫ y, u y * inner ℝ ξ ((landauKernel d (x - y)).toEuclideanLin η) := by
  have hinner (M : Matrix (Fin d) (Fin d) ℝ) :
      inner ℝ ξ (M.toEuclideanLin η) = ∑ i : Fin d, ∑ j : Fin d, M i j * (η j * ξ i) := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hinner]
  simp only [landauMatrix_apply, ← integral_mul_const]
  simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ (hint _ j).mul_const _]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).mul_const _]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [hinner (landauKernel d (x - y)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic form identity `⟪ξ, A[u](x) ξ⟫ = ∫ y, u(y) ⟪ξ, K_d(x - y) ξ⟫` whenever every entry
`y ↦ u(y) K_{d,ij}(x - y)` is integrable. -/
theorem inner_landauMatrix_toEuclideanLin {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hint : ∀ i j, Integrable (fun y ↦ u y * landauKernel d (x - y) i j))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ ξ ((landauMatrix d u x).toEuclideanLin ξ) =
      ∫ y, u y * inner ℝ ξ ((landauKernel d (x - y)).toEuclideanLin ξ) :=
  inner_landauMatrix_toEuclideanLin_apply hint ξ ξ

/-- Nonnegativity of the quadratic form `⟪ξ, A[u](x) ξ⟫ ≥ 0` when `u ≥ 0` almost everywhere and
the entries are integrable (`d ≥ 2`). -/
theorem inner_landauMatrix_toEuclideanLin_nonneg_ae {d : ℕ} (hd : 2 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ᵐ y ∂volume, 0 ≤ u y)
    (hint : ∀ i j, Integrable (fun y ↦ u y * landauKernel d (x - y) i j))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ inner ℝ ξ ((landauMatrix d u x).toEuclideanLin ξ) := by
  rw [inner_landauMatrix_toEuclideanLin hint]
  exact integral_nonneg_of_ae (hu.mono fun y hy ↦ mul_nonneg hy (inner_landauKernel_nonneg hd _ _))

/-- Nonnegativity of the quadratic form `⟪ξ, A[u](x) ξ⟫ ≥ 0` when `0 ≤ u` everywhere and the
entries are integrable (`d ≥ 2`). -/
theorem inner_landauMatrix_toEuclideanLin_nonneg {d : ℕ} (hd : 2 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ y, 0 ≤ u y)
    (hint : ∀ i j, Integrable (fun y ↦ u y * landauKernel d (x - y) i j))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ inner ℝ ξ ((landauMatrix d u x).toEuclideanLin ξ) :=
  inner_landauMatrix_toEuclideanLin_nonneg_ae hd (ae_of_all _ hu) hint ξ

/-- In dimension `d ≥ 2`, `landauMatrix d u x` is positive semidefinite whenever `0 ≤ᵐ u` and all
entry integrals are integrable. -/
theorem landauMatrix_posSemidef {d : ℕ} (hd : 2 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ᵐ y ∂volume, 0 ≤ u y)
    (hint : ∀ i j, Integrable (fun y ↦ u y * landauKernel d (x - y) i j)) :
    (landauMatrix d u x).PosSemidef :=
  posSemidef_of_isSymm_of_inner_nonneg (landauMatrix_isSymm d u x)
    (inner_landauMatrix_toEuclideanLin_nonneg_ae hd hu hint)

/-- Trace identity `Tr(A[u](x)) = (d - 2) ∫ y, u(y) G_d(x - y)` for `d ≥ 3` and integrable
entries. -/
theorem trace_landauMatrix {d : ℕ} (hd : 3 ≤ d) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hint : ∀ i j, Integrable (fun y ↦ u y * landauKernel d (x - y) i j)) :
    (landauMatrix d u x).trace =
      ((d : ℝ) - 2) * ∫ y, u y * TauCeti.newtonianKernel d (x - y) := by
  have htr (z : EuclideanSpace ℝ (Fin d)) :
      (landauKernel d z).trace = ((d : ℝ) - 2) * TauCeti.newtonianKernel d z := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [landauKernel_zero hd, TauCeti.newtonianKernel_zero]
    · exact trace_landauKernel hd hz
  simp only [Matrix.trace, Matrix.diag_apply, landauMatrix_apply]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i i, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, show ∑ i : Fin d, landauKernel d (x - y) i i =
    (landauKernel d (x - y)).trace from rfl, htr (x - y)]
  ring

private lemma integrableOn_mul_landauKernel_compl_closedBall {d : ℕ} (hd : 2 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu1 : Integrable u)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    IntegrableOn (fun y ↦ u y * landauKernel d (x - y) i j) (closedBall x 1)ᶜ volume := by
  have hk_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ landauKernel d (x - y) i j) :=
    ((measurable_landauKernel d).comp (measurable_const.sub measurable_id)).eval_matrix
  have hprod_meas : AEStronglyMeasurable
      (fun y ↦ u y * landauKernel d (x - y) i j) (volume.restrict (closedBall x 1)ᶜ) :=
    (hu1.aestronglyMeasurable.mul hk_meas.aestronglyMeasurable).restrict
  have hexp_le : 2 - (d : ℝ) ≤ 0 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine (hu1.norm.const_mul (landauConst d)).integrableOn.mono' hprod_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with y hy
  have hgt : 1 < ‖x - y‖ := by
    simpa [mem_compl_iff, mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
  have hrpow : ‖x - y‖ ^ (2 - (d : ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hgt.le hexp_le
  rw [Real.norm_eq_abs, abs_mul]
  calc |u y| * |landauKernel d (x - y) i j|
      ≤ |u y| * (landauConst d * ‖x - y‖ ^ (2 - (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (abs_landauKernel_apply_le hd (x - y) i j) (abs_nonneg _)
    _ ≤ |u y| * (landauConst d * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow (landauConst_nonneg hd))
          (abs_nonneg _)
    _ = landauConst d * ‖u y‖ := by rw [mul_one, mul_comm, Real.norm_eq_abs]

/-- Entrywise integrability of `y ↦ u y * landauKernel d (x - y) i j` for `u ∈ L¹(ℝ^d) ∩ L^p(ℝ^d)`
with `p > d / 2` in dimension `d ≥ 3`. -/
theorem integrable_mul_landauKernel_of_memLp {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : (d : ℝ) / 2 < p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu1 : Integrable u)
    (hup : MemLp u (ENNReal.ofReal p) volume)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Integrable (fun y ↦ u y * landauKernel d (x - y) i j) volume := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hk_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ landauKernel d (x - y) i j) :=
    ((measurable_landauKernel d).comp (measurable_const.sub measurable_id)).eval_matrix
  have hprod_meas : AEStronglyMeasurable (fun y ↦ u y * landauKernel d (x - y) i j) volume :=
    hu1.aestronglyMeasurable.mul hk_meas.aestronglyMeasurable
  have h_in : IntegrableOn (fun y ↦ u y * landauKernel d (x - y) i j) (closedBall x 1) volume := by
    refine ⟨hprod_meas.restrict, ?_⟩
    set q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by
      dsimp [q]
      field_simp [hp0.ne', hpm1.ne']
      ring⟩
    have hq_exp : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (2 - (d : ℝ)) * q := by
      rw [finrank_euclideanSpace_fin, neg_lt]
      dsimp [q]
      have hmul : (d - 2) * p < (d : ℝ) * (p - 1) := by linarith
      calc -((2 - (d : ℝ)) * (p / (p - 1))) = (d - 2) * p / (p - 1) := by ring
        _ < (d : ℝ) * (p - 1) / (p - 1) := div_lt_div_of_pos_right hmul hpm1
        _ = d := mul_div_cancel_right₀ _ hpm1.ne'
    have hker_int : (∫⁻ y in closedBall x 1, (‖x - y‖ₑ ^ (2 - (d : ℝ))) ^ q) ^ (1 / q) < ⊤ := by
      have hcongr : (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖x - y‖ₑ ^ (2 - (d : ℝ))) ^ q) =
          fun y ↦ ‖x - y‖ₑ ^ ((2 - (d : ℝ)) * q) := by
        ext y
        rw [← ENNReal.rpow_mul]
      rw [hcongr, TauCeti.setLIntegral_closedBall_enorm_sub_rpow hq_exp zero_le_one x]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    have hu_int : (∫⁻ y in closedBall x 1, ‖u y‖ₑ ^ p) ^ (1 / p) < ⊤ := by
      have hle : (∫⁻ y in closedBall x 1, ‖u y‖ₑ ^ p) ^ (1 / p) ≤
          eLpNorm u (ENNReal.ofReal p) volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top hu1.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
        exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
      exact lt_of_le_of_lt hle hup.eLpNorm_lt_top
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (closedBall x 1)) hpq.symm
      (by fun_prop : AEMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ₑ ^ (2 - (d : ℝ))) _)
      hu1.aestronglyMeasurable.eNorm.restrict
    have hbd : ∫⁻ y in closedBall x 1, ‖u y * landauKernel d (x - y) i j‖ₑ ≤
        ENNReal.ofReal (landauConst d) *
          ∫⁻ y in closedBall x 1, ‖x - y‖ₑ ^ (2 - (d : ℝ)) * ‖u y‖ₑ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      calc ‖u y * landauKernel d (x - y) i j‖ₑ
          = ‖landauKernel d (x - y) i j‖ₑ * ‖u y‖ₑ := by rw [eNorm_mul, mul_comm]
        _ ≤ (ENNReal.ofReal (landauConst d) * ‖x - y‖ₑ ^ (2 - (d : ℝ))) * ‖u y‖ₑ := by
            refine mul_le_mul_of_nonneg_right ?_ (zero_le : 0 ≤ ‖u y‖ₑ)
            rcases eq_or_ne (x - y) 0 with h0 | hne
            · rw [h0, landauKernel_zero hd, Matrix.zero_apply, eNorm_zero]
              exact zero_le
            · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
              rw [← ofReal_norm (x - y), ENNReal.ofReal_rpow_of_pos hpos,
                ← ENNReal.ofReal_mul (landauConst_nonneg (by omega)), Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal (abs_landauKernel_apply_le (by omega) (x - y) i j)
        _ = ENNReal.ofReal (landauConst d) * (‖x - y‖ₑ ^ (2 - (d : ℝ)) * ‖u y‖ₑ) := by ring
    exact lt_of_le_of_lt hbd (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt hholder (ENNReal.mul_lt_top hker_int hu_int)))
  have h_out := integrableOn_mul_landauKernel_compl_closedBall (by omega : 2 ≤ d) hu1 x i j
  rw [← integrableOn_univ, ← union_compl_self (closedBall x 1)]
  exact h_in.union h_out

/-- Entrywise integrability of `y ↦ u y * landauKernel d (x - y) i j` for bounded integrable
densities `u ∈ L¹(ℝ^d) ∩ L^∞(ℝ^d)` in dimension `d ≥ 2`. -/
theorem integrable_mul_landauKernel_of_bounded {d : ℕ} (hd : 2 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Integrable u) {M_inf : ℝ}
    (hM : ∀ y, |u y| ≤ M_inf) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Integrable (fun y ↦ u y * landauKernel d (x - y) i j) volume := by
  have hk_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ landauKernel d (x - y) i j) :=
    ((measurable_landauKernel d).comp (measurable_const.sub measurable_id)).eval_matrix
  have hprod_meas : AEStronglyMeasurable (fun y ↦ u y * landauKernel d (x - y) i j) volume :=
    hu.aestronglyMeasurable.mul hk_meas.aestronglyMeasurable
  have h_in : IntegrableOn (fun y ↦ u y * landauKernel d (x - y) i j) (closedBall x 1) volume := by
    have hrpow : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ (2 - (d : ℝ)))
        (ball x 2) volume := by
      refine TauCeti.integrableOn_norm_sub_rpow_ball ?_ x
      rw [finrank_euclideanSpace_fin]
      linarith
    have hdom : IntegrableOn (fun y ↦ (M_inf * landauConst d) * ‖x - y‖ ^ (2 - (d : ℝ)))
        (closedBall x 1) volume :=
      (hrpow.mono_set (closedBall_subset_ball one_lt_two)).const_mul _
    refine hdom.mono' hprod_meas.restrict (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |u y| * |landauKernel d (x - y) i j|
        ≤ M_inf * (landauConst d * ‖x - y‖ ^ (2 - (d : ℝ))) :=
          mul_le_mul (hM y) (abs_landauKernel_apply_le hd (x - y) i j) (abs_nonneg _)
            ((abs_nonneg (u 0)).trans (hM 0))
      _ = (M_inf * landauConst d) * ‖x - y‖ ^ (2 - (d : ℝ)) := by ring
  have h_out := integrableOn_mul_landauKernel_compl_closedBall hd hu x i j
  rw [← integrableOn_univ, ← union_compl_self (closedBall x 1)]
  exact h_in.union h_out

/-- Dilation covariance of `landauMatrix` under `y ↦ u (r • y)` (`r > 0`). -/
theorem landauMatrix_comp_smul {d : ℕ} {r : ℝ} (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    landauMatrix d (fun y ↦ u (r • y)) x = (r ^ (-2 : ℝ)) • landauMatrix d u (r • x) := by
  ext i j
  simp only [landauMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hker (y : EuclideanSpace ℝ (Fin d)) :
      landauKernel d (x - y) i j =
        r⁻¹ ^ (2 - (d : ℝ)) * landauKernel d (r • x - r • y) i j := by
    have hsub : x - y = r⁻¹ • (r • x - r • y) := by
      rw [smul_sub, inv_smul_smul₀ hr.ne', inv_smul_smul₀ hr.ne']
    rw [hsub, landauKernel_smul (inv_pos.mpr hr), Matrix.smul_apply, smul_eq_mul]
  simp_rw [hker, mul_left_comm (u _), integral_const_mul]
  have hhaar := Measure.integral_comp_smul_of_nonneg volume
    (fun z : EuclideanSpace ℝ (Fin d) ↦ u z * landauKernel d (r • x - z) i j) r (hR := hr.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hhaar
  rw [hhaar, ← mul_assoc]
  congr 1
  rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_natCast, ← Real.rpow_neg hr.le,
    ← Real.rpow_add hr]
  congr 1
  ring

end LandauMatrix

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness for `landauMatrix` in dimension `d ≥ 3`**: the unit-ball indicator
`u = 1_{B_1(0)}` belongs to `L¹(ℝ^d) ∩ L^∞(ℝ^d)`, has integrable `landauMatrix` entries
everywhere, produces a symmetric positive semidefinite matrix at every `x`, and is strictly
positive definite in direction `e₀` at `x₀ = 2 e₀`. -/
theorem landauMatrix_indicator_unitBall_witness {d : ℕ} (hd : 3 ≤ d) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℝ))
    let i₀ : Fin d := ⟨0, by omega⟩
    let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 2
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
    MemLp u 1 volume ∧ MemLp u ⊤ volume ∧
      (∀ x i j, Integrable (fun y ↦ u y * landauKernel d (x - y) i j)) ∧
      (∀ x, (landauMatrix d u x).IsSymm ∧ (landauMatrix d u x).PosSemidef) ∧
      0 < inner ℝ e₀ ((landauMatrix d u x₀).toEuclideanLin e₀) := by
  intro u i₀ x₀ e₀
  have hmem (q : ℝ≥0∞) : MemLp u q volume := memLp_indicator_const q
    measurableSet_ball.nullMeasurableSet (1 : ℝ) (Or.inr measure_ball_lt_top.ne)
  have hM (y : EuclideanSpace ℝ (Fin d)) : |u y| ≤ 1 := by
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 <;> simp [u, hy]
  have hu_nn : ∀ y, 0 ≤ u y := fun y ↦ by
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 <;> simp [u, hy]
  have hint : ∀ x i j, Integrable (fun y ↦ u y * landauKernel d (x - y) i j) := fun x i j ↦
    integrable_mul_landauKernel_of_bounded (by omega)
      (memLp_one_iff_integrable.mp (hmem 1)) hM x i j
  refine ⟨hmem 1, hmem ⊤, hint, fun x ↦ ⟨landauMatrix_isSymm d u x,
    landauMatrix_posSemidef (by omega) (ae_of_all _ hu_nn) (hint x)⟩, ?_⟩
  rw [inner_landauMatrix_toEuclideanLin (hint x₀)]
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ u y * inner ℝ e₀ ((landauKernel d (x₀ - y)).toEuclideanLin e₀)
  have hg_nn : 0 ≤ g := fun y ↦
    mul_nonneg (hu_nn y) (inner_landauKernel_nonneg (by omega) (x₀ - y) e₀)
  have hg_int : Integrable g volume := by
    have hinner : g = fun y ↦ ∑ i : Fin d, ∑ j : Fin d,
        (u y * landauKernel d (x₀ - y) i j) * (e₀ j * e₀ i) := funext fun y ↦ by
      dsimp only [g]
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hinner]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint x₀ i j).mul_const _
  let i₁ : Fin d := ⟨1, by omega⟩
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  let y₁ : EuclideanSpace ℝ (Fin d) := ((1 / 2 : ℝ)) • e₁
  have hy₁_norm : ‖y₁‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), PiLp.norm_single]
    norm_num
  have hsub_ball : ball y₁ (1 / 4) ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := fun y hy ↦ by
    rw [mem_ball, dist_zero_right]
    have hdist : ‖y - y₁‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hy
    calc ‖y‖ = ‖(y - y₁) + y₁‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - y₁‖ + ‖y₁‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 2 := by linarith [hy₁_norm]
      _ < 1 := by norm_num
  have hg_pos : ∀ y ∈ ball y₁ (1 / 4), 0 < g y := fun y hy ↦ by
    have hyB : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := hsub_ball hy
    have hy_norm : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hyB
    have hdist : ‖y - y₁‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hy
    have hi01 : i₁ ≠ i₀ := by simp [i₁, i₀, Fin.ext_iff]
    have hx₀_i₁ : x₀ i₁ = 0 := by simp [x₀, hi01]
    have hy₁_i₁ : y₁ i₁ = 1 / 2 := by simp [y₁, e₁]
    have hy_coord : |y i₁ - 1 / 2| < 1 / 4 := by
      rw [← hy₁_i₁, ← PiLp.sub_apply]
      exact (PiLp.norm_apply_le (y - y₁) i₁).trans_lt hdist
    have hy_i₁ : 1 / 4 < y i₁ := by linarith [(abs_lt.mp hy_coord).1]
    have hx₀_norm : ‖x₀‖ = 2 := by rw [PiLp.norm_single]; norm_num
    have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_single]; norm_num
    have hdiff_pos : 0 < ‖x₀ - y‖ := by
      have htri : ‖x₀‖ - ‖y‖ ≤ ‖x₀ - y‖ := norm_sub_norm_le x₀ y
      linarith
    have hdiff_sq : 0 < ‖x₀ - y‖ ^ 2 := sq_pos_of_pos hdiff_pos
    have hquad_pos : 0 < ‖e₀‖ ^ 2 - (inner ℝ (x₀ - y) e₀) ^ 2 / ‖x₀ - y‖ ^ 2 := by
      rw [sub_pos, div_lt_iff₀ hdiff_sq, he₀_norm, one_pow, one_mul]
      have hcoord_sum : (inner ℝ (x₀ - y) e₀) ^ 2 + (y i₁) ^ 2 ≤ ‖x₀ - y‖ ^ 2 := by
        rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul,
          EuclideanSpace.norm_sq_eq]
        have hsum_ge : ‖(x₀ - y) i₀‖ ^ 2 + ‖(x₀ - y) i₁‖ ^ 2 ≤
            ∑ i : Fin d, ‖(x₀ - y) i‖ ^ 2 := by
          have hpair := Finset.add_le_sum (s := Finset.univ)
            (f := fun i : Fin d ↦ ‖(x₀ - y) i‖ ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀) (Finset.mem_univ i₁) hi01.symm
          exact hpair
        have h0 : ‖(x₀ - y) i₀‖ ^ 2 = ((x₀ - y) i₀) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        have h1 : ‖(x₀ - y) i₁‖ ^ 2 = (y i₁) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hx₀_i₁, zero_sub, neg_sq]
        linarith
      nlinarith [sq_pos_of_pos (by linarith : 0 < y i₁)]
    dsimp only [g, u]
    rw [Set.indicator_of_mem hyB, one_mul, inner_landauKernel_toEuclideanLin]
    exact mul_pos (mul_pos (landauConst_pos (by omega)) (Real.rpow_pos_of_pos hdiff_pos _))
      hquad_pos
  exact (integral_pos_iff_support_of_nonneg hg_nn hg_int).mpr
    ((measure_ball_pos volume y₁ (by norm_num)).trans_le
      (measure_mono fun y hy ↦ (hg_pos y hy).ne'))

/-- Saturation / null-direction witness: `⟪z, K_d(z) z⟫ = 0` for every `z : ℝ^d`. -/
theorem inner_landauKernel_self_eq_zero (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    inner ℝ z ((landauKernel d z).toEuclideanLin z) = 0 := by
  rw [landauKernel_def, map_smul, LinearMap.smul_apply, real_inner_smul_right,
    tangentProjMatrix_toEuclideanLin_self, inner_zero_right, mul_zero]

/-- Dimension-bound sharpness witness for `landauKernel_zero`: in dimension `d = 2`,
`2 - d = 0`, so `landauKernel 2 0 ≠ 0`. -/
theorem landauKernel_two_zero_ne_zero : landauKernel 2 0 ≠ 0 := by
  intro hzero
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hzero
  simp only [landauKernel_apply, norm_zero, Nat.cast_ofNat, sub_self, Real.rpow_zero, mul_one,
    tangentProjMatrix_zero, Matrix.one_apply_eq, Matrix.zero_apply] at h
  exact (landauConst_pos (by omega : 2 ≤ 2)).ne' h

end Witnesses

end PDE
