/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.BlenderHorseshoe

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Three-Dimensional Center-Unstable Hénon-Like Blender-Horseshoes

Explicit three-dimensional center-unstable Hénon-like endomorphism family
$$G_{\xi,\mu,\kappa_1,\kappa_2}(x, y, z)
  = (y,\; \mu + y^2 + \kappa_1 z^2 + \kappa_2 y z,\; \xi z + y)$$
and a uniform verification of the strict $C^1$-open cu-blender-horseshoe criterion
`Dynamics.IsStrictCuBlenderMap` following Díaz and Pérez (*Discrete Contin. Dyn. Syst.* 39 (2019),
Theorem 1) and Bonatti and Díaz (*Trans. Amer. Math. Soc.* 364 (2012), §3.2).

For every parameter tuple $(\xi, \mu, \kappa_1, \kappa_2)$ in the explicit open region
$(1.18, 1.19) \times (-10, -9) \times (-10^{-5}, 10^{-5})^2$, the map `centerUnstableHenon`
satisfies `Dynamics.IsStrictCuBlenderMap` on the explicit reference box `henonCuBlenderBox`,
yielding a $C^1$-open neighborhood of maps with symbolic dynamics, two fixed points, and the
blending intersection property (and topological conjugacy to the two-sided Bernoulli 2-shift
under injectivity on the box). All results are proved under standard Lean axioms.

## Main definitions

* `Dynamics.centerUnstableHenon`: three-dimensional center-unstable Hénon-like family
  $(x, y, z) \mapsto (y, \mu + y^2 + \kappa_1 z^2 + \kappa_2 y z, \xi z + y)$.
* `Dynamics.henonCuBlenderBox`: explicit cu-blender reference box with public coordinate API.

## Main results

* `Dynamics.contDiff_centerUnstableHenon`, `Dynamics.fderiv_centerUnstableHenon`,
  `Dynamics.clmEntry_fderiv_centerUnstableHenon`: smoothness and explicit $3 \times 3$ Jacobian.
* `Dynamics.centerUnstableHenon_model_eq`: specialization at $(\xi, \mu, \kappa_1, \kappa_2) =
  (237/200, -19/2, 0, 0)$ equals `Dynamics.modelCuBlenderMap`.
* `Dynamics.isStrictCuBlenderMap_centerUnstableHenon` and
  `Dynamics.exists_eps_isStrictCuBlenderMap_centerUnstableHenon`: uniform strict cu-blender
  criterion on $(118/100, 119/100) \times (-10, -9) \times (-\varepsilon, \varepsilon)^2$.
* `Dynamics.exists_c1_blender_near_centerUnstableHenon`: $C^1$-robustness with symbolic
  semiconjugacy, two fixed points, blending intersection property, and shift conjugacy.
* `Dynamics.not_isStrictCuBlenderMap_centerUnstableHenon_of_xi_le_one` and
  `Dynamics.not_isStrictCuBlenderMap_centerUnstableHenon_of_mu_nonneg`: sharpness bounds showing
  that $\xi > 1$ and $\mu < 0$ (at $\kappa_1 = \kappa_2 = 0$) are necessary for every reference box.

## References

* C. Bonatti and L. J. Díaz, *Trans. Amer. Math. Soc.* 364 (2012), §3.2.
* L. J. Díaz and S. A. Pérez, *Discrete Contin. Dyn. Syst.* 39 (2019), Theorem 1.
-/

public section

open Set
open scoped ContDiff

namespace Dynamics

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Center-unstable Hénon-like endomorphism family and derivatives -/

/-- Three-dimensional center-unstable Hénon-like endomorphism
`(x, y, z) ↦ (y, μ + y² + κ₁ z² + κ₂ y z, ξ z + y)` on `ℝ³`. -/
noncomputable def centerUnstableHenon (ξ μ κ₁ κ₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p 1, μ + p 1 ^ 2 + κ₁ * p 2 ^ 2 + κ₂ * p 1 * p 2, ξ * p 2 + p 1]

/-- Definitional equation for `centerUnstableHenon`. -/
theorem centerUnstableHenon_def (ξ μ κ₁ κ₂ : ℝ) :
    centerUnstableHenon ξ μ κ₁ κ₂ = fun p : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![p 1, μ + p 1 ^ 2 + κ₁ * p 2 ^ 2 + κ₂ * p 1 * p 2, ξ * p 2 + p 1] := by
  rfl

/-- First coordinate (`x`) of `centerUnstableHenon`. -/
@[simp]
theorem centerUnstableHenon_apply_zero (ξ μ κ₁ κ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    centerUnstableHenon ξ μ κ₁ κ₂ p 0 = p 1 := by
  rfl

/-- Second coordinate (`y`) of `centerUnstableHenon`. -/
@[simp]
theorem centerUnstableHenon_apply_one (ξ μ κ₁ κ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    centerUnstableHenon ξ μ κ₁ κ₂ p 1 = μ + p 1 ^ 2 + κ₁ * p 2 ^ 2 + κ₂ * p 1 * p 2 := by
  rfl

/-- Third coordinate (`z`) of `centerUnstableHenon`. -/
@[simp]
theorem centerUnstableHenon_apply_two (ξ μ κ₁ κ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    centerUnstableHenon ξ μ κ₁ κ₂ p 2 = ξ * p 2 + p 1 := by
  rfl

private lemma centerUnstableHenon_eq_sum (ξ μ κ₁ κ₂ : ℝ) (p : E3) :
    centerUnstableHenon ξ μ κ₁ κ₂ p =
      p 1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (μ + p 1 ^ 2 + κ₁ * p 2 ^ 2 + κ₂ * p 1 * p 2) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (ξ * p 2 + p 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [centerUnstableHenon, EuclideanSpace.single]

/-- `centerUnstableHenon ξ μ κ₁ κ₂` is `C^∞`-smooth on `ℝ³`. -/
theorem contDiff_centerUnstableHenon (ξ μ κ₁ κ₂ : ℝ) :
    ContDiff ℝ ∞ (centerUnstableHenon ξ μ κ₁ κ₂) := by
  have heq : centerUnstableHenon ξ μ κ₁ κ₂ = fun p : E3 ↦
      p 1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (μ + p 1 ^ 2 + κ₁ * p 2 ^ 2 + κ₂ * p 1 * p 2) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (ξ * p 2 + p 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    funext (centerUnstableHenon_eq_sum ξ μ κ₁ κ₂)
  rw [heq]
  have hp1 : ContDiff ℝ ∞ (fun p : E3 ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have hp2 : ContDiff ℝ ∞ (fun p : E3 ↦ p 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun p : E3 ↦ μ + p 1 ^ 2 + κ₁ * p 2 ^ 2 + κ₂ * p 1 * p 2) :=
    ((contDiff_const.add (hp1.pow 2)).add (contDiff_const.mul (hp2.pow 2))).add
      ((contDiff_const.mul hp1).mul hp2)
  exact ((hp1.smul contDiff_const).add (h1.smul contDiff_const)).add
    (((contDiff_const.mul hp2).add hp1).smul contDiff_const)

/-- Explicit Fréchet derivative of `centerUnstableHenon ξ μ κ₁ κ₂` at `p`. -/
theorem fderiv_centerUnstableHenon (ξ μ κ₁ κ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (centerUnstableHenon ξ μ κ₁ κ₂) p =
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      ((2 * p 1 + κ₂ * p 2) •
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (2 * κ₁ * p 2 + κ₂ * p 1) •
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        ξ • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  have heq : centerUnstableHenon ξ μ κ₁ κ₂ = fun q : E3 ↦
      q 1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (μ + q 1 ^ 2 + κ₁ * q 2 ^ 2 + κ₂ * q 1 * q 2) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (ξ * q 2 + q 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    funext (centerUnstableHenon_eq_sum ξ μ κ₁ κ₂)
  rw [heq]
  have hp1 : HasFDerivAt (fun q : E3 ↦ q 1)
      (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have hp2 : HasFDerivAt (fun q : E3 ↦ q 2)
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have hy2 : HasFDerivAt (fun q : E3 ↦ q 1 ^ 2)
      ((2 * p 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)) p := by
    convert hp1.mul hp1 using 1
    · funext q; simp only [Pi.mul_apply, sq]
    · ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
  have hz2 : HasFDerivAt (fun q : E3 ↦ κ₁ * q 2 ^ 2)
      ((2 * κ₁ * p 2) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)) p := by
    convert (hp2.mul hp2).const_mul κ₁ using 1
    · funext q; simp only [Pi.mul_apply, sq]
    · ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
  have hyz : HasFDerivAt (fun q : E3 ↦ κ₂ * q 1 * q 2)
      ((κ₂ * p 2) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) +
        (κ₂ * p 1) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)) p := by
    convert (hp1.const_mul κ₂).mul hp2 using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hmid : HasFDerivAt (fun q : E3 ↦ μ + q 1 ^ 2 + κ₁ * q 2 ^ 2 + κ₂ * q 1 * q 2)
      ((2 * p 1 + κ₂ * p 2) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) +
        (2 * κ₁ * p 2 + κ₂ * p 1) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)) p := by
    convert (((hy2.const_add μ).add hz2).add hyz) using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hlast : HasFDerivAt (fun q : E3 ↦ ξ * q 2 + q 1)
      ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) +
        ξ • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)) p := by
    convert (hp2.const_mul ξ).add hp1 using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  exact (((hp1.smul_const _).add (hmid.smul_const _)).add (hlast.smul_const _)).fderiv

/-- Explicit `3 × 3` Jacobian matrix entries of `centerUnstableHenon ξ μ κ₁ κ₂` at `p`. -/
theorem clmEntry_fderiv_centerUnstableHenon (ξ μ κ₁ κ₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    clmEntry (fderiv ℝ (centerUnstableHenon ξ μ κ₁ κ₂) p) i j =
      ![![0, 1, 0],
        ![0, 2 * p 1 + κ₂ * p 2, 2 * κ₁ * p 2 + κ₂ * p 1],
        ![0, 1, ξ]] i j := by
  rw [clmEntry_eq, fderiv_centerUnstableHenon]
  fin_cases i <;> fin_cases j <;>
    simp [EuclideanSpace.single, EuclideanSpace.proj, PiLp.proj_apply]

/-- At `(ξ, μ, κ₁, κ₂) = (237 / 200, -19 / 2, 0, 0)`, `centerUnstableHenon` equals
`modelCuBlenderMap`. -/
theorem centerUnstableHenon_model_eq :
    centerUnstableHenon (237 / 200) (-(19 / 2)) 0 0 = modelCuBlenderMap := by
  funext p
  ext i
  rcases modelCuBlenderMap_apply p with ⟨h0, h1, h2⟩
  fin_cases i
  · simpa using h0.symm
  · simp [h1]
  · simpa using h2.symm

/-! ### 2. Explicit reference box for the center-unstable Hénon-like family -/

/-- Explicit cu-blender reference box for the three-dimensional center-unstable Hénon-like family,
with the same numerical dimensions as `modelCuBlenderBox` and public coordinate API. -/
noncomputable def henonCuBlenderBox : CuBlenderBox where
  xLo := -4
  xHi := 4
  yLo := -39 / 10
  yHi := 39 / 10
  zLo := -25
  zHi := 25
  y0Lo := -15 / 4
  y0Hi := -9 / 4
  y1Lo := 9 / 4
  y1Hi := 15 / 4
  yMid := 0
  zSupLo := -11 / 2
  zSupHi := 11 / 2
  zMid := 0
  αx := 7 / 20
  αz := 2 / 5
  β := 1 / 2
  cWeight := 1
  hx := by norm_num
  hy0Lo := by norm_num
  hy0 := by norm_num
  hy0Mid := by norm_num
  hyMid1 := by norm_num
  hy1 := by norm_num
  hy1Hi := by norm_num
  hzSupMidLo := by norm_num
  hzSupMidHi := by norm_num
  hαx := by norm_num
  hαz := by norm_num
  hβ := by norm_num
  hcWeight := by norm_num
  hzSpanLo := by norm_num
  hzSpanHi := by norm_num

/-- Lower `x`-bound of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_xLo : henonCuBlenderBox.xLo = -4 := by rfl

/-- Upper `x`-bound of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_xHi : henonCuBlenderBox.xHi = 4 := by rfl

/-- Lower `y`-bound of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_yLo : henonCuBlenderBox.yLo = -39 / 10 := by rfl

/-- Upper `y`-bound of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_yHi : henonCuBlenderBox.yHi = 39 / 10 := by rfl

/-- Lower `z`-bound of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_zLo : henonCuBlenderBox.zLo = -25 := by rfl

/-- Upper `z`-bound of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_zHi : henonCuBlenderBox.zHi = 25 := by rfl

/-- Lower `y`-bound of the negative slab of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_y0Lo : henonCuBlenderBox.y0Lo = -15 / 4 := by rfl

/-- Upper `y`-bound of the negative slab of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_y0Hi : henonCuBlenderBox.y0Hi = -9 / 4 := by rfl

/-- Lower `y`-bound of the positive slab of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_y1Lo : henonCuBlenderBox.y1Lo = 9 / 4 := by rfl

/-- Upper `y`-bound of the positive slab of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_y1Hi : henonCuBlenderBox.y1Hi = 15 / 4 := by rfl

/-- Middle `y`-coordinate of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_yMid : henonCuBlenderBox.yMid = 0 := by rfl

/-- Lower superposition `z`-bound of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_zSupLo : henonCuBlenderBox.zSupLo = -11 / 2 := by rfl

/-- Upper superposition `z`-bound of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_zSupHi : henonCuBlenderBox.zSupHi = 11 / 2 := by rfl

/-- Middle `z`-coordinate of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_zMid : henonCuBlenderBox.zMid = 0 := by rfl

/-- Stable cone slope `αx` of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_αx : henonCuBlenderBox.αx = 7 / 20 := by rfl

/-- Center-unstable cone slope `αz` of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_αz : henonCuBlenderBox.αz = 2 / 5 := by rfl

/-- Unstable/stable cone slope `β` of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_β : henonCuBlenderBox.β = 1 / 2 := by rfl

/-- Adapted unstable norm weight `cWeight` of `henonCuBlenderBox`. -/
@[simp] theorem henonCuBlenderBox_cWeight : henonCuBlenderBox.cWeight = 1 := by rfl

/-! ### 3. Uniform strict cu-blender criterion and `C¹`-robustness -/

private lemma abs_perturbation_lt {κ₁ κ₂ y z : ℝ}
    (hκ₁ : κ₁ ∈ Ioo (-(1 / 100000 : ℝ)) (1 / 100000))
    (hκ₂ : κ₂ ∈ Ioo (-(1 / 100000 : ℝ)) (1 / 100000))
    (hy : y ∈ Icc (-39 / 10 : ℝ) (39 / 10)) (hz : z ∈ Icc (-25 : ℝ) 25) :
    |κ₁ * z ^ 2 + κ₂ * y * z| < 1 / 100 := by
  have h1 : |κ₁| < 1 / 100000 := abs_lt.mpr hκ₁
  have h2 : |κ₂| < 1 / 100000 := abs_lt.mpr hκ₂
  have hy' : |y| ≤ 4 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hz' : |z| ≤ 25 := abs_le.mpr ⟨hz.1, hz.2⟩
  have hz2 : |z| ^ 2 ≤ 625 := by nlinarith [abs_nonneg z]
  calc |κ₁ * z ^ 2 + κ₂ * y * z|
      ≤ |κ₁ * z ^ 2| + |κ₂ * y * z| := abs_add_le _ _
    _ = |κ₁| * |z| ^ 2 + |κ₂| * |y| * |z| := by
        rw [abs_mul, abs_pow, abs_mul, abs_mul]
    _ ≤ (1 / 100000 : ℝ) * 625 + (1 / 100000 : ℝ) * 4 * 25 := by
        have ha : |κ₁| * |z| ^ 2 ≤ (1 / 100000 : ℝ) * 625 := by nlinarith [abs_nonneg κ₁]
        have hb : |κ₂| * |y| * |z| ≤ (1 / 100000 : ℝ) * 4 * 25 := by
          have hby : |κ₂| * |y| ≤ (1 / 100000 : ℝ) * 4 := by
            nlinarith [abs_nonneg κ₂, abs_nonneg y]
          nlinarith [abs_nonneg z, abs_nonneg κ₂, abs_nonneg y]
        linarith
    _ < 1 / 100 := by norm_num

private lemma abs_deriv_perturbation_lt {κ₁ κ₂ y z : ℝ}
    (hκ₁ : κ₁ ∈ Ioo (-(1 / 100000 : ℝ)) (1 / 100000))
    (hκ₂ : κ₂ ∈ Ioo (-(1 / 100000 : ℝ)) (1 / 100000))
    (hy : y ∈ Icc (-15 / 4 : ℝ) (15 / 4)) (hz : z ∈ Icc (-25 : ℝ) 25) :
    |κ₂ * z| < 1 / 20 ∧ |2 * κ₁ * z + κ₂ * y| < 1 / 20 := by
  have h1 : |κ₁| < 1 / 100000 := abs_lt.mpr hκ₁
  have h2 : |κ₂| < 1 / 100000 := abs_lt.mpr hκ₂
  have hy' : |y| ≤ 4 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hz' : |z| ≤ 25 := abs_le.mpr ⟨hz.1, hz.2⟩
  refine ⟨?_, ?_⟩
  · calc |κ₂ * z| = |κ₂| * |z| := abs_mul _ _
      _ ≤ (1 / 100000 : ℝ) * 25 := by nlinarith [abs_nonneg κ₂, abs_nonneg z]
      _ < 1 / 20 := by norm_num
  · calc |2 * κ₁ * z + κ₂ * y|
        ≤ |2 * κ₁ * z| + |κ₂ * y| := abs_add_le _ _
      _ = 2 * |κ₁| * |z| + |κ₂| * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
      _ ≤ 2 * (1 / 100000 : ℝ) * 25 + (1 / 100000 : ℝ) * 4 := by
          nlinarith [abs_nonneg κ₁, abs_nonneg κ₂, abs_nonneg y, abs_nonneg z]
      _ < 1 / 20 := by norm_num

private lemma abs_perturbation_lt_of_mem_box {κ₁ κ₂ : ℝ}
    (hκ₁ : κ₁ ∈ Ioo (-(1 / 100000 : ℝ)) (1 / 100000))
    (hκ₂ : κ₂ ∈ Ioo (-(1 / 100000 : ℝ)) (1 / 100000))
    {p : E3} (hp : p ∈ henonCuBlenderBox.box) :
    |κ₁ * p 2 ^ 2 + κ₂ * p 1 * p 2| < 1 / 100 := by
  rw [CuBlenderBox.mem_box, henonCuBlenderBox_yLo, henonCuBlenderBox_yHi,
    henonCuBlenderBox_zLo, henonCuBlenderBox_zHi] at hp
  exact abs_perturbation_lt hκ₁ hκ₂ hp.2.1 hp.2.2

/-- Uniform strict cu-blender criterion for the three-dimensional center-unstable Hénon-like
family on `(118 / 100, 119 / 100) × (-10, -9) × (-1 / 100000, 1 / 100000)²`. -/
theorem isStrictCuBlenderMap_centerUnstableHenon {ξ μ κ₁ κ₂ : ℝ}
    (hξ : ξ ∈ Ioo (118 / 100 : ℝ) (119 / 100))
    (hμ : μ ∈ Ioo (-10 : ℝ) (-9))
    (hκ₁ : κ₁ ∈ Ioo (-(1 / 100000 : ℝ)) (1 / 100000))
    (hκ₂ : κ₂ ∈ Ioo (-(1 / 100000 : ℝ)) (1 / 100000)) :
    IsStrictCuBlenderMap henonCuBlenderBox (centerUnstableHenon ξ μ κ₁ κ₂) := by
  have hDiff : ContDiff ℝ 1 (centerUnstableHenon ξ μ κ₁ κ₂) :=
    (contDiff_centerUnstableHenon ξ μ κ₁ κ₂).of_le (by simp)
  rw [isStrictCuBlenderMap_iff]
  refine ⟨univ, 1 / 100, 1 / 20, 89 / 20, 8, 23 / 20, 6 / 5, 1 / 10, 1 / 10,
    -13 / 4, -29 / 10, 29 / 10, 13 / 4, 1 / 5,
    isOpen_univ, subset_univ _, hDiff.contDiffOn,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    (henonCuBlenderBox.hasConeCompatibility_iff _ _ _ _ _ _).mpr (by norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- Step 1: Gap inequalities outside the horizontal slabs.
  · intro p hp hle
    have hrem := (abs_lt.mp (abs_perturbation_lt_of_mem_box hκ₁ hκ₂ hp)).1
    simp only [centerUnstableHenon_apply_one, henonCuBlenderBox_yHi, henonCuBlenderBox_y0Lo]
      at hle ⊢
    nlinarith [hμ.1]
  · intro p hp h1 h2
    have hrem := (abs_lt.mp (abs_perturbation_lt_of_mem_box hκ₁ hκ₂ hp)).2
    simp only [centerUnstableHenon_apply_one, henonCuBlenderBox_yLo, henonCuBlenderBox_y0Hi,
      henonCuBlenderBox_y1Lo] at h1 h2 ⊢
    nlinarith [hμ.2]
  · intro p hp hge
    have hrem := (abs_lt.mp (abs_perturbation_lt_of_mem_box hκ₁ hκ₂ hp)).1
    simp only [centerUnstableHenon_apply_one, henonCuBlenderBox_yHi, henonCuBlenderBox_y1Hi]
      at hge ⊢
    nlinarith [hμ.1]
  -- Step 2: Uniform Jacobian entry bounds on both horizontal slabs.
  · intro b p hp
    rw [hasBlenderMatrixBounds_iff]
    simp only [clmEntry_fderiv_centerUnstableHenon, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    cases b <;>
      simp only [CuBlenderBox.mem_slab, CuBlenderBox.slabYLo_false, CuBlenderBox.slabYHi_false,
        CuBlenderBox.slabYLo_true, CuBlenderBox.slabYHi_true, CuBlenderBox.slabSign_false,
        CuBlenderBox.slabSign_true, henonCuBlenderBox_y0Lo, henonCuBlenderBox_y0Hi,
        henonCuBlenderBox_y1Lo, henonCuBlenderBox_y1Hi, henonCuBlenderBox_zLo,
        henonCuBlenderBox_zHi, mem_Icc] at hp ⊢
    · have hy : p 1 ∈ Icc (-15 / 4 : ℝ) (15 / 4) := ⟨hp.2.1.1, by linarith [hp.2.1.2]⟩
      have hd := abs_deriv_perturbation_lt hκ₁ hκ₂ hy hp.2.2
      have hkz := abs_lt.mp hd.1
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
        by linarith [hp.2.1.2, hkz.1], by linarith [hp.2.1.1, hkz.2], hd.2,
        by norm_num, by norm_num, by linarith [hξ.1], by linarith [hξ.2]⟩
    · have hy : p 1 ∈ Icc (-15 / 4 : ℝ) (15 / 4) := ⟨by linarith [hp.2.1.1], hp.2.1.2⟩
      have hd := abs_deriv_perturbation_lt hκ₁ hκ₂ hy hp.2.2
      have hkz := abs_lt.mp hd.1
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
        by linarith [hp.2.1.1, hkz.1], by linarith [hp.2.1.2, hkz.2], hd.2,
        by norm_num, by norm_num, by linarith [hξ.1], by linarith [hξ.2]⟩
  -- Step 3: Boundary contraction in `x` and overflow in `z`.
  · intro b p hp
    have hpy : -15 / 4 ≤ p 1 ∧ p 1 ≤ 15 / 4 := by
      cases b <;>
        simp only [CuBlenderBox.mem_slab, CuBlenderBox.slabYLo_false, CuBlenderBox.slabYHi_false,
          CuBlenderBox.slabYLo_true, CuBlenderBox.slabYHi_true, henonCuBlenderBox_y0Lo,
          henonCuBlenderBox_y0Hi, henonCuBlenderBox_y1Lo, henonCuBlenderBox_y1Hi, mem_Icc] at hp <;>
        exact ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩
    simp only [centerUnstableHenon_apply_zero, centerUnstableHenon_apply_two,
      henonCuBlenderBox_xLo, henonCuBlenderBox_xHi, henonCuBlenderBox_zLo, henonCuBlenderBox_zHi]
    exact ⟨by linarith, by linarith,
      fun hz ↦ by rw [hz]; linarith [hξ.1], fun hz ↦ by rw [hz]; linarith [hξ.1]⟩
  -- Step 4: Mid-section `y`-crossing inequalities on both slabs.
  · intro p hp h
    have hrem := (abs_lt.mp
      (abs_perturbation_lt_of_mem_box hκ₁ hκ₂ (henonCuBlenderBox.slab_subset_box false hp))).1
    rw [h] at hrem
    simp only [centerUnstableHenon_apply_one, henonCuBlenderBox_yMid, h]
    nlinarith [hμ.1]
  · intro p hp h
    have hrem := (abs_lt.mp
      (abs_perturbation_lt_of_mem_box hκ₁ hκ₂ (henonCuBlenderBox.slab_subset_box false hp))).2
    rw [h] at hrem
    simp only [centerUnstableHenon_apply_one, henonCuBlenderBox_yMid, h]
    nlinarith [hμ.2]
  · intro p hp h
    have hrem := (abs_lt.mp
      (abs_perturbation_lt_of_mem_box hκ₁ hκ₂ (henonCuBlenderBox.slab_subset_box true hp))).2
    rw [h] at hrem
    simp only [centerUnstableHenon_apply_one, henonCuBlenderBox_yMid, h]
    nlinarith [hμ.2]
  · intro p hp h
    have hrem := (abs_lt.mp
      (abs_perturbation_lt_of_mem_box hκ₁ hκ₂ (henonCuBlenderBox.slab_subset_box true hp))).1
    rw [h] at hrem
    simp only [centerUnstableHenon_apply_one, henonCuBlenderBox_yMid, h]
    nlinarith [hμ.1]
  -- Step 5: Superposition `z`-invariance inequalities on both mid-bands.
  · intro p _ hy hz
    simp only [centerUnstableHenon_apply_two, henonCuBlenderBox_zSupLo, henonCuBlenderBox_zSupHi,
      henonCuBlenderBox_zMid, henonCuBlenderBox_αz, henonCuBlenderBox_yMid, mem_Icc] at hy hz ⊢
    exact ⟨by nlinarith [hξ.1, hξ.2, hy.1, hz.1], by nlinarith [hξ.1, hξ.2, hy.2, hz.2]⟩
  · intro p _ hy hz
    simp only [centerUnstableHenon_apply_two, henonCuBlenderBox_zSupLo, henonCuBlenderBox_zSupHi,
      henonCuBlenderBox_zMid, henonCuBlenderBox_αz, henonCuBlenderBox_yMid, mem_Icc] at hy hz ⊢
    exact ⟨by nlinarith [hξ.1, hξ.2, hy.1, hz.1], by nlinarith [hξ.1, hξ.2, hy.2, hz.2]⟩

/-- Existence of `ε > 0` such that `centerUnstableHenon ξ μ κ₁ κ₂` satisfies the strict
cu-blender criterion uniformly on `(118 / 100, 119 / 100) × (-10, -9) × (-ε, ε)²`. -/
theorem exists_eps_isStrictCuBlenderMap_centerUnstableHenon :
    ∃ ε > (0 : ℝ),
      ∀ ξ ∈ Ioo (118 / 100 : ℝ) (119 / 100),
      ∀ μ ∈ Ioo (-10 : ℝ) (-9),
      ∀ κ₁ ∈ Ioo (-ε) ε,
      ∀ κ₂ ∈ Ioo (-ε) ε,
        IsStrictCuBlenderMap henonCuBlenderBox (centerUnstableHenon ξ μ κ₁ κ₂) :=
  ⟨1 / 100000, by norm_num, fun _ hξ _ hμ _ hκ₁ _ hκ₂ ↦
    isStrictCuBlenderMap_centerUnstableHenon hξ hμ hκ₁ hκ₂⟩

/-- `C¹`-robustness near `centerUnstableHenon ξ μ κ₁ κ₂`: every sufficiently `C¹`-close map `G`
on `henonCuBlenderBox.box` is a strict cu-blender map, carries a continuous surjective symbolic
coding by the two-sided Bernoulli 2-shift, has two distinct fixed points, satisfies the blending
intersection property for every `uu`-curve in superposition, and is topologically conjugate to
the 2-shift whenever `G` is injective on `henonCuBlenderBox.box`. -/
theorem exists_c1_blender_near_centerUnstableHenon {ξ μ κ₁ κ₂ : ℝ}
    (hξ : ξ ∈ Ioo (118 / 100 : ℝ) (119 / 100))
    (hμ : μ ∈ Ioo (-10 : ℝ) (-9))
    (hκ₁ : κ₁ ∈ Ioo (-(1 / 100000 : ℝ)) (1 / 100000))
    (hκ₂ : κ₂ ∈ Ioo (-(1 / 100000 : ℝ)) (1 / 100000)) :
    ∃ δ > (0 : ℝ), ∀ G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∃ V : Set (EuclideanSpace ℝ (Fin 3)),
        IsOpen V ∧ henonCuBlenderBox.box ⊆ V ∧ ContDiffOn ℝ 1 G V) →
      (∀ p ∈ henonCuBlenderBox.box, ‖G p - centerUnstableHenon ξ μ κ₁ κ₂ p‖ < δ) →
      (∀ p ∈ henonCuBlenderBox.box,
        ‖fderiv ℝ G p - fderiv ℝ (centerUnstableHenon ξ μ κ₁ κ₂) p‖ < δ) →
      IsStrictCuBlenderMap henonCuBlenderBox G ∧
      (∃ φ : (ℤ → Bool) → maximalInvariantSet henonCuBlenderBox G,
        Continuous φ ∧ Function.Surjective φ ∧
        (∀ s : ℤ → Bool,
          (φ s : EuclideanSpace ℝ (Fin 3)) ∈ henonCuBlenderBox.slab (s 0)) ∧
        (∀ s : ℤ → Bool, G (φ s) = φ (fun n ↦ s (n + 1)))) ∧
      (∃ p₀ p₁ : EuclideanSpace ℝ (Fin 3),
        p₀ ∈ henonCuBlenderBox.slab false ∧ p₁ ∈ henonCuBlenderBox.slab true ∧
        p₀ ≠ p₁ ∧ p₀ ∈ maximalInvariantSet henonCuBlenderBox G ∧
        p₁ ∈ maximalInvariantSet henonCuBlenderBox G ∧ G p₀ = p₀ ∧ G p₁ = p₁) ∧
      (∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), InSuperposition henonCuBlenderBox γ →
        ∃ y ∈ Icc henonCuBlenderBox.yLo henonCuBlenderBox.yHi,
          γ y ∈ henonCuBlenderBox.localStableSet G) ∧
      (InjOn G henonCuBlenderBox.box →
        ∃ h : maximalInvariantSet henonCuBlenderBox G ≃ₜ (ℤ → Bool),
          (∀ x : maximalInvariantSet henonCuBlenderBox G,
            (x : EuclideanSpace ℝ (Fin 3)) ∈ henonCuBlenderBox.slab (h x 0)) ∧
          (∀ s : ℤ → Bool, G (h.symm s) = h.symm (fun n ↦ s (n + 1)))) := by
  obtain ⟨δ, hδ, hball⟩ :=
    (isStrictCuBlenderMap_centerUnstableHenon hξ hμ hκ₁ hκ₂).exists_c1_ball
  refine ⟨δ, hδ, fun G hV hG0 hG1 ↦ ?_⟩
  have hG : IsStrictCuBlenderMap henonCuBlenderBox G := hball G hV hG0 hG1
  exact ⟨hG, hG.semiconj_shift, hG.exists_two_fixedPoints,
    fun _ hγ ↦ hG.inter_localStableSet_nonempty hγ, fun hInj ↦ hG.horseshoe_conjugate_shift hInj⟩

/-! ### 4. Sharpness bounds -/

private lemma corner_mem_slab_true (B : CuBlenderBox) :
    (WithLp.toLp 2 ![B.xLo, B.y1Lo, B.zLo] : E3) ∈ B.slab true := by
  rw [CuBlenderBox.mem_slab, CuBlenderBox.slabYLo_true, CuBlenderBox.slabYHi_true]
  exact ⟨⟨le_rfl, B.hx.le⟩, ⟨le_rfl, B.hy1.le⟩, ⟨le_rfl, B.zLo_lt_zHi.le⟩⟩

/-- Sharpness in `ξ`: if `ξ ≤ 1`, then `centerUnstableHenon ξ μ κ₁ κ₂` is not a strict
cu-blender map on any reference box `B` (since center-unstable expansion requires `mZ > 1`). -/
theorem not_isStrictCuBlenderMap_centerUnstableHenon_of_xi_le_one
    {B : CuBlenderBox} {ξ μ κ₁ κ₂ : ℝ} (hξ : ξ ≤ 1) :
    ¬ IsStrictCuBlenderMap B (centerUnstableHenon ξ μ κ₁ κ₂) := by
  intro hF
  rw [isStrictCuBlenderMap_iff] at hF
  rcases hF with ⟨_, _, _, _, _, mZ, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hCone, _, _, _, hDeriv, _⟩
  have hmZ : 1 < mZ := ((B.hasConeCompatibility_iff _ _ _ _ _ _).mp hCone).2.2.2.1
  let p : E3 := WithLp.toLp 2 ![B.xLo, B.y1Lo, B.zLo]
  have hbd := (hasBlenderMatrixBounds_iff _ _ _ _ _ _ _).mp (hDeriv true p (corner_mem_slab_true B))
  have h22 : clmEntry (fderiv ℝ (centerUnstableHenon ξ μ κ₁ κ₂) p) 2 2 = ξ := by
    rw [clmEntry_fderiv_centerUnstableHenon]; simp
  linarith [hbd.2.2.2.2.2.2.2.2.2.1]

/-- Sharpness in `μ`: if `0 ≤ μ`, then `centerUnstableHenon ξ μ 0 0` is not a strict
cu-blender map on any reference box `B` (the middle gap maps into `[0, ∞)`). -/
theorem not_isStrictCuBlenderMap_centerUnstableHenon_of_mu_nonneg
    {B : CuBlenderBox} {ξ μ : ℝ} (hμ : 0 ≤ μ) :
    ¬ IsStrictCuBlenderMap B (centerUnstableHenon ξ μ 0 0) := by
  intro hF
  rw [isStrictCuBlenderMap_iff] at hF
  rcases hF with ⟨_, δGap, _, mY, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hδ, _, _, _, _, _, _, _, _, hCone, _, hGapMid, _, hDeriv, _⟩
  have hmY : 0 < mY := ((B.hasConeCompatibility_iff _ _ _ _ _ _).mp hCone).2.1
  let p0 : E3 := WithLp.toLp 2 ![B.xLo, B.y0Hi, B.zLo]
  have hp0 : p0 ∈ B.slab false := by
    rw [CuBlenderBox.mem_slab, CuBlenderBox.slabYLo_false, CuBlenderBox.slabYHi_false]
    exact ⟨⟨le_rfl, B.hx.le⟩, ⟨B.hy0.le, le_rfl⟩, ⟨le_rfl, B.zLo_lt_zHi.le⟩⟩
  have hbd0 := (hasBlenderMatrixBounds_iff _ _ _ _ _ _ _).mp (hDeriv false p0 hp0)
  have hm0 : clmEntry (fderiv ℝ (centerUnstableHenon ξ μ 0 0) p0) 1 1 = 2 * B.y0Hi := by
    rw [clmEntry_fderiv_centerUnstableHenon]; simp [p0]
  have hy0Neg : B.y0Hi < 0 := by
    have hlt := hbd0.2.2.2.2.1
    rw [CuBlenderBox.slabSign_false, hm0] at hlt
    linarith
  let p1 : E3 := WithLp.toLp 2 ![B.xLo, B.y1Lo, B.zLo]
  have hbd1 :=
    (hasBlenderMatrixBounds_iff _ _ _ _ _ _ _).mp (hDeriv true p1 (corner_mem_slab_true B))
  have hm1 : clmEntry (fderiv ℝ (centerUnstableHenon ξ μ 0 0) p1) 1 1 = 2 * B.y1Lo := by
    rw [clmEntry_fderiv_centerUnstableHenon]; simp [p1]
  have hy1Pos : 0 < B.y1Lo := by
    have hlt := hbd1.2.2.2.2.1
    rw [CuBlenderBox.slabSign_true, hm1] at hlt
    linarith
  have hyLoNeg : B.yLo < 0 := (B.hy0Lo.trans B.hy0).trans hy0Neg
  have hyHiPos : 0 < B.yHi := hy1Pos.trans (B.hy1.trans B.hy1Hi)
  let pMid : E3 := WithLp.toLp 2 ![B.xLo, 0, B.zLo]
  have hpMid : pMid ∈ B.box := by
    rw [CuBlenderBox.mem_box]
    exact ⟨⟨le_rfl, B.hx.le⟩, ⟨hyLoNeg.le, hyHiPos.le⟩, ⟨le_rfl, B.zLo_lt_zHi.le⟩⟩
  have hlt := hGapMid pMid hpMid (by simpa [pMid] using hy0Neg.le) (by simpa [pMid] using hy1Pos.le)
  simp only [centerUnstableHenon_apply_one, pMid, Matrix.cons_val_one,
    Matrix.cons_val_zero, zero_pow two_ne_zero, add_zero, zero_mul] at hlt
  linarith

end Dynamics
