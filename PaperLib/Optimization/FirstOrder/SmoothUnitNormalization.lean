/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth Unit Normalization and the Pseudo-Huber Potential

Coordinate-free theory of the smooth unit normalization operator
`Optimization.unitNormalize g = (1 / √(‖g‖² + 1)) • g` and its convex smooth potential
`Optimization.pseudoHuberPotential x = √(‖x‖² + 1) - 1` on arbitrary real inner product spaces.

## Main declarations

* `Optimization.unitNormalize`: smooth normalization map `(1 / √(‖g‖² + 1)) • g`, with
  `norm_unitNormalize`, `norm_unitNormalize_lt_one`, `norm_unitNormalize_le_norm`,
  `norm_unitNormalize_sub_le`, and `lipschitzWith_one_unitNormalize`.
* `Optimization.pseudoHuberPotential`: smooth convex pseudo-Huber potential `√(‖x‖² + 1) - 1`,
  with `hasFDerivAt_pseudoHuberPotential`, `hasGradientAt_pseudoHuberPotential`,
  `convexOn_pseudoHuberPotential`, and `inner_unitNormalize_sub_ge_norm_sq`.
* `Optimization.mul_norm_sq_le_inner_unitNormalize_sub_of_mem_closedBall`,
  `Optimization.mul_norm_sub_le_norm_unitNormalize_sub_of_mem_closedBall`,
  `Optimization.strongConvexOn_closedBall_pseudoHuberPotential`: local strong monotonicity of
  `unitNormalize` and local strong convexity of `pseudoHuberPotential` on `Metric.closedBall 0 R`
  with modulus `((R² + 1) √(R² + 1))⁻¹`.
* `Optimization.monotone_unitNormalize_real`, `Optimization.strictMono_unitNormalize_real`,
  `Optimization.mul_norm_sq_le_inner_of_monotone_lipschitz_real`: 1D monotonicity and cocoercivity
  criteria.
* `Optimization.exists_unitNormalize_norm_lt_one_pos`,
  `Optimization.not_isStronglyMonotoneOperatorOn_unitNormalize`: nontriviality and separation
  witnesses showing `unitNormalize` is globally cocoercive and locally strongly monotone on balls
  yet never globally strongly monotone on any nontrivial real inner product space.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Optimization

section Definitions

variable {E : Type*} [NormedAddCommGroup E]

/-- Smooth unit normalization `(1 / √(‖g‖² + 1)) • g` in a normed real vector space `E`. -/
@[expose] def unitNormalize [NormedSpace ℝ E] (g : E) : E :=
  (1 / Real.sqrt (‖g‖ ^ 2 + 1)) • g

/-- Definitional unfolding of `Optimization.unitNormalize`. -/
theorem unitNormalize_def [NormedSpace ℝ E] (g : E) :
    unitNormalize g = (1 / Real.sqrt (‖g‖ ^ 2 + 1)) • g :=
  rfl

@[simp, grind =]
theorem unitNormalize_zero [NormedSpace ℝ E] : unitNormalize (0 : E) = 0 := by
  simp [unitNormalize]

@[simp, grind =]
theorem unitNormalize_neg [NormedSpace ℝ E] (g : E) :
    unitNormalize (-g) = -unitNormalize g := by
  simp [unitNormalize]

/-- The norm of `unitNormalize g` equals `‖g‖ / √(‖g‖² + 1)`. -/
@[simp, grind =]
theorem norm_unitNormalize [NormedSpace ℝ E] (g : E) :
    ‖unitNormalize g‖ = ‖g‖ / Real.sqrt (‖g‖ ^ 2 + 1) := by
  have hpos : 0 < Real.sqrt (‖g‖ ^ 2 + 1) := by positivity
  rw [unitNormalize, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hpos.le),
    one_div_mul_eq_div]

/-- The norm of `unitNormalize g` is strictly less than `1` for every `g : E`. -/
theorem norm_unitNormalize_lt_one [NormedSpace ℝ E] (g : E) : ‖unitNormalize g‖ < 1 := by
  rw [norm_unitNormalize, div_lt_one (by positivity)]
  calc
    ‖g‖ = Real.sqrt (‖g‖ ^ 2) := (Real.sqrt_sq (norm_nonneg g)).symm
    _ < Real.sqrt (‖g‖ ^ 2 + 1) := Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_one _)

/-- The norm of `unitNormalize g` never exceeds `‖g‖`. -/
theorem norm_unitNormalize_le_norm [NormedSpace ℝ E] (g : E) : ‖unitNormalize g‖ ≤ ‖g‖ := by
  rw [norm_unitNormalize]
  exact div_le_self (norm_nonneg g) (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖g‖]))

@[simp, grind =]
theorem unitNormalize_eq_zero_iff [NormedSpace ℝ E] (g : E) :
    unitNormalize g = 0 ↔ g = 0 := by
  rw [← norm_eq_zero, norm_unitNormalize, div_eq_zero_iff, norm_eq_zero]
  have hne : Real.sqrt (‖g‖ ^ 2 + 1) ≠ 0 := by positivity
  tauto

/-- The smooth convex pseudo-Huber potential `√(‖x‖² + 1) - 1` on a normed space `E`. -/
@[expose] def pseudoHuberPotential (x : E) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + 1) - 1

/-- Definitional unfolding of `Optimization.pseudoHuberPotential`. -/
theorem pseudoHuberPotential_def (x : E) :
    pseudoHuberPotential x = Real.sqrt (‖x‖ ^ 2 + 1) - 1 :=
  rfl

@[simp, grind =]
theorem pseudoHuberPotential_zero : pseudoHuberPotential (0 : E) = 0 := by
  simp [pseudoHuberPotential]

theorem pseudoHuberPotential_nonneg (x : E) : 0 ≤ pseudoHuberPotential x := by
  rw [pseudoHuberPotential, sub_nonneg]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖x‖])

end Definitions

section InnerProductProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global `1`-Lipschitz continuity of `unitNormalize` on any real inner product space `E`:
`‖unitNormalize u - unitNormalize v‖ ≤ ‖u - v‖`. -/
theorem norm_unitNormalize_sub_le (u v : E) :
    ‖unitNormalize u - unitNormalize v‖ ≤ ‖u - v‖ := by
  let a : ℝ := ‖u‖
  let b : ℝ := ‖v‖
  let A : ℝ := Real.sqrt (a ^ 2 + 1)
  let B : ℝ := Real.sqrt (b ^ 2 + 1)
  have ha : 0 ≤ a := norm_nonneg u
  have hb : 0 ≤ b := norm_nonneg v
  have hA1 : 1 ≤ A := Real.one_le_sqrt.mpr (by linarith [sq_nonneg a])
  have hB1 : 1 ≤ B := Real.one_le_sqrt.mpr (by linarith [sq_nonneg b])
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  have hA_sq : A ^ 2 = a ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hB_sq : B ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have h_rewrite : A * B * ‖unitNormalize u - unitNormalize v‖ = ‖B • u - A • v‖ := by
    have h_vec : B • u - A • v = (A * B) • (unitNormalize u - unitNormalize v) := by
      rw [smul_sub, unitNormalize_def, unitNormalize_def, smul_smul, smul_smul]
      have h1 : A * B * (1 / A) = B := by field_simp [hA_pos.ne']
      have h2 : A * B * (1 / B) = A := by field_simp [hB_pos.ne']
      change B • u - A • v = (A * B * (1 / A)) • u - (A * B * (1 / B)) • v
      rw [h1, h2]
    rw [h_vec, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h_norm_comb_sq :
      ‖B • u - A • v‖ ^ 2 = (B * a - A * b) ^ 2 + 2 * A * B * (a * b - ⟪u, v⟫_ℝ) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hB_pos.le,
      Real.norm_of_nonneg hA_pos.le, inner_smul_left, inner_smul_right]
    change (B * a) ^ 2 - 2 * (B * (A * ⟪u, v⟫_ℝ)) + (A * b) ^ 2 =
      (B * a - A * b) ^ 2 + 2 * A * B * (a * b - ⟪u, v⟫_ℝ)
    ring
  have h_norm_sub_sq :
      ‖u - v‖ ^ 2 = (a - b) ^ 2 + 2 * (a * b - ⟪u, v⟫_ℝ) := by
    rw [norm_sub_sq_real]
    change a ^ 2 - 2 * ⟪u, v⟫_ℝ + b ^ 2 = (a - b) ^ 2 + 2 * (a * b - ⟪u, v⟫_ℝ)
    ring
  have h_diff_factor :
      (B * a - A * b) * (B * a + A * b) = (a - b) * (a + b) := by
    calc
      (B * a - A * b) * (B * a + A * b) = B ^ 2 * a ^ 2 - A ^ 2 * b ^ 2 := by ring
      _ = (b ^ 2 + 1) * a ^ 2 - (a ^ 2 + 1) * b ^ 2 := by rw [hA_sq, hB_sq]
      _ = (a - b) * (a + b) := by ring
  have h_first_term : (B * a - A * b) ^ 2 ≤ (a - b) ^ 2 := by
    by_cases hsum : B * a + A * b = 0
    · have hBa : B * a = 0 := by nlinarith
      have hAb : A * b = 0 := by nlinarith
      have hzero : (B * a - A * b) ^ 2 = 0 := by rw [hBa, hAb]; ring
      rw [hzero]
      exact sq_nonneg (a - b)
    · have hsum_pos : 0 < (B * a + A * b) ^ 2 := sq_pos_of_ne_zero hsum
      have hsum_le : a + b ≤ B * a + A * b := by nlinarith
      have hsum_sq_le : (a + b) ^ 2 ≤ (B * a + A * b) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum_le 2
      have h_eq_sq :
          (B * a - A * b) ^ 2 * (B * a + A * b) ^ 2 = (a - b) ^ 2 * (a + b) ^ 2 := by
        calc
          (B * a - A * b) ^ 2 * (B * a + A * b) ^ 2 =
              ((B * a - A * b) * (B * a + A * b)) ^ 2 := by ring
          _ = ((a - b) * (a + b)) ^ 2 := by rw [h_diff_factor]
          _ = (a - b) ^ 2 * (a + b) ^ 2 := by ring
      have h_mul_le :
          (B * a - A * b) ^ 2 * (B * a + A * b) ^ 2 ≤
            (a - b) ^ 2 * (B * a + A * b) ^ 2 := by
        rw [h_eq_sq]
        exact mul_le_mul_of_nonneg_left hsum_sq_le (sq_nonneg (a - b))
      exact le_of_mul_le_mul_right h_mul_le hsum_pos
  have h_cs : 0 ≤ a * b - ⟪u, v⟫_ℝ := sub_nonneg.mpr (real_inner_le_norm u v)
  have h_total_sq :
      (A * B * ‖unitNormalize u - unitNormalize v‖) ^ 2 ≤ (A * B * ‖u - v‖) ^ 2 := by
    rw [h_rewrite, h_norm_comb_sq]
    have h_rhs :
        (A * B * ‖u - v‖) ^ 2 =
          A ^ 2 * B ^ 2 * (a - b) ^ 2 + 2 * (A ^ 2 * B ^ 2) * (a * b - ⟪u, v⟫_ℝ) := by
      calc
        (A * B * ‖u - v‖) ^ 2 = A ^ 2 * B ^ 2 * ‖u - v‖ ^ 2 := by ring
        _ = A ^ 2 * B ^ 2 * ((a - b) ^ 2 + 2 * (a * b - ⟪u, v⟫_ℝ)) := by rw [h_norm_sub_sq]
        _ = A ^ 2 * B ^ 2 * (a - b) ^ 2 + 2 * (A ^ 2 * B ^ 2) * (a * b - ⟪u, v⟫_ℝ) := by ring
    rw [h_rhs]
    have hA2B2 : 1 ≤ A ^ 2 * B ^ 2 := by nlinarith
    have h_AB_le : A * B ≤ A ^ 2 * B ^ 2 := by nlinarith
    have h1 : (B * a - A * b) ^ 2 ≤ A ^ 2 * B ^ 2 * (a - b) ^ 2 := by
      nlinarith [sq_nonneg (a - b)]
    have h2 : 2 * A * B * (a * b - ⟪u, v⟫_ℝ) ≤ 2 * (A ^ 2 * B ^ 2) * (a * b - ⟪u, v⟫_ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) h_cs
    linarith
  have h_abs_le : A * B * ‖unitNormalize u - unitNormalize v‖ ≤ A * B * ‖u - v‖ :=
    (abs_le_of_sq_le_sq' h_total_sq (by positivity)).2
  exact le_of_mul_le_mul_left h_abs_le (mul_pos hA_pos hB_pos)

/-- `unitNormalize` is `LipschitzWith 1` on any real inner product space `E`. -/
theorem lipschitzWith_one_unitNormalize : LipschitzWith 1 (unitNormalize : E → E) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simpa [dist_eq_norm] using norm_unitNormalize_sub_le u v

/-- Global convexity of the pseudo-Huber potential `√(‖x‖² + 1) - 1` on any real inner product
space `E`. -/
theorem convexOn_pseudoHuberPotential :
    ConvexOn ℝ univ (pseudoHuberPotential : E → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let ux : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, (1 : ℝ))
  let uy : WithLp 2 (E × ℝ) := WithLp.toLp 2 (y, (1 : ℝ))
  have h_norm_ux : ‖ux‖ = Real.sqrt (‖x‖ ^ 2 + 1) := by
    rw [WithLp.prod_norm_eq_of_L2]; simp [ux]
  have h_norm_uy : ‖uy‖ = Real.sqrt (‖y‖ ^ 2 + 1) := by
    rw [WithLp.prod_norm_eq_of_L2]; simp [uy]
  have h_norm_comb : ‖a • ux + b • uy‖ = Real.sqrt (‖a • x + b • y‖ ^ 2 + 1) := by
    rw [WithLp.prod_norm_eq_of_L2]; simp [ux, uy, hab]
  have h_tri : Real.sqrt (‖a • x + b • y‖ ^ 2 + 1) ≤
      a * Real.sqrt (‖x‖ ^ 2 + 1) + b * Real.sqrt (‖y‖ ^ 2 + 1) := by
    calc
      Real.sqrt (‖a • x + b • y‖ ^ 2 + 1) = ‖a • ux + b • uy‖ := h_norm_comb.symm
      _ ≤ ‖a • ux‖ + ‖b • uy‖ := norm_add_le _ _
      _ = a * Real.sqrt (‖x‖ ^ 2 + 1) + b * Real.sqrt (‖y‖ ^ 2 + 1) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          h_norm_ux, h_norm_uy]
  simp only [pseudoHuberPotential_def, smul_eq_mul]
  linarith

/-- Fréchet differentiability of `pseudoHuberPotential` with derivative
`innerSL ℝ (unitNormalize x)` at every `x : E`. -/
theorem hasFDerivAt_pseudoHuberPotential (x : E) :
    HasFDerivAt pseudoHuberPotential (innerSL ℝ (unitNormalize x)) x := by
  have h_sq : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2 + 1) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const 1
  have h_sqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2 + 1))) (‖x‖ ^ 2 + 1) :=
    Real.hasDerivAt_sqrt (by positivity)
  have h_comp := (h_sqrt.comp_hasFDerivAt x h_sq).sub_const 1
  refine h_comp.congr_fderiv ?_
  ext v
  simp only [unitNormalize_def, innerSL_apply_apply, real_inner_smul_left, smul_apply, smul_eq_mul]
  ring

/-- Gradient of `pseudoHuberPotential` at `x` on a real Hilbert space. -/
theorem hasGradientAt_pseudoHuberPotential [CompleteSpace E] (x : E) :
    HasGradientAt pseudoHuberPotential (unitNormalize x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_pseudoHuberPotential x).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- By the Baillon–Haddad theorem applied to `pseudoHuberPotential`, `unitNormalize` satisfies the
global `1`-cocoercivity inequality on any real inner product space `E`:
`‖unitNormalize x - unitNormalize y‖² ≤ ⟪unitNormalize x - unitNormalize y, x - y⟫`. -/
theorem inner_unitNormalize_sub_ge_norm_sq (x y : E) :
    ‖unitNormalize x - unitNormalize y‖ ^ 2 ≤ ⟪unitNormalize x - unitNormalize y, x - y⟫_ℝ := by
  let φ : E → E → ℝ := fun u z ↦
    pseudoHuberPotential z - pseudoHuberPotential u - ⟪unitNormalize u, z - u⟫_ℝ
  have h_breg : ∀ u v : E, ‖unitNormalize v - unitNormalize u‖ ^ 2 ≤ 2 * φ u v := by
    intro u v
    have hsmooth : TauCeti.HasLipschitzGrad 1 (φ u) (fun z ↦ unitNormalize z -
      unitNormalize u) := by
      refine ⟨zero_le_one, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
      · have hlin : HasFDerivAt (fun w : E ↦ innerSL ℝ (unitNormalize u) (w - u))
            (innerSL ℝ (unitNormalize u)) z := by
          convert ((innerSL ℝ (unitNormalize u)).hasFDerivAt.sub_const
            (innerSL ℝ (unitNormalize u) u)) using 1
          ext w
          simp only [innerSL_apply_apply, inner_sub_right]
        have hsub := ((hasFDerivAt_pseudoHuberPotential z).sub_const
          (pseudoHuberPotential u)).sub hlin
        refine hsub.congr_fderiv ?_
        ext w
        simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
      · simpa only [sub_sub_sub_cancel_right, one_mul] using norm_unitNormalize_sub_le z₁ z₂
    have hmin : IsMinOn (φ u) univ u := fun z _ ↦ by
      have hconv := convexOn_pseudoHuberPotential.add_inner_le_of_hasFDerivAt
        (hasFDerivAt_pseudoHuberPotential u) z
      change φ u u ≤ φ u z
      have huu : φ u u = 0 := by simp [φ]
      rw [huu]
      dsimp only [φ]
      linarith
    have hval := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin v
    have huu : φ u u = 0 := by simp [φ]
    rw [huu, sub_zero, mul_one] at hval
    exact hval
  have h1 := h_breg x y
  have h2 := h_breg y x
  rw [norm_sub_rev (unitNormalize y) (unitNormalize x)] at h1
  have hin : ⟪unitNormalize x - unitNormalize y, x - y⟫_ℝ = φ x y + φ y x := by
    dsimp only [φ]
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  linarith

/-- Local strong monotonicity of `unitNormalize` on `Metric.closedBall (0 : E) R`:
`μ_R * ‖x - y‖² ≤ ⟪unitNormalize x - unitNormalize y, x - y⟫_ℝ` with
`μ_R = 1 / ((R² + 1) * √(R² + 1))`. -/
theorem mul_norm_sq_le_inner_unitNormalize_sub_of_mem_closedBall {R : ℝ}
    {x y : E} (hx : x ∈ Metric.closedBall (0 : E) R) (hy : y ∈ Metric.closedBall (0 : E) R) :
    (1 / ((R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1))) * ‖x - y‖ ^ 2 ≤
      ⟪unitNormalize x - unitNormalize y, x - y⟫_ℝ := by
  let v : E := x - y
  let a : ℝ := ‖v‖ ^ 2
  let b : ℝ := ⟪y, v⟫_ℝ
  let c : ℝ := ‖y‖ ^ 2 + 1
  let μ : ℝ := 1 / ((R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1))
  let q : ℝ → ℝ := fun t ↦ a * t ^ 2 + 2 * b * t + c
  let φ : ℝ → ℝ := fun t ↦ (b + a * t) / Real.sqrt (q t)
  have hq_norm : ∀ t : ℝ, q t = ‖y + t • v‖ ^ 2 + 1 := fun t ↦ by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs]
    have hsq : (|t| * ‖v‖) ^ 2 = a * t ^ 2 := by dsimp [a]; rw [mul_pow, sq_abs]; ring
    rw [inner_smul_right, hsq]
    dsimp [q, b, c]; ring
  have hq_pos : ∀ t : ℝ, 0 < q t := fun t ↦ by
    rw [hq_norm]; positivity
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (2 * (b + a * t)) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have ht : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    convert ((hp.const_mul a).add (ht.const_mul (2 * b))).add_const c using 1
    ring
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ ((a * q t - (b + a * t) ^ 2) / (q t * Real.sqrt (q t))) t := fun t ↦ by
    have hsqrt_ne : Real.sqrt (q t) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos t)).ne'
    have hsq : Real.sqrt (q t) ^ 2 = q t := Real.sq_sqrt (hq_pos t).le
    have hnum : HasDerivAt (fun s : ℝ ↦ b + a * s) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).const_add b
    have hden : HasDerivAt (fun s : ℝ ↦ Real.sqrt (q s)) ((b + a * t) / Real.sqrt (q t)) t :=
      ((Real.hasDerivAt_sqrt (hq_pos t).ne').comp t (hq_deriv t)).congr_deriv
        (by field_simp [hsqrt_ne])
    exact (hnum.div hden hsqrt_ne).congr_deriv (by
      have hq_ne : q t ≠ 0 := (hq_pos t).ne'
      field_simp [hq_ne, hsqrt_ne]
      rw [hsq]
      ring)
  have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall_iff_norm] using hx
  have hyR : ‖y‖ ≤ R := by simpa [mem_closedBall_iff_norm] using hy
  have h_mono : MonotoneOn (fun t : ℝ ↦ φ t - (μ * a) * t) (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ ((hφ_deriv t).sub ((hasDerivAt_id t).const_mul (μ * a))).continuousAt
        |>.continuousWithinAt)
      (fun t _ ↦ ((hφ_deriv t).sub ((hasDerivAt_id t).const_mul (μ * a))).differentiableAt
        |>.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht01 : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    have hderiv_eq : deriv (fun s : ℝ ↦ φ s - (μ * a) * s) t =
        (a * q t - (b + a * t) ^ 2) / (q t * Real.sqrt (q t)) - μ * a := by
      have hd := (hφ_deriv t).sub (by simpa using (hasDerivAt_id t).const_mul (μ * a))
      exact hd.deriv
    rw [hderiv_eq, sub_nonneg]
    have h_inner_eq : b + a * t = ⟪y + t • v, v⟫_ℝ := by
      dsimp [a, b]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have h_num_ge : a ≤ a * q t - (b + a * t) ^ 2 := by
      rw [hq_norm, h_inner_eq]
      have hcs : ⟪y + t • v, v⟫_ℝ ^ 2 ≤ ‖y + t • v‖ ^ 2 * ‖v‖ ^ 2 := by
        calc
          ⟪y + t • v, v⟫_ℝ ^ 2 = |⟪y + t • v, v⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ (‖y + t • v‖ * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
          _ = ‖y + t • v‖ ^ 2 * ‖v‖ ^ 2 := by ring
      dsimp [a]
      nlinarith
    have h_line_norm : ‖y + t • v‖ ≤ R := by
      have hlin : y + t • v = (1 - t) • y + t • x := by
        dsimp [v]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hlin]
      calc
        ‖(1 - t) • y + t • x‖ ≤ ‖(1 - t) • y‖ + ‖t • x‖ := norm_add_le _ _
        _ = (1 - t) * ‖y‖ + t * ‖x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht01.2),
            Real.norm_of_nonneg ht01.1]
        _ ≤ (1 - t) * R + t * R := by
          gcongr <;> [exact sub_nonneg.mpr ht01.2; exact ht01.1]
        _ = R := by ring
    have hq_le : q t ≤ R ^ 2 + 1 := by
      rw [hq_norm]
      have hsq_le : ‖y + t • v‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_line_norm 2
      linarith
    have h_den_le : q t * Real.sqrt (q t) ≤ (R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1) :=
      mul_le_mul hq_le (Real.sqrt_le_sqrt hq_le) (Real.sqrt_nonneg _) (by positivity)
    have hq_sqrt_pos : 0 < q t * Real.sqrt (q t) :=
      mul_pos (hq_pos t) (Real.sqrt_pos.mpr (hq_pos t))
    have h_div_le : μ * a ≤ a / (q t * Real.sqrt (q t)) := by
      dsimp [μ]
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hq_sqrt_pos h_den_le
    exact h_div_le.trans (div_le_div_of_nonneg_right h_num_ge hq_sqrt_pos.le)
  have h01 := h_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hφ0 : φ 0 = ⟪unitNormalize y, v⟫_ℝ := by
    have hq0 : q 0 = ‖y‖ ^ 2 + 1 := by dsimp [q, c]; ring
    rw [unitNormalize_def, real_inner_smul_left, one_div_mul_eq_div]
    dsimp [φ]
    rw [hq0, mul_zero, add_zero]
  have hφ1 : φ 1 = ⟪unitNormalize x, v⟫_ℝ := by
    have hq1 : q 1 = ‖x‖ ^ 2 + 1 := by rw [hq_norm]; simp [v]
    have h_num1 : b + a * 1 = ⟪x, v⟫_ℝ := by
      have hx_eq : x = y + v := by dsimp [v]; abel
      conv_rhs => rw [hx_eq, inner_add_left]
      dsimp [b, a]; rw [real_inner_self_eq_norm_sq]; ring
    rw [unitNormalize_def, real_inner_smul_left, one_div_mul_eq_div]
    dsimp [φ]
    rw [hq1, h_num1]
  rw [inner_sub_left]
  simp only [mul_zero, sub_zero, mul_one, hφ0, hφ1] at h01
  change μ * a ≤ ⟪unitNormalize x, v⟫_ℝ - ⟪unitNormalize y, v⟫_ℝ
  linarith

/-- Lower Lipschitz growth of `unitNormalize` on `Metric.closedBall (0 : E) R`:
`(1 / ((R² + 1) * √(R² + 1))) * ‖x - y‖ ≤ ‖unitNormalize x - unitNormalize y‖`. -/
theorem mul_norm_sub_le_norm_unitNormalize_sub_of_mem_closedBall {R : ℝ}
    {x y : E} (hx : x ∈ Metric.closedBall (0 : E) R) (hy : y ∈ Metric.closedBall (0 : E) R) :
    (1 / ((R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1))) * ‖x - y‖ ≤
      ‖unitNormalize x - unitNormalize y‖ := by
  by_cases hxy : x = y
  · simp [hxy]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have h_inner := mul_norm_sq_le_inner_unitNormalize_sub_of_mem_closedBall hx hy
    have h_cs : ⟪unitNormalize x - unitNormalize y, x - y⟫_ℝ ≤
        ‖unitNormalize x - unitNormalize y‖ * ‖x - y‖ :=
      real_inner_le_norm _ _
    have h_sq : (1 / ((R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1)) * ‖x - y‖) * ‖x - y‖ ≤
        ‖unitNormalize x - unitNormalize y‖ * ‖x - y‖ := by
      linarith [show (1 / ((R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1)) * ‖x - y‖) * ‖x - y‖ =
        1 / ((R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1)) * ‖x - y‖ ^ 2 by ring]
    exact le_of_mul_le_mul_right h_sq hpos

private theorem pseudoHuberPotential_convex_comb_le {R : ℝ} {x y : E}
    (hx : x ∈ Metric.closedBall (0 : E) R) (hy : y ∈ Metric.closedBall (0 : E) R)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    pseudoHuberPotential (a • x + b • y) ≤
      a • pseudoHuberPotential x + b • pseudoHuberPotential y -
        a * b * ((1 / ((R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1))) / 2 * ‖x - y‖ ^ 2) := by
  rcases eq_or_lt_of_le hb with rfl | hb0
  · simp [show a = 1 by linarith]
  have hb1 : b ≤ 1 := by linarith
  rcases eq_or_lt_of_le hb1 with rfl | hb_lt
  · simp [show a = 0 by linarith]
  let μ : ℝ := 1 / ((R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1))
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let h : ℝ → ℝ := fun t ↦ pseudoHuberPotential (γ t) - (μ / 2) * ‖y - x‖ ^ 2 * t ^ 2
  let h' : ℝ → ℝ := fun t ↦ ⟪unitNormalize (γ t), y - x⟫_ℝ - μ * ‖y - x‖ ^ 2 * t
  have hderiv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have hγ : HasDerivAt γ (y - x) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
    have h1 : HasDerivAt (fun s : ℝ ↦ pseudoHuberPotential (γ s))
        ⟪unitNormalize (γ t), y - x⟫_ℝ t := by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (hasFDerivAt_pseudoHuberPotential (γ t)).comp_hasDerivAt t hγ
    have h2 : HasDerivAt (fun s : ℝ ↦ (μ / 2) * ‖y - x‖ ^ 2 * s ^ 2)
        (μ * ‖y - x‖ ^ 2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert hp.const_mul ((μ / 2) * ‖y - x‖ ^ 2) using 1
      ring
    exact h1.sub h2
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  obtain ⟨c₁, hc₁, hslope₁⟩ :=
    exists_hasDerivAt_eq_slope h h' hb0 hcont.continuousOn fun t _ ↦ hderiv t
  obtain ⟨c₂, hc₂, hslope₂⟩ :=
    exists_hasDerivAt_eq_slope h h' hb_lt hcont.continuousOn fun t _ ↦ hderiv t
  have hγ_mem : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → γ t ∈ Metric.closedBall (0 : E) R := fun {t} ht0 ht1 ↦ by
    have hlin : γ t = (1 - t) • x + t • y := by
      dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hlin]
    exact (convex_closedBall (0 : E) R) hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hcd : 0 < c₂ - c₁ := sub_pos.mpr (hc₁.2.trans hc₂.1)
  have hmono := mul_norm_sq_le_inner_unitNormalize_sub_of_mem_closedBall
    (hγ_mem (hb0.le.trans hc₂.1.le) hc₂.2.le) (hγ_mem hc₁.1.le (hc₁.2.le.trans hb1))
  have hdiff : γ c₂ - γ c₁ = (c₂ - c₁) • (y - x) := by dsimp [γ]; rw [sub_smul]; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg hcd.le, mul_pow, real_inner_smul_right,
    inner_sub_left] at hmono
  have hmul_le : (c₂ - c₁) * (μ * ‖y - x‖ ^ 2 * (c₂ - c₁)) ≤
      (c₂ - c₁) * (⟪unitNormalize (γ c₂), y - x⟫_ℝ - ⟪unitNormalize (γ c₁), y - x⟫_ℝ) := by
    rw [show (c₂ - c₁) * (μ * ‖y - x‖ ^ 2 * (c₂ - c₁)) = μ * ((c₂ - c₁) ^ 2 * ‖y - x‖ ^ 2) by
      ring]
    exact hmono
  have hslope_le : h' c₁ ≤ h' c₂ := by
    have hc_le := le_of_mul_le_mul_left hmul_le hcd
    dsimp [h']; linarith
  have hdiv : (h b - h 0) / (b - 0) ≤ (h 1 - h b) / (1 - b) := by
    rw [← hslope₁, ← hslope₂]; exact hslope_le
  have hb1_pos : 0 < 1 - b := sub_pos.mpr hb_lt
  have h_comb : h b ≤ (1 - b) * h 0 + b * h 1 := by
    have hmul := mul_le_mul_of_nonneg_right hdiv (mul_pos hb0 hb1_pos).le
    have hl : (h b - h 0) / (b - 0) * (b * (1 - b)) = (h b - h 0) * (1 - b) := by
      rw [sub_zero]; field_simp [hb0.ne']
    have hr : (h 1 - h b) / (1 - b) * (b * (1 - b)) = (h 1 - h b) * b := by
      field_simp [hb1_pos.ne']
    rw [hl, hr] at hmul
    linarith
  have ha_eq : 1 - b = a := by linarith
  have hh0 : h 0 = pseudoHuberPotential x := by simp [h, γ]
  have hh1 : h 1 = pseudoHuberPotential y - (μ / 2) * ‖y - x‖ ^ 2 := by simp [h, γ]
  have hγb : γ b = a • x + b • y := by
    dsimp [γ]; rw [← ha_eq, sub_smul, one_smul, smul_sub]; abel
  have hhb : h b = pseudoHuberPotential (a • x + b • y) - (μ / 2) * ‖y - x‖ ^ 2 * b ^ 2 := by
    simp [h, hγb]
  have h_alg : b * ((μ / 2) * ‖y - x‖ ^ 2) - (μ / 2) * ‖y - x‖ ^ 2 * b ^ 2 =
      a * b * ((μ / 2) * ‖y - x‖ ^ 2) := by
    rw [← ha_eq]; ring
  rw [hh0, hh1, hhb, ha_eq, mul_sub] at h_comb
  simp only [smul_eq_mul, norm_sub_rev x y]
  linarith

/-- Local strong convexity of `pseudoHuberPotential` on `Metric.closedBall (0 : E) R`
with modulus `1 / ((R² + 1) * √(R² + 1))`. -/
theorem strongConvexOn_closedBall_pseudoHuberPotential {R : ℝ} :
    StrongConvexOn (Metric.closedBall (0 : E) R) (1 / ((R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1)))
      (pseudoHuberPotential : E → ℝ) :=
  ⟨convex_closedBall 0 R, fun _ hx _ hy _ _ ha hb hab ↦
    pseudoHuberPotential_convex_comb_le hx hy ha hb hab⟩

end InnerProductProperties

section Real1D

/-- On `ℝ`, `unitNormalize x = x / √(x² + 1)` is strictly monotone increasing. -/
theorem strictMono_unitNormalize_real : StrictMono (unitNormalize : ℝ → ℝ) := by
  intro u v huv
  have h_eq : ∀ r : ℝ, unitNormalize r = r / Real.sqrt (r ^ 2 + 1) := fun r ↦ by
    rw [unitNormalize_def, Real.norm_eq_abs, sq_abs, smul_eq_mul, one_div_mul_eq_div]
  rw [h_eq u, h_eq v]
  let A : ℝ := Real.sqrt (u ^ 2 + 1)
  let B : ℝ := Real.sqrt (v ^ 2 + 1)
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hA_sq : A ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hB_sq : B ^ 2 = v ^ 2 + 1 := Real.sq_sqrt (by positivity)
  rw [div_lt_div_iff₀ hA_pos hB_pos]
  have h_diff_sq : (v * A) ^ 2 - (u * B) ^ 2 = v ^ 2 - u ^ 2 := by
    calc
      (v * A) ^ 2 - (u * B) ^ 2 = v ^ 2 * A ^ 2 - u ^ 2 * B ^ 2 := by ring
      _ = v ^ 2 * (u ^ 2 + 1) - u ^ 2 * (v ^ 2 + 1) := by rw [hA_sq, hB_sq]
      _ = v ^ 2 - u ^ 2 := by ring
  rcases lt_or_ge u 0 with hu | hu
  · rcases le_or_gt 0 v with hv | hv
    · exact (mul_neg_of_neg_of_pos hu hB_pos).trans_le (mul_nonneg hv hA_pos.le)
    · have h_v_lt_u : v ^ 2 < u ^ 2 := by nlinarith
      have h_neg_sq : (-(v * A)) ^ 2 < (-(u * B)) ^ 2 := by linarith
      have h_neg_nonneg : 0 ≤ -(u * B) := by linarith [mul_neg_of_neg_of_pos hu hB_pos]
      have h_lt := (abs_lt_of_sq_lt_sq' h_neg_sq h_neg_nonneg).2
      linarith
  · have hv : 0 < v := hu.trans_lt huv
    have h_u_lt_v : u ^ 2 < v ^ 2 := by nlinarith
    have h_sq_lt : (u * B) ^ 2 < (v * A) ^ 2 := by linarith
    exact (abs_lt_of_sq_lt_sq' h_sq_lt (mul_nonneg hv.le hA_pos.le)).2

/-- On `ℝ`, `unitNormalize` is monotone non-decreasing. -/
theorem monotone_unitNormalize_real : Monotone (unitNormalize : ℝ → ℝ) :=
  strictMono_unitNormalize_real.monotone

/-- Every monotone `L`-Lipschitz function `G : ℝ → ℝ` (`0 < L`) satisfies the `(1 / L)`-cocoercivity
inequality `(1 / L) * ‖G x - G y‖² ≤ ⟪G x - G y, x - y⟫_ℝ`. -/
theorem mul_norm_sq_le_inner_of_monotone_lipschitz_real {G : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hMono : Monotone G) (hLip : ∀ x y : ℝ, ‖G x - G y‖ ≤ L * ‖x - y‖) (x y : ℝ) :
    (1 / L) * ‖G x - G y‖ ^ 2 ≤ ⟪G x - G y, x - y⟫_ℝ := by
  have h_prod : ⟪G x - G y, x - y⟫_ℝ = ‖G x - G y‖ * ‖x - y‖ := by
    change (x - y) * (G x - G y) = ‖G x - G y‖ * ‖x - y‖
    simp only [Real.norm_eq_abs]
    rcases le_total y x with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr (hMono hxy)), abs_of_nonneg (sub_nonneg.mpr hxy), mul_comm]
    · rw [abs_of_nonpos (sub_nonpos.mpr (hMono hyx)), abs_of_nonpos (sub_nonpos.mpr hyx)]
      ring
  rw [h_prod]
  have h_lip := hLip x y
  calc
    (1 / L) * ‖G x - G y‖ ^ 2 = (1 / L) * ‖G x - G y‖ * ‖G x - G y‖ := by ring
    _ ≤ (1 / L) * (L * ‖x - y‖) * ‖G x - G y‖ := by gcongr
    _ = ‖G x - G y‖ * ‖x - y‖ := by field_simp [hL.ne']

end Real1D

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- On every nontrivial real inner product space `E`, `unitNormalize` exhibits nonzero vectors
with norm strictly in `(0, 1)`. -/
theorem exists_unitNormalize_norm_lt_one_pos :
    ∃ g : E, 0 < ‖unitNormalize g‖ ∧ ‖unitNormalize g‖ < 1 := by
  obtain ⟨g, hg⟩ := exists_ne (0 : E)
  refine ⟨g, norm_pos_iff.mpr (mt (unitNormalize_eq_zero_iff g).mp hg), norm_unitNormalize_lt_one g⟩

/-- **Separation witness**: although `unitNormalize` is globally `1`-cocoercive and locally
strongly monotone on every closed ball, it is never globally strongly monotone on `Set.univ` for
any `μ > 0` on a nontrivial real inner product space `E` (since its range lies strictly inside the
open unit ball). -/
theorem not_isStronglyMonotoneOperatorOn_unitNormalize {μ : ℝ} (hμ : 0 < μ) :
    ¬ GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ (unitNormalize : E → E) := by
  intro hsm
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := 3 / (μ * ‖v‖)
  have htpos : 0 < t := by positivity
  have hnorm_pos : 0 < ‖t • v - 0‖ := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg htpos.le]
    exact mul_pos htpos hvpos
  have h_in := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp hsm) (t • v) (mem_univ _) 0
    (mem_univ _)
  have h_cs : ⟪unitNormalize (t • v) - unitNormalize (0 : E), t • v - 0⟫_ℝ ≤
      ‖unitNormalize (t • v) - unitNormalize (0 : E)‖ * ‖t • v - 0‖ :=
    real_inner_le_norm _ _
  have hbound : μ * ‖t • v - 0‖ ≤ ‖unitNormalize (t • v) - unitNormalize (0 : E)‖ := by
    have h_mul : (μ * ‖t • v - 0‖) * ‖t • v - 0‖ ≤
        ‖unitNormalize (t • v) - unitNormalize (0 : E)‖ * ‖t • v - 0‖ := by
      calc
        (μ * ‖t • v - 0‖) * ‖t • v - 0‖ = μ * ‖t • v - 0‖ ^ 2 := by ring
        _ ≤ ⟪unitNormalize (t • v) - unitNormalize (0 : E), t • v - 0⟫_ℝ := h_in
        _ ≤ ‖unitNormalize (t • v) - unitNormalize (0 : E)‖ * ‖t • v - 0‖ := h_cs
    exact le_of_mul_le_mul_right h_mul hnorm_pos
  have hlhs : μ * ‖t • v - 0‖ = 3 := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg htpos.le]
    dsimp [t]
    field_simp [hμ.ne', hvpos.ne']
  have hrhs : ‖unitNormalize (t • v) - unitNormalize (0 : E)‖ < 1 := by
    rw [unitNormalize_zero, sub_zero]
    exact norm_unitNormalize_lt_one (t • v)
  linarith

end Witnesses

end Optimization
