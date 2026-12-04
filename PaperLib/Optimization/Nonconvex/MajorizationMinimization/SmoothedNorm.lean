module

public import PaperLib.Optimization.FirstOrder.SmoothedNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothed Norms: Second-Order Calculus, Quadratic Majorization, and Hessian Sharpness

Exact second-order calculus, global quadratic majorization identities, Hessian positive
definiteness, and surrogate Hessian-difference sharpness results for the canonical smoothed norm
`Optimization.smoothedNorm` (`PaperLib.Optimization.FirstOrder.SmoothedNorm`) on scalars `ℝ`,
`EuclideanSpace ℝ ι`, and coordinate space `ι → ℝ` (`PaperLib.Optimization.smoothedL2Norm`).

## Main declarations

- **Coordinate bridge and scalar identities**: `PaperLib.Optimization.smoothedNorm_real_eq`,
  `PaperLib.Optimization.sq_smoothedNorm_real`, `PaperLib.Optimization.smoothedL2Norm`,
  `PaperLib.Optimization.smoothedL2Norm_eq_smoothedNorm`,
  `PaperLib.Optimization.smoothedL2Norm_def`, `PaperLib.Optimization.smoothedL2Norm_nonneg`,
  `PaperLib.Optimization.smoothedL2Norm_pos`, `PaperLib.Optimization.smoothedL2Norm_ne_zero`,
  `PaperLib.Optimization.smoothedL2Norm_zero_right`, `PaperLib.Optimization.smoothedL2Norm_neg`,
  `PaperLib.Optimization.sq_smoothedL2Norm`.
- **Scalar calculus and quadratic majorization**:
  `PaperLib.Optimization.smoothedNorm_real_quad_sub_eq`,
  `PaperLib.Optimization.smoothedNorm_real_le_quad`,
  `PaperLib.Optimization.smoothedNorm_real_eq_quad_iff`,
  `PaperLib.Optimization.smoothedNorm_real_le_quad_zero`,
  `PaperLib.Optimization.div_smoothedNorm_real_eq_mul_rpow`,
  `PaperLib.Optimization.hasDerivAt_smoothedNorm_real`,
  `PaperLib.Optimization.smoothedNorm_real_secondDeriv_eq`,
  `PaperLib.Optimization.hasDerivAt_smoothedNorm_real_deriv`,
  `PaperLib.Optimization.smoothedNormRealSecondDerivGap`,
  `PaperLib.Optimization.smoothedNormRealSecondDerivGap_def`,
  `PaperLib.Optimization.smoothedNormRealSecondDerivGap_zero`,
  `PaperLib.Optimization.smoothedNormRealSecondDerivGap_neg`,
  `PaperLib.Optimization.smoothedNormRealSecondDerivGap_eq`,
  `PaperLib.Optimization.smoothedNormRealSecondDerivGap_nonneg`,
  `PaperLib.Optimization.smoothedNormRealSecondDerivGap_eq_zero_iff`,
  `PaperLib.Optimization.smoothedNormRealSecondDerivGap_pos_iff`.
- **Vector quadratic majorization and Hessian calculus**:
  `PaperLib.Optimization.smoothedL2Norm_quad_sub_eq`,
  `PaperLib.Optimization.smoothedL2Norm_le_quad`,
  `PaperLib.Optimization.smoothedL2Norm_eq_quad_iff`,
  `PaperLib.Optimization.smoothedNormHessMatrix`,
  `PaperLib.Optimization.smoothedNormHessMatrix_def`,
  `PaperLib.Optimization.smoothedNormHessMatrix_apply`,
  `PaperLib.Optimization.smoothedNormHessMatrix_zero_right`,
  `PaperLib.Optimization.smoothedNormHessMatrix_neg`,
  `PaperLib.Optimization.hasFDerivAt_gradient_smoothedNorm`,
  `PaperLib.Optimization.isSymm_smoothedNormHessMatrix`,
  `PaperLib.Optimization.dotProduct_smoothedNormHessMatrix_mulVec`,
  `PaperLib.Optimization.posDef_smoothedNormHessMatrix`.
- **Hessian-difference sharpness**: `PaperLib.Optimization.surrogateHessDiff`,
  `PaperLib.Optimization.surrogateHessDiff_def`, `PaperLib.Optimization.surrogateHessDiff_apply`,
  `PaperLib.Optimization.surrogateHessDiff_self`,
  `PaperLib.Optimization.surrogateHessDiff_zero_right`,
  `PaperLib.Optimization.posSemidef_surrogateHessDiff_self`,
  `PaperLib.Optimization.not_posDef_surrogateHessDiff_self_of_two_le_card`,
  `PaperLib.Optimization.not_posDef_surrogateHessDiff_self_zero`,
  `PaperLib.Optimization.not_posSemidef_surrogateHessDiff_zero_of_ne_zero`.
-/

public section

open Matrix Optimization
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Coordinate Bridge and Scalar Identities -/

section Bridges

/-- On `ℝ`, the canonical smoothed norm `Optimization.smoothedNorm α t` evaluates to
`Real.sqrt (α + t ^ 2)`. -/
theorem smoothedNorm_real_eq (α t : ℝ) : smoothedNorm α t = Real.sqrt (α + t ^ 2) := by
  rw [smoothedNorm_def, Real.norm_eq_abs, sq_abs]

/-- For `0 ≤ α` and `t : ℝ`, `(smoothedNorm α t) ^ 2 = t ^ 2 + α`. -/
theorem sq_smoothedNorm_real {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    smoothedNorm α t ^ 2 = t ^ 2 + α := by
  rw [smoothedNorm_real_eq, Real.sq_sqrt (by positivity), add_comm]

variable {ι : Type*} [Fintype ι]

/-- Coordinate-space specialization `smoothedL2Norm β x = smoothedNorm β (WithLp.toLp 2 x)` on
`ι → ℝ`. -/
noncomputable def smoothedL2Norm (β : ℝ) (x : ι → ℝ) : ℝ :=
  smoothedNorm β (WithLp.toLp 2 x)

/-- Bridge identifying `PaperLib.Optimization.smoothedL2Norm β x` with
`Optimization.smoothedNorm β` on `EuclideanSpace ℝ ι`. -/
theorem smoothedL2Norm_eq_smoothedNorm (β : ℝ) (x : ι → ℝ) :
    smoothedL2Norm β x = smoothedNorm β (WithLp.toLp 2 x) := by rfl

/-- Explicit coordinate sum formula `smoothedL2Norm β x = Real.sqrt ((∑ i, (x i) ^ 2) + β)`. -/
theorem smoothedL2Norm_def (β : ℝ) (x : ι → ℝ) :
    smoothedL2Norm β x = Real.sqrt ((∑ i, (x i) ^ 2) + β) := by
  rw [smoothedL2Norm_eq_smoothedNorm, smoothedNorm_def, EuclideanSpace.real_norm_sq_eq, add_comm]

/-- The coordinate-space smoothed Euclidean norm is always nonnegative. -/
theorem smoothedL2Norm_nonneg (β : ℝ) (x : ι → ℝ) : 0 ≤ smoothedL2Norm β x :=
  smoothedNorm_nonneg β _

/-- For `0 < β`, `smoothedL2Norm β x` is strictly positive for every `x : ι → ℝ`. -/
theorem smoothedL2Norm_pos {β : ℝ} (hβ : 0 < β) (x : ι → ℝ) : 0 < smoothedL2Norm β x :=
  smoothedNorm_pos hβ _

/-- For `0 < β`, `smoothedL2Norm β x` is nonzero for every `x : ι → ℝ`. -/
theorem smoothedL2Norm_ne_zero {β : ℝ} (hβ : 0 < β) (x : ι → ℝ) : smoothedL2Norm β x ≠ 0 :=
  (smoothedL2Norm_pos hβ x).ne'

@[simp, grind =]
theorem smoothedL2Norm_zero_right (β : ℝ) : smoothedL2Norm β (0 : ι → ℝ) = Real.sqrt β := by
  rw [smoothedL2Norm_eq_smoothedNorm, WithLp.toLp_zero, smoothedNorm_zero]

@[simp, grind =]
theorem smoothedL2Norm_neg (β : ℝ) (x : ι → ℝ) : smoothedL2Norm β (-x) = smoothedL2Norm β x := by
  rw [smoothedL2Norm_eq_smoothedNorm, smoothedL2Norm_eq_smoothedNorm, WithLp.toLp_neg,
    smoothedNorm_neg]

/-- For `0 ≤ β`, the square of `smoothedL2Norm β x` equals `(∑ i, (x i)^2) + β`. -/
theorem sq_smoothedL2Norm {β : ℝ} (hβ : 0 ≤ β) (x : ι → ℝ) :
    smoothedL2Norm β x ^ 2 = (∑ i, (x i) ^ 2) + β := by
  rw [smoothedL2Norm_def]
  exact Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)) hβ)

end Bridges

/-! ### Scalar Smoothed Norm Calculus and Majorization -/

section ScalarSmoothed

/-- Exact quadratic majorization excess identity for `Optimization.smoothedNorm α` on `ℝ` when
`0 < α`. -/
theorem smoothedNorm_real_quad_sub_eq {α : ℝ} (hα : 0 < α) (t₀ t : ℝ) :
    smoothedNorm α t₀ + (t₀ / smoothedNorm α t₀) * (t - t₀) +
        (1 / (2 * smoothedNorm α t₀)) * (t - t₀) ^ 2 - smoothedNorm α t =
      (smoothedNorm α t - smoothedNorm α t₀) ^ 2 / (2 * smoothedNorm α t₀) := by
  have hs₀ : smoothedNorm α t₀ ≠ 0 := (smoothedNorm_pos hα t₀).ne'
  have hsq₀ : smoothedNorm α t₀ ^ 2 = t₀ ^ 2 + α := sq_smoothedNorm_real hα.le t₀
  have hsq : smoothedNorm α t ^ 2 = t ^ 2 + α := sq_smoothedNorm_real hα.le t
  field_simp [hs₀]
  nlinarith [hsq₀, hsq]

/-- Global quadratic majorization inequality for `Optimization.smoothedNorm α` on `ℝ` anchored at
any `t₀` when `0 < α`. -/
theorem smoothedNorm_real_le_quad {α : ℝ} (hα : 0 < α) (t₀ t : ℝ) :
    smoothedNorm α t ≤
      smoothedNorm α t₀ + (t₀ / smoothedNorm α t₀) * (t - t₀) +
        (1 / (2 * smoothedNorm α t₀)) * (t - t₀) ^ 2 := by
  have hpos : 0 < smoothedNorm α t₀ := smoothedNorm_pos hα t₀
  have hnonneg :
      0 ≤ (smoothedNorm α t - smoothedNorm α t₀) ^ 2 / (2 * smoothedNorm α t₀) := by
    positivity
  linarith [smoothedNorm_real_quad_sub_eq hα t₀ t]

/-- Equality characterization in the scalar quadratic majorization inequality when `0 < α`:
equality holds if and only if `|t| = |t₀|`. -/
theorem smoothedNorm_real_eq_quad_iff {α : ℝ} (hα : 0 < α) (t₀ t : ℝ) :
    smoothedNorm α t =
        smoothedNorm α t₀ + (t₀ / smoothedNorm α t₀) * (t - t₀) +
          (1 / (2 * smoothedNorm α t₀)) * (t - t₀) ^ 2 ↔
      |t| = |t₀| := by
  have hpos : 0 < smoothedNorm α t₀ := smoothedNorm_pos hα t₀
  have hdiff := smoothedNorm_real_quad_sub_eq hα t₀ t
  constructor
  · intro heq
    have hzero :
        (smoothedNorm α t - smoothedNorm α t₀) ^ 2 / (2 * smoothedNorm α t₀) = 0 := by
      linarith
    have hsq0 : (smoothedNorm α t - smoothedNorm α t₀) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right (by positivity)
    have hst : smoothedNorm α t = smoothedNorm α t₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hsq_eq : t ^ 2 = t₀ ^ 2 := by
      have := congrArg (· ^ 2) hst
      rw [sq_smoothedNorm_real hα.le t, sq_smoothedNorm_real hα.le t₀] at this
      linarith
    exact (sq_eq_sq₀ (abs_nonneg t) (abs_nonneg t₀)).mp (by simpa [sq_abs] using hsq_eq)
  · intro habs
    have hsq_eq : t ^ 2 = t₀ ^ 2 := by
      rw [← sq_abs t, ← sq_abs t₀, habs]
    have hst : smoothedNorm α t = smoothedNorm α t₀ := by
      rw [smoothedNorm_real_eq, smoothedNorm_real_eq, hsq_eq]
    rw [hst, sub_self, zero_pow two_ne_zero, zero_div] at hdiff
    linarith

/-- Quadratic majorization of `Optimization.smoothedNorm α` on `ℝ` anchored at `t₀ = 0` when
`0 < α`. -/
theorem smoothedNorm_real_le_quad_zero {α : ℝ} (hα : 0 < α) (t : ℝ) :
    smoothedNorm α t ≤ Real.sqrt α + t ^ 2 / (2 * Real.sqrt α) := by
  have h := smoothedNorm_real_le_quad hα 0 t
  simp only [smoothedNorm_zero, zero_div, zero_mul, add_zero, sub_zero, one_div] at h
  simpa [div_eq_inv_mul] using h

/-- Real-power representation `t / smoothedNorm α t = t * (t^2 + α)^(-1/2)` for `0 ≤ α`. -/
theorem div_smoothedNorm_real_eq_mul_rpow {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    t / smoothedNorm α t = t * (t ^ 2 + α) ^ (-(1 / 2 : ℝ)) := by
  rw [smoothedNorm_real_eq, add_comm α (t ^ 2), div_eq_mul_inv, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by positivity)]

/-- First scalar derivative of `Optimization.smoothedNorm α` on `ℝ` when `0 < α`. -/
theorem hasDerivAt_smoothedNorm_real {α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasDerivAt (smoothedNorm α) (t / smoothedNorm α t) t := by
  have hd := (hasFDerivAt_smoothedNorm hα t).hasDerivAt
  have hval :
      (innerSL ℝ ((Real.sqrt (α + ‖t‖ ^ 2))⁻¹ • t)) (1 : ℝ) = t / smoothedNorm α t := by
    simp only [innerSL_apply_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, one_mul,
      smoothedNorm_def, div_eq_mul_inv]
    ring
  rwa [hval] at hd

/-- Algebraic identity equating the real-power second-derivative expression to
`α / (smoothedNorm α t)^3` when `0 < α`. -/
theorem smoothedNorm_real_secondDeriv_eq {α : ℝ} (hα : 0 < α) (t : ℝ) :
    (t ^ 2 + α) ^ (-(1 / 2 : ℝ)) - t ^ 2 * (t ^ 2 + α) ^ (-(3 / 2 : ℝ)) =
      α / smoothedNorm α t ^ 3 := by
  have hpos : 0 < t ^ 2 + α := by positivity
  have hs : 0 < smoothedNorm α t := smoothedNorm_pos hα t
  have hsq : smoothedNorm α t ^ 2 = t ^ 2 + α := sq_smoothedNorm_real hα.le t
  have hr1 : (t ^ 2 + α) ^ (-(1 / 2 : ℝ)) = (smoothedNorm α t)⁻¹ := by
    rw [smoothedNorm_real_eq, add_comm α (t ^ 2), Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
  have hr3 : (t ^ 2 + α) ^ (-(3 / 2 : ℝ)) = (smoothedNorm α t ^ 3)⁻¹ := by
    rw [Real.rpow_neg hpos.le, show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
      Real.rpow_mul hpos.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast, smoothedNorm_real_eq,
      add_comm α (t ^ 2)]
  rw [hr1, hr3]
  have hne : smoothedNorm α t ≠ 0 := hs.ne'
  field_simp [hne]
  nlinarith [hsq]

/-- Second scalar derivative of `Optimization.smoothedNorm α` on `ℝ` when `0 < α`, expressed in
real-power form. -/
theorem hasDerivAt_smoothedNorm_real_deriv {α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s / smoothedNorm α s)
      ((t ^ 2 + α) ^ (-(1 / 2 : ℝ)) - t ^ 2 * (t ^ 2 + α) ^ (-(3 / 2 : ℝ))) t := by
  have hne : smoothedNorm α t ≠ 0 := (smoothedNorm_pos hα t).ne'
  have hdiv := (hasDerivAt_id t).fun_div (hasDerivAt_smoothedNorm_real hα t) hne
  have hsq : smoothedNorm α t ^ 2 = t ^ 2 + α := sq_smoothedNorm_real hα.le t
  have hval :
      (1 * smoothedNorm α t - t * (t / smoothedNorm α t)) / smoothedNorm α t ^ 2 =
        (t ^ 2 + α) ^ (-(1 / 2 : ℝ)) - t ^ 2 * (t ^ 2 + α) ^ (-(3 / 2 : ℝ)) := by
    rw [smoothedNorm_real_secondDeriv_eq hα t]
    field_simp [hne]
    nlinarith [hsq]
  rw [← hval]
  exact hdiv

/-- Exact gap between the second derivative of the quadratic majorizer anchored at `t₀ = 0`
(`α^(-1/2)`) and the true second derivative of `t ↦ smoothedNorm α t` on `ℝ`. -/
noncomputable def smoothedNormRealSecondDerivGap (α t : ℝ) : ℝ :=
  α ^ (-(1 / 2 : ℝ)) -
    ((t ^ 2 + α) ^ (-(1 / 2 : ℝ)) - t ^ 2 * (t ^ 2 + α) ^ (-(3 / 2 : ℝ)))

theorem smoothedNormRealSecondDerivGap_def (α t : ℝ) :
    smoothedNormRealSecondDerivGap α t =
      α ^ (-(1 / 2 : ℝ)) -
        ((t ^ 2 + α) ^ (-(1 / 2 : ℝ)) - t ^ 2 * (t ^ 2 + α) ^ (-(3 / 2 : ℝ))) := by rfl

@[simp, grind =]
theorem smoothedNormRealSecondDerivGap_zero (α : ℝ) :
    smoothedNormRealSecondDerivGap α 0 = 0 := by
  rw [smoothedNormRealSecondDerivGap_def]
  simp

@[simp, grind =]
theorem smoothedNormRealSecondDerivGap_neg (α t : ℝ) :
    smoothedNormRealSecondDerivGap α (-t) = smoothedNormRealSecondDerivGap α t := by
  rw [smoothedNormRealSecondDerivGap_def, smoothedNormRealSecondDerivGap_def, neg_sq]

/-- Closed-form expression for `smoothedNormRealSecondDerivGap α t` in terms of `Real.sqrt α` and
`smoothedNorm α t` when `0 < α`. -/
theorem smoothedNormRealSecondDerivGap_eq {α : ℝ} (hα : 0 < α) (t : ℝ) :
    smoothedNormRealSecondDerivGap α t = α / Real.sqrt α ^ 3 - α / smoothedNorm α t ^ 3 := by
  rw [smoothedNormRealSecondDerivGap_def, smoothedNorm_real_secondDeriv_eq hα t]
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hbase : α ^ (-(1 / 2 : ℝ)) = α / Real.sqrt α ^ 3 := by
    rw [Real.rpow_neg hα.le, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
    field_simp [hsqrt.ne']
    nlinarith [hsq]
  rw [hbase]

/-- The second-derivative gap at `t₀ = 0` is nonnegative for all `t` when `0 < α`. -/
theorem smoothedNormRealSecondDerivGap_nonneg {α : ℝ} (hα : 0 < α) (t : ℝ) :
    0 ≤ smoothedNormRealSecondDerivGap α t := by
  rw [smoothedNormRealSecondDerivGap_eq hα t]
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hle : Real.sqrt α ≤ smoothedNorm α t := by
    rw [smoothedNorm_real_eq]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
  have hpow : Real.sqrt α ^ 3 ≤ smoothedNorm α t ^ 3 :=
    pow_le_pow_left₀ hsqrt.le hle 3
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left hα.le (pow_pos hsqrt 3) hpow)

/-- For `0 < α`, the second-derivative gap vanishes if and only if `t = 0`. -/
theorem smoothedNormRealSecondDerivGap_eq_zero_iff {α : ℝ} (hα : 0 < α) (t : ℝ) :
    smoothedNormRealSecondDerivGap α t = 0 ↔ t = 0 := by
  constructor
  · intro hzero
    rw [smoothedNormRealSecondDerivGap_eq hα t, sub_eq_zero] at hzero
    have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have hs : 0 < smoothedNorm α t := smoothedNorm_pos hα t
    have hpow_eq : Real.sqrt α ^ 3 = smoothedNorm α t ^ 3 := by
      have hdiv := hzero
      field_simp [hsqrt.ne', hs.ne'] at hdiv
      nlinarith [hα]
    have hle : Real.sqrt α ≤ smoothedNorm α t := by
      rw [smoothedNorm_real_eq]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
    have heq : Real.sqrt α = smoothedNorm α t := by
      by_contra hne
      have hlt : Real.sqrt α < smoothedNorm α t := lt_of_le_of_ne hle hne
      have hpow_lt : Real.sqrt α ^ 3 < smoothedNorm α t ^ 3 :=
        pow_lt_pow_left₀ hlt hsqrt.le (by norm_num)
      linarith
    have hsq_eq : α = t ^ 2 + α := by
      have := congrArg (· ^ 2) heq
      rw [Real.sq_sqrt hα.le, sq_smoothedNorm_real hα.le t] at this
      exact this
    exact sq_eq_zero_iff.mp (by linarith)
  · rintro rfl
    exact smoothedNormRealSecondDerivGap_zero α

/-- For `0 < α`, the second-derivative gap is strictly positive if and only if `t ≠ 0`. -/
theorem smoothedNormRealSecondDerivGap_pos_iff {α : ℝ} (hα : 0 < α) (t : ℝ) :
    0 < smoothedNormRealSecondDerivGap α t ↔ t ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (smoothedNormRealSecondDerivGap_nonneg hα t),
    ne_comm, ne_eq, smoothedNormRealSecondDerivGap_eq_zero_iff hα t]

end ScalarSmoothed

/-! ### Vector Smoothed Norm Quadratic Majorization and Hessian Calculus -/

section VectorSmoothed

variable {ι : Type*} [Fintype ι]

/-- Exact quadratic majorization excess identity for `smoothedL2Norm β` on `ι → ℝ` when `0 < β`. -/
theorem smoothedL2Norm_quad_sub_eq {β : ℝ} (hβ : 0 < β) (x₀ x : ι → ℝ) :
    smoothedL2Norm β x₀ + (1 / smoothedL2Norm β x₀) * (∑ i, (x i - x₀ i) * x₀ i) +
        (1 / (2 * smoothedL2Norm β x₀)) * (∑ i, (x i - x₀ i) ^ 2) - smoothedL2Norm β x =
      (smoothedL2Norm β x - smoothedL2Norm β x₀) ^ 2 / (2 * smoothedL2Norm β x₀) := by
  have hs₀ : smoothedL2Norm β x₀ ≠ 0 := smoothedL2Norm_ne_zero hβ x₀
  have hsq₀ : smoothedL2Norm β x₀ ^ 2 = (∑ i, (x₀ i) ^ 2) + β := sq_smoothedL2Norm hβ.le x₀
  have hsq : smoothedL2Norm β x ^ 2 = (∑ i, (x i) ^ 2) + β := sq_smoothedL2Norm hβ.le x
  set s₁ : ℝ := ∑ i, (x i - x₀ i) * x₀ i
  set s₂ : ℝ := ∑ i, (x i - x₀ i) ^ 2
  have hsum : 2 * s₁ + s₂ = (∑ i, (x i) ^ 2) - ∑ i, (x₀ i) ^ 2 := by
    dsimp [s₁, s₂]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  field_simp [hs₀]
  nlinarith [hsq₀, hsq, hsum]

/-- Global quadratic majorization inequality for `smoothedL2Norm β` anchored at any `x₀ : ι → ℝ`
when `0 < β`. -/
theorem smoothedL2Norm_le_quad {β : ℝ} (hβ : 0 < β) (x₀ x : ι → ℝ) :
    smoothedL2Norm β x ≤
      smoothedL2Norm β x₀ + (1 / smoothedL2Norm β x₀) * (∑ i, (x i - x₀ i) * x₀ i) +
        (1 / (2 * smoothedL2Norm β x₀)) * (∑ i, (x i - x₀ i) ^ 2) := by
  have hpos : 0 < smoothedL2Norm β x₀ := smoothedL2Norm_pos hβ x₀
  have hnonneg :
      0 ≤ (smoothedL2Norm β x - smoothedL2Norm β x₀) ^ 2 / (2 * smoothedL2Norm β x₀) := by
    positivity
  linarith [smoothedL2Norm_quad_sub_eq hβ x₀ x]

/-- Equality characterization in the vector quadratic majorization inequality when `0 < β`:
equality holds if and only if `∑ i, (x i)^2 = ∑ i, (x₀ i)^2`. -/
theorem smoothedL2Norm_eq_quad_iff {β : ℝ} (hβ : 0 < β) (x₀ x : ι → ℝ) :
    smoothedL2Norm β x =
        smoothedL2Norm β x₀ + (1 / smoothedL2Norm β x₀) * (∑ i, (x i - x₀ i) * x₀ i) +
          (1 / (2 * smoothedL2Norm β x₀)) * (∑ i, (x i - x₀ i) ^ 2) ↔
      ∑ i, (x i) ^ 2 = ∑ i, (x₀ i) ^ 2 := by
  have hpos : 0 < smoothedL2Norm β x₀ := smoothedL2Norm_pos hβ x₀
  have hdiff := smoothedL2Norm_quad_sub_eq hβ x₀ x
  constructor
  · intro heq
    have hzero :
        (smoothedL2Norm β x - smoothedL2Norm β x₀) ^ 2 / (2 * smoothedL2Norm β x₀) = 0 := by
      linarith
    have hsq0 : (smoothedL2Norm β x - smoothedL2Norm β x₀) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right (by positivity)
    have hsn : smoothedL2Norm β x = smoothedL2Norm β x₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have := congrArg (· ^ 2) hsn
    rw [sq_smoothedL2Norm hβ.le x, sq_smoothedL2Norm hβ.le x₀] at this
    linarith
  · intro hsum
    have hsn : smoothedL2Norm β x = smoothedL2Norm β x₀ := by
      rw [smoothedL2Norm_def, smoothedL2Norm_def, hsum]
    rw [hsn, sub_self, zero_pow two_ne_zero, zero_div] at hdiff
    linarith

section Hessian

variable [DecidableEq ι]

/-- The Hessian matrix of `smoothedL2Norm β` at `x : ι → ℝ`:
`(√(‖x‖^2 + β))⁻¹ I - (√(‖x‖^2 + β))⁻³ x xᵀ`. -/
noncomputable def smoothedNormHessMatrix (β : ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  (smoothedL2Norm β x)⁻¹ • (1 : Matrix ι ι ℝ) -
    ((smoothedL2Norm β x) ^ 3)⁻¹ • Matrix.of (fun i j ↦ x i * x j)

theorem smoothedNormHessMatrix_def (β : ℝ) (x : ι → ℝ) :
    smoothedNormHessMatrix β x =
      (smoothedL2Norm β x)⁻¹ • (1 : Matrix ι ι ℝ) -
        ((smoothedL2Norm β x) ^ 3)⁻¹ • Matrix.of (fun i j ↦ x i * x j) := by rfl

@[simp, grind =]
theorem smoothedNormHessMatrix_apply (β : ℝ) (x : ι → ℝ) (i j : ι) :
    smoothedNormHessMatrix β x i j =
      (if i = j then (smoothedL2Norm β x)⁻¹ else 0) -
        ((smoothedL2Norm β x) ^ 3)⁻¹ * (x i * x j) := by
  rw [smoothedNormHessMatrix_def]
  by_cases h : i = j <;> simp [h]

@[simp, grind =]
theorem smoothedNormHessMatrix_zero_right (β : ℝ) :
    smoothedNormHessMatrix β (0 : ι → ℝ) = (Real.sqrt β)⁻¹ • (1 : Matrix ι ι ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [h]

@[simp, grind =]
theorem smoothedNormHessMatrix_neg (β : ℝ) (x : ι → ℝ) :
    smoothedNormHessMatrix β (-x) = smoothedNormHessMatrix β x := by
  ext i j
  simp

/-- Second Fréchet derivative of `Optimization.smoothedNorm β` on `EuclideanSpace ℝ ι`:
`HasFDerivAt (gradient (smoothedNorm β))` is represented by `smoothedNormHessMatrix β`. -/
theorem hasFDerivAt_gradient_smoothedNorm {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (gradient (smoothedNorm β))
      ((smoothedNormHessMatrix β (fun i ↦ x i)).toEuclideanLin.toContinuousLinearMap) x := by
  have hgrad_eq : gradient (smoothedNorm β) =
      fun y : EuclideanSpace ℝ ι ↦ (smoothedNorm β y)⁻¹ • y :=
    funext (gradient_smoothedNorm hβ)
  rw [hgrad_eq]
  have hf := hasFDerivAt_smoothedNorm hβ x
  have hne : smoothedNorm β x ≠ 0 := (smoothedNorm_pos hβ x).ne'
  have hinv :
      HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (smoothedNorm β y)⁻¹)
        (-(smoothedNorm β x ^ 2)⁻¹ •
          innerSL ℝ ((Real.sqrt (β + ‖x‖ ^ 2))⁻¹ • x)) x :=
    (hasDerivAt_inv hne).comp_hasFDerivAt x hf
  have hsmul := hinv.fun_smul (hasFDerivAt_id x)
  have hclm :
      (smoothedNorm β x)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
          (-(smoothedNorm β x ^ 2)⁻¹ •
            innerSL ℝ ((Real.sqrt (β + ‖x‖ ^ 2))⁻¹ • x)).smulRight x =
        (smoothedNormHessMatrix β (fun i ↦ x i)).toEuclideanLin.toContinuousLinearMap := by
    ext v i
    have hs : smoothedNorm β x = smoothedL2Norm β (fun j ↦ x j) := rfl
    have hsqrt_eq : Real.sqrt (β + ‖x‖ ^ 2) = smoothedL2Norm β (fun j ↦ x j) := rfl
    have hinner :
        ⟪(Real.sqrt (β + ‖x‖ ^ 2))⁻¹ • x, v⟫ =
          (smoothedL2Norm β (fun j ↦ x j))⁻¹ * ∑ j, x j * v j := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsqrt_eq]
      simp [mul_comm, mul_assoc]
    have hmul :
        (smoothedNormHessMatrix β (fun j ↦ x j) *ᵥ fun j ↦ v j) i =
          (smoothedL2Norm β (fun j ↦ x j))⁻¹ * v i -
            ((smoothedL2Norm β (fun j ↦ x j)) ^ 3)⁻¹ * (x i * ∑ j, x j * v j) := by
      simp only [Matrix.mulVec, dotProduct, smoothedNormHessMatrix_apply, sub_mul,
        Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
    change (smoothedNorm β x)⁻¹ * v i +
        (-(smoothedNorm β x ^ 2)⁻¹ * ⟪(Real.sqrt (β + ‖x‖ ^ 2))⁻¹ • x, v⟫) * x i =
      (smoothedNormHessMatrix β (fun j ↦ x j) *ᵥ fun j ↦ v j) i
    rw [hmul, hinner, hs]
    have hsn : smoothedL2Norm β (fun j ↦ x j) ≠ 0 := smoothedL2Norm_ne_zero hβ _
    field_simp [hsn]
    ring
  rw [← hclm]
  exact hsmul

/-- The smoothed norm Hessian matrix `smoothedNormHessMatrix β x` is symmetric. -/
theorem isSymm_smoothedNormHessMatrix (β : ℝ) (x : ι → ℝ) :
    (smoothedNormHessMatrix β x).IsSymm := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', mul_comm]

/-- Quadratic-form expansion for `smoothedNormHessMatrix β x`. -/
theorem dotProduct_smoothedNormHessMatrix_mulVec (β : ℝ) (x v : ι → ℝ) :
    dotProduct v (smoothedNormHessMatrix β x *ᵥ v) =
      (smoothedL2Norm β x)⁻¹ * (∑ i, (v i) ^ 2) -
        ((smoothedL2Norm β x) ^ 3)⁻¹ * (∑ i, x i * v i) ^ 2 := by
  have hmul : ∀ i,
      (smoothedNormHessMatrix β x *ᵥ v) i =
        (smoothedL2Norm β x)⁻¹ * v i -
          ((smoothedL2Norm β x) ^ 3)⁻¹ * (x i * ∑ j, x j * v j) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, smoothedNormHessMatrix_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp only [dotProduct, hmul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · calc
      ∑ i, v i * (((smoothedL2Norm β x) ^ 3)⁻¹ * (x i * ∑ j, x j * v j))
          = ((smoothedL2Norm β x) ^ 3)⁻¹ * (∑ i, x i * v i) * (∑ j, x j * v j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ((smoothedL2Norm β x) ^ 3)⁻¹ * (∑ i, x i * v i) ^ 2 := by ring

/-- For `0 < β`, the Hessian matrix `smoothedNormHessMatrix β x` is positive definite at every
`x : ι → ℝ`. -/
theorem posDef_smoothedNormHessMatrix {β : ℝ} (hβ : 0 < β) (x : ι → ℝ) :
    (smoothedNormHessMatrix β x).PosDef := by
  have hHerm : (smoothedNormHessMatrix β x).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isSymm_smoothedNormHessMatrix β x).eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  simp only [star_trivial, dotProduct_smoothedNormHessMatrix_mulVec]
  have hs : 0 < smoothedL2Norm β x := smoothedL2Norm_pos hβ x
  have hsq : smoothedL2Norm β x ^ 2 = (∑ i, (x i) ^ 2) + β := sq_smoothedL2Norm hβ.le x
  have hcs : (∑ i, x i * v i) ^ 2 ≤ (∑ i, (x i) ^ 2) * (∑ i, (v i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x v
  have hv_pos : 0 < ∑ i, (v i) ^ 2 := by
    have hex : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hnum : 0 < smoothedL2Norm β x ^ 2 * (∑ i, (v i) ^ 2) - (∑ i, x i * v i) ^ 2 := by
    rw [hsq]
    nlinarith [hcs, mul_pos hβ hv_pos]
  have hval :
      (smoothedL2Norm β x)⁻¹ * (∑ i, (v i) ^ 2) -
          ((smoothedL2Norm β x) ^ 3)⁻¹ * (∑ i, x i * v i) ^ 2 =
        (smoothedL2Norm β x ^ 2 * (∑ i, (v i) ^ 2) - (∑ i, x i * v i) ^ 2) /
          smoothedL2Norm β x ^ 3 := by
    field_simp [hs.ne']
  rw [hval]
  exact div_pos hnum (pow_pos hs 3)

end Hessian

end VectorSmoothed

/-! ### Hessian-Difference Sharpness Theorems -/

section HessianSharpness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The difference between the constant quadratic-majorizer Hessian `(smoothedL2Norm β x₀)⁻¹ I`
anchored at `x₀` and the true smoothed-norm Hessian `smoothedNormHessMatrix β x`. -/
noncomputable def surrogateHessDiff (β : ℝ) (x₀ x : ι → ℝ) : Matrix ι ι ℝ :=
  (smoothedL2Norm β x₀)⁻¹ • (1 : Matrix ι ι ℝ) - smoothedNormHessMatrix β x

theorem surrogateHessDiff_def (β : ℝ) (x₀ x : ι → ℝ) :
    surrogateHessDiff β x₀ x =
      (smoothedL2Norm β x₀)⁻¹ • (1 : Matrix ι ι ℝ) - smoothedNormHessMatrix β x := by rfl

@[simp, grind =]
theorem surrogateHessDiff_apply (β : ℝ) (x₀ x : ι → ℝ) (i j : ι) :
    surrogateHessDiff β x₀ x i j =
      (if i = j then (smoothedL2Norm β x₀)⁻¹ - (smoothedL2Norm β x)⁻¹ else 0) +
        ((smoothedL2Norm β x) ^ 3)⁻¹ * (x i * x j) := by
  rw [surrogateHessDiff_def]
  by_cases h : i = j
  · simp [h]
    ring
  · simp [h]

/-- At the anchor point `x = x₀`, the Hessian difference reduces to the rank-at-most-one matrix
`((smoothedL2Norm β x₀) ^ 3)⁻¹ • (x₀ x₀ᵀ)`. -/
theorem surrogateHessDiff_self (β : ℝ) (x₀ : ι → ℝ) :
    surrogateHessDiff β x₀ x₀ =
      ((smoothedL2Norm β x₀) ^ 3)⁻¹ • Matrix.of (fun i j ↦ x₀ i * x₀ j) := by
  rw [surrogateHessDiff_def, smoothedNormHessMatrix_def, sub_sub_cancel]

/-- At `x = 0`, the Hessian difference is a scalar multiple of the identity matrix. -/
theorem surrogateHessDiff_zero_right (β : ℝ) (x₀ : ι → ℝ) :
    surrogateHessDiff β x₀ 0 =
      ((smoothedL2Norm β x₀)⁻¹ - (Real.sqrt β)⁻¹) • (1 : Matrix ι ι ℝ) := by
  rw [surrogateHessDiff_def, smoothedNormHessMatrix_zero_right, sub_smul]

/-- For `0 < β`, the Hessian difference at the anchor point `x = x₀` is positive semidefinite. -/
theorem posSemidef_surrogateHessDiff_self {β : ℝ} (hβ : 0 < β) (x₀ : ι → ℝ) :
    (surrogateHessDiff β x₀ x₀).PosSemidef := by
  have hHerm : (surrogateHessDiff β x₀ x₀).IsHermitian := by
    rw [surrogateHessDiff_self]
    ext i j
    simp [mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  rw [surrogateHessDiff_self]
  have hquad :
      dotProduct v
          ((((smoothedL2Norm β x₀) ^ 3)⁻¹ • Matrix.of (fun i j ↦ x₀ i * x₀ j)) *ᵥ v) =
        ((smoothedL2Norm β x₀) ^ 3)⁻¹ * (∑ i, x₀ i * v i) ^ 2 := by
    have hmul : ∀ i,
        ((((smoothedL2Norm β x₀) ^ 3)⁻¹ • Matrix.of (fun a b ↦ x₀ a * x₀ b)) *ᵥ v) i =
          ((smoothedL2Norm β x₀) ^ 3)⁻¹ * (x₀ i * ∑ j, x₀ j * v j) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp only [dotProduct, hmul]
    calc
      ∑ i, v i * (((smoothedL2Norm β x₀) ^ 3)⁻¹ * (x₀ i * ∑ j, x₀ j * v j))
          = ((smoothedL2Norm β x₀) ^ 3)⁻¹ * (∑ i, x₀ i * v i) * (∑ j, x₀ j * v j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ((smoothedL2Norm β x₀) ^ 3)⁻¹ * (∑ i, x₀ i * v i) ^ 2 := by ring
  simp only [star_trivial, hquad]
  have hs : 0 < smoothedL2Norm β x₀ := smoothedL2Norm_pos hβ x₀
  positivity

/-- Sharpness of positive semidefiniteness at the anchor point: when `0 < β` and
`2 ≤ Fintype.card ι`, `surrogateHessDiff β x₀ x₀` is never positive definite because it has rank
at most one. -/
theorem not_posDef_surrogateHessDiff_self_of_two_le_card {β : ℝ} (hβ : 0 < β)
    (hcard : 2 ≤ Fintype.card ι) (x₀ : ι → ℝ) :
    ¬ (surrogateHessDiff β x₀ x₀).PosDef := by
  rw [(posSemidef_surrogateHessDiff_self hβ x₀).posDef_iff_mulVec_injective]
  intro hinj
  have hlt : 1 < Fintype.card ι := lt_of_lt_of_le one_lt_two hcard
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hlt
  have hker : ∃ v : ι → ℝ, v ≠ 0 ∧ ∑ j, x₀ j * v j = 0 := by
    by_cases ha : x₀ a = 0
    · refine ⟨Pi.single a 1, ?_, ?_⟩
      · intro h0
        have := congrFun h0 a
        simp at this
      · simp [Pi.single_apply, ha]
    · refine ⟨fun j ↦ if j = a then x₀ b else if j = b then -x₀ a else 0, ?_, ?_⟩
      · intro h0
        have := congrFun h0 b
        simp [Ne.symm hab, ha] at this
      · have hsplit :
            (∑ j, x₀ j * (if j = a then x₀ b else if j = b then -x₀ a else 0)) =
              (∑ j, if j = a then x₀ a * x₀ b else 0) +
                ∑ j, if j = b then -(x₀ b * x₀ a) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hja : j = a
          · subst hja; simp [hab]
          · by_cases hjb : j = b
            · subst hjb; simp [Ne.symm hab]
            · simp [hja, hjb]
        rw [hsplit]
        simp [mul_comm]
  obtain ⟨v, hv_ne, hv_sum⟩ := hker
  have hmv : surrogateHessDiff β x₀ x₀ *ᵥ v = 0 := by
    rw [surrogateHessDiff_self]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Pi.zero_apply]
    have hfac :
        (∑ j, ((smoothedL2Norm β x₀) ^ 3)⁻¹ * (x₀ i * x₀ j) * v j) =
          ((smoothedL2Norm β x₀) ^ 3)⁻¹ * x₀ i * ∑ j, x₀ j * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfac, hv_sum, mul_zero]
  exact hv_ne (hinj (by rw [hmv, Matrix.mulVec_zero]))

/-- Sharpness at the origin: for `0 < β` on any nonempty finite index type `ι`,
`surrogateHessDiff β 0 0` vanishes identically and is therefore not positive definite. -/
theorem not_posDef_surrogateHessDiff_self_zero [Nonempty ι] {β : ℝ} (hβ : 0 < β) :
    ¬ (surrogateHessDiff β (0 : ι → ℝ) 0).PosDef := by
  rw [(posSemidef_surrogateHessDiff_self hβ 0).posDef_iff_mulVec_injective]
  intro hinj
  have hzero : surrogateHessDiff β (0 : ι → ℝ) 0 = 0 := by
    rw [surrogateHessDiff_zero_right, smoothedL2Norm_zero_right, sub_self, zero_smul]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : (Pi.single i₀ (1 : ℝ) : ι → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 i₀
    simp at this
  exact hne (hinj (by rw [hzero, Matrix.zero_mulVec, Matrix.zero_mulVec]))

/-- Off-anchor sharpness: when `0 < β` and `x₀ ≠ 0`, the Hessian difference evaluated at `x = 0`
is a strictly negative scalar multiple of the identity and is not positive semidefinite. -/
theorem not_posSemidef_surrogateHessDiff_zero_of_ne_zero {β : ℝ} (hβ : 0 < β)
    {x₀ : ι → ℝ} (hx₀ : x₀ ≠ 0) :
    ¬ (surrogateHessDiff β x₀ 0).PosSemidef := by
  intro hpsd
  have hnonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x₀
  rw [surrogateHessDiff_zero_right] at hnonneg
  have hquad :
      dotProduct (star x₀)
          ((((smoothedL2Norm β x₀)⁻¹ - (Real.sqrt β)⁻¹) • (1 : Matrix ι ι ℝ)) *ᵥ x₀) =
        ((smoothedL2Norm β x₀)⁻¹ - (Real.sqrt β)⁻¹) * ∑ i, (x₀ i) ^ 2 := by
    simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hquad] at hnonneg
  have hx₀_pos : 0 < ∑ i, (x₀ i) ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx₀
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (x₀ i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hlt : Real.sqrt β < smoothedL2Norm β x₀ := by
    rw [smoothedL2Norm_def]
    exact Real.sqrt_lt_sqrt hβ.le (by linarith)
  have hcoeff_neg : (smoothedL2Norm β x₀)⁻¹ - (Real.sqrt β)⁻¹ < 0 :=
    sub_neg.mpr (inv_strictAnti₀ hsqrt_pos hlt)
  have hneg : ((smoothedL2Norm β x₀)⁻¹ - (Real.sqrt β)⁻¹) * (∑ i, (x₀ i) ^ 2) < 0 :=
    mul_neg_of_neg_of_pos hcoeff_neg hx₀_pos
  linarith

end HessianSharpness

end PaperLib.Optimization
