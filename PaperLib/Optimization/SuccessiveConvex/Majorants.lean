module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# First-Order Convex Majorants and Perspective Convexity for Successive Convex Approximation

Reusable first-order convex majorization inequalities, tightness identities, and
perspective convexity results over `ℝ`, `RCLike` inner product spaces, and complex Euclidean spaces
for successive convex approximation (SCA):

1. **Power majorants (`powerMajorant`)**: tangent majorant `(c - 1) * x₀ ^ c - c * x₀ ^ (c - 1) * x`
   for `x ↦ -(x ^ c)` when `1 < c ∨ c < 0`, global majorization `neg_rpow_le_powerMajorant` with
   equality iff `x = x₀`, reciprocal negative-affine bound `inv_powerMajorant_le_neg_rpow` for
   `1 < c` on the negative-surrogate domain, and convexity `convexOn_neg_inv_powerMajorant` of
   `x ↦ -(powerMajorant x x₀ c)⁻¹`.
2. **Negative squared-norm majorants (`negNormSqMajorant`)**: tangent majorant
   `2 * RCLike.re ⟪c - x₀, x - x₀⟫_𝕜 - ‖x₀ - c‖ ^ 2` for `x ↦ -(‖x - c‖ ^ 2)` on any real or
   complex inner product space, exact residual identity `neg_norm_sub_sq_eq`, global majorization
   `neg_norm_sub_sq_le`, equality iff `x = x₀`, and global convexity.
3. **Positive and negative bilinear majorants (`posBilinearMajorant`, `negBilinearMajorant`)**:
   separable quadratic majorants `((y₀ / x₀) * x ^ 2 + (x₀ / y₀) * y ^ 2) / 2` for `x * y`
   (`0 < x₀, 0 < y₀`) and `(x - y) ^ 2 / 4 + (x₀ + y₀) ^ 2 / 4 - (x₀ + y₀) * (x + y) / 2` for
   `-(x * y)`, exact equality characterizations (`y₀ * x = x₀ * y` and `x + y = x₀ + y₀`), and
   joint convexity on `ℝ × ℝ`.
4. **Quadratic-over-linear majorants (`quadOverLinMajorant`, `quadOverLinMatrixMajorant`)**:
   tangent majorant `(RCLike.re ⟪x₀, C x₀⟫_𝕜 / y₀ ^ 2) * y - 2 * RCLike.re ⟪x₀, C x⟫_𝕜 / y₀` for
   `-(RCLike.re ⟪x, C x⟫_𝕜 / y)` when `C` is symmetric and positive semidefinite, joint perspective
   convexity `convexOn_re_inner_div` on `Set.univ ×ˢ Set.Ioi 0`, global convexity of the majorant,
   and specialization `quadOverLinMatrixMajorant` to `Matrix (Fin n) (Fin n) ℂ` with
   `Matrix.PosSemidef` on `EuclideanSpace ℂ (Fin n)`.
5. **Logarithmic tangent majorants (`logLinearMajorant`)**: tangent majorant
   `Real.log u₀ + (u - u₀) / u₀` for `Real.log u` (`0 < u₀`), global majorization
   `log_le_logLinearMajorant` with equality iff `u = u₀`, and global convexity.
6. **Sharpness counterexamples**: concrete counterexamples demonstrating failure of
   quadratic-over-linear majorization when `C` is not positive semidefinite or not symmetric over
   `ℝ`, and failure of power majorization for `0 < c < 1`.

## Main declarations

- **Power majorants**: `Optimization.powerMajorant`, `Optimization.powerMajorant_def`,
  `Optimization.powerMajorant_apply`, `Optimization.powerMajorant_self`,
  `Optimization.strictConvexOn_rpow_Ioi`, `Optimization.convexOn_rpow_Ioi`,
  `Optimization.neg_rpow_le_powerMajorant`, `Optimization.neg_rpow_eq_powerMajorant_iff`,
  `Optimization.convexOn_powerMajorant`, `Optimization.inv_powerMajorant_le_neg_rpow`,
  `Optimization.self_mem_neg_powerMajorant_domain`, `Optimization.convexOn_neg_inv_powerMajorant`.
- **Negative squared-norm majorants**: `Optimization.negNormSqMajorant`,
  `Optimization.negNormSqMajorant_def`, `Optimization.negNormSqMajorant_apply`,
  `Optimization.negNormSqMajorant_self`, `Optimization.neg_norm_sub_sq_eq`,
  `Optimization.neg_norm_sub_sq_le`, `Optimization.neg_norm_sub_sq_eq_iff`,
  `Optimization.convexOn_negNormSqMajorant`.
- **Bilinear majorants**: `Optimization.posBilinearMajorant`,
  `Optimization.posBilinearMajorant_def`, `Optimization.posBilinearMajorant_apply`,
  `Optimization.posBilinearMajorant_self`, `Optimization.mul_le_posBilinearMajorant`,
  `Optimization.mul_eq_posBilinearMajorant_iff`, `Optimization.convexOn_posBilinearMajorant`,
  `Optimization.negBilinearMajorant`, `Optimization.negBilinearMajorant_def`,
  `Optimization.negBilinearMajorant_apply`, `Optimization.negBilinearMajorant_self`,
  `Optimization.neg_mul_le_negBilinearMajorant`, `Optimization.neg_mul_eq_negBilinearMajorant_iff`,
  `Optimization.convexOn_negBilinearMajorant`.
- **Quadratic-over-linear majorants**: `Optimization.quadOverLinMajorant`,
  `Optimization.quadOverLinMajorant_def`, `Optimization.quadOverLinMajorant_apply`,
  `Optimization.quadOverLinMajorant_self`, `Optimization.neg_re_inner_div_le_quadOverLinMajorant`,
  `Optimization.convexOn_re_inner_div`, `Optimization.convexOn_quadOverLinMajorant`,
  `Optimization.quadOverLinMatrixMajorant`, `Optimization.quadOverLinMatrixMajorant_def`,
  `Optimization.quadOverLinMatrixMajorant_apply`,
  `Optimization.quadOverLinMatrixMajorant_eq_dotProduct`,
  `Optimization.quadOverLinMatrixMajorant_self`,
  `Optimization.neg_re_dotProduct_div_le_quadOverLinMatrixMajorant`,
  `Optimization.convexOn_re_dotProduct_div`, `Optimization.convexOn_quadOverLinMatrixMajorant`.
- **Logarithmic majorants**: `Optimization.logLinearMajorant`,
  `Optimization.logLinearMajorant_def`, `Optimization.logLinearMajorant_apply`,
  `Optimization.logLinearMajorant_self`, `Optimization.log_le_logLinearMajorant`,
  `Optimization.log_eq_logLinearMajorant_iff`, `Optimization.convexOn_logLinearMajorant`.
- **Counterexamples**: `Optimization.quadOverLin_not_psd_counterexample`,
  `Optimization.quadOverLin_not_symm_counterexample`,
  `Optimization.powerMajorant_exponent_counterexample`.
-/

public section

open scoped InnerProductSpace ComplexOrder Matrix

namespace Optimization

private lemma convex_combo_sq_sub {a b u v : ℝ} (hab : a + b = 1) :
    (a * u + b * v) ^ 2 = a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 := by
  have ha : a ^ 2 = a - a * b := by linear_combination a * hab
  have hb : b ^ 2 = b - a * b := by linear_combination b * hab
  calc (a * u + b * v) ^ 2
      = a ^ 2 * u ^ 2 + 2 * a * b * u * v + b ^ 2 * v ^ 2 := by ring
    _ = (a - a * b) * u ^ 2 + 2 * a * b * u * v + (b - a * b) * v ^ 2 := by rw [ha, hb]
    _ = a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 := by ring

/-! ### 1. Power majorants -/

section PowerMajorant

/-- First-order tangent majorant `(c - 1) * x₀ ^ c - c * x₀ ^ (c - 1) * x` for `x ↦ -(x ^ c)`
around `x₀`. -/
@[expose] noncomputable def powerMajorant (x x₀ c : ℝ) : ℝ :=
  (c - 1) * x₀ ^ c - c * x₀ ^ (c - 1) * x

lemma powerMajorant_def (x x₀ c : ℝ) :
    powerMajorant x x₀ c = (c - 1) * x₀ ^ c - c * x₀ ^ (c - 1) * x := rfl

lemma powerMajorant_apply (x x₀ c : ℝ) :
    powerMajorant x x₀ c = (c - 1) * x₀ ^ c - c * x₀ ^ (c - 1) * x := rfl

/-- Tightness of `powerMajorant` at `x = x₀` for `0 < x₀`. -/
theorem powerMajorant_self {x₀ : ℝ} (hx₀ : 0 < x₀) (c : ℝ) :
    powerMajorant x₀ x₀ c = -(x₀ ^ c) := by
  rw [powerMajorant_apply]
  have hpow : x₀ ^ (c - 1) * x₀ = x₀ ^ c := by
    rw [← Real.rpow_add_one hx₀.ne', sub_add_cancel]
  rw [mul_assoc, hpow]
  ring

/-- Strict convexity of `x ↦ x ^ c` on `(0, ∞)` when `1 < c` or `c < 0`. -/
theorem strictConvexOn_rpow_Ioi {c : ℝ} (hc : 1 < c ∨ c < 0) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ c) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi (0 : ℝ))
    (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)) fun x hx ↦ ?_
  rw [Set.mem_Ioi] at hx
  rw [Real.iter_deriv_rpow_const c x 2]
  have hpoch : (descPochhammer ℝ 2).eval c = c * (c - 1) := by
    simp [descPochhammer_succ_right]
  rw [hpoch]
  have hcoeff : 0 < c * (c - 1) := by
    rcases hc with hc | hc
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg hc (by linarith)
  exact mul_pos hcoeff (Real.rpow_pos_of_pos hx (c - 2))

/-- Convexity of `x ↦ x ^ c` on `(0, ∞)` when `1 < c` or `c < 0`. -/
theorem convexOn_rpow_Ioi {c : ℝ} (hc : 1 < c ∨ c < 0) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ c) :=
  (strictConvexOn_rpow_Ioi hc).convexOn

private lemma neg_rpow_lt_powerMajorant_of_ne {x x₀ c : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀)
    (hc : 1 < c ∨ c < 0) (hne : x ≠ x₀) :
    -(x ^ c) < powerMajorant x x₀ c := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ c) (c * x₀ ^ (c - 1)) x₀ :=
    Real.hasDerivAt_rpow_const (Or.inl hx₀.ne')
  have hpow : x₀ ^ (c - 1) * x₀ = x₀ ^ c := by
    rw [← Real.rpow_add_one hx₀.ne', sub_add_cancel]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hslope := (strictConvexOn_rpow_Ioi hc).slope_lt_of_hasDerivAt hx hx₀ hlt hderiv
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hslope
    have hexp : c * x₀ ^ (c - 1) * (x₀ - x) = powerMajorant x x₀ c + x₀ ^ c := by
      rw [powerMajorant_apply]
      calc c * x₀ ^ (c - 1) * (x₀ - x)
          = c * (x₀ ^ (c - 1) * x₀) - c * x₀ ^ (c - 1) * x := by ring
        _ = c * x₀ ^ c - c * x₀ ^ (c - 1) * x := by rw [hpow]
        _ = (c - 1) * x₀ ^ c - c * x₀ ^ (c - 1) * x + x₀ ^ c := by ring
    linarith
  · have hslope := (strictConvexOn_rpow_Ioi hc).lt_slope_of_hasDerivAt hx₀ hx hgt hderiv
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hslope
    have hexp : c * x₀ ^ (c - 1) * (x - x₀) = -powerMajorant x x₀ c - x₀ ^ c := by
      rw [powerMajorant_apply]
      calc c * x₀ ^ (c - 1) * (x - x₀)
          = c * x₀ ^ (c - 1) * x - c * (x₀ ^ (c - 1) * x₀) := by ring
        _ = c * x₀ ^ (c - 1) * x - c * x₀ ^ c := by rw [hpow]
        _ = -((c - 1) * x₀ ^ c - c * x₀ ^ (c - 1) * x) - x₀ ^ c := by ring
    linarith

/-- Global power majorization: `-(x ^ c) ≤ powerMajorant x x₀ c` for `0 < x`, `0 < x₀`, and
`1 < c ∨ c < 0`. -/
theorem neg_rpow_le_powerMajorant {x x₀ c : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀)
    (hc : 1 < c ∨ c < 0) :
    -(x ^ c) ≤ powerMajorant x x₀ c := by
  by_cases hne : x = x₀
  · subst hne
    rw [powerMajorant_self hx₀]
  · exact (neg_rpow_lt_powerMajorant_of_ne hx hx₀ hc hne).le

/-- Exact equality characterization for `powerMajorant`: equality holds iff `x = x₀`. -/
theorem neg_rpow_eq_powerMajorant_iff {x x₀ c : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀)
    (hc : 1 < c ∨ c < 0) :
    -(x ^ c) = powerMajorant x x₀ c ↔ x = x₀ := by
  constructor
  · intro heq
    by_contra hne
    exact (neg_rpow_lt_powerMajorant_of_ne hx hx₀ hc hne).ne heq
  · rintro rfl
    exact (powerMajorant_self hx₀ c).symm

/-- Global convexity of `x ↦ powerMajorant x x₀ c` on `ℝ`. -/
theorem convexOn_powerMajorant (x₀ c : ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ powerMajorant x x₀ c) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [powerMajorant_apply, smul_eq_mul]
  calc (c - 1) * x₀ ^ c - c * x₀ ^ (c - 1) * (a * x + b * y)
      = (a + b) * ((c - 1) * x₀ ^ c) - c * x₀ ^ (c - 1) * (a * x + b * y) := by
        rw [hab, one_mul]
    _ = a * ((c - 1) * x₀ ^ c - c * x₀ ^ (c - 1) * x) +
          b * ((c - 1) * x₀ ^ c - c * x₀ ^ (c - 1) * y) := by ring

/-- Reciprocal negative-power bound: for `0 < x`, `0 < x₀`, `1 < c`, and
`powerMajorant x x₀ c < 0`, `(powerMajorant x x₀ c)⁻¹ ≤ -(x ^ (-c))`. -/
theorem inv_powerMajorant_le_neg_rpow {x x₀ c : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) (hc : 1 < c)
    (hneg : powerMajorant x x₀ c < 0) :
    (powerMajorant x x₀ c)⁻¹ ≤ -(x ^ (-c)) := by
  have hle : -(x ^ c) ≤ powerMajorant x x₀ c := neg_rpow_le_powerMajorant hx hx₀ (Or.inl hc)
  have hpos : 0 < -powerMajorant x x₀ c := neg_pos.mpr hneg
  have hle' : -powerMajorant x x₀ c ≤ x ^ c := neg_le.mp hle
  have hinv : (x ^ c)⁻¹ ≤ (-powerMajorant x x₀ c)⁻¹ := inv_anti₀ hpos hle'
  rw [inv_neg, le_neg] at hinv
  rwa [Real.rpow_neg hx.le c]

/-- The expansion point `x₀` belongs to `{x : ℝ | 0 < x ∧ powerMajorant x x₀ c < 0}` whenever
`0 < x₀`. -/
theorem self_mem_neg_powerMajorant_domain {x₀ : ℝ} (hx₀ : 0 < x₀) (c : ℝ) :
    x₀ ∈ {x : ℝ | 0 < x ∧ powerMajorant x x₀ c < 0} := by
  refine ⟨hx₀, ?_⟩
  rw [powerMajorant_self hx₀]
  exact neg_neg_of_pos (Real.rpow_pos_of_pos hx₀ c)

/-- Convexity of `x ↦ -(powerMajorant x x₀ c)⁻¹` on `{x : ℝ | 0 < x ∧ powerMajorant x x₀ c < 0}`. -/
theorem convexOn_neg_inv_powerMajorant (x₀ c : ℝ) :
    ConvexOn ℝ {x : ℝ | 0 < x ∧ powerMajorant x x₀ c < 0}
      (fun x ↦ -(powerMajorant x x₀ c)⁻¹) := by
  have hdom : Convex ℝ {x : ℝ | 0 < x ∧ powerMajorant x x₀ c < 0} := by
    convert (convex_Ioi (0 : ℝ)).inter ((convexOn_powerMajorant x₀ c).convex_lt 0) using 1
    ext x
    simp
  refine ⟨hdom, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hpos_x : 0 < -powerMajorant x x₀ c := neg_pos.mpr hx.2
  have hpos_y : 0 < -powerMajorant y x₀ c := neg_pos.mpr hy.2
  have haff : -powerMajorant (a * x + b * y) x₀ c =
      a * (-powerMajorant x x₀ c) + b * (-powerMajorant y x₀ c) := by
    simp only [powerMajorant_apply]
    linear_combination ((c - 1) * x₀ ^ c) * hab
  have hconv := (convexOn_zpow (-1 : ℤ)).2 hpos_x hpos_y ha hb hab
  simp only [zpow_neg_one, inv_neg, smul_eq_mul] at hconv
  rw [← haff] at hconv
  simpa only [inv_neg, smul_eq_mul] using hconv

end PowerMajorant

/-! ### 2. Negative squared-norm majorants -/

section NegNormSqMajorant

/-- First-order tangent majorant `2 * RCLike.re ⟪c - x₀, x - x₀⟫_𝕜 - ‖x₀ - c‖ ^ 2` for
`x ↦ -(‖x - c‖ ^ 2)` around `x₀`. -/
@[expose] def negNormSqMajorant {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x x₀ c : E) : ℝ :=
  2 * RCLike.re ⟪c - x₀, x - x₀⟫_𝕜 - ‖x₀ - c‖ ^ 2

lemma negNormSqMajorant_def {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x x₀ c : E) :
    negNormSqMajorant (𝕜 := 𝕜) x x₀ c =
      2 * RCLike.re ⟪c - x₀, x - x₀⟫_𝕜 - ‖x₀ - c‖ ^ 2 := rfl

lemma negNormSqMajorant_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x x₀ c : E) :
    negNormSqMajorant (𝕜 := 𝕜) x x₀ c =
      2 * RCLike.re ⟪c - x₀, x - x₀⟫_𝕜 - ‖x₀ - c‖ ^ 2 := rfl

/-- Tightness of `negNormSqMajorant` at `x = x₀`. -/
theorem negNormSqMajorant_self {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x₀ c : E) :
    negNormSqMajorant (𝕜 := 𝕜) x₀ x₀ c = -(‖x₀ - c‖ ^ 2) := by
  simp [negNormSqMajorant_apply]

/-- Exact quadratic residual identity for `negNormSqMajorant`. -/
theorem neg_norm_sub_sq_eq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x x₀ c : E) :
    -(‖x - c‖ ^ 2) = negNormSqMajorant (𝕜 := 𝕜) x x₀ c - ‖x - x₀‖ ^ 2 := by
  have hsub : x - c = (x - x₀) + (x₀ - c) := by abel
  have hnorm : ‖(x - x₀) + (x₀ - c)‖ ^ 2 =
      ‖x - x₀‖ ^ 2 + 2 * RCLike.re ⟪x - x₀, x₀ - c⟫_𝕜 + ‖x₀ - c‖ ^ 2 :=
    norm_add_sq (x - x₀) (x₀ - c)
  have hinner : RCLike.re ⟪x - x₀, x₀ - c⟫_𝕜 = -RCLike.re ⟪c - x₀, x - x₀⟫_𝕜 := by
    rw [inner_re_symm]
    have hneg : x₀ - c = -(c - x₀) := by abel
    rw [hneg, inner_neg_left, map_neg]
  rw [hsub, hnorm, hinner, negNormSqMajorant_apply]
  ring

/-- Global negative squared-norm majorization: `-(‖x - c‖ ^ 2) ≤ negNormSqMajorant x x₀ c`. -/
theorem neg_norm_sub_sq_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x x₀ c : E) :
    -(‖x - c‖ ^ 2) ≤ negNormSqMajorant (𝕜 := 𝕜) x x₀ c := by
  rw [neg_norm_sub_sq_eq (𝕜 := 𝕜) x x₀ c]
  linarith [sq_nonneg ‖x - x₀‖]

/-- Exact equality characterization for `negNormSqMajorant`: equality holds iff `x = x₀`. -/
theorem neg_norm_sub_sq_eq_iff {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (x x₀ c : E) :
    -(‖x - c‖ ^ 2) = negNormSqMajorant (𝕜 := 𝕜) x x₀ c ↔ x = x₀ := by
  rw [neg_norm_sub_sq_eq (𝕜 := 𝕜) x x₀ c]
  simp [sub_eq_self, sub_eq_zero]

/-- Global convexity of `x ↦ negNormSqMajorant x x₀ c` on `E`. -/
theorem convexOn_negNormSqMajorant {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (x₀ c : E) :
    ConvexOn ℝ Set.univ (fun x ↦ negNormSqMajorant (𝕜 := 𝕜) x x₀ c) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
  have hsub : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc (a • x + b • y) - x₀
        = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  have hre : ∀ (r : ℝ) (u : E),
      RCLike.re ⟪c - x₀, r • u⟫_𝕜 = r * RCLike.re ⟪c - x₀, u⟫_𝕜 := fun r u ↦ by
    rw [← algebraMap_smul 𝕜 r u, inner_smul_right, RCLike.algebraMap_eq_ofReal,
      RCLike.re_ofReal_mul]
  simp only [negNormSqMajorant_apply, smul_eq_mul, hsub, inner_add_right, map_add, hre]
  calc 2 * (a * RCLike.re ⟪c - x₀, x - x₀⟫_𝕜 + b * RCLike.re ⟪c - x₀, y - x₀⟫_𝕜) -
        ‖x₀ - c‖ ^ 2
      = 2 * (a * RCLike.re ⟪c - x₀, x - x₀⟫_𝕜 + b * RCLike.re ⟪c - x₀, y - x₀⟫_𝕜) -
          (a + b) * ‖x₀ - c‖ ^ 2 := by rw [hab, one_mul]
    _ = a * (2 * RCLike.re ⟪c - x₀, x - x₀⟫_𝕜 - ‖x₀ - c‖ ^ 2) +
          b * (2 * RCLike.re ⟪c - x₀, y - x₀⟫_𝕜 - ‖x₀ - c‖ ^ 2) := by ring

end NegNormSqMajorant

/-! ### 3. Positive and negative bilinear majorants -/

section BilinearMajorants

/-- Separable quadratic majorant `((y₀ / x₀) * x ^ 2 + (x₀ / y₀) * y ^ 2) / 2` for `x * y` around
`(x₀, y₀)`. -/
@[expose] noncomputable def posBilinearMajorant (x y x₀ y₀ : ℝ) : ℝ :=
  ((y₀ / x₀) * x ^ 2 + (x₀ / y₀) * y ^ 2) / 2

lemma posBilinearMajorant_def (x y x₀ y₀ : ℝ) :
    posBilinearMajorant x y x₀ y₀ = ((y₀ / x₀) * x ^ 2 + (x₀ / y₀) * y ^ 2) / 2 := rfl

lemma posBilinearMajorant_apply (x y x₀ y₀ : ℝ) :
    posBilinearMajorant x y x₀ y₀ = ((y₀ / x₀) * x ^ 2 + (x₀ / y₀) * y ^ 2) / 2 := rfl

/-- Tightness of `posBilinearMajorant` at `(x, y) = (x₀, y₀)` when `x₀ ≠ 0` and `y₀ ≠ 0`. -/
theorem posBilinearMajorant_self {x₀ y₀ : ℝ} (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0) :
    posBilinearMajorant x₀ y₀ x₀ y₀ = x₀ * y₀ := by
  rw [posBilinearMajorant_apply]
  field_simp
  ring

private lemma posBilinearMajorant_sub_mul (x y : ℝ) {x₀ y₀ : ℝ} (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0) :
    posBilinearMajorant x y x₀ y₀ - x * y = (y₀ * x - x₀ * y) ^ 2 / (2 * x₀ * y₀) := by
  rw [posBilinearMajorant_apply]
  field_simp
  ring

/-- Global positive bilinear majorization: `x * y ≤ posBilinearMajorant x y x₀ y₀` for `0 < x₀`
and `0 < y₀`. -/
theorem mul_le_posBilinearMajorant (x y : ℝ) {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    x * y ≤ posBilinearMajorant x y x₀ y₀ := by
  have hdiff := posBilinearMajorant_sub_mul x y hx₀.ne' hy₀.ne'
  have hnonneg : 0 ≤ (y₀ * x - x₀ * y) ^ 2 / (2 * x₀ * y₀) := by positivity
  linarith

/-- Exact equality characterization for `posBilinearMajorant`: equality holds iff
`y₀ * x = x₀ * y`. -/
theorem mul_eq_posBilinearMajorant_iff (x y : ℝ) {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    x * y = posBilinearMajorant x y x₀ y₀ ↔ y₀ * x = x₀ * y := by
  have hdiff := posBilinearMajorant_sub_mul x y hx₀.ne' hy₀.ne'
  have hden : 2 * x₀ * y₀ ≠ 0 := by positivity
  rw [eq_comm, ← sub_eq_zero]
  calc posBilinearMajorant x y x₀ y₀ - x * y = 0
      ↔ (y₀ * x - x₀ * y) ^ 2 / (2 * x₀ * y₀) = 0 := by rw [hdiff]
    _ ↔ (y₀ * x - x₀ * y) ^ 2 = 0 := div_eq_zero_iff.trans (or_iff_left hden)
    _ ↔ y₀ * x - x₀ * y = 0 := sq_eq_zero_iff
    _ ↔ y₀ * x = x₀ * y := sub_eq_zero

/-- Joint convexity of `(x, y) ↦ posBilinearMajorant x y x₀ y₀` on `ℝ × ℝ` for `0 < x₀` and
`0 < y₀`. -/
theorem convexOn_posBilinearMajorant {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ posBilinearMajorant p.1 p.2 x₀ y₀) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [posBilinearMajorant_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  rw [convex_combo_sq_sub hab, convex_combo_sq_sub hab]
  have hrem : 0 ≤ a * b * ((y₀ / x₀) * (p.1 - q.1) ^ 2 + (x₀ / y₀) * (p.2 - q.2) ^ 2) / 2 := by
    positivity
  linarith

/-- Convex quadratic majorant
`(x - y) ^ 2 / 4 + (x₀ + y₀) ^ 2 / 4 - (x₀ + y₀) * (x + y) / 2` for `-(x * y)` around
`(x₀, y₀)`. -/
@[expose] noncomputable def negBilinearMajorant (x y x₀ y₀ : ℝ) : ℝ :=
  (x - y) ^ 2 / 4 + (x₀ + y₀) ^ 2 / 4 - (x₀ + y₀) * (x + y) / 2

lemma negBilinearMajorant_def (x y x₀ y₀ : ℝ) :
    negBilinearMajorant x y x₀ y₀ =
      (x - y) ^ 2 / 4 + (x₀ + y₀) ^ 2 / 4 - (x₀ + y₀) * (x + y) / 2 := rfl

lemma negBilinearMajorant_apply (x y x₀ y₀ : ℝ) :
    negBilinearMajorant x y x₀ y₀ =
      (x - y) ^ 2 / 4 + (x₀ + y₀) ^ 2 / 4 - (x₀ + y₀) * (x + y) / 2 := rfl

/-- Tightness of `negBilinearMajorant` at `(x, y) = (x₀, y₀)`. -/
theorem negBilinearMajorant_self (x₀ y₀ : ℝ) :
    negBilinearMajorant x₀ y₀ x₀ y₀ = -(x₀ * y₀) := by
  rw [negBilinearMajorant_apply]
  ring

private lemma negBilinearMajorant_sub_neg_mul (x y x₀ y₀ : ℝ) :
    negBilinearMajorant x y x₀ y₀ - -(x * y) = ((x + y) - (x₀ + y₀)) ^ 2 / 4 := by
  rw [negBilinearMajorant_apply]
  ring

/-- Global negative bilinear majorization: `-(x * y) ≤ negBilinearMajorant x y x₀ y₀`. -/
theorem neg_mul_le_negBilinearMajorant (x y x₀ y₀ : ℝ) :
    -(x * y) ≤ negBilinearMajorant x y x₀ y₀ := by
  have hdiff := negBilinearMajorant_sub_neg_mul x y x₀ y₀
  linarith [sq_nonneg ((x + y) - (x₀ + y₀))]

/-- Exact equality characterization for `negBilinearMajorant`: equality holds iff
`x + y = x₀ + y₀`. -/
theorem neg_mul_eq_negBilinearMajorant_iff (x y x₀ y₀ : ℝ) :
    -(x * y) = negBilinearMajorant x y x₀ y₀ ↔ x + y = x₀ + y₀ := by
  have hdiff := negBilinearMajorant_sub_neg_mul x y x₀ y₀
  rw [eq_comm, ← sub_eq_zero]
  calc negBilinearMajorant x y x₀ y₀ - -(x * y) = 0
      ↔ ((x + y) - (x₀ + y₀)) ^ 2 / 4 = 0 := by rw [hdiff]
    _ ↔ ((x + y) - (x₀ + y₀)) ^ 2 = 0 := div_eq_zero_iff.trans (or_iff_left (by norm_num))
    _ ↔ (x + y) - (x₀ + y₀) = 0 := sq_eq_zero_iff
    _ ↔ x + y = x₀ + y₀ := sub_eq_zero

/-- Joint convexity of `(x, y) ↦ negBilinearMajorant x y x₀ y₀` on `ℝ × ℝ`. -/
theorem convexOn_negBilinearMajorant (x₀ y₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ negBilinearMajorant p.1 p.2 x₀ y₀) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [negBilinearMajorant_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have hid :
      ((a * p.1 + b * q.1 - (a * p.2 + b * q.2)) ^ 2 / 4 + (x₀ + y₀) ^ 2 / 4 -
        (x₀ + y₀) * (a * p.1 + b * q.1 + (a * p.2 + b * q.2)) / 2) =
      a * ((p.1 - p.2) ^ 2 / 4 + (x₀ + y₀) ^ 2 / 4 - (x₀ + y₀) * (p.1 + p.2) / 2) +
      b * ((q.1 - q.2) ^ 2 / 4 + (x₀ + y₀) ^ 2 / 4 - (x₀ + y₀) * (q.1 + q.2) / 2) -
      a * b * ((p.1 - p.2) - (q.1 - q.2)) ^ 2 / 4 := by
    have hsub : (a * p.1 + b * q.1) - (a * p.2 + b * q.2) =
        a * (p.1 - p.2) + b * (q.1 - q.2) := by ring
    calc (a * p.1 + b * q.1 - (a * p.2 + b * q.2)) ^ 2 / 4 + (x₀ + y₀) ^ 2 / 4 -
          (x₀ + y₀) * (a * p.1 + b * q.1 + (a * p.2 + b * q.2)) / 2
        = (a * (p.1 - p.2) + b * (q.1 - q.2)) ^ 2 / 4 + (a + b) * ((x₀ + y₀) ^ 2 / 4) -
            (x₀ + y₀) * (a * p.1 + b * q.1 + (a * p.2 + b * q.2)) / 2 := by
            rw [hsub, hab, one_mul]
      _ = _ := by
            rw [convex_combo_sq_sub hab]
            ring
  have hrem : 0 ≤ a * b * ((p.1 - p.2) - (q.1 - q.2)) ^ 2 / 4 := by positivity
  linarith

end BilinearMajorants

/-! ### 4. Quadratic-over-linear majorants and matrix specialization -/

section QuadOverLinMajorant

/-- First-order tangent majorant
`(RCLike.re ⟪x₀, C x₀⟫_𝕜 / y₀ ^ 2) * y - 2 * RCLike.re ⟪x₀, C x⟫_𝕜 / y₀` for
`-(RCLike.re ⟪x, C x⟫_𝕜 / y)` around `(x₀, y₀)`. -/
@[expose] noncomputable def quadOverLinMajorant {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (C : E →L[𝕜] E) (x x₀ : E) (y y₀ : ℝ) : ℝ :=
  (RCLike.re ⟪x₀, C x₀⟫_𝕜 / y₀ ^ 2) * y - 2 * RCLike.re ⟪x₀, C x⟫_𝕜 / y₀

lemma quadOverLinMajorant_def {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (C : E →L[𝕜] E) (x x₀ : E) (y y₀ : ℝ) :
    quadOverLinMajorant C x x₀ y y₀ =
      (RCLike.re ⟪x₀, C x₀⟫_𝕜 / y₀ ^ 2) * y - 2 * RCLike.re ⟪x₀, C x⟫_𝕜 / y₀ := rfl

lemma quadOverLinMajorant_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (C : E →L[𝕜] E) (x x₀ : E) (y y₀ : ℝ) :
    quadOverLinMajorant C x x₀ y y₀ =
      (RCLike.re ⟪x₀, C x₀⟫_𝕜 / y₀ ^ 2) * y - 2 * RCLike.re ⟪x₀, C x⟫_𝕜 / y₀ := rfl

/-- Tightness of `quadOverLinMajorant` at `(x, y) = (x₀, y₀)` when `y₀ ≠ 0`. -/
theorem quadOverLinMajorant_self {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (C : E →L[𝕜] E) (x₀ : E) {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    quadOverLinMajorant C x₀ x₀ y₀ y₀ = -(RCLike.re ⟪x₀, C x₀⟫_𝕜 / y₀) := by
  rw [quadOverLinMajorant_apply]
  field_simp
  ring

private lemma re_inner_ofReal_smul_comb {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {C : E →L[𝕜] E} (hsym : ∀ u v : E, ⟪u, C v⟫_𝕜 = ⟪C u, v⟫_𝕜)
    (r s : ℝ) (u v : E) :
    RCLike.re ⟪(r : 𝕜) • u + (s : 𝕜) • v, C ((r : 𝕜) • u + (s : 𝕜) • v)⟫_𝕜 =
      r ^ 2 * RCLike.re ⟪u, C u⟫_𝕜 + 2 * r * s * RCLike.re ⟪u, C v⟫_𝕜 +
        s ^ 2 * RCLike.re ⟪v, C v⟫_𝕜 := by
  have hvu : RCLike.re ⟪v, C u⟫_𝕜 = RCLike.re ⟪u, C v⟫_𝕜 := by
    rw [inner_re_symm, hsym u v]
  rw [map_add, map_smul, map_smul]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal, mul_add, map_add]
  have hmul : ∀ (a b : ℝ) (z : 𝕜),
      RCLike.re ((a : 𝕜) * ((b : 𝕜) * z)) = a * b * RCLike.re z := fun a b z ↦ by
    rw [← mul_assoc, ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
  rw [hmul r r, hmul r s, hmul s r, hmul s s, hvu]
  ring

/-- Global quadratic-over-linear majorization: for a symmetric positive semidefinite operator `C`
and `0 < y`, `0 < y₀`, `-(RCLike.re ⟪x, C x⟫_𝕜 / y) ≤ quadOverLinMajorant C x x₀ y y₀`. -/
theorem neg_re_inner_div_le_quadOverLinMajorant {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {C : E →L[𝕜] E}
    (hsym : ∀ u v : E, ⟪u, C v⟫_𝕜 = ⟪C u, v⟫_𝕜)
    (hpsd : ∀ z : E, 0 ≤ RCLike.re ⟪z, C z⟫_𝕜)
    (x x₀ : E) {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 0 < y₀) :
    -(RCLike.re ⟪x, C x⟫_𝕜 / y) ≤ quadOverLinMajorant C x x₀ y y₀ := by
  let z : E := ((1 : ℝ) : 𝕜) • x + ((-(y / y₀) : ℝ) : 𝕜) • x₀
  have hq : 0 ≤ RCLike.re ⟪z, C z⟫_𝕜 := hpsd z
  have hexp := re_inner_ofReal_smul_comb hsym 1 (-(y / y₀)) x x₀
  have hxx₀ : RCLike.re ⟪x, C x₀⟫_𝕜 = RCLike.re ⟪x₀, C x⟫_𝕜 := by
    rw [inner_re_symm, hsym x₀ x]
  change 0 ≤ RCLike.re ⟪((1 : ℝ) : 𝕜) • x + ((-(y / y₀) : ℝ) : 𝕜) • x₀,
    C (((1 : ℝ) : 𝕜) • x + ((-(y / y₀) : ℝ) : 𝕜) • x₀)⟫_𝕜 at hq
  rw [hexp, hxx₀] at hq
  have hdiv : 0 ≤ quadOverLinMajorant C x x₀ y y₀ + RCLike.re ⟪x, C x⟫_𝕜 / y := by
    have hid : quadOverLinMajorant C x x₀ y y₀ + RCLike.re ⟪x, C x⟫_𝕜 / y =
        (1 ^ 2 * RCLike.re ⟪x, C x⟫_𝕜 + 2 * 1 * (-(y / y₀)) * RCLike.re ⟪x₀, C x⟫_𝕜 +
          (-(y / y₀)) ^ 2 * RCLike.re ⟪x₀, C x₀⟫_𝕜) / y := by
      rw [quadOverLinMajorant_apply]
      field_simp [hy.ne', hy₀.ne']
      ring
    rw [hid]
    exact div_nonneg hq hy.le
  linarith

/-- Joint perspective convexity of `(x, y) ↦ RCLike.re ⟪x, C x⟫_𝕜 / y` on `Set.univ ×ˢ Set.Ioi 0`
for a symmetric positive semidefinite operator `C`. -/
theorem convexOn_re_inner_div {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {C : E →L[𝕜] E}
    (hsym : ∀ u v : E, ⟪u, C v⟫_𝕜 = ⟪C u, v⟫_𝕜)
    (hpsd : ∀ z : E, 0 ≤ RCLike.re ⟪z, C z⟫_𝕜) :
    ConvexOn ℝ (Set.univ ×ˢ Set.Ioi (0 : ℝ))
      (fun p : E × ℝ ↦ RCLike.re ⟪p.1, C p.1⟫_𝕜 / p.2) := by
  refine ⟨convex_univ.prod (convex_Ioi (0 : ℝ)), fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  rcases p₁ with ⟨x₁, y₁⟩
  rcases p₂ with ⟨x₂, y₂⟩
  have hy₁ : 0 < y₁ := hp₁.2
  have hy₂ : 0 < y₂ := hp₂.2
  have hy : 0 < a * y₁ + b * y₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab
      subst hab
      simpa using hy₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hy₁) (mul_nonneg hb hy₂.le)
  have hrsmul : ∀ (r : ℝ) (u : E), r • u = (r : 𝕜) • u := fun r u ↦ by
    rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
  have hexp₁ := re_inner_ofReal_smul_comb hsym a b x₁ x₂
  have hexp₂ := re_inner_ofReal_smul_comb hsym y₂ (-y₁) x₁ x₂
  have hnonneg : 0 ≤ RCLike.re ⟪(y₂ : 𝕜) • x₁ + ((-y₁ : ℝ) : 𝕜) • x₂,
      C ((y₂ : 𝕜) • x₁ + ((-y₁ : ℝ) : 𝕜) • x₂)⟫_𝕜 := hpsd _
  rw [hexp₂] at hnonneg
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rw [hrsmul a x₁, hrsmul b x₂, hexp₁]
  have hdiff :
      a * (RCLike.re ⟪x₁, C x₁⟫_𝕜 / y₁) + b * (RCLike.re ⟪x₂, C x₂⟫_𝕜 / y₂) -
        (a ^ 2 * RCLike.re ⟪x₁, C x₁⟫_𝕜 + 2 * a * b * RCLike.re ⟪x₁, C x₂⟫_𝕜 +
          b ^ 2 * RCLike.re ⟪x₂, C x₂⟫_𝕜) / (a * y₁ + b * y₂) =
      (a * b * (y₂ ^ 2 * RCLike.re ⟪x₁, C x₁⟫_𝕜 + 2 * y₂ * (-y₁) * RCLike.re ⟪x₁, C x₂⟫_𝕜 +
        (-y₁) ^ 2 * RCLike.re ⟪x₂, C x₂⟫_𝕜)) / (y₁ * y₂ * (a * y₁ + b * y₂)) := by
    field_simp [hy₁.ne', hy₂.ne', hy.ne']
    ring
  have hrem : 0 ≤
      (a * b * (y₂ ^ 2 * RCLike.re ⟪x₁, C x₁⟫_𝕜 + 2 * y₂ * (-y₁) * RCLike.re ⟪x₁, C x₂⟫_𝕜 +
        (-y₁) ^ 2 * RCLike.re ⟪x₂, C x₂⟫_𝕜)) / (y₁ * y₂ * (a * y₁ + b * y₂)) := by
    positivity
  linarith

/-- Global joint convexity of `(x, y) ↦ quadOverLinMajorant C x x₀ y y₀` on `E × ℝ`. -/
theorem convexOn_quadOverLinMajorant {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (C : E →L[𝕜] E) (x₀ : E) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ConvexOn ℝ Set.univ (fun p : E × ℝ ↦ quadOverLinMajorant C p.1 x₀ p.2 y₀) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b _ _ _ ↦ le_of_eq ?_⟩
  rcases p₁ with ⟨x₁, y₁⟩
  rcases p₂ with ⟨x₂, y₂⟩
  have hre : ∀ (r : ℝ) (u : E),
      RCLike.re ⟪x₀, C (r • u)⟫_𝕜 = r * RCLike.re ⟪x₀, C u⟫_𝕜 := fun r u ↦ by
    rw [← algebraMap_smul 𝕜 r u, map_smul, inner_smul_right, RCLike.algebraMap_eq_ofReal,
      RCLike.re_ofReal_mul]
  simp only [quadOverLinMajorant_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, map_add, inner_add_right, hre]
  field_simp [hy₀.ne']
  ring

/-- Complex matrix specialization of `quadOverLinMajorant` on `EuclideanSpace ℂ (Fin n)`. -/
@[expose] noncomputable def quadOverLinMatrixMajorant {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (x x₀ : EuclideanSpace ℂ (Fin n)) (y y₀ : ℝ) : ℝ :=
  quadOverLinMajorant (Matrix.toEuclideanCLM (𝕜 := ℂ) C) x x₀ y y₀

lemma quadOverLinMatrixMajorant_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (x x₀ : EuclideanSpace ℂ (Fin n)) (y y₀ : ℝ) :
    quadOverLinMatrixMajorant C x x₀ y y₀ =
      quadOverLinMajorant (Matrix.toEuclideanCLM (𝕜 := ℂ) C) x x₀ y y₀ := rfl

lemma quadOverLinMatrixMajorant_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (x x₀ : EuclideanSpace ℂ (Fin n)) (y y₀ : ℝ) :
    quadOverLinMatrixMajorant C x x₀ y y₀ =
      quadOverLinMajorant (Matrix.toEuclideanCLM (𝕜 := ℂ) C) x x₀ y y₀ := rfl

private lemma inner_toEuclideanCLM_eq_dotProduct {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) C y⟫_ℂ = star x.ofLp ⬝ᵥ (C *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, dotProduct,
    Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Coordinate dot-product formula for `quadOverLinMatrixMajorant`. -/
theorem quadOverLinMatrixMajorant_eq_dotProduct {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (x x₀ : EuclideanSpace ℂ (Fin n)) (y y₀ : ℝ) :
    quadOverLinMatrixMajorant C x x₀ y y₀ =
      ((star x₀.ofLp ⬝ᵥ (C *ᵥ x₀.ofLp)).re / y₀ ^ 2) * y -
        2 * (star x₀.ofLp ⬝ᵥ (C *ᵥ x.ofLp)).re / y₀ := by
  rw [quadOverLinMatrixMajorant_apply, quadOverLinMajorant_apply,
    inner_toEuclideanCLM_eq_dotProduct, inner_toEuclideanCLM_eq_dotProduct]
  rfl

/-- Tightness of `quadOverLinMatrixMajorant` at `(x, y) = (x₀, y₀)` when `y₀ ≠ 0`. -/
theorem quadOverLinMatrixMajorant_self {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (x₀ : EuclideanSpace ℂ (Fin n)) {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    quadOverLinMatrixMajorant C x₀ x₀ y₀ y₀ =
      -((star x₀.ofLp ⬝ᵥ (C *ᵥ x₀.ofLp)).re / y₀) := by
  rw [quadOverLinMatrixMajorant_apply, quadOverLinMajorant_self _ x₀ hy₀,
    inner_toEuclideanCLM_eq_dotProduct]
  rfl

private lemma toEuclideanCLM_symm_of_posSemidef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosSemidef) (u v : EuclideanSpace ℂ (Fin n)) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) C v⟫_ℂ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) C u, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM, hC.isHermitian.eq]

private lemma toEuclideanCLM_psd_of_posSemidef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosSemidef) (z : EuclideanSpace ℂ (Fin n)) :
    0 ≤ RCLike.re ⟪z, Matrix.toEuclideanCLM (𝕜 := ℂ) C z⟫_ℂ := by
  rw [inner_toEuclideanCLM_eq_dotProduct]
  exact hC.re_dotProduct_nonneg z.ofLp

/-- Global quadratic-over-linear majorization for complex positive semidefinite matrices. -/
theorem neg_re_dotProduct_div_le_quadOverLinMatrixMajorant {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosSemidef)
    (x x₀ : EuclideanSpace ℂ (Fin n)) {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 0 < y₀) :
    -((star x.ofLp ⬝ᵥ (C *ᵥ x.ofLp)).re / y) ≤ quadOverLinMatrixMajorant C x x₀ y y₀ := by
  rw [← inner_toEuclideanCLM_eq_dotProduct, quadOverLinMatrixMajorant_apply]
  exact neg_re_inner_div_le_quadOverLinMajorant (toEuclideanCLM_symm_of_posSemidef hC)
    (toEuclideanCLM_psd_of_posSemidef hC) x x₀ hy hy₀

/-- Joint perspective convexity of `(x, y) ↦ (star x.ofLp ⬝ᵥ (C *ᵥ x.ofLp)).re / y` on
`Set.univ ×ˢ Set.Ioi 0` for `C.PosSemidef`. -/
theorem convexOn_re_dotProduct_div {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosSemidef) :
    ConvexOn ℝ (Set.univ ×ˢ Set.Ioi (0 : ℝ))
      (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        (star p.1.ofLp ⬝ᵥ (C *ᵥ p.1.ofLp)).re / p.2) := by
  have hconv := convexOn_re_inner_div (toEuclideanCLM_symm_of_posSemidef hC)
    (toEuclideanCLM_psd_of_posSemidef hC)
  refine hconv.congr fun p _ ↦ ?_
  dsimp only
  rw [inner_toEuclideanCLM_eq_dotProduct]
  rfl

/-- Global joint convexity of `(x, y) ↦ quadOverLinMatrixMajorant C x x₀ y y₀` on
`EuclideanSpace ℂ (Fin n) × ℝ`. -/
theorem convexOn_quadOverLinMatrixMajorant {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (x₀ : EuclideanSpace ℂ (Fin n)) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ quadOverLinMatrixMajorant C p.1 x₀ p.2 y₀) :=
  convexOn_quadOverLinMajorant (Matrix.toEuclideanCLM (𝕜 := ℂ) C) x₀ hy₀

end QuadOverLinMajorant

/-! ### 5. Logarithmic tangent majorants -/

section LogLinearMajorant

/-- First-order logarithmic tangent majorant `Real.log u₀ + (u - u₀) / u₀` for `Real.log u`
around `u₀`. -/
@[expose] noncomputable def logLinearMajorant (u u₀ : ℝ) : ℝ :=
  Real.log u₀ + (u - u₀) / u₀

lemma logLinearMajorant_def (u u₀ : ℝ) :
    logLinearMajorant u u₀ = Real.log u₀ + (u - u₀) / u₀ := rfl

lemma logLinearMajorant_apply (u u₀ : ℝ) :
    logLinearMajorant u u₀ = Real.log u₀ + (u - u₀) / u₀ := rfl

/-- Tightness of `logLinearMajorant` at `u = u₀` when `u₀ ≠ 0`. -/
theorem logLinearMajorant_self {u₀ : ℝ} (hu₀ : u₀ ≠ 0) :
    logLinearMajorant u₀ u₀ = Real.log u₀ := by
  rw [logLinearMajorant_apply]
  have hzero : (u₀ - u₀) / u₀ = 0 := by
    field_simp
    ring
  rw [hzero, add_zero]

/-- Global logarithmic tangent majorization: `Real.log u ≤ logLinearMajorant u u₀` for `0 < u` and
`0 < u₀`. -/
theorem log_le_logLinearMajorant {u u₀ : ℝ} (hu : 0 < u) (hu₀ : 0 < u₀) :
    Real.log u ≤ logLinearMajorant u u₀ := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu hu₀)
  rw [Real.log_div hu.ne' hu₀.ne', div_sub_one hu₀.ne'] at hlog
  rw [logLinearMajorant_apply]
  linarith

/-- Exact equality characterization for `logLinearMajorant`: equality holds iff `u = u₀`. -/
theorem log_eq_logLinearMajorant_iff {u u₀ : ℝ} (hu : 0 < u) (hu₀ : 0 < u₀) :
    Real.log u = logLinearMajorant u u₀ ↔ u = u₀ := by
  constructor
  · intro heq
    by_contra hne
    have hdiv : u / u₀ ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hu₀.ne').mp h)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hu hu₀) hdiv
    rw [Real.log_div hu.ne' hu₀.ne', div_sub_one hu₀.ne'] at hlt
    rw [logLinearMajorant_apply] at heq
    linarith
  · rintro rfl
    exact (logLinearMajorant_self hu₀.ne').symm

/-- Global convexity of `u ↦ logLinearMajorant u u₀` on `ℝ` for `0 < u₀`. -/
theorem convexOn_logLinearMajorant {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ConvexOn ℝ Set.univ (fun u ↦ logLinearMajorant u u₀) := by
  refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [logLinearMajorant_apply, smul_eq_mul]
  calc Real.log u₀ + (a * u + b * v - u₀) / u₀
      = (a + b) * Real.log u₀ + (a * u + b * v - (a + b) * u₀) / u₀ := by
        rw [hab, one_mul, one_mul]
    _ = a * (Real.log u₀ + (u - u₀) / u₀) + b * (Real.log u₀ + (v - u₀) / u₀) := by
        field_simp [hu₀.ne']
        ring

end LogLinearMajorant

/-! ### 6. Sharpness counterexamples -/

section Counterexamples

/-- Sharpness counterexample for `neg_re_inner_div_le_quadOverLinMajorant`: when `C = -id` is
symmetric but negative definite, the quadratic-over-linear majorant strictly underestimates
`-(RCLike.re ⟪x, C x⟫_ℝ / y)`. -/
theorem quadOverLin_not_psd_counterexample :
    ∃ (C : ℝ →L[ℝ] ℝ) (x x₀ y y₀ : ℝ),
      (∀ u v : ℝ, ⟪u, C v⟫_ℝ = ⟪C u, v⟫_ℝ) ∧
      0 < y ∧ 0 < y₀ ∧
      quadOverLinMajorant C x x₀ y y₀ < -(RCLike.re ⟪x, C x⟫_ℝ / y) := by
  refine ⟨-ContinuousLinearMap.id ℝ ℝ, 2, 1, 1, 1, fun u v ↦ ?_, zero_lt_one, zero_lt_one, ?_⟩
  · simp only [neg_apply, ContinuousLinearMap.id_apply, inner_neg_right, inner_neg_left]
  · simp [quadOverLinMajorant_apply]

/-- Sharpness counterexample for `neg_re_inner_div_le_quadOverLinMajorant` over `ℝ` without
symmetry: a skew-symmetric operator satisfies `0 ≤ RCLike.re ⟪z, C z⟫_ℝ` for all `z`, yet fails
quadratic-over-linear majorization. -/
theorem quadOverLin_not_symm_counterexample :
    ∃ (C : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x x₀ : EuclideanSpace ℝ (Fin 2)) (y y₀ : ℝ),
      (∀ z : EuclideanSpace ℝ (Fin 2), 0 ≤ RCLike.re ⟪z, C z⟫_ℝ) ∧
      0 < y ∧ 0 < y₀ ∧
      quadOverLinMajorant C x x₀ y y₀ < -(RCLike.re ⟪x, C x⟫_ℝ / y) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  let C := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨C, x, x₀, 1, 1, fun z ↦ ?_, zero_lt_one, zero_lt_one, ?_⟩
  · have hzero : ⟪z, C z⟫_ℝ = 0 := by
      simp [C, M, PiLp.inner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    simp [hzero]
  · have hx₀x₀ : ⟪x₀, C x₀⟫_ℝ = 0 := by
      simp [C, M, x₀, PiLp.inner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hx₀x : ⟪x₀, C x⟫_ℝ = 1 := by
      simp [C, M, x₀, x, PiLp.inner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hxx : ⟪x, C x⟫_ℝ = 0 := by
      simp [C, M, x, PiLp.inner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [quadOverLinMajorant_apply, hx₀x₀, hx₀x, hxx]

/-- Sharpness counterexample for `neg_rpow_le_powerMajorant`: when `0 < c < 1` (so `t ↦ t ^ c` is
concave rather than convex), `powerMajorant x x₀ c < -(x ^ c)` can occur. -/
theorem powerMajorant_exponent_counterexample :
    ∃ x x₀ c : ℝ, 0 < x ∧ 0 < x₀ ∧ 0 < c ∧ c < 1 ∧ powerMajorant x x₀ c < -(x ^ c) := by
  refine ⟨4, 1, 1 / 2, by norm_num, zero_lt_one, by norm_num, by norm_num, ?_⟩
  have hsqrt : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by norm_num
  rw [powerMajorant_apply, hsqrt]
  norm_num

end Counterexamples

end Optimization
