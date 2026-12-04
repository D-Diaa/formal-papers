module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean Gradient Clipping and Firm Non-Expansiveness

Algebraic, metric-projection, firm non-expansiveness, and measurability theory for the radial
retraction `TauCeti.radialRetraction` (gradient clipping) and the resulting clipped stochastic
gradient step operator `Optimization.clippedStep`, proved under standard Lean axioms:

1. **Algebraic, scaling, and monotonicity properties**: odd symmetry, origin preservation,
   zero-radius collapse, the explicit nonpositive-radius formula `(r / ‖x‖) • x` (noting negative
   radii do not vanish away from the origin), nonnegative scaling homogeneity, nested composition,
   exact threshold-difference norm, convergence to the identity as the radius grows, and Borel
   measurability.
2. **Hilbert / inner-product metric-projection theory**: radial alignment, variational inequality
   characterization on `closedBall (0 : E) r`, best-approximation optimality and uniqueness,
   `1`-cocoercivity, firm non-expansiveness, and sharp `1`-Lipschitz continuity (tightening
   `TauCeti.lipschitzWith_radialRetraction` from `2` to `1`).
3. **General clipped gradient step operator**: `Optimization.clippedStep`, definitional API,
   step-displacement bound `r`, `1 + Kg + Kσ` Lipschitz continuity in inner product spaces, and
   Borel measurability (joint, noise-argument, and state-argument).
4. **Non-vacuity and sharpness witnesses**: concrete real-line evaluations, tightness of
   `LipschitzWith 1` on `ℝ` and orthogonal vectors in `EuclideanSpace ℝ (Fin 2)`, and failure of
   `1`-Lipschitzness in `Fin 2 → ℝ` with the supremum norm.

## Main declarations

- `Optimization.radialRetraction_neg`, `Optimization.radialRetraction_zero`,
  `Optimization.radialRetraction_zero_radius`, `Optimization.radialRetraction_of_nonpos`,
  `Optimization.radialRetraction_ne_zero_of_neg`, `Optimization.radialRetraction_smul_nonneg`,
  `Optimization.radialRetraction_comp_of_le`, `Optimization.norm_radialRetraction_sub_of_le`,
  `Optimization.norm_radialRetraction_sub_le_of_le`, `Optimization.tendsto_radialRetraction_atTop`,
  `Optimization.measurable_radialRetraction`.
- `Optimization.inner_self_radialRetraction_nonneg`,
  `Optimization.inner_sub_radialRetraction_self_nonneg`,
  `Optimization.variationalIneq_radialRetraction`, `Optimization.dist_radialRetraction_le`,
  `Optimization.eq_radialRetraction_of_dist_le`,
  `Optimization.norm_radialRetraction_sub_sq_le_inner`,
  `Optimization.firmNonexpansive_radialRetraction`,
  `Optimization.lipschitzWith_one_radialRetraction`.
- `Optimization.clippedStep`, `Optimization.clippedStep_def`, `Optimization.clippedStep_apply`,
  `Optimization.dist_clippedStep_self_le`, `Optimization.lipschitzWith_clippedStep`,
  `Optimization.measurable_clippedStep`, `Optimization.measurable_clippedStep_right`,
  `Optimization.measurable_clippedStep_left`.
- `Optimization.radialRetraction_real_witness`,
  `Optimization.lipschitzWith_one_radialRetraction_sharp`,
  `Optimization.not_lipschitzWith_one_supNorm_fin2`.
-/

public section

namespace Optimization

open TauCeti Metric Filter Topology MeasureTheory
open scoped InnerProductSpace NNReal

/-! ### 1. Basic algebraic and monotonicity identities -/

section AlgebraicProperties

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Odd symmetry of the radial retraction: `radialRetraction r (-x) = -radialRetraction r x`. -/
theorem radialRetraction_neg (r : ℝ) (x : E) :
    radialRetraction r (-x) = -radialRetraction r x := by
  rw [radialRetraction_def, radialRetraction_def, norm_neg, smul_neg]

/-- The radial retraction fixes the origin for every radius `r`. -/
theorem radialRetraction_zero (r : ℝ) : radialRetraction r (0 : E) = 0 :=
  radialRetraction_of_norm_eq_zero norm_zero

/-- At radius zero, the radial retraction collapses every vector to the origin. -/
@[simp]
theorem radialRetraction_zero_radius (x : E) : radialRetraction 0 x = 0 := by
  rw [radialRetraction_def, zero_div, min_eq_right zero_le_one, zero_smul]

/-- For nonpositive radius `r ≤ 0`, `TauCeti.radialRetraction r x` equals `(r / ‖x‖) • x` (since
`r ≤ ‖x‖` holds unconditionally). In particular, it vanishes for all `x` when `r = 0`, whereas for
`r < 0` and `‖x‖ ≠ 0` it reflects `x` onto the sphere of radius `|r|`. -/
theorem radialRetraction_of_nonpos {r : ℝ} (hr : r ≤ 0) (x : E) :
    radialRetraction r x = (r / ‖x‖) • x :=
  radialRetraction_of_le_norm (hr.trans (norm_nonneg x))

/-- Nonnegative homogeneous scaling of the radial retraction:
`radialRetraction (c * r) (c • x) = c • radialRetraction r x` for `0 ≤ c`. -/
theorem radialRetraction_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (r : ℝ) (x : E) :
    radialRetraction (c * r) (c • x) = c • radialRetraction r x := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  by_cases hx : ‖x‖ = 0
  · have hcx : ‖c • x‖ = 0 := by rw [norm_smul, Real.norm_of_nonneg hc, hx, mul_zero]
    rw [radialRetraction_of_norm_eq_zero hcx, radialRetraction_of_norm_eq_zero hx, smul_zero]
  · rw [radialRetraction_def, radialRetraction_def, norm_smul, Real.norm_of_nonneg hc,
      mul_div_mul_left _ _ hcpos.ne', smul_comm]

/-- Nested composition law: clipping to `b₂` and then to `b₁` agrees with clipping directly to
`b₁` whenever `0 ≤ b₁ ≤ b₂`. -/
theorem radialRetraction_comp_of_le {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (x : E) :
    radialRetraction b₁ (radialRetraction b₂ x) = radialRetraction b₁ x := by
  by_cases hx : ‖x‖ = 0
  · rw [radialRetraction_of_norm_eq_zero hx, radialRetraction_zero,
      radialRetraction_of_norm_eq_zero hx]
  have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
  rcases le_total ‖x‖ b₂ with hxb₂ | hb₂x
  · rw [radialRetraction_of_norm_pos_of_norm_le hxpos hxb₂]
  · have hb₂ : 0 ≤ b₂ := hb₁.trans hb
    rcases hb₂.eq_or_lt with rfl | hb₂pos
    · have hb₁0 : b₁ = 0 := le_antisymm hb hb₁
      rw [hb₁0, radialRetraction_zero_radius, radialRetraction_zero_radius]
    · rw [radialRetraction_of_le_norm hb₂x]
      have hnorm : ‖(b₂ / ‖x‖) • x‖ = b₂ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hb₂pos.le hxpos.le),
          div_mul_cancel₀ _ hx]
      have hb₁_le : b₁ ≤ ‖(b₂ / ‖x‖) • x‖ := by
        rw [hnorm]
        exact hb
      rw [radialRetraction_of_le_norm hb₁_le, hnorm,
        radialRetraction_of_le_norm (hb.trans hb₂x), smul_smul, div_mul_div_cancel₀ hb₂pos.ne']

/-- Exact norm of the difference between two nested radial retractions for `0 ≤ b₁ ≤ b₂`. -/
theorem norm_radialRetraction_sub_of_le {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (x : E) :
    ‖radialRetraction b₁ x - radialRetraction b₂ x‖ = max (min ‖x‖ b₂ - b₁) 0 := by
  by_cases hx : ‖x‖ = 0
  · rw [radialRetraction_of_norm_eq_zero hx, radialRetraction_of_norm_eq_zero hx, sub_self,
      norm_zero, hx, min_eq_left (hb₁.trans hb), zero_sub, max_eq_right (neg_nonpos.mpr hb₁)]
  have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
  have hs : min 1 (b₁ / ‖x‖) ≤ min 1 (b₂ / ‖x‖) :=
    min_le_min le_rfl (div_le_div_of_nonneg_right hb hxpos.le)
  have h1 : min 1 (b₁ / ‖x‖) * ‖x‖ = min ‖x‖ b₁ := by
    rw [min_mul_of_nonneg _ _ hxpos.le, one_mul, div_mul_cancel₀ _ hx]
  have h2 : min 1 (b₂ / ‖x‖) * ‖x‖ = min ‖x‖ b₂ := by
    rw [min_mul_of_nonneg _ _ hxpos.le, one_mul, div_mul_cancel₀ _ hx]
  have hnorm : ‖radialRetraction b₁ x - radialRetraction b₂ x‖ = min ‖x‖ b₂ - min ‖x‖ b₁ := by
    rw [radialRetraction_def, radialRetraction_def, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs), sub_mul, h1, h2]
  rw [hnorm, show min ‖x‖ b₁ = min (min ‖x‖ b₂) b₁ by rw [min_assoc, min_eq_right hb]]
  rcases le_total (min ‖x‖ b₂) b₁ with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

/-- Difference bound between two nested radial retractions: for `0 ≤ b₁ ≤ b₂`,
`‖radialRetraction b₁ x - radialRetraction b₂ x‖ ≤ max (‖x‖ - b₁) 0`. -/
theorem norm_radialRetraction_sub_le_of_le {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (x : E) :
    ‖radialRetraction b₁ x - radialRetraction b₂ x‖ ≤ max (‖x‖ - b₁) 0 := by
  rw [norm_radialRetraction_sub_of_le hb₁ hb x]
  exact max_le_max (sub_le_sub_right (min_le_left _ _) _) le_rfl

/-- Borel measurability of the radial retraction for nonnegative radius `0 ≤ r`. -/
theorem measurable_radialRetraction [MeasurableSpace E] [BorelSpace E] {r : ℝ} (hr : 0 ≤ r) :
    Measurable (radialRetraction (E := E) r) :=
  (lipschitzWith_radialRetraction hr).continuous.measurable

end AlgebraicProperties

section AlgebraicNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For strictly negative radius `r < 0` and nonzero `x`, `TauCeti.radialRetraction r x` is nonzero
(with norm `|r| = -r`). -/
theorem radialRetraction_ne_zero_of_neg {r : ℝ} (hr : r < 0) {x : E} (hx : x ≠ 0) :
    radialRetraction r x ≠ 0 := by
  rw [radialRetraction_of_nonpos hr.le]
  exact smul_ne_zero (div_ne_zero hr.ne (norm_ne_zero_iff.mpr hx)) hx

/-- As the clipping radius grows to `+∞`, `radialRetraction b x` converges to `x` (in fact it
equals `x` for all `b ≥ ‖x‖`). -/
theorem tendsto_radialRetraction_atTop (x : E) :
    Tendsto (fun b : ℝ ↦ radialRetraction b x) atTop (𝓝 x) :=
  tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨‖x‖, fun _ hb ↦ (radialRetraction_of_norm_le hb).symm⟩)

end AlgebraicNormed

/-! ### 2. Inner-product metric-projection theory and firm non-expansiveness -/

section InnerProductProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial alignment: for `0 ≤ r`, `0 ≤ ⟪x, radialRetraction r x⟫_ℝ`. -/
theorem inner_self_radialRetraction_nonneg {r : ℝ} (hr : 0 ≤ r) (x : E) :
    0 ≤ ⟪x, radialRetraction r x⟫_ℝ := by
  rw [radialRetraction_def, real_inner_smul_right]
  exact mul_nonneg (le_min zero_le_one (div_nonneg hr (norm_nonneg x))) real_inner_self_nonneg

/-- Residual alignment: for `0 ≤ r`, `0 ≤ ⟪x - radialRetraction r x, radialRetraction r x⟫_ℝ`. -/
theorem inner_sub_radialRetraction_self_nonneg {r : ℝ} (hr : 0 ≤ r) (x : E) :
    0 ≤ ⟪x - radialRetraction r x, radialRetraction r x⟫_ℝ := by
  have hsub : x - radialRetraction r x = (1 - min 1 (r / ‖x‖)) • x := by
    rw [radialRetraction_def, sub_smul, one_smul]
  rw [hsub, radialRetraction_def, real_inner_smul_left, real_inner_smul_right]
  have ht0 : 0 ≤ min 1 (r / ‖x‖) := le_min zero_le_one (div_nonneg hr (norm_nonneg x))
  have ht1 : 0 ≤ 1 - min 1 (r / ‖x‖) := sub_nonneg.mpr (min_le_left _ _)
  exact mul_nonneg ht1 (mul_nonneg ht0 real_inner_self_nonneg)

/-- **Variational inequality characterization** of radial retraction onto `closedBall (0 : E) r`:
for `0 ≤ r` and every `y ∈ closedBall (0 : E) r`,
`⟪x - radialRetraction r x, y - radialRetraction r x⟫_ℝ ≤ 0`. -/
theorem variationalIneq_radialRetraction {r : ℝ} (hr : 0 ≤ r) (x : E) {y : E}
    (hy : y ∈ closedBall (0 : E) r) :
    ⟪x - radialRetraction r x, y - radialRetraction r x⟫_ℝ ≤ 0 := by
  rw [mem_closedBall_zero_iff] at hy
  rcases le_or_gt ‖x‖ r with hx | hx
  · rw [radialRetraction_of_norm_le hx, sub_self, inner_zero_left]
  · have hxpos : 0 < ‖x‖ := hr.trans_lt hx
    rw [radialRetraction_of_le_norm hx.le]
    have hsub : x - (r / ‖x‖) • x = (1 - r / ‖x‖) • x := by rw [sub_smul, one_smul]
    rw [hsub, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hscale : r / ‖x‖ * ‖x‖ ^ 2 = r * ‖x‖ := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ hxpos.ne']
    have hcs : ⟪x, y⟫_ℝ ≤ r * ‖x‖ :=
      (real_inner_le_norm x y).trans (by
        rw [mul_comm r ‖x‖]
        exact mul_le_mul_of_nonneg_left hy hxpos.le)
    have hcoeff : 0 ≤ 1 - r / ‖x‖ := sub_nonneg.mpr ((div_le_one hxpos).mpr hx.le)
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff (by linarith [hscale])

/-- Metric-projection optimality: for `0 ≤ r` and `y ∈ closedBall (0 : E) r`, `radialRetraction r x`
is a nearest point to `x` in `closedBall (0 : E) r`. -/
theorem dist_radialRetraction_le {r : ℝ} (hr : 0 ≤ r) (x : E) {y : E}
    (hy : y ∈ closedBall (0 : E) r) :
    dist x (radialRetraction r x) ≤ dist x y := by
  set p := radialRetraction r x
  have hvi : ⟪x - p, y - p⟫_ℝ ≤ 0 := variationalIneq_radialRetraction hr x hy
  have hexp : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
    rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real]
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith [sq_nonneg ‖y - p‖]
  rw [dist_eq_norm, dist_eq_norm]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Metric-projection uniqueness: if `0 ≤ r`, `y ∈ closedBall (0 : E) r`, and
`dist x y ≤ dist x (radialRetraction r x)`, then `y = radialRetraction r x`. -/
theorem eq_radialRetraction_of_dist_le {r : ℝ} (hr : 0 ≤ r) (x : E) {y : E}
    (hy : y ∈ closedBall (0 : E) r) (hdist : dist x y ≤ dist x (radialRetraction r x)) :
    y = radialRetraction r x := by
  set p := radialRetraction r x
  have hvi : ⟪x - p, y - p⟫_ℝ ≤ 0 := variationalIneq_radialRetraction hr x hy
  have hexp : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
    rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real]
  rw [dist_eq_norm, dist_eq_norm] at hdist
  have hsq : ‖x - y‖ ^ 2 ≤ ‖x - p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hyp : ‖y - p‖ ^ 2 ≤ 0 := by linarith
  have hnorm : ‖y - p‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hyp (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- **Cocoercivity (`1`-cocoercivity)** of the radial retraction onto `closedBall (0 : E) r` in an
inner product space:
`‖radialRetraction r x - radialRetraction r y‖ ^ 2 ≤ ⟪φ x - φ y, x - y⟫_ℝ`
where `φ = radialRetraction r`. -/
theorem norm_radialRetraction_sub_sq_le_inner {r : ℝ} (hr : 0 ≤ r) (x y : E) :
    ‖radialRetraction r x - radialRetraction r y‖ ^ 2 ≤
      ⟪radialRetraction r x - radialRetraction r y, x - y⟫_ℝ := by
  set px := radialRetraction r x
  set py := radialRetraction r y
  have h1 : ⟪x - px, py - px⟫_ℝ ≤ 0 :=
    variationalIneq_radialRetraction hr x (radialRetraction_mem_closedBall hr y)
  have h2 : ⟪y - py, px - py⟫_ℝ ≤ 0 :=
    variationalIneq_radialRetraction hr y (radialRetraction_mem_closedBall hr x)
  have h2' : ⟪y - py, px - py⟫_ℝ = -⟪y - py, py - px⟫_ℝ := by
    rw [show px - py = -(py - px) by abel, inner_neg_right]
  have hdiff : ⟪(x - y) - (px - py), px - py⟫_ℝ = ⟪px - py, x - y⟫_ℝ - ‖px - py‖ ^ 2 := by
    rw [inner_sub_left (x - y) (px - py) (px - py), real_inner_self_eq_norm_sq,
      real_inner_comm (x - y) (px - py)]
  have hid : ‖px - py‖ ^ 2 - ⟪px - py, x - y⟫_ℝ = ⟪x - px, py - px⟫_ℝ + ⟪y - py, px - py⟫_ℝ := by
    rw [h2', ← sub_eq_add_neg, ← inner_sub_left,
      show (x - px) - (y - py) = (x - y) - (px - py) by abel,
      show py - px = -(px - py) by abel, inner_neg_right, hdiff]
    ring
  linarith

/-- **Firm non-expansiveness** of the radial retraction onto `closedBall (0 : E) r` in an inner
product space:
`‖φ x - φ y‖ ^ 2 + ‖(x - φ x) - (y - φ y)‖ ^ 2 ≤ ‖x - y‖ ^ 2`. -/
theorem firmNonexpansive_radialRetraction {r : ℝ} (hr : 0 ≤ r) (x y : E) :
    ‖radialRetraction r x - radialRetraction r y‖ ^ 2 +
        ‖(x - radialRetraction r x) - (y - radialRetraction r y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  set px := radialRetraction r x
  set py := radialRetraction r y
  have hco := norm_radialRetraction_sub_sq_le_inner hr x y
  have hexp : ‖(x - px) - (y - py)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * ⟪px - py, x - y⟫_ℝ + ‖px - py‖ ^ 2 := by
    rw [show (x - px) - (y - py) = (x - y) - (px - py) by abel, norm_sub_sq_real,
      real_inner_comm (x - y) (px - py)]
  linarith

/-- **Sharp `1`-Lipschitz continuity** of the radial retraction onto `closedBall (0 : E) r` in a
real inner product space, tightening `TauCeti.lipschitzWith_radialRetraction` (which has Lipschitz
constant `2` on general normed spaces). -/
theorem lipschitzWith_one_radialRetraction {r : ℝ} (hr : 0 ≤ r) :
    LipschitzWith 1 (radialRetraction (E := E) r) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hfirm := firmNonexpansive_radialRetraction hr x y
  have hsq : ‖radialRetraction r x - radialRetraction r y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    linarith [sq_nonneg ‖(x - radialRetraction r x) - (y - radialRetraction r y)‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

end InnerProductProjection

/-! ### 3. General clipped gradient step operator -/

section ClippedStep

/-- General clipped stochastic gradient step operator:
`clippedStep r g σ x z = x + radialRetraction r (g x + σ x z)`. -/
noncomputable def clippedStep {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (g : E → E) (σ : E → M → E) (x : E) (z : M) : E :=
  x + radialRetraction r (g x + σ x z)

/-- Function-level definitional identity for `Optimization.clippedStep`. -/
theorem clippedStep_def {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (g : E → E) (σ : E → M → E) :
    clippedStep (M := M) r g σ = fun x z ↦ x + radialRetraction r (g x + σ x z) := by
  rfl

/-- Evaluation formula for `Optimization.clippedStep`. -/
@[simp]
theorem clippedStep_apply {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (g : E → E) (σ : E → M → E) (x : E) (z : M) :
    clippedStep r g σ x z = x + radialRetraction r (g x + σ x z) := by
  rfl

/-- Step-displacement bound for `Optimization.clippedStep`: for `0 ≤ r`, each update stays within
distance `r` of `x`. -/
theorem dist_clippedStep_self_le {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (g : E → E) (σ : E → M → E) (x : E) (z : M) :
    dist (clippedStep r g σ x z) x ≤ r := by
  rw [clippedStep_apply, dist_eq_norm, add_sub_cancel_left, norm_radialRetraction hr]
  exact min_le_right _ _

/-- Lipschitz continuity of `x ↦ clippedStep r g σ x z` in a real inner product space for fixed
noise argument `z`, using the sharp `1`-Lipschitz constant of `TauCeti.radialRetraction r`. -/
theorem lipschitzWith_clippedStep {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) {g : E → E} {σ : E → M → E} {Kg Kσ : ℝ≥0} (z : M)
    (hg : LipschitzWith Kg g) (hσ : LipschitzWith Kσ (fun x ↦ σ x z)) :
    LipschitzWith (1 + (Kg + Kσ)) (fun x ↦ clippedStep r g σ x z) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [clippedStep_apply, clippedStep_apply, dist_eq_norm, dist_eq_norm]
  have hsplit : (x + radialRetraction r (g x + σ x z)) - (y + radialRetraction r (g y + σ y z)) =
      (x - y) + (radialRetraction r (g x + σ x z) - radialRetraction r (g y + σ y z)) := by
    abel
  have hret : ‖radialRetraction r (g x + σ x z) - radialRetraction r (g y + σ y z)‖ ≤
      ‖g x - g y‖ + ‖σ x z - σ y z‖ := by
    have h1 := (lipschitzWith_one_radialRetraction hr).dist_le_mul (g x + σ x z) (g y + σ y z)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      show (g x + σ x z) - (g y + σ y z) = (g x - g y) + (σ x z - σ y z) by abel] at h1
    exact h1.trans (norm_add_le _ _)
  have hg' : ‖g x - g y‖ ≤ (Kg : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hg.dist_le_mul x y
  have hσ' : ‖σ x z - σ y z‖ ≤ (Kσ : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hσ.dist_le_mul x y
  calc
    ‖(x + radialRetraction r (g x + σ x z)) - (y + radialRetraction r (g y + σ y z))‖
        = ‖(x - y) + (radialRetraction r (g x + σ x z) - radialRetraction r (g y + σ y z))‖ := by
          rw [hsplit]
    _ ≤ ‖x - y‖ + ‖radialRetraction r (g x + σ x z) - radialRetraction r (g y + σ y z)‖ :=
          norm_add_le _ _
    _ ≤ ‖x - y‖ + ((Kg : ℝ) * ‖x - y‖ + (Kσ : ℝ) * ‖x - y‖) := by linarith
    _ = ((1 + (Kg + Kσ) : ℝ≥0) : ℝ) * ‖x - y‖ := by
          push_cast
          ring

/-- Joint Borel measurability of `(x, z) ↦ clippedStep r g σ x z` when `0 ≤ r`, `g` is
measurable, and `σ` is jointly measurable. -/
theorem measurable_clippedStep {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace M]
    {r : ℝ} (hr : 0 ≤ r) {g : E → E} {σ : E → M → E}
    (hg : Measurable g) (hσ : Measurable (Function.uncurry σ)) :
    Measurable (Function.uncurry (clippedStep r g σ)) := by
  have hstep : (Function.uncurry (clippedStep r g σ)) =
      fun p : E × M ↦ p.1 + radialRetraction r (g p.1 + σ p.1 p.2) := by
    ext ⟨x, z⟩
    rfl
  rw [hstep]
  exact measurable_fst.add
    ((measurable_radialRetraction hr).comp ((hg.comp measurable_fst).add hσ))

/-- Noise-argument Borel measurability of `z ↦ clippedStep r g σ x z` for fixed `x` and `0 ≤ r`
(without requiring second countability of `E`). -/
theorem measurable_clippedStep_right {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    {r : ℝ} (hr : 0 ≤ r) (g : E → E) {σ : E → M → E} (x : E)
    (hσ : Measurable (σ x)) :
    Measurable (fun z ↦ clippedStep r g σ x z) := by
  have hstep : (fun z ↦ clippedStep r g σ x z) =
      fun z ↦ x + radialRetraction r (g x + σ x z) := by
    ext z
    exact clippedStep_apply r g σ x z
  rw [hstep]
  exact ((measurable_radialRetraction hr).comp (hσ.const_add (g x))).const_add x

/-- State-argument Borel measurability of `x ↦ clippedStep r g σ x z` for fixed `z` and
`0 ≤ r`. -/
theorem measurable_clippedStep_left {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {r : ℝ} (hr : 0 ≤ r) {g : E → E} {σ : E → M → E} (z : M)
    (hg : Measurable g) (hσ : Measurable (fun x ↦ σ x z)) :
    Measurable (fun x ↦ clippedStep r g σ x z) := by
  have hstep : (fun x ↦ clippedStep r g σ x z) =
      fun x ↦ x + radialRetraction r (g x + σ x z) := by
    ext x
    exact clippedStep_apply r g σ x z
  rw [hstep]
  exact measurable_id.add ((measurable_radialRetraction hr).comp (hg.add hσ))

end ClippedStep

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma euclidean2_single_norm (i : Fin 2) (a : ℝ) :
    ‖EuclideanSpace.single i a‖ = |a| := by
  rw [PiLp.norm_single, Real.norm_eq_abs]

private lemma euclidean2_single_inner_ortho (a b : ℝ) :
    ⟪EuclideanSpace.single (0 : Fin 2) a, EuclideanSpace.single (1 : Fin 2) b⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

private lemma euclidean2_single_dist (a b : ℝ) :
    dist (EuclideanSpace.single (0 : Fin 2) a) (EuclideanSpace.single (1 : Fin 2) b) =
      Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

/-- Concrete real-line evaluation witnesses for `TauCeti.radialRetraction`, covering outer rays,
the interior of the ball, the zero-radius collapse, and the negative-radius antipodal reflection. -/
theorem radialRetraction_real_witness :
    radialRetraction 1 (2 : ℝ) = 1 ∧
      radialRetraction 1 (-2 : ℝ) = -1 ∧
      radialRetraction 2 (1 : ℝ) = 1 ∧
      radialRetraction 0 (2 : ℝ) = 0 ∧
      radialRetraction (-1) (1 : ℝ) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [radialRetraction_of_le_norm (by norm_num : (1 : ℝ) ≤ ‖(2 : ℝ)‖),
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  · rw [radialRetraction_neg, radialRetraction_of_le_norm (by norm_num : (1 : ℝ) ≤ ‖(2 : ℝ)‖),
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  · exact radialRetraction_of_norm_le (by norm_num : ‖(1 : ℝ)‖ ≤ 2)
  · exact radialRetraction_zero_radius 2
  · rw [radialRetraction_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), norm_one]
    norm_num

/-- Sharpness and strict Hilbert improvement witness:
1. On `ℝ`, the `1`-Lipschitz constant of `radialRetraction 1` is attained at distinct points.
2. On `EuclideanSpace ℝ (Fin 2)`, orthogonal (non-collinear) unit vectors attain exact distance
   preservation while sitting strictly below the general normed-space bound `2`.
3. On `EuclideanSpace ℝ (Fin 2)`, orthogonal (non-collinear) vectors outside the unit ball undergo
   strict contraction `dist (φ u) (φ v) < dist u v`. -/
theorem lipschitzWith_one_radialRetraction_sharp :
    (∃ x y : ℝ, x ≠ y ∧ dist (radialRetraction 1 x) (radialRetraction 1 y) = dist x y) ∧
      (∃ x y : EuclideanSpace ℝ (Fin 2),
        x ≠ y ∧ ⟪x, y⟫_ℝ = 0 ∧
          dist (radialRetraction 1 x) (radialRetraction 1 y) = dist x y ∧
          dist (radialRetraction 1 x) (radialRetraction 1 y) < 2 * dist x y) ∧
      (∃ u v : EuclideanSpace ℝ (Fin 2),
        1 < ‖u‖ ∧ 1 < ‖v‖ ∧ ⟪u, v⟫_ℝ = 0 ∧
          dist (radialRetraction 1 u) (radialRetraction 1 v) < dist u v) := by
  refine ⟨⟨0, 1, zero_ne_one, ?_⟩, ?_, ?_⟩
  · rw [radialRetraction_zero, radialRetraction_of_norm_le (by norm_num : ‖(1 : ℝ)‖ ≤ 1)]
  · refine ⟨EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ), ?_, ?_, ?_, ?_⟩
    · intro h
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      simp at h0
    · exact euclidean2_single_inner_ortho 1 1
    · have hx : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ≤ 1 := by
        rw [euclidean2_single_norm]; norm_num
      have hy : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ≤ 1 := by
        rw [euclidean2_single_norm]; norm_num
      rw [radialRetraction_of_norm_le hx, radialRetraction_of_norm_le hy]
    · have hx : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ≤ 1 := by
        rw [euclidean2_single_norm]; norm_num
      have hy : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ≤ 1 := by
        rw [euclidean2_single_norm]; norm_num
      rw [radialRetraction_of_norm_le hx, radialRetraction_of_norm_le hy, euclidean2_single_dist]
      have hpos : 0 < Real.sqrt (1 ^ 2 + 1 ^ 2) := Real.sqrt_pos.mpr (by norm_num)
      linarith
  · refine ⟨EuclideanSpace.single 0 (2 : ℝ), EuclideanSpace.single 1 (2 : ℝ), ?_, ?_, ?_, ?_⟩
    · rw [euclidean2_single_norm]; norm_num
    · rw [euclidean2_single_norm]; norm_num
    · exact euclidean2_single_inner_ortho 2 2
    · have hu : (1 : ℝ) ≤ ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ := by
        rw [euclidean2_single_norm]; norm_num
      have hv : (1 : ℝ) ≤ ‖EuclideanSpace.single (1 : Fin 2) (2 : ℝ)‖ := by
        rw [euclidean2_single_norm]; norm_num
      have hnu : ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ = 2 := by
        rw [euclidean2_single_norm]; norm_num
      have hnv : ‖EuclideanSpace.single (1 : Fin 2) (2 : ℝ)‖ = 2 := by
        rw [euclidean2_single_norm]; norm_num
      have hru : radialRetraction 1 (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) =
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        rw [radialRetraction_of_le_norm hu, hnu]
        ext i
        fin_cases i <;> simp
      have hrv : radialRetraction 1 (EuclideanSpace.single (1 : Fin 2) (2 : ℝ)) =
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        rw [radialRetraction_of_le_norm hv, hnv]
        ext i
        fin_cases i <;> simp
      rw [hru, hrv, euclidean2_single_dist, euclidean2_single_dist]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Necessity of inner-product geometry for `1`-Lipschitzness: in `Fin 2 → ℝ` equipped with the
supremum norm, `radialRetraction 1` is not `1`-Lipschitz. -/
theorem not_lipschitzWith_one_supNorm_fin2 :
    ∃ x y : Fin 2 → ℝ, dist x y < dist (radialRetraction 1 x) (radialRetraction 1 y) := by
  let x : Fin 2 → ℝ := ![3 / 2, 1 / 2]
  let y : Fin 2 → ℝ := ![1, 1]
  refine ⟨x, y, ?_⟩
  have hnx : ‖x‖ = 3 / 2 := by
    refine le_antisymm ?_ (le_trans (by norm_num [x]) (norm_le_pi_norm x 0))
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    fin_cases i <;> norm_num [x]
  have hny : ‖y‖ = 1 := by
    refine le_antisymm ?_ (le_trans (by norm_num [y]) (norm_le_pi_norm y 0))
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    fin_cases i <;> norm_num [y]
  have hrx : radialRetraction 1 x = ![1, 1 / 3] := by
    rw [radialRetraction_of_le_norm (by rw [hnx]; norm_num), hnx]
    ext i
    fin_cases i <;> norm_num [x]
  have hry : radialRetraction 1 y = ![1, 1] :=
    radialRetraction_of_norm_le hny.le
  have hdxy : dist x y = 1 / 2 := by
    rw [dist_eq_norm]
    refine le_antisymm ?_ (le_trans (by norm_num [x, y]) (norm_le_pi_norm (x - y) 0))
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    fin_cases i <;> norm_num [x, y]
  have hdr : dist (radialRetraction 1 x) (radialRetraction 1 y) = 2 / 3 := by
    rw [hrx, hry, dist_eq_norm]
    refine le_antisymm ?_
      (le_trans (by norm_num) (norm_le_pi_norm (![(1 : ℝ), 1 / 3] - ![1, 1]) 1))
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  rw [hdxy, hdr]
  norm_num

end Witnesses

end Optimization
