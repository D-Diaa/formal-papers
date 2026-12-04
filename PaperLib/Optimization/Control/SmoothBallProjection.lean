/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Matrix.HermitianInverse

/-!
# Smooth Convex Ball Projection Operators

Smooth metric ball projection operators on real inner product spaces and finite-dimensional
Euclidean spaces with positive-definite matrix gains (Krstić–Kanellakopoulos–Kokotović /
Pomet–Praly smooth parameter projection):

1. **Smooth convex ball level function and unit ramp (`Optimization.smoothBallLevel`,
   `Optimization.unitRamp`)**: quadratic ball level function
   `x ↦ (‖x‖ ^ 2 - r ^ 2) / (2 * ε * r + ε ^ 2)` characterizing the closed ball `‖x‖ ≤ r` via
   `smoothBallLevel r ε x ≤ 0` and the inflated complement `r + ε ≤ ‖x‖` via
   `1 ≤ smoothBallLevel r ε x`, paired with the `1`-Lipschitz unit ramp `s ↦ max 0 (min 1 s)`.
2. **Smooth metric ball projection (`Optimization.smoothBallProj`)**: continuous linear operator
   gain projection
   `v - (unitRamp (smoothBallLevel r ε x) * max 0 ⟪x, v⟫_ℝ / ⟪x, Γ x⟫_ℝ) • Γ x`,
   establishing interior invariance (`smoothBallProj_eq_self_of_norm_le`), inward-velocity
   invariance (`smoothBallProj_eq_self_of_inner_nonpos`), outer-shell radial non-positivity
   (`inner_smoothBallProj_nonpos`), the metric variational inequality for right inverses `M` of `Γ`
   (`inner_sub_le_inner_sub_smoothBallProj`), and joint continuity under uniform coercivity
   (`continuous_smoothBallProj`).
3. **Positive-definite matrix specialization (`Optimization.matrixSmoothBallProj`)**: specialization
   to `EuclideanSpace ℝ (Fin p)` with `Γ : Matrix (Fin p) (Fin p) ℝ` via
   `Matrix.toEuclideanCLM`, establishing interior invariance
   (`matrixSmoothBallProj_eq_self_of_norm_le`), outer-shell radial non-positivity
   (`inner_matrixSmoothBallProj_nonpos`), the `Γ⁻¹`-metric variational inequality
   (`inner_inv_le_inner_inv_matrixSmoothBallProj`), and joint continuity via spectral lower bounds
   from `PaperLib.Analysis.Matrix.HermitianInverse` (`continuous_matrixSmoothBallProj`).
4. **Non-vacuity and sharpness witnesses**:
   `Optimization.matrixSmoothBallProj_active_witness_fin_two` and
   `Optimization.matrixSmoothBallProj_sharpness_witness_fin_two`, giving an explicit `Fin 2`
   diagonal witness `Γ = Matrix.diagonal ![2, 1]`, `r = 1`, `ε = 1` exhibiting interior
   invariance, outer-boundary radial orthogonality `⟪x, proj⟫_ℝ = 0`, and strict variational
   improvement, plus a sharpness witness with `‖θ‖ > r` where the variational inequality fails.

## Main declarations

- `Optimization.smoothBallLevel`, `Optimization.smoothBallLevel_def`,
  `Optimization.smoothBallLevel_nonpos_iff`, `Optimization.one_le_smoothBallLevel_iff`,
  `Optimization.continuous_smoothBallLevel`.
- `Optimization.unitRamp`, `Optimization.unitRamp_def`, `Optimization.unitRamp_nonneg`,
  `Optimization.unitRamp_le_one`, `Optimization.unitRamp_eq_zero_of_nonpos`,
  `Optimization.unitRamp_eq_one_of_one_le`, `Optimization.lipschitzWith_one_unitRamp`.
- `Optimization.smoothBallProj`, `Optimization.smoothBallProj_def`,
  `Optimization.smoothBallProj_eq_self_of_norm_le`,
  `Optimization.smoothBallProj_eq_self_of_inner_nonpos`,
  `Optimization.inner_smoothBallProj_eq`, `Optimization.inner_smoothBallProj_nonpos`,
  `Optimization.inner_sub_le_inner_sub_smoothBallProj`, `Optimization.continuous_smoothBallProj`.
- `Optimization.matrixSmoothBallProj`, `Optimization.matrixSmoothBallProj_def`,
  `Optimization.matrixSmoothBallProj_eq_self_of_norm_le`,
  `Optimization.inner_matrixSmoothBallProj_nonpos`,
  `Optimization.inner_inv_le_inner_inv_matrixSmoothBallProj`,
  `Optimization.continuous_matrixSmoothBallProj`.
- `Optimization.matrixSmoothBallProj_active_witness_fin_two`,
  `Optimization.matrixSmoothBallProj_sharpness_witness_fin_two`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Topology

namespace Optimization

/-! ### Smooth Convex Ball Level Function and Unit Ramp -/

section SmoothBallLevelAndRamp

/-- Smooth quadratic level function `(‖x‖ ^ 2 - r ^ 2) / (2 * ε * r + ε ^ 2)` on a real inner
product space, nonpositive on `‖x‖ ≤ r` and at least `1` when `r + ε ≤ ‖x‖`. -/
def smoothBallLevel (r ε : ℝ) {H : Type*} [SeminormedAddCommGroup H] (x : H) : ℝ :=
  (‖x‖ ^ 2 - r ^ 2) / (2 * ε * r + ε ^ 2)

/-- Definitional unfolding of `Optimization.smoothBallLevel`. -/
theorem smoothBallLevel_def (r ε : ℝ) {H : Type*} [SeminormedAddCommGroup H] (x : H) :
    smoothBallLevel r ε x = (‖x‖ ^ 2 - r ^ 2) / (2 * ε * r + ε ^ 2) := rfl

@[simp, grind =]
theorem smoothBallLevel_nonpos_iff {r ε : ℝ} {H : Type*} [SeminormedAddCommGroup H]
    {x : H} (hr : 0 < r) (hε : 0 < ε) :
    smoothBallLevel r ε x ≤ 0 ↔ ‖x‖ ≤ r := by
  have hden : 0 < 2 * ε * r + ε ^ 2 := by positivity
  rw [smoothBallLevel, div_le_iff₀ hden, zero_mul, sub_nonpos, sq_le_sq,
    abs_of_nonneg (norm_nonneg x), abs_of_nonneg hr.le]

@[simp, grind =]
theorem one_le_smoothBallLevel_iff {r ε : ℝ} {H : Type*} [SeminormedAddCommGroup H]
    {x : H} (hr : 0 < r) (hε : 0 < ε) :
    1 ≤ smoothBallLevel r ε x ↔ r + ε ≤ ‖x‖ := by
  have hden : 0 < 2 * ε * r + ε ^ 2 := by positivity
  rw [smoothBallLevel, le_div_iff₀ hden, one_mul]
  have hiff : 2 * ε * r + ε ^ 2 ≤ ‖x‖ ^ 2 - r ^ 2 ↔ (r + ε) ^ 2 ≤ ‖x‖ ^ 2 := by
    constructor <;> intro h <;> linarith
  rw [hiff, sq_le_sq, abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg x)]

/-- Continuity of `smoothBallLevel r ε` on any real seminormed group. -/
@[fun_prop]
theorem continuous_smoothBallLevel (r ε : ℝ) {H : Type*} [SeminormedAddCommGroup H] :
    Continuous (smoothBallLevel r ε (H := H)) := by
  change Continuous (fun x : H ↦ (‖x‖ ^ 2 - r ^ 2) / (2 * ε * r + ε ^ 2))
  fun_prop

/-- Piecewise-linear unit ramp `s ↦ max 0 (min 1 s)` clamping `ℝ` onto `[0, 1]`. -/
def unitRamp (s : ℝ) : ℝ := max 0 (min 1 s)

/-- Definitional unfolding of `Optimization.unitRamp`. -/
theorem unitRamp_def (s : ℝ) : unitRamp s = max 0 (min 1 s) := rfl

@[simp]
theorem unitRamp_nonneg (s : ℝ) : 0 ≤ unitRamp s := le_max_left 0 (min 1 s)

@[simp]
theorem unitRamp_le_one (s : ℝ) : unitRamp s ≤ 1 := max_le zero_le_one (min_le_left 1 s)

@[simp, grind =]
theorem unitRamp_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : unitRamp s = 0 := by
  rw [unitRamp_def, min_eq_right (hs.trans zero_le_one), max_eq_left hs]

@[simp, grind =]
theorem unitRamp_eq_one_of_one_le {s : ℝ} (hs : 1 ≤ s) : unitRamp s = 1 := by
  rw [unitRamp_def, min_eq_left hs, max_eq_right zero_le_one]

/-- The unit ramp `unitRamp` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_unitRamp : LipschitzWith 1 unitRamp := by
  refine LipschitzWith.of_le_add fun x y ↦ ?_
  rw [unitRamp_def, unitRamp_def, Real.dist_eq]
  have hxy : x ≤ y + |x - y| := by linarith [le_abs_self (x - y)]
  have h1 : min 1 x ≤ min 1 y + |x - y| := by
    rcases le_total 1 y with hy | hy
    · rw [min_eq_left hy]
      linarith [min_le_left 1 x, abs_nonneg (x - y)]
    · rw [min_eq_right hy]
      exact (min_le_right 1 x).trans hxy
  rcases le_total 0 (min 1 y) with hmy | hmy
  · rw [max_eq_right hmy]
    exact max_le (by linarith [abs_nonneg (x - y)]) h1
  · rw [max_eq_left hmy, zero_add]
    exact max_le (abs_nonneg _) (by linarith)

end SmoothBallLevelAndRamp

/-! ### Smooth Metric Ball Projection Operator -/

section SmoothBallProjection

/-- Smooth metric ball projection operator on a real inner product space:
`v - (unitRamp (smoothBallLevel r ε x) * max 0 ⟪x, v⟫_ℝ / ⟪x, Γ x⟫_ℝ) • Γ x`. -/
def smoothBallProj (r ε : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Γ : H →L[ℝ] H) (x v : H) : H :=
  v - (unitRamp (smoothBallLevel r ε x) * max 0 ⟪x, v⟫_ℝ / ⟪x, Γ x⟫_ℝ) • Γ x

/-- Definitional unfolding of `Optimization.smoothBallProj`. -/
theorem smoothBallProj_def (r ε : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Γ : H →L[ℝ] H) (x v : H) :
    smoothBallProj r ε Γ x v =
      v - (unitRamp (smoothBallLevel r ε x) * max 0 ⟪x, v⟫_ℝ / ⟪x, Γ x⟫_ℝ) • Γ x := rfl

/-- Interior and inner-boundary invariance: when `‖x‖ ≤ r`, `smoothBallProj r ε Γ x v = v`. -/
theorem smoothBallProj_eq_self_of_norm_le {r ε : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Γ : H →L[ℝ] H} {x v : H}
    (hr : 0 < r) (hε : 0 < ε) (hx : ‖x‖ ≤ r) :
    smoothBallProj r ε Γ x v = v := by
  have hramp : unitRamp (smoothBallLevel r ε x) = 0 :=
    unitRamp_eq_zero_of_nonpos ((smoothBallLevel_nonpos_iff hr hε).mpr hx)
  rw [smoothBallProj_def, hramp, zero_mul, zero_div, zero_smul, sub_zero]

/-- Inward velocity invariance: when `⟪x, v⟫_ℝ ≤ 0`, `smoothBallProj r ε Γ x v = v`. -/
theorem smoothBallProj_eq_self_of_inner_nonpos (r ε : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Γ : H →L[ℝ] H) {x v : H} (hxv : ⟪x, v⟫_ℝ ≤ 0) :
    smoothBallProj r ε Γ x v = v := by
  rw [smoothBallProj_def, max_eq_left hxv, mul_zero, zero_div, zero_smul, sub_zero]

/-- Exact radial inner product of `smoothBallProj r ε Γ x v` when `⟪x, Γ x⟫_ℝ ≠ 0`. -/
theorem inner_smoothBallProj_eq (r ε : ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Γ : H →L[ℝ] H) {x : H} (hΓ : ⟪x, Γ x⟫_ℝ ≠ 0) (v : H) :
    ⟪x, smoothBallProj r ε Γ x v⟫_ℝ =
      ⟪x, v⟫_ℝ - unitRamp (smoothBallLevel r ε x) * max 0 ⟪x, v⟫_ℝ := by
  rw [smoothBallProj_def, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hΓ]

/-- Outer-boundary radial non-positivity: when `r + ε ≤ ‖x‖` and `0 < ⟪x, Γ x⟫_ℝ`,
`⟪x, smoothBallProj r ε Γ x v⟫_ℝ ≤ 0`. -/
theorem inner_smoothBallProj_nonpos {r ε : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Γ : H →L[ℝ] H} {x : H}
    (hr : 0 < r) (hε : 0 < ε) (hx : r + ε ≤ ‖x‖) (hΓ : 0 < ⟪x, Γ x⟫_ℝ) (v : H) :
    ⟪x, smoothBallProj r ε Γ x v⟫_ℝ ≤ 0 := by
  have hramp : unitRamp (smoothBallLevel r ε x) = 1 :=
    unitRamp_eq_one_of_one_le ((one_le_smoothBallLevel_iff hr hε).mpr hx)
  rw [inner_smoothBallProj_eq r ε Γ hΓ.ne' v, hramp, one_mul, sub_nonpos]
  exact le_max_right 0 ⟪x, v⟫_ℝ

/-- Metric variational inequality for `smoothBallProj`: if `Γ` is strictly positive on nonzero
vectors and `M` is a right inverse of `Γ`, then for every `θ` with `‖θ‖ ≤ r` and all `x, v`,
`⟪θ - x, M v⟫_ℝ ≤ ⟪θ - x, M (smoothBallProj r ε Γ x v)⟫_ℝ` and
`-⟪θ - x, M (smoothBallProj r ε Γ x v)⟫_ℝ ≤ -⟪θ - x, M v⟫_ℝ`. -/
theorem inner_sub_le_inner_sub_smoothBallProj {r ε : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Γ : H →L[ℝ] H} {M : H →L[ℝ] H} {θ : H}
    (hr : 0 < r) (hε : 0 < ε) (hΓ : ∀ w ≠ 0, 0 < ⟪w, Γ w⟫_ℝ)
    (hM : ∀ w, Γ (M w) = w) (hθ : ‖θ‖ ≤ r) (x v : H) :
    ⟪θ - x, M v⟫_ℝ ≤ ⟪θ - x, M (smoothBallProj r ε Γ x v)⟫_ℝ ∧
      -⟪θ - x, M (smoothBallProj r ε Γ x v)⟫_ℝ ≤ -⟪θ - x, M v⟫_ℝ := by
  suffices h : ⟪θ - x, M v⟫_ℝ ≤ ⟪θ - x, M (smoothBallProj r ε Γ x v)⟫_ℝ from
    ⟨h, neg_le_neg h⟩
  by_cases hx : ‖x‖ ≤ r
  · rw [smoothBallProj_eq_self_of_norm_le hr hε hx]
  · push Not at hx
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; linarith
    have hΓx : 0 < ⟪x, Γ x⟫_ℝ := hΓ x hx0
    have hMG : M (Γ x) = x := by
      by_contra hne
      have hpos := hΓ (M (Γ x) - x) (sub_ne_zero.mpr hne)
      have hzero : Γ (M (Γ x) - x) = 0 := by rw [map_sub, hM (Γ x), sub_self]
      rw [hzero, inner_zero_right] at hpos
      exact lt_irrefl 0 hpos
    set c : ℝ := unitRamp (smoothBallLevel r ε x) * max 0 ⟪x, v⟫_ℝ / ⟪x, Γ x⟫_ℝ
    have hc : 0 ≤ c :=
      div_nonneg (mul_nonneg (unitRamp_nonneg _) (le_max_left 0 _)) hΓx.le
    have hMproj : M (smoothBallProj r ε Γ x v) = M v - c • x := by
      rw [smoothBallProj_def, map_sub, map_smul, hMG]
    rw [hMproj, inner_sub_right, inner_smul_right]
    have hrad : ⟪θ - x, x⟫_ℝ ≤ 0 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_nonpos]
      calc ⟪θ, x⟫_ℝ ≤ ‖θ‖ * ‖x‖ := real_inner_le_norm θ x
        _ ≤ r * ‖x‖ := mul_le_mul_of_nonneg_right hθ (norm_nonneg x)
        _ ≤ ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right hx.le (norm_nonneg x)
        _ = ‖x‖ ^ 2 := (sq ‖x‖).symm
    linarith [mul_nonpos_of_nonneg_of_nonpos hc hrad]

/-- Joint continuity of `(x, v) ↦ smoothBallProj r ε Γ x v` under uniform coercivity of `Γ`. -/
theorem continuous_smoothBallProj {r ε : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Γ : H →L[ℝ] H} (hr : 0 < r) (hε : 0 < ε)
    (hΓ : ∃ c > 0, ∀ w : H, c * ‖w‖ ^ 2 ≤ ⟪w, Γ w⟫_ℝ) :
    Continuous (fun p : H × H ↦ smoothBallProj r ε Γ p.1 p.2) := by
  obtain ⟨c, hc_pos, hc_bound⟩ := hΓ
  rw [continuous_iff_continuousAt]
  rintro ⟨x, v⟩
  by_cases hx : ‖x‖ < r
  · have hopen : IsOpen {q : H × H | ‖q.1‖ < r} :=
      isOpen_Iio.preimage (continuous_norm.comp continuous_fst)
    have hev : (fun q : H × H ↦ smoothBallProj r ε Γ q.1 q.2) =ᶠ[𝓝 (x, v)] Prod.snd :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun q hq ↦
        smoothBallProj_eq_self_of_norm_le hr hε (le_of_lt (by simpa using hq))
    exact continuousAt_snd.congr hev.symm
  · push Not at hx
    have hpos_den : ⟪x, Γ x⟫_ℝ ≠ 0 := by
      have h1 : 0 < c * ‖x‖ ^ 2 := mul_pos hc_pos (sq_pos_of_pos (hr.trans_le hx))
      exact (h1.trans_le (hc_bound x)).ne'
    have hnum : ContinuousAt
        (fun q : H × H ↦ unitRamp (smoothBallLevel r ε q.1) * max 0 ⟪q.1, q.2⟫_ℝ) (x, v) := by
      refine Continuous.continuousAt ?_
      exact (lipschitzWith_one_unitRamp.continuous.comp
        ((continuous_smoothBallLevel r ε).comp continuous_fst)).mul
        (continuous_const.max (continuous_fst.inner continuous_snd))
    have hden : ContinuousAt (fun q : H × H ↦ ⟪q.1, Γ q.1⟫_ℝ) (x, v) :=
      Continuous.continuousAt (continuous_fst.inner (Γ.continuous.comp continuous_fst))
    exact continuousAt_snd.sub ((hnum.div hden hpos_den).smul
      (Γ.continuous.comp continuous_fst).continuousAt)

end SmoothBallProjection

/-! ### Finite-Dimensional Positive-Definite Matrix Specialization -/

section MatrixSmoothBallProjection

private lemma inner_toEuclideanCLM_pos_of_posDef {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) {x : EuclideanSpace ℝ (Fin p)} (hx : x ≠ 0) :
    0 < ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ x⟫_ℝ := by
  rw [Matrix.inner_toEuclideanCLM]
  exact hΓ.dotProduct_mulVec_pos (fun h0 ↦ hx (WithLp.ofLp_injective 2 h0))

/-- Smooth metric ball projection specialized to `EuclideanSpace ℝ (Fin p)` with matrix gain `Γ`. -/
def matrixSmoothBallProj {p : ℕ} (r ε : ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x v : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  smoothBallProj r ε (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ) x v

/-- Definitional unfolding of `Optimization.matrixSmoothBallProj`. -/
theorem matrixSmoothBallProj_def {p : ℕ} (r ε : ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x v : EuclideanSpace ℝ (Fin p)) :
    matrixSmoothBallProj r ε Γ x v =
      smoothBallProj r ε (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ) x v := rfl

/-- Interior and inner-boundary invariance for `matrixSmoothBallProj`: when `‖x‖ ≤ r`,
`matrixSmoothBallProj r ε Γ x v = v`. -/
theorem matrixSmoothBallProj_eq_self_of_norm_le {p : ℕ} {r ε : ℝ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} {x v : EuclideanSpace ℝ (Fin p)}
    (hr : 0 < r) (hε : 0 < ε) (hx : ‖x‖ ≤ r) :
    matrixSmoothBallProj r ε Γ x v = v :=
  smoothBallProj_eq_self_of_norm_le hr hε hx

/-- Outer-boundary radial non-positivity for `matrixSmoothBallProj`: for `Γ.PosDef` and
`r + ε ≤ ‖x‖`, `⟪x, matrixSmoothBallProj r ε Γ x v⟫_ℝ ≤ 0`. -/
theorem inner_matrixSmoothBallProj_nonpos {p : ℕ} {r ε : ℝ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) {x : EuclideanSpace ℝ (Fin p)}
    (hr : 0 < r) (hε : 0 < ε) (hx : r + ε ≤ ‖x‖) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪x, matrixSmoothBallProj r ε Γ x v⟫_ℝ ≤ 0 := by
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; linarith
  exact inner_smoothBallProj_nonpos hr hε hx (inner_toEuclideanCLM_pos_of_posDef hΓ hx0) v

/-- Positive-definite matrix metric variational inequality: for `Γ.PosDef` and `‖θ‖ ≤ r`,
`⟪θ - x, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ v⟫_ℝ ≤
  ⟪θ - x, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ (matrixSmoothBallProj r ε Γ x v)⟫_ℝ`. -/
theorem inner_inv_le_inner_inv_matrixSmoothBallProj {p : ℕ} {r ε : ℝ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) {θ : EuclideanSpace ℝ (Fin p)}
    (hr : 0 < r) (hε : 0 < ε) (hθ : ‖θ‖ ≤ r) (x v : EuclideanSpace ℝ (Fin p)) :
    ⟪θ - x, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ v⟫_ℝ ≤
      ⟪θ - x, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ (matrixSmoothBallProj r ε Γ x v)⟫_ℝ := by
  have hM : ∀ w : EuclideanSpace ℝ (Fin p),
      Matrix.toEuclideanCLM (𝕜 := ℝ) Γ (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ w) = w := by
    intro w
    have hdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ * Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹) w = w
    rw [← map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)), Matrix.mul_nonsing_inv Γ hdet, map_one,
      one_apply_eq_self]
  exact (inner_sub_le_inner_sub_smoothBallProj hr hε
    (fun w hw ↦ inner_toEuclideanCLM_pos_of_posDef hΓ hw) hM hθ x v).1

/-- Joint continuity of `(x, v) ↦ matrixSmoothBallProj r ε Γ x v` for positive-definite `Γ` on
nonempty `Fin p`. -/
theorem continuous_matrixSmoothBallProj {p : ℕ} [NeZero p] {r ε : ℝ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) (hr : 0 < r) (hε : 0 < ε) :
    Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      matrixSmoothBallProj r ε Γ q.1 q.2) := by
  refine continuous_smoothBallProj hr hε ⟨hΓ.isHermitian.minEigenvalue, hΓ.minEigenvalue_pos,
    fun w ↦ ?_⟩
  rw [Matrix.inner_toEuclideanCLM]
  have hle : hΓ.isHermitian.minEigenvalue * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ Γ.mulVec w.ofLp := by
    have hdot : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    simpa only [hdot] using hΓ.isHermitian.minEigenvalue_mul_dotProduct_le w.ofLp
  exact hle

end MatrixSmoothBallProjection

/-! ### Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma finTwo_norm_sq_eq {a b : ℝ} :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma finTwo_inner_eq {a₁ b₁ a₂ b₂ : ℝ} :
    ⟪(WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)),
      WithLp.toLp 2 ![a₂, b₂]⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

private lemma diag_two_one_props :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
    Γ.PosDef ∧
      matrixSmoothBallProj 1 1 Γ x v = WithLp.toLp 2 ![0, 1] ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ v = WithLp.toLp 2 ![2, 1] ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ (matrixSmoothBallProj 1 1 Γ x v) =
        WithLp.toLp 2 ![0, 1] := by
  dsimp only
  set Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
  have hdiag : Γ = Matrix.diagonal ![(2 : ℝ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
  have hpos : Γ.PosDef := by
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hinv : Γ⁻¹ = Matrix.diagonal ![(1 / 2 : ℝ), 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hdiag, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
  have hnorm_x : ‖x‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), finTwo_norm_sq_eq]
    norm_num
  have hΓx : Matrix.toEuclideanCLM (𝕜 := ℝ) Γ x = WithLp.toLp 2 ![4, 0] := by
    rw [hdiag, Matrix.toEuclideanCLM_toLp]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]; norm_num
  have hproj : matrixSmoothBallProj 1 1 Γ x v = WithLp.toLp 2 ![0, 1] := by
    rw [matrixSmoothBallProj_def, smoothBallProj_def, smoothBallLevel_def, hnorm_x, hΓx]
    have h1 : (2 ^ 2 - (1 : ℝ) ^ 2) / (2 * 1 * 1 + 1 ^ 2) = 1 := by norm_num
    have h2 : ⟪x, v⟫_ℝ = 8 := by rw [finTwo_inner_eq]; norm_num
    have h3 : ⟪x, (WithLp.toLp 2 ![4, 0] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 8 := by
      rw [finTwo_inner_eq]; norm_num
    rw [h1, unitRamp_eq_one_of_one_le le_rfl, h2, h3]
    norm_num
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [v]
  have hinv_v : Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ v = WithLp.toLp 2 ![2, 1] := by
    rw [hinv, Matrix.toEuclideanCLM_toLp]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]; norm_num
  have hinv_proj : Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ (matrixSmoothBallProj 1 1 Γ x v) =
      WithLp.toLp 2 ![0, 1] := by
    rw [hproj, hinv, Matrix.toEuclideanCLM_toLp]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  exact ⟨hpos, hproj, hinv_v, hinv_proj⟩

/-- **Active `Fin 2` witness** for `Γ = !![2, 0; 0, 1]` at `r = 1`, `ε = 1`: exhibits strict
interior invariance (`‖x_in‖ = 1 / 2 ≤ 1`), outer-boundary radial orthogonality
(`⟪x_bd, matrixSmoothBallProj 1 1 Γ x_bd v⟫_ℝ = 0` at `‖x_bd‖ = 2`), and strict variational
improvement. -/
theorem matrixSmoothBallProj_active_witness_fin_two :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
    let x_in : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let x_bd : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
    Γ.PosDef ∧ ‖x_in‖ ≤ 1 ∧ matrixSmoothBallProj 1 1 Γ x_in v = v ∧
      ‖x_bd‖ = 2 ∧ ‖θ‖ ≤ 1 ∧
      ⟪x_bd, matrixSmoothBallProj 1 1 Γ x_bd v⟫_ℝ = 0 ∧
      ⟪θ - x_bd, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ v⟫_ℝ <
        ⟪θ - x_bd, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹
          (matrixSmoothBallProj 1 1 Γ x_bd v)⟫_ℝ := by
  dsimp only
  obtain ⟨hpos, hproj, hinv_v, hinv_proj⟩ := diag_two_one_props
  set Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
  set x_in : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  set x_bd : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  set θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
  have hnorm_in : ‖x_in‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), finTwo_norm_sq_eq]
    norm_num
  have hinv_in : matrixSmoothBallProj 1 1 Γ x_in v = v :=
    matrixSmoothBallProj_eq_self_of_norm_le zero_lt_one zero_lt_one hnorm_in
  have hnorm_bd : ‖x_bd‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), finTwo_norm_sq_eq]
    norm_num
  have hnorm_θ : ‖θ‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), finTwo_norm_sq_eq]
    norm_num
  have hrad_zero : ⟪x_bd, matrixSmoothBallProj 1 1 Γ x_bd v⟫_ℝ = 0 := by
    rw [hproj, finTwo_inner_eq]; norm_num
  have hsub : θ - x_bd = WithLp.toLp 2 ![-2, 1] := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [θ, x_bd]
  have hstrict : ⟪θ - x_bd, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ v⟫_ℝ <
      ⟪θ - x_bd, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹
        (matrixSmoothBallProj 1 1 Γ x_bd v)⟫_ℝ := by
    rw [hsub, hinv_v, hinv_proj, finTwo_inner_eq, finTwo_inner_eq]
    norm_num
  exact ⟨hpos, hnorm_in, hinv_in, hnorm_bd, hnorm_θ, hrad_zero, hstrict⟩

/-- **Sharpness `Fin 2` witness** for `‖θ‖ > r`: for `Γ = !![2, 0; 0, 1]`, `r = 1`, `ε = 1`,
`θ = ![3, 0]` (`‖θ‖ = 3 > 1`), `x = ![2, 0]`, and `v = ![4, 1]`, the metric variational
inequality fails strictly. -/
theorem matrixSmoothBallProj_sharpness_witness_fin_two :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
    Γ.PosDef ∧ 1 < ‖θ‖ ∧
      ⟪θ - x, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ (matrixSmoothBallProj 1 1 Γ x v)⟫_ℝ <
        ⟪θ - x, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ v⟫_ℝ := by
  dsimp only
  obtain ⟨hpos, _, hinv_v, hinv_proj⟩ := diag_two_one_props
  set Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  set θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
  have hnorm_θ : 1 < ‖θ‖ := by
    rw [← one_lt_sq_iff₀ (norm_nonneg _), finTwo_norm_sq_eq]
    norm_num
  have hsub : θ - x = WithLp.toLp 2 ![1, 0] := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [θ, x]; norm_num
  refine ⟨hpos, hnorm_θ, ?_⟩
  rw [hsub, hinv_v, hinv_proj, finTwo_inner_eq, finTwo_inner_eq]
  norm_num

end Witnesses

end Optimization
