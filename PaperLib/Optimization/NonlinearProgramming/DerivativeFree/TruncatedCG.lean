module

public import PaperLib.Optimization.TrustRegion.CauchyReduction
public import PaperLib.Optimization.TrustRegion.SteihaugCG

/-!
# Closed-Ball Ray Intersection and Cauchy Decrease for Truncated Conjugate Gradient

Specialization of the safeguarded Steihaug–Toint truncated conjugate gradient (TCG) method and
Cauchy-point decrease theory to closed Euclidean balls `Metric.closedBall (0 : E) Δ` in an
arbitrary real inner product space `E`, supporting derivative-free trust-region algorithms.

## Main declarations

- **Closed-ball ray intersection**: `PaperLib.Optimization.ballRayDiscriminant` (`_def`,
  `_zero_left`, `_zero_right`), `PaperLib.Optimization.ballRayRootPos` (`_def`, `_zero_left`,
  `_zero_right`, `_zero_left_of_nonneg`), `PaperLib.Optimization.ballRayRootNeg` (`_def`,
  `_zero_left`, `_zero_right`), `PaperLib.Optimization.norm_add_smul_sq_sub_sq`,
  `PaperLib.Optimization.inner_sq_lt_ballRayDiscriminant`,
  `PaperLib.Optimization.ballRayDiscriminant_pos`, `PaperLib.Optimization.ballRayRootPos_pos`,
  `PaperLib.Optimization.ballRayRootNeg_neg`,
  `PaperLib.Optimization.norm_add_smul_eq_iff_eq_ballRayRootPos`,
  `PaperLib.Optimization.norm_add_smul_le_iff_le_ballRayRootPos`,
  `PaperLib.Optimization.rayExitStep_closedBall_eq_ballRayRootPos`,
  `PaperLib.Optimization.norm_add_smul_rayExitStep_closedBall`.
- **Cauchy-point and TCG sufficient decrease**:
  `PaperLib.Optimization.quadObj_eq_quadraticModel`,
  `PaperLib.Optimization.quadraticModel_sub_add_eq_neg_quadObj`,
  `PaperLib.Optimization.cauchyDecrease_lower_bound`,
  `PaperLib.Optimization.neg_quadraticModel_cauchyPoint_ge`,
  `PaperLib.Optimization.norm_steihaugIter_p_le`,
  `PaperLib.Optimization.steihaugIter_one_p_eq_cauchyPoint`,
  `PaperLib.Optimization.quadObj_steihaugIter_le_cauchyPoint`,
  `PaperLib.Optimization.steihaugIter_sufficient_decrease`,
  `PaperLib.Optimization.centered_quadraticModel_steihaugIter_sufficient_decrease`.
-/

public section

open scoped InnerProductSpace
open Optimization

namespace PaperLib.Optimization

/-! ### Closed-Ball Ray Intersection -/

section BallRayIntersection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Half-discriminant `⟪p, d⟫_ℝ ^ 2 - ‖d‖ ^ 2 * (‖p‖ ^ 2 - Δ ^ 2)` of the closed-ball ray
intersection quadratic `‖p + α • d‖ ^ 2 - Δ ^ 2 = 0`. -/
noncomputable def ballRayDiscriminant (p d : E) (Δ : ℝ) : ℝ :=
  ⟪p, d⟫_ℝ ^ 2 - ‖d‖ ^ 2 * (‖p‖ ^ 2 - Δ ^ 2)

/-- Definitional unfolding of `ballRayDiscriminant`. -/
theorem ballRayDiscriminant_def (p d : E) (Δ : ℝ) :
    ballRayDiscriminant p d Δ = ⟪p, d⟫_ℝ ^ 2 - ‖d‖ ^ 2 * (‖p‖ ^ 2 - Δ ^ 2) := by rfl

@[simp, grind =]
theorem ballRayDiscriminant_zero_left (d : E) (Δ : ℝ) :
    ballRayDiscriminant 0 d Δ = ‖d‖ ^ 2 * Δ ^ 2 := by
  rw [ballRayDiscriminant_def]
  simp

@[simp, grind =]
theorem ballRayDiscriminant_zero_right (p : E) (Δ : ℝ) :
    ballRayDiscriminant p 0 Δ = 0 := by
  rw [ballRayDiscriminant_def]
  simp

/-- Positive-branch root `(-⟪p, d⟫_ℝ + √(ballRayDiscriminant p d Δ)) / ‖d‖ ^ 2` of the
closed-ball ray intersection quadratic `‖p + α • d‖ ^ 2 - Δ ^ 2 = 0`. -/
noncomputable def ballRayRootPos (p d : E) (Δ : ℝ) : ℝ :=
  (-⟪p, d⟫_ℝ + Real.sqrt (ballRayDiscriminant p d Δ)) / ‖d‖ ^ 2

/-- Definitional unfolding of `ballRayRootPos`. -/
theorem ballRayRootPos_def (p d : E) (Δ : ℝ) :
    ballRayRootPos p d Δ =
      (-⟪p, d⟫_ℝ + Real.sqrt (ballRayDiscriminant p d Δ)) / ‖d‖ ^ 2 := by rfl

@[simp, grind =]
theorem ballRayRootPos_zero_right (p : E) (Δ : ℝ) :
    ballRayRootPos p 0 Δ = 0 := by
  rw [ballRayRootPos_def]
  simp

@[simp, grind =]
theorem ballRayRootPos_zero_left (d : E) (Δ : ℝ) :
    ballRayRootPos 0 d Δ = |Δ| / ‖d‖ := by
  rw [ballRayRootPos_def, inner_zero_left, neg_zero, zero_add, ballRayDiscriminant_zero_left,
    Real.sqrt_mul (sq_nonneg ‖d‖), Real.sqrt_sq (norm_nonneg d), Real.sqrt_sq_eq_abs]
  by_cases hd : ‖d‖ = 0
  · simp [hd]
  · field_simp [hd]

/-- When `0 ≤ Δ` and `d ≠ 0`, `ballRayRootPos 0 d Δ = Δ / ‖d‖`. -/
theorem ballRayRootPos_zero_left_of_nonneg {d : E} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hd : d ≠ 0) :
    ballRayRootPos 0 d Δ = Δ / ‖d‖ := by
  have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  rw [ballRayRootPos_def, inner_zero_left, neg_zero, zero_add, ballRayDiscriminant_zero_left,
    Real.sqrt_mul (sq_nonneg ‖d‖), Real.sqrt_sq (norm_nonneg d), Real.sqrt_sq hΔ]
  field_simp [hdn]

/-- Companion negative-branch root `(-⟪p, d⟫_ℝ - √(ballRayDiscriminant p d Δ)) / ‖d‖ ^ 2` of
the closed-ball ray intersection quadratic `‖p + α • d‖ ^ 2 - Δ ^ 2 = 0`. -/
noncomputable def ballRayRootNeg (p d : E) (Δ : ℝ) : ℝ :=
  (-⟪p, d⟫_ℝ - Real.sqrt (ballRayDiscriminant p d Δ)) / ‖d‖ ^ 2

/-- Definitional unfolding of `ballRayRootNeg`. -/
theorem ballRayRootNeg_def (p d : E) (Δ : ℝ) :
    ballRayRootNeg p d Δ =
      (-⟪p, d⟫_ℝ - Real.sqrt (ballRayDiscriminant p d Δ)) / ‖d‖ ^ 2 := by rfl

@[simp, grind =]
theorem ballRayRootNeg_zero_right (p : E) (Δ : ℝ) :
    ballRayRootNeg p 0 Δ = 0 := by
  rw [ballRayRootNeg_def]
  simp

@[simp, grind =]
theorem ballRayRootNeg_zero_left (d : E) (Δ : ℝ) :
    ballRayRootNeg 0 d Δ = -(|Δ| / ‖d‖) := by
  rw [ballRayRootNeg_def, inner_zero_left, neg_zero, zero_sub, ballRayDiscriminant_zero_left,
    Real.sqrt_mul (sq_nonneg ‖d‖), Real.sqrt_sq (norm_nonneg d), Real.sqrt_sq_eq_abs]
  by_cases hd : ‖d‖ = 0
  · simp [hd]
  · field_simp [hd]

/-- Quadratic expansion of `‖p + α • d‖ ^ 2 - Δ ^ 2` as a polynomial in `α`. -/
theorem norm_add_smul_sq_sub_sq (p d : E) (Δ α : ℝ) :
    ‖p + α • d‖ ^ 2 - Δ ^ 2 =
      ‖d‖ ^ 2 * α ^ 2 + 2 * ⟪p, d⟫_ℝ * α + (‖p‖ ^ 2 - Δ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq (p + α • d), ← real_inner_self_eq_norm_sq p,
    ← real_inner_self_eq_norm_sq d, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_comm d p]
  simp only [conj_trivial]
  ring

/-- When `‖p‖ < Δ` and `d ≠ 0`, the half-discriminant strictly exceeds `⟪p, d⟫_ℝ ^ 2`. -/
theorem inner_sq_lt_ballRayDiscriminant {p d : E} {Δ : ℝ} (hp : ‖p‖ < Δ) (hd : d ≠ 0) :
    ⟪p, d⟫_ℝ ^ 2 < ballRayDiscriminant p d Δ := by
  have hdn_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hp_sq : ‖p‖ ^ 2 < Δ ^ 2 := by nlinarith [norm_nonneg p]
  rw [ballRayDiscriminant_def]
  nlinarith

/-- When `‖p‖ < Δ` and `d ≠ 0`, `ballRayDiscriminant p d Δ` is strictly positive. -/
theorem ballRayDiscriminant_pos {p d : E} {Δ : ℝ} (hp : ‖p‖ < Δ) (hd : d ≠ 0) :
    0 < ballRayDiscriminant p d Δ :=
  (sq_nonneg ⟪p, d⟫_ℝ).trans_lt (inner_sq_lt_ballRayDiscriminant hp hd)

private lemma abs_inner_lt_sqrt_ballRayDiscriminant {p d : E} {Δ : ℝ}
    (hp : ‖p‖ < Δ) (hd : d ≠ 0) :
    |⟪p, d⟫_ℝ| < Real.sqrt (ballRayDiscriminant p d Δ) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (inner_sq_lt_ballRayDiscriminant hp hd)

/-- When `‖p‖ < Δ` and `d ≠ 0`, `ballRayRootPos p d Δ` is strictly positive. -/
theorem ballRayRootPos_pos {p d : E} {Δ : ℝ} (hp : ‖p‖ < Δ) (hd : d ≠ 0) :
    0 < ballRayRootPos p d Δ := by
  have hdn_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hsqrt : |⟪p, d⟫_ℝ| < Real.sqrt (ballRayDiscriminant p d Δ) :=
    abs_inner_lt_sqrt_ballRayDiscriminant hp hd
  have hnum : 0 < -⟪p, d⟫_ℝ + Real.sqrt (ballRayDiscriminant p d Δ) := by
    linarith [le_abs_self ⟪p, d⟫_ℝ]
  rw [ballRayRootPos_def]
  exact div_pos hnum hdn_pos

/-- When `‖p‖ < Δ` and `d ≠ 0`, `ballRayRootNeg p d Δ` is strictly negative. -/
theorem ballRayRootNeg_neg {p d : E} {Δ : ℝ} (hp : ‖p‖ < Δ) (hd : d ≠ 0) :
    ballRayRootNeg p d Δ < 0 := by
  have hdn_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hsqrt : |⟪p, d⟫_ℝ| < Real.sqrt (ballRayDiscriminant p d Δ) :=
    abs_inner_lt_sqrt_ballRayDiscriminant hp hd
  have hnum : -⟪p, d⟫_ℝ - Real.sqrt (ballRayDiscriminant p d Δ) < 0 := by
    linarith [neg_le_abs ⟪p, d⟫_ℝ]
  rw [ballRayRootNeg_def]
  exact div_neg_of_neg_of_pos hnum hdn_pos

private lemma norm_add_smul_sq_sub_sq_eq_mul_roots {p d : E} {Δ : ℝ}
    (hp : ‖p‖ < Δ) (hd : d ≠ 0) (α : ℝ) :
    ‖p + α • d‖ ^ 2 - Δ ^ 2 =
      ‖d‖ ^ 2 * (α - ballRayRootNeg p d Δ) * (α - ballRayRootPos p d Δ) := by
  have hdn : ‖d‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hd)).ne'
  have hD : 0 ≤ ballRayDiscriminant p d Δ := (ballRayDiscriminant_pos hp hd).le
  have hsq : Real.sqrt (ballRayDiscriminant p d Δ) ^ 2 = ballRayDiscriminant p d Δ :=
    Real.sq_sqrt hD
  rw [norm_add_smul_sq_sub_sq, ballRayRootNeg_def, ballRayRootPos_def]
  field_simp [hdn]
  calc ‖d‖ ^ 2 * (α * (‖d‖ ^ 2 * α + 2 * ⟪p, d⟫_ℝ) + (‖p‖ ^ 2 - Δ ^ 2))
      = ‖d‖ ^ 4 * α ^ 2 + 2 * ‖d‖ ^ 2 * ⟪p, d⟫_ℝ * α + ‖d‖ ^ 2 * (‖p‖ ^ 2 - Δ ^ 2) := by
          ring
    _ = (‖d‖ ^ 2 * α + ⟪p, d⟫_ℝ) ^ 2 - ballRayDiscriminant p d Δ := by
          rw [ballRayDiscriminant_def]; ring
    _ = (‖d‖ ^ 2 * α + ⟪p, d⟫_ℝ) ^ 2 - Real.sqrt (ballRayDiscriminant p d Δ) ^ 2 := by
          rw [hsq]
    _ = (‖d‖ ^ 2 * α - (-⟪p, d⟫_ℝ - Real.sqrt (ballRayDiscriminant p d Δ))) *
          (‖d‖ ^ 2 * α - (-⟪p, d⟫_ℝ + Real.sqrt (ballRayDiscriminant p d Δ))) := by ring

/-- For `‖p‖ < Δ`, `d ≠ 0`, and `α ≥ 0`, `‖p + α • d‖ = Δ` iff `α = ballRayRootPos p d Δ`. -/
theorem norm_add_smul_eq_iff_eq_ballRayRootPos {p d : E} {Δ α : ℝ}
    (hp : ‖p‖ < Δ) (hd : d ≠ 0) (hα : 0 ≤ α) :
    ‖p + α • d‖ = Δ ↔ α = ballRayRootPos p d Δ := by
  have hΔ : 0 < Δ := (norm_nonneg p).trans_lt hp
  have hdn_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hneg : ballRayRootNeg p d Δ < 0 := ballRayRootNeg_neg hp hd
  have hfac : 0 < ‖d‖ ^ 2 * (α - ballRayRootNeg p d Δ) :=
    mul_pos hdn_pos (by linarith)
  constructor
  · intro heq
    have hzero : ‖p + α • d‖ ^ 2 - Δ ^ 2 = 0 := by rw [heq, sub_self]
    rw [norm_add_smul_sq_sub_sq_eq_mul_roots hp hd] at hzero
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact absurd h1 hfac.ne'
    · linarith
  · intro hroot
    have hzero : ‖p + α • d‖ ^ 2 - Δ ^ 2 = 0 := by
      rw [norm_add_smul_sq_sub_sq_eq_mul_roots hp hd, hroot, sub_self, mul_zero]
    have hsq : ‖p + α • d‖ ^ 2 = Δ ^ 2 := sub_eq_zero.mp hzero
    nlinarith [norm_nonneg (p + α • d)]

/-- For `‖p‖ < Δ`, `d ≠ 0`, and `α ≥ 0`, `‖p + α • d‖ ≤ Δ` iff `α ≤ ballRayRootPos p d Δ`. -/
theorem norm_add_smul_le_iff_le_ballRayRootPos {p d : E} {Δ α : ℝ}
    (hp : ‖p‖ < Δ) (hd : d ≠ 0) (hα : 0 ≤ α) :
    ‖p + α • d‖ ≤ Δ ↔ α ≤ ballRayRootPos p d Δ := by
  have hΔ : 0 < Δ := (norm_nonneg p).trans_lt hp
  have hdn_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hneg : ballRayRootNeg p d Δ < 0 := ballRayRootNeg_neg hp hd
  have hfac : 0 < ‖d‖ ^ 2 * (α - ballRayRootNeg p d Δ) :=
    mul_pos hdn_pos (by linarith)
  constructor
  · intro hle
    have hnonpos : ‖p + α • d‖ ^ 2 - Δ ^ 2 ≤ 0 := by
      nlinarith [norm_nonneg (p + α • d)]
    rw [norm_add_smul_sq_sub_sq_eq_mul_roots hp hd] at hnonpos
    have h2 : α - ballRayRootPos p d Δ ≤ 0 := nonpos_of_mul_nonpos_right hnonpos hfac
    linarith
  · intro hle
    have hnonpos : ‖p + α • d‖ ^ 2 - Δ ^ 2 ≤ 0 := by
      rw [norm_add_smul_sq_sub_sq_eq_mul_roots hp hd]
      exact mul_nonpos_of_nonneg_of_nonpos hfac.le (sub_nonpos.mpr hle)
    nlinarith [norm_nonneg (p + α • d)]

/-- Exact identification of `rayExitStep` for `Metric.closedBall (0 : E) Δ` from an interior
point `‖p‖ < Δ` along a nonzero direction `d ≠ 0`. -/
theorem rayExitStep_closedBall_eq_ballRayRootPos {p d : E} {Δ : ℝ}
    (hp : ‖p‖ < Δ) (hd : d ≠ 0) :
    rayExitStep (Metric.closedBall (0 : E) Δ) p d = ballRayRootPos p d Δ := by
  have hpos : 0 < ballRayRootPos p d Δ := ballRayRootPos_pos hp hd
  refine le_antisymm ?_ ?_
  · refine rayExitStep_le hpos.le fun τ hτ hmem ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact (norm_add_smul_le_iff_le_ballRayRootPos hp hd hτ).mp hmem
  · refine le_rayExitStep (bddAbove_rayExitSet_of_isBounded Metric.isBounded_closedBall p hd)
      hpos.le ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_smul_le_iff_le_ballRayRootPos hp hd hpos.le).mpr le_rfl

/-- Stepping from `‖p‖ < Δ` along `d ≠ 0` by `rayExitStep (Metric.closedBall 0 Δ) p d` hits
the sphere `‖p + τ • d‖ = Δ`. -/
theorem norm_add_smul_rayExitStep_closedBall {p d : E} {Δ : ℝ}
    (hp : ‖p‖ < Δ) (hd : d ≠ 0) :
    ‖p + rayExitStep (Metric.closedBall (0 : E) Δ) p d • d‖ = Δ := by
  rw [rayExitStep_closedBall_eq_ballRayRootPos hp hd]
  exact (norm_add_smul_eq_iff_eq_ballRayRootPos hp hd (ballRayRootPos_pos hp hd).le).mpr rfl

end BallRayIntersection

/-! ### Cauchy Point and Steihaug–Toint TCG Sufficient Decrease -/

section CauchyAndTCGDecrease

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Identification of `quadObj g H p` with `quadraticModel 0 g H 0 p`. -/
theorem quadObj_eq_quadraticModel (g : E) (H : E →L[ℝ] E) (p : E) :
    quadObj g H p = quadraticModel 0 g H 0 p := by
  rw [quadObj_def, quadraticModel_def, sub_zero, zero_add]

/-- Centered quadratic model decrease `q(x₀) - q(x₀ + p)` equals `-quadObj g H p`. -/
theorem quadraticModel_sub_add_eq_neg_quadObj (c : ℝ) (g : E) (H : E →L[ℝ] E) (x₀ p : E) :
    quadraticModel c g H x₀ x₀ - quadraticModel c g H x₀ (x₀ + p) = -quadObj g H p := by
  rw [quadraticModel_self, quadraticModel_add, quadObj_def]
  ring

/-- **Cauchy sufficient decrease lower bound**: for any bounded linear operator `B` with
`‖B‖ ≤ κ_B` (`0 < κ_B`), `0 ≤ Δ`, and any step `u` satisfying `IsCauchyDecrease B g Δ u`,
`-quadraticModel 0 g B 0 u ≥ (1 / 2) * ‖g‖ * min Δ (‖g‖ / κ_B)`. -/
theorem cauchyDecrease_lower_bound {B : E →L[ℝ] E} {g : E} {Δ κ_B : ℝ}
    (hΔ : 0 ≤ Δ) (hκ_B : 0 < κ_B) (hB : ‖B‖ ≤ κ_B) {u : E}
    (hu : IsCauchyDecrease B g Δ u) :
    (1 / 2 : ℝ) * ‖g‖ * min Δ (‖g‖ / κ_B) ≤ -quadraticModel 0 g B 0 u := by
  by_cases hg : g = 0
  · have hnonpos : quadraticModel 0 g B 0 u ≤ 0 := hu.nonpos
    rw [hg, norm_zero, mul_zero, zero_mul]
    rw [hg] at hnonpos
    linarith
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hg_ne : ‖g‖ ≠ 0 := hg_pos.ne'
    set s : ℝ := min Δ (‖g‖ / κ_B)
    have hs_nonneg : 0 ≤ s := le_min hΔ (div_nonneg hg_pos.le hκ_B.le)
    set t : ℝ := s / ‖g‖
    have ht_nonneg : 0 ≤ t := div_nonneg hs_nonneg hg_pos.le
    have htg : t * ‖g‖ = s := div_mul_cancel₀ s hg_ne
    have htΔ : ‖(-t) • g‖ ≤ Δ := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg ht_nonneg, htg]
      exact min_le_left _ _
    have hray : quadraticModel 0 g B 0 u ≤ quadraticModel 0 g B 0 ((-t) • g) :=
      hu.le_ray ht_nonneg htΔ
    have hq_ray :
        quadraticModel 0 g B 0 ((-t) • g) =
          -t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ := by
      rw [quadraticModel_def, sub_zero, zero_add, map_smul, inner_smul_right, inner_smul_left,
        inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      ring
    have hcurv : ⟪g, B g⟫_ℝ ≤ κ_B * ‖g‖ ^ 2 := by
      calc ⟪g, B g⟫_ℝ ≤ |⟪g, B g⟫_ℝ| := le_abs_self _
        _ ≤ ‖g‖ * ‖B g‖ := abs_real_inner_le_norm g (B g)
        _ ≤ ‖g‖ * (‖B‖ * ‖g‖) := mul_le_mul_of_nonneg_left (B.le_opNorm g) hg_pos.le
        _ ≤ ‖g‖ * (κ_B * ‖g‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hg_pos.le) hg_pos.le
        _ = κ_B * ‖g‖ ^ 2 := by ring
    have hquad_le :
        -t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ ≤
          -s * ‖g‖ + (1 / 2 : ℝ) * κ_B * s ^ 2 := by
      have h1 :
          (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ ≤ (1 / 2 : ℝ) * t ^ 2 * (κ_B * ‖g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcurv (by positivity)
      have h2 : -t * ‖g‖ ^ 2 = -s * ‖g‖ := by
        calc -t * ‖g‖ ^ 2 = -(t * ‖g‖) * ‖g‖ := by ring
          _ = -s * ‖g‖ := by rw [htg]
      have h3 : (1 / 2 : ℝ) * t ^ 2 * (κ_B * ‖g‖ ^ 2) = (1 / 2 : ℝ) * κ_B * s ^ 2 := by
        calc (1 / 2 : ℝ) * t ^ 2 * (κ_B * ‖g‖ ^ 2) = (1 / 2 : ℝ) * κ_B * (t * ‖g‖) ^ 2 := by ring
          _ = (1 / 2 : ℝ) * κ_B * s ^ 2 := by rw [htg]
      linarith
    have hs_le : κ_B * s ≤ ‖g‖ := (le_div_iff₀' hκ_B).mp (min_le_right _ _)
    have hhalf_le : (1 / 2 : ℝ) * κ_B * s ^ 2 ≤ (1 / 2 : ℝ) * ‖g‖ * s := by
      calc (1 / 2 : ℝ) * κ_B * s ^ 2 = (1 / 2 : ℝ) * s * (κ_B * s) := by ring
        _ ≤ (1 / 2 : ℝ) * s * ‖g‖ := mul_le_mul_of_nonneg_left hs_le (by positivity)
        _ = (1 / 2 : ℝ) * ‖g‖ * s := by ring
    linarith

/-- Cauchy sufficient decrease bound specialized to `cauchyPoint B g Δ`. -/
theorem neg_quadraticModel_cauchyPoint_ge (g : E) {B : E →L[ℝ] E} {Δ κ_B : ℝ}
    (hΔ : 0 ≤ Δ) (hκ_B : 0 < κ_B) (hB : ‖B‖ ≤ κ_B) :
    (1 / 2 : ℝ) * ‖g‖ * min Δ (‖g‖ / κ_B) ≤
      -quadraticModel 0 g B 0 (cauchyPoint B g Δ) :=
  cauchyDecrease_lower_bound hΔ hκ_B hB (isCauchyDecrease_cauchyPoint B g hΔ)

/-- Every Steihaug–Toint TCG iterate on `Metric.closedBall (0 : E) Δ` (`0 ≤ Δ`) satisfies
`‖p_k‖ ≤ Δ`. -/
theorem norm_steihaugIter_p_le (g : E) (H : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (tol : ℝ) (k : ℕ) :
    ‖(steihaugIter g H (Metric.closedBall (0 : E) Δ) tol k).p‖ ≤ Δ := by
  have hmem := steihaugIter_mem Metric.isClosed_closedBall (convex_closedBall (0 : E) Δ)
    Metric.isBounded_closedBall (by simpa using hΔ) g H tol k
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

/-- When `0 < Δ`, `0 ≤ tol`, and `tol = 0 ∨ tol < ‖g‖ ∨ g = 0`, the first Steihaug–Toint
TCG iterate on `Metric.closedBall (0 : E) Δ` coincides with `cauchyPoint H g Δ`. -/
theorem steihaugIter_one_p_eq_cauchyPoint {g : E} (H : E →L[ℝ] E) {Δ tol : ℝ}
    (hΔ : 0 < Δ) (htol : 0 ≤ tol) (htol_lt : tol = 0 ∨ tol < ‖g‖ ∨ g = 0) :
    (steihaugIter g H (Metric.closedBall (0 : E) Δ) tol 1).p = cauchyPoint H g Δ := by
  set S : Set E := Metric.closedBall (0 : E) Δ
  by_cases hg : g = 0
  · have hh0 : (steihaugIter g H S tol 0).halted = true := by
      rw [steihaugIter_zero, steihaugInit_halted, hg, norm_zero]
      exact ite_eq_left_iff.mpr fun h ↦ absurd htol h
    rw [steihaugIter_succ, steihaugStep_of_halted hh0, steihaugIter_zero, steihaugInit_p,
      hg, cauchyPoint_zero_grad]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hlt : tol < ‖g‖ := by
      rcases htol_lt with rfl | h | rfl
      · exact hg_pos
      · exact h
      · exact absurd rfl hg
    have hh0 : (steihaugIter g H S tol 0).halted = false := by
      rw [steihaugIter_zero, steihaugInit_halted]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge
    have hτ : rayExitStep S 0 (-g) = Δ / ‖g‖ := by
      have hp0 : ‖(0 : E)‖ < Δ := by simpa using hΔ
      have hd_ne : -g ≠ 0 := neg_ne_zero.mpr hg
      rw [rayExitStep_closedBall_eq_ballRayRootPos hp0 hd_ne,
        ballRayRootPos_zero_left_of_nonneg hΔ.le hd_ne, norm_neg]
    have hκ_eq :
        ⟪(steihaugIter g H S tol 0).d, H (steihaugIter g H S tol 0).d⟫_ℝ = ⟪g, H g⟫_ℝ := by
      rw [steihaugIter_zero, steihaugInit_d, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    by_cases hκ : ⟪g, H g⟫_ℝ ≤ 0
    · have hκ0 : ⟪(steihaugIter g H S tol 0).d, H (steihaugIter g H S tol 0).d⟫_ℝ ≤ 0 := by
        rwa [hκ_eq]
      have hcurv : Δ * ⟪g, H g⟫_ℝ < ‖g‖ ^ 3 :=
        (mul_nonpos_of_nonneg_of_nonpos hΔ.le hκ).trans_lt (pow_pos hg_pos 3)
      rw [steihaugIter_succ, steihaugStep_of_nonpos_curv hh0 hκ0]; dsimp only
      rw [steihaugIter_zero, steihaugInit_p, steihaugInit_d, zero_add, hτ, smul_neg,
        ← neg_smul, cauchyPoint_of_lt hΔ hg hcurv]
    · have hκ_pos : 0 < ⟪g, H g⟫_ℝ := lt_of_not_ge hκ
      have hκ0_pos : 0 < ⟪(steihaugIter g H S tol 0).d, H (steihaugIter g H S tol 0).d⟫_ℝ := by
        rwa [hκ_eq]
      by_cases hb : Δ * ⟪g, H g⟫_ℝ ≤ ‖g‖ ^ 3
      · have hτ_le :
            rayExitStep S (steihaugIter g H S tol 0).p (steihaugIter g H S tol 0).d ≤
              ‖(steihaugIter g H S tol 0).r‖ ^ 2 /
                ⟪(steihaugIter g H S tol 0).d, H (steihaugIter g H S tol 0).d⟫_ℝ := by
          rw [steihaugIter_zero, steihaugInit_p, steihaugInit_r, steihaugInit_d, hτ,
            map_neg, inner_neg_left, inner_neg_right, neg_neg,
            div_le_div_iff₀ hg_pos hκ_pos]
          linarith [show ‖g‖ ^ 3 = ‖g‖ ^ 2 * ‖g‖ by ring]
        rw [steihaugIter_succ, steihaugStep_of_boundary hh0 hκ0_pos hτ_le]; dsimp only
        rw [steihaugIter_zero, steihaugInit_p, steihaugInit_d, zero_add, hτ, smul_neg, ← neg_smul]
        rcases hb.eq_or_lt with heq | hlt_curv
        · rw [cauchyPoint_of_le hΔ hg heq.symm.le]
          have hstep : ‖g‖ ^ 2 / ⟪g, H g⟫_ℝ = Δ / ‖g‖ := by
            rw [div_eq_div_iff hκ_pos.ne' hg_pos.ne']
            linarith [show ‖g‖ ^ 3 = ‖g‖ ^ 2 * ‖g‖ by ring]
          rw [hstep]
        · rw [cauchyPoint_of_lt hΔ hg hlt_curv]
      · have hcurv_le : ‖g‖ ^ 3 ≤ Δ * ⟪g, H g⟫_ℝ := le_of_not_ge hb
        have hα_lt :
            ‖(steihaugIter g H S tol 0).r‖ ^ 2 /
              ⟪(steihaugIter g H S tol 0).d, H (steihaugIter g H S tol 0).d⟫_ℝ <
            rayExitStep S (steihaugIter g H S tol 0).p (steihaugIter g H S tol 0).d := by
          rw [steihaugIter_zero, steihaugInit_p, steihaugInit_r, steihaugInit_d, hτ,
            map_neg, inner_neg_left, inner_neg_right, neg_neg,
            div_lt_div_iff₀ hκ_pos hg_pos]
          linarith [lt_of_not_ge hb, show ‖g‖ ^ 3 = ‖g‖ ^ 2 * ‖g‖ by ring]
        have hint : IsInteriorStep H S (steihaugIter g H S tol 0) :=
          ⟨hh0, hκ0_pos, hα_lt⟩
        rw [steihaugIter_succ, steihaugStep_of_interior hint]; dsimp only
        rw [steihaugIter_zero, steihaugInit_p, steihaugInit_r, steihaugInit_d, zero_add,
          map_neg, inner_neg_left, inner_neg_right, neg_neg, smul_neg, ← neg_smul,
          cauchyPoint_of_le hΔ hg hcurv_le]

/-- For symmetric `H`, `0 ≤ Δ`, `0 ≤ tol`, `tol = 0 ∨ tol < ‖g‖ ∨ g = 0`, and `1 ≤ k`, every
Steihaug–Toint TCG iterate improves on the Cauchy point:
`quadObj g H p_k ≤ quadraticModel 0 g H 0 (cauchyPoint H g Δ)`. -/
theorem quadObj_steihaugIter_le_cauchyPoint {g : E} {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {Δ tol : ℝ} (hΔ : 0 ≤ Δ) (htol : 0 ≤ tol)
    (htol_lt : tol = 0 ∨ tol < ‖g‖ ∨ g = 0) {k : ℕ} (hk : 1 ≤ k) :
    quadObj g H (steihaugIter g H (Metric.closedBall (0 : E) Δ) tol k).p ≤
      quadraticModel 0 g H 0 (cauchyPoint H g Δ) := by
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · have hnorm : ‖(steihaugIter g H (Metric.closedBall (0 : E) 0) tol k).p‖ ≤ 0 :=
      norm_steihaugIter_p_le g H le_rfl tol k
    have hp0 : (steihaugIter g H (Metric.closedBall (0 : E) 0) tol k).p = 0 :=
      norm_le_zero_iff.mp hnorm
    rw [hp0, quadObj_zero, cauchyPoint_zero_radius, quadraticModel_self]
  · have hanti :
        quadObj g H (steihaugIter g H (Metric.closedBall (0 : E) Δ) tol k).p ≤
          quadObj g H (steihaugIter g H (Metric.closedBall (0 : E) Δ) tol 1).p :=
      quadObj_steihaugIter_antitone hH g (Metric.closedBall (0 : E) Δ) tol hk
    rw [steihaugIter_one_p_eq_cauchyPoint H hΔ_pos htol htol_lt] at hanti
    rwa [← quadObj_eq_quadraticModel g H (cauchyPoint H g Δ)]

/-- **Steihaug–Toint TCG sufficient decrease**: for symmetric `H` with `‖H‖ ≤ κ_B` (`0 < κ_B`),
`0 ≤ Δ`, `0 ≤ tol`, `tol = 0 ∨ tol < ‖g‖ ∨ g = 0`, and `1 ≤ k`,
`(1 / 2) * ‖g‖ * min Δ (‖g‖ / κ_B) ≤ -quadObj g H p_k`. -/
theorem steihaugIter_sufficient_decrease {g : E} {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {Δ κ_B tol : ℝ} (hΔ : 0 ≤ Δ)
    (hκ_B : 0 < κ_B) (hHB : ‖H‖ ≤ κ_B) (htol : 0 ≤ tol)
    (htol_lt : tol = 0 ∨ tol < ‖g‖ ∨ g = 0) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) * ‖g‖ * min Δ (‖g‖ / κ_B) ≤
      -quadObj g H (steihaugIter g H (Metric.closedBall (0 : E) Δ) tol k).p := by
  have h1 := quadObj_steihaugIter_le_cauchyPoint hH hΔ htol htol_lt hk
  have h2 := neg_quadraticModel_cauchyPoint_ge g hΔ hκ_B hHB
  linarith

/-- **Centered quadratic model TCG sufficient decrease**: for any center `x₀ : E` and value
`c : ℝ`, symmetric `H` with `‖H‖ ≤ κ_B` (`0 < κ_B`), `0 ≤ Δ`, `0 ≤ tol`,
`tol = 0 ∨ tol < ‖g‖ ∨ g = 0`, and `1 ≤ k`,
`(1 / 2) * ‖g‖ * min Δ (‖g‖ / κ_B) ≤ q(x₀) - q(x₀ + p_k)`. -/
theorem centered_quadraticModel_steihaugIter_sufficient_decrease (c : ℝ) (x₀ : E)
    {g : E} {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {Δ κ_B tol : ℝ}
    (hΔ : 0 ≤ Δ) (hκ_B : 0 < κ_B) (hHB : ‖H‖ ≤ κ_B) (htol : 0 ≤ tol)
    (htol_lt : tol = 0 ∨ tol < ‖g‖ ∨ g = 0) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) * ‖g‖ * min Δ (‖g‖ / κ_B) ≤
      quadraticModel c g H x₀ x₀ -
        quadraticModel c g H x₀
          (x₀ + (steihaugIter g H (Metric.closedBall (0 : E) Δ) tol k).p) := by
  rw [quadraticModel_sub_add_eq_neg_quadObj]
  exact steihaugIter_sufficient_decrease hH hΔ hκ_B hHB htol htol_lt hk

end CauchyAndTCGDecrease

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private def mkVec2 (a b : ℝ) : Vec2 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

private lemma mkVec2_inner (a b c d : ℝ) :
    ⟪mkVec2 a b, mkVec2 c d⟫_ℝ = a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change c * a + d * b = a * c + b * d
  ring

private lemma mkVec2_norm_sq (a b : ℝ) : ‖mkVec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, mkVec2_inner]
  ring

private lemma mkVec2_norm_eq {a b c : ℝ} (hc : 0 ≤ c) (hsq : a ^ 2 + b ^ 2 = c ^ 2) :
    ‖mkVec2 a b‖ = c := by
  have h1 : ‖mkVec2 a b‖ ^ 2 = c ^ 2 := by rw [mkVec2_norm_sq, hsq]
  nlinarith [norm_nonneg (mkVec2 a b)]

private noncomputable def diagCLM2 (d₀ d₁ : ℝ) : Vec2 →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ mkVec2 (d₀ * v 0) (d₁ * v 1)
      map_add' := fun u v ↦ by ext i; fin_cases i <;> (simp [mkVec2]; ring)
      map_smul' := fun t v ↦ by ext i; fin_cases i <;> (simp [mkVec2]; ring) }

private lemma diagCLM2_apply (d₀ d₁ a b : ℝ) :
    diagCLM2 d₀ d₁ (mkVec2 a b) = mkVec2 (d₀ * a) (d₁ * b) := by
  ext i; fin_cases i <;> simp [diagCLM2, mkVec2]

private lemma diagCLM2_isSymmetric (d₀ d₁ : ℝ) :
    (diagCLM2 d₀ d₁ : Vec2 →ₗ[ℝ] Vec2).IsSymmetric := by
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  change v 0 * (d₀ * u 0) + v 1 * (d₁ * u 1) = (d₀ * v 0) * u 0 + (d₁ * v 1) * u 1
  ring

private lemma diagCLM2_opNorm_le {d₀ d₁ C : ℝ} (hC : 0 ≤ C)
    (h0 : d₀ ^ 2 ≤ C ^ 2) (h1 : d₁ ^ 2 ≤ C ^ 2) : ‖diagCLM2 d₀ d₁‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound (diagCLM2 d₀ d₁) hC fun v ↦ ?_
  have hsq : ‖diagCLM2 d₀ d₁ v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq (diagCLM2 d₀ d₁ v),
      ← real_inner_self_eq_norm_sq v,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    change (d₀ * v 0) * (d₀ * v 0) + (d₁ * v 1) * (d₁ * v 1) ≤ C ^ 2 * (v 0 * v 0 + v 1 * v 1)
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  nlinarith [norm_nonneg (diagCLM2 d₀ d₁ v), norm_nonneg v, mul_nonneg hC (norm_nonneg v)]

/-- **Off-center closed-ball ray intersection witness on `EuclideanSpace ℝ (Fin 2)`**:
for `p = (3 / 5, 0)`, `d = (0, 4 / 5)`, and `Δ = 1`, we have `‖p‖ = 3 / 5 < 1`, `d ≠ 0`,
`ballRayDiscriminant p d 1 = 256 / 625`,
`ballRayRootPos p d 1 = 1 = rayExitStep (closedBall 0 1) p d`,
`ballRayRootNeg p d 1 = -1`, and `‖p + 1 • d‖ = 1`. -/
private theorem finTwo_ballRayRootPos_witness :
    let p : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (3 / 5 : ℝ) else 0)
    let d : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 4 / 5)
    let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    ‖p‖ < 1 ∧ d ≠ 0 ∧
      ballRayDiscriminant p d 1 = 256 / 625 ∧
      ballRayRootPos p d 1 = 1 ∧
      ballRayRootNeg p d 1 = -1 ∧
      rayExitStep S p d = 1 ∧
      ‖p + (1 : ℝ) • d‖ = 1 := by
  dsimp only
  set p : Vec2 := mkVec2 (3 / 5) 0
  set d : Vec2 := mkVec2 0 (4 / 5)
  set S : Set Vec2 := Metric.closedBall (0 : Vec2) 1
  have hp_norm : ‖p‖ = 3 / 5 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hd_norm : ‖d‖ = 4 / 5 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hp_lt : ‖p‖ < 1 := by rw [hp_norm]; norm_num
  have hd_ne : d ≠ 0 := norm_pos_iff.mp (by rw [hd_norm]; norm_num)
  have hpd : ⟪p, d⟫_ℝ = 0 := by rw [mkVec2_inner]; norm_num
  have hdisc : ballRayDiscriminant p d 1 = 256 / 625 := by
    rw [ballRayDiscriminant_def, hpd, hp_norm, hd_norm]; norm_num
  have hsqrt : Real.sqrt (ballRayDiscriminant p d 1) = 16 / 25 := by
    rw [hdisc, show (256 / 625 : ℝ) = (16 / 25) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpos : ballRayRootPos p d 1 = 1 := by
    rw [ballRayRootPos_def, hpd, hsqrt, hd_norm]; norm_num
  have hneg : ballRayRootNeg p d 1 = -1 := by
    rw [ballRayRootNeg_def, hpd, hsqrt, hd_norm]; norm_num
  have hray : rayExitStep S p d = 1 := by
    rw [rayExitStep_closedBall_eq_ballRayRootPos hp_lt hd_ne, hpos]
  have hbd : ‖p + (1 : ℝ) • d‖ = 1 :=
    (norm_add_smul_eq_iff_eq_ballRayRootPos hp_lt hd_ne zero_le_one).mpr hpos.symm
  exact ⟨hp_lt, hd_ne, hdisc, hpos, hneg, hray, hbd⟩

/-- **TCG sufficient decrease witnesses on `EuclideanSpace ℝ (Fin 2)`**:
1. *Positive-definite 2-step interior CG*: for `H₁ = diag(2, 3)` (`2 * ‖v‖ ^ 2 ≤ ⟪v, H₁ v⟫`,
   `‖H₁‖ ≤ 3`), `g₁ = (1, 1)`, `Δ = 1`, and `tol = 0`, `p₁ = cauchyPoint H₁ g₁ 1 = -(2 / 5) • g₁`,
   `p₂ = (-1 / 2, -1 / 3)`, `quadObj g₁ H₁ p₂ = -5 / 12 < -2 / 5 = quadObj g₁ H₁ p₁`, and
   sufficient decrease `1 / 3 ≤ -quadObj g₁ H₁ p_k` holds for both `k = 1` and `k = 2`.
2. *Indefinite negative-curvature boundary truncation*: for `H₂ = diag(1, -2)` (`‖H₂‖ ≤ 2`,
   eigenvalues `1` and `-2`), `g₂ = (3, 4)`, `Δ = 1`, and `tol = 0`, `p₁ = cauchyPoint H₂ g₂ 1`,
   `‖p₁‖ = 1`, `quadObj g₂ H₂ p₁ = -273 / 50`, and `5 / 2 ≤ -quadObj g₂ H₂ p₁`. -/
private theorem finTwo_tcg_sufficient_decrease_witness :
    ∃ (H₁ H₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g₁ g₂ : EuclideanSpace ℝ (Fin 2)),
      (H₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      (∀ v, (H₁ v) 0 = 2 * v 0 ∧ (H₁ v) 1 = 3 * v 1) ∧
      (∀ v, 2 * ‖v‖ ^ 2 ≤ ⟪v, H₁ v⟫_ℝ) ∧
      ‖H₁‖ ≤ 3 ∧
      let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      let p₁ := (steihaugIter g₁ H₁ S 0 1).p
      let p₂ := (steihaugIter g₁ H₁ S 0 2).p
      p₁ = cauchyPoint H₁ g₁ 1 ∧
      quadObj g₁ H₁ p₁ = -(2 / 5 : ℝ) ∧
      quadObj g₁ H₁ p₂ = -(5 / 12 : ℝ) ∧
      (1 / 2 : ℝ) * ‖g₁‖ * min 1 (‖g₁‖ / 3) ≤ -quadObj g₁ H₁ p₁ ∧
      (1 / 2 : ℝ) * ‖g₁‖ * min 1 (‖g₁‖ / 3) ≤ -quadObj g₁ H₁ p₂ ∧
      (H₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      (∀ v, (H₂ v) 0 = v 0 ∧ (H₂ v) 1 = -2 * v 1) ∧
      ‖H₂‖ ≤ 2 ∧
      ⟪g₂, H₂ g₂⟫_ℝ < 0 ∧
      let q₁ := (steihaugIter g₂ H₂ S 0 1).p
      q₁ = cauchyPoint H₂ g₂ 1 ∧
      ‖q₁‖ = 1 ∧
      quadObj g₂ H₂ q₁ = -(273 / 50 : ℝ) ∧
      (1 / 2 : ℝ) * ‖g₂‖ * min 1 (‖g₂‖ / 2) ≤ -quadObj g₂ H₂ q₁ := by
  let H₁ : Vec2 →L[ℝ] Vec2 := diagCLM2 2 3
  let H₂ : Vec2 →L[ℝ] Vec2 := diagCLM2 1 (-2)
  let g₁ : Vec2 := mkVec2 1 1
  let g₂ : Vec2 := mkVec2 3 4
  let S : Set Vec2 := Metric.closedBall (0 : Vec2) 1
  have hH₁_sym : (H₁ : Vec2 →ₗ[ℝ] Vec2).IsSymmetric := diagCLM2_isSymmetric 2 3
  have hH₂_sym : (H₂ : Vec2 →ₗ[ℝ] Vec2).IsSymmetric := diagCLM2_isSymmetric 1 (-2)
  have hH₁_coerc : ∀ v : Vec2, 2 * ‖v‖ ^ 2 ≤ ⟪v, H₁ v⟫_ℝ := by
    intro v
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change 2 * (v 0 * v 0 + v 1 * v 1) ≤ (2 * v 0) * v 0 + (3 * v 1) * v 1
    nlinarith [sq_nonneg (v 1)]
  have hH₁_norm : ‖H₁‖ ≤ 3 := diagCLM2_opNorm_le (by norm_num) (by norm_num) (by norm_num)
  have hH₂_norm : ‖H₂‖ ≤ 2 := diagCLM2_opNorm_le (by norm_num) (by norm_num) (by norm_num)
  have hg₁_sq : ‖g₁‖ ^ 2 = 2 := by rw [mkVec2_norm_sq]; norm_num
  have hg₁_pos : 0 < ‖g₁‖ := norm_pos_iff.mpr (by
    intro h0; have : ‖g₁‖ ^ 2 = 0 := by rw [h0]; norm_num
    linarith)
  have hg₁_lt3 : ‖g₁‖ < 3 := by nlinarith
  have hg₁_gt1 : 1 < ‖g₁‖ := by nlinarith
  have hcurv₁ : ⟪g₁, H₁ g₁⟫_ℝ = 5 := by rw [diagCLM2_apply, mkVec2_inner]; norm_num
  have hcurv₁_neg : ⟪-g₁, H₁ (-g₁)⟫_ℝ = 5 := by
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg, hcurv₁]
  have hκ₁_0 : ⟪(steihaugIter g₁ H₁ S 0 0).d, H₁ (steihaugIter g₁ H₁ S 0 0).d⟫_ℝ = 5 := by
    simp only [steihaugIter_zero, steihaugInit_d, hcurv₁_neg]
  have hh₁_0 : (steihaugIter g₁ H₁ S 0 0).halted = false := by
    simp only [steihaugIter_zero, steihaugInit_halted]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hg₁_pos.not_ge
  have hτ₁_0 : rayExitStep S 0 (-g₁) = 1 / ‖g₁‖ :=
    rayExitStep_closedBall_zero zero_le_one (neg_ne_zero.mpr (norm_pos_iff.mp hg₁_pos))
      |>.trans (by rw [norm_neg])
  have hint₁_0 : IsInteriorStep H₁ S (steihaugIter g₁ H₁ S 0 0) := by
    refine ⟨hh₁_0, by rw [hκ₁_0]; norm_num, ?_⟩
    rw [steihaugIter_zero, steihaugInit_p, steihaugInit_r, steihaugInit_d, hτ₁_0,
      hcurv₁_neg, hg₁_sq, div_lt_div_iff₀ (by norm_num) hg₁_pos]
    nlinarith
  have hp₁_eq : (steihaugIter g₁ H₁ S 0 1).p = -(2 / 5 : ℝ) • g₁ := by
    rw [steihaugIter_succ, steihaugStep_of_interior hint₁_0]; dsimp only
    rw [steihaugIter_zero, steihaugInit_p, steihaugInit_r, steihaugInit_d, zero_add, hcurv₁_neg,
      hg₁_sq, smul_neg, ← neg_smul]
  have hp₁_cp : (steihaugIter g₁ H₁ S 0 1).p = cauchyPoint H₁ g₁ 1 :=
    steihaugIter_one_p_eq_cauchyPoint H₁ zero_lt_one le_rfl (Or.inl rfl)
  have hq₁_1 : quadObj g₁ H₁ (steihaugIter g₁ H₁ S 0 1).p = -(2 / 5 : ℝ) := by
    rw [hp₁_eq, quadObj_def, map_smul, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hcurv₁, hg₁_sq]
    simp only [conj_trivial]; norm_num
  have hst₁_1 :
      steihaugIter g₁ H₁ S 0 1 =
        ⟨mkVec2 (-2 / 5) (-2 / 5), mkVec2 (1 / 5) (-1 / 5), mkVec2 (-6 / 25) (4 / 25),
          false, false⟩ := by
    rw [steihaugIter_succ, steihaugStep_of_interior hint₁_0]; dsimp only
    rw [steihaugIter_zero, steihaugInit_p, steihaugInit_r, steihaugInit_d, zero_add, hcurv₁_neg,
      hg₁_sq]
    have hr₁_eq : g₁ + (2 / 5 : ℝ) • H₁ (-g₁) = mkVec2 (1 / 5) (-1 / 5) := by
      ext i; fin_cases i <;> (simp [g₁, H₁, diagCLM2, mkVec2]; norm_num)
    have hr₁_sq : ‖mkVec2 (1 / 5) (-1 / 5)‖ ^ 2 = 2 / 25 := by rw [mkVec2_norm_sq]; norm_num
    have hr₁_pos : 0 < ‖mkVec2 (1 / 5) (-1 / 5)‖ := by
      have hsq_pos : 0 < ‖mkVec2 (1 / 5) (-1 / 5)‖ ^ 2 := by rw [hr₁_sq]; norm_num
      exact sq_pos_iff.mp hsq_pos |> fun h ↦ lt_of_le_of_ne (norm_nonneg _) h.symm
    have hd₁_eq :
        -(g₁ + (2 / 5 : ℝ) • H₁ (-g₁)) +
          (‖g₁ + (2 / 5 : ℝ) • H₁ (-g₁)‖ ^ 2 / 2) • (-g₁) =
            mkVec2 (-6 / 25) (4 / 25) := by
      rw [hr₁_eq, hr₁_sq]
      ext i; fin_cases i <;> (simp [g₁, mkVec2]; norm_num)
    have hp₁_vec : (2 / 5 : ℝ) • (-g₁) = mkVec2 (-2 / 5) (-2 / 5) := by
      ext i; fin_cases i <;> (simp [g₁, mkVec2]; norm_num)
    rw [hp₁_vec, hd₁_eq, hr₁_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hr₁_pos.not_ge)]
  have hκ₁_1 : ⟪(steihaugIter g₁ H₁ S 0 1).d, H₁ (steihaugIter g₁ H₁ S 0 1).d⟫_ℝ = 24 / 125 := by
    rw [hst₁_1]; dsimp only
    rw [diagCLM2_apply, mkVec2_inner]; norm_num
  have hτ₁_1 :
      (1 / 2 : ℝ) ≤
        rayExitStep S (steihaugIter g₁ H₁ S 0 1).p (steihaugIter g₁ H₁ S 0 1).d := by
    rw [hst₁_1]; dsimp only
    refine le_rayExitStep (bddAbove_rayExitSet_of_isBounded Metric.isBounded_closedBall _
      (norm_pos_iff.mp (by
        have hsq : ‖mkVec2 (-6 / 25) (4 / 25)‖ ^ 2 = 52 / 625 := by rw [mkVec2_norm_sq]; norm_num
        nlinarith [norm_nonneg (mkVec2 (-6 / 25) (4 / 25))]))) (by norm_num) ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsum :
        mkVec2 (-2 / 5) (-2 / 5) + (1 / 2 : ℝ) • mkVec2 (-6 / 25) (4 / 25) =
          mkVec2 (-13 / 25) (-8 / 25) := by
      ext i; fin_cases i <;> (simp [mkVec2]; norm_num)
    rw [hsum]
    have hsq : ‖mkVec2 (-13 / 25) (-8 / 25)‖ ^ 2 = 233 / 625 := by rw [mkVec2_norm_sq]; norm_num
    nlinarith [norm_nonneg (mkVec2 (-13 / 25) (-8 / 25))]
  have hint₁_1 : IsInteriorStep H₁ S (steihaugIter g₁ H₁ S 0 1) := by
    refine ⟨by rw [hst₁_1], by rw [hκ₁_1]; norm_num, ?_⟩
    have hr₁_sq : ‖(steihaugIter g₁ H₁ S 0 1).r‖ ^ 2 = 2 / 25 := by
      rw [hst₁_1]; dsimp only; rw [mkVec2_norm_sq]; norm_num
    rw [hr₁_sq, hκ₁_1]
    linarith [hτ₁_1, show (2 / 25 : ℝ) / (24 / 125) < 1 / 2 by norm_num]
  have hp₂_vec : (steihaugIter g₁ H₁ S 0 2).p = mkVec2 (-1 / 2) (-1 / 3) := by
    rw [steihaugIter_succ, steihaugStep_of_interior hint₁_1]; dsimp only
    have hr₁_sq : ‖(steihaugIter g₁ H₁ S 0 1).r‖ ^ 2 = 2 / 25 := by
      rw [hst₁_1]; dsimp only; rw [mkVec2_norm_sq]; norm_num
    rw [hr₁_sq, hκ₁_1, hst₁_1]; dsimp only
    ext i; fin_cases i <;> (simp [mkVec2]; norm_num)
  have hq₁_2 : quadObj g₁ H₁ (steihaugIter g₁ H₁ S 0 2).p = -(5 / 12 : ℝ) := by
    rw [hp₂_vec, quadObj_def, diagCLM2_apply, mkVec2_inner, mkVec2_inner]; norm_num
  have hdec₁_1 :
      (1 / 2 : ℝ) * ‖g₁‖ * min 1 (‖g₁‖ / 3) ≤ -quadObj g₁ H₁ (steihaugIter g₁ H₁ S 0 1).p :=
    steihaugIter_sufficient_decrease hH₁_sym zero_le_one (by norm_num) hH₁_norm le_rfl
      (Or.inl rfl) le_rfl
  have hdec₁_2 :
      (1 / 2 : ℝ) * ‖g₁‖ * min 1 (‖g₁‖ / 3) ≤ -quadObj g₁ H₁ (steihaugIter g₁ H₁ S 0 2).p :=
    steihaugIter_sufficient_decrease hH₁_sym zero_le_one (by norm_num) hH₁_norm le_rfl
      (Or.inl rfl) (by norm_num)
  have hg₂_norm : ‖g₂‖ = 5 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hg₂_ne : g₂ ≠ 0 := norm_pos_iff.mp (by rw [hg₂_norm]; norm_num)
  have hcurv₂ : ⟪g₂, H₂ g₂⟫_ℝ = -23 := by rw [diagCLM2_apply, mkVec2_inner]; norm_num
  have hq₂_cp : (steihaugIter g₂ H₂ S 0 1).p = cauchyPoint H₂ g₂ 1 :=
    steihaugIter_one_p_eq_cauchyPoint H₂ zero_lt_one le_rfl (Or.inl rfl)
  have hcp₂_eq : cauchyPoint H₂ g₂ 1 = -(1 / 5 : ℝ) • g₂ := by
    rw [cauchyPoint_of_lt zero_lt_one hg₂_ne (by rw [hcurv₂, hg₂_norm]; norm_num), hg₂_norm]
  have hq₂_norm : ‖(steihaugIter g₂ H₂ S 0 1).p‖ = 1 := by
    rw [hq₂_cp, hcp₂_eq, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num), hg₂_norm]
    norm_num
  have hq₂_val : quadObj g₂ H₂ (steihaugIter g₂ H₂ S 0 1).p = -(273 / 50 : ℝ) := by
    rw [hq₂_cp, hcp₂_eq, quadObj_def, map_smul, inner_smul_right, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, hcurv₂, hg₂_norm]
    simp only [conj_trivial]; norm_num
  have hdec₂ :
      (1 / 2 : ℝ) * ‖g₂‖ * min 1 (‖g₂‖ / 2) ≤ -quadObj g₂ H₂ (steihaugIter g₂ H₂ S 0 1).p :=
    steihaugIter_sufficient_decrease hH₂_sym zero_le_one (by norm_num) hH₂_norm le_rfl
      (Or.inl rfl) le_rfl
  exact ⟨H₁, H₂, g₁, g₂, hH₁_sym, fun v ↦ ⟨by simp [H₁, diagCLM2, mkVec2],
    by simp [H₁, diagCLM2, mkVec2]⟩, hH₁_coerc, hH₁_norm, hp₁_cp, hq₁_1,
    hq₁_2, hdec₁_1, hdec₁_2, hH₂_sym, fun v ↦ ⟨by simp [H₂, diagCLM2, mkVec2],
    by simp [H₂, diagCLM2, mkVec2]⟩, hH₂_norm,
    by rw [hcurv₂]; norm_num, hq₂_cp, hq₂_norm, hq₂_val, hdec₂⟩

/-- **Tolerance sharpness witness on `EuclideanSpace ℝ (Fin 2)`**:
when `0 < tol` and `0 < ‖g‖ ≤ tol` (here `g = (1, 0)`, `H = id`, `Δ = 1`, `tol = 1`),
`steihaugInit g tol` halts immediately so `(steihaugIter g H (closedBall 0 1) tol 1).p = 0`,
which differs from `cauchyPoint H g 1 = -g` and fails the Cauchy sufficient decrease bound. -/
private theorem finTwo_tcg_tol_sharpness_witness :
    let g : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let tol : ℝ := 1
    0 < tol ∧ ‖g‖ ≤ tol ∧
      (steihaugIter g H S tol 1).halted = true ∧
      (steihaugIter g H S tol 1).p = 0 ∧
      cauchyPoint H g 1 = -g ∧
      (steihaugIter g H S tol 1).p ≠ cauchyPoint H g 1 ∧
      ¬ ((1 / 2 : ℝ) * ‖g‖ * min 1 (‖g‖ / 1) ≤
        -quadObj g H (steihaugIter g H S tol 1).p) := by
  dsimp only
  set g : Vec2 := mkVec2 1 0
  set H : Vec2 →L[ℝ] Vec2 := ContinuousLinearMap.id ℝ Vec2
  set S : Set Vec2 := Metric.closedBall (0 : Vec2) 1
  have hg_norm : ‖g‖ = 1 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hg_ne : g ≠ 0 := norm_pos_iff.mp (by rw [hg_norm]; norm_num)
  have hh0 : (steihaugIter g H S 1 0).halted = true := by
    simp only [steihaugIter_zero, steihaugInit_halted, hg_norm]
    norm_num
  have hh1 : (steihaugIter g H S 1 1).halted = true := by
    rw [steihaugIter_succ, steihaugStep_of_halted hh0, hh0]
  have hp1 : (steihaugIter g H S 1 1).p = 0 := by
    rw [steihaugIter_succ, steihaugStep_of_halted hh0, steihaugIter_zero, steihaugInit_p]
  have hcp : cauchyPoint H g 1 = -g := by
    have hcurv : ‖g‖ ^ 3 ≤ 1 * ⟪g, H g⟫_ℝ := by
      rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hg_norm]; norm_num
    rw [cauchyPoint_of_le zero_lt_one hg_ne hcurv, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, hg_norm]
    norm_num
  have hne : (steihaugIter g H S 1 1).p ≠ cauchyPoint H g 1 := by
    rw [hp1, hcp]
    exact (neg_ne_zero.mpr hg_ne).symm
  have hnot_dec :
      ¬ ((1 / 2 : ℝ) * ‖g‖ * min 1 (‖g‖ / 1) ≤ -quadObj g H (steihaugIter g H S 1 1).p) := by
    rw [hp1, quadObj_zero, neg_zero, hg_norm]
    norm_num
  have hg_le : ‖g‖ ≤ 1 := by rw [hg_norm]
  exact ⟨zero_lt_one, hg_le, hh1, hp1, hcp, hne, hnot_dec⟩

end Witnesses

end PaperLib.Optimization
