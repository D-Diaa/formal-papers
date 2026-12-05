module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.Conic.Duality

/-!
# Linear Minimization over Euclidean Balls, Spherical-Cap Domes, and Hybrid Domes

This module develops closed-form linear minimization and Lagrange duality over Euclidean closed
balls, single-halfspace homogeneous spherical-cap domes, and multi-halfspace hybrid domes in real
inner product spaces, together with pairwise dome relaxations and planar sharpness witnesses:

1. **Euclidean closed-ball linear minimization**: `Optimization.ballLinearMinVal`,
   `Optimization.ballLinearMinimizer`, `Optimization.isLeast_inner_closedBall`,
   `Optimization.sInf_inner_closedBall_eq`, and the squared-norm bridge
   `Optimization.sqClosedBall`.
2. **Single-halfspace homogeneous spherical-cap dome**: `Optimization.homDomeSet`,
   `Optimization.homDomeDualObj`, `Optimization.homDomeMinVal`, `Optimization.homDomeDualMaxVal`,
   weak duality, closed-form active-cap minimization
   `Optimization.homDomeMinVal_eq_closedForm_of_active`, and Slater strong duality.
3. **Multi-halfspace hybrid dome and Slater strong duality**: `Optimization.hybridDomeSet`,
   `Optimization.hybridDomeDualObj`, `Optimization.hybridDomePrimalMinVal`,
   `Optimization.hybridDomeDualMaxVal`, compactness and primal attainment in finite-dimensional
   spaces, `Optimization.exists_lagrange_multiplier_closedBall_halfspaces` (via
   `Convex.exists_ne_zero_forall_inner_nonneg`), and
   `Optimization.hybridDomeDualMaxVal_eq_primalMinVal_of_slater`.
4. **Pairwise dome relaxation and planar witnesses**: `Optimization.pairwiseDomeMinVal` (handling
   empty index families cleanly without degenerate `sSup ∅ = 0`) and concrete `EuclideanSpace ℝ
   (Fin 2)` separation, positive-multiplier, and Slater-failure witnesses.

## Main declarations

- `Optimization.ballLinearMinVal`, `Optimization.ballLinearMinimizer`,
  `Optimization.ballLinearMinVal_le_inner`, `Optimization.isLeast_inner_closedBall`,
  `Optimization.sInf_inner_closedBall_eq`, `Optimization.sqClosedBall`,
  `Optimization.sqClosedBall_eq_closedBall_sqrt`, `Optimization.isLeast_inner_sqClosedBall`,
  `Optimization.sInf_inner_sqClosedBall_eq`.
- `Optimization.homDomeSet`, `Optimization.homDomeDualObj`, `Optimization.homDomeMinVal`,
  `Optimization.homDomeDualMaxVal`, `Optimization.homDomeDualObj_le_inner`,
  `Optimization.ballLinearMinVal_le_homDomeMinVal`, `Optimization.homDomeMinVal_le_inner`,
  `Optimization.homDomeMinVal_eq_ballLinearMinVal_of_minimizer_mem`,
  `Optimization.homDomeMinVal_eq_closedForm_of_active`,
  `Optimization.exists_lagrange_multiplier_homDome`,
  `Optimization.homDomeDualMaxVal_eq_homDomeMinVal_of_slater`.
- `Optimization.hybridDomeSet`, `Optimization.hybridDomeDualObj`,
  `Optimization.hybridDomePrimalMinVal`, `Optimization.hybridDomeDualMaxVal`,
  `Optimization.hybridDomeDualObj_le_inner`,
  `Optimization.ballLinearMinVal_le_hybridDomePrimalMinVal`,
  `Optimization.ballLinearMinVal_le_hybridDomeDualMaxVal`,
  `Optimization.hybridDomeDualMaxVal_le_primalMinVal`, `Optimization.isCompact_hybridDomeSet`,
  `Optimization.isLeast_inner_hybridDomeSet`, `Optimization.isLeast_inner_homDomeSet`,
  `Optimization.exists_lagrange_multiplier_closedBall_halfspaces`,
  `Optimization.hybridDomeDualMaxVal_eq_primalMinVal_of_slater`.
- `Optimization.pairwiseDomeMinVal`, `Optimization.ballLinearMinVal_le_pairwiseDomeMinVal`,
  `Optimization.homDomeMinVal_le_pairwiseDomeMinVal`, `Optimization.pairwiseDomeMinVal_le_inner`,
  `Optimization.pairwiseDomeMinVal_le_hybridDomePrimalMinVal`.
- `Optimization.exists_ballLinearMinVal_neg_and_homDomeMinVal_pos`,
  `Optimization.exists_hybridDome_slater_pos_multiplier`,
  `Optimization.not_slater_and_dual_unattained_of_tangent_ball`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Optimization

/-! ### Linear minimization over Euclidean closed balls -/

section SqClosedBall
variable {H : Type*} [NormedAddCommGroup H]

/-- The closed ball defined by a squared-norm bound `{x | ‖x - c‖ ^ 2 ≤ ρ}`. -/
def sqClosedBall (c : H) (ρ : ℝ) : Set H := {x | ‖x - c‖ ^ 2 ≤ ρ}

lemma sqClosedBall_def (c : H) (ρ : ℝ) : sqClosedBall c ρ = {x | ‖x - c‖ ^ 2 ≤ ρ} := rfl

@[simp, grind =] lemma mem_sqClosedBall_iff {c x : H} {ρ : ℝ} :
    x ∈ sqClosedBall c ρ ↔ ‖x - c‖ ^ 2 ≤ ρ := .rfl

/-- For `0 ≤ ρ`, `sqClosedBall c ρ` coincides with `Metric.closedBall c (Real.sqrt ρ)`. -/
theorem sqClosedBall_eq_closedBall_sqrt (c : H) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sqClosedBall c ρ = Metric.closedBall c (Real.sqrt ρ) := by
  ext x; rw [mem_sqClosedBall_iff, Metric.mem_closedBall, dist_eq_norm]
  exact ⟨Real.le_sqrt_of_sq_le, fun h ↦ by
    have hsq := pow_le_pow_left₀ (norm_nonneg (x - c)) h 2; rwa [Real.sq_sqrt hρ] at hsq⟩
end SqClosedBall

section BallLinearMinimization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed-form minimum value `⟪a, c⟫_ℝ - r * ‖a‖` of the linear functional `x ↦ ⟪a, x⟫_ℝ` over
the closed Euclidean ball `Metric.closedBall c r` when `0 ≤ r`. -/
noncomputable def ballLinearMinVal (a c : H) (r : ℝ) : ℝ := ⟪a, c⟫_ℝ - r * ‖a‖

lemma ballLinearMinVal_def (a c : H) (r : ℝ) :
    ballLinearMinVal a c r = ⟪a, c⟫_ℝ - r * ‖a‖ := rfl

@[simp, grind =] lemma ballLinearMinVal_zero_left (c : H) (r : ℝ) :
    ballLinearMinVal (0 : H) c r = 0 := by simp [ballLinearMinVal_def]

@[simp, grind =] lemma ballLinearMinVal_zero_right (a c : H) :
    ballLinearMinVal a c 0 = ⟪a, c⟫_ℝ := by simp [ballLinearMinVal_def]

@[simp, grind =] lemma ballLinearMinVal_zero_center (a : H) (r : ℝ) :
    ballLinearMinVal a (0 : H) r = -(r * ‖a‖) := by simp [ballLinearMinVal_def]

/-- `ballLinearMinVal a c` is antitone in the ball radius `r`. -/
theorem ballLinearMinVal_antitone_radius (a c : H) : Antitone (ballLinearMinVal a c) :=
  fun _ _ hle ↦ by
    simp only [ballLinearMinVal_def]; linarith [mul_le_mul_of_nonneg_right hle (norm_nonneg a)]

/-- Joint continuity of `ballLinearMinVal` in the direction, center, and radius. -/
theorem continuous_ballLinearMinVal :
    Continuous (fun p : H × H × ℝ ↦ ballLinearMinVal p.1 p.2.1 p.2.2) := by
  change Continuous (fun p : H × H × ℝ ↦ ⟪p.1, p.2.1⟫_ℝ - p.2.2 * ‖p.1‖); fun_prop

/-- Explicit minimizer `c - (r / ‖a‖) • a` of `x ↦ ⟪a, x⟫_ℝ` on `Metric.closedBall c r` for
`0 ≤ r` (evaluating to `c` when `a = 0`). -/
noncomputable def ballLinearMinimizer (a c : H) (r : ℝ) : H := c - (r / ‖a‖) • a

lemma ballLinearMinimizer_def (a c : H) (r : ℝ) :
    ballLinearMinimizer a c r = c - (r / ‖a‖) • a := rfl

@[simp, grind =] lemma ballLinearMinimizer_zero_left (c : H) (r : ℝ) :
    ballLinearMinimizer (0 : H) c r = c := by simp [ballLinearMinimizer_def]

@[simp, grind =] lemma ballLinearMinimizer_zero_right (a c : H) :
    ballLinearMinimizer a c 0 = c := by simp [ballLinearMinimizer_def]

/-- For `0 ≤ r`, `ballLinearMinimizer a c r` lies in `Metric.closedBall c r`. -/
theorem ballLinearMinimizer_mem_closedBall (a c : H) {r : ℝ} (hr : 0 ≤ r) :
    ballLinearMinimizer a c r ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm, ballLinearMinimizer_def]
  by_cases ha : a = 0
  · simpa [ha] using hr
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr hpos.le), div_mul_cancel₀ r hpos.ne']

/-- Evaluating `⟪a, ·⟫_ℝ` at `ballLinearMinimizer a c r` yields `ballLinearMinVal a c r`. -/
theorem inner_ballLinearMinimizer (a c : H) (r : ℝ) :
    ⟪a, ballLinearMinimizer a c r⟫_ℝ = ballLinearMinVal a c r := by
  rw [ballLinearMinimizer_def, ballLinearMinVal_def]
  by_cases ha : a = 0
  · simp [ha]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      div_mul_cancel₀ r hpos.ne']

/-- Cauchy–Schwarz lower bound: `ballLinearMinVal a c r ≤ ⟪a, x⟫_ℝ` for every
`x ∈ Metric.closedBall c r`. -/
theorem ballLinearMinVal_le_inner (a c : H) {r : ℝ} {x : H} (hx : x ∈ Metric.closedBall c r) :
    ballLinearMinVal a c r ≤ ⟪a, x⟫_ℝ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hcs : -(‖a‖ * ‖x - c‖) ≤ ⟪a, x - c⟫_ℝ := by
    linarith [(abs_le.mp (abs_real_inner_le_norm a (x - c))).1]
  have hmul : ‖a‖ * ‖x - c‖ ≤ ‖a‖ * r := mul_le_mul_of_nonneg_left hx (norm_nonneg a)
  rw [ballLinearMinVal_def]; rw [inner_sub_right] at hcs; linarith

/-- For `0 ≤ r`, `ballLinearMinVal a c r` is the exact minimum of `x ↦ ⟪a, x⟫_ℝ` on
`Metric.closedBall c r`. -/
theorem isLeast_inner_closedBall (a c : H) {r : ℝ} (hr : 0 ≤ r) :
    IsLeast ((fun x ↦ ⟪a, x⟫_ℝ) '' Metric.closedBall c r) (ballLinearMinVal a c r) :=
  ⟨⟨ballLinearMinimizer a c r, ballLinearMinimizer_mem_closedBall a c hr,
    inner_ballLinearMinimizer a c r⟩, fun _ ⟨_, hx, h⟩ ↦ h ▸ ballLinearMinVal_le_inner a c hx⟩

/-- For `0 ≤ r`, `sInf ((fun x ↦ ⟪a, x⟫_ℝ) '' Metric.closedBall c r) = ballLinearMinVal a c r`. -/
theorem sInf_inner_closedBall_eq (a c : H) {r : ℝ} (hr : 0 ≤ r) :
    sInf ((fun x ↦ ⟪a, x⟫_ℝ) '' Metric.closedBall c r) = ballLinearMinVal a c r :=
  (isLeast_inner_closedBall a c hr).csInf_eq

/-- For `0 ≤ ρ`, `ballLinearMinVal a c (Real.sqrt ρ)` is the exact minimum of `x ↦ ⟪a, x⟫_ℝ` on
`sqClosedBall c ρ`. -/
theorem isLeast_inner_sqClosedBall (a c : H) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsLeast ((fun x ↦ ⟪a, x⟫_ℝ) '' sqClosedBall c ρ) (ballLinearMinVal a c (Real.sqrt ρ)) := by
  rw [sqClosedBall_eq_closedBall_sqrt c hρ]; exact isLeast_inner_closedBall a c (Real.sqrt_nonneg ρ)

/-- For `0 ≤ ρ`, `sInf` of `x ↦ ⟪a, x⟫_ℝ` over `sqClosedBall c ρ` equals
`ballLinearMinVal a c (Real.sqrt ρ)`. -/
theorem sInf_inner_sqClosedBall_eq (a c : H) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sInf ((fun x ↦ ⟪a, x⟫_ℝ) '' sqClosedBall c ρ) = ballLinearMinVal a c (Real.sqrt ρ) :=
  (isLeast_inner_sqClosedBall a c hρ).csInf_eq
end BallLinearMinimization

/-! ### Single-halfspace homogeneous spherical-cap dome -/

section HomDome
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The single-halfspace homogeneous spherical-cap dome
`Metric.closedBall c r ∩ {x | 0 ≤ ⟪d, x⟫_ℝ}`. -/
def homDomeSet (c : H) (r : ℝ) (d : H) : Set H := Metric.closedBall c r ∩ {x | 0 ≤ ⟪d, x⟫_ℝ}

lemma homDomeSet_def (c : H) (r : ℝ) (d : H) :
    homDomeSet c r d = Metric.closedBall c r ∩ {x | 0 ≤ ⟪d, x⟫_ℝ} := rfl

@[simp, grind =] lemma mem_homDomeSet_iff {c d x : H} {r : ℝ} :
    x ∈ homDomeSet c r d ↔ x ∈ Metric.closedBall c r ∧ 0 ≤ ⟪d, x⟫_ℝ := .rfl

/-- `homDomeSet c r d` is convex. -/
theorem convex_homDomeSet (c : H) (r : ℝ) (d : H) : Convex ℝ (homDomeSet c r d) := by
  refine (convex_closedBall c r).inter fun x hx y hy u v hu hv _ ↦ ?_
  change 0 ≤ ⟪d, u • x + v • y⟫_ℝ
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)

/-- `homDomeSet c r d` is closed. -/
theorem isClosed_homDomeSet (c : H) (r : ℝ) (d : H) : IsClosed (homDomeSet c r d) :=
  Metric.isClosed_closedBall.inter
    (isClosed_le continuous_const (continuous_const.inner continuous_id))

/-- In a finite-dimensional real inner product space, `homDomeSet c r d` is compact. -/
theorem isCompact_homDomeSet [FiniteDimensional ℝ H] (c : H) (r : ℝ) (d : H) :
    IsCompact (homDomeSet c r d) :=
  (isCompact_closedBall c r).inter_right
    (isClosed_le continuous_const (continuous_const.inner continuous_id))

/-- Lagrangian dual objective `ballLinearMinVal (a - μ • d) c r` for minimizing `⟪a, x⟫_ℝ` over
`homDomeSet c r d` with multiplier `μ ≥ 0`. -/
noncomputable def homDomeDualObj (a c : H) (r : ℝ) (d : H) (μ : ℝ) : ℝ :=
  ballLinearMinVal (a - μ • d) c r

lemma homDomeDualObj_def (a c : H) (r : ℝ) (d : H) (μ : ℝ) :
    homDomeDualObj a c r d μ = ballLinearMinVal (a - μ • d) c r := rfl

@[simp, grind =] lemma homDomeDualObj_zero (a c : H) (r : ℝ) (d : H) :
    homDomeDualObj a c r d 0 = ballLinearMinVal a c r := by simp [homDomeDualObj_def]

/-- Pointwise weak duality for a single-halfspace homogeneous dome: for `0 ≤ μ` and
`x ∈ homDomeSet c r d`, `homDomeDualObj a c r d μ ≤ ⟪a, x⟫_ℝ`. -/
theorem homDomeDualObj_le_inner (a c : H) {r : ℝ} (d : H) {μ : ℝ} (hμ : 0 ≤ μ) {x : H}
    (hx : x ∈ homDomeSet c r d) : homDomeDualObj a c r d μ ≤ ⟪a, x⟫_ℝ := by
  have hle := ballLinearMinVal_le_inner (a - μ • d) c hx.1
  rw [inner_sub_left, real_inner_smul_left] at hle
  rw [homDomeDualObj_def]; linarith [mul_nonneg hμ hx.2]

/-- Primal infimum `sInf ((fun x ↦ ⟪a, x⟫_ℝ) '' homDomeSet c r d)` of a linear functional over a
single-halfspace homogeneous spherical-cap dome. -/
noncomputable def homDomeMinVal (a c : H) (r : ℝ) (d : H) : ℝ :=
  sInf ((fun x ↦ ⟪a, x⟫_ℝ) '' homDomeSet c r d)

lemma homDomeMinVal_def (a c : H) (r : ℝ) (d : H) :
    homDomeMinVal a c r d = sInf ((fun x ↦ ⟪a, x⟫_ℝ) '' homDomeSet c r d) := rfl

/-- Every feasible point `x ∈ homDomeSet c r d` upper-bounds `homDomeMinVal a c r d`. -/
theorem homDomeMinVal_le_inner (a c : H) {r : ℝ} (d : H) {x : H} (hx : x ∈ homDomeSet c r d) :
    homDomeMinVal a c r d ≤ ⟪a, x⟫_ℝ :=
  csInf_le ⟨ballLinearMinVal a c r, fun _ ⟨_, hy, h⟩ ↦ h ▸ ballLinearMinVal_le_inner a c hy.1⟩
    ⟨x, hx, rfl⟩

/-- Whenever `homDomeSet c r d` is nonempty, `ballLinearMinVal a c r ≤ homDomeMinVal a c r d`. -/
theorem ballLinearMinVal_le_homDomeMinVal (a c : H) {r : ℝ} (d : H)
    (hne : (homDomeSet c r d).Nonempty) : ballLinearMinVal a c r ≤ homDomeMinVal a c r d :=
  let ⟨x₀, hx₀⟩ := hne
  le_csInf ⟨⟪a, x₀⟫_ℝ, x₀, hx₀, rfl⟩ fun _ ⟨_, hx, h⟩ ↦ h ▸ ballLinearMinVal_le_inner a c hx.1

/-- Weak duality against `homDomeMinVal`: for `0 ≤ μ` and nonempty `homDomeSet c r d`,
`homDomeDualObj a c r d μ ≤ homDomeMinVal a c r d`. -/
theorem homDomeDualObj_le_homDomeMinVal (a c : H) {r : ℝ} (d : H) {μ : ℝ} (hμ : 0 ≤ μ)
    (hne : (homDomeSet c r d).Nonempty) : homDomeDualObj a c r d μ ≤ homDomeMinVal a c r d :=
  let ⟨x₀, hx₀⟩ := hne
  le_csInf ⟨⟪a, x₀⟫_ℝ, x₀, hx₀, rfl⟩ fun _ ⟨_, hx, h⟩ ↦ h ▸ homDomeDualObj_le_inner a c d hμ hx

/-- Dual supremum `sSup (homDomeDualObj a c r d '' Set.Ici 0)` for a single-halfspace homogeneous
spherical-cap dome. -/
noncomputable def homDomeDualMaxVal (a c : H) (r : ℝ) (d : H) : ℝ :=
  sSup (homDomeDualObj a c r d '' Set.Ici (0 : ℝ))

lemma homDomeDualMaxVal_def (a c : H) (r : ℝ) (d : H) :
    homDomeDualMaxVal a c r d = sSup (homDomeDualObj a c r d '' Set.Ici (0 : ℝ)) := rfl

/-- Whenever `homDomeSet c r d` is nonempty, `ballLinearMinVal` lower-bounds `homDomeDualMaxVal`. -/
theorem ballLinearMinVal_le_homDomeDualMaxVal (a c : H) {r : ℝ} (d : H)
    (hne : (homDomeSet c r d).Nonempty) : ballLinearMinVal a c r ≤ homDomeDualMaxVal a c r d := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [← homDomeDualObj_zero a c r d, homDomeDualMaxVal_def]
  exact le_csSup ⟨⟪a, x₀⟫_ℝ, fun _ ⟨_, hμ, h⟩ ↦ h ▸ homDomeDualObj_le_inner a c d hμ hx₀⟩
    ⟨0, le_rfl, rfl⟩

/-- Weak duality: `homDomeDualMaxVal a c r d ≤ homDomeMinVal a c r d` whenever `homDomeSet c r d`
is nonempty. -/
theorem homDomeDualMaxVal_le_homDomeMinVal (a c : H) {r : ℝ} (d : H)
    (hne : (homDomeSet c r d).Nonempty) : homDomeDualMaxVal a c r d ≤ homDomeMinVal a c r d :=
  csSup_le ⟨homDomeDualObj a c r d 0, 0, le_rfl, rfl⟩
    fun _ ⟨_, hμ, h⟩ ↦ h ▸ homDomeDualObj_le_homDomeMinVal a c d hμ hne

/-- Inactive-halfspace case: if `0 ≤ r` and the unconstrained ball minimizer satisfies
`0 ≤ ⟪d, ballLinearMinimizer a c r⟫_ℝ`, then `homDomeMinVal a c r d = ballLinearMinVal a c r`. -/
theorem homDomeMinVal_eq_ballLinearMinVal_of_minimizer_mem (a c : H) {r : ℝ} (hr : 0 ≤ r) (d : H)
    (hmem : 0 ≤ ⟪d, ballLinearMinimizer a c r⟫_ℝ) :
    homDomeMinVal a c r d = ballLinearMinVal a c r :=
  have hx : ballLinearMinimizer a c r ∈ homDomeSet c r d :=
    ⟨ballLinearMinimizer_mem_closedBall a c hr, hmem⟩
  le_antisymm ((homDomeMinVal_le_inner a c d hx).trans_eq (inner_ballLinearMinimizer a c r))
    (ballLinearMinVal_le_homDomeMinVal a c d ⟨_, hx⟩)

private lemma mul_nonneg_of_active_cap {α γ r nperp : ℝ} (hr : 0 < r) (hα : |α| < r)
    (hn : 0 ≤ nperp) (hact : α * Real.sqrt (γ ^ 2 + nperp ^ 2) ≤ r * γ) :
    (α / Real.sqrt (r ^ 2 - α ^ 2)) * nperp ≤ γ := by
  have hrad : 0 < r ^ 2 - α ^ 2 := by
    linarith [sq_lt_sq.mpr (show |α| < |r| by rwa [abs_of_pos hr])]
  have hsr : 0 < Real.sqrt (r ^ 2 - α ^ 2) := Real.sqrt_pos.mpr hrad
  rw [div_mul_eq_mul_div, div_le_iff₀ hsr]
  by_cases hγ : 0 ≤ γ
  · by_cases hα0 : 0 ≤ α
    · have h1 := pow_le_pow_left₀ (mul_nonneg hα0 (Real.sqrt_nonneg _)) hact 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hγ hsr.le)
        (by rw [mul_pow, mul_pow, Real.sq_sqrt hrad.le]; nlinarith)
    · push Not at hα0
      exact (mul_nonpos_of_nonpos_of_nonneg hα0.le hn).trans (mul_nonneg hγ hsr.le)
  · push Not at hγ
    have hα_neg : α < 0 := by
      by_contra hα_nn; push Not at hα_nn
      nlinarith [mul_nonneg hα_nn (Real.sqrt_nonneg (γ ^ 2 + nperp ^ 2)),
        mul_neg_of_pos_of_neg hr hγ]
    have h1 := pow_le_pow_left₀ (show 0 ≤ -r * γ by nlinarith) (show -r * γ ≤
      -α * Real.sqrt (γ ^ 2 + nperp ^ 2) by linarith) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
    have h3 := le_of_pow_le_pow_left₀ two_ne_zero (show 0 ≤ -α * nperp by nlinarith)
      (show (-γ * Real.sqrt (r ^ 2 - α ^ 2)) ^ 2 ≤ (-α * nperp) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt hrad.le]; nlinarith)
    linarith

/-- Active-halfspace closed-form spherical-cap dome theorem in an arbitrary real inner product
space: when `d ≠ 0`, `|⟪u, c⟫_ℝ| < r` (for `u = ‖d‖⁻¹ • d`), and the unconstrained ball minimizer
satisfies `⟪d, ballLinearMinimizer a c r⟫_ℝ ≤ 0`, the dome minimum equals the hyperplane-section
ball minimum `⟪a_⊥, c_⊥⟫_ℝ - √(r² - α²) · ‖a_⊥‖`, simultaneously attained by an explicit primal
point in `homDomeSet c r d` and an explicit dual multiplier `μ ≥ 0`. -/
theorem homDomeMinVal_eq_closedForm_of_active (a c : H) {r : ℝ} {d : H} (hd : d ≠ 0)
    (hcut : |⟪‖d‖⁻¹ • d, c⟫_ℝ| < r) (hact : ⟪d, ballLinearMinimizer a c r⟫_ℝ ≤ 0) :
    let u : H := ‖d‖⁻¹ • d
    let α : ℝ := ⟪u, c⟫_ℝ
    let cPerp : H := c - α • u
    let aPerp : H := a - ⟪u, a⟫_ℝ • u
    homDomeMinVal a c r d = ⟪aPerp, cPerp⟫_ℝ - Real.sqrt (r ^ 2 - α ^ 2) * ‖aPerp‖ ∧
    (∃ x ∈ homDomeSet c r d, ⟪a, x⟫_ℝ = homDomeMinVal a c r d) ∧
    (∃ μ : ℝ, 0 ≤ μ ∧ homDomeDualObj a c r d μ = homDomeMinVal a c r d) := by
  intro u α cPerp aPerp
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hr_pos : 0 < r := (abs_nonneg α).trans_lt hcut
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
      inv_mul_cancel₀ hd_pos.ne']
  have hu_inner : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hcPerp_orth : ⟪u, cPerp⟫_ℝ = 0 := by
    dsimp [cPerp, α]; rw [inner_sub_right, inner_smul_right, hu_inner, mul_one, sub_self]
  have haPerp_orth : ⟪u, aPerp⟫_ℝ = 0 := by
    dsimp [aPerp]; rw [inner_sub_right, inner_smul_right, hu_inner, mul_one, sub_self]
  have hrad_pos : 0 < r ^ 2 - α ^ 2 := by
    linarith [sq_lt_sq.mpr (show |α| < |r| by rwa [abs_of_pos hr_pos])]
  set rPerp : ℝ := Real.sqrt (r ^ 2 - α ^ 2)
  have hrPerp_pos : 0 < rPerp := Real.sqrt_pos.mpr hrad_pos
  have hrPerp_sq : rPerp ^ 2 = r ^ 2 - α ^ 2 := Real.sq_sqrt hrad_pos.le
  let xStar : H := ballLinearMinimizer aPerp cPerp rPerp
  have hxStar_orth : ⟪u, xStar⟫_ℝ = 0 := by
    dsimp [xStar]; rw [ballLinearMinimizer_def, inner_sub_right, inner_smul_right,
      hcPerp_orth, haPerp_orth, mul_zero, sub_zero]
  have hxStar_mem : xStar ∈ homDomeSet c r d := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hperp := Metric.mem_closedBall.mp
        (ballLinearMinimizer_mem_closedBall aPerp cPerp hrPerp_pos.le)
      rw [dist_eq_norm] at hperp
      have horth : ⟪xStar - cPerp, α • u⟫_ℝ = 0 := by
        rw [inner_smul_right, real_inner_comm, inner_sub_right, hxStar_orth, hcPerp_orth,
          sub_self, mul_zero]
      have hsq : ‖xStar - c‖ ^ 2 ≤ r ^ 2 := by
        rw [show xStar - c = (xStar - cPerp) - α • u by dsimp [cPerp]; abel, norm_sub_sq_real,
          horth, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
        linarith [pow_le_pow_left₀ (norm_nonneg _) hperp 2]
      exact le_of_pow_le_pow_left₀ two_ne_zero hr_pos.le hsq
    · change 0 ≤ ⟪d, xStar⟫_ℝ
      rw [show d = ‖d‖ • u by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul],
        real_inner_smul_left, hxStar_orth, mul_zero]
  have hxStar_val : ⟪a, xStar⟫_ℝ = ⟪aPerp, cPerp⟫_ℝ - rPerp * ‖aPerp‖ := by
    rw [show a = aPerp + ⟪u, a⟫_ℝ • u by dsimp [aPerp]; abel, inner_add_left,
      real_inner_smul_left, hxStar_orth, mul_zero, add_zero]
    exact inner_ballLinearMinimizer aPerp cPerp rPerp
  have ha_norm : ‖a‖ = Real.sqrt (⟪u, a⟫_ℝ ^ 2 + ‖aPerp‖ ^ 2) := by
    have ha_sq : ‖a‖ ^ 2 = ⟪u, a⟫_ℝ ^ 2 + ‖aPerp‖ ^ 2 := by
      have horth : ⟪⟪u, a⟫_ℝ • u, aPerp⟫_ℝ = 0 := by
        rw [real_inner_smul_left, haPerp_orth, mul_zero]
      conv_lhs => rw [show a = ⟪u, a⟫_ℝ • u + aPerp by dsimp [aPerp]; abel]
      rw [norm_add_sq_real, horth, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]; ring
    rw [← ha_sq, Real.sqrt_sq (norm_nonneg a)]
  have hact_ineq : α * Real.sqrt (⟪u, a⟫_ℝ ^ 2 + ‖aPerp‖ ^ 2) ≤ r * ⟪u, a⟫_ℝ := by
    rw [← ha_norm]
    have hu_act : ⟪u, ballLinearMinimizer a c r⟫_ℝ ≤ 0 := by
      dsimp [u]; rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd_pos.le) hact
    by_cases ha0 : a = 0
    · simp [ha0]
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      rw [ballLinearMinimizer_def, inner_sub_right, inner_smul_right] at hu_act
      have hmul := mul_nonpos_of_nonpos_of_nonneg hu_act ha_pos.le
      rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ ha_pos.ne'] at hmul; linarith
  set sStar : ℝ := (α / rPerp) * ‖aPerp‖
  set μStar : ℝ := (⟪u, a⟫_ℝ - sStar) / ‖d‖
  have hμ_nn : 0 ≤ μStar := div_nonneg (sub_nonneg.mpr
    (mul_nonneg_of_active_cap hr_pos hcut (norm_nonneg aPerp) hact_ineq)) hd_pos.le
  have hvec : a - μStar • d = sStar • u + aPerp := by
    have hμd : μStar • d = (⟪u, a⟫_ℝ - sStar) • u := by
      dsimp [μStar, u]; rw [smul_smul]; field_simp [hd_pos.ne']
    rw [hμd]; dsimp [aPerp]; module
  have hnorm_dual : ‖a - μStar • d‖ = (r / rPerp) * ‖aPerp‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have horth : ⟪sStar • u, aPerp⟫_ℝ = 0 := by rw [real_inner_smul_left, haPerp_orth, mul_zero]
    rw [hvec, norm_add_sq_real, horth, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
    dsimp [sStar]; field_simp [hrPerp_pos.ne']; nlinarith [hrPerp_sq]
  have hdual_val : homDomeDualObj a c r d μStar = ⟪aPerp, cPerp⟫_ℝ - rPerp * ‖aPerp‖ := by
    rw [homDomeDualObj_def, ballLinearMinVal_def, hnorm_dual, hvec, inner_add_left,
      real_inner_smul_left]
    have haPerp_c : ⟪aPerp, c⟫_ℝ = ⟪aPerp, cPerp⟫_ℝ := by
      conv_lhs => rw [show c = cPerp + α • u by dsimp [cPerp]; abel]
      rw [inner_add_right, inner_smul_right, real_inner_comm u aPerp, haPerp_orth, mul_zero,
        add_zero]
    rw [haPerp_c, show ⟪u, c⟫_ℝ = α from rfl]
    dsimp [sStar]; field_simp [hrPerp_pos.ne']; linear_combination ‖aPerp‖ * hrPerp_sq
  have hval_eq : homDomeMinVal a c r d = ⟪aPerp, cPerp⟫_ℝ - rPerp * ‖aPerp‖ :=
    le_antisymm ((homDomeMinVal_le_inner a c d hxStar_mem).trans_eq hxStar_val)
      (hdual_val ▸ homDomeDualObj_le_homDomeMinVal a c d hμ_nn ⟨xStar, hxStar_mem⟩)
  exact ⟨hval_eq, ⟨xStar, hxStar_mem, hxStar_val.trans hval_eq.symm⟩,
    ⟨μStar, hμ_nn, hdual_val.trans hval_eq.symm⟩⟩
end HomDome

/-! ### Multi-halfspace hybrid dome and Slater strong duality -/

section HybridDome
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The multi-halfspace hybrid dome `Metric.closedBall c r ∩ {x | ∀ j, 0 ≤ ⟪D j, x⟫_ℝ}`. -/
def hybridDomeSet (c : H) (r : ℝ) (D : J → H) : Set H :=
  Metric.closedBall c r ∩ {x | ∀ j, 0 ≤ ⟪D j, x⟫_ℝ}

lemma hybridDomeSet_def (c : H) (r : ℝ) (D : J → H) :
    hybridDomeSet c r D = Metric.closedBall c r ∩ {x | ∀ j, 0 ≤ ⟪D j, x⟫_ℝ} := rfl

@[simp, grind =] lemma mem_hybridDomeSet_iff {c x : H} {r : ℝ} {D : J → H} :
    x ∈ hybridDomeSet c r D ↔ x ∈ Metric.closedBall c r ∧ ∀ j, 0 ≤ ⟪D j, x⟫_ℝ := .rfl

/-- `hybridDomeSet c r D` is convex. -/
theorem convex_hybridDomeSet (c : H) (r : ℝ) (D : J → H) : Convex ℝ (hybridDomeSet c r D) := by
  refine (convex_closedBall c r).inter fun x hx y hy u v hu hv _ j ↦ ?_
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  exact add_nonneg (mul_nonneg hu (hx j)) (mul_nonneg hv (hy j))

/-- `hybridDomeSet c r D` is closed. -/
theorem isClosed_hybridDomeSet (c : H) (r : ℝ) (D : J → H) : IsClosed (hybridDomeSet c r D) := by
  have heq : {x : H | ∀ j : J, 0 ≤ ⟪D j, x⟫_ℝ} = ⋂ j : J, {x : H | 0 ≤ ⟪D j, x⟫_ℝ} := by
    ext x; simp
  rw [hybridDomeSet_def, heq]
  exact Metric.isClosed_closedBall.inter
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_const.inner continuous_id))

/-- In a finite-dimensional real inner product space, `hybridDomeSet c r D` is compact. -/
theorem isCompact_hybridDomeSet [FiniteDimensional ℝ H] (c : H) (r : ℝ) (D : J → H) :
    IsCompact (hybridDomeSet c r D) :=
  (isCompact_closedBall c r).of_isClosed_subset (isClosed_hybridDomeSet c r D) Set.inter_subset_left

/-- Primal infimum `sInf ((fun x ↦ ⟪a, x⟫_ℝ) '' hybridDomeSet c r D)` of a linear functional over
a multi-halfspace hybrid dome. -/
noncomputable def hybridDomePrimalMinVal (a c : H) (r : ℝ) (D : J → H) : ℝ :=
  sInf ((fun x ↦ ⟪a, x⟫_ℝ) '' hybridDomeSet c r D)

lemma hybridDomePrimalMinVal_def (a c : H) (r : ℝ) (D : J → H) :
    hybridDomePrimalMinVal a c r D = sInf ((fun x ↦ ⟪a, x⟫_ℝ) '' hybridDomeSet c r D) := rfl

/-- Every feasible point `x ∈ hybridDomeSet c r D` upper-bounds `hybridDomePrimalMinVal`. -/
theorem hybridDomePrimalMinVal_le_inner (a c : H) {r : ℝ} (D : J → H) {x : H}
    (hx : x ∈ hybridDomeSet c r D) : hybridDomePrimalMinVal a c r D ≤ ⟪a, x⟫_ℝ :=
  csInf_le ⟨ballLinearMinVal a c r, fun _ ⟨_, hy, h⟩ ↦ h ▸ ballLinearMinVal_le_inner a c hy.1⟩
    ⟨x, hx, rfl⟩

/-- Whenever `hybridDomeSet c r D` is nonempty, `ballLinearMinVal` lower-bounds
`hybridDomePrimalMinVal`. -/
theorem ballLinearMinVal_le_hybridDomePrimalMinVal (a c : H) {r : ℝ} (D : J → H)
    (hne : (hybridDomeSet c r D).Nonempty) :
    ballLinearMinVal a c r ≤ hybridDomePrimalMinVal a c r D :=
  let ⟨x₀, hx₀⟩ := hne
  le_csInf ⟨⟪a, x₀⟫_ℝ, x₀, hx₀, rfl⟩ fun _ ⟨_, hx, h⟩ ↦ h ▸ ballLinearMinVal_le_inner a c hx.1

/-- Primal attainment for `hybridDomeSet`: in a finite-dimensional real inner product space,
whenever `hybridDomeSet c r D` is nonempty, `hybridDomePrimalMinVal a c r D` is attained on
`hybridDomeSet c r D`. -/
theorem isLeast_inner_hybridDomeSet [FiniteDimensional ℝ H] (a c : H) {r : ℝ} (D : J → H)
    (hne : (hybridDomeSet c r D).Nonempty) :
    IsLeast ((fun x ↦ ⟪a, x⟫_ℝ) '' hybridDomeSet c r D) (hybridDomePrimalMinVal a c r D) := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_hybridDomeSet c r D).exists_isMinOn hne
    (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
  have hleast : IsLeast ((fun y ↦ ⟪a, y⟫_ℝ) '' hybridDomeSet c r D) ⟪a, x⟫_ℝ :=
    ⟨⟨x, hx, rfl⟩, fun _ ⟨_, hy, h⟩ ↦ h ▸ hmin hy⟩
  rwa [hybridDomePrimalMinVal_def, hleast.csInf_eq]
end HybridDome

section HybridDomeDuality
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J]

/-- Lagrangian dual objective `ballLinearMinVal (a - ∑ j, μ j • D j) c r` for the multi-halfspace
hybrid dome minimization problem. -/
noncomputable def hybridDomeDualObj (a c : H) (r : ℝ) (D : J → H) (μ : J → ℝ) : ℝ :=
  ballLinearMinVal (a - ∑ j, μ j • D j) c r

lemma hybridDomeDualObj_def (a c : H) (r : ℝ) (D : J → H) (μ : J → ℝ) :
    hybridDomeDualObj a c r D μ = ballLinearMinVal (a - ∑ j, μ j • D j) c r := rfl

@[simp, grind =] lemma hybridDomeDualObj_zero (a c : H) (r : ℝ) (D : J → H) :
    hybridDomeDualObj a c r D 0 = ballLinearMinVal a c r := by simp [hybridDomeDualObj_def]

/-- Dual supremum `sSup (hybridDomeDualObj a c r D '' {μ | ∀ j, 0 ≤ μ j})` for the multi-halfspace
hybrid dome problem. -/
noncomputable def hybridDomeDualMaxVal (a c : H) (r : ℝ) (D : J → H) : ℝ :=
  sSup (hybridDomeDualObj a c r D '' {μ | ∀ j, 0 ≤ μ j})

lemma hybridDomeDualMaxVal_def (a c : H) (r : ℝ) (D : J → H) :
    hybridDomeDualMaxVal a c r D = sSup (hybridDomeDualObj a c r D '' {μ | ∀ j, 0 ≤ μ j}) := rfl

/-- Pointwise weak duality for the multi-halfspace hybrid dome: for `∀ j, 0 ≤ μ j` and
`x ∈ hybridDomeSet c r D`, `hybridDomeDualObj a c r D μ ≤ ⟪a, x⟫_ℝ`. -/
theorem hybridDomeDualObj_le_inner (a c : H) {r : ℝ} (D : J → H) {μ : J → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {x : H} (hx : x ∈ hybridDomeSet c r D) :
    hybridDomeDualObj a c r D μ ≤ ⟪a, x⟫_ℝ := by
  have hle := ballLinearMinVal_le_inner (a - ∑ j, μ j • D j) c hx.1
  have hsum : 0 ≤ ⟪∑ j, μ j • D j, x⟫_ℝ := by
    rw [sum_inner]
    exact Finset.sum_nonneg fun j _ ↦ by
      rw [real_inner_smul_left]; exact mul_nonneg (hμ j) (hx.2 j)
  rw [inner_sub_left] at hle; rw [hybridDomeDualObj_def]; linarith

private lemma bddAbove_image_hybridDomeDualObj (a c : H) {r : ℝ} (D : J → H)
    (hne : (hybridDomeSet c r D).Nonempty) :
    BddAbove (hybridDomeDualObj a c r D '' {μ | ∀ j, 0 ≤ μ j}) :=
  let ⟨x₀, hx₀⟩ := hne
  ⟨⟪a, x₀⟫_ℝ, fun _ ⟨_, hμ, h⟩ ↦ h ▸ hybridDomeDualObj_le_inner a c D hμ hx₀⟩

/-- Whenever `hybridDomeSet c r D` is nonempty, `ballLinearMinVal` lower-bounds
`hybridDomeDualMaxVal`. -/
theorem ballLinearMinVal_le_hybridDomeDualMaxVal (a c : H) {r : ℝ} (D : J → H)
    (hne : (hybridDomeSet c r D).Nonempty) :
    ballLinearMinVal a c r ≤ hybridDomeDualMaxVal a c r D := by
  rw [← hybridDomeDualObj_zero a c r D, hybridDomeDualMaxVal_def]
  exact le_csSup (bddAbove_image_hybridDomeDualObj a c D hne) ⟨0, fun _ ↦ le_rfl, rfl⟩

/-- Weak duality: `hybridDomeDualMaxVal a c r D ≤ hybridDomePrimalMinVal a c r D` whenever
`hybridDomeSet c r D` is nonempty. -/
theorem hybridDomeDualMaxVal_le_primalMinVal (a c : H) {r : ℝ} (D : J → H)
    (hne : (hybridDomeSet c r D).Nonempty) :
    hybridDomeDualMaxVal a c r D ≤ hybridDomePrimalMinVal a c r D :=
  let ⟨x₀, hx₀⟩ := hne
  csSup_le ⟨hybridDomeDualObj a c r D 0, 0, fun _ ↦ le_rfl, rfl⟩ fun _ ⟨_, hμ, h⟩ ↦
    h ▸ le_csInf ⟨⟪a, x₀⟫_ℝ, x₀, hx₀, rfl⟩
      fun _ ⟨_, hx, h'⟩ ↦ h' ▸ hybridDomeDualObj_le_inner a c D hμ hx

private lemma nonneg_of_forall_pos_add_mul_nonneg_aux {p q : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → 0 ≤ p + ε * q) : 0 ≤ p := by
  by_contra hp; push Not at hp
  have hq : 0 < |q| + 1 := by positivity
  let ε : ℝ := (-p / 2) / (|q| + 1)
  have hε : 0 < ε := div_pos (by linarith) hq
  have hle : ε * q ≤ ε * |q| := mul_le_mul_of_nonneg_left (le_abs_self q) hε.le
  have hmul : ε * (|q| + 1) = -p / 2 := div_mul_cancel₀ (-p / 2) hq.ne'
  nlinarith [h ε hε, abs_nonneg q]

/-- **Slater Lagrange multiplier theorem for a closed ball intersected with finitely many
homogeneous halfspaces**: in any real inner product space `H`, if there exists a Slater point
`x₀ ∈ Metric.closedBall c r` with `0 < ⟪D j, x₀⟫_ℝ` for all `j : J`, then there exists a
nonnegative multiplier vector `μ : J → ℝ` attaining
`hybridDomeDualObj a c r D μ = hybridDomePrimalMinVal a c r D`. -/
theorem exists_lagrange_multiplier_closedBall_halfspaces (a c : H) {r : ℝ} (D : J → H)
    (hSlater : ∃ x₀ ∈ Metric.closedBall c r, ∀ j : J, 0 < ⟪D j, x₀⟫_ℝ) :
    ∃ μ : J → ℝ, (∀ j : J, 0 ≤ μ j) ∧
      hybridDomeDualObj a c r D μ = hybridDomePrimalMinVal a c r D := by
  classical
  obtain ⟨x₀, hx₀_ball, hx₀_pos⟩ := hSlater
  have hr : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.mp hx₀_ball)
  have hx₀_dome : x₀ ∈ hybridDomeSet c r D := ⟨hx₀_ball, fun j ↦ (hx₀_pos j).le⟩
  set pStar : ℝ := hybridDomePrimalMinVal a c r D
  let W : Set (WithLp 2 (ℝ × EuclideanSpace ℝ J)) :=
    {z | ∃ x ∈ Metric.closedBall c r, ∃ t : ℝ, 0 < t ∧ ∃ s : J → ℝ, (∀ j, 0 < s j) ∧
      z = WithLp.toLp 2 (⟪a, x⟫_ℝ - pStar + t, WithLp.toLp 2 (fun j ↦ -⟪D j, x⟫_ℝ + s j))}
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨x₁, hx₁, t₁, ht₁, s₁, hs₁, rfl⟩ _ ⟨x₂, hx₂, t₂, ht₂, s₂, hs₂, rfl⟩ u v hu hv huv
    have hpos : ∀ {p q : ℝ}, 0 < p → 0 < q → 0 < u * p + v * q := fun {p q} hp hq ↦ by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · rw [zero_add] at huv; subst huv; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hu' hp) (mul_nonneg hv hq.le)
    refine ⟨u • x₁ + v • x₂, convex_closedBall c r hx₁ hx₂ hu hv huv, u * t₁ + v * t₂,
      hpos ht₁ ht₂, fun j ↦ u * s₁ j + v * s₂ j, fun j ↦ hpos (hs₁ j) (hs₂ j),
      (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ J)).injective (Prod.ext ?_ ?_)⟩
    · change u * (⟪a, x₁⟫_ℝ - pStar + t₁) + v * (⟪a, x₂⟫_ℝ - pStar + t₂) =
        ⟪a, u • x₁ + v • x₂⟫_ℝ - pStar + (u * t₁ + v * t₂)
      rw [inner_add_right, inner_smul_right, inner_smul_right]; linear_combination -pStar * huv
    · ext j; change u * (-⟪D j, x₁⟫_ℝ + s₁ j) + v * (-⟪D j, x₂⟫_ℝ + s₂ j) =
        -⟪D j, u • x₁ + v • x₂⟫_ℝ + (u * s₁ j + v * s₂ j)
      rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
  have hW_ne : W.Nonempty :=
    ⟨WithLp.toLp 2 (⟪a, x₀⟫_ℝ - pStar + 1, WithLp.toLp 2 (fun j ↦ -⟪D j, x₀⟫_ℝ + 1)),
      x₀, hx₀_ball, 1, zero_lt_one, fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
  have h0_not_mem : (0 : WithLp 2 (ℝ × EuclideanSpace ℝ J)) ∉ W := by
    rintro ⟨x, hx_ball, t, ht, s, hs, heq⟩
    have hfst : ⟪a, x⟫_ℝ - pStar + t = 0 := congrArg (fun z ↦ z.fst) heq.symm
    have hfeas : ∀ j : J, 0 ≤ ⟪D j, x⟫_ℝ := fun j ↦ by
      have hsnd : -⟪D j, x⟫_ℝ + s j = 0 := congrArg (fun z ↦ z.snd j) heq.symm
      linarith [hs j]
    linarith [hybridDomePrimalMinVal_le_inner a c D ⟨hx_ball, hfeas⟩]
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let α : ℝ := v.fst
  let β : J → ℝ := fun j ↦ v.snd j
  have hsep : ∀ {x : H}, x ∈ Metric.closedBall c r → ∀ {t : ℝ}, 0 < t →
      ∀ {s : J → ℝ}, (∀ j, 0 < s j) →
      0 ≤ α * (⟪a, x⟫_ℝ - pStar + t) + ∑ j : J, β j * (-⟪D j, x⟫_ℝ + s j) := by
    intro x hx t ht s hs
    have hle := hvW _ ⟨x, hx, t, ht, s, hs, rfl⟩
    rw [WithLp.prod_inner_apply, PiLp.inner_apply] at hle
    simpa [α, β, RCLike.inner_apply, mul_comm] using hle
  have hα_nn : 0 ≤ α := by
    by_contra hα_neg; push Not at hα_neg
    let B : ℝ := α * (⟪a, x₀⟫_ℝ - pStar) + ∑ j : J, β j * (-⟪D j, x₀⟫_ℝ + 1)
    let t : ℝ := (|B| + 1) / (-α)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hα_neg)
    have hle := hsep hx₀_ball ht (s := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    have hcancel : α * t = -(|B| + 1) := by dsimp [t]; field_simp [hα_neg.ne]
    nlinarith [le_abs_self B]
  have hβ_nn : ∀ j : J, 0 ≤ β j := fun j₀ ↦ by
    by_contra hβ_neg; push Not at hβ_neg
    let B : ℝ := α * (⟪a, x₀⟫_ℝ - pStar + 1) + ∑ j : J, β j * (-⟪D j, x₀⟫_ℝ) +
      ∑ j ∈ Finset.univ.erase j₀, β j
    let M : ℝ := (|B| + 1) / (-β j₀)
    have hM : 0 < M := div_pos (by positivity) (neg_pos.mpr hβ_neg)
    let s : J → ℝ := fun j ↦ if j = j₀ then M else 1
    have hle := hsep hx₀_ball zero_lt_one (s := s) (fun j ↦ by dsimp [s]; split_ifs <;> linarith)
    have hsum_split : ∑ j : J, β j * (-⟪D j, x₀⟫_ℝ + s j) =
        (∑ j : J, β j * (-⟪D j, x₀⟫_ℝ)) + (∑ j ∈ Finset.univ.erase j₀, β j) + β j₀ * M := by
      have h1 : ∑ j : J, β j * (-⟪D j, x₀⟫_ℝ + s j) =
          (∑ j : J, β j * (-⟪D j, x₀⟫_ℝ)) + ∑ j : J, β j * s j := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ j : J, β j * s j = β j₀ * M + ∑ j ∈ Finset.univ.erase j₀, β j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        exact congrArg₂ (· + ·) (by simp [s])
          (Finset.sum_congr rfl fun j hj ↦ by simp [s, Finset.ne_of_mem_erase hj])
      linarith
    have hcancel : β j₀ * M = -(|B| + 1) := by dsimp [M]; field_simp [hβ_neg.ne]
    nlinarith [le_abs_self B]
  have hFJ : ∀ x ∈ Metric.closedBall c r,
      0 ≤ α * (⟪a, x⟫_ℝ - pStar) + ∑ j : J, β j * (-⟪D j, x⟫_ℝ) := fun x hx ↦
    nonneg_of_forall_pos_add_mul_nonneg_aux (q := α + ∑ j : J, β j) fun ε hε ↦ by
      have hle := hsep hx hε (s := fun _ ↦ ε) (fun _ ↦ hε)
      have hsum : ∑ j : J, β j * (-⟪D j, x⟫_ℝ + ε) =
          (∑ j : J, β j * (-⟪D j, x⟫_ℝ)) + ε * ∑ j : J, β j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nn fun hα0 ↦ ?_
    have hhat := hFJ x₀ hx₀_ball; rw [← hα0, zero_mul, zero_add] at hhat
    have hnp : ∀ j ∈ (Finset.univ : Finset J), β j * (-⟪D j, x₀⟫_ℝ) ≤ 0 := fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hβ_nn j) (neg_nonpos.mpr (hx₀_pos j).le)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj ↦ neg_nonneg.mpr (hnp j hj))).mp
      (by rw [Finset.sum_neg_distrib, neg_eq_zero]; exact le_antisymm (Finset.sum_nonpos hnp) hhat)
    exact hv0 ((WithLp.equiv 2 (ℝ × EuclideanSpace ℝ J)).injective (Prod.ext hα0.symm
      (by ext j; exact (mul_eq_zero.mp (neg_eq_zero.mp (hall0 j (Finset.mem_univ j)))).resolve_right
            (by linarith [hx₀_pos j]))))
  let μ : J → ℝ := fun j ↦ β j / α
  have hμ_nn : ∀ j : J, 0 ≤ μ j := fun j ↦ div_nonneg (hβ_nn j) hα_pos.le
  refine ⟨μ, hμ_nn, le_antisymm
    (le_csInf ⟨⟪a, x₀⟫_ℝ, x₀, hx₀_dome, rfl⟩
      fun _ ⟨_, hx, h⟩ ↦ h ▸ hybridDomeDualObj_le_inner a c D hμ_nn hx) ?_⟩
  let uVec : H := a - ∑ j : J, μ j • D j
  let xMin : H := ballLinearMinimizer uVec c r
  have hdiv := div_nonneg (hFJ xMin (ballLinearMinimizer_mem_closedBall uVec c hr)) hα_pos.le
  have hexp : (α * (⟪a, xMin⟫_ℝ - pStar) + ∑ j : J, β j * (-⟪D j, xMin⟫_ℝ)) / α =
      ⟪uVec, xMin⟫_ℝ - pStar := by
    rw [add_div, mul_div_cancel_left₀ _ hα_pos.ne', Finset.sum_div]
    simp only [mul_div_right_comm]; dsimp only [uVec, μ]
    rw [inner_sub_left, sum_inner]
    simp only [real_inner_smul_left, mul_neg, Finset.sum_neg_distrib]; ring
  rw [hexp, inner_ballLinearMinimizer] at hdiv
  rw [hybridDomeDualObj_def]; linarith

/-- **Strong duality for multi-halfspace hybrid domes under Slater's condition**: if there exists
`x₀ ∈ Metric.closedBall c r` with `0 < ⟪D j, x₀⟫_ℝ` for all `j : J`, then
`hybridDomeDualMaxVal a c r D = hybridDomePrimalMinVal a c r D`. -/
theorem hybridDomeDualMaxVal_eq_primalMinVal_of_slater (a c : H) {r : ℝ} (D : J → H)
    (hSlater : ∃ x₀ ∈ Metric.closedBall c r, ∀ j : J, 0 < ⟪D j, x₀⟫_ℝ) :
    hybridDomeDualMaxVal a c r D = hybridDomePrimalMinVal a c r D := by
  obtain ⟨x₀, hx₀_ball, hx₀_pos⟩ := hSlater
  have hne : (hybridDomeSet c r D).Nonempty := ⟨x₀, hx₀_ball, fun j ↦ (hx₀_pos j).le⟩
  obtain ⟨μ, hμ, hμ_eq⟩ :=
    exists_lagrange_multiplier_closedBall_halfspaces a c D ⟨x₀, hx₀_ball, hx₀_pos⟩
  refine le_antisymm (hybridDomeDualMaxVal_le_primalMinVal a c D hne) ?_
  rw [← hμ_eq, hybridDomeDualMaxVal_def]
  exact le_csSup (bddAbove_image_hybridDomeDualObj a c D hne) ⟨μ, hμ, rfl⟩
end HybridDomeDuality

section HomDomeSlater
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma homDomeSet_eq_hybridDomeSet_unit (c : H) (r : ℝ) (d : H) :
    homDomeSet c r d = hybridDomeSet c r (fun _ : Unit ↦ d) := by ext x; simp

/-- Primal attainment for `homDomeSet`: in a finite-dimensional real inner product space, whenever
`homDomeSet c r d` is nonempty, `homDomeMinVal a c r d` is attained on `homDomeSet c r d`. -/
theorem isLeast_inner_homDomeSet [FiniteDimensional ℝ H] (a c : H) {r : ℝ} (d : H)
    (hne : (homDomeSet c r d).Nonempty) :
    IsLeast ((fun x ↦ ⟪a, x⟫_ℝ) '' homDomeSet c r d) (homDomeMinVal a c r d) := by
  simpa [homDomeMinVal_def, hybridDomePrimalMinVal_def, homDomeSet_eq_hybridDomeSet_unit] using
    isLeast_inner_hybridDomeSet a c (fun _ : Unit ↦ d)
      (by rwa [← homDomeSet_eq_hybridDomeSet_unit])

/-- **Slater Lagrange multiplier theorem for a single-halfspace homogeneous spherical-cap dome**:
if there exists `x₀ ∈ Metric.closedBall c r` with `0 < ⟪d, x₀⟫_ℝ`, then there exists `μ ≥ 0`
attaining `homDomeDualObj a c r d μ = homDomeMinVal a c r d`. -/
theorem exists_lagrange_multiplier_homDome (a c : H) {r : ℝ} (d : H)
    (hSlater : ∃ x₀ ∈ Metric.closedBall c r, 0 < ⟪d, x₀⟫_ℝ) :
    ∃ μ : ℝ, 0 ≤ μ ∧ homDomeDualObj a c r d μ = homDomeMinVal a c r d := by
  obtain ⟨x₀, hx₀_ball, hx₀_pos⟩ := hSlater
  obtain ⟨μ, hμ, hμ_eq⟩ := exists_lagrange_multiplier_closedBall_halfspaces a c
    (fun _ : Unit ↦ d) ⟨x₀, hx₀_ball, fun _ ↦ hx₀_pos⟩
  exact ⟨μ (), hμ (), by simpa [homDomeDualObj_def, hybridDomeDualObj_def, homDomeMinVal_def,
    hybridDomePrimalMinVal_def, homDomeSet_eq_hybridDomeSet_unit] using hμ_eq⟩

/-- **Strong duality for a single-halfspace homogeneous spherical-cap dome under Slater's
condition**: if there exists `x₀ ∈ Metric.closedBall c r` with `0 < ⟪d, x₀⟫_ℝ`, then
`homDomeDualMaxVal a c r d = homDomeMinVal a c r d`. -/
theorem homDomeDualMaxVal_eq_homDomeMinVal_of_slater (a c : H) {r : ℝ} (d : H)
    (hSlater : ∃ x₀ ∈ Metric.closedBall c r, 0 < ⟪d, x₀⟫_ℝ) :
    homDomeDualMaxVal a c r d = homDomeMinVal a c r d := by
  obtain ⟨x₀, hx₀_ball, hx₀_pos⟩ := hSlater
  have hne : (homDomeSet c r d).Nonempty := ⟨x₀, hx₀_ball, hx₀_pos.le⟩
  obtain ⟨μ, hμ, hμ_eq⟩ := exists_lagrange_multiplier_homDome a c d ⟨x₀, hx₀_ball, hx₀_pos⟩
  refine le_antisymm (homDomeDualMaxVal_le_homDomeMinVal a c d hne) ?_
  rw [← hμ_eq, homDomeDualMaxVal_def]
  exact le_csSup ⟨⟪a, x₀⟫_ℝ, fun _ ⟨_, ht, h⟩ ↦
    h ▸ homDomeDualObj_le_inner a c d ht ⟨hx₀_ball, hx₀_pos.le⟩⟩ ⟨μ, hμ, rfl⟩
end HomDomeSlater

/-! ### Pairwise dome relaxation -/

section PairwiseDome
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pairwise dome relaxation `sSup (insert (ballLinearMinVal a c r) (Set.range fun j ↦
homDomeMinVal a c r (D j)))`, maximizing the ball bound and all single-halfspace dome bounds.
Inserting `ballLinearMinVal a c r` handles empty `J` cleanly without degenerate `sSup ∅ = 0`. -/
noncomputable def pairwiseDomeMinVal (a c : H) (r : ℝ) (D : J → H) : ℝ :=
  sSup (insert (ballLinearMinVal a c r) (Set.range fun j ↦ homDomeMinVal a c r (D j)))

lemma pairwiseDomeMinVal_def (a c : H) (r : ℝ) (D : J → H) :
    pairwiseDomeMinVal a c r D =
      sSup (insert (ballLinearMinVal a c r) (Set.range fun j ↦ homDomeMinVal a c r (D j))) := rfl

@[simp, grind =] lemma pairwiseDomeMinVal_of_isEmpty [IsEmpty J] (a c : H) (r : ℝ) (D : J → H) :
    pairwiseDomeMinVal a c r D = ballLinearMinVal a c r := by
  simp [pairwiseDomeMinVal_def, Set.range_eq_empty]

private lemma bddAbove_pairwiseDomeSet (a c : H) {r : ℝ} (D : J → H)
    (hne : (hybridDomeSet c r D).Nonempty) :
    BddAbove (insert (ballLinearMinVal a c r) (Set.range fun j ↦ homDomeMinVal a c r (D j))) := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨⟪a, x₀⟫_ℝ, ?_⟩
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact ballLinearMinVal_le_inner a c hx₀.1
  · exact homDomeMinVal_le_inner a c (D j) ⟨hx₀.1, hx₀.2 j⟩

/-- `pairwiseDomeMinVal` dominates `ballLinearMinVal` whenever `hybridDomeSet c r D` is nonempty. -/
theorem ballLinearMinVal_le_pairwiseDomeMinVal (a c : H) {r : ℝ} (D : J → H)
    (hne : (hybridDomeSet c r D).Nonempty) :
    ballLinearMinVal a c r ≤ pairwiseDomeMinVal a c r D :=
  le_csSup (bddAbove_pairwiseDomeSet a c D hne) (Set.mem_insert _ _)

/-- `pairwiseDomeMinVal` dominates every single-halfspace dome value `homDomeMinVal a c r (D j)`
whenever `hybridDomeSet c r D` is nonempty. -/
theorem homDomeMinVal_le_pairwiseDomeMinVal (a c : H) {r : ℝ} (D : J → H)
    (hne : (hybridDomeSet c r D).Nonempty) (j : J) :
    homDomeMinVal a c r (D j) ≤ pairwiseDomeMinVal a c r D :=
  le_csSup (bddAbove_pairwiseDomeSet a c D hne) (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

/-- Every point `x ∈ hybridDomeSet c r D` satisfies `pairwiseDomeMinVal a c r D ≤ ⟪a, x⟫_ℝ`. -/
theorem pairwiseDomeMinVal_le_inner (a c : H) {r : ℝ} (D : J → H) {x : H}
    (hx : x ∈ hybridDomeSet c r D) : pairwiseDomeMinVal a c r D ≤ ⟪a, x⟫_ℝ := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact ballLinearMinVal_le_inner a c hx.1
  · exact homDomeMinVal_le_inner a c (D j) ⟨hx.1, hx.2 j⟩

/-- `pairwiseDomeMinVal` is bounded above by the joint multi-halfspace infimum
`hybridDomePrimalMinVal` whenever `hybridDomeSet c r D` is nonempty. -/
theorem pairwiseDomeMinVal_le_hybridDomePrimalMinVal (a c : H) {r : ℝ} (D : J → H)
    (hne : (hybridDomeSet c r D).Nonempty) :
    pairwiseDomeMinVal a c r D ≤ hybridDomePrimalMinVal a c r D :=
  let ⟨x₀, hx₀⟩ := hne
  le_csInf ⟨⟪a, x₀⟫_ℝ, x₀, hx₀, rfl⟩ fun _ ⟨_, hx, h⟩ ↦ h ▸ pairwiseDomeMinVal_le_inner a c D hx
end PairwiseDome

/-! ### Concrete planar separation and sharpness witnesses -/

section PlanarWitnesses

private lemma planar_ballMinVal_neg_aux :
    ballLinearMinVal (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] (4 / 5) < 0 := by
  rw [ballLinearMinVal_def, PiLp.inner_apply, Fin.sum_univ_two]
  have hnorm : ‖(!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
    rw [← show ‖(!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm]
  have h1 : (1 : ℝ) < (4 / 5 : ℝ) * Real.sqrt 2 := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num)
  norm_num; linarith

private lemma planar_dualObj_one_eq :
    homDomeDualObj (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] (4 / 5) !₂[0, 1] 1 =
      1 / 5 := by
  have hnorm : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num)
  rw [homDomeDualObj_def, ballLinearMinVal_def,
    show (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) - (1 : ℝ) • !₂[0, 1] = !₂[1, 0] by
      ext i; fin_cases i <;> norm_num,
    real_inner_self_eq_norm_sq, hnorm]
  norm_num

/-- Strict ball-versus-dome screening separation on `EuclideanSpace ℝ (Fin 2)`: there exist
`a, c, d` and `r > 0` such that the closed-ball bound `ballLinearMinVal a c r` is strictly
negative, whereas both the single-halfspace dome bound `homDomeMinVal a c r d` and the pairwise
dome bound `pairwiseDomeMinVal a c r (fun _ : Fin 1 ↦ d)` are strictly positive. -/
theorem exists_ballLinearMinVal_neg_and_homDomeMinVal_pos :
    ∃ (a c d : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      0 < r ∧ (homDomeSet c r d).Nonempty ∧ ballLinearMinVal a c r < 0 ∧
      0 < homDomeMinVal a c r d ∧ 0 < pairwiseDomeMinVal a c r (fun _ : Fin 1 ↦ d) := by
  let a : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let c : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let d : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let r : ℝ := 4 / 5
  have hc_mem : c ∈ homDomeSet c r d :=
    ⟨Metric.mem_closedBall_self (by positivity),
      by change 0 ≤ ⟪d, c⟫_ℝ; rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [c, d]⟩
  have hhom_pos : 0 < homDomeMinVal a c r d :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 5)
      (planar_dualObj_one_eq.symm.le.trans
        (homDomeDualObj_le_homDomeMinVal a c d zero_le_one ⟨c, hc_mem⟩))
  have hhyb_ne : (hybridDomeSet c r (fun _ : Fin 1 ↦ d)).Nonempty :=
    ⟨c, hc_mem.1, fun _ ↦ hc_mem.2⟩
  exact ⟨a, c, d, r, by positivity, ⟨c, hc_mem⟩, planar_ballMinVal_neg_aux, hhom_pos,
    hhom_pos.trans_le (homDomeMinVal_le_pairwiseDomeMinVal a c (fun _ : Fin 1 ↦ d) hhyb_ne 0)⟩

/-- Strong duality witness on `EuclideanSpace ℝ (Fin 2)` with a strictly positive optimal Lagrange
multiplier `μ > 0`, strict Slater feasibility, and strict improvement over `ballLinearMinVal`. -/
theorem exists_hybridDome_slater_pos_multiplier :
    ∃ (a c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (D : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (μ : Fin 1 → ℝ),
      0 < r ∧ ‖x₀ - c‖ < r ∧ (∀ j, 0 < ⟪D j, x₀⟫_ℝ) ∧ 0 < μ 0 ∧
      ballLinearMinVal a c r < hybridDomePrimalMinVal a c r D ∧
      hybridDomeDualObj a c r D μ = hybridDomePrimalMinVal a c r D ∧
      hybridDomeDualMaxVal a c r D = hybridDomePrimalMinVal a c r D := by
  let a : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let c : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let D : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[0, 1]
  let r : ℝ := 4 / 5
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1 / 2]
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1 / 5, 0]
  let μ : Fin 1 → ℝ := fun _ ↦ 1
  have hx₀_ball : ‖x₀ - c‖ < r := by
    have hnorm : ‖x₀ - c‖ = 1 / 2 := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀, c])
    rw [hnorm]; norm_num [r]
  have hx₀_pos : ∀ j : Fin 1, 0 < ⟪D j, x₀⟫_ℝ := fun _ ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [D, x₀]
  have hxStar_mem : xStar ∈ hybridDomeSet c r D :=
    ⟨Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm]
      exact ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
        (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [xStar, c, r])).le),
      fun _ ↦ by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [D, xStar]⟩
  have hxStar_val : ⟪a, xStar⟫_ℝ = 1 / 5 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a, xStar]
  have hdual_val : hybridDomeDualObj a c r D μ = 1 / 5 := by
    simpa [hybridDomeDualObj_def, homDomeDualObj_def, Fin.sum_univ_one, a, c, D, r, μ] using
      planar_dualObj_one_eq
  have hprim_eq : hybridDomePrimalMinVal a c r D = 1 / 5 :=
    le_antisymm ((hybridDomePrimalMinVal_le_inner a c D hxStar_mem).trans_eq hxStar_val)
      (hdual_val ▸ le_csInf ⟨⟪a, xStar⟫_ℝ, xStar, hxStar_mem, rfl⟩
        fun _ ⟨_, hx, h⟩ ↦ h ▸ hybridDomeDualObj_le_inner a c D (fun _ ↦ zero_le_one) hx)
  have hx₀_mem : x₀ ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hx₀_ball.le
  exact ⟨a, c, r, D, x₀, μ, by positivity, hx₀_ball, hx₀_pos, zero_lt_one,
    planar_ballMinVal_neg_aux.trans (by rw [hprim_eq]; norm_num),
    hdual_val.trans hprim_eq.symm,
    hybridDomeDualMaxVal_eq_primalMinVal_of_slater a c D ⟨x₀, hx₀_mem, hx₀_pos⟩⟩

/-- Sharpness witness for Slater's condition on `EuclideanSpace ℝ (Fin 2)`: when `r > 0`,
`c = (-r, 0)`, `d = (1, 0)`, and `a = (0, 1)`, the dome collapses to `{0}`, Slater's condition
fails (no point in the closed ball has strictly positive pairing with `d`), and no finite
Lagrange multiplier attains `homDomeMinVal a c r d = 0`. -/
theorem not_slater_and_dual_unattained_of_tangent_ball {r : ℝ} (hr : 0 < r) :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let c : EuclideanSpace ℝ (Fin 2) := !₂[-r, 0]
    let d : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    homDomeSet c r d = {0} ∧
    (¬ ∃ x₀ ∈ Metric.closedBall c r, 0 < ⟪d, x₀⟫_ℝ) ∧
    (¬ ∃ x₀ : EuclideanSpace ℝ (Fin 2), ‖x₀ - c‖ < r ∧ 0 < ⟪d, x₀⟫_ℝ) ∧
    ∀ μ : ℝ, homDomeDualObj a c r d μ < homDomeMinVal a c r d := by
  intro a c d
  have hinner_d : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪d, x⟫_ℝ = x 0 := fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [d]
  have hball_nonpos : ∀ x ∈ Metric.closedBall c r, ⟪d, x⟫_ℝ ≤ 0 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    simp only [PiLp.sub_apply, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_neg_eq_add, sub_zero] at hsq
    rw [hinner_d]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + r)]
  have hdome_eq : homDomeSet c r d = {0} := by
    ext x; rw [mem_homDomeSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx_ball, hx_nn⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨Metric.mem_closedBall.mpr ?_, by simp⟩⟩
    · have hx0 : x 0 = 0 := le_antisymm (by simpa [hinner_d] using hball_nonpos x hx_ball)
        (by simpa [hinner_d] using hx_nn)
      rw [Metric.mem_closedBall, dist_eq_norm] at hx_ball
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hx_ball 2
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
      simp only [PiLp.sub_apply, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hx0, zero_sub, neg_neg, sub_zero] at hsq
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg (x 1)))
      ext i; fin_cases i <;> simp [hx0, hx1]
    · rw [dist_eq_norm, zero_sub, norm_neg]
      exact ((sq_eq_sq₀ (norm_nonneg c) hr.le).mp
        (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [c])).le
  have hmin_zero : homDomeMinVal a c r d = 0 := by
    rw [homDomeMinVal_def, hdome_eq, Set.image_singleton, inner_zero_right, csInf_singleton]
  have hno_slater₁ : ¬ ∃ x₀ ∈ Metric.closedBall c r, 0 < ⟪d, x₀⟫_ℝ :=
    fun ⟨x₀, hx₀, hpos⟩ ↦ by linarith [hball_nonpos x₀ hx₀]
  refine ⟨hdome_eq, hno_slater₁, fun ⟨x₀, hx₀, hpos⟩ ↦ hno_slater₁
    ⟨x₀, show x₀ ∈ Metric.closedBall c r by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx₀.le,
      hpos⟩, fun μ ↦ ?_⟩
  rw [hmin_zero, homDomeDualObj_def, ballLinearMinVal_def]
  have hinner : ⟪a - μ • d, c⟫_ℝ = r * μ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [a, c, d]
  have hnorm : ‖a - μ • d‖ = Real.sqrt (μ ^ 2 + 1) := by
    rw [← show ‖a - μ • d‖ ^ 2 = μ ^ 2 + 1 by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [a, d],
      Real.sqrt_sq (norm_nonneg _)]
  rw [hinner, hnorm]
  have hlt : μ < Real.sqrt (μ ^ 2 + 1) := by
    by_cases hμ : 0 ≤ μ
    · exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
        (by rw [Real.sq_sqrt (by positivity)]; linarith)
    · linarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < μ ^ 2 + 1)]
  nlinarith
end PlanarWitnesses

end Optimization
