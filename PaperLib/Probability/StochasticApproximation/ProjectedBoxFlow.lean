/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.Control.ProjectedLaSalle
public import PaperLib.Probability.StochasticApproximation.AttractorTrap

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coordinate Box Projections, Zarantonello Tangent Cones, and Projected Box ODE Flows

Coordinate hyperrectangles $[a, b] = \prod_{i=1}^d [a_i, b_i] \subset \mathbb{R}^d$, their
Euclidean projections $\Pi_{[a,b]}$, Zarantonello tangent-cone projections $\Pi_{T_{[a,b]}(x)}$,
Carathéodory solutions to $\dot{z}(t) = \Pi_{T_{[a,b]}(z(t))}(h(z(t)))$, global existence,
uniqueness, exponential $e^{Lt}$ Lipschitz dependence on initial conditions, joint continuity, and
continuous dynamical semigroup structure.

## Main declarations

- `ProbabilityTheory.boxSet`: compact coordinate hyperrectangle `[a, b]` in
  `EuclideanSpace ℝ (Fin d)` realized via `BoxProjection.extendedBox`, together with closedness,
  boundedness, compactness, convexity, and nonemptiness APIs.
- `ProbabilityTheory.boxProj`: coordinatewise box projection realized via
  `BoxProjection.extendedEuclideanBoxProj` with variational characterization, equality with
  `GameTheory.hilbertProjection`, and global `1`-Lipschitz nonexpansiveness.
- `ProbabilityTheory.boxTangentProj`: tangent-cone projection onto `boxSet a b`, with
  Zarantonello's directional derivative limit `tendsto_boxProj_sub_div_nhdsGT_zero`,
  identification with `PaperLib.Optimization.vectorFieldProj`, contractivity, gradient descent
  dissipation, variational inequality, and equilibrium characterization.
- `ProbabilityTheory.IsProjectedBoxSol`: Carathéodory projected box ODE trajectories, interval
  integrability (`ProbabilityTheory.intervalIntegrable_boxTangentProj`), and equivalence with
  `PaperLib.Optimization.IsProjectedFlowSol`.
- `ProbabilityTheory.norm_sub_le_exp_of_isProjectedBoxSol`: exponential `‖z₁ t - z₂ t‖ ≤
  ‖z₁ 0 - z₂ 0‖ * Real.exp (L * t)` contraction and uniqueness for Lipschitz drifts.
- `ProbabilityTheory.exists_isProjectedBoxSol`: global Carathéodory existence on `[0, ∞)` for
  every Lipschitz drift on `boxSet a b` via penalty ODEs.
- `ProbabilityTheory.projectedBoxFlow`: canonical global continuous dynamical semigroup
  (`isContinuousSemigroup_projectedBoxFlow`), jointly continuous on `[0, ∞) × boxSet a b`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Coordinate Boxes, Box Projections, and Zarantonello Tangent Projections -/

section BoxGeometry

private lemma isExtendedBox_coe {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) :
    BoxProjection.IsExtendedBox (fun i ↦ (a i : EReal)) (fun i ↦ (b i : EReal)) :=
  BoxProjection.isExtendedBox_iff.mpr fun i ↦
    ⟨EReal.coe_le_coe_iff.mpr (hab i), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Closed coordinate hyperrectangle
`{x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)}`, realized as the
finite-endpoint specialization of `BoxProjection.extendedBox`. -/
def boxSet {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  BoxProjection.extendedBox (fun i ↦ (a i : EReal)) (fun i ↦ (b i : EReal))

/-- Definitional equality linking `ProbabilityTheory.boxSet` to `BoxProjection.extendedBox`. -/
lemma boxSet_eq_extendedBox {d : ℕ} (a b : Fin d → ℝ) :
    boxSet a b = BoxProjection.extendedBox (fun i ↦ (a i : EReal)) (fun i ↦ (b i : EReal)) :=
  rfl

/-- Set-comprehension equality for `ProbabilityTheory.boxSet`. -/
lemma boxSet_def {d : ℕ} (a b : Fin d → ℝ) :
    boxSet a b = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
  ext x
  simp [boxSet_eq_extendedBox, BoxProjection.mem_extendedBox_iff,
    BoxProjection.extendedScalarInterval_coe_coe_eq_Icc]

/-- Membership characterization for `ProbabilityTheory.boxSet`. -/
@[simp, grind =]
lemma mem_boxSet_iff {d : ℕ} {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxSet a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  rw [boxSet_def]; rfl

/-- `boxSet a b` is closed in `EuclideanSpace ℝ (Fin d)`. -/
lemma isClosed_boxSet {d : ℕ} (a b : Fin d → ℝ) : IsClosed (boxSet a b) :=
  BoxProjection.isClosed_extendedBox _ _

/-- `boxSet a b` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
lemma isBounded_boxSet {d : ℕ} (a b : Fin d → ℝ) : Bornology.IsBounded (boxSet a b) := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
    (r := √(∑ i : Fin d, (max |a i| |b i|) ^ 2))).subset fun x hx ↦ ?_
  rw [mem_boxSet_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxi : |x i| ≤ max |a i| |b i| := abs_le.mpr
    ⟨by linarith [(hx i).1, neg_abs_le (a i), le_max_left |a i| |b i|],
      (hx i).2.trans ((le_abs_self (b i)).trans (le_max_right _ _))⟩
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxi 2

/-- `boxSet a b` is compact in `EuclideanSpace ℝ (Fin d)`. -/
lemma isCompact_boxSet {d : ℕ} (a b : Fin d → ℝ) : IsCompact (boxSet a b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_boxSet a b) (isBounded_boxSet a b)

/-- `boxSet a b` is convex in `EuclideanSpace ℝ (Fin d)`. -/
lemma convex_boxSet {d : ℕ} (a b : Fin d → ℝ) : Convex ℝ (boxSet a b) :=
  BoxProjection.convex_extendedBox _ _

/-- `boxSet a b` is nonempty if and only if `∀ i, a i ≤ b i`. -/
lemma nonempty_boxSet_iff {d : ℕ} {a b : Fin d → ℝ} :
    (boxSet a b).Nonempty ↔ ∀ i, a i ≤ b i := by
  rw [boxSet_eq_extendedBox, BoxProjection.nonempty_extendedBox_iff,
    BoxProjection.isExtendedBox_iff]
  refine forall_congr' fun i ↦ ?_
  simp [EReal.coe_ne_top, EReal.coe_ne_bot]

/-- Coordinatewise Euclidean projection `boxProj a b x` of `x : EuclideanSpace ℝ (Fin d)` onto
`boxSet a b`, defined as the finite-endpoint specialization of
`BoxProjection.extendedEuclideanBoxProj`. -/
noncomputable def boxProj {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  BoxProjection.extendedEuclideanBoxProj (fun i ↦ (a i : EReal)) (fun i ↦ (b i : EReal)) x

/-- Definitional equality linking `ProbabilityTheory.boxProj` to
`BoxProjection.extendedEuclideanBoxProj`. -/
lemma boxProj_eq_extendedEuclideanBoxProj {d : ℕ} (a b : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    boxProj a b x =
      BoxProjection.extendedEuclideanBoxProj (fun i ↦ (a i : EReal)) (fun i ↦ (b i : EReal)) x :=
  rfl

/-- Explicit coordinatewise formula for `ProbabilityTheory.boxProj`. -/
lemma boxProj_def {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    boxProj a b x = (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ max (min (x i) (b i)) (a i) := by
  ext i
  rw [boxProj_eq_extendedEuclideanBoxProj, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_coe_coe]
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.boxProj`. -/
@[simp, grind =]
lemma boxProj_apply {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    boxProj a b x i = max (min (x i) (b i)) (a i) := by
  rw [boxProj_eq_extendedEuclideanBoxProj, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_coe_coe]

/-- When `a i ≤ b i`, `boxProj a b x i` equals `min (b i) (max (a i) (x i))`. -/
lemma boxProj_apply_of_le {d : ℕ} {a b : Fin d → ℝ} {i : Fin d} (hab : a i ≤ b i)
    (x : EuclideanSpace ℝ (Fin d)) :
    boxProj a b x i = min (b i) (max (a i) (x i)) := by
  rw [boxProj_apply, max_min_distrib_right, max_eq_left hab, min_comm, max_comm (x i) (a i)]

/-- Whenever `∀ i, a i ≤ b i`, `boxProj a b x` lies in `boxSet a b`. -/
lemma boxProj_mem {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    (x : EuclideanSpace ℝ (Fin d)) : boxProj a b x ∈ boxSet a b :=
  BoxProjection.extendedEuclideanBoxProj_mem (isExtendedBox_coe hab) x

/-- On `boxSet a b`, `boxProj a b` acts as the identity. -/
lemma boxProj_eq_self {d : ℕ} {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ boxSet a b) : boxProj a b x = x :=
  BoxProjection.extendedEuclideanBoxProj_eq_self hx

/-- Variational inequality for `boxProj`: for any `x : EuclideanSpace ℝ (Fin d)` and
`y ∈ boxSet a b`, `⟪x - boxProj a b x, y - boxProj a b x⟫_ℝ ≤ 0`. -/
lemma inner_sub_boxProj_le_zero {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ boxSet a b) :
    ⟪x - boxProj a b x, y - boxProj a b x⟫_ℝ ≤ 0 := by
  have hab : ∀ i, a i ≤ b i := fun i ↦
    ((mem_boxSet_iff.mp hy i).1).trans (mem_boxSet_iff.mp hy i).2
  have hvi := (BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj
    (isExtendedBox_coe hab) x).inner_nonneg hy
  rw [← boxProj_eq_extendedEuclideanBoxProj] at hvi
  rw [← neg_sub (boxProj a b x) x, inner_neg_left]
  exact neg_nonpos.mpr hvi

/-- Identification of `boxProj a b x` with `GameTheory.hilbertProjection (boxSet a b)` whenever
`∀ i, a i ≤ b i`. -/
theorem boxProj_eq_hilbertProjection {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    (hne : (boxSet a b).Nonempty := nonempty_boxSet_iff.mpr hab)
    (x : EuclideanSpace ℝ (Fin d)) :
    boxProj a b x =
      GameTheory.hilbertProjection (boxSet a b) hne (isClosed_boxSet a b).isComplete
        (convex_boxSet a b) x :=
  BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection (isExtendedBox_coe hab) x

/-- Global `1`-Lipschitz nonexpansiveness of `boxProj a b` on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_boxProj_sub_le {d : ℕ} (a b : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖boxProj a b x - boxProj a b y‖ ≤ ‖x - y‖ :=
  BoxProjection.norm_extendedEuclideanBoxProj_sub_le _ _ x y

/-- Global `1`-Lipschitz witness for `boxProj a b`. -/
lemma lipschitzWith_one_boxProj {d : ℕ} (a b : Fin d → ℝ) : LipschitzWith 1 (boxProj a b) :=
  BoxProjection.lipschitzWith_one_extendedEuclideanBoxProj _ _

/-- Zarantonello tangent-cone projection `boxTangentProj a b x v` of a velocity vector `v` onto
the tangent cone of `boxSet a b` at `x`: clamps positive outward components on upper faces and
negative outward components on lower faces. -/
noncomputable def boxTangentProj {d : ℕ} (a b : Fin d → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    if a i < b i then
      (if x i ≤ a i then max 0 (v i) else if b i ≤ x i then min 0 (v i) else v i)
    else 0

/-- Definitional equality for `ProbabilityTheory.boxTangentProj`. -/
lemma boxTangentProj_def {d : ℕ} (a b : Fin d → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    boxTangentProj a b x v = (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
      if a i < b i then
        (if x i ≤ a i then max 0 (v i) else if b i ≤ x i then min 0 (v i) else v i)
      else 0 := rfl

/-- Coordinate evaluation of `ProbabilityTheory.boxTangentProj`. -/
@[simp, grind =]
lemma boxTangentProj_apply {d : ℕ} (a b : Fin d → ℝ) (x v : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    boxTangentProj a b x v i =
      if a i < b i then
        (if x i ≤ a i then max 0 (v i) else if b i ≤ x i then min 0 (v i) else v i)
      else 0 := rfl

private lemma tendsto_clamp_sub_div_nhdsGT_zero {a b x v : ℝ} (hx : x ∈ Set.Icc a b) :
    Tendsto (fun η : ℝ ↦ η⁻¹ * (min b (max a (x + η * v)) - x))
      (𝓝[>] 0)
      (𝓝 (if a < b then (if x ≤ a then max 0 v else if b ≤ x then min 0 v else v) else 0)) := by
  obtain ⟨hax, hxb⟩ := hx
  rcases eq_or_lt_of_le (hax.trans hxb) with rfl | hab
  · simp only [lt_irrefl, ↓reduceIte]
    have hxa : x = a := le_antisymm hxb hax
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun η (_ : 0 < η) ↦ ?_)
    have hmin : min a (max a (x + η * v)) = a := min_eq_left (le_max_left a _)
    dsimp only
    rw [hmin, hxa, sub_self, mul_zero]
  · simp only [hab, ↓reduceIte]
    rcases le_or_gt x a with hxa | hax'
    · have hx_eq : x = a := le_antisymm hxa hax
      simp only [hxa, ↓reduceIte]
      have h_ev : ∀ᶠ η : ℝ in 𝓝[>] 0, η⁻¹ * (min b (max a (x + η * v)) - x) = max 0 v := by
        filter_upwards
          [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hab) (by positivity : 0 < |v| + 1))]
          with η ⟨hη_pos, hη_lt⟩
        have hlt_b : x + η * v < b := by
          have h1 : η * v ≤ η * (|v| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self v]) hη_pos.le
          have h2 : η * (|v| + 1) < b - a :=
            (lt_div_iff₀ (by positivity : 0 < |v| + 1)).mp hη_lt
          linarith [hx_eq]
        rw [min_eq_right (max_le hab.le hlt_b.le), hx_eq]
        rcases le_total 0 v with hv | hv
        · rw [max_eq_right (le_add_of_nonneg_right (mul_nonneg hη_pos.le hv)),
            add_sub_cancel_left, max_eq_right hv, inv_mul_cancel_left₀ hη_pos.ne']
        · rw [max_eq_left (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hη_pos.le hv)),
            sub_self, mul_zero, max_eq_left hv]
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
    · simp only [not_le.mpr hax', ↓reduceIte]
      rcases le_or_gt b x with hbx | hxb'
      · have hx_eq : x = b := le_antisymm hxb hbx
        simp only [hbx, ↓reduceIte]
        have h_ev : ∀ᶠ η : ℝ in 𝓝[>] 0, η⁻¹ * (min b (max a (x + η * v)) - x) = min 0 v := by
          filter_upwards
            [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hab) (by positivity : 0 < |v| + 1))]
            with η ⟨hη_pos, hη_lt⟩
          have ha_lt : a < x + η * v := by
            have h1 : -(η * (|v| + 1)) ≤ η * v := by
              have := mul_le_mul_of_nonneg_left (neg_abs_le v) hη_pos.le; linarith
            have h2 : η * (|v| + 1) < b - a :=
              (lt_div_iff₀ (by positivity : 0 < |v| + 1)).mp hη_lt
            linarith [hx_eq]
          rw [max_eq_right ha_lt.le, hx_eq]
          rcases le_total 0 v with hv | hv
          · rw [min_eq_left hv, min_eq_left (by linarith [mul_nonneg hη_pos.le hv]),
              sub_self, mul_zero]
          · rw [min_eq_right hv,
              min_eq_right (by linarith [mul_nonpos_of_nonneg_of_nonpos hη_pos.le hv]),
              add_sub_cancel_left, inv_mul_cancel_left₀ hη_pos.ne']
        exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
      · simp only [not_le.mpr hxb', ↓reduceIte]
        have h_ev : ∀ᶠ η : ℝ in 𝓝[>] 0, η⁻¹ * (min b (max a (x + η * v)) - x) = v := by
          filter_upwards [Ioo_mem_nhdsGT
            (div_pos (lt_min (sub_pos.mpr hax') (sub_pos.mpr hxb'))
              (by positivity : 0 < |v| + 1))]
            with η ⟨hη_pos, hη_lt⟩
          have hbound : η * (|v| + 1) < min (x - a) (b - x) :=
            (lt_div_iff₀ (by positivity : 0 < |v| + 1)).mp hη_lt
          have hlo : a ≤ x + η * v := by
            have h1 : -(η * |v|) ≤ η * v := by
              rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le v) hη_pos.le
            linarith [min_le_left (x - a) (b - x)]
          have hhi : x + η * v ≤ b := by
            have h1 := mul_le_mul_of_nonneg_left (le_abs_self v) hη_pos.le
            linarith [min_le_right (x - a) (b - x)]
          rw [max_eq_right hlo, min_eq_right hhi, add_sub_cancel_left]
          exact inv_mul_cancel_left₀ hη_pos.ne' v
        exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)

/-- Zarantonello directional derivative limit for `boxProj`:
`η⁻¹ • (boxProj a b (x + η • v) - x) → boxTangentProj a b x v` as `η → 0⁺` for
`x ∈ boxSet a b`. -/
theorem tendsto_boxProj_sub_div_nhdsGT_zero {d : ℕ} {a b : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxSet a b) (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun η : ℝ ↦ η⁻¹ • (boxProj a b (x + η • v) - x))
      (𝓝[>] 0) (𝓝 (boxTangentProj a b x v)) := by
  have hab : ∀ i, a i ≤ b i := fun i ↦
    (mem_boxSet_iff.mp hx i).1.trans (mem_boxSet_iff.mp hx i).2
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  choose δ hδ_pos hδ_bd using fun i : Fin d ↦ Metric.tendsto_nhdsWithin_nhds.mp
    (by
      simpa only [boxTangentProj_apply] using
        tendsto_clamp_sub_div_nhdsGT_zero (v := v i) (mem_boxSet_iff.mp hx i))
    (ε / √(d + 1)) (by positivity)
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨1, zero_lt_one, fun η _ _ ↦ ?_⟩
    rw [Subsingleton.elim (η⁻¹ • (boxProj a b (x + η • v) - x)) (boxTangentProj a b x v),
      dist_self]
    exact hε
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    refine ⟨Finset.univ.inf' Finset.univ_nonempty δ,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i, fun η hη0 hη_lt ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin d, ((η⁻¹ • (boxProj a b (x + η • v) - x) - boxTangentProj a b x v) i) ^ 2
        ≤ ∑ _i : Fin d, (ε / √(d + 1)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : |(η⁻¹ • (boxProj a b (x + η • v) - x) - boxTangentProj a b x v) i| <
              ε / √(d + 1) := by
            have hbound := hδ_bd i hη0
              (lt_of_lt_of_le hη_lt (Finset.inf'_le δ (Finset.mem_univ i)))
            simpa only [Real.dist_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              PiLp.add_apply, boxProj_apply_of_le (hab i), boxTangentProj_apply] using hbound
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi.le 2
      _ = ((d : ℝ) / (d + 1)) * ε ^ 2 := by
          simp [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d + 1)]; ring
      _ < 1 * ε ^ 2 := mul_lt_mul_of_pos_right
          ((div_lt_one (by positivity)).mpr (by linarith)) (sq_pos_of_pos hε)
      _ = ε ^ 2 := one_mul _

/-- Identification of `boxTangentProj a b x v` with
`PaperLib.Optimization.vectorFieldProj (boxSet a b) x v` for `x ∈ boxSet a b`. -/
theorem boxTangentProj_eq_vectorFieldProj {d : ℕ} {a b : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxSet a b) (v : EuclideanSpace ℝ (Fin d)) :
    boxTangentProj a b x v = PaperLib.Optimization.vectorFieldProj (boxSet a b) x v := by
  have hab : ∀ i, a i ≤ b i := fun i ↦
    (mem_boxSet_iff.mp hx i).1.trans (mem_boxSet_iff.mp hx i).2
  have h1 := tendsto_boxProj_sub_div_nhdsGT_zero hx v
  rw [show (fun η : ℝ ↦ η⁻¹ • (boxProj a b (x + η • v) - x)) = fun η : ℝ ↦
      η⁻¹ • (GameTheory.hilbertProjection (boxSet a b) ⟨x, hx⟩
        (isClosed_boxSet a b).isComplete (convex_boxSet a b) (x + η • v) - x) from
    funext fun η ↦ by rw [boxProj_eq_hilbertProjection hab]] at h1
  exact tendsto_nhds_unique h1
    (PaperLib.Optimization.tendsto_vectorFieldProj_nhdsGT_zero
      (isClosed_boxSet a b) (convex_boxSet a b) hx v)

/-- Contractivity of `boxTangentProj`: `‖boxTangentProj a b x v‖ ≤ ‖v‖`. -/
theorem norm_boxTangentProj_le {d : ℕ} (a b : Fin d → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    ‖boxTangentProj a b x v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : |boxTangentProj a b x v i| ≤ |v i| := by
    dsimp only [boxTangentProj_apply]
    split_ifs <;> [rcases le_total 0 (v i) with hv | hv <;> simp [hv];
      rcases le_total 0 (v i) with hv | hv <;> simp [hv]; exact le_rfl; simp]
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcoord 2

/-- Gradient-descent inner product identity along `boxTangentProj`: for `x ∈ boxSet a b`,
`⟪g, boxTangentProj a b x (-g)⟫_ℝ = -‖boxTangentProj a b x (-g)‖ ^ 2`. -/
theorem inner_boxTangentProj_neg_eq_neg_norm_sq {d : ℕ} {a b : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxSet a b) (g : EuclideanSpace ℝ (Fin d)) :
    ⟪g, boxTangentProj a b x (-g)⟫_ℝ = -‖boxTangentProj a b x (-g)‖ ^ 2 := by
  have horth :=
    PaperLib.Optimization.inner_vectorFieldProj_sub_eq_zero (convex_boxSet a b) hx (-g)
  rw [← boxTangentProj_eq_vectorFieldProj hx (-g), inner_sub_left, inner_neg_left,
    real_inner_self_eq_norm_sq] at horth
  linarith

/-- Variational inequality for `boxTangentProj`: for `x, y ∈ boxSet a b`,
`⟪v - boxTangentProj a b x v, y - x⟫_ℝ ≤ 0`. -/
theorem inner_sub_boxTangentProj_le_zero {d : ℕ} {a b : Fin d → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxSet a b) (hy : y ∈ boxSet a b)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v - boxTangentProj a b x v, y - x⟫_ℝ ≤ 0 := by
  rw [boxTangentProj_eq_vectorFieldProj hx]
  exact PaperLib.Optimization.inner_sub_vectorFieldProj_le_zero (convex_boxSet a b) hx hy v

/-- Equilibrium characterization for `boxTangentProj`: for `x ∈ boxSet a b`,
`boxTangentProj a b x v = 0 ↔ ∀ y ∈ boxSet a b, ⟪v, y - x⟫_ℝ ≤ 0`. -/
theorem boxTangentProj_eq_zero_iff {d : ℕ} {a b : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxSet a b) (v : EuclideanSpace ℝ (Fin d)) :
    boxTangentProj a b x v = 0 ↔ ∀ y ∈ boxSet a b, ⟪v, y - x⟫_ℝ ≤ 0 := by
  rw [boxTangentProj_eq_vectorFieldProj hx]
  exact PaperLib.Optimization.vectorFieldProj_eq_zero_iff_inner_le_zero (convex_boxSet a b) hx v

end BoxGeometry

/-! ### 2. Carathéodory Projected Box ODE Solutions and Continuous Dynamical Semigroup -/

section ProjectedBoxSolutions

/-- A curve `z : ℝ → EuclideanSpace ℝ (Fin d)` is a **Carathéodory projected box solution** for
`(a, b, h)` if `z t ∈ boxSet a b` for all `t ≥ 0`, `z` is continuous on `[0, ∞)`, and
`z t = z 0 + ∫ s in 0..t, boxTangentProj a b (z s) (h (z s))` for all `t ≥ 0`. -/
def IsProjectedBoxSol {d : ℕ} (a b : Fin d → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t ≥ 0, z t ∈ boxSet a b) ∧ ContinuousOn z (Set.Ici 0) ∧
    ∀ t ≥ 0, z t = z 0 + ∫ s in (0 : ℝ)..t, boxTangentProj a b (z s) (h (z s))

/-- Definitional equality for `ProbabilityTheory.IsProjectedBoxSol`. -/
lemma isProjectedBoxSol_def {d : ℕ} (a b : Fin d → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsProjectedBoxSol a b h z =
      ((∀ t ≥ 0, z t ∈ boxSet a b) ∧ ContinuousOn z (Set.Ici 0) ∧
        ∀ t ≥ 0, z t = z 0 + ∫ s in (0 : ℝ)..t, boxTangentProj a b (z s) (h (z s))) := rfl

/-- Characterization of `ProbabilityTheory.IsProjectedBoxSol`. -/
@[simp, grind =]
lemma isProjectedBoxSol_iff {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsProjectedBoxSol a b h z ↔
      (∀ t ≥ 0, z t ∈ boxSet a b) ∧ ContinuousOn z (Set.Ici 0) ∧
        ∀ t ≥ 0, z t = z 0 + ∫ s in (0 : ℝ)..t, boxTangentProj a b (z s) (h (z s)) := Iff.rfl

/-- Interval integrability of the Carathéodory tangent-cone drift
`s ↦ boxTangentProj a b (z s) (h (z s))` along any continuous trajectory remaining in
`boxSet a b`. -/
theorem intervalIntegrable_boxTangentProj {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContinuousOn h (boxSet a b))
    {z : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T)
    (hz_box : ∀ t ∈ Set.Icc 0 T, z t ∈ boxSet a b)
    (hz_cont : ContinuousOn z (Set.Icc 0 T)) :
    IntervalIntegrable (fun s ↦ boxTangentProj a b (z s) (h (z s))) volume 0 T := by classical
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have hz_meas : ∀ i : Fin d, AEMeasurable (fun s ↦ z s i) μ := fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn hz_cont).aemeasurable
      measurableSet_Icc
  have hhz_cont : ContinuousOn (fun s ↦ h (z s)) (Set.Icc 0 T) := hh.comp hz_cont hz_box
  have hhz_meas : ∀ i : Fin d, AEMeasurable (fun s ↦ h (z s) i) μ := fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn hhz_cont).aemeasurable
      measurableSet_Icc
  have hcoord_aesm : ∀ i : Fin d,
      AEStronglyMeasurable (fun s ↦ boxTangentProj a b (z s) (h (z s)) i) μ := fun i ↦ by
    let g_m : ℝ → ℝ := fun s ↦ if a i < b i then
      (if (hz_meas i).mk _ s ≤ a i then max 0 ((hhz_meas i).mk _ s)
      else if b i ≤ (hz_meas i).mk _ s then min 0 ((hhz_meas i).mk _ s)
      else (hhz_meas i).mk _ s) else 0
    have hg_meas : Measurable g_m := by
      by_cases hab : a i < b i
      · simp only [g_m, hab, ↓reduceIte]
        exact Measurable.ite (measurableSet_le (hz_meas i).measurable_mk measurable_const)
          (measurable_const.max (hhz_meas i).measurable_mk)
          (Measurable.ite (measurableSet_le measurable_const (hz_meas i).measurable_mk)
            (measurable_const.min (hhz_meas i).measurable_mk) (hhz_meas i).measurable_mk)
      · simp only [g_m, hab, ↓reduceIte]; exact measurable_const
    refine hg_meas.aestronglyMeasurable.congr ?_
    filter_upwards [(hz_meas i).ae_eq_mk, (hhz_meas i).ae_eq_mk] with s hzs hhs
    have hzs' : z s i = (hz_meas i).mk _ s := hzs
    have hhs' : h (z s) i = (hhz_meas i).mk _ s := hhs
    dsimp only [g_m]; rw [boxTangentProj_apply, ← hzs', ← hhs']
  have hvec_aesm : AEStronglyMeasurable (fun s ↦ boxTangentProj a b (z s) (h (z s))) μ := by
    rw [show (fun s ↦ boxTangentProj a b (z s) (h (z s))) =
        fun s ↦ ∑ i : Fin d, (boxTangentProj a b (z s) (h (z s)) i) •
          EuclideanSpace.single i (1 : ℝ) from
      funext fun s ↦ by
        generalize boxTangentProj a b (z s) (h (z s)) = w
        ext j
        change (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) w) j =
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
            (∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ))) j
        rw [map_sum, Finset.sum_apply]
        simp [Pi.single_apply]]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hcoord_aesm i).smul_const _
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hhz_cont).isBounded.exists_norm_le
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  refine (integrableOn_const (C := max 0 M) (hs := measure_Icc_lt_top.ne)).mono' hvec_aesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (norm_boxTangentProj_le a b (z s) (h (z s))).trans
    ((hM _ ⟨s, hs, rfl⟩).trans (le_max_right 0 M))

/-- Any `PaperLib.Optimization.IsProjectedFlowSol (boxSet a b) h z` is a Carathéodory projected
box solution `IsProjectedBoxSol a b h z`. -/
theorem isProjectedBoxSol_of_isProjectedFlowSol {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : PaperLib.Optimization.IsProjectedFlowSol (boxSet a b) h z) :
    IsProjectedBoxSol a b h z := by
  refine ⟨hz.2.1, hz.continuousOn, fun t ht ↦ ?_⟩
  rw [hz.eq_add_integral ht]
  exact congr_arg (z 0 + ·) (intervalIntegral.integral_congr fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs
    exact (boxTangentProj_eq_vectorFieldProj (hz.2.1 s hs.1) (h (z s))).symm)

/-- Equivalence between `IsProjectedBoxSol a b h z` and
`PaperLib.Optimization.IsProjectedFlowSol (boxSet a b) h z` whenever `h` is continuous on
`boxSet a b`. -/
theorem isProjectedBoxSol_iff_isProjectedFlowSol {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContinuousOn h (boxSet a b))
    {z : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsProjectedBoxSol a b h z ↔ PaperLib.Optimization.IsProjectedFlowSol (boxSet a b) h z := by
  refine ⟨fun ⟨hz_box, hz_cont, hz_int⟩ ↦ ?_, isProjectedBoxSol_of_isProjectedFlowSol⟩
  have hv_int : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun s ↦ boxTangentProj a b (z s) (h (z s))) volume 0 T := fun T hT ↦
    intervalIntegrable_boxTangentProj hh hT (fun s hs ↦ hz_box s hs.1)
      (hz_cont.mono Set.Icc_subset_Ici_self)
  refine ⟨fun T hT ↦ ⟨_, hv_int T hT, fun t ht ↦ hz_int t ht.1⟩, hz_box, ?_⟩
  have hae_n : ∀ n : ℕ,
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) (n : ℝ))),
        HasDerivAt z (boxTangentProj a b (z t) (h (z t))) t := fun n ↦
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (Nat.cast_nonneg n) ((intervalIntegrable_iff_integrableOn_Icc_of_le
        (Nat.cast_nonneg n)).mp (hv_int (n : ℝ) (Nat.cast_nonneg n)))).mpr
      (fun t ht ↦ hz_int t ht.1) |>.2
  have hcover : Set.Ici (0 : ℝ) = ⋃ n : ℕ, Set.Icc (0 : ℝ) (n : ℝ) := by
    ext t; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Icc]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_ge t; ⟨n, ht, hn⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [hcover, ae_restrict_iff' (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc)]
  filter_upwards [ae_all_iff.mpr fun n ↦
    (ae_restrict_iff' measurableSet_Icc).mp (hae_n n)] with t ht hmem
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
  rw [← boxTangentProj_eq_vectorFieldProj (hz_box t hn.1)]
  exact ht n hn

private lemma hasDerivAt_half_norm_sub_sq {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] {z : ℝ → E'} {z' : E'} {t : ℝ} (v : E') (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖z s - v‖ ^ 2) ⟪z t - v, z'⟫_ℝ t := by
  have h1 : HasDerivAt (fun s ↦ ‖z s - v‖ ^ 2) (2 * ⟪z t - v, z'⟫_ℝ) t := by
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm z' (z t - v), two_mul] using
      (hz.sub_const v).inner ℝ (hz.sub_const v)
  simpa [mul_assoc] using h1.const_mul (1 / 2 : ℝ)

private lemma half_sub_clamp_sq_hasDerivAt {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (r - min b (max a r)) ^ 2)
      (s - min b (max a s)) s := by
  rcases lt_or_ge s a with hsa | has
  · have heq : (fun r : ℝ ↦ (1 / 2 : ℝ) * (r - min b (max a r)) ^ 2) =ᶠ[𝓝 s]
        fun r ↦ (1 / 2 : ℝ) * (r - a) ^ 2 := by
      filter_upwards [gt_mem_nhds hsa] with r (hra : r < a)
      rw [max_eq_left hra.le, min_eq_right hab]
    rw [max_eq_left hsa.le, min_eq_right hab]
    exact (((hasDerivAt_id' s).sub_const a |>.pow 2).const_mul (1 / 2 : ℝ) |>.congr_deriv
      (by ring)).congr_of_eventuallyEq heq
  · rcases lt_or_ge b s with hbs | hsb
    · have heq : (fun r : ℝ ↦ (1 / 2 : ℝ) * (r - min b (max a r)) ^ 2) =ᶠ[𝓝 s]
          fun r ↦ (1 / 2 : ℝ) * (r - b) ^ 2 := by
        filter_upwards [lt_mem_nhds hbs] with r (hbr : b < r)
        rw [max_eq_right (hab.trans hbr.le), min_eq_left hbr.le]
      rw [max_eq_right (hab.trans hbs.le), min_eq_left hbs.le]
      exact (((hasDerivAt_id' s).sub_const b |>.pow 2).const_mul (1 / 2 : ℝ) |>.congr_deriv
        (by ring)).congr_of_eventuallyEq heq
    · have hs_eq : min b (max a s) = s := by rw [max_eq_right has, min_eq_right hsb]
      rw [hs_eq, sub_self, hasDerivAt_iff_isLittleO_nhds_zero]
      have hdom : ∀ h : ℝ,
          ‖(1 / 2 : ℝ) * ((s + h) - min b (max a (s + h))) ^ 2 -
            (1 / 2 : ℝ) * (s - min b (max a s)) ^ 2 - h • (0 : ℝ)‖ ≤
            (1 / 2 : ℝ) * |h| ^ 2 := fun h ↦ by
        rw [hs_eq, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero, smul_zero, sub_zero,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_sq]
        have hbd : |(s + h) - min b (max a (s + h))| ≤ |h| := by
          rcases le_total (s + h) a with h1 | h1
          · rw [max_eq_left h1, min_eq_right hab, abs_of_nonpos (by linarith),
              abs_of_nonpos (by linarith)]; linarith
          · rcases le_total (s + h) b with h2 | h2
            · rw [max_eq_right h1, min_eq_right h2, sub_self, abs_zero]; exact abs_nonneg h
            · rw [max_eq_right h1, min_eq_left h2, abs_of_nonneg (by linarith),
                abs_of_nonneg (by linarith)]; linarith
        rw [← sq_abs ((s + h) - min b (max a (s + h)))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hbd 2) (by positivity)
      have h1 : (fun h : ℝ ↦ (1 / 2 : ℝ) * ((s + h) - min b (max a (s + h))) ^ 2 -
          (1 / 2 : ℝ) * (s - min b (max a s)) ^ 2 - h • (0 : ℝ)) =O[𝓝 0]
          fun h : ℝ ↦ (1 / 2 : ℝ) * |h| ^ 2 :=
        Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun h ↦ by
          simpa [Real.norm_eq_abs] using hdom h⟩
      have h2 : (fun h : ℝ ↦ (1 / 2 : ℝ) * |h| ^ 2) =o[𝓝 0] fun h : ℝ ↦ h := by
        simpa only [sq_abs] using
          (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)).const_mul_left (1 / 2 : ℝ)
      exact h1.trans_isLittleO h2

/-- **Exponential Lipschitz contraction and uniqueness** for `IsProjectedBoxSol`: if `h` is
`L`-Lipschitz on `boxSet a b`, then any two Carathéodory projected box solutions `z₁, z₂` satisfy
`‖z₁ t - z₂ t‖ ≤ ‖z₁ 0 - z₂ 0‖ * Real.exp ((L : ℝ) * t)` for all `t ≥ 0`. -/
theorem norm_sub_le_exp_of_isProjectedBoxSol {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hh_lip : LipschitzOnWith L h (boxSet a b))
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz₁ : IsProjectedBoxSol a b h z₁) (hz₂ : IsProjectedBoxSol a b h z₂)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖z₁ t - z₂ t‖ ≤ ‖z₁ 0 - z₂ 0‖ * Real.exp ((L : ℝ) * t) := by
  have hf1 := (isProjectedBoxSol_iff_isProjectedFlowSol hh_lip.continuousOn).mp hz₁
  have hf2 := (isProjectedBoxSol_iff_isProjectedFlowSol hh_lip.continuousOn).mp hz₂
  obtain ⟨Mz₁, hMz₁⟩ := hf1.lipschitzOnWith_Icc (convex_boxSet a b) hh_lip.continuousOn ht
  obtain ⟨Mz₂, hMz₂⟩ := hf2.lipschitzOnWith_Icc (convex_boxSet a b) hh_lip.continuousOn ht
  let φ : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * ‖z₁ r - z₂ r‖ ^ 2
  let e : ℝ → ℝ := fun r ↦ Real.exp (-2 * (L : ℝ) * r)
  let g : ℝ → ℝ := fun r ↦ e r * φ r
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn
    ((hz₁.2.1.mono Set.Icc_subset_Ici_self).sub
      (hz₂.2.1.mono Set.Icc_subset_Ici_self))).isBounded.exists_norm_le
  let Rnn : ℝ≥0 := ⟨max 0 R, le_max_left 0 R⟩
  have hR_le : ∀ r ∈ Set.Icc 0 t, ‖z₁ r - z₂ r‖ ≤ Rnn := fun r hr ↦
    (hR _ ⟨r, hr, rfl⟩).trans (le_max_right 0 R)
  have hφ_lip : LipschitzOnWith (Rnn * (Mz₁ + Mz₂)) φ (Set.Icc 0 t) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs r hr
    have h1 := lipschitzOnWith_iff_dist_le_mul.mp hMz₁ s hs r hr
    have h2 := lipschitzOnWith_iff_dist_le_mul.mp hMz₂ s hs r hr
    rw [dist_eq_norm] at h1 h2
    have habs : |‖z₁ s - z₂ s‖ - ‖z₁ r - z₂ r‖| ≤ (Mz₁ + Mz₂ : ℝ≥0) * dist s r := by
      have hsub_bd : ‖(z₁ s - z₂ s) - (z₁ r - z₂ r)‖ ≤ ‖z₁ s - z₁ r‖ + ‖z₂ s - z₂ r‖ := by
        rw [show (z₁ s - z₂ s) - (z₁ r - z₂ r) = (z₁ s - z₁ r) - (z₂ s - z₂ r) by abel]
        exact norm_sub_le _ _
      calc |‖z₁ s - z₂ s‖ - ‖z₁ r - z₂ r‖|
          ≤ ‖(z₁ s - z₂ s) - (z₁ r - z₂ r)‖ := abs_norm_sub_norm_le _ _
        _ ≤ (Mz₁ + Mz₂ : ℝ≥0) * dist s r := by simp only [NNReal.coe_add]; linarith
    rw [Real.dist_eq, show φ s - φ r = (1 / 2 : ℝ) * ((‖z₁ s - z₂ s‖ + ‖z₁ r - z₂ r‖) *
        (‖z₁ s - z₂ s‖ - ‖z₁ r - z₂ r‖)) by dsimp [φ]; ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc (1 / 2 : ℝ) * ((‖z₁ s - z₂ s‖ + ‖z₁ r - z₂ r‖) * |‖z₁ s - z₂ s‖ - ‖z₁ r - z₂ r‖|)
        ≤ (1 / 2 : ℝ) * ((2 * (Rnn : ℝ)) * ((Mz₁ + Mz₂ : ℝ≥0) * dist s r)) := by
          gcongr; linarith [hR_le s hs, hR_le r hr]
      _ = (Rnn * (Mz₁ + Mz₂) : ℝ≥0) * dist s r := by simp only [NNReal.coe_mul]; ring
  have he_deriv : ∀ r : ℝ, HasDerivAt e (-2 * (L : ℝ) * e r) r := fun r ↦
    ((by simpa using (hasDerivAt_id r).const_mul (-2 * (L : ℝ)) :
      HasDerivAt (fun u : ℝ ↦ -2 * (L : ℝ) * u) (-2 * (L : ℝ)) r)).exp.congr_deriv
      (by dsimp [e]; ring)
  have he_le : ∀ r ∈ Set.Icc 0 t, |e r| ≤ (1 : ℝ≥0) := fun r hr ↦ by
    rw [NNReal.coe_one, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [L.coe_nonneg, hr.1])
  have he_lip : LipschitzOnWith (2 * L * 1) e (Set.Icc 0 t) :=
    (convex_Icc 0 t).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun r _ ↦ (he_deriv r).hasDerivWithinAt) fun r hr ↦ by
        change ‖-2 * (L : ℝ) * e r‖ ≤ ↑(2 * L * 1)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two,
          abs_of_nonneg L.coe_nonneg]
        simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one] using
          mul_le_mul_of_nonneg_left (he_le r hr) (by positivity)
  let Bφnn : ℝ≥0 := ⟨(1 / 2 : ℝ) * (Rnn : ℝ) ^ 2, by positivity⟩
  have hg_ac : AbsolutelyContinuousOnInterval g 0 t := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval
      (K := (2 * L * 1) * Bφnn + 1 * (Rnn * (Mz₁ + Mz₂))) ?_
    rw [Set.uIcc_of_le ht, lipschitzOnWith_iff_dist_le_mul]; intro s hs r hr
    have h1 := lipschitzOnWith_iff_dist_le_mul.mp he_lip s hs r hr
    have h2 := lipschitzOnWith_iff_dist_le_mul.mp hφ_lip s hs r hr
    have hbφ : |φ r| ≤ Bφnn := by
      rw [abs_of_nonneg (by dsimp [φ]; positivity)]
      change (1 / 2 : ℝ) * ‖z₁ r - z₂ r‖ ^ 2 ≤ (1 / 2 : ℝ) * (Rnn : ℝ) ^ 2
      nlinarith [hR_le r hr, norm_nonneg (z₁ r - z₂ r)]
    have hbe := he_le s hs
    rw [Real.dist_eq] at h1 h2 ⊢
    calc |g s - g r| = |(e s - e r) * φ r + e s * (φ s - φ r)| := by dsimp [g]; ring_nf
      _ ≤ |e s - e r| * |φ r| + |e s| * |φ s - φ r| := by
          simpa only [abs_mul] using abs_add_le ((e s - e r) * φ r) (e s * (φ s - φ r))
      _ ≤ (↑(2 * L * 1) * dist s r) * Bφnn + ↑(1 : ℝ≥0) * (↑(Rnn * (Mz₁ + Mz₂)) * dist s r) := by
          gcongr
      _ = ↑((2 * L * 1) * Bφnn + 1 * (Rnn * (Mz₁ + Mz₂))) * dist s r := by
          simp only [NNReal.coe_add, NNReal.coe_mul]; ring
  have hae_nonpos : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)), deriv g r ≤ 0 := by
    refine ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0) ?_
    filter_upwards [hf1.2.2, hf2.2.2, ae_restrict_mem measurableSet_Ici] with r hr1 hr2 hr0
    let v₁ := PaperLib.Optimization.vectorFieldProj (boxSet a b) (z₁ r) (h (z₁ r))
    let v₂ := PaperLib.Optimization.vectorFieldProj (boxSet a b) (z₂ r) (h (z₂ r))
    have hφ_deriv : HasDerivAt φ ⟪z₁ r - z₂ r, v₁ - v₂⟫_ℝ r := by
      have hi := (hr1.sub hr2).inner ℝ (hr1.sub hr2)
      have hfn : (fun s ↦ ⟪(z₁ - z₂) s, (z₁ - z₂) s⟫_ℝ) = fun s ↦ ‖z₁ s - z₂ s‖ ^ 2 := by
        ext s; exact real_inner_self_eq_norm_sq (z₁ s - z₂ s)
      have hdr : ⟪(z₁ - z₂) r, v₁ - v₂⟫_ℝ + ⟪v₁ - v₂, (z₁ - z₂) r⟫_ℝ =
          2 * ⟪z₁ r - z₂ r, v₁ - v₂⟫_ℝ := by
        dsimp only [Pi.sub_apply]; rw [real_inner_comm (v₁ - v₂), two_mul]
      have h1 : HasDerivAt (fun s ↦ ‖z₁ s - z₂ s‖ ^ 2) (2 * ⟪z₁ r - z₂ r, v₁ - v₂⟫_ℝ) r :=
        hfn ▸ hdr ▸ hi
      convert h1.const_mul (1 / 2 : ℝ) using 1
      ring
    have hgd : HasDerivAt g (-2 * (L : ℝ) * e r * φ r + e r * ⟪z₁ r - z₂ r, v₁ - v₂⟫_ℝ) r :=
      (he_deriv r).mul hφ_deriv
    have hdg : deriv g r = -2 * (L : ℝ) * e r * φ r + e r * ⟪z₁ r - z₂ r, v₁ - v₂⟫_ℝ := hgd.deriv
    rw [hdg]
    have hvi1 := PaperLib.Optimization.inner_sub_vectorFieldProj_le_zero (convex_boxSet a b)
      (hz₁.1 r hr0) (hz₂.1 r hr0) (h (z₁ r))
    have hvi2 := PaperLib.Optimization.inner_sub_vectorFieldProj_le_zero (convex_boxSet a b)
      (hz₂.1 r hr0) (hz₁.1 r hr0) (h (z₂ r))
    have hmono_proj : ⟪z₁ r - z₂ r, v₁ - v₂⟫_ℝ ≤ ⟪z₁ r - z₂ r, h (z₁ r) - h (z₂ r)⟫_ℝ := by
      have hge0 : 0 ≤ ⟪z₁ r - z₂ r, (h (z₁ r) - v₁) - (h (z₂ r) - v₂)⟫_ℝ := by
        rw [inner_sub_right,
          show ⟪z₁ r - z₂ r, h (z₁ r) - v₁⟫_ℝ = -⟪h (z₁ r) - v₁, z₂ r - z₁ r⟫_ℝ by
            rw [real_inner_comm, ← inner_neg_right, neg_sub],
          real_inner_comm (h (z₂ r) - v₂) (z₁ r - z₂ r)]
        linarith
      rw [show (h (z₁ r) - v₁) - (h (z₂ r) - v₂) =
        (h (z₁ r) - h (z₂ r)) - (v₁ - v₂) by abel, inner_sub_right] at hge0
      linarith
    have hlip_in : ⟪z₁ r - z₂ r, h (z₁ r) - h (z₂ r)⟫_ℝ ≤ (L : ℝ) * ‖z₁ r - z₂ r‖ ^ 2 := by
      have hlip := lipschitzOnWith_iff_dist_le_mul.mp hh_lip (z₁ r) (hz₁.1 r hr0)
        (z₂ r) (hz₂.1 r hr0)
      rw [dist_eq_norm, dist_eq_norm] at hlip
      nlinarith [real_inner_le_norm (z₁ r - z₂ r) (h (z₁ r) - h (z₂ r)), norm_nonneg (z₁ r - z₂ r)]
    rw [show -2 * (L : ℝ) * e r * φ r + e r * ⟪z₁ r - z₂ r, v₁ - v₂⟫_ℝ =
        e r * (⟪z₁ r - z₂ r, v₁ - v₂⟫_ℝ - (L : ℝ) * ‖z₁ r - z₂ r‖ ^ 2) by dsimp [φ]; ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hint_nonpos : ∫ r in (0 : ℝ)..t, deriv g r ≤ 0 := by
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_mono_ae_restrict ht hg_ac.intervalIntegrable_deriv
        intervalIntegrable_const hae_nonpos
  have hmul := mul_le_mul_of_nonneg_right (by linarith [hg_ac.integral_deriv_eq_sub] : g t ≤ g 0)
    (mul_nonneg zero_le_two (Real.exp_pos (2 * (L : ℝ) * t)).le)
  have hlhs : g t * (2 * Real.exp (2 * (L : ℝ) * t)) = ‖z₁ t - z₂ t‖ ^ 2 := by
    dsimp only [g, e, φ]
    have hexp : Real.exp (-2 * (L : ℝ) * t) * Real.exp (2 * (L : ℝ) * t) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [sq_nonneg ‖z₁ t - z₂ t‖]
  have hrhs : g 0 * (2 * Real.exp (2 * (L : ℝ) * t)) =
      (‖z₁ 0 - z₂ 0‖ * Real.exp ((L : ℝ) * t)) ^ 2 := by
    dsimp only [g, e, φ]
    rw [mul_zero, Real.exp_zero, one_mul, mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * ((L : ℝ) * t) = 2 * (L : ℝ) * t by norm_num; ring]
    ring
  rw [hlhs, hrhs] at hmul
  exact le_of_sq_le_sq hmul (by positivity)

/-- **Global Carathéodory existence** for `IsProjectedBoxSol`: for every Lipschitz drift `h` on
`boxSet a b` and every initial state `x₀ ∈ boxSet a b`, there exists a global Carathéodory
projected box solution `z : ℝ → EuclideanSpace ℝ (Fin d)` with `z 0 = x₀`. -/
theorem exists_isProjectedBoxSol {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hh_lip : LipschitzOnWith L h (boxSet a b))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ boxSet a b) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin d), IsProjectedBoxSol a b h z ∧ z 0 = x₀ := by
  have hab : ∀ i, a i ≤ b i := fun i ↦
    (mem_boxSet_iff.mp hx₀ i).1.trans (mem_boxSet_iff.mp hx₀ i).2
  obtain ⟨M₀, hM₀⟩ :=
    ((isCompact_boxSet a b).image_of_continuousOn hh_lip.continuousOn).isBounded.exists_norm_le
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  have hM : ∀ y ∈ boxSet a b, ‖h y‖ ≤ M := fun y hy ↦
    (hM₀ _ ⟨y, hy, rfl⟩).trans (le_max_right 0 M₀)
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    boxProj (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
  have hq_mem : ∀ u, q u ∈ boxSet (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) :=
    boxProj_mem fun _ ↦ by norm_num
  have hq_norm : ∀ u, ‖q u‖ ≤ √(d : ℝ) := fun u ↦ by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg d)
    rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, (q u i) ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have hqi := mem_boxSet_iff.mp (hq_mem u) i; dsimp only at hqi
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hqi) 2
      _ = (d : ℝ) := by simp
  let v : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun n x ↦
    h (boxProj a b x) + ((n : ℝ) + 1) • q (boxProj a b x - x)
  have hv_lip : ∀ n : ℕ, LipschitzWith (L + ⟨(n : ℝ) + 1, by positivity⟩ * 2) (v n) := fun n ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : ‖h (boxProj a b x) - h (boxProj a b y)‖ ≤ (L : ℝ) * ‖x - y‖ := by
      have hlip := lipschitzOnWith_iff_dist_le_mul.mp hh_lip
        _ (boxProj_mem hab x) _ (boxProj_mem hab y)
      rw [dist_eq_norm, dist_eq_norm] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left (norm_boxProj_sub_le a b x y) L.coe_nonneg)
    have h2 : ‖q (boxProj a b x - x) - q (boxProj a b y - y)‖ ≤ 2 * ‖x - y‖ :=
      calc ‖q (boxProj a b x - x) - q (boxProj a b y - y)‖
          ≤ ‖(boxProj a b x - x) - (boxProj a b y - y)‖ := norm_boxProj_sub_le _ _ _ _
        _ = ‖(boxProj a b x - boxProj a b y) - (x - y)‖ := by congr 1; abel
        _ ≤ ‖boxProj a b x - boxProj a b y‖ + ‖x - y‖ := norm_sub_le _ _
        _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add (norm_boxProj_sub_le a b x y) le_rfl
        _ = 2 * ‖x - y‖ := by ring
    calc ‖v n x - v n y‖
        = ‖(h (boxProj a b x) - h (boxProj a b y)) +
            ((n : ℝ) + 1) • (q (boxProj a b x - x) - q (boxProj a b y - y))‖ := by
          dsimp only [v]; congr 1; simp only [smul_sub]; abel
      _ ≤ ‖h (boxProj a b x) - h (boxProj a b y)‖ +
            ((n : ℝ) + 1) * ‖q (boxProj a b x - x) - q (boxProj a b y - y)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]))
      _ ≤ (L : ℝ) * ‖x - y‖ + ((n : ℝ) + 1) * (2 * ‖x - y‖) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = ((L + ((n : ℝ≥0) + 1) * 2 : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
  have hv_loc : ∀ n : ℕ, ∀ x,
      ∃ r > 0, ∃ L' : ℝ≥0, LipschitzOnWith L' (v n) (Metric.ball x r) := fun n _ ↦
    ⟨1, zero_lt_one, _, (hv_lip n).lipschitzOnWith⟩
  have hv_bd : ∀ n x, ‖v n x‖ ≤ M + ((n : ℝ) + 1) * √(d : ℝ) := fun n x ↦
    (norm_add_le _ _).trans (add_le_add (hM _ (boxProj_mem hab x)) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hq_norm _) (by positivity)))
  obtain ⟨z_n, hz_n0, hz_nd⟩ : ∃ z_n : ℕ → ℝ → EuclideanSpace ℝ (Fin d),
      (∀ n, z_n n 0 = x₀) ∧ (∀ n r, HasDerivAt (z_n n) (v n (z_n n r)) r) :=
    ⟨fun n ↦ ODE.boundedLipschitzFlow (v n) (hv_loc n)
        ⟨M + ((n : ℝ) + 1) * √(d : ℝ), by positivity, hv_bd n⟩ x₀,
      fun n ↦ ODE.boundedLipschitzFlow_zero (v n) (hv_loc n) _ x₀,
      fun n r ↦ ODE.hasDerivAt_boundedLipschitzFlow (v n) (hv_loc n) _ x₀ r⟩
  let N₀ : ℕ := ⌈M⌉₊
  have hN₀ : ∀ n ≥ N₀, M ≤ (n : ℝ) := fun n hn ↦
    (Nat.le_ceil M).trans (Nat.cast_le.mpr hn)
  have h_slab : ∀ n ≥ N₀, ∀ r ≥ 0, ∀ i : Fin d,
      a i - M / ((n : ℝ) + 1) ≤ z_n n r i ∧ z_n n r i ≤ b i + M / ((n : ℝ) + 1) := by
    intro n hn r hr
    let δ : ℝ := M / ((n : ℝ) + 1)
    have hδ_nn : 0 ≤ δ := by positivity
    have hδ_le1 : δ ≤ 1 := div_le_one_of_le₀ (by linarith [hN₀ n hn]) (by positivity)
    let ψ : ℝ → ℝ := fun s ↦ ∑ i : Fin d,
      (1 / 2 : ℝ) * (z_n n s i - min (b i + δ) (max (a i - δ) (z_n n s i))) ^ 2
    let ψ' : ℝ → ℝ := fun s ↦ ∑ i : Fin d,
      (z_n n s i - min (b i + δ) (max (a i - δ) (z_n n s i))) * (v n (z_n n s) i)
    have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s ↦ by
      have hsum_fn : ψ = ∑ i : Fin d, fun u : ℝ ↦
          (1 / 2 : ℝ) * (z_n n u i - min (b i + δ) (max (a i - δ) (z_n n u i))) ^ 2 := by
        ext u; simp [ψ]
      have hterm : ∀ i : Fin d, HasDerivAt
          (fun u : ℝ ↦
            (1 / 2 : ℝ) * (z_n n u i - min (b i + δ) (max (a i - δ) (z_n n u i))) ^ 2)
          ((z_n n s i - min (b i + δ) (max (a i - δ) (z_n n s i))) *
            (v n (z_n n s) i)) s := fun i ↦ by
        have hz_i : HasDerivAt (fun u ↦ z_n n u i) (v n (z_n n s) i) s :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hz_nd n s)
        simpa only [Function.comp_def] using
          (half_sub_clamp_sq_hasDerivAt (a := a i - δ) (b := b i + δ)
            (by linarith [hab i]) (z_n n s i)).comp s hz_i
      rw [hsum_fn]
      exact HasDerivAt.sum fun i _ ↦ hterm i
    have hψ_nonpos : ∀ s : ℝ, ψ' s ≤ 0 := fun s ↦ Finset.sum_nonpos fun i _ ↦ by
      have hi_bd : |h (boxProj a b (z_n n s)) i| ≤ M := by
        have hpi := PiLp.norm_apply_le (h (boxProj a b (z_n n s))) i
        rw [Real.norm_eq_abs] at hpi
        exact hpi.trans (hM _ (boxProj_mem hab _))
      have hM_lo : -M ≤ h (boxProj a b (z_n n s)) i := (abs_le.mp hi_bd).1
      have hM_hi : h (boxProj a b (z_n n s)) i ≤ M := (abs_le.mp hi_bd).2
      have hq_le_one : (-1 : ℝ) ≤ 1 := by norm_num
      rcases lt_or_ge (z_n n s i) (a i - δ) with hlt | hge
      · have hclamp : min (b i + δ) (max (a i - δ) (z_n n s i)) = a i - δ := by
          rw [max_eq_left hlt.le, min_eq_right (by linarith [hab i])]
        have hproj_a : boxProj a b (z_n n s) i = a i := by
          rw [boxProj_apply_of_le (hab i), max_eq_left (by linarith), min_eq_right (hab i)]
        have hq_ge : δ ≤ q (boxProj a b (z_n n s) - z_n n s) i := by
          dsimp only [q]; rw [boxProj_apply_of_le hq_le_one, PiLp.sub_apply, hproj_a]
          rw [max_eq_right (by linarith)]
          exact le_min hδ_le1 (by linarith)
        have hv_ge : 0 ≤ v n (z_n n s) i := by
          dsimp only [v]; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hnM : M ≤ ((n : ℝ) + 1) * q (boxProj a b (z_n n s) - z_n n s) i := by
            have := mul_le_mul_of_nonneg_left hq_ge (by positivity : 0 ≤ (n : ℝ) + 1)
            rwa [show ((n : ℝ) + 1) * δ = M by
              dsimp [δ]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]] at this
          linarith
        rw [hclamp]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hv_ge
      · rcases lt_or_ge (b i + δ) (z_n n s i) with hgt | hle
        · have hclamp : min (b i + δ) (max (a i - δ) (z_n n s i)) = b i + δ := by
            rw [max_eq_right (by linarith [hab i]), min_eq_left hgt.le]
          have hproj_b : boxProj a b (z_n n s) i = b i := by
            rw [boxProj_apply_of_le (hab i), max_eq_right (by linarith [hab i]),
              min_eq_left (by linarith)]
          have hq_le : q (boxProj a b (z_n n s) - z_n n s) i ≤ -δ := by
            dsimp only [q]; rw [boxProj_apply_of_le hq_le_one, PiLp.sub_apply, hproj_b]
            rw [min_eq_right (max_le (by linarith) (by linarith))]
            exact max_le (by linarith) (by linarith)
          have hv_le : v n (z_n n s) i ≤ 0 := by
            dsimp only [v]; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hnM : ((n : ℝ) + 1) * q (boxProj a b (z_n n s) - z_n n s) i ≤ -M := by
              have := mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ (n : ℝ) + 1)
              rwa [show ((n : ℝ) + 1) * (-δ) = -M by
                dsimp [δ]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]] at this
            linarith
          rw [hclamp]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hv_le
        · rw [max_eq_right hge, min_eq_right hle, sub_self, zero_mul]
    have hψ_le0 : ψ r ≤ 0 := by
      have hψ_anti : AntitoneOn ψ (Set.Ici 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
          (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hψ_deriv s).hasDerivWithinAt) (fun s _ ↦ hψ_nonpos s)
      have hmv := hψ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
      have hψ0 : ψ 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
        rw [hz_n0 n, max_eq_right (by linarith [(mem_boxSet_iff.mp hx₀ i).1]),
          min_eq_right (by linarith [(mem_boxSet_iff.mp hx₀ i).2]), sub_self]; norm_num
      linarith
    have hterm0 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        (1 / 2 : ℝ) * (z_n n r i - min (b i + δ) (max (a i - δ) (z_n n r i))) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).mp
        (le_antisymm hψ_le0 (Finset.sum_nonneg fun i _ ↦ by positivity))
    intro i
    have hsq0 : (z_n n r i - min (b i + δ) (max (a i - δ) (z_n n r i))) ^ 2 = 0 := by
      linarith [hterm0 i (Finset.mem_univ i)]
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)]
    exact ⟨le_min (by linarith [hab i]) (le_max_left _ _), min_le_left _ _⟩
  have hq_exact : ∀ n ≥ N₀, ∀ s ≥ 0,
      q (boxProj a b (z_n n s) - z_n n s) = boxProj a b (z_n n s) - z_n n s :=
    fun n hn s hs0 ↦ boxProj_eq_self (mem_boxSet_iff.mpr fun i ↦ by
      obtain ⟨hlo, hhi⟩ := h_slab n hn s hs0 i
      have hδ_le1 : M / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [hN₀ n hn]) (by positivity)
      rw [PiLp.sub_apply, boxProj_apply_of_le (hab i)]
      rcases le_total (z_n n s i) (a i) with h1 | h1
      · rw [max_eq_left h1, min_eq_right (hab i)]; constructor <;> linarith
      · rcases le_total (z_n n s i) (b i) with h2 | h2
        · rw [max_eq_right h1, min_eq_right h2, sub_self]; constructor <;> linarith
        · rw [max_eq_right h1, min_eq_left h2]; constructor <;> linarith)
  let M_tot : ℝ := M + √(d : ℝ) * M
  have hM_tot_nn : 0 ≤ M_tot := by positivity
  have hzw_le : ∀ n ≥ N₀, ∀ r ≥ 0, ‖z_n n r - boxProj a b (z_n n r)‖ ≤
      √(d : ℝ) * (M / ((n : ℝ) + 1)) := fun n hn r hr ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, (z_n n r i - boxProj a b (z_n n r) i) ^ 2
        ≤ ∑ _i : Fin d, (M / ((n : ℝ) + 1)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          obtain ⟨hlo, hhi⟩ := h_slab n hn r hr i
          have hcoord : |z_n n r i - boxProj a b (z_n n r) i| ≤ M / ((n : ℝ) + 1) := by
            rw [boxProj_apply_of_le (hab i)]
            rcases le_total (z_n n r i) (a i) with h1 | h1
            · rw [max_eq_left h1, min_eq_right (hab i), abs_of_nonpos (by linarith)]; linarith
            · rcases le_total (z_n n r i) (b i) with h2 | h2
              · rw [max_eq_right h1, min_eq_right h2, sub_self, abs_zero]; positivity
              · rw [max_eq_right h1, min_eq_left h2, abs_of_nonneg (by linarith)]; linarith
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcoord 2
      _ = (d : ℝ) * (M / ((n : ℝ) + 1)) ^ 2 := by simp
  have hz_lip : ∀ n ≥ N₀, ∀ r₁ ≥ 0, ∀ r₂ ≥ 0, ‖z_n n r₂ - z_n n r₁‖ ≤ M_tot * |r₂ - r₁| :=
    fun n hn r₁ hr₁ r₂ hr₂ ↦ by
      have hderiv_bd : ∀ s ∈ Set.Icc (min r₁ r₂) (max r₁ r₂), ‖v n (z_n n s)‖ ≤ M_tot :=
        fun s hs ↦ by
          have hs0 : 0 ≤ s := (le_min hr₁ hr₂).trans hs.1
          dsimp only [v]; rw [hq_exact n hn s hs0]
          have h2 := hzw_le n hn s hs0; rw [norm_sub_rev] at h2
          calc ‖h (boxProj a b (z_n n s)) + ((n : ℝ) + 1) • (boxProj a b (z_n n s) - z_n n s)‖
              ≤ ‖h (boxProj a b (z_n n s))‖ +
                  ‖((n : ℝ) + 1) • (boxProj a b (z_n n s) - z_n n s)‖ := norm_add_le _ _
            _ ≤ M + ((n : ℝ) + 1) * (√(d : ℝ) * (M / ((n : ℝ) + 1))) := by
                rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                exact add_le_add (hM _ (boxProj_mem hab _))
                  (mul_le_mul_of_nonneg_left h2 (by positivity))
            _ = M_tot := by dsimp [M_tot]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hz_nd n s).hasDerivWithinAt) hderiv_bd
        (convex_Icc (min r₁ r₂) (max r₁ r₂))
        ⟨min_le_left r₁ r₂, le_max_left r₁ r₂⟩ ⟨min_le_right r₁ r₂, le_max_right r₁ r₂⟩
      simpa [Real.norm_eq_abs] using hmv
  have hK_comp : IsCompact (boxSet a b) := isCompact_boxSet a b
  have : CompactSpace (boxSet a b) := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨L_lim, φ, hφ, hφ_lim⟩ := CompactSpace.tendsto_subseq
    (fun k : ℕ ↦ fun q_rat : ℚ ↦
      (⟨boxProj a b (z_n (N₀ + k) (max (q_rat : ℝ) 0)), boxProj_mem hab _⟩ : boxSet a b))
  have hzw_tend : Tendsto (fun k : ℕ ↦ √(d : ℝ) * (M / ((N₀ + k : ℕ) + 1))) atTop (𝓝 0) := by
    have hden : Tendsto (fun k : ℕ ↦ ((N₀ + k : ℕ) : ℝ) + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil B + 1, fun k hk ↦ by
        have hk1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
        have hk2 : ((Nat.ceil B + 1 : ℕ) : ℝ) ≤ ((N₀ + k : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at hk2 ⊢; linarith⟩
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := √(d : ℝ))).mul
      ((tendsto_const_nhds (x := M)).mul (tendsto_inv_atTop_zero.comp hden))
  have hconv : ∀ r ≥ 0, ∃ y ∈ boxSet a b,
      Tendsto (fun k ↦ z_n (N₀ + φ k) r) atTop (𝓝 y) := fun r hr ↦ by
    have hseq_cauchy : CauchySeq (fun k ↦ z_n (N₀ + φ k) r) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨q_rat, hrq, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right r
        (by positivity : 0 < ε / (5 * (M_tot + 1))))
      have hq_nonneg : 0 ≤ (q_rat : ℝ) := hr.trans hrq.le
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hzw_tend (ε / 5) (by positivity)
      have hq_cauchy : CauchySeq (fun k ↦ boxProj a b (z_n (N₀ + φ k) (q_rat : ℝ))) := by
        have ht : Tendsto (fun k ↦ boxProj a b (z_n (N₀ + φ k) (q_rat : ℝ)))
            atTop (𝓝 (L_lim q_rat : EuclideanSpace ℝ (Fin d))) := by
          simpa only [Function.comp_def, max_eq_left hq_nonneg] using
            continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) q_rat)
        exact ht.cauchySeq
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hq_cauchy (ε / 5) (by positivity)
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have h_time : ∀ k, dist (z_n (N₀ + φ k) r) (z_n (N₀ + φ k) (q_rat : ℝ)) < ε / 5 :=
        fun k ↦ by
          rw [dist_comm, dist_eq_norm]
          calc ‖z_n (N₀ + φ k) (q_rat : ℝ) - z_n (N₀ + φ k) r‖
              ≤ M_tot * |(q_rat : ℝ) - r| :=
                hz_lip (N₀ + φ k) (Nat.le_add_right _ _) r hr (q_rat : ℝ) hq_nonneg
            _ ≤ M_tot * (ε / (5 * (M_tot + 1))) := by
                rw [abs_of_pos (sub_pos.mpr hrq)]
                exact mul_le_mul_of_nonneg_left (by linarith) hM_tot_nn
            _ < ε / 5 := by
                calc M_tot * (ε / (5 * (M_tot + 1)))
                    < (M_tot + 1) * (ε / (5 * (M_tot + 1))) :=
                      mul_lt_mul_of_pos_right (by linarith) (by positivity)
                  _ = ε / 5 := by field_simp [(by positivity : 0 < M_tot + 1).ne']
      have h_proj : ∀ k ≥ N₁,
          dist (z_n (N₀ + φ k) (q_rat : ℝ)) (boxProj a b (z_n (N₀ + φ k) (q_rat : ℝ))) < ε / 5 :=
        fun k hk ↦ by
          rw [dist_eq_norm]
          have hbd := hzw_le (N₀ + φ k) (Nat.le_add_right _ _) (q_rat : ℝ) hq_nonneg
          have h1 := hN₁ (φ k) (hk.trans (hφ.id_le k))
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
          exact hbd.trans_lt h1
      have h_q : dist (boxProj a b (z_n (N₀ + φ m) (q_rat : ℝ)))
          (boxProj a b (z_n (N₀ + φ n) (q_rat : ℝ))) < ε / 5 :=
        hN₂ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
      have hm1 := (le_max_left _ _).trans hm
      have hn1 := (le_max_left _ _).trans hn
      have htri1 := dist_triangle (z_n (N₀ + φ m) r) (z_n (N₀ + φ m) (q_rat : ℝ)) (z_n (N₀ + φ n) r)
      have htri2 := dist_triangle4 (z_n (N₀ + φ m) (q_rat : ℝ))
        (boxProj a b (z_n (N₀ + φ m) (q_rat : ℝ))) (boxProj a b (z_n (N₀ + φ n) (q_rat : ℝ)))
        (z_n (N₀ + φ n) (q_rat : ℝ))
      have htri3 := dist_triangle (z_n (N₀ + φ m) (q_rat : ℝ)) (z_n (N₀ + φ n) (q_rat : ℝ))
        (z_n (N₀ + φ n) r)
      have hp_m := h_proj m hm1
      have hp_n := dist_comm (boxProj a b (z_n (N₀ + φ n) (q_rat : ℝ)))
        (z_n (N₀ + φ n) (q_rat : ℝ)) ▸ h_proj n hn1
      have ht_m := h_time m
      have ht_n := dist_comm (z_n (N₀ + φ n) (q_rat : ℝ)) (z_n (N₀ + φ n) r) ▸ h_time n
      linarith
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
    have hy_box : y ∈ boxSet a b := by
      have hw_lim : Tendsto (fun k ↦ boxProj a b (z_n (N₀ + φ k) r)) atTop (𝓝 y) := by
        have h0 : Tendsto (fun k ↦ z_n (N₀ + φ k) r - boxProj a b (z_n (N₀ + φ k) r))
            atTop (𝓝 0) :=
          squeeze_zero_norm (fun k ↦ hzw_le _ (Nat.le_add_right _ _) r hr)
            (hzw_tend.comp hφ.tendsto_atTop)
        simpa using hy.sub h0
      exact hK_comp.isClosed.mem_of_tendsto hw_lim
        (Filter.Eventually.of_forall fun k ↦ boxProj_mem hab _)
    exact ⟨y, hy_box, hy⟩
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ limUnder atTop (fun k ↦ z_n (N₀ + φ k) r)
  have hz_lim : ∀ r ≥ 0, Tendsto (fun k ↦ z_n (N₀ + φ k) r) atTop (𝓝 (z r)) := fun r hr ↦ by
    obtain ⟨_, _, hy⟩ := hconv r hr; simpa only [z, hy.limUnder_eq] using hy
  have hz_box : ∀ r ≥ 0, z r ∈ boxSet a b := fun r hr ↦ by
    obtain ⟨y, hy_box, hy⟩ := hconv r hr
    have hzy : z r = y := hy.limUnder_eq
    exact hzy ▸ hy_box
  have hz0 : z 0 = x₀ := tendsto_nhds_unique (hz_lim 0 le_rfl)
    (tendsto_const_nhds.congr fun k ↦ (hz_n0 _).symm)
  have hz_lip_lim : ∀ r₁ ≥ 0, ∀ r₂ ≥ 0, ‖z r₂ - z r₁‖ ≤ M_tot * |r₂ - r₁| :=
    fun r₁ hr₁ r₂ hr₂ ↦ le_of_tendsto_of_tendsto'
      ((hz_lim r₂ hr₂).sub (hz_lim r₁ hr₁)).norm tendsto_const_nhds
      fun k ↦ hz_lip (N₀ + φ k) (Nat.le_add_right _ _) r₁ hr₁ r₂ hr₂
  have hz_cont : ContinuousOn z (Set.Ici 0) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨M_tot, hM_tot_nn⟩) fun s hs r hr ↦ by
      rw [dist_eq_norm, Real.dist_eq]; exact hz_lip_lim r hr s hs).continuousOn
  have hevi : ∀ w ∈ boxSet a b, ∀ a₁ b₁ : ℝ, 0 ≤ a₁ → a₁ ≤ b₁ →
      (1 / 2 : ℝ) * ‖z b₁ - w‖ ^ 2 - (1 / 2 : ℝ) * ‖z a₁ - w‖ ^ 2 ≤
        ∫ s in a₁..b₁, ⟪z s - w, h (z s)⟫_ℝ := by
    intro w hw a₁ b₁ ha₁ hab₁
    have hzn_cont : ∀ m, Continuous (z_n m) := fun m ↦
      continuous_iff_continuousAt.mpr fun s ↦ (hz_nd m s).continuousAt
    have hv_cont : ∀ m, Continuous (v m) := fun m ↦ (hv_lip m).continuous
    have hk_evi : ∀ k : ℕ,
        (1 / 2 : ℝ) * ‖z_n (N₀ + φ k) b₁ - w‖ ^ 2 - (1 / 2 : ℝ) * ‖z_n (N₀ + φ k) a₁ - w‖ ^ 2 ≤
          ∫ s in a₁..b₁, ⟪z_n (N₀ + φ k) s - w, h (boxProj a b (z_n (N₀ + φ k) s))⟫_ℝ := by
      intro k
      let n := N₀ + φ k
      have hn : N₀ ≤ n := Nat.le_add_right _ _
      have h_int_v : IntervalIntegrable (fun s ↦ ⟪z_n n s - w, v n (z_n n s)⟫_ℝ) volume a₁ b₁ :=
        (((hzn_cont n).sub continuous_const).inner
          ((hv_cont n).comp (hzn_cont n))).intervalIntegrable a₁ b₁
      have h_int_h : IntervalIntegrable
          (fun s ↦ ⟪z_n n s - w, h (boxProj a b (z_n n s))⟫_ℝ) volume a₁ b₁ :=
        (((hzn_cont n).sub continuous_const).inner
          (hh_lip.continuousOn.comp_continuous ((lipschitzWith_one_boxProj a b).continuous.comp
            (hzn_cont n)) fun _ ↦ boxProj_mem hab _)).intervalIntegrable a₁ b₁
      have hint_sub : ∫ s in a₁..b₁, ⟪z_n n s - w, v n (z_n n s)⟫_ℝ =
          (1 / 2 : ℝ) * ‖z_n n b₁ - w‖ ^ 2 - (1 / 2 : ℝ) * ‖z_n n a₁ - w‖ ^ 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s ↦ (1 / 2 : ℝ) * ‖z_n n s - w‖ ^ 2)
          (fun s _ ↦ hasDerivAt_half_norm_sub_sq w (hz_nd n s)) h_int_v
      rw [← hint_sub]
      refine intervalIntegral.integral_mono_on hab₁ h_int_v h_int_h fun s hs ↦ ?_
      have hs0 : 0 ≤ s := ha₁.trans hs.1
      dsimp only [v]; rw [hq_exact n hn s hs0, inner_add_right, inner_smul_right]
      have hpen : ⟪z_n n s - w, boxProj a b (z_n n s) - z_n n s⟫_ℝ ≤ 0 := by
        have hdecomp : ⟪z_n n s - w, boxProj a b (z_n n s) - z_n n s⟫_ℝ =
            -‖z_n n s - boxProj a b (z_n n s)‖ ^ 2 +
            ⟪w - boxProj a b (z_n n s), z_n n s - boxProj a b (z_n n s)⟫_ℝ := by
          rw [show boxProj a b (z_n n s) - z_n n s = -(z_n n s - boxProj a b (z_n n s)) by abel,
            show z_n n s - w =
              (z_n n s - boxProj a b (z_n n s)) - (w - boxProj a b (z_n n s)) by abel,
            inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq,
            real_inner_comm (z_n n s - boxProj a b (z_n n s)) (w - boxProj a b (z_n n s))]
          ring
        have hvi : ⟪w - boxProj a b (z_n n s), z_n n s - boxProj a b (z_n n s)⟫_ℝ ≤ 0 := by
          rw [real_inner_comm]; exact inner_sub_boxProj_le_zero a b (z_n n s) hw
        linarith [sq_nonneg ‖z_n n s - boxProj a b (z_n n s)‖]
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (n : ℝ) + 1) hpen]
    have hlhs : Tendsto (fun k : ℕ ↦
        (1 / 2 : ℝ) * ‖z_n (N₀ + φ k) b₁ - w‖ ^ 2 - (1 / 2 : ℝ) * ‖z_n (N₀ + φ k) a₁ - w‖ ^ 2)
        atTop (𝓝 ((1 / 2 : ℝ) * ‖z b₁ - w‖ ^ 2 - (1 / 2 : ℝ) * ‖z a₁ - w‖ ^ 2)) :=
      (tendsto_const_nhds.mul
          (((hz_lim b₁ (ha₁.trans hab₁)).sub tendsto_const_nhds).norm.pow 2)).sub
        (tendsto_const_nhds.mul (((hz_lim a₁ ha₁).sub tendsto_const_nhds).norm.pow 2))
    have h_meas_k : ∀ k : ℕ, AEStronglyMeasurable
        (fun s ↦ ⟪z_n (N₀ + φ k) s - w, h (boxProj a b (z_n (N₀ + φ k) s))⟫_ℝ)
        (volume.restrict (Set.uIoc a₁ b₁)) := fun k ↦
      (((hzn_cont (N₀ + φ k)).sub continuous_const).inner
        (hh_lip.continuousOn.comp_continuous ((lipschitzWith_one_boxProj a b).continuous.comp
          (hzn_cont (N₀ + φ k))) fun _ ↦ boxProj_mem hab _)).aestronglyMeasurable
    have h_bound_k : ∀ k : ℕ, ∀ᵐ s ∂volume.restrict (Set.uIoc a₁ b₁),
        ‖⟪z_n (N₀ + φ k) s - w, h (boxProj a b (z_n (N₀ + φ k) s))⟫_ℝ‖ ≤
          (‖z 0 - w‖ + M_tot * b₁ + 1) * M := fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hab₁] at hs
      have hs0 : 0 ≤ s := ha₁.trans hs.1.le
      have hnorm_bd : ‖z_n (N₀ + φ k) s - w‖ ≤ ‖z 0 - w‖ + M_tot * b₁ + 1 := by
        have h1 := hz_lip (N₀ + φ k) (Nat.le_add_right _ _) 0 le_rfl s hs0
        rw [hz_n0, sub_zero, abs_of_nonneg hs0] at h1
        calc ‖z_n (N₀ + φ k) s - w‖ = ‖(z_n (N₀ + φ k) s - x₀) + (x₀ - w)‖ := by congr 1; abel
          _ ≤ ‖z_n (N₀ + φ k) s - x₀‖ + ‖x₀ - w‖ := norm_add_le _ _
          _ ≤ M_tot * s + ‖z 0 - w‖ := by rw [hz0]; linarith
          _ ≤ ‖z 0 - w‖ + M_tot * b₁ + 1 := by nlinarith [hs.2]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hnorm_bd (hM _ (boxProj_mem hab _))
        (norm_nonneg _)
        (by linarith [norm_nonneg (z 0 - w), mul_nonneg hM_tot_nn (ha₁.trans hab₁)]))
    have h_lim_ae : ∀ᵐ s ∂volume.restrict (Set.uIoc a₁ b₁),
        Tendsto (fun k : ℕ ↦ ⟪z_n (N₀ + φ k) s - w, h (boxProj a b (z_n (N₀ + φ k) s))⟫_ℝ)
          atTop (𝓝 ⟪z s - w, h (z s)⟫_ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hab₁] at hs
      have hs0 : 0 ≤ s := ha₁.trans hs.1.le
      have hw_lim : Tendsto (fun k ↦ boxProj a b (z_n (N₀ + φ k) s)) atTop (𝓝 (z s)) := by
        have h1 := ((lipschitzWith_one_boxProj a b).continuous.tendsto (z s)).comp (hz_lim s hs0)
        rw [boxProj_eq_self (hz_box s hs0)] at h1; exact h1
      exact (hz_lim s hs0).sub tendsto_const_nhds |>.inner
        ((hh_lip.continuousOn.continuousWithinAt (hz_box s hs0)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_lim
            (Filter.Eventually.of_forall fun k ↦ boxProj_mem hab _)))
    have hrhs : Tendsto (fun k : ℕ ↦
        ∫ s in a₁..b₁, ⟪z_n (N₀ + φ k) s - w, h (boxProj a b (z_n (N₀ + φ k) s))⟫_ℝ)
        atTop (𝓝 (∫ s in a₁..b₁, ⟪z s - w, h (z s)⟫_ℝ)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (‖z 0 - w‖ + M_tot * b₁ + 1) * M) (Filter.Eventually.of_forall h_meas_k)
        (Filter.Eventually.of_forall fun k ↦
          (ae_restrict_iff' measurableSet_uIoc).mp (h_bound_k k))
        intervalIntegrable_const ((ae_restrict_iff' measurableSet_uIoc).mp h_lim_ae)
    exact le_of_tendsto_of_tendsto' hlhs hrhs hk_evi
  have hz_lip_on : ∀ S ⊆ Set.Ici (0 : ℝ), LipschitzOnWith ⟨M_tot, hM_tot_nn⟩ z S :=
    fun S hS ↦ LipschitzOnWith.of_dist_le_mul fun s hs r hr ↦ by
      rw [dist_eq_norm, Real.dist_eq]; exact hz_lip_lim r (hS hr) s (hS hs)
  have hz_ac : ∀ T : ℝ, 0 ≤ T → ODE.IsAbsolutelyContinuousOn z 0 T := fun T hT ↦ by
    obtain ⟨u, hu_int, hu_rep, -⟩ :=
      ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT (hz_lip_on _ Set.Icc_subset_Ici_self)
    exact ⟨u, hu_int, hu_rep⟩
  have hae_sol : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))),
      HasDerivAt z (PaperLib.Optimization.vectorFieldProj (boxSet a b) (z r) (h (z r))) r := by
    have hae_deriv : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))),
        HasDerivAt z (deriv z r) r ∧ 0 < r := by
      have hae_n : ∀ n : ℕ,
          ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) (n : ℝ))),
            HasDerivAt z (deriv z r) r := fun n ↦ by
        obtain ⟨_, -, -, hu_ae⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn
          (Nat.cast_nonneg n) (hz_lip_on _ Set.Icc_subset_Ici_self)
        exact hu_ae.mono fun r hr ↦ by rw [hr.1.deriv]; exact hr.1
      have hcover : Set.Ici (0 : ℝ) = ⋃ n : ℕ, Set.Icc (0 : ℝ) (n : ℝ) := by
        ext r; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Icc]
        exact ⟨fun hr ↦ let ⟨n, hn⟩ := exists_nat_ge r; ⟨n, hr, hn⟩, fun ⟨_, hr, _⟩ ↦ hr⟩
      have h1 : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))),
          HasDerivAt z (deriv z r) r := by
        rw [hcover, ae_restrict_iff' (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc)]
        filter_upwards [ae_all_iff.mpr fun n ↦
          (ae_restrict_iff' measurableSet_Icc).mp (hae_n n)] with r hr hmem
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem; exact hr n hn
      have hne0 : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff, measure_singleton]
      exact h1.and ((ae_restrict_mem measurableSet_Ici).and (ae_restrict_of_ae hne0) |>.mono
        fun _ ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2))
    filter_upwards [hae_deriv] with r ⟨hdr, hr_pos⟩
    have hnorm : ∀ w ∈ boxSet a b, ⟪h (z r) - deriv z r, w - z r⟫_ℝ ≤ 0 := fun w hw ↦ by
      let φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖z s - w‖ ^ 2
      have h2 : Tendsto (fun δ : ℝ ↦ r + δ) (𝓝[>] 0) (𝓝[≠] r) := tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [add_zero, id_eq] using
            (tendsto_const_nhds (x := r)).add
              ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds),
          eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦
            ne_of_gt (lt_add_of_pos_right r hδ)⟩
      have hφ_slope : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (φ (r + δ) - φ r)) (𝓝[>] 0)
          (𝓝 ⟪z r - w, deriv z r⟫_ℝ) :=
        ((hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_half_norm_sub_sq w hdr)).comp h2).congr
          fun δ ↦ by simp [slope, vsub_eq_sub, add_sub_cancel_left, φ]
      have hg_cont : Continuous (fun s : ℝ ↦ ⟪z (max s 0) - w, h (z (max s 0))⟫_ℝ) := by
        have hzm : Continuous (fun s : ℝ ↦ z (max s 0)) :=
          hz_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
        exact (hzm.sub continuous_const).inner (hh_lip.continuousOn.comp_continuous hzm
          fun s ↦ hz_box _ (le_max_right s 0))
      have hg_deriv : HasDerivAt (fun x ↦ ∫ s in r..x, ⟪z (max s 0) - w, h (z (max s 0))⟫_ℝ)
          ⟪z r - w, h (z r)⟫_ℝ r := by
        simpa [max_eq_left hr_pos.le] using intervalIntegral.integral_hasDerivAt_right
          (hg_cont.intervalIntegrable r r)
          (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 r)) hg_cont.continuousAt
      have hg_slope : Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ s in r..(r + δ), ⟪z s - w, h (z s)⟫_ℝ)
          (𝓝[>] 0) (𝓝 ⟪z r - w, h (z r)⟫_ℝ) := by
        refine (((hasDerivAt_iff_tendsto_slope.mp hg_deriv).comp h2).congr'
          (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ ?_))
        simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left,
          intervalIntegral.integral_same, sub_zero, inv_mul_eq_div]
        congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hs; rw [max_eq_left (hr_pos.le.trans hs.1)]
      have hineq := le_of_tendsto_of_tendsto hφ_slope hg_slope
        (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦
          mul_le_mul_of_nonneg_left (hevi w hw r (r + δ) hr_pos.le (by linarith))
            (inv_nonneg.mpr hδ.le))
      have hrew : ⟪h (z r) - deriv z r, w - z r⟫_ℝ =
          ⟪z r - w, deriv z r⟫_ℝ - ⟪z r - w, h (z r)⟫_ℝ := by
        rw [real_inner_comm (w - z r), show w - z r = -(z r - w) by abel,
          inner_neg_left, inner_sub_right]; ring
      linarith
    have htan : deriv z r ∈ tangentConeAt ℝ≥0 (boxSet a b) (z r) := by
      rw [ODE.mem_tangentConeAt_nnreal_iff_seq]
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine ⟨fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹, fun k : ℕ ↦ z (r + ((k : ℝ) + 1)⁻¹),
        fun k ↦ by positivity, hinv, fun k ↦ hz_box _ (add_nonneg hr_pos.le (by positivity)), ?_⟩
      have htend : Tendsto (fun k : ℕ ↦ r + ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] r) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa only [add_zero] using tendsto_const_nhds.add hinv,
          Filter.Eventually.of_forall fun k ↦ ne_of_gt (lt_add_of_pos_right r (by positivity))⟩
      refine ((hasDerivAt_iff_tendsto_slope.mp hdr).comp htend).congr fun k ↦ ?_
      simp only [Function.comp_apply, slope, vsub_eq_sub, add_sub_cancel_left]
    rwa [← PaperLib.Optimization.vectorFieldProj_eq_of_mem_tangentConeAt_of_normal
      (convex_boxSet a b) (hz_box r hr_pos.le) htan hnorm
      (ODE.inner_eq_zero_of_mem_normalCone_of_hasDerivAt hr_pos hz_box hdr hnorm)]
  exact ⟨z, isProjectedBoxSol_of_isProjectedFlowSol ⟨hz_ac, hz_box, hae_sol⟩, hz0⟩

/-- Canonical global semiflow `projectedBoxFlow a b h t x` for the projected box ODE
`\dot{z} = boxTangentProj a b z (h z)` on `EuclideanSpace ℝ (Fin d)`. For `t ≤ 0`, it returns `x`;
for `t > 0`, it evaluates the unique Carathéodory projected box solution starting at
`boxProj a b x`. -/
noncomputable def projectedBoxFlow {d : ℕ} (a b : Fin d → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if _ : t ≤ 0 then x
  else if hex : ∃ z : ℝ → EuclideanSpace ℝ (Fin d),
      IsProjectedBoxSol a b h z ∧ z 0 = boxProj a b x
  then Classical.choose hex t else boxProj a b x

/-- Definitional equality for `ProbabilityTheory.projectedBoxFlow`. -/
lemma projectedBoxFlow_def {d : ℕ} (a b : Fin d → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    projectedBoxFlow a b h t x = by
      classical
      exact if _ : t ≤ 0 then x
      else if hex : ∃ z : ℝ → EuclideanSpace ℝ (Fin d),
          IsProjectedBoxSol a b h z ∧ z 0 = boxProj a b x
      then Classical.choose hex t else boxProj a b x :=
  rfl

/-- At `t = 0`, `projectedBoxFlow a b h 0 x = x` for every `x : EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
lemma projectedBoxFlow_zero {d : ℕ} (a b : Fin d → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    projectedBoxFlow a b h 0 x = x := by
  classical
  exact dite_eq_left le_rfl

/-- For every Lipschitz drift `h` on `boxSet a b` and every `x ∈ boxSet a b`, the curve
`t ↦ projectedBoxFlow a b h t x` is a Carathéodory projected box solution starting at `x`. -/
theorem isProjectedBoxSol_projectedBoxFlow {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hh_lip : LipschitzOnWith L h (boxSet a b))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxSet a b) :
    IsProjectedBoxSol a b h (fun t ↦ projectedBoxFlow a b h t x) := by
  classical
  obtain ⟨z, hz, hz0⟩ := exists_isProjectedBoxSol hh_lip hx
  have heq : ∀ t ≥ 0, projectedBoxFlow a b h t x = z t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [projectedBoxFlow_zero, hz0]
    · have hex : ∃ z' : ℝ → EuclideanSpace ℝ (Fin d),
          IsProjectedBoxSol a b h z' ∧ z' 0 = boxProj a b x :=
        ⟨z, hz, hz0.trans (boxProj_eq_self hx).symm⟩
      rw [projectedBoxFlow_def, dite_eq_right (not_le.mpr ht_pos), dite_eq_left hex]
      have hspec := Classical.choose_spec hex
      have h0 : Classical.choose hex 0 - z 0 = 0 := by
        rw [hspec.2, boxProj_eq_self hx, hz0, sub_self]
      have hnorm := norm_sub_le_exp_of_isProjectedBoxSol hh_lip hspec.1 hz ht
      rw [h0, norm_zero, zero_mul] at hnorm
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  refine ⟨fun t ht ↦ by dsimp only; rw [heq t ht]; exact hz.1 t ht,
    hz.2.1.congr fun t ht ↦ heq t ht, fun t ht ↦ ?_⟩
  dsimp only; rw [heq t ht, heq 0 le_rfl, hz.2.2 t ht]
  exact congr_arg (z 0 + ·) (intervalIntegral.integral_congr fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs; rw [heq s hs.1])

/-- **Uniqueness identification**: any Carathéodory projected box solution `z` for a Lipschitz
drift `h` coincides with `fun t ↦ projectedBoxFlow a b h t (z 0)` on `[0, ∞)`. -/
theorem eq_projectedBoxFlow_of_isProjectedBoxSol {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hh_lip : LipschitzOnWith L h (boxSet a b))
    {z : ℝ → EuclideanSpace ℝ (Fin d)} (hz : IsProjectedBoxSol a b h z)
    {t : ℝ} (ht : 0 ≤ t) :
    z t = projectedBoxFlow a b h t (z 0) := by
  have hnorm := norm_sub_le_exp_of_isProjectedBoxSol hh_lip hz
    (isProjectedBoxSol_projectedBoxFlow hh_lip (hz.1 0 le_rfl)) ht
  rw [projectedBoxFlow_zero, sub_self, norm_zero, zero_mul] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- Forward invariance of `boxSet a b` under `projectedBoxFlow a b h`: whenever `∀ i, a i ≤ b i`,
`projectedBoxFlow a b h t x ∈ boxSet a b` for all `t > 0` (and for all `t ≥ 0` if
`x ∈ boxSet a b`). -/
lemma projectedBoxFlow_mem_of_pos {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hh_lip : LipschitzOnWith L h (boxSet a b))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    projectedBoxFlow a b h t x ∈ boxSet a b := by
  classical
  obtain ⟨z, hz, hz0⟩ := exists_isProjectedBoxSol hh_lip (boxProj_mem hab x)
  have hex : ∃ z' : ℝ → EuclideanSpace ℝ (Fin d),
      IsProjectedBoxSol a b h z' ∧ z' 0 = boxProj a b x := ⟨z, hz, hz0⟩
  rw [projectedBoxFlow_def, dite_eq_right (not_le.mpr ht), dite_eq_left hex]
  exact (Classical.choose_spec hex).1.1 t ht.le

/-- Forward invariance of `boxSet a b` for `x ∈ boxSet a b` and all `t ≥ 0`. -/
lemma projectedBoxFlow_mem {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hh_lip : LipschitzOnWith L h (boxSet a b))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxSet a b) {t : ℝ} (ht : 0 ≤ t) :
    projectedBoxFlow a b h t x ∈ boxSet a b :=
  (isProjectedBoxSol_projectedBoxFlow hh_lip hx).1 t ht

private lemma projectedBoxFlow_boxProj_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    projectedBoxFlow a b h t x = projectedBoxFlow a b h t (boxProj a b x) := by
  classical
  have hp : boxProj a b (boxProj a b x) = boxProj a b x := boxProj_eq_self (boxProj_mem hab x)
  rw [projectedBoxFlow_def, projectedBoxFlow_def, dite_eq_right (not_le.mpr ht),
    dite_eq_right (not_le.mpr ht)]
  by_cases hex : ∃ z : ℝ → EuclideanSpace ℝ (Fin d),
      IsProjectedBoxSol a b h z ∧ z 0 = boxProj a b x
  · have hex' : ∃ z : ℝ → EuclideanSpace ℝ (Fin d),
        IsProjectedBoxSol a b h z ∧ z 0 = boxProj a b (boxProj a b x) :=
      by simpa only [hp] using hex
    rw [dite_eq_left hex, dite_eq_left hex']
    have hchoose : ∀ {p q : (ℝ → EuclideanSpace ℝ (Fin d)) → Prop}, p = q →
        ∀ (h₁ : ∃ z, p z) (h₂ : ∃ z, q z), Classical.choose h₁ t = Classical.choose h₂ t := by
      rintro p _ rfl h₁ h₂; rfl
    exact hchoose (funext fun z ↦ by rw [hp]) hex hex'
  · have hex' : ¬ ∃ z : ℝ → EuclideanSpace ℝ (Fin d),
        IsProjectedBoxSol a b h z ∧ z 0 = boxProj a b (boxProj a b x) :=
      by simpa only [hp] using hex
    rw [dite_eq_right hex, dite_eq_right hex', hp]

/-- **Semigroup flow property**: for `s, t ≥ 0`, `projectedBoxFlow a b h (s + t) x =
projectedBoxFlow a b h s (projectedBoxFlow a b h t x)` for every
`x : EuclideanSpace ℝ (Fin d)`. -/
theorem projectedBoxFlow_add {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hh_lip : LipschitzOnWith L h (boxSet a b))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    projectedBoxFlow a b h (s + t) x =
      projectedBoxFlow a b h s (projectedBoxFlow a b h t x) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [zero_add, projectedBoxFlow_zero]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [add_zero, projectedBoxFlow_zero]
    · have hproj_mem : boxProj a b x ∈ boxSet a b := boxProj_mem hab x
      have hsol_y := isProjectedBoxSol_projectedBoxFlow hh_lip hproj_mem
      have hshift : IsProjectedBoxSol a b h
          (fun r ↦ projectedBoxFlow a b h (t + r) (boxProj a b x)) := by
        refine ⟨fun r hr ↦ hsol_y.1 (t + r) (add_nonneg ht hr),
          hsol_y.2.1.comp (continuous_const.add continuous_id).continuousOn
            (fun r hr ↦ add_nonneg ht hr), fun r hr ↦ ?_⟩
        have h1 := hsol_y.2.2 (t + r) (add_nonneg ht hr)
        have h2 := hsol_y.2.2 t ht
        dsimp only at h1 h2 ⊢
        rw [add_zero, h1, h2]
        have hi := intervalIntegrable_boxTangentProj hh_lip.continuousOn (add_nonneg ht hr)
          (fun u hu ↦ hsol_y.1 u hu.1) (hsol_y.2.1.mono Set.Icc_subset_Ici_self)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi.mono_set (Set.uIcc_subset_uIcc_left
            (Set.mem_uIcc_of_le ht (le_add_of_nonneg_right hr))))
          (hi.mono_set (Set.uIcc_subset_uIcc_right
            (Set.mem_uIcc_of_le ht (le_add_of_nonneg_right hr)))), add_assoc]
        refine congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦
          projectedBoxFlow a b h 0 (boxProj a b x) +
            ((∫ s in (0 : ℝ)..t, boxTangentProj a b (projectedBoxFlow a b h s (boxProj a b x))
              (h (projectedBoxFlow a b h s (boxProj a b x)))) + v)) ?_
        simpa only [add_zero] using
          (intervalIntegral.integral_comp_add_left
            (fun u ↦ boxTangentProj a b (projectedBoxFlow a b h u (boxProj a b x))
              (h (projectedBoxFlow a b h u (boxProj a b x)))) t (a := 0) (b := r)).symm
      have hmain := eq_projectedBoxFlow_of_isProjectedBoxSol hh_lip hshift hs
      have ht_mem := projectedBoxFlow_mem_of_pos hab hh_lip ht_pos x
      rw [add_comm s t, projectedBoxFlow_boxProj_eq hab h (by linarith) x, hmain]
      simp only [add_zero, ← projectedBoxFlow_boxProj_eq hab h ht_pos x,
        projectedBoxFlow_boxProj_eq hab h hs_pos (projectedBoxFlow a b h t x)]

/-- **Global `e^{Lt}` Lipschitz dependence on initial state** on all of
`EuclideanSpace ℝ (Fin d)`. -/
theorem norm_projectedBoxFlow_sub_le_univ {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hh_lip : LipschitzOnWith L h (boxSet a b))
    {t : ℝ} (ht : 0 ≤ t) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖projectedBoxFlow a b h t x - projectedBoxFlow a b h t y‖ ≤
      ‖x - y‖ * Real.exp ((L : ℝ) * t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [projectedBoxFlow_zero]
  · rw [projectedBoxFlow_boxProj_eq hab h ht_pos x, projectedBoxFlow_boxProj_eq hab h ht_pos y]
    have hnorm := norm_sub_le_exp_of_isProjectedBoxSol hh_lip
      (isProjectedBoxSol_projectedBoxFlow hh_lip (boxProj_mem hab x))
      (isProjectedBoxSol_projectedBoxFlow hh_lip (boxProj_mem hab y)) ht
    rw [projectedBoxFlow_zero, projectedBoxFlow_zero] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right (norm_boxProj_sub_le a b x y)
      (Real.exp_pos _).le)

/-- **Joint continuity** of `(t, x) ↦ projectedBoxFlow a b h t x` on `[0, ∞) × boxSet a b`. -/
theorem continuousOn_uncurry_projectedBoxFlow {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hh_lip : LipschitzOnWith L h (boxSet a b)) :
    ContinuousOn (Function.uncurry (projectedBoxFlow a b h)) (Set.Ici 0 ×ˢ boxSet a b) := by
  rw [Metric.continuousOn_iff]; rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩ ε hε
  have hab : ∀ i, a i ≤ b i := fun i ↦
    (mem_boxSet_iff.mp hx₀ i).1.trans (mem_boxSet_iff.mp hx₀ i).2
  obtain ⟨δ₁, hδ₁, hδ₁_cont⟩ := Metric.continuousWithinAt_iff.mp
    ((isProjectedBoxSol_projectedBoxFlow hh_lip hx₀).2.1 t₀ ht₀) (ε / 2) (half_pos hε)
  let δ₂ : ℝ := (ε / 2) / Real.exp ((L : ℝ) * (t₀ + 1))
  have hδ₂ : 0 < δ₂ := div_pos (half_pos hε) (Real.exp_pos _)
  refine ⟨min (min 1 δ₁) δ₂, lt_min (lt_min zero_lt_one hδ₁) hδ₂, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist; obtain ⟨hdt, hdx⟩ := hdist
  have hdt1 : dist t t₀ < 1 := hdt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdt_δ₁ : dist t t₀ < δ₁ := hdt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdx_δ₂ : dist x x₀ < δ₂ := hdx.trans_le (min_le_right _ _)
  have ht_le : t ≤ t₀ + 1 := by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hdt1)).2]
  have hspatial : dist (projectedBoxFlow a b h t x) (projectedBoxFlow a b h t x₀) ≤ ε / 2 := by
    rw [dist_eq_norm]
    calc ‖projectedBoxFlow a b h t x - projectedBoxFlow a b h t x₀‖
        ≤ ‖x - x₀‖ * Real.exp ((L : ℝ) * t) :=
          norm_projectedBoxFlow_sub_le_univ hab hh_lip ht x x₀
      _ ≤ δ₂ * Real.exp ((L : ℝ) * (t₀ + 1)) := by
          gcongr; rw [← dist_eq_norm]; exact hdx_δ₂.le
      _ = ε / 2 := by dsimp [δ₂]; field_simp [(Real.exp_pos ((L : ℝ) * (t₀ + 1))).ne']
  have htemporal : dist (projectedBoxFlow a b h t x₀) (projectedBoxFlow a b h t₀ x₀) < ε / 2 :=
    hδ₁_cont ht hdt_δ₁
  change dist (projectedBoxFlow a b h t x) (projectedBoxFlow a b h t₀ x₀) < ε
  linarith [dist_triangle (projectedBoxFlow a b h t x)
    (projectedBoxFlow a b h t x₀) (projectedBoxFlow a b h t₀ x₀)]

/-- **Continuous dynamical semigroup instance**: `projectedBoxFlow a b h` satisfies
`PaperLib.Dynamics.Semigroup.IsContinuousSemigroup` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isContinuousSemigroup_projectedBoxFlow {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ≥0} (hh_lip : LipschitzOnWith L h (boxSet a b)) :
    PaperLib.Dynamics.Semigroup.IsContinuousSemigroup (projectedBoxFlow a b h) := by
  rw [PaperLib.Dynamics.Semigroup.isContinuousSemigroup_iff]
  refine ⟨projectedBoxFlow_zero a b h, fun s t hs ht x ↦ projectedBoxFlow_add hab hh_lip hs ht x,
    fun t ht ↦ ?_⟩
  let K : ℝ≥0 := ⟨Real.exp ((L : ℝ) * t), (Real.exp_pos _).le⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, mul_comm]
  exact norm_projectedBoxFlow_sub_le_univ hab hh_lip ht x y

end ProjectedBoxSolutions

end ProbabilityTheory
