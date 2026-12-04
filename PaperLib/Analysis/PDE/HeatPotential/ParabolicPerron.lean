module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Parabolic Perron–Wiener–Brelot Theory and Heat Potential Operators

This module develops canonical definitions and foundational properties for heat potential theory
and the parabolic Perron–Wiener–Brelot (PWB) method in Euclidean spacetime $\mathbb{R}^N \times
\mathbb{R}$, following classical heat potential theory (Watson, *Introduction to Heat Potential
Theory*).

## Main definitions

* `HeatPotential.Spacetime`: Euclidean spacetime $\mathbb{R}^N \times \mathbb{R}$.
* `HeatPotential.IsParabolicC21`, `HeatPotential.heatOperator`, `HeatPotential.IsTemperature`,
  `HeatPotential.IsClassicalSubtemperature`, `HeatPotential.IsClassicalSupertemperature`:
  parabolic $C^{2,1}$ regularity, the heat operator $\partial_t - C \Delta_x$, and classical
  solutions/subsolutions/supersolutions.
* `HeatPotential.spacetimeSurfaceMeasure`, `HeatPotential.heatBall`,
  `HeatPotential.heatBallKernel`, `HeatPotential.heatSphereWeight`,
  `HeatPotential.heatSphereMeanReal`, `HeatPotential.heatSphereMean`: Euclidean surface measure,
  Watson's heat ball, surface mean value kernel, and normalized heat sphere mean value operators.
* `HeatPotential.IsLowerFiniteOn`, `HeatPotential.IsUpperFiniteOn`,
  `HeatPotential.IsHypertemperature`, `HeatPotential.IsHypotemperature`: extended-real
  hypertemperatures and hypotemperatures.
* `HeatPotential.lowerHalfBall`, `HeatPotential.upperHalfBall`, `HeatPotential.onePointBoundary`,
  `HeatPotential.normalBoundary`, `HeatPotential.singularBoundary`,
  `HeatPotential.semiSingularBoundary`, `HeatPotential.essentialBoundary`: parabolic boundary
  classification inside the one-point compactification `OnePoint (Spacetime N)`.
* `HeatPotential.ConvergesAtEssentialBoundary`, `HeatPotential.pwbUpperClass`,
  `HeatPotential.pwbLowerClass`, `HeatPotential.pwbUpperSoln`, `HeatPotential.pwbLowerSoln`,
  `HeatPotential.IsResolutive`, `HeatPotential.pwbSolution`,
  `HeatPotential.IsRegularBoundaryPoint`, `HeatPotential.IsParabolicMeasure`,
  `HeatPotential.IsParabolicallyIntegrable`: parabolic PWB upper/lower classes, resolutivity,
  boundary regularity, and parabolic measure.
* `HeatPotential.heatContent`, `HeatPotential.totalHeatContent`,
  `HeatPotential.heatDecompRemainder`, `HeatPotential.heatZeta`,
  `HeatPotential.partialHeatZeta`: heat content functionals, decomposition remainders, and heat
  zeta functions.

Following Watson,
*Introduction to Heat Potential Theory* (AMS Mathematical Surveys and Monographs, Vol. 182, 2012).
All results are proved under standard Lean axioms.
-/

public section

namespace HeatPotential

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Spacetime and parabolic regularity -/

/-- Euclidean spacetime $\mathbb{R}^N \times \mathbb{R}$ with spatial dimension $N$. -/
abbrev Spacetime (N : ℕ) : Type := EuclideanSpace ℝ (Fin N) × ℝ

/-- A function $u$ on $Y \subseteq \mathbb{R}^N \times \mathbb{R}$ is parabolically $C^{2,1}$ if it
is continuous on $Y$, twice continuously differentiable in space and once in time at every point of
$Y$, and its first and second spatial derivatives, time derivative, and spatial Laplacian are
jointly continuous on $Y$. -/
def IsParabolicC21 {N : ℕ} (Y : Set (Spacetime N)) (u : Spacetime N → ℝ) : Prop :=
  ContinuousOn u Y ∧
  (∀ p ∈ Y, ContDiffAt ℝ 2 (fun x ↦ u (x, p.2)) p.1) ∧
  (∀ p ∈ Y, ContDiffAt ℝ 1 (fun t ↦ u (p.1, t)) p.2) ∧
  ContinuousOn (fun p ↦ fderiv ℝ (fun x ↦ u (x, p.2)) p.1) Y ∧
  ContinuousOn (fun p ↦ iteratedFDeriv ℝ 2 (fun x ↦ u (x, p.2)) p.1) Y ∧
  ContinuousOn (fun p ↦ deriv (fun t ↦ u (p.1, t)) p.2) Y ∧
  ContinuousOn (fun p ↦ Laplacian.laplacian (fun x ↦ u (x, p.2)) p.1) Y

/-- Characterization of `IsParabolicC21`. -/
theorem isParabolicC21_iff {N : ℕ} (Y : Set (Spacetime N)) (u : Spacetime N → ℝ) :
    IsParabolicC21 Y u ↔
      ContinuousOn u Y ∧
      (∀ p ∈ Y, ContDiffAt ℝ 2 (fun x ↦ u (x, p.2)) p.1) ∧
      (∀ p ∈ Y, ContDiffAt ℝ 1 (fun t ↦ u (p.1, t)) p.2) ∧
      ContinuousOn (fun p ↦ fderiv ℝ (fun x ↦ u (x, p.2)) p.1) Y ∧
      ContinuousOn (fun p ↦ iteratedFDeriv ℝ 2 (fun x ↦ u (x, p.2)) p.1) Y ∧
      ContinuousOn (fun p ↦ deriv (fun t ↦ u (p.1, t)) p.2) Y ∧
      ContinuousOn (fun p ↦ Laplacian.laplacian (fun x ↦ u (x, p.2)) p.1) Y := by
  exact Iff.rfl

/-- The heat operator $(\partial_t - C \Delta_x) u$ with diffusivity constant $C$. -/
noncomputable def heatOperator {N : ℕ} (C : ℝ) (u : Spacetime N → ℝ) (p : Spacetime N) : ℝ :=
  deriv (fun t ↦ u (p.1, t)) p.2 - C * Laplacian.laplacian (fun x ↦ u (x, p.2)) p.1

/-- Unapplied definitional equality for `heatOperator`. -/
theorem heatOperator_def {N : ℕ} (C : ℝ) (u : Spacetime N → ℝ) :
    heatOperator C u = fun p ↦
      deriv (fun t ↦ u (p.1, t)) p.2 -
        C * Laplacian.laplacian (fun x ↦ u (x, p.2)) p.1 := by
  rfl

/-- Pointwise evaluation of `heatOperator`. -/
@[simp]
theorem heatOperator_apply {N : ℕ} (C : ℝ) (u : Spacetime N → ℝ) (p : Spacetime N) :
    heatOperator C u p =
      deriv (fun t ↦ u (p.1, t)) p.2 -
        C * Laplacian.laplacian (fun x ↦ u (x, p.2)) p.1 := by
  rfl

/-- A classical temperature (solution of $(\partial_t - C \Delta_x) u = 0$) on $Y$. -/
def IsTemperature {N : ℕ} (C : ℝ) (Y : Set (Spacetime N)) (u : Spacetime N → ℝ) : Prop :=
  IsParabolicC21 Y u ∧ ∀ p ∈ Y, heatOperator C u p = 0

/-- Characterization of `IsTemperature`. -/
theorem isTemperature_iff {N : ℕ} (C : ℝ) (Y : Set (Spacetime N)) (u : Spacetime N → ℝ) :
    IsTemperature C Y u ↔ IsParabolicC21 Y u ∧ ∀ p ∈ Y, heatOperator C u p = 0 := by
  exact Iff.rfl

/-- A classical subtemperature ($(\partial_t - C \Delta_x) u \le 0$) on $Y$. -/
def IsClassicalSubtemperature {N : ℕ} (C : ℝ) (Y : Set (Spacetime N))
    (u : Spacetime N → ℝ) : Prop :=
  IsParabolicC21 Y u ∧ ∀ p ∈ Y, heatOperator C u p ≤ 0

/-- Characterization of `IsClassicalSubtemperature`. -/
theorem isClassicalSubtemperature_iff {N : ℕ} (C : ℝ) (Y : Set (Spacetime N))
    (u : Spacetime N → ℝ) :
    IsClassicalSubtemperature C Y u ↔ IsParabolicC21 Y u ∧ ∀ p ∈ Y, heatOperator C u p ≤ 0 := by
  exact Iff.rfl

/-- A classical supertemperature ($(\partial_t - C \Delta_x) u \ge 0$) on $Y$. -/
def IsClassicalSupertemperature {N : ℕ} (C : ℝ) (Y : Set (Spacetime N))
    (u : Spacetime N → ℝ) : Prop :=
  IsParabolicC21 Y u ∧ ∀ p ∈ Y, 0 ≤ heatOperator C u p

/-- Characterization of `IsClassicalSupertemperature`. -/
theorem isClassicalSupertemperature_iff {N : ℕ} (C : ℝ) (Y : Set (Spacetime N))
    (u : Spacetime N → ℝ) :
    IsClassicalSupertemperature C Y u ↔ IsParabolicC21 Y u ∧ ∀ p ∈ Y, 0 ≤ heatOperator C u p := by
  exact Iff.rfl

/-- A function is a classical temperature if and only if it is both a classical subtemperature and
a classical supertemperature. -/
theorem isTemperature_iff_sub_and_super {N : ℕ} (C : ℝ) (Y : Set (Spacetime N))
    (u : Spacetime N → ℝ) :
    IsTemperature C Y u ↔
      IsClassicalSubtemperature C Y u ∧ IsClassicalSupertemperature C Y u := by
  constructor
  · rintro ⟨hreg, h0⟩
    exact ⟨⟨hreg, fun p hp ↦ (h0 p hp).le⟩, ⟨hreg, fun p hp ↦ (h0 p hp).ge⟩⟩
  · rintro ⟨⟨hreg, hle⟩, ⟨_, hge⟩⟩
    exact ⟨hreg, fun p hp ↦ le_antisymm (hle p hp) (hge p hp)⟩

/-- Every constant function has vanishing spatial Laplacian. -/
private theorem laplacian_const {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) x = 0 := by
  rw [InnerProductSpace.laplacian_const]
  rfl

/-- Every constant function is parabolically $C^{2,1}$ on any spacetime subset. -/
theorem isParabolicC21_const {N : ℕ} (Y : Set (Spacetime N)) (c : ℝ) :
    IsParabolicC21 Y (fun _ ↦ c) := by
  refine ⟨continuousOn_const, fun p _ ↦ contDiffAt_const, fun p _ ↦ contDiffAt_const,
    ?_, ?_, ?_, ?_⟩
  · simpa [fderiv_const] using
      (continuousOn_const : ContinuousOn (fun _ : Spacetime N ↦
        (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) Y)
  · simpa [iteratedFDeriv_const_of_ne two_ne_zero] using
      (continuousOn_const : ContinuousOn (fun _ : Spacetime N ↦
        (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin N)) ℝ)) Y)
  · simpa [deriv_const] using (continuousOn_const : ContinuousOn (fun _ : Spacetime N ↦ (0 : ℝ)) Y)
  · simpa [laplacian_const] using
      (continuousOn_const : ContinuousOn (fun _ : Spacetime N ↦ (0 : ℝ)) Y)

/-- Every constant function is a classical temperature on any spacetime subset. -/
theorem isTemperature_const {N : ℕ} (C : ℝ) (Y : Set (Spacetime N)) (c : ℝ) :
    IsTemperature C Y (fun _ ↦ c) := by
  refine ⟨isParabolicC21_const Y c, fun p _ ↦ ?_⟩
  simp [heatOperator_apply, deriv_const, laplacian_const]

/-! ### Section 2: Heat balls, cutoff kernel, and normalized heat sphere mean -/

/-- Watson's heat ball centered at $p_0 = (x_0, t_0)$ with scale parameter $r$. -/
def heatBall {N : ℕ} (p₀ : Spacetime N) (r : ℝ) : Set (Spacetime N) :=
  {p | p₀.2 - r < p.2 ∧ p.2 < p₀.2 ∧
    ‖p.1 - p₀.1‖ ^ 2 ≤ 2 * (N : ℝ) * (p₀.2 - p.2) * Real.log (r / (p₀.2 - p.2))}

/-- Definitional equality for `heatBall`. -/
theorem heatBall_def {N : ℕ} (p₀ : Spacetime N) (r : ℝ) :
    heatBall p₀ r =
      {p | p₀.2 - r < p.2 ∧ p.2 < p₀.2 ∧
        ‖p.1 - p₀.1‖ ^ 2 ≤ 2 * (N : ℝ) * (p₀.2 - p.2) * Real.log (r / (p₀.2 - p.2))} := by
  rfl

/-- Membership characterization for `heatBall`. -/
@[simp]
theorem mem_heatBall_iff {N : ℕ} {p₀ p : Spacetime N} {r : ℝ} :
    p ∈ heatBall p₀ r ↔
      p₀.2 - r < p.2 ∧ p.2 < p₀.2 ∧
        ‖p.1 - p₀.1‖ ^ 2 ≤ 2 * (N : ℝ) * (p₀.2 - p.2) * Real.log (r / (p₀.2 - p.2)) := by
  exact Iff.rfl

/-- Every heat ball of positive parameter $r > 0$ is nonempty, containing $(x_0, t_0 - r/2)$. -/
theorem heatBall_nonempty {N : ℕ} (p₀ : Spacetime N) {r : ℝ} (hr : 0 < r) :
    (heatBall p₀ r).Nonempty := by
  refine ⟨(p₀.1, p₀.2 - r / 2), ?_⟩
  rw [mem_heatBall_iff]
  refine ⟨by linarith, by linarith, ?_⟩
  have hsub : p₀.2 - (p₀.2 - r / 2) = r / 2 := by ring
  have hdiv : r / (r / 2) = 2 := by field_simp
  rw [sub_self, norm_zero, zero_pow two_ne_zero, hsub, hdiv]
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

/-- A heat ball of positive scale $r > 0$ is contained in a closed metric ball of radius
$\max(\sqrt{2 N r}, r)$ around its center. -/
theorem heatBall_subset_closedBall {N : ℕ} (p₀ : Spacetime N) {r : ℝ} (hr : 0 < r) :
    heatBall p₀ r ⊆ Metric.closedBall p₀ (max (Real.sqrt (2 * (N : ℝ) * r)) r) := by
  intro p hp
  rw [mem_heatBall_iff] at hp
  rcases hp with ⟨h1, h2, h3⟩
  have hdt_pos : 0 < p₀.2 - p.2 := sub_pos.mpr h2
  have hlog_le : Real.log (r / (p₀.2 - p.2)) ≤ r / (p₀.2 - p.2) := by
    have hpos : 0 < r / (p₀.2 - p.2) := div_pos hr hdt_pos
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hprod_le : (p₀.2 - p.2) * Real.log (r / (p₀.2 - p.2)) ≤ r := by
    calc (p₀.2 - p.2) * Real.log (r / (p₀.2 - p.2))
        ≤ (p₀.2 - p.2) * (r / (p₀.2 - p.2)) :=
          mul_le_mul_of_nonneg_left hlog_le hdt_pos.le
      _ = r := mul_div_cancel₀ r hdt_pos.ne'
  have hnorm_sq : ‖p.1 - p₀.1‖ ^ 2 ≤ 2 * (N : ℝ) * r := by
    calc ‖p.1 - p₀.1‖ ^ 2
        ≤ 2 * (N : ℝ) * ((p₀.2 - p.2) * Real.log (r / (p₀.2 - p.2))) := by
          simpa [mul_assoc] using h3
      _ ≤ 2 * (N : ℝ) * r := mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have hnorm_le : ‖p.1 - p₀.1‖ ≤ Real.sqrt (2 * (N : ℝ) * r) := by
    calc ‖p.1 - p₀.1‖ = Real.sqrt (‖p.1 - p₀.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * (N : ℝ) * r) := Real.sqrt_le_sqrt hnorm_sq
  rw [Metric.mem_closedBall, Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [dist_eq_norm]
    exact hnorm_le.trans (le_max_left _ _)
  · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h2)]
    exact (by linarith : -(p.2 - p₀.2) ≤ r).trans (le_max_right _ _)

/-- Inside an open spacetime set $Y$, every point admits arbitrarily small heat balls whose
closures lie inside $Y$. -/
theorem exists_closure_heatBall_subset {N : ℕ} {Y : Set (Spacetime N)} (hY : IsOpen Y)
    {p₀ : Spacetime N} (hp₀ : p₀ ∈ Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ closure (heatBall p₀ r) ⊆ Y := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hY p₀ hp₀
  let r : ℝ := min (ε / 2) (min (δ / 2) ((δ / 2) ^ 2 / (2 * (N : ℝ) + 1)))
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hr_lt_eps : r < ε :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hr_le_half_delta : r ≤ δ / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_quad : r ≤ (δ / 2) ^ 2 / (2 * (N : ℝ) + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt_le : Real.sqrt (2 * (N : ℝ) * r) ≤ δ / 2 := by
    have h1 : 2 * (N : ℝ) * r ≤ (δ / 2) ^ 2 := by
      have hden : 0 < 2 * (N : ℝ) + 1 := by positivity
      calc 2 * (N : ℝ) * r
          ≤ (2 * (N : ℝ) + 1) * r := by nlinarith
        _ ≤ (2 * (N : ℝ) + 1) * ((δ / 2) ^ 2 / (2 * (N : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hr_le_quad hden.le
        _ = (δ / 2) ^ 2 := mul_div_cancel₀ _ hden.ne'
    calc Real.sqrt (2 * (N : ℝ) * r)
        ≤ Real.sqrt ((δ / 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = δ / 2 := Real.sqrt_sq (by positivity)
  have hmax_lt : max (Real.sqrt (2 * (N : ℝ) * r)) r < δ :=
    max_lt (lt_of_le_of_lt hsqrt_le (half_lt_self hδ_pos))
      (lt_of_le_of_lt hr_le_half_delta (half_lt_self hδ_pos))
  refine ⟨r, hr_pos, hr_lt_eps, ?_⟩
  have hsub : closure (heatBall p₀ r) ⊆
      Metric.closedBall p₀ (max (Real.sqrt (2 * (N : ℝ) * r)) r) :=
    closure_minimal (heatBall_subset_closedBall p₀ hr_pos) Metric.isClosed_closedBall
  exact hsub.trans ((Metric.closedBall_subset_ball hmax_lt).trans hball)

/-- Watson's surface mean value kernel on the heat sphere. -/
noncomputable def heatBallKernel {N : ℕ} (p : Spacetime N) : ℝ :=
  if p = 0 then 1
  else ‖p.1‖ ^ 2 / Real.sqrt (4 * ‖p.1‖ ^ 2 * p.2 ^ 2 + (‖p.1‖ ^ 2 - 2 * (N : ℝ) * p.2) ^ 2)

/-- Unapplied definitional equality for `heatBallKernel`. -/
theorem heatBallKernel_def {N : ℕ} :
    @heatBallKernel N = fun p ↦
      if p = 0 then 1
      else ‖p.1‖ ^ 2 /
        Real.sqrt (4 * ‖p.1‖ ^ 2 * p.2 ^ 2 + (‖p.1‖ ^ 2 - 2 * (N : ℝ) * p.2) ^ 2) := by
  rfl

/-- Pointwise evaluation of `heatBallKernel`. -/
theorem heatBallKernel_apply {N : ℕ} (p : Spacetime N) :
    heatBallKernel p =
      if p = 0 then 1
      else ‖p.1‖ ^ 2 /
        Real.sqrt (4 * ‖p.1‖ ^ 2 * p.2 ^ 2 + (‖p.1‖ ^ 2 - 2 * (N : ℝ) * p.2) ^ 2) := by
  rfl

/-- At the spacetime origin, `heatBallKernel` equals `1`. -/
@[simp]
theorem heatBallKernel_zero {N : ℕ} : heatBallKernel (0 : Spacetime N) = 1 := by
  simp [heatBallKernel]

/-- On the time slice $t = 0$, `heatBallKernel` equals `1`. -/
theorem heatBallKernel_time_zero {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    heatBallKernel (x, (0 : ℝ)) = 1 := by
  by_cases hx : x = 0
  · subst hx
    exact heatBallKernel_zero
  · have hne : ((x, (0 : ℝ)) : Spacetime N) ≠ 0 := by
      intro h
      exact hx (congrArg Prod.fst h)
    rw [heatBallKernel, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    have hnorm_pos : 0 < ‖x‖ ^ 2 := by positivity
    simp [Real.sqrt_sq hnorm_pos.le, div_self hnorm_pos.ne']

/-- On the spatial axis $x = 0$ with $t \ne 0$, `heatBallKernel` vanishes. -/
theorem heatBallKernel_space_zero {N : ℕ} {t : ℝ} (ht : t ≠ 0) :
    heatBallKernel ((0 : EuclideanSpace ℝ (Fin N)), t) = 0 := by
  have hne : (((0 : EuclideanSpace ℝ (Fin N)), t) : Spacetime N) ≠ 0 := by
    intro h
    exact ht (congrArg Prod.snd h)
  rw [heatBallKernel, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  simp

/-- Watson's heat ball kernel is everywhere nonnegative. -/
theorem heatBallKernel_nonneg {N : ℕ} (p : Spacetime N) : 0 ≤ heatBallKernel p := by
  rw [heatBallKernel]
  split_ifs
  · exact zero_le_one
  · positivity

/-- Watson's heat ball kernel is Borel measurable. -/
theorem measurable_heatBallKernel {N : ℕ} : Measurable (@heatBallKernel N) := by
  rw [heatBallKernel_def]
  refine Measurable.ite (measurableSet_singleton (0 : Spacetime N)) measurable_const ?_
  have h1 : Measurable (fun p : Spacetime N ↦ ‖p.1‖ ^ 2) :=
    (continuous_norm.comp continuous_fst).measurable.pow_const 2
  have h2 : Measurable (fun p : Spacetime N ↦ p.2) := continuous_snd.measurable
  refine h1.div (Real.continuous_sqrt.measurable.comp ?_)
  exact ((measurable_const.mul h1).mul (h2.pow_const 2)).add
    ((h1.sub (measurable_const.mul h2)).pow_const 2)

/-- For nonpositive time component $t \le 0$, `heatBallKernel` is bounded above by `1`. -/
theorem heatBallKernel_le_one_of_nonpos {N : ℕ} {p : Spacetime N} (ht : p.2 ≤ 0) :
    heatBallKernel p ≤ 1 := by
  rw [heatBallKernel]
  split_ifs
  · exact le_rfl
  · by_cases hx : ‖p.1‖ = 0
    · simp [hx]
    · have hnorm_pos : 0 < ‖p.1‖ ^ 2 := by positivity
      have hsub_ge : ‖p.1‖ ^ 2 ≤ ‖p.1‖ ^ 2 - 2 * (N : ℝ) * p.2 := by
        have h : 0 ≤ -(2 * (N : ℝ) * p.2) := by nlinarith
        linarith
      have hsq_le : (‖p.1‖ ^ 2) ^ 2 ≤
          4 * ‖p.1‖ ^ 2 * p.2 ^ 2 + (‖p.1‖ ^ 2 - 2 * (N : ℝ) * p.2) ^ 2 := by
        have h1 : (‖p.1‖ ^ 2) ^ 2 ≤ (‖p.1‖ ^ 2 - 2 * (N : ℝ) * p.2) ^ 2 := by
          nlinarith
        have h2 : 0 ≤ 4 * ‖p.1‖ ^ 2 * p.2 ^ 2 := by positivity
        linarith
      have hsqrt_ge : ‖p.1‖ ^ 2 ≤
          Real.sqrt (4 * ‖p.1‖ ^ 2 * p.2 ^ 2 + (‖p.1‖ ^ 2 - 2 * (N : ℝ) * p.2) ^ 2) := by
        calc ‖p.1‖ ^ 2 = Real.sqrt ((‖p.1‖ ^ 2) ^ 2) := (Real.sqrt_sq hnorm_pos.le).symm
          _ ≤ Real.sqrt (4 * ‖p.1‖ ^ 2 * p.2 ^ 2 + (‖p.1‖ ^ 2 - 2 * (N : ℝ) * p.2) ^ 2) :=
              Real.sqrt_le_sqrt hsq_le
      exact div_le_one_of_le₀ hsqrt_ge (Real.sqrt_nonneg _)

/-- Whenever $t \ne 0$, `heatBallKernel` satisfies the upper bound
$K(x, t) \le \|x\| / (2 |t|)$. -/
theorem heatBallKernel_le_div_two_mul_abs {N : ℕ} {p : Spacetime N} (ht : p.2 ≠ 0) :
    heatBallKernel p ≤ ‖p.1‖ / (2 * |p.2|) := by
  have hne : p ≠ 0 := by
    intro h
    exact ht (by simp [h])
  rw [heatBallKernel, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  by_cases hx : ‖p.1‖ = 0
  · simp [hx]
  · have hx_pos : 0 < ‖p.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have habs_pos : 0 < |p.2| := abs_pos.mpr ht
    have hdenom_pos : 0 < 2 * ‖p.1‖ * |p.2| := by positivity
    have hsq : (2 * ‖p.1‖ * |p.2|) ^ 2 ≤
        4 * ‖p.1‖ ^ 2 * p.2 ^ 2 + (‖p.1‖ ^ 2 - 2 * (N : ℝ) * p.2) ^ 2 := by
      have h1 : (2 * ‖p.1‖ * |p.2|) ^ 2 = 4 * ‖p.1‖ ^ 2 * p.2 ^ 2 := by
        calc (2 * ‖p.1‖ * |p.2|) ^ 2 = 4 * ‖p.1‖ ^ 2 * |p.2| ^ 2 := by ring
          _ = 4 * ‖p.1‖ ^ 2 * p.2 ^ 2 := by rw [sq_abs]
      have h2 : 0 ≤ (‖p.1‖ ^ 2 - 2 * (N : ℝ) * p.2) ^ 2 := sq_nonneg _
      linarith
    have hsqrt : 2 * ‖p.1‖ * |p.2| ≤
        Real.sqrt (4 * ‖p.1‖ ^ 2 * p.2 ^ 2 + (‖p.1‖ ^ 2 - 2 * (N : ℝ) * p.2) ^ 2) := by
      calc 2 * ‖p.1‖ * |p.2| = Real.sqrt ((2 * ‖p.1‖ * |p.2|) ^ 2) :=
            (Real.sqrt_sq hdenom_pos.le).symm
        _ ≤ Real.sqrt (4 * ‖p.1‖ ^ 2 * p.2 ^ 2 + (‖p.1‖ ^ 2 - 2 * (N : ℝ) * p.2) ^ 2) :=
            Real.sqrt_le_sqrt hsq
    calc ‖p.1‖ ^ 2 /
          Real.sqrt (4 * ‖p.1‖ ^ 2 * p.2 ^ 2 + (‖p.1‖ ^ 2 - 2 * (N : ℝ) * p.2) ^ 2)
        ≤ ‖p.1‖ ^ 2 / (2 * ‖p.1‖ * |p.2|) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hdenom_pos hsqrt
      _ = ‖p.1‖ / (2 * |p.2|) := by
          field_simp [hx_pos.ne', habs_pos.ne']

/-- The $N$-dimensional Euclidean surface Hausdorff measure on `Spacetime N`, obtained as the
pushforward of `Measure.euclideanHausdorffMeasure N` (`μHE[N]`) from the $\ell^2$ inner product
space `WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)` along `WithLp.ofLp`. -/
noncomputable def spacetimeSurfaceMeasure (N : ℕ) : Measure (Spacetime N) :=
  Measure.map WithLp.ofLp
    (Measure.euclideanHausdorffMeasure N :
      Measure (WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ)))

/-- Unapplied definitional equality for `spacetimeSurfaceMeasure`. -/
theorem spacetimeSurfaceMeasure_def (N : ℕ) :
    spacetimeSurfaceMeasure N =
      Measure.map WithLp.ofLp
        (Measure.euclideanHausdorffMeasure N :
          Measure (WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ))) := by
  rfl

/-- The nonnegative extended-real weight $(4 \pi r)^{-N/2} K(p_0 - p)$ for the normalized heat
sphere mean value operator. -/
noncomputable def heatSphereWeight {N : ℕ} (p₀ : Spacetime N) (r : ℝ) (p : Spacetime N) :
    ℝ≥0∞ :=
  ENNReal.ofReal ((4 * Real.pi * r) ^ (-(N : ℝ) / 2) * heatBallKernel (p₀ - p))

/-- Unapplied definitional equality for `heatSphereWeight`. -/
theorem heatSphereWeight_def {N : ℕ} (p₀ : Spacetime N) (r : ℝ) :
    heatSphereWeight p₀ r = fun p ↦
      ENNReal.ofReal ((4 * Real.pi * r) ^ (-(N : ℝ) / 2) * heatBallKernel (p₀ - p)) := by
  rfl

/-- Pointwise evaluation of `heatSphereWeight`. -/
@[simp]
theorem heatSphereWeight_apply {N : ℕ} (p₀ : Spacetime N) (r : ℝ) (p : Spacetime N) :
    heatSphereWeight p₀ r p =
      ENNReal.ofReal ((4 * Real.pi * r) ^ (-(N : ℝ) / 2) * heatBallKernel (p₀ - p)) := by
  rfl

/-- The heat sphere weight is Borel measurable. -/
theorem measurable_heatSphereWeight {N : ℕ} (p₀ : Spacetime N) (r : ℝ) :
    Measurable (heatSphereWeight p₀ r) := by
  rw [heatSphereWeight_def]
  exact ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_heatBallKernel.comp (measurable_const.sub measurable_id)))

/-- Real-valued normalized heat sphere mean value operator on $\partial \Omega(p_0, r)$. -/
noncomputable def heatSphereMeanReal {N : ℕ} (p₀ : Spacetime N) (r : ℝ)
    (u : Spacetime N → ℝ) : ℝ :=
  (4 * Real.pi * r) ^ (-(N : ℝ) / 2) *
    ∫ p in frontier (heatBall p₀ r), heatBallKernel (p₀ - p) * u p
      ∂(spacetimeSurfaceMeasure N)

/-- Unapplied definitional equality for `heatSphereMeanReal`. -/
theorem heatSphereMeanReal_def {N : ℕ} (p₀ : Spacetime N) (r : ℝ) :
    heatSphereMeanReal p₀ r = fun u ↦
      (4 * Real.pi * r) ^ (-(N : ℝ) / 2) *
        ∫ p in frontier (heatBall p₀ r), heatBallKernel (p₀ - p) * u p
          ∂(spacetimeSurfaceMeasure N) := by
  rfl

/-- Pointwise evaluation of `heatSphereMeanReal`. -/
@[simp]
theorem heatSphereMeanReal_apply {N : ℕ} (p₀ : Spacetime N) (r : ℝ) (u : Spacetime N → ℝ) :
    heatSphereMeanReal p₀ r u =
      (4 * Real.pi * r) ^ (-(N : ℝ) / 2) *
        ∫ p in frontier (heatBall p₀ r), heatBallKernel (p₀ - p) * u p
          ∂(spacetimeSurfaceMeasure N) := by
  rfl

/-- Extended-real normalized heat sphere mean value operator on $\partial \Omega(p_0, r)$, using
the potential-theoretic upper-integral convention $\infty - \infty = \infty$. -/
noncomputable def heatSphereMean {N : ℕ} (p₀ : Spacetime N) (r : ℝ)
    (u : Spacetime N → EReal) : EReal :=
  let μ : Measure (Spacetime N) :=
    (spacetimeSurfaceMeasure N).restrict (frontier (heatBall p₀ r))
  let pos := ∫⁻ p, heatSphereWeight p₀ r p * (u p).toENNReal ∂μ
  let neg := ∫⁻ p, heatSphereWeight p₀ r p * (-u p).toENNReal ∂μ
  if pos = ⊤ ∧ neg = ⊤ then ⊤ else (pos : EReal) - (neg : EReal)

/-- Definitional equality for `heatSphereMean`. -/
theorem heatSphereMean_def {N : ℕ} (p₀ : Spacetime N) (r : ℝ) (u : Spacetime N → EReal) :
    heatSphereMean p₀ r u =
      let μ : Measure (Spacetime N) :=
        (spacetimeSurfaceMeasure N).restrict (frontier (heatBall p₀ r))
      let pos := ∫⁻ p, heatSphereWeight p₀ r p * (u p).toENNReal ∂μ
      let neg := ∫⁻ p, heatSphereWeight p₀ r p * (-u p).toENNReal ∂μ
      if pos = ⊤ ∧ neg = ⊤ then ⊤ else (pos : EReal) - (neg : EReal) := by
  rfl

/-- The heat sphere mean of the identically zero function is `0`. -/
@[simp]
theorem heatSphereMean_const_zero {N : ℕ} (p₀ : Spacetime N) (r : ℝ) :
    heatSphereMean p₀ r (fun _ ↦ 0) = 0 := by
  simp [heatSphereMean]

/-- For a nonnegative extended-real function, `heatSphereMean` equals the Lebesgue integral of its
weighted positive part. -/
theorem heatSphereMean_of_nonneg {N : ℕ} (p₀ : Spacetime N) (r : ℝ)
    {u : Spacetime N → EReal} (hu : ∀ p ∈ frontier (heatBall p₀ r), 0 ≤ u p) :
    heatSphereMean p₀ r u =
      ((∫⁻ p in frontier (heatBall p₀ r), heatSphereWeight p₀ r p * (u p).toENNReal
        ∂(spacetimeSurfaceMeasure N) : ℝ≥0∞) : EReal) := by
  have hzero : (fun p ↦ heatSphereWeight p₀ r p * (-u p).toENNReal) =ᵐ[
      (spacetimeSurfaceMeasure N).restrict (frontier (heatBall p₀ r))] fun _ ↦ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_frontier] with p hp
    have hle : -u p ≤ 0 := EReal.neg_le_zero.mpr (hu p hp)
    simp [EReal.toENNReal_eq_zero_iff.mpr hle]
  have hneg : ∫⁻ p in frontier (heatBall p₀ r), heatSphereWeight p₀ r p * (-u p).toENNReal
      ∂(spacetimeSurfaceMeasure N) = 0 := by
    rw [lintegral_congr_ae hzero, lintegral_zero]
  dsimp only [heatSphereMean]
  rw [hneg]
  simp

/-- When the heat sphere weight has nonzero surface integral, the mean of constant `⊤` is `⊤`. -/
theorem heatSphereMean_const_top {N : ℕ} {p₀ : Spacetime N} {r : ℝ}
    (hμ : ∫⁻ p in frontier (heatBall p₀ r), heatSphereWeight p₀ r p
      ∂(spacetimeSurfaceMeasure N) ≠ 0) :
    heatSphereMean p₀ r (fun _ ↦ ⊤) = ⊤ := by
  rw [heatSphereMean_of_nonneg p₀ r (fun _ _ ↦ le_top)]
  have htop : ∫⁻ p in frontier (heatBall p₀ r), heatSphereWeight p₀ r p * (⊤ : EReal).toENNReal
      ∂(spacetimeSurfaceMeasure N) = ⊤ := by
    simp only [EReal.toENNReal_top]
    rw [lintegral_mul_const'' _ (measurable_heatSphereWeight p₀ r).aemeasurable]
    exact ENNReal.mul_top hμ
  rw [htop]
  rfl

/-- When the heat sphere weight has nonzero surface integral, the mean of constant `⊥` is `⊥`. -/
theorem heatSphereMean_const_bot {N : ℕ} {p₀ : Spacetime N} {r : ℝ}
    (hμ : ∫⁻ p in frontier (heatBall p₀ r), heatSphereWeight p₀ r p
      ∂(spacetimeSurfaceMeasure N) ≠ 0) :
    heatSphereMean p₀ r (fun _ ↦ ⊥) = ⊥ := by
  have hpos : ∫⁻ p in frontier (heatBall p₀ r), heatSphereWeight p₀ r p * (⊥ : EReal).toENNReal
      ∂(spacetimeSurfaceMeasure N) = 0 := by
    simp
  have hneg : ∫⁻ p in frontier (heatBall p₀ r), heatSphereWeight p₀ r p * (-(⊥ : EReal)).toENNReal
      ∂(spacetimeSurfaceMeasure N) = ⊤ := by
    simp only [EReal.neg_bot, EReal.toENNReal_top]
    rw [lintegral_mul_const'' _ (measurable_heatSphereWeight p₀ r).aemeasurable]
    exact ENNReal.mul_top hμ
  dsimp only [heatSphereMean]
  rw [hpos, hneg]
  simp

/-- Negation symmetry for `heatSphereMean` whenever at least one of the positive or negative
surface integrals is finite. -/
theorem heatSphereMean_neg {N : ℕ} (p₀ : Spacetime N) (r : ℝ) (u : Spacetime N → EReal)
    (hfin :
      ∫⁻ p in frontier (heatBall p₀ r), heatSphereWeight p₀ r p * (u p).toENNReal
        ∂(spacetimeSurfaceMeasure N) ≠ ⊤ ∨
      ∫⁻ p in frontier (heatBall p₀ r), heatSphereWeight p₀ r p * (-u p).toENNReal
        ∂(spacetimeSurfaceMeasure N) ≠ ⊤) :
    heatSphereMean p₀ r (fun p ↦ -u p) = -heatSphereMean p₀ r u := by
  dsimp only [heatSphereMean]
  set μ : Measure (Spacetime N) :=
    (spacetimeSurfaceMeasure N).restrict (frontier (heatBall p₀ r))
  set a := ∫⁻ p, heatSphereWeight p₀ r p * (u p).toENNReal ∂μ
  set b := ∫⁻ p, heatSphereWeight p₀ r p * (-u p).toENNReal ∂μ
  have hneg_neg : ∫⁻ p, heatSphereWeight p₀ r p * (- -u p).toENNReal ∂μ = a := by
    congr 1
    ext p
    simp
  rw [hneg_neg]
  rcases hfin with ha | hb
  · have h1 : ¬(b = ⊤ ∧ a = ⊤) := fun h ↦ ha h.2
    have h2 : ¬(a = ⊤ ∧ b = ⊤) := fun h ↦ ha h.1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
    by_cases hb' : b = ⊤
    · have ha_ne_top : (a : EReal) ≠ ⊤ := by simpa using ha
      rw [hb', EReal.coe_ennreal_top, EReal.top_sub ha_ne_top, EReal.sub_top, EReal.neg_bot]
    · rw [← EReal.coe_toReal (by simpa using ha) (EReal.coe_ennreal_ne_bot a),
        ← EReal.coe_toReal (by simpa using hb') (EReal.coe_ennreal_ne_bot b)]
      norm_cast
      ring
  · have h1 : ¬(b = ⊤ ∧ a = ⊤) := fun h ↦ hb h.1
    have h2 : ¬(a = ⊤ ∧ b = ⊤) := fun h ↦ hb h.2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
    by_cases ha' : a = ⊤
    · have hb_ne_top : (b : EReal) ≠ ⊤ := by simpa using hb
      rw [ha', EReal.coe_ennreal_top, EReal.sub_top, EReal.top_sub hb_ne_top, EReal.neg_top]
    · rw [← EReal.coe_toReal (by simpa using ha') (EReal.coe_ennreal_ne_bot a),
        ← EReal.coe_toReal (by simpa using hb) (EReal.coe_ennreal_ne_bot b)]
      norm_cast
      ring

/-- Monotonicity of `heatSphereMean` with respect to pointwise order on the heat sphere. -/
theorem heatSphereMean_mono {N : ℕ} (p₀ : Spacetime N) (r : ℝ)
    {u v : Spacetime N → EReal} (huv : ∀ p ∈ frontier (heatBall p₀ r), u p ≤ v p) :
    heatSphereMean p₀ r u ≤ heatSphereMean p₀ r v := by
  dsimp only [heatSphereMean]
  set μ : Measure (Spacetime N) :=
    (spacetimeSurfaceMeasure N).restrict (frontier (heatBall p₀ r))
  set au := ∫⁻ p, heatSphereWeight p₀ r p * (u p).toENNReal ∂μ
  set bu := ∫⁻ p, heatSphereWeight p₀ r p * (-u p).toENNReal ∂μ
  set av := ∫⁻ p, heatSphereWeight p₀ r p * (v p).toENNReal ∂μ
  set bv := ∫⁻ p, heatSphereWeight p₀ r p * (-v p).toENNReal ∂μ
  have ha : au ≤ av := by
    refine lintegral_mono_ae ?_
    exact ae_restrict_of_forall_mem measurableSet_frontier fun p hp ↦
      mul_le_mul_right (EReal.toENNReal_le_toENNReal (huv p hp)) _
  have hb : bv ≤ bu := by
    refine lintegral_mono_ae ?_
    exact ae_restrict_of_forall_mem measurableSet_frontier fun p hp ↦
      mul_le_mul_right (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (huv p hp))) _
  split_ifs with hu hv
  · exact le_rfl
  · have hav : av = ⊤ := top_le_iff.mp (hu.1 ▸ ha)
    have hbv : bv ≠ ⊤ := fun h ↦ hv ⟨hav, h⟩
    rw [hav, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hbv)]
  · exact le_top
  · by_cases hbu : bu = ⊤
    · rw [hbu, EReal.coe_ennreal_top, EReal.sub_top]
      exact bot_le
    · have hbv : bv ≠ ⊤ := ne_top_of_le_ne_top hbu hb
      by_cases hav : av = ⊤
      · rw [hav, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hbv)]
        exact le_top
      · have hau : au ≠ ⊤ := ne_top_of_le_ne_top hav ha
        have ha' : au.toReal ≤ av.toReal := ENNReal.toReal_mono hav ha
        have hb' : bv.toReal ≤ bu.toReal := ENNReal.toReal_mono hbu hb
        rw [← EReal.coe_toReal (by simpa using hau) (EReal.coe_ennreal_ne_bot au),
          ← EReal.coe_toReal (by simpa using hbu) (EReal.coe_ennreal_ne_bot bu),
          ← EReal.coe_toReal (by simpa using hav) (EReal.coe_ennreal_ne_bot av),
          ← EReal.coe_toReal (by simpa using hbv) (EReal.coe_ennreal_ne_bot bv)]
        simp only [EReal.toReal_coe_ennreal]
        exact_mod_cast sub_le_sub ha' hb'

/-! ### Section 3: Hypertemperatures and hypotemperatures -/

/-- A function $f : \alpha \to [-\infty, \infty]$ is lower finite on $Y$ if it never takes the
value $-\infty$ on $Y$. -/
def IsLowerFiniteOn {α : Type*} (Y : Set α) (f : α → EReal) : Prop :=
  ∀ p ∈ Y, f p ≠ ⊥

/-- Characterization of `IsLowerFiniteOn`. -/
@[simp]
theorem isLowerFiniteOn_iff {α : Type*} (Y : Set α) (f : α → EReal) :
    IsLowerFiniteOn Y f ↔ ∀ p ∈ Y, f p ≠ ⊥ := by
  exact Iff.rfl

/-- A function $f : \alpha \to [-\infty, \infty]$ is upper finite on $Y$ if it never takes the
value $+\infty$ on $Y$. -/
def IsUpperFiniteOn {α : Type*} (Y : Set α) (f : α → EReal) : Prop :=
  ∀ p ∈ Y, f p ≠ ⊤

/-- Characterization of `IsUpperFiniteOn`. -/
@[simp]
theorem isUpperFiniteOn_iff {α : Type*} (Y : Set α) (f : α → EReal) :
    IsUpperFiniteOn Y f ↔ ∀ p ∈ Y, f p ≠ ⊤ := by
  exact Iff.rfl

/-- Negation interchanges lower finiteness and upper finiteness. -/
theorem isLowerFiniteOn_neg_iff {α : Type*} (Y : Set α) (f : α → EReal) :
    IsLowerFiniteOn Y (fun p ↦ -f p) ↔ IsUpperFiniteOn Y f := by
  simp [IsLowerFiniteOn, IsUpperFiniteOn]

/-- An extended-real function $f$ on $Y$ is a hypertemperature if it is lower finite and lower
semicontinuous on $Y$ and satisfies the local super-mean-value inequality on arbitrarily small heat
spheres. -/
def IsHypertemperature {N : ℕ} (Y : Set (Spacetime N)) (f : Spacetime N → EReal) : Prop :=
  IsLowerFiniteOn Y f ∧ LowerSemicontinuousOn f Y ∧
  ∀ p ∈ Y, ∀ ε > 0, ∃ r : ℝ, 0 < r ∧ r < ε ∧ closure (heatBall p r) ⊆ Y ∧
    heatSphereMean p r f ≤ f p

/-- Characterization of `IsHypertemperature`. -/
theorem isHypertemperature_iff {N : ℕ} (Y : Set (Spacetime N)) (f : Spacetime N → EReal) :
    IsHypertemperature Y f ↔
      IsLowerFiniteOn Y f ∧ LowerSemicontinuousOn f Y ∧
      ∀ p ∈ Y, ∀ ε > 0, ∃ r : ℝ, 0 < r ∧ r < ε ∧ closure (heatBall p r) ⊆ Y ∧
        heatSphereMean p r f ≤ f p := by
  exact Iff.rfl

/-- An extended-real function $f$ on $Y$ is a hypotemperature if it is upper finite and upper
semicontinuous on $Y$ and satisfies the local sub-mean-value inequality on arbitrarily small heat
spheres. -/
def IsHypotemperature {N : ℕ} (Y : Set (Spacetime N)) (f : Spacetime N → EReal) : Prop :=
  IsUpperFiniteOn Y f ∧ UpperSemicontinuousOn f Y ∧
  ∀ p ∈ Y, ∀ ε > 0, ∃ r : ℝ, 0 < r ∧ r < ε ∧ closure (heatBall p r) ⊆ Y ∧
    f p ≤ heatSphereMean p r f

/-- Characterization of `IsHypotemperature`. -/
theorem isHypotemperature_iff {N : ℕ} (Y : Set (Spacetime N)) (f : Spacetime N → EReal) :
    IsHypotemperature Y f ↔
      IsUpperFiniteOn Y f ∧ UpperSemicontinuousOn f Y ∧
      ∀ p ∈ Y, ∀ ε > 0, ∃ r : ℝ, 0 < r ∧ r < ε ∧ closure (heatBall p r) ⊆ Y ∧
        f p ≤ heatSphereMean p r f := by
  exact Iff.rfl

/-- The constant function $+\infty$ is a hypertemperature on any open spacetime set. -/
theorem isHypertemperature_const_top {N : ℕ} {Y : Set (Spacetime N)} (hY : IsOpen Y) :
    IsHypertemperature Y (fun _ ↦ ⊤) := by
  refine ⟨fun _ _ ↦ top_ne_bot, lowerSemicontinuousOn_const, fun p hp ε hε ↦ ?_⟩
  obtain ⟨r, hr0, hrε, hsub⟩ := exists_closure_heatBall_subset hY hp hε
  exact ⟨r, hr0, hrε, hsub, le_top⟩

/-- The constant function $-\infty$ is a hypotemperature on any open spacetime set. -/
theorem isHypotemperature_const_bot {N : ℕ} {Y : Set (Spacetime N)} (hY : IsOpen Y) :
    IsHypotemperature Y (fun _ ↦ ⊥) := by
  refine ⟨fun _ _ ↦ bot_ne_top, upperSemicontinuousOn_const, fun p hp ε hε ↦ ?_⟩
  obtain ⟨r, hr0, hrε, hsub⟩ := exists_closure_heatBall_subset hY hp hε
  exact ⟨r, hr0, hrε, hsub, bot_le⟩

/-- The finite constant function `(0 : EReal)` is a hypertemperature on any open spacetime set. -/
theorem isHypertemperature_const_zero {N : ℕ} {Y : Set (Spacetime N)} (hY : IsOpen Y) :
    IsHypertemperature Y (fun _ ↦ (0 : EReal)) := by
  refine ⟨fun _ _ ↦ by simp, lowerSemicontinuousOn_const, fun p hp ε hε ↦ ?_⟩
  obtain ⟨r, hr0, hrε, hsub⟩ := exists_closure_heatBall_subset hY hp hε
  exact ⟨r, hr0, hrε, hsub, by simp⟩

/-- The finite constant function `(0 : EReal)` is a hypotemperature on any open spacetime set. -/
theorem isHypotemperature_const_zero {N : ℕ} {Y : Set (Spacetime N)} (hY : IsOpen Y) :
    IsHypotemperature Y (fun _ ↦ (0 : EReal)) := by
  refine ⟨fun _ _ ↦ by simp, upperSemicontinuousOn_const, fun p hp ε hε ↦ ?_⟩
  obtain ⟨r, hr0, hrε, hsub⟩ := exists_closure_heatBall_subset hY hp hε
  exact ⟨r, hr0, hrε, hsub, by simp⟩

/-! ### Section 4: Parabolic boundary classification -/

/-- Open lower half-ball $\{p : \|x - x_0\|^2 + (t - t_0)^2 < r^2,\ t < t_0\}$. -/
def lowerHalfBall {N : ℕ} (p₀ : Spacetime N) (r : ℝ) : Set (Spacetime N) :=
  {p | ‖p.1 - p₀.1‖ ^ 2 + (p.2 - p₀.2) ^ 2 < r ^ 2 ∧ p.2 < p₀.2}

/-- Definitional equality for `lowerHalfBall`. -/
theorem lowerHalfBall_def {N : ℕ} (p₀ : Spacetime N) (r : ℝ) :
    lowerHalfBall p₀ r =
      {p | ‖p.1 - p₀.1‖ ^ 2 + (p.2 - p₀.2) ^ 2 < r ^ 2 ∧ p.2 < p₀.2} := by
  rfl

/-- Membership characterization for `lowerHalfBall`. -/
@[simp]
theorem mem_lowerHalfBall_iff {N : ℕ} {p₀ p : Spacetime N} {r : ℝ} :
    p ∈ lowerHalfBall p₀ r ↔ ‖p.1 - p₀.1‖ ^ 2 + (p.2 - p₀.2) ^ 2 < r ^ 2 ∧ p.2 < p₀.2 := by
  exact Iff.rfl

/-- Open upper half-ball $\{p : \|x - x_0\|^2 + (t - t_0)^2 < r^2,\ t_0 < t\}$. -/
def upperHalfBall {N : ℕ} (p₀ : Spacetime N) (r : ℝ) : Set (Spacetime N) :=
  {p | ‖p.1 - p₀.1‖ ^ 2 + (p.2 - p₀.2) ^ 2 < r ^ 2 ∧ p₀.2 < p.2}

/-- Definitional equality for `upperHalfBall`. -/
theorem upperHalfBall_def {N : ℕ} (p₀ : Spacetime N) (r : ℝ) :
    upperHalfBall p₀ r =
      {p | ‖p.1 - p₀.1‖ ^ 2 + (p.2 - p₀.2) ^ 2 < r ^ 2 ∧ p₀.2 < p.2} := by
  rfl

/-- Membership characterization for `upperHalfBall`. -/
@[simp]
theorem mem_upperHalfBall_iff {N : ℕ} {p₀ p : Spacetime N} {r : ℝ} :
    p ∈ upperHalfBall p₀ r ↔ ‖p.1 - p₀.1‖ ^ 2 + (p.2 - p₀.2) ^ 2 < r ^ 2 ∧ p₀.2 < p.2 := by
  exact Iff.rfl

/-- Monotonicity of `upperHalfBall` in the radius. -/
theorem upperHalfBall_subset_upperHalfBall {N : ℕ} (p₀ : Spacetime N) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    upperHalfBall p₀ r₁ ⊆ upperHalfBall p₀ r₂ := by
  intro p hp
  rw [mem_upperHalfBall_iff] at hp ⊢
  exact ⟨lt_of_lt_of_le hp.1 (by nlinarith), hp.2⟩

/-- The boundary of a spacetime set $Y$ in the one-point compactification
`OnePoint (Spacetime N)`. -/
def onePointBoundary {N : ℕ} (Y : Set (Spacetime N)) : Set (OnePoint (Spacetime N)) :=
  frontier ((OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' Y)

/-- Definitional equality for `onePointBoundary`. -/
theorem onePointBoundary_def {N : ℕ} (Y : Set (Spacetime N)) :
    onePointBoundary Y =
      frontier ((OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' Y) := by
  rfl

/-- A finite spacetime point lies in `onePointBoundary Y` if and only if it lies in `frontier Y`.
-/
theorem some_mem_onePointBoundary_iff {N : ℕ} {Y : Set (Spacetime N)} {p₀ : Spacetime N} :
    (OnePoint.some p₀ : OnePoint (Spacetime N)) ∈ onePointBoundary Y ↔ p₀ ∈ frontier Y := by
  have hEmb : Topology.IsOpenEmbedding (OnePoint.some : Spacetime N → OnePoint (Spacetime N)) :=
    OnePoint.isOpenEmbedding_coe
  rw [onePointBoundary, frontier, frontier]
  constructor
  · rintro ⟨hcl, hni⟩
    refine ⟨?_, ?_⟩
    · rw [hEmb.isInducing.closure_eq_preimage_closure_image]
      exact hcl
    · intro hi
      have hopen : IsOpen ((OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' interior Y) :=
        OnePoint.isOpen_image_coe.mpr isOpen_interior
      have hsub : (OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' interior Y ⊆
          (OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' Y :=
        Set.image_mono interior_subset
      exact hni (interior_maximal hsub hopen (Set.mem_image_of_mem _ hi))
  · rintro ⟨hcl, hni⟩
    refine ⟨?_, ?_⟩
    · exact image_closure_subset_closure_image hEmb.continuous (Set.mem_image_of_mem _ hcl)
    · intro hi
      have hopen : IsOpen ((OnePoint.some : Spacetime N → OnePoint (Spacetime N)) ⁻¹'
          interior ((OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' Y)) :=
        isOpen_interior.preimage OnePoint.continuous_coe
      have hsub : (OnePoint.some : Spacetime N → OnePoint (Spacetime N)) ⁻¹'
          interior ((OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' Y) ⊆ Y := by
        intro p hp
        rcases interior_subset hp with ⟨q, hqY, hqp⟩
        exact OnePoint.coe_injective hqp ▸ hqY
      exact hni (interior_maximal hsub hopen hi)

/-- Normal boundary points of $Y$: either the point at infinity, or a finite boundary point whose
arbitrarily small lower half-balls meet $Y^c$. -/
def normalBoundary {N : ℕ} (Y : Set (Spacetime N)) : Set (OnePoint (Spacetime N)) :=
  {q ∈ onePointBoundary Y |
    q.elim True (fun p₀ ↦ ∀ r > 0, (lowerHalfBall p₀ r \ Y).Nonempty)}

/-- Characterization of membership in `normalBoundary`. -/
theorem mem_normalBoundary_iff {N : ℕ} {Y : Set (Spacetime N)} {q : OnePoint (Spacetime N)} :
    q ∈ normalBoundary Y ↔
      q ∈ onePointBoundary Y ∧
        q.elim True (fun p₀ ↦ ∀ r > 0, (lowerHalfBall p₀ r \ Y).Nonempty) := by
  exact Iff.rfl

/-- Characterization of the point at infinity belonging to `normalBoundary`. -/
@[simp]
theorem infty_mem_normalBoundary_iff {N : ℕ} {Y : Set (Spacetime N)} :
    (OnePoint.infty : OnePoint (Spacetime N)) ∈ normalBoundary Y ↔
      (OnePoint.infty : OnePoint (Spacetime N)) ∈ onePointBoundary Y := by
  simp [mem_normalBoundary_iff]

/-- Characterization of a finite spacetime point belonging to `normalBoundary`. -/
@[simp]
theorem some_mem_normalBoundary_iff {N : ℕ} {Y : Set (Spacetime N)} {p₀ : Spacetime N} :
    (OnePoint.some p₀ : OnePoint (Spacetime N)) ∈ normalBoundary Y ↔
      (OnePoint.some p₀ : OnePoint (Spacetime N)) ∈ onePointBoundary Y ∧
        ∀ r > 0, (lowerHalfBall p₀ r \ Y).Nonempty := by
  simp [mem_normalBoundary_iff]

/-- Singular boundary points of $Y$: finite boundary points having a lower half-ball inside $Y$
and a smaller upper half-ball disjoint from $Y$. -/
def singularBoundary {N : ℕ} (Y : Set (Spacetime N)) : Set (OnePoint (Spacetime N)) :=
  {q ∈ onePointBoundary Y |
    q.elim False (fun p₀ ↦ ∃ r₀ > 0, lowerHalfBall p₀ r₀ ⊆ Y ∧
      ∃ r₁ > 0, r₁ < r₀ ∧ Disjoint (upperHalfBall p₀ r₁) Y)}

/-- Characterization of membership in `singularBoundary`. -/
theorem mem_singularBoundary_iff {N : ℕ} {Y : Set (Spacetime N)} {q : OnePoint (Spacetime N)} :
    q ∈ singularBoundary Y ↔
      q ∈ onePointBoundary Y ∧
        q.elim False (fun p₀ ↦ ∃ r₀ > 0, lowerHalfBall p₀ r₀ ⊆ Y ∧
          ∃ r₁ > 0, r₁ < r₀ ∧ Disjoint (upperHalfBall p₀ r₁) Y) := by
  exact Iff.rfl

/-- The point at infinity never belongs to `singularBoundary`. -/
@[simp]
theorem infty_notMem_singularBoundary {N : ℕ} {Y : Set (Spacetime N)} :
    (OnePoint.infty : OnePoint (Spacetime N)) ∉ singularBoundary Y := by
  simp [mem_singularBoundary_iff]

/-- Characterization of a finite spacetime point belonging to `singularBoundary`. -/
@[simp]
theorem some_mem_singularBoundary_iff {N : ℕ} {Y : Set (Spacetime N)} {p₀ : Spacetime N} :
    (OnePoint.some p₀ : OnePoint (Spacetime N)) ∈ singularBoundary Y ↔
      (OnePoint.some p₀ : OnePoint (Spacetime N)) ∈ onePointBoundary Y ∧
        ∃ r₀ > 0, lowerHalfBall p₀ r₀ ⊆ Y ∧
          ∃ r₁ > 0, r₁ < r₀ ∧ Disjoint (upperHalfBall p₀ r₁) Y := by
  simp [mem_singularBoundary_iff]

/-- Semi-singular boundary points of $Y$: finite boundary points having a lower half-ball inside
$Y$ while every upper half-ball still meets $Y$. -/
def semiSingularBoundary {N : ℕ} (Y : Set (Spacetime N)) : Set (OnePoint (Spacetime N)) :=
  {q ∈ onePointBoundary Y |
    q.elim False (fun p₀ ↦ (∃ r₀ > 0, lowerHalfBall p₀ r₀ ⊆ Y) ∧
      ∀ r > 0, (upperHalfBall p₀ r ∩ Y).Nonempty)}

/-- Characterization of membership in `semiSingularBoundary`. -/
theorem mem_semiSingularBoundary_iff {N : ℕ} {Y : Set (Spacetime N)}
    {q : OnePoint (Spacetime N)} :
    q ∈ semiSingularBoundary Y ↔
      q ∈ onePointBoundary Y ∧
        q.elim False (fun p₀ ↦ (∃ r₀ > 0, lowerHalfBall p₀ r₀ ⊆ Y) ∧
          ∀ r > 0, (upperHalfBall p₀ r ∩ Y).Nonempty) := by
  exact Iff.rfl

/-- The point at infinity never belongs to `semiSingularBoundary`. -/
@[simp]
theorem infty_notMem_semiSingularBoundary {N : ℕ} {Y : Set (Spacetime N)} :
    (OnePoint.infty : OnePoint (Spacetime N)) ∉ semiSingularBoundary Y := by
  simp [mem_semiSingularBoundary_iff]

/-- Characterization of a finite spacetime point belonging to `semiSingularBoundary`. -/
@[simp]
theorem some_mem_semiSingularBoundary_iff {N : ℕ} {Y : Set (Spacetime N)} {p₀ : Spacetime N} :
    (OnePoint.some p₀ : OnePoint (Spacetime N)) ∈ semiSingularBoundary Y ↔
      (OnePoint.some p₀ : OnePoint (Spacetime N)) ∈ onePointBoundary Y ∧
        (∃ r₀ > 0, lowerHalfBall p₀ r₀ ⊆ Y) ∧
          ∀ r > 0, (upperHalfBall p₀ r ∩ Y).Nonempty := by
  simp [mem_semiSingularBoundary_iff]

/-- The essential parabolic boundary of $Y$, consisting of normal and semi-singular boundary
points. -/
def essentialBoundary {N : ℕ} (Y : Set (Spacetime N)) : Set (OnePoint (Spacetime N)) :=
  normalBoundary Y ∪ semiSingularBoundary Y

/-- Definitional equality for `essentialBoundary`. -/
theorem essentialBoundary_def {N : ℕ} (Y : Set (Spacetime N)) :
    essentialBoundary Y = normalBoundary Y ∪ semiSingularBoundary Y := by
  rfl

/-- Membership characterization for `essentialBoundary`. -/
@[simp]
theorem mem_essentialBoundary_iff {N : ℕ} {Y : Set (Spacetime N)}
    {q : OnePoint (Spacetime N)} :
    q ∈ essentialBoundary Y ↔ q ∈ normalBoundary Y ∨ q ∈ semiSingularBoundary Y := by
  exact Iff.rfl

/-- The normal and semi-singular parts of the parabolic boundary are disjoint. -/
theorem disjoint_normalBoundary_semiSingularBoundary {N : ℕ} (Y : Set (Spacetime N)) :
    Disjoint (normalBoundary Y) (semiSingularBoundary Y) := by
  rw [Set.disjoint_left]
  intro q hnorm hsemi
  cases q with
  | infty => exact infty_notMem_semiSingularBoundary hsemi
  | coe p₀ =>
    rw [some_mem_normalBoundary_iff] at hnorm
    rw [some_mem_semiSingularBoundary_iff] at hsemi
    rcases hsemi.2.1 with ⟨r₀, hr₀, hsub⟩
    rcases hnorm.2 r₀ hr₀ with ⟨p, hp_ball, hp_notY⟩
    exact hp_notY (hsub hp_ball)

/-- The essential boundary and singular boundary are disjoint. -/
theorem disjoint_essentialBoundary_singularBoundary {N : ℕ} (Y : Set (Spacetime N)) :
    Disjoint (essentialBoundary Y) (singularBoundary Y) := by
  rw [Set.disjoint_left]
  intro q hess hsing
  cases q with
  | infty => exact infty_notMem_singularBoundary hsing
  | coe p₀ =>
    rw [some_mem_singularBoundary_iff] at hsing
    rcases hsing.2 with ⟨r₀, hr₀, hsub, r₁, hr₁, _, hdisj⟩
    rcases hess with hnorm | hsemi
    · rw [some_mem_normalBoundary_iff] at hnorm
      rcases hnorm.2 r₀ hr₀ with ⟨p, hp_ball, hp_notY⟩
      exact hp_notY (hsub hp_ball)
    · rw [some_mem_semiSingularBoundary_iff] at hsemi
      rcases hsemi.2.2 r₁ hr₁ with ⟨p, hp_ball, hp_Y⟩
      exact Set.disjoint_left.mp hdisj hp_ball hp_Y

/-- The essential boundary and singular boundary partition `onePointBoundary Y`. -/
theorem essentialBoundary_union_singularBoundary_eq {N : ℕ} (Y : Set (Spacetime N)) :
    essentialBoundary Y ∪ singularBoundary Y = onePointBoundary Y := by
  ext q
  constructor
  · rintro ((h | h) | h) <;> exact h.1
  · intro hq
    cases q with
    | infty =>
      exact Or.inl (Or.inl (infty_mem_normalBoundary_iff.mpr hq))
    | coe p₀ =>
      by_cases hlow : ∀ r > 0, (lowerHalfBall p₀ r \ Y).Nonempty
      · exact Or.inl (Or.inl (some_mem_normalBoundary_iff.mpr ⟨hq, hlow⟩))
      · push Not at hlow
        rcases hlow with ⟨r₀, hr₀, hlow_empty⟩
        have hlow_sub : lowerHalfBall p₀ r₀ ⊆ Y := by
          intro p hp
          by_contra hnotY
          exact Set.notMem_empty p (hlow_empty ▸ ⟨hp, hnotY⟩)
        by_cases hup : ∀ r > 0, (upperHalfBall p₀ r ∩ Y).Nonempty
        · exact Or.inl (Or.inr (some_mem_semiSingularBoundary_iff.mpr ⟨hq, ⟨r₀, hr₀, hlow_sub⟩,
            hup⟩))
        · push Not at hup
          rcases hup with ⟨r, hr, hup_empty⟩
          let r₁ : ℝ := min r (r₀ / 2)
          have hr₁_pos : 0 < r₁ := lt_min hr (half_pos hr₀)
          have hr₁_lt : r₁ < r₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀)
          have hdisj : Disjoint (upperHalfBall p₀ r₁) Y := by
            rw [Set.disjoint_left]
            intro p hp hpY
            have hp_r : p ∈ upperHalfBall p₀ r :=
              upperHalfBall_subset_upperHalfBall p₀ hr₁_pos.le (min_le_left _ _) hp
            exact Set.notMem_empty p (hup_empty ▸ ⟨hp_r, hpY⟩)
          exact Or.inr (some_mem_singularBoundary_iff.mpr
            ⟨hq, r₀, hr₀, hlow_sub, r₁, hr₁_pos, hr₁_lt, hdisj⟩)

/-! ### Section 5: Parabolic PWB solutions, resolutivity, regularity, and parabolic measure -/

/-- Boundary convergence of a function $u : Y \to \mathbb{R}$ to boundary data $f$ at an essential
boundary point $q$: unrestricted limit along $Y$ at normal boundary points, and future limit
($t > t_0$) along $Y$ at semi-singular boundary points. -/
def ConvergesAtEssentialBoundary {N : ℕ} (Y : Set (Spacetime N))
    (u : Spacetime N → ℝ) (f : OnePoint (Spacetime N) → ℝ)
    (q : OnePoint (Spacetime N)) : Prop :=
  (q ∈ normalBoundary Y ∧
    Tendsto u
      (comap (OnePoint.some : Spacetime N → OnePoint (Spacetime N))
        (nhdsWithin q ((OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' Y)))
      (nhds (f q))) ∨
  (∃ p₀ : Spacetime N, q = OnePoint.some p₀ ∧ q ∈ semiSingularBoundary Y ∧
    Tendsto u (nhdsWithin p₀ {p ∈ Y | p₀.2 < p.2}) (nhds (f q)))

/-- Characterization of `ConvergesAtEssentialBoundary`. -/
theorem convergesAtEssentialBoundary_iff {N : ℕ} {Y : Set (Spacetime N)}
    {u : Spacetime N → ℝ} {f : OnePoint (Spacetime N) → ℝ} {q : OnePoint (Spacetime N)} :
    ConvergesAtEssentialBoundary Y u f q ↔
      (q ∈ normalBoundary Y ∧
        Tendsto u
          (comap (OnePoint.some : Spacetime N → OnePoint (Spacetime N))
            (nhdsWithin q ((OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' Y)))
          (nhds (f q))) ∨
      (∃ p₀ : Spacetime N, q = OnePoint.some p₀ ∧ q ∈ semiSingularBoundary Y ∧
        Tendsto u (nhdsWithin p₀ {p ∈ Y | p₀.2 < p.2}) (nhds (f q))) := by
  exact Iff.rfl

/-- At a normal boundary point, `ConvergesAtEssentialBoundary` is unrestricted convergence along
$Y$. -/
theorem convergesAtEssentialBoundary_iff_of_mem_normalBoundary {N : ℕ} {Y : Set (Spacetime N)}
    {u : Spacetime N → ℝ} {f : OnePoint (Spacetime N) → ℝ} {q : OnePoint (Spacetime N)}
    (hq : q ∈ normalBoundary Y) :
    ConvergesAtEssentialBoundary Y u f q ↔
      Tendsto u
        (comap (OnePoint.some : Spacetime N → OnePoint (Spacetime N))
          (nhdsWithin q ((OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' Y)))
        (nhds (f q)) := by
  rw [convergesAtEssentialBoundary_iff]
  have hnot : q ∉ semiSingularBoundary Y :=
    Set.disjoint_left.mp (disjoint_normalBoundary_semiSingularBoundary Y) hq
  constructor
  · rintro (⟨_, ht⟩ | ⟨_, _, hsemi, _⟩)
    · exact ht
    · exact False.elim (hnot hsemi)
  · intro ht
    exact Or.inl ⟨hq, ht⟩

/-- At a semi-singular boundary point, `ConvergesAtEssentialBoundary` is future convergence along
$Y$. -/
theorem convergesAtEssentialBoundary_iff_of_mem_semiSingularBoundary {N : ℕ}
    {Y : Set (Spacetime N)} {u : Spacetime N → ℝ} {f : OnePoint (Spacetime N) → ℝ}
    {p₀ : Spacetime N}
    (hq : (OnePoint.some p₀ : OnePoint (Spacetime N)) ∈ semiSingularBoundary Y) :
    ConvergesAtEssentialBoundary Y u f (OnePoint.some p₀) ↔
      Tendsto u (nhdsWithin p₀ {p ∈ Y | p₀.2 < p.2}) (nhds (f (OnePoint.some p₀))) := by
  rw [convergesAtEssentialBoundary_iff]
  have hnot : (OnePoint.some p₀ : OnePoint (Spacetime N)) ∉ normalBoundary Y :=
    Set.disjoint_right.mp (disjoint_normalBoundary_semiSingularBoundary Y) hq
  constructor
  · rintro (⟨hnorm, _⟩ | ⟨p₁, hp, _, ht⟩)
    · exact False.elim (hnot hnorm)
    · have heq : p₀ = p₁ := OnePoint.coe_injective hp
      subst heq
      exact ht
  · intro ht
    exact Or.inr ⟨p₀, rfl, hq, ht⟩

/-- Convergence at an essential boundary point implies membership in `essentialBoundary Y`. -/
theorem ConvergesAtEssentialBoundary.mem_essentialBoundary {N : ℕ} {Y : Set (Spacetime N)}
    {u : Spacetime N → ℝ} {f : OnePoint (Spacetime N) → ℝ} {q : OnePoint (Spacetime N)}
    (h : ConvergesAtEssentialBoundary Y u f q) :
    q ∈ essentialBoundary Y := by
  rw [convergesAtEssentialBoundary_iff] at h
  rcases h with ⟨hnorm, _⟩ | ⟨_, _, hsemi, _⟩
  · exact Or.inl hnorm
  · exact Or.inr hsemi

/-- The parabolic Perron–Wiener–Brelot upper class $\mathfrak{U}_f(Y)$ of bounded-below
hypertemperatures on $Y$ dominating $f$ in the $\liminf$ sense on the essential boundary. -/
def pwbUpperClass {N : ℕ} (Y : Set (Spacetime N))
    (f : OnePoint (Spacetime N) → EReal) : Set (Spacetime N → EReal) :=
  {w | IsHypertemperature Y w ∧
    (∃ M : ℝ, ∀ p ∈ Y, (M : EReal) ≤ w p) ∧
    (∀ q ∈ normalBoundary Y,
      f q ≤ liminf w
        (comap (OnePoint.some : Spacetime N → OnePoint (Spacetime N))
          (nhdsWithin q ((OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' Y)))) ∧
    (∀ p₀ : Spacetime N, (OnePoint.some p₀ : OnePoint (Spacetime N)) ∈ semiSingularBoundary Y →
      f (OnePoint.some p₀) ≤ liminf w (nhdsWithin p₀ {p ∈ Y | p₀.2 < p.2}))}

/-- Membership characterization for `pwbUpperClass`. -/
theorem mem_pwbUpperClass_iff {N : ℕ} {Y : Set (Spacetime N)}
    {f : OnePoint (Spacetime N) → EReal} {w : Spacetime N → EReal} :
    w ∈ pwbUpperClass Y f ↔
      IsHypertemperature Y w ∧
      (∃ M : ℝ, ∀ p ∈ Y, (M : EReal) ≤ w p) ∧
      (∀ q ∈ normalBoundary Y,
        f q ≤ liminf w
          (comap (OnePoint.some : Spacetime N → OnePoint (Spacetime N))
            (nhdsWithin q ((OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' Y)))) ∧
      (∀ p₀ : Spacetime N,
        (OnePoint.some p₀ : OnePoint (Spacetime N)) ∈ semiSingularBoundary Y →
        f (OnePoint.some p₀) ≤ liminf w (nhdsWithin p₀ {p ∈ Y | p₀.2 < p.2})) := by
  exact Iff.rfl

/-- The parabolic Perron–Wiener–Brelot lower class $\mathfrak{L}_f(Y)$ of bounded-above
hypotemperatures on $Y$ dominated by $f$ in the $\limsup$ sense on the essential boundary. -/
def pwbLowerClass {N : ℕ} (Y : Set (Spacetime N))
    (f : OnePoint (Spacetime N) → EReal) : Set (Spacetime N → EReal) :=
  {w | IsHypotemperature Y w ∧
    (∃ M : ℝ, ∀ p ∈ Y, w p ≤ (M : EReal)) ∧
    (∀ q ∈ normalBoundary Y,
      limsup w
        (comap (OnePoint.some : Spacetime N → OnePoint (Spacetime N))
          (nhdsWithin q ((OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' Y))) ≤
            f q) ∧
    (∀ p₀ : Spacetime N, (OnePoint.some p₀ : OnePoint (Spacetime N)) ∈ semiSingularBoundary Y →
      limsup w (nhdsWithin p₀ {p ∈ Y | p₀.2 < p.2}) ≤ f (OnePoint.some p₀))}

/-- Membership characterization for `pwbLowerClass`. -/
theorem mem_pwbLowerClass_iff {N : ℕ} {Y : Set (Spacetime N)}
    {f : OnePoint (Spacetime N) → EReal} {w : Spacetime N → EReal} :
    w ∈ pwbLowerClass Y f ↔
      IsHypotemperature Y w ∧
      (∃ M : ℝ, ∀ p ∈ Y, w p ≤ (M : EReal)) ∧
      (∀ q ∈ normalBoundary Y,
        limsup w
          (comap (OnePoint.some : Spacetime N → OnePoint (Spacetime N))
            (nhdsWithin q ((OnePoint.some : Spacetime N → OnePoint (Spacetime N)) '' Y))) ≤
              f q) ∧
      (∀ p₀ : Spacetime N,
        (OnePoint.some p₀ : OnePoint (Spacetime N)) ∈ semiSingularBoundary Y →
        limsup w (nhdsWithin p₀ {p ∈ Y | p₀.2 < p.2}) ≤ f (OnePoint.some p₀)) := by
  exact Iff.rfl

/-- The upper PWB solution $\overline{H}_f^Y$. -/
noncomputable def pwbUpperSoln {N : ℕ} (Y : Set (Spacetime N))
    (f : OnePoint (Spacetime N) → EReal) (p : Spacetime N) : EReal :=
  sInf {v : EReal | ∃ w ∈ pwbUpperClass Y f, w p = v}

/-- Definitional equality for `pwbUpperSoln`. -/
theorem pwbUpperSoln_def {N : ℕ} (Y : Set (Spacetime N))
    (f : OnePoint (Spacetime N) → EReal) :
    pwbUpperSoln Y f = fun p ↦ sInf {v : EReal | ∃ w ∈ pwbUpperClass Y f, w p = v} := by
  rfl

/-- Pointwise evaluation of `pwbUpperSoln`. -/
@[simp]
theorem pwbUpperSoln_apply {N : ℕ} (Y : Set (Spacetime N))
    (f : OnePoint (Spacetime N) → EReal) (p : Spacetime N) :
    pwbUpperSoln Y f p = sInf {v : EReal | ∃ w ∈ pwbUpperClass Y f, w p = v} := by
  rfl

/-- The lower PWB solution $\underline{H}_f^Y$. -/
noncomputable def pwbLowerSoln {N : ℕ} (Y : Set (Spacetime N))
    (f : OnePoint (Spacetime N) → EReal) (p : Spacetime N) : EReal :=
  sSup {v : EReal | ∃ w ∈ pwbLowerClass Y f, w p = v}

/-- Definitional equality for `pwbLowerSoln`. -/
theorem pwbLowerSoln_def {N : ℕ} (Y : Set (Spacetime N))
    (f : OnePoint (Spacetime N) → EReal) :
    pwbLowerSoln Y f = fun p ↦ sSup {v : EReal | ∃ w ∈ pwbLowerClass Y f, w p = v} := by
  rfl

/-- Pointwise evaluation of `pwbLowerSoln`. -/
@[simp]
theorem pwbLowerSoln_apply {N : ℕ} (Y : Set (Spacetime N))
    (f : OnePoint (Spacetime N) → EReal) (p : Spacetime N) :
    pwbLowerSoln Y f p = sSup {v : EReal | ∃ w ∈ pwbLowerClass Y f, w p = v} := by
  rfl

/-- Monotonicity of `pwbUpperSoln` with respect to boundary data on the essential boundary. -/
theorem pwbUpperSoln_mono {N : ℕ} (Y : Set (Spacetime N))
    {f g : OnePoint (Spacetime N) → EReal}
    (hfg : ∀ q ∈ essentialBoundary Y, f q ≤ g q) (p : Spacetime N) :
    pwbUpperSoln Y f p ≤ pwbUpperSoln Y g p := by
  refine sInf_le_sInf ?_
  rintro v ⟨w, hw, rfl⟩
  refine ⟨w, ⟨hw.1, hw.2.1, ?_, ?_⟩, rfl⟩
  · intro q hq
    exact (hfg q (Or.inl hq)).trans (hw.2.2.1 q hq)
  · intro p₀ hp₀
    exact (hfg (OnePoint.some p₀) (Or.inr hp₀)).trans (hw.2.2.2 p₀ hp₀)

/-- Monotonicity of `pwbLowerSoln` with respect to boundary data on the essential boundary. -/
theorem pwbLowerSoln_mono {N : ℕ} (Y : Set (Spacetime N))
    {f g : OnePoint (Spacetime N) → EReal}
    (hfg : ∀ q ∈ essentialBoundary Y, f q ≤ g q) (p : Spacetime N) :
    pwbLowerSoln Y f p ≤ pwbLowerSoln Y g p := by
  refine sSup_le_sSup ?_
  rintro v ⟨w, hw, rfl⟩
  refine ⟨w, ⟨hw.1, hw.2.1, ?_, ?_⟩, rfl⟩
  · intro q hq
    exact (hw.2.2.1 q hq).trans (hfg q (Or.inl hq))
  · intro p₀ hp₀
    exact (hw.2.2.2 p₀ hp₀).trans (hfg (OnePoint.some p₀) (Or.inr hp₀))

/-- A boundary function $f$ is resolutive for $Y$ if the upper and lower PWB solutions agree and
are finite on $Y$, and the resulting real-valued function is parabolically $C^{2,1}$ on $Y$. -/
def IsResolutive {N : ℕ} (Y : Set (Spacetime N)) (f : OnePoint (Spacetime N) → EReal) : Prop :=
  (∀ p ∈ Y, pwbUpperSoln Y f p = pwbLowerSoln Y f p ∧
    pwbUpperSoln Y f p ≠ ⊤ ∧ pwbUpperSoln Y f p ≠ ⊥) ∧
  IsParabolicC21 Y (fun p ↦ (pwbUpperSoln Y f p).toReal)

/-- Characterization of `IsResolutive`. -/
theorem isResolutive_iff {N : ℕ} (Y : Set (Spacetime N)) (f : OnePoint (Spacetime N) → EReal) :
    IsResolutive Y f ↔
      (∀ p ∈ Y, pwbUpperSoln Y f p = pwbLowerSoln Y f p ∧
        pwbUpperSoln Y f p ≠ ⊤ ∧ pwbUpperSoln Y f p ≠ ⊥) ∧
      IsParabolicC21 Y (fun p ↦ (pwbUpperSoln Y f p).toReal) := by
  exact Iff.rfl

/-- The real-valued PWB solution $H_f^Y(p) = (\overline{H}_f^Y(p)).\mathrm{toReal}$. -/
noncomputable def pwbSolution {N : ℕ} (Y : Set (Spacetime N))
    (f : OnePoint (Spacetime N) → EReal) (p : Spacetime N) : ℝ :=
  (pwbUpperSoln Y f p).toReal

/-- Unapplied definitional equality for `pwbSolution`. -/
theorem pwbSolution_def {N : ℕ} (Y : Set (Spacetime N))
    (f : OnePoint (Spacetime N) → EReal) :
    pwbSolution Y f = fun p ↦ (pwbUpperSoln Y f p).toReal := by
  rfl

/-- Pointwise evaluation of `pwbSolution`. -/
@[simp]
theorem pwbSolution_apply {N : ℕ} (Y : Set (Spacetime N))
    (f : OnePoint (Spacetime N) → EReal) (p : Spacetime N) :
    pwbSolution Y f p = (pwbUpperSoln Y f p).toReal := by
  rfl

/-- An essential boundary point $q$ is regular for the parabolic Dirichlet problem on $Y$ if for
every continuous boundary datum $g$ on $\partial_\infty Y$, the PWB solution converges to $g(q)$
at $q$. -/
def IsRegularBoundaryPoint {N : ℕ} (Y : Set (Spacetime N))
    (q : OnePoint (Spacetime N)) : Prop :=
  q ∈ essentialBoundary Y ∧
  ∀ g : OnePoint (Spacetime N) → ℝ, ContinuousOn g (onePointBoundary Y) →
    ConvergesAtEssentialBoundary Y (pwbSolution Y (fun x ↦ (g x : EReal))) g q

/-- Characterization of `IsRegularBoundaryPoint`. -/
theorem isRegularBoundaryPoint_iff {N : ℕ} (Y : Set (Spacetime N))
    (q : OnePoint (Spacetime N)) :
    IsRegularBoundaryPoint Y q ↔
      q ∈ essentialBoundary Y ∧
      ∀ g : OnePoint (Spacetime N) → ℝ, ContinuousOn g (onePointBoundary Y) →
        ConvergesAtEssentialBoundary Y (pwbSolution Y (fun x ↦ (g x : EReal))) g q := by
  exact Iff.rfl

/-- A probability measure $\omega$ on `OnePoint (Spacetime N)` is the parabolic measure of $Y$ at
$p$ if it is supported on the essential boundary and represents the PWB solution on continuous
boundary data. -/
def IsParabolicMeasure {N : ℕ} (m : MeasurableSpace (OnePoint (Spacetime N)))
    (Y : Set (Spacetime N)) (p : Spacetime N)
    (ω : @Measure (OnePoint (Spacetime N)) m) : Prop :=
  @IsProbabilityMeasure (OnePoint (Spacetime N)) m ω ∧
  ω (essentialBoundary Y)ᶜ = 0 ∧
  ∀ g : OnePoint (Spacetime N) → ℝ, ContinuousOn g (onePointBoundary Y) →
    pwbSolution Y (fun x ↦ (g x : EReal)) p = ∫ x, g x ∂ω

/-- Characterization of `IsParabolicMeasure`. -/
theorem isParabolicMeasure_iff {N : ℕ} (m : MeasurableSpace (OnePoint (Spacetime N)))
    (Y : Set (Spacetime N)) (p : Spacetime N)
    (ω : @Measure (OnePoint (Spacetime N)) m) :
    IsParabolicMeasure m Y p ω ↔
      @IsProbabilityMeasure (OnePoint (Spacetime N)) m ω ∧
      ω (essentialBoundary Y)ᶜ = 0 ∧
      ∀ g : OnePoint (Spacetime N) → ℝ, ContinuousOn g (onePointBoundary Y) →
        pwbSolution Y (fun x ↦ (g x : EReal)) p = ∫ x, g x ∂ω := by
  exact Iff.rfl

/-- A boundary function $f$ is parabolically integrable with respect to a family of parabolic
measures $\omega$ on $Y$ if it is $\omega(p)$-integrable for every $p \in Y$. -/
def IsParabolicallyIntegrable {N : ℕ} (m : MeasurableSpace (OnePoint (Spacetime N)))
    (Y : Set (Spacetime N))
    (ω : Spacetime N → @Measure (OnePoint (Spacetime N)) m)
    (f : OnePoint (Spacetime N) → ℝ) : Prop :=
  ∀ p ∈ Y, Integrable f (ω p)

/-- Characterization of `IsParabolicallyIntegrable`. -/
@[simp]
theorem isParabolicallyIntegrable_iff {N : ℕ} (m : MeasurableSpace (OnePoint (Spacetime N)))
    (Y : Set (Spacetime N))
    (ω : Spacetime N → @Measure (OnePoint (Spacetime N)) m)
    (f : OnePoint (Spacetime N) → ℝ) :
    IsParabolicallyIntegrable m Y ω f ↔
      ∀ p ∈ Y, Integrable f (ω p) := by
  exact Iff.rfl

/-! ### Section 6: Heat content and heat zeta functions -/

/-- Heat content of a temperature $u$ over a spatial region $F \subseteq \mathbb{R}^N$ at time
$t$. -/
noncomputable def heatContent {N : ℕ} (u : Spacetime N → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) : ℝ :=
  ∫ x in F, u (x, t)

/-- Unapplied definitional equality for `heatContent`. -/
theorem heatContent_def {N : ℕ} (u : Spacetime N → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin N))) :
    heatContent u F = fun t ↦ ∫ x in F, u (x, t) := by
  rfl

/-- Pointwise evaluation of `heatContent`. -/
@[simp]
theorem heatContent_apply {N : ℕ} (u : Spacetime N → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) :
    heatContent u F t = ∫ x in F, u (x, t) := by
  rfl

/-- Total heat content of a temperature $u$ on a spatial domain $\Omega$ at time $t$. -/
noncomputable def totalHeatContent {N : ℕ} (u : Spacetime N → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) : ℝ :=
  heatContent u Ω t

/-- Unapplied definitional equality for `totalHeatContent`. -/
theorem totalHeatContent_def {N : ℕ} (u : Spacetime N → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    totalHeatContent u Ω = heatContent u Ω := by
  rfl

/-- Pointwise evaluation of `totalHeatContent`. -/
@[simp]
theorem totalHeatContent_apply {N : ℕ} (u : Spacetime N → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) :
    totalHeatContent u Ω t = heatContent u Ω t := by
  rfl

/-- Remainder in a finite spatial decomposition of a heat content functional $E$. -/
noncomputable def heatDecompRemainder {N : ℕ} {ι : Type*} [Fintype ι]
    (E : Set (EuclideanSpace ℝ (Fin N)) → ℝ → ℝ)
    (w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) : ℝ :=
  E Ω t - ∑ i : ι, E (w i '' Ω) t

/-- Unapplied definitional equality for `heatDecompRemainder`. -/
theorem heatDecompRemainder_def {N : ℕ} {ι : Type*} [Fintype ι]
    (E : Set (EuclideanSpace ℝ (Fin N)) → ℝ → ℝ)
    (w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    heatDecompRemainder E w Ω = fun t ↦ E Ω t - ∑ i : ι, E (w i '' Ω) t := by
  rfl

/-- Pointwise evaluation of `heatDecompRemainder`. -/
@[simp]
theorem heatDecompRemainder_apply {N : ℕ} {ι : Type*} [Fintype ι]
    (E : Set (EuclideanSpace ℝ (Fin N)) → ℝ → ℝ)
    (w : ι → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (t : ℝ) :
    heatDecompRemainder E w Ω t = E Ω t - ∑ i : ι, E (w i '' Ω) t := by
  rfl

/-- The heat zeta function $\zeta_E(s) = \int_0^\delta t^{s - 1} t^{-N/2} E(t)\,dt$ associated
with a heat content function $E$ on $(0, \delta]$. -/
noncomputable def heatZeta (N : ℕ) (E : ℝ → ℝ) (δ : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioc 0 δ, (t : ℂ) ^ (s - 1) * (((t ^ (-(N : ℝ) / 2)) * E t : ℝ) : ℂ)

/-- Unapplied definitional equality for `heatZeta`. -/
theorem heatZeta_def (N : ℕ) (E : ℝ → ℝ) (δ : ℝ) :
    heatZeta N E δ = fun s ↦
      ∫ t in Set.Ioc 0 δ, (t : ℂ) ^ (s - 1) * (((t ^ (-(N : ℝ) / 2)) * E t : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `heatZeta`. -/
@[simp]
theorem heatZeta_apply (N : ℕ) (E : ℝ → ℝ) (δ : ℝ) (s : ℂ) :
    heatZeta N E δ s =
      ∫ t in Set.Ioc 0 δ, (t : ℂ) ^ (s - 1) * (((t ^ (-(N : ℝ) / 2)) * E t : ℝ) : ℂ) := by
  rfl

/-- The partial heat zeta function $\int_{\delta_1}^{\delta_2} t^{s - 1} t^{-N/2} E(t)\,dt$ on
$(\delta_1, \delta_2]$. -/
noncomputable def partialHeatZeta (N : ℕ) (E : ℝ → ℝ) (δ₁ δ₂ : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioc δ₁ δ₂, (t : ℂ) ^ (s - 1) * (((t ^ (-(N : ℝ) / 2)) * E t : ℝ) : ℂ)

/-- Unapplied definitional equality for `partialHeatZeta`. -/
theorem partialHeatZeta_def (N : ℕ) (E : ℝ → ℝ) (δ₁ δ₂ : ℝ) :
    partialHeatZeta N E δ₁ δ₂ = fun s ↦
      ∫ t in Set.Ioc δ₁ δ₂, (t : ℂ) ^ (s - 1) * (((t ^ (-(N : ℝ) / 2)) * E t : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `partialHeatZeta`. -/
@[simp]
theorem partialHeatZeta_apply (N : ℕ) (E : ℝ → ℝ) (δ₁ δ₂ : ℝ) (s : ℂ) :
    partialHeatZeta N E δ₁ δ₂ s =
      ∫ t in Set.Ioc δ₁ δ₂, (t : ℂ) ^ (s - 1) * (((t ^ (-(N : ℝ) / 2)) * E t : ℝ) : ℂ) := by
  rfl

/-- `heatZeta` coincides with `partialHeatZeta` starting at `0`. -/
theorem heatZeta_eq_partialHeatZeta_zero (N : ℕ) (E : ℝ → ℝ) (δ : ℝ) (s : ℂ) :
    heatZeta N E δ s = partialHeatZeta N E 0 δ s := by
  rfl

/-! ### Section 7: Concrete parabolic boundary examples on a spacetime cylinder -/

/-- On the 1D spacetime cylinder $B_1(0) \times (0, 1)$, the bottom center $(0, 0)$ is a normal
boundary point. -/
theorem unitCylinder_bottom_mem_normalBoundary :
    (OnePoint.some ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ)) : OnePoint (Spacetime 1)) ∈
      normalBoundary (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let Y : Set (Spacetime 1) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  have hfront : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ)) ∈ frontier Y := by
    refine ⟨?_, ?_⟩
    · rw [closure_prod_eq]
      refine ⟨subset_closure (Metric.mem_ball_self zero_lt_one), ?_⟩
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    · intro hi
      have hmem : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ)) ∈ Y := interior_subset hi
      exact (lt_irrefl (0 : ℝ)) hmem.2.1
  rw [some_mem_normalBoundary_iff]
  refine ⟨some_mem_onePointBoundary_iff.mpr hfront, fun r hr ↦ ?_⟩
  refine ⟨((0 : EuclideanSpace ℝ (Fin 1)), -(r / 2)), ?_, ?_⟩
  · rw [mem_lowerHalfBall_iff]
    refine ⟨?_, by linarith⟩
    simp only [sub_zero, norm_zero, zero_pow two_ne_zero, zero_add]
    nlinarith
  · intro hmem
    linarith [hmem.2.1]

/-- On the 1D spacetime cylinder $B_1(0) \times (0, 1)$, the top center $(0, 1)$ is a singular
boundary point. -/
theorem unitCylinder_top_mem_singularBoundary :
    (OnePoint.some ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) : OnePoint (Spacetime 1)) ∈
      singularBoundary (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let Y : Set (Spacetime 1) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  have hfront : ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) ∈ frontier Y := by
    refine ⟨?_, ?_⟩
    · rw [closure_prod_eq]
      refine ⟨subset_closure (Metric.mem_ball_self zero_lt_one), ?_⟩
      rw [closure_Ioo zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    · intro hi
      have hmem : ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) ∈ Y := interior_subset hi
      exact (lt_irrefl (1 : ℝ)) hmem.2.2
  rw [some_mem_singularBoundary_iff]
  refine ⟨some_mem_onePointBoundary_iff.mpr hfront, 1 / 2, by norm_num, ?_,
    1 / 4, by norm_num, by norm_num, ?_⟩
  · intro p hp
    rw [mem_lowerHalfBall_iff] at hp
    rcases hp with ⟨hdist, hlt⟩
    simp only [sub_zero] at hdist
    have hnorm_sq : ‖p.1‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      have : 0 ≤ (p.2 - 1) ^ 2 := sq_nonneg _
      linarith
    have hnorm_lt : ‖p.1‖ < 1 := by
      nlinarith [norm_nonneg p.1]
    have ht_sq : (p.2 - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      have : 0 ≤ ‖p.1‖ ^ 2 := sq_nonneg _
      linarith
    have ht_pos : 0 < p.2 := by nlinarith
    exact ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hnorm_lt, ⟨ht_pos, hlt⟩⟩
  · rw [Set.disjoint_left]
    intro p hp hpY
    rw [mem_upperHalfBall_iff] at hp
    linarith [hp.2, hpY.2.2]

end HeatPotential

end
