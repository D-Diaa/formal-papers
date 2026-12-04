module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Polydisc Bergman–Cauchy Inequalities and Gromov Radius Optimization

This module develops the $n$-dimensional complex polydisc Bergman–Cauchy $L^2$-to-pointwise
inequality, Hermitian metric-potential oscillation perturbation, and Gromov's shrinking-radius
optimization theorem ($r_m = r_0 / (m + 1)$) on `Fin n → ℂ`. These local archimedean estimates
underpin the comparison between supremum norms and $L^2$ Hermitian norms on tensor powers
$H^0(X, L^{\otimes m})$ in S. Zhang (1995) and X. Yuan (2008).

## Main declarations

- `AlgebraicGeometry.Arakelov.PolydiscCauchy.openPolydisc`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.closedPolydisc`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.uniformPolydisc`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.uniformPolydisc_eq_ball`: open, closed, and uniform
  complex polydiscs in `Fin n → ℂ` and the `@[simp]` identification of `uniformPolydisc z₀ r` with
  `Metric.ball z₀ r` for `0 < r`.
- `AlgebraicGeometry.Arakelov.PolydiscCauchy.volume_openPolydisc`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.volume_openPolydisc_eq_ofReal_prod`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.volume_uniformPolydisc`: exact product Lebesgue
  volumes `∏ j, ENNReal.ofReal (Real.pi * (r j) ^ 2)` and
  `ENNReal.ofReal (Real.pi ^ n * r ^ (2 * n))`.
- `AlgebraicGeometry.Arakelov.PolydiscCauchy.IsPolydiscSubmean`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.IsPolydiscSubmean.le_polydisc_average`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.IsPolydiscSubmean.le_uniformPolydisc_average`:
  coordinatewise solid-disc submean predicate and the $n$-dimensional polydisc mean-value
  inequality proved by Fubini induction across `MeasurableEquiv.piFinSuccAbove`.
- `AlgebraicGeometry.Arakelov.PolydiscCauchy.norm_sq_le_ball_average_of_diffContOnCl`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.isPolydiscSubmean_norm_sq_of_diffContOnCl`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.isPolydiscSubmean_mvPolynomial`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.norm_sq_le_polydisc_average_of_differentiableOn`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.norm_sq_le_uniformPolydisc_average_of_differentiableOn`
  : planar and $n$-dimensional Bergman–Cauchy $L^2$-to-pointwise bounds for separately holomorphic
  functions, multivariate polynomials, and general $L^2$-holomorphic functions on open polydiscs.
- `AlgebraicGeometry.Arakelov.PolydiscCauchy.gromovRadius`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.twisted_norm_sq_le_of_oscillation`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.twisted_norm_sq_le_gromov_lipschitz`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.exists_subexponential_distortion_of_modulus`:
  Hermitian weight oscillation perturbation, Gromov's polynomial $(m + 1)^{2n}$ radius-optimization
  theorem for Lipschitz potentials, and subexponential `2 * m * ε + C_ε` distortion for continuous
  metric potentials.
- `AlgebraicGeometry.Arakelov.PolydiscCauchy.polydiscMonomial`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.setIntegral_openPolydisc_polydiscMonomial_norm_sq`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.unitPolydisc_uniformMonomial_boundary_peak_eq`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.exists_mem_unitPolydisc_uniformMonomial_peak_ge`,
  `AlgebraicGeometry.Arakelov.PolydiscCauchy.not_exists_subcritical_radius_exponent`: multivariate
  monomial witnesses, exact constant equality, $(m + 1)^n$ $L^2$-normalized peak growth on the unit
  polydisc, and sharpness of the shrinking-radius exponent `2 * n`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace AlgebraicGeometry.Arakelov.PolydiscCauchy

/-! ### Part 1: Complex Polydiscs, Pi Sup-Norm Balls, and Product Lebesgue Volume -/

section PolydiscVolume

variable {n : ℕ}

/-- The **open complex polydisc** in `Fin n → ℂ` centered at `z₀` with polyradius `r`. -/
def openPolydisc (z₀ : Fin n → ℂ) (r : Fin n → ℝ) : Set (Fin n → ℂ) :=
  {z | ∀ j, dist (z j) (z₀ j) < r j}

/-- Definitional unfolding of `openPolydisc`. -/
theorem openPolydisc_def (z₀ : Fin n → ℂ) (r : Fin n → ℝ) :
    openPolydisc z₀ r = {z | ∀ j, dist (z j) (z₀ j) < r j} := rfl

/-- Coordinatewise membership characterization of `openPolydisc`. -/
@[simp, grind =]
theorem mem_openPolydisc_iff {z₀ z : Fin n → ℂ} {r : Fin n → ℝ} :
    z ∈ openPolydisc z₀ r ↔ ∀ j, dist (z j) (z₀ j) < r j := Iff.rfl

/-- The **closed complex polydisc** in `Fin n → ℂ` centered at `z₀` with polyradius `r`. -/
def closedPolydisc (z₀ : Fin n → ℂ) (r : Fin n → ℝ) : Set (Fin n → ℂ) :=
  {z | ∀ j, dist (z j) (z₀ j) ≤ r j}

/-- Definitional unfolding of `closedPolydisc`. -/
theorem closedPolydisc_def (z₀ : Fin n → ℂ) (r : Fin n → ℝ) :
    closedPolydisc z₀ r = {z | ∀ j, dist (z j) (z₀ j) ≤ r j} := rfl

/-- Coordinatewise membership characterization of `closedPolydisc`. -/
@[simp, grind =]
theorem mem_closedPolydisc_iff {z₀ z : Fin n → ℂ} {r : Fin n → ℝ} :
    z ∈ closedPolydisc z₀ r ↔ ∀ j, dist (z j) (z₀ j) ≤ r j := Iff.rfl

/-- The **uniform-radius open polydisc** in `Fin n → ℂ` centered at `z₀` with scalar radius `r`. -/
def uniformPolydisc (z₀ : Fin n → ℂ) (r : ℝ) : Set (Fin n → ℂ) :=
  openPolydisc z₀ (fun _ ↦ r)

/-- Definitional unfolding of `uniformPolydisc`. -/
theorem uniformPolydisc_def (z₀ : Fin n → ℂ) (r : ℝ) :
    uniformPolydisc z₀ r = openPolydisc z₀ (fun _ ↦ r) := rfl

/-- Coordinatewise membership characterization of `uniformPolydisc`. -/
@[simp, grind =]
theorem mem_uniformPolydisc_iff {z₀ z : Fin n → ℂ} {r : ℝ} :
    z ∈ uniformPolydisc z₀ r ↔ ∀ j, dist (z j) (z₀ j) < r := Iff.rfl

/-- `openPolydisc z₀ r` is the Cartesian product `Set.univ.pi` of planar open discs. -/
theorem openPolydisc_eq_pi (z₀ : Fin n → ℂ) (r : Fin n → ℝ) :
    openPolydisc z₀ r = univ.pi (fun j ↦ ball (z₀ j) (r j)) := by
  ext z
  simp

/-- `closedPolydisc z₀ r` is the Cartesian product `Set.univ.pi` of planar closed discs. -/
theorem closedPolydisc_eq_pi (z₀ : Fin n → ℂ) (r : Fin n → ℝ) :
    closedPolydisc z₀ r = univ.pi (fun j ↦ closedBall (z₀ j) (r j)) := by
  ext z
  simp

/-- For `0 < r`, `uniformPolydisc z₀ r` coincides with `Metric.ball z₀ r` on `Fin n → ℂ`. -/
@[simp]
theorem uniformPolydisc_eq_ball (z₀ : Fin n → ℂ) {r : ℝ} (hr : 0 < r) :
    uniformPolydisc z₀ r = ball z₀ r := by
  rw [ball_pi z₀ hr, uniformPolydisc_def, openPolydisc_eq_pi]

/-- Every open polydisc is contained in the corresponding closed polydisc. -/
theorem openPolydisc_subset_closedPolydisc (z₀ : Fin n → ℂ) (r : Fin n → ℝ) :
    openPolydisc z₀ r ⊆ closedPolydisc z₀ r := fun _ hz j ↦ (hz j).le

/-- Monotonicity of `openPolydisc` in the polyradius. -/
theorem openPolydisc_mono {z₀ : Fin n → ℂ} {r₁ r₂ : Fin n → ℝ} (hr : ∀ j, r₁ j ≤ r₂ j) :
    openPolydisc z₀ r₁ ⊆ openPolydisc z₀ r₂ := fun _ hz j ↦ (hz j).trans_le (hr j)

/-- Monotonicity of `closedPolydisc` in the polyradius. -/
theorem closedPolydisc_mono {z₀ : Fin n → ℂ} {r₁ r₂ : Fin n → ℝ} (hr : ∀ j, r₁ j ≤ r₂ j) :
    closedPolydisc z₀ r₁ ⊆ closedPolydisc z₀ r₂ := fun _ hz j ↦ (hz j).trans (hr j)

/-- Monotonicity of `uniformPolydisc` in the scalar radius. -/
theorem uniformPolydisc_mono {z₀ : Fin n → ℂ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    uniformPolydisc z₀ r₁ ⊆ uniformPolydisc z₀ r₂ := openPolydisc_mono (fun _ ↦ hr)

/-- The center `z₀` lies in `openPolydisc z₀ r` whenever all coordinate radii are positive. -/
theorem center_mem_openPolydisc {z₀ : Fin n → ℂ} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) :
    z₀ ∈ openPolydisc z₀ r := fun j ↦ by simpa using hr j

/-- The center `z₀` lies in `closedPolydisc z₀ r` whenever all coordinate radii are non-negative. -/
theorem center_mem_closedPolydisc {z₀ : Fin n → ℂ} {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) :
    z₀ ∈ closedPolydisc z₀ r := fun j ↦ by simpa using hr j

/-- The center `z₀` lies in `uniformPolydisc z₀ r` whenever `0 < r`. -/
theorem center_mem_uniformPolydisc {z₀ : Fin n → ℂ} {r : ℝ} (hr : 0 < r) :
    z₀ ∈ uniformPolydisc z₀ r := center_mem_openPolydisc (fun _ ↦ hr)

/-- Every open polydisc in `Fin n → ℂ` is open in the product topology. -/
theorem isOpen_openPolydisc (z₀ : Fin n → ℂ) (r : Fin n → ℝ) : IsOpen (openPolydisc z₀ r) := by
  rw [openPolydisc_eq_pi]
  exact isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_ball)

/-- Every uniform open polydisc in `Fin n → ℂ` is open. -/
theorem isOpen_uniformPolydisc (z₀ : Fin n → ℂ) (r : ℝ) : IsOpen (uniformPolydisc z₀ r) :=
  isOpen_openPolydisc z₀ (fun _ ↦ r)

/-- Every closed polydisc in `Fin n → ℂ` is closed in the product topology. -/
theorem isClosed_closedPolydisc (z₀ : Fin n → ℂ) (r : Fin n → ℝ) :
    IsClosed (closedPolydisc z₀ r) := by
  rw [closedPolydisc_eq_pi]
  exact isClosed_set_pi (fun _ _ ↦ isClosed_closedBall)

/-- Every closed polydisc in `Fin n → ℂ` is compact. -/
theorem isCompact_closedPolydisc (z₀ : Fin n → ℂ) (r : Fin n → ℝ) :
    IsCompact (closedPolydisc z₀ r) := by
  rw [closedPolydisc_eq_pi]
  exact isCompact_univ_pi (fun j ↦ isCompact_closedBall (z₀ j) (r j))

/-- When every `r j > 0`, the closure of `openPolydisc z₀ r` equals `closedPolydisc z₀ r`. -/
theorem closure_openPolydisc {z₀ : Fin n → ℂ} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) :
    closure (openPolydisc z₀ r) = closedPolydisc z₀ r := by
  rw [openPolydisc_eq_pi, closedPolydisc_eq_pi, closure_pi_set]
  ext z
  simp only [Set.mem_pi, mem_univ, forall_true_left]
  refine forall_congr' fun j ↦ ?_
  rw [closure_ball (z₀ j) (hr j).ne']

private lemma volume_complex_ball_eq (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    volume (ball c R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hR]
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]

/-- **Exact Product Lebesgue Volume of an Open Polydisc.** -/
theorem volume_openPolydisc (z₀ : Fin n → ℂ) {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) :
    volume (openPolydisc z₀ r) = ∏ j : Fin n, ENNReal.ofReal (Real.pi * (r j) ^ 2) := by
  rw [openPolydisc_eq_pi, volume_pi, Measure.pi_pi]
  exact Finset.prod_congr rfl fun j _ ↦ volume_complex_ball_eq (z₀ j) (hr j)

/-- Factored `ENNReal.ofReal` form of the product Lebesgue volume of `openPolydisc z₀ r`. -/
theorem volume_openPolydisc_eq_ofReal_prod (z₀ : Fin n → ℂ) {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) :
    volume (openPolydisc z₀ r) = ENNReal.ofReal (Real.pi ^ n * ∏ j : Fin n, (r j) ^ 2) := by
  rw [volume_openPolydisc z₀ hr]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ mul_nonneg Real.pi_pos.le (sq_nonneg (r j)))]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Exact Product Lebesgue Volume of a Uniform Polydisc.** -/
theorem volume_uniformPolydisc (z₀ : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (uniformPolydisc z₀ r) = ENNReal.ofReal (Real.pi ^ n * r ^ (2 * n)) := by
  rw [uniformPolydisc_def, volume_openPolydisc_eq_ofReal_prod z₀ (fun _ ↦ hr)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

end PolydiscVolume

/-! ### Part 2: Polydisc Submean Property and Bergman–Cauchy $L^2$ Inequalities -/

section PolydiscSubmean

variable {n : ℕ}

/-- A function `u : (Fin n → ℂ) → ℝ` satisfies the **polydisc submean property** on
`closedPolydisc z₀ r` if `u` is continuous and non-negative on `closedPolydisc z₀ r` and, at every
`z ∈ closedPolydisc z₀ r` and coordinate `j : Fin n` with `z j = z₀ j`, `u z` is bounded above by
its planar solid-disc average over `Metric.ball (z j) (r j)` in the `j`-th coordinate. -/
def IsPolydiscSubmean (u : (Fin n → ℂ) → ℝ) (z₀ : Fin n → ℂ) (r : Fin n → ℝ) : Prop :=
  ContinuousOn u (closedPolydisc z₀ r) ∧
    (∀ z ∈ closedPolydisc z₀ r, 0 ≤ u z) ∧
    ∀ z ∈ closedPolydisc z₀ r, ∀ j : Fin n, z j = z₀ j →
      u z ≤ (Real.pi * (r j) ^ 2)⁻¹ * ∫ w in ball (z j) (r j), u (Function.update z j w)

/-- Definitional unfolding of `IsPolydiscSubmean`. -/
theorem isPolydiscSubmean_def (u : (Fin n → ℂ) → ℝ) (z₀ : Fin n → ℂ) (r : Fin n → ℝ) :
    IsPolydiscSubmean u z₀ r =
      (ContinuousOn u (closedPolydisc z₀ r) ∧
        (∀ z ∈ closedPolydisc z₀ r, 0 ≤ u z) ∧
        ∀ z ∈ closedPolydisc z₀ r, ∀ j : Fin n, z j = z₀ j →
          u z ≤ (Real.pi * (r j) ^ 2)⁻¹ * ∫ w in ball (z j) (r j), u (Function.update z j w)) :=
  rfl

/-- Equivalence characterization of `IsPolydiscSubmean`. -/
@[simp, grind =]
theorem isPolydiscSubmean_iff {u : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ} {r : Fin n → ℝ} :
    IsPolydiscSubmean u z₀ r ↔
      ContinuousOn u (closedPolydisc z₀ r) ∧
        (∀ z ∈ closedPolydisc z₀ r, 0 ≤ u z) ∧
        ∀ z ∈ closedPolydisc z₀ r, ∀ j : Fin n, z j = z₀ j →
          u z ≤ (Real.pi * (r j) ^ 2)⁻¹ * ∫ w in ball (z j) (r j), u (Function.update z j w) :=
  Iff.rfl

/-- Continuity projection of `IsPolydiscSubmean`. -/
theorem IsPolydiscSubmean.continuousOn {u : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ} {r : Fin n → ℝ}
    (hu : IsPolydiscSubmean u z₀ r) : ContinuousOn u (closedPolydisc z₀ r) := hu.1

/-- Pointwise non-negativity projection of `IsPolydiscSubmean`. -/
theorem IsPolydiscSubmean.nonneg {u : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ} {r : Fin n → ℝ}
    (hu : IsPolydiscSubmean u z₀ r) {z : Fin n → ℂ} (hz : z ∈ closedPolydisc z₀ r) : 0 ≤ u z :=
  hu.2.1 z hz

/-- Coordinatewise solid-disc submean projection of `IsPolydiscSubmean`. -/
theorem IsPolydiscSubmean.le_coord_ball_average {u : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ}
    {r : Fin n → ℝ} (hu : IsPolydiscSubmean u z₀ r) {z : Fin n → ℂ}
    (hz : z ∈ closedPolydisc z₀ r) (j : Fin n) (hzj : z j = z₀ j) :
    u z ≤ (Real.pi * (r j) ^ 2)⁻¹ * ∫ w in ball (z j) (r j), u (Function.update z j w) :=
  hu.2.2 z hz j hzj

/-- Every function satisfying `IsPolydiscSubmean u z₀ r` is integrable on `closedPolydisc z₀ r`. -/
theorem IsPolydiscSubmean.integrableOn_closedPolydisc {u : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ}
    {r : Fin n → ℝ} (hu : IsPolydiscSubmean u z₀ r) :
    IntegrableOn u (closedPolydisc z₀ r) volume :=
  hu.continuousOn.integrableOn_compact (isCompact_closedPolydisc z₀ r)

/-- Every function satisfying `IsPolydiscSubmean u z₀ r` is integrable on `openPolydisc z₀ r`. -/
theorem IsPolydiscSubmean.integrableOn_openPolydisc {u : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ}
    {r : Fin n → ℝ} (hu : IsPolydiscSubmean u z₀ r) :
    IntegrableOn u (openPolydisc z₀ r) volume :=
  hu.integrableOn_closedPolydisc.mono_set (openPolydisc_subset_closedPolydisc z₀ r)

private lemma update_mem_closedPolydisc {z₀ z : Fin n → ℂ} {r : Fin n → ℝ}
    (hz : z ∈ closedPolydisc z₀ r) (j : Fin n) {w : ℂ} (hw : w ∈ closedBall (z₀ j) (r j)) :
    Function.update z j w ∈ closedPolydisc z₀ r := by
  intro i
  by_cases hij : i = j
  · subst hij
    simpa using hw
  · simpa [Function.update_of_ne hij] using hz i

private lemma continuous_update_coord (z : Fin n → ℂ) (j : Fin n) :
    Continuous (fun w : ℂ ↦ Function.update z j w) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self]
    exact continuous_id'
  · simp only [Function.update_of_ne hij]
    exact continuous_const

private lemma integrableOn_coord_ball_of_continuousOn {u : (Fin n → ℂ) → ℝ} {z₀ z : Fin n → ℂ}
    {r : Fin n → ℝ} (hu : ContinuousOn u (closedPolydisc z₀ r)) (hz : z ∈ closedPolydisc z₀ r)
    (j : Fin n) :
    IntegrableOn (fun w ↦ u (Function.update z j w)) (ball (z₀ j) (r j)) volume := by
  have hcont : ContinuousOn (fun w ↦ u (Function.update z j w)) (closedBall (z₀ j) (r j)) :=
    hu.comp (continuous_update_coord z j).continuousOn fun _ hw ↦ update_mem_closedPolydisc hz j hw
  exact (hcont.integrableOn_compact (isCompact_closedBall (z₀ j) (r j))).mono_set
    ball_subset_closedBall

/-- Pointwise sums preserve `IsPolydiscSubmean`. -/
theorem IsPolydiscSubmean.add {u v : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ} {r : Fin n → ℝ}
    (hu : IsPolydiscSubmean u z₀ r) (hv : IsPolydiscSubmean v z₀ r) :
    IsPolydiscSubmean (fun z ↦ u z + v z) z₀ r := by
  refine ⟨hu.continuousOn.add hv.continuousOn, fun z hz ↦ add_nonneg (hu.nonneg hz) (hv.nonneg hz),
    fun z hz j hzj ↦ ?_⟩
  have hiu : IntegrableOn (fun w ↦ u (Function.update z j w)) (ball (z j) (r j)) volume :=
    hzj.symm ▸ integrableOn_coord_ball_of_continuousOn hu.continuousOn hz j
  have hiv : IntegrableOn (fun w ↦ v (Function.update z j w)) (ball (z j) (r j)) volume :=
    hzj.symm ▸ integrableOn_coord_ball_of_continuousOn hv.continuousOn hz j
  calc
    u z + v z
      ≤ (Real.pi * (r j) ^ 2)⁻¹ * (∫ w in ball (z j) (r j), u (Function.update z j w)) +
          (Real.pi * (r j) ^ 2)⁻¹ * ∫ w in ball (z j) (r j), v (Function.update z j w) :=
        add_le_add (hu.le_coord_ball_average hz j hzj) (hv.le_coord_ball_average hz j hzj)
    _ = (Real.pi * (r j) ^ 2)⁻¹ *
          ∫ w in ball (z j) (r j), (u (Function.update z j w) + v (Function.update z j w)) := by
        rw [← mul_add, ← integral_add hiu hiv]

/-- Multiplication by a non-negative real constant preserves `IsPolydiscSubmean`. -/
theorem IsPolydiscSubmean.const_mul {u : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ} {r : Fin n → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hu : IsPolydiscSubmean u z₀ r) :
    IsPolydiscSubmean (fun z ↦ c * u z) z₀ r := by
  refine ⟨continuousOn_const.mul hu.continuousOn, fun z hz ↦ mul_nonneg hc (hu.nonneg hz),
    fun z hz j hzj ↦ ?_⟩
  calc
    c * u z
      ≤ c * ((Real.pi * (r j) ^ 2)⁻¹ * ∫ w in ball (z j) (r j), u (Function.update z j w)) :=
        mul_le_mul_of_nonneg_left (hu.le_coord_ball_average hz j hzj) hc
    _ = (Real.pi * (r j) ^ 2)⁻¹ * ∫ w in ball (z j) (r j), c * u (Function.update z j w) := by
        rw [integral_const_mul]
        ring

private lemma finCons_mem_closedPolydisc {k : ℕ} {z₀ : Fin (k + 1) → ℂ} {r : Fin (k + 1) → ℝ}
    {w : ℂ} (hw : w ∈ closedBall (z₀ 0) (r 0)) {z' : Fin k → ℂ}
    (hz' : z' ∈ closedPolydisc (Fin.tail z₀) (Fin.tail r)) :
    Fin.cons (α := fun _ ↦ ℂ) w z' ∈ closedPolydisc z₀ r := by
  intro j
  refine Fin.cases ?_ ?_ j
  · simpa using hw
  · intro i
    simpa [Fin.tail] using hz' i

private lemma continuous_finCons {k : ℕ} (w : ℂ) :
    Continuous (fun z' : Fin k → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) w z') := by
  refine continuous_pi fun j ↦ ?_
  refine Fin.cases ?_ ?_ j
  · exact continuous_const
  · intro i
    exact continuous_apply i

private lemma finCons_update_eq_update_succ {k : ℕ} (w : ℂ) (z' : Fin k → ℂ) (i : Fin k) (ζ : ℂ) :
    Fin.cons (α := fun _ ↦ ℂ) w (Function.update z' i ζ) =
      Function.update (Fin.cons (α := fun _ ↦ ℂ) w z') i.succ ζ := by
  ext j
  refine Fin.cases ?_ ?_ j
  · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero]
  · intro m
    by_cases hmi : m = i
    · subst hmi
      simp
    · have hsucc : m.succ ≠ i.succ := (Fin.succ_injective k).ne hmi
      simp [Function.update_of_ne hmi, Function.update_of_ne hsucc]

private lemma update_zero_eq_finCons_tail {k : ℕ} (z₀ : Fin (k + 1) → ℂ) (w : ℂ) :
    Function.update z₀ 0 w = Fin.cons (α := fun _ ↦ ℂ) w (Fin.tail z₀) := by
  ext j
  refine Fin.cases ?_ ?_ j
  · simp
  · intro i
    simp [Fin.tail]

private lemma isPolydiscSubmean_finCons {k : ℕ} {u : (Fin (k + 1) → ℂ) → ℝ}
    {z₀ : Fin (k + 1) → ℂ} {r : Fin (k + 1) → ℝ} (hu : IsPolydiscSubmean u z₀ r)
    {w : ℂ} (hw : w ∈ closedBall (z₀ 0) (r 0)) :
    IsPolydiscSubmean (fun z' ↦ u (Fin.cons (α := fun _ ↦ ℂ) w z'))
      (Fin.tail z₀) (Fin.tail r) := by
  refine ⟨hu.continuousOn.comp (continuous_finCons w).continuousOn fun _ hz' ↦
    finCons_mem_closedPolydisc hw hz',
    fun _ hz' ↦ hu.nonneg (finCons_mem_closedPolydisc hw hz'), fun z' hz' i hzi ↦ ?_⟩
  have hz : Fin.cons (α := fun _ ↦ ℂ) w z' ∈ closedPolydisc z₀ r :=
    finCons_mem_closedPolydisc hw hz'
  have hsucc : (Fin.cons (α := fun _ ↦ ℂ) w z') i.succ = z₀ i.succ := by
    simpa [Fin.tail] using hzi
  simpa [Fin.tail, finCons_update_eq_update_succ] using hu.le_coord_ball_average hz i.succ hsucc

/-- **$n$-Dimensional Polydisc Mean-Value Inequality.** For every `u : (Fin n → ℂ) → ℝ` satisfying
`IsPolydiscSubmean u z₀ r` with `∀ j, 0 < r j`, `u z₀` is bounded above by the solid polydisc
average `(Real.pi ^ n * ∏ j, (r j) ^ 2)⁻¹ * ∫ z in openPolydisc z₀ r, u z`. -/
theorem IsPolydiscSubmean.le_polydisc_average {u : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ}
    {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) (hu : IsPolydiscSubmean u z₀ r) :
    u z₀ ≤ (Real.pi ^ n * ∏ j : Fin n, (r j) ^ 2)⁻¹ * ∫ z in openPolydisc z₀ r, u z := by
  induction n with
  | zero =>
    have huniv : openPolydisc z₀ r = univ := by
      ext z
      simp
    have hvol : volume.real (univ : Set (Fin 0 → ℂ)) = 1 := by
      rw [Measure.real, ← huniv, volume_openPolydisc_eq_ofReal_prod z₀ (fun j ↦ (hr j).le)]
      simp
    have hconst : u = fun _ ↦ u z₀ := funext fun z ↦ congrArg u (Subsingleton.elim z z₀)
    rw [huniv, hconst, setIntegral_const, smul_eq_mul, hvol, one_mul]
    simp
  | succ k ih =>
    have hz₀_mem : z₀ ∈ closedPolydisc z₀ r := center_mem_closedPolydisc (fun j ↦ (hr j).le)
    have h0 : u z₀ ≤ (Real.pi * (r 0) ^ 2)⁻¹ *
        ∫ w in ball (z₀ 0) (r 0), u (Fin.cons (α := fun _ ↦ ℂ) w (Fin.tail z₀)) := by
      simpa [update_zero_eq_finCons_tail] using hu.le_coord_ball_average hz₀_mem 0 rfl
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℂ) 0).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℂ) 0).symm
    have hpre : e ⁻¹' openPolydisc z₀ r =
        ball (z₀ 0) (r 0) ×ˢ openPolydisc (Fin.tail z₀) (Fin.tail r) := by
      ext ⟨w, z'⟩
      simp only [e, mem_preimage, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
        mem_openPolydisc_iff, mem_prod, mem_ball, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ, Fin.tail]
    have hint_prod : IntegrableOn (fun p ↦ u (e p))
        (ball (z₀ 0) (r 0) ×ˢ openPolydisc (Fin.tail z₀) (Fin.tail r)) (volume.prod volume) := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hu.integrableOn_openPolydisc
    have hfubini : (∫ z in openPolydisc z₀ r, u z) =
        ∫ w in ball (z₀ 0) (r 0),
          ∫ z' in openPolydisc (Fin.tail z₀) (Fin.tail r),
            u (Fin.cons (α := fun _ ↦ ℂ) w z') := by
      rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding u (openPolydisc z₀ r), hpre]
      rw [setIntegral_prod (fun p ↦ u (e p)) hint_prod]
      simp only [e, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
    have hint_lhs : IntegrableOn (fun w ↦ u (Fin.cons (α := fun _ ↦ ℂ) w (Fin.tail z₀)))
        (ball (z₀ 0) (r 0)) volume := by
      simpa [update_zero_eq_finCons_tail] using
        integrableOn_coord_ball_of_continuousOn hu.continuousOn hz₀_mem 0
    have hint_rhs : IntegrableOn
        (fun w ↦ (Real.pi ^ k * ∏ i : Fin k, (Fin.tail r i) ^ 2)⁻¹ *
          ∫ z' in openPolydisc (Fin.tail z₀) (Fin.tail r),
            u (Fin.cons (α := fun _ ↦ ℂ) w z'))
        (ball (z₀ 0) (r 0)) volume := by
      have hprod_rest : Integrable (fun p ↦ u (e p))
          ((volume.restrict (ball (z₀ 0) (r 0))).prod
            (volume.restrict (openPolydisc (Fin.tail z₀) (Fin.tail r)))) := by
        rw [Measure.prod_restrict]
        exact hint_prod
      have hslice : IntegrableOn
          (fun w ↦ ∫ z' in openPolydisc (Fin.tail z₀) (Fin.tail r),
            u (Fin.cons (α := fun _ ↦ ℂ) w z'))
          (ball (z₀ 0) (r 0)) volume := by
        simpa only [IntegrableOn, e, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons] using
          hprod_rest.integral_prod_left
      exact hslice.const_mul _
    have hpoint : ∀ w ∈ ball (z₀ 0) (r 0),
        u (Fin.cons (α := fun _ ↦ ℂ) w (Fin.tail z₀)) ≤
          (Real.pi ^ k * ∏ i : Fin k, (Fin.tail r i) ^ 2)⁻¹ *
            ∫ z' in openPolydisc (Fin.tail z₀) (Fin.tail r),
              u (Fin.cons (α := fun _ ↦ ℂ) w z') := fun w hw ↦
      ih (fun i ↦ hr i.succ) (isPolydiscSubmean_finCons hu (ball_subset_closedBall hw))
    have hint_mono := setIntegral_mono_on hint_lhs hint_rhs isOpen_ball.measurableSet hpoint
    have hpi0_nonneg : 0 ≤ (Real.pi * (r 0) ^ 2)⁻¹ :=
      inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg (r 0)))
    calc
      u z₀ ≤ (Real.pi * (r 0) ^ 2)⁻¹ *
          ∫ w in ball (z₀ 0) (r 0), u (Fin.cons (α := fun _ ↦ ℂ) w (Fin.tail z₀)) := h0
      _ ≤ (Real.pi * (r 0) ^ 2)⁻¹ *
          ∫ w in ball (z₀ 0) (r 0),
            (Real.pi ^ k * ∏ i : Fin k, (Fin.tail r i) ^ 2)⁻¹ *
              ∫ z' in openPolydisc (Fin.tail z₀) (Fin.tail r),
                u (Fin.cons (α := fun _ ↦ ℂ) w z') :=
        mul_le_mul_of_nonneg_left hint_mono hpi0_nonneg
      _ = (Real.pi ^ (k + 1) * ∏ j : Fin (k + 1), (r j) ^ 2)⁻¹ *
          ∫ z in openPolydisc z₀ r, u z := by
        rw [integral_const_mul, ← hfubini, Fin.prod_univ_succ, pow_succ']
        simp only [Fin.tail]
        ring

/-- Uniform-radius specialization of the $n$-dimensional polydisc mean-value inequality. -/
theorem IsPolydiscSubmean.le_uniformPolydisc_average {u : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ}
    {r : ℝ} (hr : 0 < r) (hu : IsPolydiscSubmean u z₀ (fun _ ↦ r)) :
    u z₀ ≤ (Real.pi ^ n * r ^ (2 * n))⁻¹ * ∫ z in uniformPolydisc z₀ r, u z := by
  have h := hu.le_polydisc_average (fun _ ↦ hr)
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at h

private lemma closedBall_eq_annulus (c : ℂ) (R : ℝ) :
    {w : ℂ | 0 ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ R} = closedBall c R := by
  ext w
  simp [dist_eq_norm]

private lemma ball_ae_eq_closedBall_complex (c : ℂ) (R : ℝ) :
    (ball c R : Set ℂ) =ᵐ[volume] closedBall c R := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  · rw [closedBall_sdiff_ball]
    exact Measure.addHaar_sphere (μ := volume) c R

private lemma two_pi_mul_norm_sq_le_circle_integral {g : ℂ → ℂ} {c : ℂ} {R ρ : ℝ}
    (hg : DiffContOnCl ℂ g (ball c R)) (hρ0 : 0 ≤ ρ) (hρR : ρ ≤ R) :
    2 * Real.pi * ‖g c‖ ^ 2 ≤ ∫ θ in -Real.pi..Real.pi, ‖g (circleMap c ρ θ)‖ ^ 2 := by
  have hg_sub : DiffContOnCl ℂ g (ball c |ρ|) := by
    rw [abs_of_nonneg hρ0]
    exact hg.mono (ball_subset_ball hρR)
  have havg : Real.circleAverage g c ρ = g c := hg_sub.circleAverage
  have hcont_θ : Continuous (fun θ : ℝ ↦ ‖g (circleMap c ρ θ)‖) := by
    rcases lt_or_ge 0 R with hRpos | hR0
    · have hcg : ContinuousOn g (closedBall c R) := by
        simpa [closure_ball c hRpos.ne'] using hg.continuousOn
      refine continuous_norm.comp (hcg.comp_continuous ?_ fun θ ↦ ?_)
      · unfold circleMap
        fun_prop
      · exact closedBall_subset_closedBall hρR (circleMap_mem_closedBall c hρ0 θ)
    · have hρz : ρ = 0 := le_antisymm (hρR.trans hR0) hρ0
      subst hρz
      simpa [circleMap_zero_radius] using continuous_const
  have hper : Function.Periodic (fun θ : ℝ ↦ ‖g (circleMap c ρ θ)‖) (2 * Real.pi) := fun θ ↦ by
    simp [periodic_circleMap c ρ θ]
  have hshift : (∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap c ρ θ)‖) =
      ∫ θ in -Real.pi..Real.pi, ‖g (circleMap c ρ θ)‖ := by
    have hp := hper.intervalIntegral_add_eq 0 (-Real.pi)
    have hring : -Real.pi + 2 * Real.pi = Real.pi := by ring
    simpa [hring] using hp
  have hnorm_le : 2 * Real.pi * ‖g c‖ ≤ ∫ θ in -Real.pi..Real.pi, ‖g (circleMap c ρ θ)‖ := by
    have h1 : ‖g c‖ = ‖(2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, g (circleMap c ρ θ)‖ := by
      rw [← havg, Real.circleAverage_def]
    have h2 : ‖(2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, g (circleMap c ρ θ)‖ ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap c ρ θ)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Real.two_pi_pos]
      gcongr
      exact intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
    rw [← hshift]
    calc
      2 * Real.pi * ‖g c‖
        ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap c ρ θ)‖) := by
          gcongr
          exact h1.le.trans h2
      _ = ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap c ρ θ)‖ :=
          mul_inv_cancel_left₀ Real.two_pi_pos.ne' _
  have hpt : ∀ θ ∈ Icc (-Real.pi) Real.pi,
      2 * ‖g c‖ * ‖g (circleMap c ρ θ)‖ - ‖g c‖ ^ 2 ≤ ‖g (circleMap c ρ θ)‖ ^ 2 := fun θ _ ↦ by
    nlinarith [sq_nonneg (‖g (circleMap c ρ θ)‖ - ‖g c‖)]
  have hint1a : IntervalIntegrable (fun θ ↦ 2 * ‖g c‖ * ‖g (circleMap c ρ θ)‖)
      volume (-Real.pi) Real.pi :=
    (hcont_θ.const_mul (2 * ‖g c‖)).intervalIntegrable (-Real.pi) Real.pi
  have hint1b : IntervalIntegrable (fun _ : ℝ ↦ ‖g c‖ ^ 2) volume (-Real.pi) Real.pi :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun θ ↦ ‖g (circleMap c ρ θ)‖ ^ 2) volume (-Real.pi) Real.pi :=
    (hcont_θ.pow 2).intervalIntegrable (-Real.pi) Real.pi
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint_ineq := intervalIntegral.integral_mono_on hpi_le (hint1a.sub hint1b) hint2 hpt
  rw [intervalIntegral.integral_sub hint1a hint1b, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hint_ineq
  have hlen : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hlen, smul_eq_mul] at hint_ineq
  nlinarith [norm_nonneg (g c)]

/-- **Planar Disc Bergman–Cauchy Inequality.** For any `g : ℂ → ℂ` satisfying
`DiffContOnCl ℂ g (Metric.ball c R)` (`0 < R`), `‖g c‖ ^ 2` is bounded above by the planar disc
average `(Real.pi * R ^ 2)⁻¹ * ∫ w in Metric.ball c R, ‖g w‖ ^ 2`. -/
theorem norm_sq_le_ball_average_of_diffContOnCl {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DiffContOnCl ℂ g (ball c R)) :
    ‖g c‖ ^ 2 ≤ (Real.pi * R ^ 2)⁻¹ * ∫ w in ball c R, ‖g w‖ ^ 2 := by
  have hcont_g : ContinuousOn g (closedBall c R) := by
    simpa [closure_ball c hR.ne'] using hg.continuousOn
  have hcont_sq : ContinuousOn (fun w ↦ ‖g w‖ ^ 2) {w : ℂ | 0 ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ R} := by
    rw [closedBall_eq_annulus]
    exact (continuous_norm.comp_continuousOn hcont_g).pow 2
  have hpolar := TauCeti.integral_annulus_eq_integral_circleMap (le_refl (0 : ℝ)) hR.le hcont_sq
  rw [closedBall_eq_annulus] at hpolar
  have hae : (∫ w in ball c R, ‖g w‖ ^ 2) = ∫ w in closedBall c R, ‖g w‖ ^ 2 :=
    setIntegral_congr_set (ball_ae_eq_closedBall_complex c R)
  have hP_cont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * ‖g (circleMap c p.1 p.2)‖ ^ 2)
      (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) := by
    refine continuousOn_fst.mul ((continuous_norm.comp_continuousOn (hcont_g.comp ?_ ?_)).pow 2)
    · unfold circleMap
      fun_prop
    · rintro ⟨ρ, θ⟩ ⟨hρ, _⟩
      exact closedBall_subset_closedBall hρ.2 (circleMap_mem_closedBall c hρ.1 θ)
  have hP_int : Integrable (fun p : ℝ × ℝ ↦ p.1 * ‖g (circleMap c p.1 p.2)‖ ^ 2)
      ((volume.restrict (Icc 0 R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact hP_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hslice_eq : (fun ρ : ℝ ↦ ρ * ∫ θ in -Real.pi..Real.pi, ‖g (circleMap c ρ θ)‖ ^ 2) =
      fun ρ : ℝ ↦ ∫ θ in Icc (-Real.pi) Real.pi, ρ * ‖g (circleMap c ρ θ)‖ ^ 2 := by
    ext ρ
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hint_lhs : IntervalIntegrable (fun ρ : ℝ ↦ 2 * Real.pi * ‖g c‖ ^ 2 * ρ) volume 0 R :=
    (continuous_id.const_mul (2 * Real.pi * ‖g c‖ ^ 2)).intervalIntegrable 0 R
  have hint_rhs : IntervalIntegrable
      (fun ρ : ℝ ↦ ρ * ∫ θ in -Real.pi..Real.pi, ‖g (circleMap c ρ θ)‖ ^ 2) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le, hslice_eq]
    exact (IntegrableOn.mono_set hP_int.integral_prod_left Ioc_subset_Icc_self)
  have hrad_pt : ∀ ρ ∈ Icc 0 R,
      2 * Real.pi * ‖g c‖ ^ 2 * ρ ≤ ρ * ∫ θ in -Real.pi..Real.pi, ‖g (circleMap c ρ θ)‖ ^ 2 :=
    fun ρ ⟨hρ0, hρR⟩ ↦ by nlinarith [two_pi_mul_norm_sq_le_circle_integral hg hρ0 hρR]
  have hrad_ineq := intervalIntegral.integral_mono_on hR.le hint_lhs hint_rhs hrad_pt
  have hlhs_val : (∫ ρ in (0 : ℝ)..R, 2 * Real.pi * ‖g c‖ ^ 2 * ρ) =
      Real.pi * R ^ 2 * ‖g c‖ ^ 2 := by
    have hp1 : (∫ ρ in (0 : ℝ)..R, ρ ^ 1) = (R ^ (1 + 1) - 0 ^ (1 + 1)) / ((1 : ℕ) + 1 : ℝ) :=
      integral_pow 1
    simp only [pow_one, Nat.cast_one] at hp1
    rw [intervalIntegral.integral_const_mul, hp1]
    ring
  rw [hlhs_val] at hrad_ineq
  have htot : Real.pi * R ^ 2 * ‖g c‖ ^ 2 ≤ ∫ w in ball c R, ‖g w‖ ^ 2 := by
    rw [hae, hpolar]
    simpa [smul_eq_mul] using hrad_ineq
  have hvol_pos : 0 < Real.pi * R ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hR)
  calc
    ‖g c‖ ^ 2 = (Real.pi * R ^ 2)⁻¹ * (Real.pi * R ^ 2 * ‖g c‖ ^ 2) := by
      rw [inv_mul_cancel_left₀ hvol_pos.ne']
    _ ≤ (Real.pi * R ^ 2)⁻¹ * ∫ w in ball c R, ‖g w‖ ^ 2 :=
      mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hvol_pos.le)

/-- **Separately Holomorphic Functions Satisfy `IsPolydiscSubmean`.** -/
theorem isPolydiscSubmean_norm_sq_of_diffContOnCl {f : (Fin n → ℂ) → ℂ} {z₀ : Fin n → ℂ}
    {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) (hf_cont : ContinuousOn f (closedPolydisc z₀ r))
    (hf_holo : ∀ z ∈ closedPolydisc z₀ r, ∀ j : Fin n,
      DiffContOnCl ℂ (fun w ↦ f (Function.update z j w)) (ball (z₀ j) (r j))) :
    IsPolydiscSubmean (fun z ↦ ‖f z‖ ^ 2) z₀ r := by
  refine ⟨(continuous_norm.comp_continuousOn hf_cont).pow 2, fun _ _ ↦ sq_nonneg _,
    fun z hz j hzj ↦ ?_⟩
  have h1d := norm_sq_le_ball_average_of_diffContOnCl (hr j) (hf_holo z hz j)
  have hcenter : Function.update z j (z₀ j) = z := by
    rw [← hzj, Function.update_eq_self]
  rwa [hcenter, ← hzj] at h1d

private lemma differentiable_update_coord (z : Fin n → ℂ) (j : Fin n) :
    Differentiable ℂ (fun w : ℂ ↦ Function.update z j w) := by
  rw [differentiable_pi]
  intro i
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self]
    fun_prop
  · simp only [Function.update_of_ne hij]
    exact differentiable_const (z i)

/-- Any function holomorphic on a set `U ⊇ closedPolydisc z₀ r` (`∀ j, 0 < r j`)
satisfies `IsPolydiscSubmean (fun z ↦ ‖f z‖ ^ 2) z₀ r`. -/
theorem isPolydiscSubmean_norm_sq_of_differentiableOn {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    {z₀ : Fin n → ℂ} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hsub : closedPolydisc z₀ r ⊆ U) (hf : DifferentiableOn ℂ f U) :
    IsPolydiscSubmean (fun z ↦ ‖f z‖ ^ 2) z₀ r := by
  refine isPolydiscSubmean_norm_sq_of_diffContOnCl hr (hf.continuousOn.mono hsub) fun z hz j ↦ ?_
  have hdiff_pre : DifferentiableOn ℂ (fun w ↦ f (Function.update z j w))
      ((fun w ↦ Function.update z j w) ⁻¹' U) :=
    hf.comp (differentiable_update_coord z j).differentiableOn fun _ hw ↦ hw
  have hsub_pre : closure (ball (z₀ j) (r j)) ⊆ (fun w ↦ Function.update z j w) ⁻¹' U := by
    rw [closure_ball (z₀ j) (hr j).ne']
    exact fun _ hw ↦ hsub (update_mem_closedPolydisc hz j hw)
  exact (hdiff_pre.mono hsub_pre).diffContOnCl

/-- Every entire function `f : (Fin n → ℂ) → ℂ` satisfies `IsPolydiscSubmean` on positive-radius
polydiscs. -/
theorem isPolydiscSubmean_norm_sq_of_differentiable {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (z₀ : Fin n → ℂ) {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) :
    IsPolydiscSubmean (fun z ↦ ‖f z‖ ^ 2) z₀ r :=
  isPolydiscSubmean_norm_sq_of_differentiableOn hr (subset_univ _) hf.differentiableOn

/-- Evaluation of any `P : MvPolynomial (Fin n) ℂ` is complex differentiable on `Fin n → ℂ`. -/
theorem differentiable_mvPolynomial_eval (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

/-- Every multivariate complex polynomial `P : MvPolynomial (Fin n) ℂ` produces an
`IsPolydiscSubmean` witness `fun z ↦ ‖MvPolynomial.eval z P‖ ^ 2` on positive-radius polydiscs. -/
theorem isPolydiscSubmean_mvPolynomial (P : MvPolynomial (Fin n) ℂ) (z₀ : Fin n → ℂ)
    {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) :
    IsPolydiscSubmean (fun z ↦ ‖MvPolynomial.eval z P‖ ^ 2) z₀ r :=
  isPolydiscSubmean_norm_sq_of_differentiable (differentiable_mvPolynomial_eval P) z₀ hr

/-- **Polydisc Bergman–Cauchy Inequality (Separately Holomorphic Form).** -/
theorem norm_sq_le_polydisc_average_of_diffContOnCl {f : (Fin n → ℂ) → ℂ} {z₀ : Fin n → ℂ}
    {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) (hf_cont : ContinuousOn f (closedPolydisc z₀ r))
    (hf_holo : ∀ z ∈ closedPolydisc z₀ r, ∀ j : Fin n,
      DiffContOnCl ℂ (fun w ↦ f (Function.update z j w)) (ball (z₀ j) (r j))) :
    ‖f z₀‖ ^ 2 ≤ (Real.pi ^ n * ∏ j : Fin n, (r j) ^ 2)⁻¹ * ∫ z in openPolydisc z₀ r, ‖f z‖ ^ 2 :=
  (isPolydiscSubmean_norm_sq_of_diffContOnCl hr hf_cont hf_holo).le_polydisc_average hr

/-- **Uniform-Polydisc Bergman–Cauchy Inequality (Separately Holomorphic Form).** -/
theorem norm_sq_le_uniformPolydisc_average_of_diffContOnCl {f : (Fin n → ℂ) → ℂ}
    {z₀ : Fin n → ℂ} {r : ℝ} (hr : 0 < r)
    (hf_cont : ContinuousOn f (closedPolydisc z₀ (fun _ ↦ r)))
    (hf_holo : ∀ z ∈ closedPolydisc z₀ (fun _ ↦ r), ∀ j : Fin n,
      DiffContOnCl ℂ (fun w ↦ f (Function.update z j w)) (ball (z₀ j) r)) :
    ‖f z₀‖ ^ 2 ≤ (Real.pi ^ n * r ^ (2 * n))⁻¹ * ∫ z in uniformPolydisc z₀ r, ‖f z‖ ^ 2 :=
  (isPolydiscSubmean_norm_sq_of_diffContOnCl (fun _ ↦ hr) hf_cont
    hf_holo).le_uniformPolydisc_average hr

private lemma le_of_forall_pow_mul_le {m : ℕ} {a B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, t ^ m * a ≤ B) : a ≤ B := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hhalf := h (1 / 2) ⟨by norm_num, by norm_num⟩
    simpa using hhalf
  · by_contra hnot
    have hlt : B < a := lt_of_not_ge hnot
    have ha_pos : 0 < a := hB.trans_lt hlt
    have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    let δ : ℝ := (a - B) / (2 * (m : ℝ) * a)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
    have hδ_le_half : δ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have ht_mem : 1 - δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hbern := one_add_mul_le_pow (a := -δ) (by linarith) m
    have hmδ : (m : ℝ) * δ = (a - B) / (2 * a) := by
      dsimp only [δ]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
    have hlow : (a + B) / 2 ≤ (1 - δ) ^ m * a := by
      have h1 : (1 - (m : ℝ) * δ) * a ≤ (1 - δ) ^ m * a := by
        refine mul_le_mul_of_nonneg_right ?_ ha_pos.le
        simpa [sub_eq_add_neg] using hbern
      have h2 : (1 - (m : ℝ) * δ) * a = (a + B) / 2 := by
        rw [hmδ]
        have ha_ne : a ≠ 0 := ha_pos.ne'
        field_simp [ha_ne]
        ring
      rwa [h2] at h1
    linarith [h (1 - δ) ht_mem]

/-- **Polydisc Bergman–Cauchy Inequality (Open-Polydisc Bergman Space Form).** -/
theorem norm_sq_le_polydisc_average_of_differentiableOn {f : (Fin n → ℂ) → ℂ} {z₀ : Fin n → ℂ}
    {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) (hf : DifferentiableOn ℂ f (openPolydisc z₀ r))
    (hint : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (openPolydisc z₀ r) volume) :
    ‖f z₀‖ ^ 2 ≤
      (Real.pi ^ n * ∏ j : Fin n, (r j) ^ 2)⁻¹ * ∫ z in openPolydisc z₀ r, ‖f z‖ ^ 2 := by
  have hvol_nonneg : 0 ≤ (Real.pi ^ n * ∏ j : Fin n, (r j) ^ 2)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (pow_nonneg Real.pi_pos.le n)
      (Finset.prod_nonneg fun j _ ↦ sq_nonneg (r j)))
  have hB_nonneg : 0 ≤ (Real.pi ^ n * ∏ j : Fin n, (r j) ^ 2)⁻¹ *
      ∫ z in openPolydisc z₀ r, ‖f z‖ ^ 2 :=
    mul_nonneg hvol_nonneg (setIntegral_nonneg (isOpen_openPolydisc z₀ r).measurableSet
      fun _ _ ↦ sq_nonneg _)
  refine le_of_forall_pow_mul_le (m := 2 * n) hB_nonneg fun t ⟨ht0, ht1⟩ ↦ ?_
  have htr_pos : ∀ j, 0 < t * r j := fun j ↦ mul_pos ht0 (hr j)
  have hsub_cl : closedPolydisc z₀ (fun j ↦ t * r j) ⊆ openPolydisc z₀ r :=
    fun _ hz j ↦ (hz j).trans_lt (mul_lt_of_lt_one_left (hr j) ht1)
  have hsub_op : openPolydisc z₀ (fun j ↦ t * r j) ⊆ openPolydisc z₀ r :=
    (openPolydisc_subset_closedPolydisc z₀ _).trans hsub_cl
  have hstep := (isPolydiscSubmean_norm_sq_of_differentiableOn htr_pos
    hsub_cl hf).le_polydisc_average htr_pos
  have hint_le := setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _)
    (Eventually.of_forall hsub_op)
  have hprod_eq : (∏ j : Fin n, (t * r j) ^ 2) = t ^ (2 * n) * ∏ j : Fin n, (r j) ^ 2 := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have ht_pow_pos : 0 < t ^ (2 * n) := pow_pos ht0 (2 * n)
  calc
    t ^ (2 * n) * ‖f z₀‖ ^ 2
      ≤ t ^ (2 * n) * ((Real.pi ^ n * ∏ j : Fin n, (t * r j) ^ 2)⁻¹ *
          ∫ z in openPolydisc z₀ (fun j ↦ t * r j), ‖f z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep ht_pow_pos.le
    _ = (Real.pi ^ n * ∏ j : Fin n, (r j) ^ 2)⁻¹ *
          ∫ z in openPolydisc z₀ (fun j ↦ t * r j), ‖f z‖ ^ 2 := by
        rw [hprod_eq]
        have ht_ne : t ^ (2 * n) ≠ 0 := ht_pow_pos.ne'
        field_simp [ht_ne]
    _ ≤ (Real.pi ^ n * ∏ j : Fin n, (r j) ^ 2)⁻¹ * ∫ z in openPolydisc z₀ r, ‖f z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hint_le hvol_nonneg

/-- **Uniform-Polydisc Bergman–Cauchy Inequality (Open-Polydisc Bergman Space Form).** -/
theorem norm_sq_le_uniformPolydisc_average_of_differentiableOn {f : (Fin n → ℂ) → ℂ}
    {z₀ : Fin n → ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (uniformPolydisc z₀ r))
    (hint : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (uniformPolydisc z₀ r) volume) :
    ‖f z₀‖ ^ 2 ≤ (Real.pi ^ n * r ^ (2 * n))⁻¹ * ∫ z in uniformPolydisc z₀ r, ‖f z‖ ^ 2 := by
  have h := norm_sq_le_polydisc_average_of_differentiableOn (fun _ ↦ hr) hf hint
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at h

/-- Multivariate complex polynomial specialization of the uniform-polydisc Bergman–Cauchy bound. -/
theorem norm_sq_mvPolynomial_le_uniformPolydisc_average (P : MvPolynomial (Fin n) ℂ)
    (z₀ : Fin n → ℂ) {r : ℝ} (hr : 0 < r) :
    ‖MvPolynomial.eval z₀ P‖ ^ 2 ≤
      (Real.pi ^ n * r ^ (2 * n))⁻¹ * ∫ z in uniformPolydisc z₀ r, ‖MvPolynomial.eval z P‖ ^ 2 :=
  (isPolydiscSubmean_mvPolynomial P z₀ (fun _ ↦ hr)).le_uniformPolydisc_average hr

end PolydiscSubmean

/-! ### Part 3: Gromov's Metric Oscillation & Radius Optimization (`r_m = r_0 / (m + 1)`) -/

section GromovOptimization

variable {n : ℕ}

/-- **Gromov's Shrinking Radius** `r_m = r₀ / (m + 1)` for tensor power `m : ℕ`. -/
noncomputable def gromovRadius (r₀ : ℝ) (m : ℕ) : ℝ :=
  r₀ / ((m : ℝ) + 1)

/-- Definitional unfolding of `gromovRadius`. -/
theorem gromovRadius_def (r₀ : ℝ) (m : ℕ) : gromovRadius r₀ m = r₀ / ((m : ℝ) + 1) := rfl

/-- Evaluation `@[simp]` lemma for `gromovRadius`. -/
@[simp, grind =]
theorem gromovRadius_apply (r₀ : ℝ) (m : ℕ) : gromovRadius r₀ m = r₀ / ((m : ℝ) + 1) := rfl

/-- Strict positivity of `gromovRadius r₀ m` when `0 < r₀`. -/
theorem gromovRadius_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (m : ℕ) : 0 < gromovRadius r₀ m :=
  div_pos hr₀ (by positivity)

/-- Upper bound `gromovRadius r₀ m ≤ r₀` when `0 ≤ r₀`. -/
theorem gromovRadius_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (m : ℕ) : gromovRadius r₀ m ≤ r₀ :=
  div_le_self hr₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- Membership `gromovRadius r₀ m ∈ Set.Ioc 0 r₀` when `0 < r₀`. -/
theorem gromovRadius_mem_Ioc {r₀ : ℝ} (hr₀ : 0 < r₀) (m : ℕ) : gromovRadius r₀ m ∈ Ioc 0 r₀ :=
  ⟨gromovRadius_pos hr₀ m, gromovRadius_le hr₀.le m⟩

/-- **Twisted Hermitian Weight Oscillation Bound.** -/
theorem twisted_norm_sq_le_of_oscillation {f : (Fin n → ℂ) → ℂ} {ψ : (Fin n → ℂ) → ℝ}
    {z₀ : Fin n → ℂ} {r r₀ ω : ℝ} (hr : 0 < r) (hrr₀ : r ≤ r₀) (m : ℕ)
    (hf : DifferentiableOn ℂ f (uniformPolydisc z₀ r))
    (hψ : ∀ z ∈ uniformPolydisc z₀ r, |ψ z - ψ z₀| ≤ ω)
    (hint : IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z))
      (uniformPolydisc z₀ r₀) volume) :
    ‖f z₀‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀) ≤
      Real.exp (2 * (m : ℝ) * ω) / (Real.pi ^ n * r ^ (2 * n)) *
        ∫ z in uniformPolydisc z₀ r₀, ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) := by
  have hint_r : IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z))
      (uniformPolydisc z₀ r) volume := hint.mono_set (uniformPolydisc_mono hrr₀)
  have hpt_weight : ∀ z ∈ uniformPolydisc z₀ r,
      ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀) ≤
        Real.exp (2 * (m : ℝ) * ω) * (‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z)) := by
    intro z hz
    have hdiff : ψ z - ψ z₀ ≤ ω := (le_abs_self _).trans (hψ z hz)
    have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hexp_le : Real.exp (-2 * (m : ℝ) * ψ z₀) ≤
        Real.exp (2 * (m : ℝ) * ω + -2 * (m : ℝ) * ψ z) := Real.exp_le_exp.mpr (by nlinarith)
    calc
      ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀)
        ≤ ‖f z‖ ^ 2 * Real.exp (2 * (m : ℝ) * ω + -2 * (m : ℝ) * ψ z) :=
          mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      _ = Real.exp (2 * (m : ℝ) * ω) * (‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z)) := by
          rw [Real.exp_add]
          ring
  have hint_unweighted : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (uniformPolydisc z₀ r) volume := by
    have hmeas : AEStronglyMeasurable (fun z ↦ ‖f z‖ ^ 2)
        (volume.restrict (uniformPolydisc z₀ r)) :=
      ((continuous_norm.comp_continuousOn hf.continuousOn).pow 2).aestronglyMeasurable
        (isOpen_uniformPolydisc z₀ r).measurableSet
    refine ((hint_r.const_mul (Real.exp (2 * (m : ℝ) * ω))).const_mul
      (Real.exp (2 * (m : ℝ) * ψ z₀))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (isOpen_uniformPolydisc z₀ r).measurableSet] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      ‖f z‖ ^ 2 = Real.exp (2 * (m : ℝ) * ψ z₀) *
          (‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀)) := by
        rw [mul_comm (‖f z‖ ^ 2), ← mul_assoc, ← Real.exp_add]
        simp
      _ ≤ Real.exp (2 * (m : ℝ) * ψ z₀) *
          (Real.exp (2 * (m : ℝ) * ω) * (‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z))) :=
        mul_le_mul_of_nonneg_left (hpt_weight z hz) (Real.exp_pos _).le
  have hbc := norm_sq_le_uniformPolydisc_average_of_differentiableOn hr hf hint_unweighted
  have hvol_pos : 0 < Real.pi ^ n * r ^ (2 * n) :=
    mul_pos (pow_pos Real.pi_pos n) (pow_pos hr (2 * n))
  have hint_mono_r := setIntegral_mono_on (hint_unweighted.mul_const _) (hint_r.const_mul _)
    (isOpen_uniformPolydisc z₀ r).measurableSet hpt_weight
  have hint_mono_r₀ := setIntegral_mono_set hint
    (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (Eventually.of_forall (uniformPolydisc_mono hrr₀))
  calc
    ‖f z₀‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀)
      ≤ ((Real.pi ^ n * r ^ (2 * n))⁻¹ * ∫ z in uniformPolydisc z₀ r, ‖f z‖ ^ 2) *
          Real.exp (-2 * (m : ℝ) * ψ z₀) :=
        mul_le_mul_of_nonneg_right hbc (Real.exp_pos _).le
    _ = (Real.pi ^ n * r ^ (2 * n))⁻¹ *
          ∫ z in uniformPolydisc z₀ r, ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀) := by
        rw [mul_assoc, ← integral_mul_const]
    _ ≤ (Real.pi ^ n * r ^ (2 * n))⁻¹ *
          ∫ z in uniformPolydisc z₀ r,
            Real.exp (2 * (m : ℝ) * ω) * (‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z)) :=
        mul_le_mul_of_nonneg_left hint_mono_r (inv_nonneg.mpr hvol_pos.le)
    _ = Real.exp (2 * (m : ℝ) * ω) / (Real.pi ^ n * r ^ (2 * n)) *
          ∫ z in uniformPolydisc z₀ r, ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) := by
        rw [integral_const_mul, div_eq_mul_inv]
        ring
    _ ≤ Real.exp (2 * (m : ℝ) * ω) / (Real.pi ^ n * r ^ (2 * n)) *
          ∫ z in uniformPolydisc z₀ r₀, ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) :=
        mul_le_mul_of_nonneg_left hint_mono_r₀ (div_nonneg (Real.exp_pos _).le hvol_pos.le)

/-- Convenience version of `twisted_norm_sq_le_of_oscillation` for `f` and `ψ` continuous on
`closedPolydisc z₀ (fun _ ↦ r₀)`. -/
theorem twisted_norm_sq_le_of_oscillation_continuousOn {f : (Fin n → ℂ) → ℂ}
    {ψ : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ} {r r₀ ω : ℝ} (hr : 0 < r) (hrr₀ : r ≤ r₀) (m : ℕ)
    (hf : DifferentiableOn ℂ f (uniformPolydisc z₀ r₀))
    (hf_cont : ContinuousOn f (closedPolydisc z₀ (fun _ ↦ r₀)))
    (hψ_cont : ContinuousOn ψ (closedPolydisc z₀ (fun _ ↦ r₀)))
    (hψ : ∀ z ∈ uniformPolydisc z₀ r, |ψ z - ψ z₀| ≤ ω) :
    ‖f z₀‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀) ≤
      Real.exp (2 * (m : ℝ) * ω) / (Real.pi ^ n * r ^ (2 * n)) *
        ∫ z in uniformPolydisc z₀ r₀, ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) := by
  have hc : ContinuousOn (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z))
      (closedPolydisc z₀ (fun _ ↦ r₀)) :=
    ((continuous_norm.comp_continuousOn hf_cont).pow 2).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ_cont))
  exact twisted_norm_sq_le_of_oscillation hr hrr₀ m (hf.mono (uniformPolydisc_mono hrr₀)) hψ
    ((hc.integrableOn_compact (isCompact_closedPolydisc z₀ _)).mono_set
      (openPolydisc_subset_closedPolydisc z₀ _))

/-- **Gromov's Radius Optimization Theorem (Lipschitz Metric Potential).** Choosing
`r_m = r₀ / (m + 1)` yields polynomial `((m : ℝ) + 1) ^ (2 * n)` distortion for all `m : ℕ`. -/
theorem twisted_norm_sq_le_gromov_lipschitz {f : (Fin n → ℂ) → ℂ} {ψ : (Fin n → ℂ) → ℝ}
    {z₀ : Fin n → ℂ} {r₀ K : ℝ} (hr₀ : 0 < r₀) (hK : 0 ≤ K) (m : ℕ)
    (hf : DifferentiableOn ℂ f (uniformPolydisc z₀ r₀))
    (hψ : ∀ r ∈ Ioc 0 r₀, ∀ z ∈ uniformPolydisc z₀ r, |ψ z - ψ z₀| ≤ K * r)
    (hint : IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z))
      (uniformPolydisc z₀ r₀) volume) :
    ‖f z₀‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀) ≤
      (Real.exp (2 * K * r₀) / (Real.pi ^ n * r₀ ^ (2 * n))) * ((m : ℝ) + 1) ^ (2 * n) *
        ∫ z in uniformPolydisc z₀ r₀, ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) := by
  have hrm_mem : gromovRadius r₀ m ∈ Ioc 0 r₀ := gromovRadius_mem_Ioc hr₀ m
  have hstep := twisted_norm_sq_le_of_oscillation hrm_mem.1 hrm_mem.2 m
    (hf.mono (uniformPolydisc_mono hrm_mem.2)) (hψ (gromovRadius r₀ m) hrm_mem) hint
  have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
  have hexp_le : Real.exp (2 * (m : ℝ) * (K * gromovRadius r₀ m)) ≤ Real.exp (2 * K * r₀) := by
    refine Real.exp_le_exp.mpr ?_
    rw [gromovRadius_apply]
    have hfrac : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one hm1_pos).mpr (by linarith)
    calc
      2 * (m : ℝ) * (K * (r₀ / ((m : ℝ) + 1)))
        = 2 * K * r₀ * ((m : ℝ) / ((m : ℝ) + 1)) := by ring
      _ ≤ 2 * K * r₀ * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 2 * K * r₀ := mul_one _
  have hrad_inv : (Real.pi ^ n * gromovRadius r₀ m ^ (2 * n))⁻¹ =
      ((m : ℝ) + 1) ^ (2 * n) / (Real.pi ^ n * r₀ ^ (2 * n)) := by
    rw [gromovRadius_apply, div_pow]
    have hpi_ne : Real.pi ^ n ≠ 0 := (pow_pos Real.pi_pos n).ne'
    have hr₀_ne : r₀ ^ (2 * n) ≠ 0 := (pow_pos hr₀ (2 * n)).ne'
    have hm1_ne : ((m : ℝ) + 1) ^ (2 * n) ≠ 0 := (pow_pos hm1_pos (2 * n)).ne'
    field_simp [hpi_ne, hr₀_ne, hm1_ne]
  have hint_nonneg : 0 ≤ ∫ z in uniformPolydisc z₀ r₀,
      ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) :=
    setIntegral_nonneg (isOpen_uniformPolydisc z₀ r₀).measurableSet fun _ _ ↦
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  calc
    ‖f z₀‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀)
      ≤ Real.exp (2 * (m : ℝ) * (K * gromovRadius r₀ m)) *
          (Real.pi ^ n * gromovRadius r₀ m ^ (2 * n))⁻¹ *
            ∫ z in uniformPolydisc z₀ r₀, ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) := by
        simpa only [div_eq_mul_inv] using hstep
    _ ≤ Real.exp (2 * K * r₀) * (((m : ℝ) + 1) ^ (2 * n) / (Real.pi ^ n * r₀ ^ (2 * n))) *
          ∫ z in uniformPolydisc z₀ r₀, ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) := by
        rw [← hrad_inv]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le ?_) hint_nonneg
        exact inv_nonneg.mpr (mul_nonneg (pow_nonneg Real.pi_pos.le n)
          (pow_nonneg hrm_mem.1.le (2 * n)))
    _ = (Real.exp (2 * K * r₀) / (Real.pi ^ n * r₀ ^ (2 * n))) * ((m : ℝ) + 1) ^ (2 * n) *
          ∫ z in uniformPolydisc z₀ r₀, ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) := by ring

/-- Metric `dist` formulation of Gromov's Lipschitz radius-optimization theorem. -/
theorem twisted_norm_sq_le_gromov_lipschitz_dist {f : (Fin n → ℂ) → ℂ} {ψ : (Fin n → ℂ) → ℝ}
    {z₀ : Fin n → ℂ} {r₀ K : ℝ} (hr₀ : 0 < r₀) (hK : 0 ≤ K) (m : ℕ)
    (hf : DifferentiableOn ℂ f (uniformPolydisc z₀ r₀))
    (hψ : ∀ z ∈ uniformPolydisc z₀ r₀, |ψ z - ψ z₀| ≤ K * dist z z₀)
    (hint : IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z))
      (uniformPolydisc z₀ r₀) volume) :
    ‖f z₀‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀) ≤
      (Real.exp (2 * K * r₀) / (Real.pi ^ n * r₀ ^ (2 * n))) * ((m : ℝ) + 1) ^ (2 * n) *
        ∫ z in uniformPolydisc z₀ r₀, ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) := by
  refine twisted_norm_sq_le_gromov_lipschitz hr₀ hK m hf (fun r hr z hz ↦ ?_) hint
  have hzr₀ : z ∈ uniformPolydisc z₀ r₀ := uniformPolydisc_mono hr.2 hz
  rw [uniformPolydisc_eq_ball z₀ hr.1, mem_ball] at hz
  exact (hψ z hzr₀).trans (mul_le_mul_of_nonneg_left hz.le hK)

/-- **Continuous Metric Potential Subexponential Distortion Theorem.** -/
theorem exists_subexponential_distortion_of_modulus {ψ : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ}
    {r₀ : ℝ} (hψ : ∀ ε > 0, ∃ r_ε ∈ Ioc 0 r₀, ∀ z ∈ uniformPolydisc z₀ r_ε, |ψ z - ψ z₀| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε : ℝ, ∀ (m : ℕ) (f : (Fin n → ℂ) → ℂ),
      DifferentiableOn ℂ f (uniformPolydisc z₀ r₀) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z))
        (uniformPolydisc z₀ r₀) volume →
      ‖f z₀‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀) ≤
        Real.exp (2 * (m : ℝ) * ε + C_ε) *
          ∫ z in uniformPolydisc z₀ r₀, ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) := by
  rcases hψ ε hε with ⟨r_ε, ⟨hr_pos, hr_le⟩, hosc⟩
  have hvol_pos : 0 < Real.pi ^ n * r_ε ^ (2 * n) :=
    mul_pos (pow_pos Real.pi_pos n) (pow_pos hr_pos (2 * n))
  refine ⟨-Real.log (Real.pi ^ n * r_ε ^ (2 * n)), fun m f hf hint ↦ ?_⟩
  have hstep := twisted_norm_sq_le_of_oscillation hr_pos hr_le m
    (hf.mono (uniformPolydisc_mono hr_le)) hosc hint
  have hexp_eq : Real.exp (2 * (m : ℝ) * ε + -Real.log (Real.pi ^ n * r_ε ^ (2 * n))) =
      Real.exp (2 * (m : ℝ) * ε) / (Real.pi ^ n * r_ε ^ (2 * n)) := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log hvol_pos, div_eq_mul_inv]
  rwa [hexp_eq]

/-- Continuity of `ψ` at `z₀` implies the local polydisc oscillation modulus condition. -/
theorem exists_oscillation_le_of_continuousAt {ψ : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ}
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hψ : ContinuousAt ψ z₀) :
    ∀ ε > 0, ∃ r_ε ∈ Ioc 0 r₀, ∀ z ∈ uniformPolydisc z₀ r_ε, |ψ z - ψ z₀| ≤ ε := by
  intro ε hε
  rcases Metric.continuousAt_iff.mp hψ ε hε with ⟨δ, hδ, hball⟩
  refine ⟨min δ r₀, ⟨lt_min hδ hr₀, min_le_right δ r₀⟩, fun z hz ↦ ?_⟩
  rw [uniformPolydisc_eq_ball z₀ (lt_min hδ hr₀), mem_ball] at hz
  exact (Real.dist_eq (ψ z) (ψ z₀) ▸ hball (hz.trans_le (min_le_left δ r₀))).le

/-- Subexponential `2 * m * ε + C_ε` Hermitian distortion directly from `ContinuousAt ψ z₀`. -/
theorem exists_subexponential_distortion_of_continuousAt {ψ : (Fin n → ℂ) → ℝ} {z₀ : Fin n → ℂ}
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hψ : ContinuousAt ψ z₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε : ℝ, ∀ (m : ℕ) (f : (Fin n → ℂ) → ℂ),
      DifferentiableOn ℂ f (uniformPolydisc z₀ r₀) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z))
        (uniformPolydisc z₀ r₀) volume →
      ‖f z₀‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀) ≤
        Real.exp (2 * (m : ℝ) * ε + C_ε) *
          ∫ z in uniformPolydisc z₀ r₀, ‖f z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) :=
  exists_subexponential_distortion_of_modulus (exists_oscillation_le_of_continuousAt hr₀ hψ) hε

end GromovOptimization

/-! ### Part 4: Concrete Multivariate Witnesses, Constant Equality, & Sharpness -/

section WitnessesAndSharpness

/-- The **multivariate coordinate monomial** `z ↦ ∏ j : Fin n, (z j) ^ (k j)` on `Fin n → ℂ`. -/
def polydiscMonomial {n : ℕ} (k : Fin n → ℕ) (z : Fin n → ℂ) : ℂ :=
  ∏ j : Fin n, (z j) ^ (k j)

/-- Definitional unfolding of `polydiscMonomial`. -/
theorem polydiscMonomial_def {n : ℕ} (k : Fin n → ℕ) :
    polydiscMonomial k = fun z ↦ ∏ j : Fin n, (z j) ^ (k j) := rfl

/-- Pointwise `@[simp]` evaluation of `polydiscMonomial`. -/
@[simp, grind =]
theorem polydiscMonomial_apply {n : ℕ} (k : Fin n → ℕ) (z : Fin n → ℂ) :
    polydiscMonomial k z = ∏ j : Fin n, (z j) ^ (k j) := rfl

/-- Every non-negative constant function satisfies `IsPolydiscSubmean` when `∀ j, 0 < r j`. -/
theorem isPolydiscSubmean_const {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (z₀ : Fin n → ℂ) {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) : IsPolydiscSubmean (fun _ ↦ c) z₀ r := by
  refine ⟨continuousOn_const, fun _ _ ↦ hc, fun z _ j hzj ↦ ?_⟩
  rw [setIntegral_const, smul_eq_mul, Measure.real, hzj, volume_complex_ball_eq (z₀ j) (hr j).le]
  have hpos : 0 < Real.pi * (r j) ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (hr j))
  rw [ENNReal.toReal_ofReal hpos.le, inv_mul_cancel_left₀ hpos.ne']

/-- Every multivariate monomial `polydiscMonomial k` is complex differentiable on `Fin n → ℂ`. -/
theorem differentiable_polydiscMonomial {n : ℕ} (k : Fin n → ℕ) :
    Differentiable ℂ (polydiscMonomial k) := by
  have heq : polydiscMonomial k =
      fun z ↦ MvPolynomial.eval z (∏ j : Fin n, (MvPolynomial.X j) ^ (k j)) := by
    ext z
    simp [map_prod]
  rw [heq]
  exact differentiable_mvPolynomial_eval _

/-- Every squared monomial modulus `fun z ↦ ‖polydiscMonomial k z‖ ^ 2` satisfies
`IsPolydiscSubmean` on positive-radius polydiscs. -/
theorem isPolydiscSubmean_polydiscMonomial {n : ℕ} (k : Fin n → ℕ) (z₀ : Fin n → ℂ)
    {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) :
    IsPolydiscSubmean (fun z ↦ ‖polydiscMonomial k z‖ ^ 2) z₀ r :=
  isPolydiscSubmean_norm_sq_of_differentiable (differentiable_polydiscMonomial k) z₀ hr

/-- Unconditional producer 1 on `Fin 2 → ℂ`: constant `1` on the unit bidisc. -/
theorem isPolydiscSubmean_const_one_fin_two :
    IsPolydiscSubmean (fun _ : Fin 2 → ℂ ↦ (1 : ℝ)) 0 (fun _ ↦ 1) :=
  isPolydiscSubmean_const zero_le_one 0 (fun _ ↦ zero_lt_one)

/-- Unconditional producer 2 on `Fin 2 → ℂ`: bivariate monomials on the unit bidisc. -/
theorem isPolydiscSubmean_monomial_fin_two (k : Fin 2 → ℕ) :
    IsPolydiscSubmean (fun z : Fin 2 → ℂ ↦ ‖polydiscMonomial k z‖ ^ 2) 0 (fun _ ↦ 1) :=
  isPolydiscSubmean_polydiscMonomial k 0 (fun _ ↦ zero_lt_one)

/-- Negative witness 1 on `Fin 2 → ℂ`: constant `-1` fails `IsPolydiscSubmean`. -/
theorem not_isPolydiscSubmean_neg_const_fin_two :
    ¬ IsPolydiscSubmean (fun _ : Fin 2 → ℂ ↦ (-1 : ℝ)) 0 (fun _ ↦ 1) := fun h ↦ by
  linarith [h.nonneg (center_mem_closedPolydisc (z₀ := (0 : Fin 2 → ℂ)) (fun _ ↦ zero_le_one))]

/-- Exact planar solid-disc $L^2$ integral of `w ^ k` on `Metric.ball (0 : ℂ) R` (`0 ≤ R`). -/
theorem setIntegral_ball_norm_pow_sq {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    (∫ w in ball (0 : ℂ) R, ‖w ^ k‖ ^ 2) = Real.pi * R ^ (2 * k + 2) / ((k : ℝ) + 1) := by
  have hae : (∫ w in ball (0 : ℂ) R, ‖w ^ k‖ ^ 2) =
      ∫ w in closedBall (0 : ℂ) R, ‖w ^ k‖ ^ 2 :=
    setIntegral_congr_set (ball_ae_eq_closedBall_complex 0 R)
  have hcont : ContinuousOn (fun w : ℂ ↦ ‖w ^ k‖ ^ 2) {w : ℂ | 0 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ R} :=
    ((continuous_norm.comp (continuous_pow k)).pow 2).continuousOn
  have hpolar := TauCeti.integral_annulus_eq_integral_circleMap (le_refl (0 : ℝ)) hR hcont
  rw [closedBall_eq_annulus] at hpolar
  rw [hae, hpolar]
  have hrad_eq : ∀ ρ ∈ uIcc (0 : ℝ) R,
      ρ • (∫ θ in -Real.pi..Real.pi, ‖circleMap 0 ρ θ ^ k‖ ^ 2) =
        2 * Real.pi * ρ ^ (2 * k + 1) := by
    intro ρ hρ
    rw [uIcc_of_le hR] at hρ
    have hθ_eq : ∀ θ : ℝ, ‖circleMap 0 ρ θ ^ k‖ ^ 2 = ρ ^ (2 * k) := fun θ ↦ by
      rw [norm_pow, norm_circleMap_zero, abs_of_nonneg hρ.1, ← pow_mul, mul_comm]
    simp_rw [hθ_eq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr hrad_eq, intervalIntegral.integral_const_mul,
    integral_pow (2 * k + 1)]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2k2 : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by
    push_cast
    ring
  rw [zero_pow (by positivity), sub_zero, h2k2]
  field_simp [hk_pos.ne']

/-- Negative witness 2 on `Fin 2 → ℂ`: the continuous non-negative radial cap `1 - ‖z 0‖ ^ 2`
fails `IsPolydiscSubmean` on the unit bidisc. -/
theorem not_isPolydiscSubmean_dist_sq_deficit_fin_two :
    ¬ IsPolydiscSubmean (fun z : Fin 2 → ℂ ↦ 1 - ‖z 0‖ ^ 2) 0 (fun _ ↦ 1) := by
  intro h
  have hz0 : (0 : Fin 2 → ℂ) ∈ closedPolydisc 0 (fun _ ↦ 1) :=
    center_mem_closedPolydisc (fun _ ↦ zero_le_one)
  have hsub := h.le_coord_ball_average hz0 0 rfl
  simp only [Pi.zero_apply, mul_one, Function.update_self, norm_zero, sq] at hsub
  have hfin : volume (ball (0 : ℂ) 1) < ⊤ := by
    rw [volume_complex_ball_eq 0 zero_le_one]
    exact ENNReal.ofReal_lt_top
  have hint1 : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) (ball (0 : ℂ) 1) volume :=
    integrableOn_const hfin.ne
  have hint2 : IntegrableOn (fun w : ℂ ↦ ‖w‖ * ‖w‖) (ball (0 : ℂ) 1) volume :=
    ((continuous_norm.mul continuous_norm).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hval : (∫ w in ball (0 : ℂ) 1, (1 - ‖w‖ * ‖w‖)) = Real.pi / 2 := by
    rw [integral_sub hint1 hint2]
    have hc1 : (∫ _ in ball (0 : ℂ) 1, (1 : ℝ)) = Real.pi := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        volume_complex_ball_eq 0 zero_le_one, one_pow, mul_one,
        ENNReal.toReal_ofReal Real.pi_pos.le]
    have hc2 : (∫ w in ball (0 : ℂ) 1, ‖w‖ * ‖w‖) = Real.pi / 2 := by
      have hp := setIntegral_ball_norm_pow_sq zero_le_one 1
      norm_num [sq] at hp ⊢
      exact hp
    rw [hc1, hc2]
    ring
  rw [hval] at hsub
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hhalf : Real.pi⁻¹ * (Real.pi / 2) = 1 / 2 := by field_simp [hpi_ne]
  linarith

/-- Exact Lebesgue integral of `‖c‖ ^ 2` over `openPolydisc z₀ r` (`∀ j, 0 ≤ r j`). -/
theorem setIntegral_openPolydisc_const {n : ℕ} (z₀ : Fin n → ℂ) {r : Fin n → ℝ}
    (hr : ∀ j, 0 ≤ r j) (c : ℂ) :
    (∫ _ in openPolydisc z₀ r, ‖c‖ ^ 2) = (Real.pi ^ n * ∏ j : Fin n, (r j) ^ 2) * ‖c‖ ^ 2 := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_openPolydisc_eq_ofReal_prod z₀ hr]
  have hnn : 0 ≤ Real.pi ^ n * ∏ j : Fin n, (r j) ^ 2 :=
    mul_nonneg (pow_nonneg Real.pi_pos.le n) (Finset.prod_nonneg fun j _ ↦ sq_nonneg (r j))
  rw [ENNReal.toReal_ofReal hnn]

/-- **Exact Equality for Constant Functions** in the uniform-polydisc Bergman–Cauchy bound. -/
theorem norm_sq_const_eq_uniformPolydisc_average {n : ℕ} (z₀ : Fin n → ℂ) {r : ℝ} (hr : 0 < r)
    (c : ℂ) :
    ‖c‖ ^ 2 = (Real.pi ^ n * r ^ (2 * n))⁻¹ * ∫ _ in uniformPolydisc z₀ r, ‖c‖ ^ 2 := by
  rw [uniformPolydisc_def, setIntegral_openPolydisc_const z₀ (fun _ ↦ hr.le) c]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hpos : 0 < Real.pi ^ n * r ^ (2 * n) :=
    mul_pos (pow_pos Real.pi_pos n) (pow_pos hr (2 * n))
  rw [inv_mul_cancel_left₀ hpos.ne']

/-- **Exact Multivariate Monomial $L^2$ Integral on `openPolydisc 0 r`.** -/
theorem setIntegral_openPolydisc_polydiscMonomial_norm_sq {n : ℕ} {r : Fin n → ℝ}
    (hr : ∀ j, 0 ≤ r j) (k : Fin n → ℕ) :
    (∫ z in openPolydisc 0 r, ‖polydiscMonomial k z‖ ^ 2) =
      ∏ j : Fin n, (Real.pi * (r j) ^ (2 * k j + 2) / ((k j : ℝ) + 1)) := by
  have hind : (openPolydisc (0 : Fin n → ℂ) r).indicator
      (fun z ↦ ‖polydiscMonomial k z‖ ^ 2) =
        fun z : Fin n → ℂ ↦ ∏ j : Fin n,
          (ball (0 : ℂ) (r j)).indicator (fun w ↦ ‖w ^ (k j)‖ ^ 2) (z j) := by
    ext z
    by_cases hz : z ∈ openPolydisc 0 r
    · rw [indicator_of_mem hz, polydiscMonomial_apply, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hzj : z j ∈ ball (0 : ℂ) (r j) := by simpa using hz j
      rw [indicator_of_mem hzj]
    · rw [indicator_of_notMem hz]
      simp only [mem_openPolydisc_iff, not_forall, not_lt] at hz
      rcases hz with ⟨j₀, hj₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      have hnot : z j₀ ∉ ball (0 : ℂ) (r j₀) := by simpa [not_lt] using hj₀
      rw [indicator_of_notMem hnot]
  rw [← integral_indicator (isOpen_openPolydisc 0 r).measurableSet, hind]
  rw [integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [integral_indicator isOpen_ball.measurableSet, setIntegral_ball_norm_pow_sq (hr j) (k j)]

/-- Exact $L^2$ integral of `∏ j : Fin n, (z j) ^ m` on the open unit polydisc. -/
theorem setIntegral_unitPolydisc_uniformMonomial_norm_sq (n m : ℕ) :
    (∫ z in uniformPolydisc (0 : Fin n → ℂ) 1, ‖polydiscMonomial (fun _ ↦ m) z‖ ^ 2) =
      Real.pi ^ n / ((m : ℝ) + 1) ^ n := by
  rw [uniformPolydisc_def, setIntegral_openPolydisc_polydiscMonomial_norm_sq (fun _ ↦ zero_le_one)]
  simp [Finset.prod_div_distrib]

/-- **Boundary Peak $(m + 1)^n$ Ratio on the Unit Polydisc.** -/
theorem unitPolydisc_uniformMonomial_boundary_peak_eq (n m : ℕ) :
    ‖polydiscMonomial (fun _ : Fin n ↦ m) (fun _ ↦ 1)‖ ^ 2 =
      (((m : ℝ) + 1) ^ n / Real.pi ^ n) *
        ∫ z in uniformPolydisc (0 : Fin n → ℂ) 1, ‖polydiscMonomial (fun _ ↦ m) z‖ ^ 2 := by
  rw [setIntegral_unitPolydisc_uniformMonomial_norm_sq, polydiscMonomial_apply]
  simp only [one_pow, Finset.prod_const_one, norm_one]
  have hpi_ne : Real.pi ^ n ≠ 0 := (pow_pos Real.pi_pos n).ne'
  have hm_ne : ((m : ℝ) + 1) ^ n ≠ 0 := (pow_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1) n).ne'
  field_simp [hpi_ne, hm_ne]

/-- **Interior $(m + 1)^n$ Peak Growth on the Open Unit Polydisc.** -/
theorem exists_mem_unitPolydisc_uniformMonomial_peak_ge (n m : ℕ) :
    ∃ z ∈ uniformPolydisc (0 : Fin n → ℂ) 1,
      (((m : ℝ) + 1) ^ n / (2 * Real.pi) ^ n) *
        (∫ w in uniformPolydisc (0 : Fin n → ℂ) 1, ‖polydiscMonomial (fun _ ↦ m) w‖ ^ 2) ≤
          ‖polydiscMonomial (fun _ ↦ m) z‖ ^ 2 := by
  let ρ : ℝ := 1 - (4 * ((m : ℝ) + 1))⁻¹
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hinv_pos : 0 < (4 * ((m : ℝ) + 1))⁻¹ := by positivity
  have hinv_le : (4 * ((m : ℝ) + 1))⁻¹ ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ 4 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
  have hρ_pos : 0 < ρ := by linarith
  have hρ_lt : ρ < 1 := by linarith
  refine ⟨fun _ ↦ (ρ : ℂ), fun _ ↦ by simp [abs_of_pos hρ_pos, hρ_lt], ?_⟩
  have hbern : (1 / 2 : ℝ) ≤ ρ ^ (2 * m) := by
    have hb := one_add_mul_le_pow (a := -(4 * ((m : ℝ) + 1))⁻¹) (by linarith) (2 * m)
    have hfrac : (2 * (m : ℝ)) / (4 * ((m : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hstep : (1 / 2 : ℝ) ≤ 1 + ((2 * m : ℕ) : ℝ) * -(4 * ((m : ℝ) + 1))⁻¹ := by
      push_cast
      rw [mul_neg, ← div_eq_mul_inv]
      linarith
    simpa [ρ, sub_eq_add_neg] using hstep.trans hb
  have hval : ‖polydiscMonomial (fun _ : Fin n ↦ m) (fun _ ↦ (ρ : ℂ))‖ ^ 2 =
      (ρ ^ (2 * m)) ^ n := by
    rw [polydiscMonomial_apply, norm_prod, ← Finset.prod_pow]
    simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos, ← pow_mul,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm m 2]
  have hlhs : (((m : ℝ) + 1) ^ n / (2 * Real.pi) ^ n) *
      (∫ w in uniformPolydisc (0 : Fin n → ℂ) 1, ‖polydiscMonomial (fun _ ↦ m) w‖ ^ 2) =
        (1 / 2 : ℝ) ^ n := by
    rw [setIntegral_unitPolydisc_uniformMonomial_norm_sq, mul_pow]
    have hpi_ne : Real.pi ^ n ≠ 0 := (pow_pos Real.pi_pos n).ne'
    have hm_ne : ((m : ℝ) + 1) ^ n ≠ 0 := (pow_pos hm1_pos n).ne'
    have h2 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    field_simp [hpi_ne, hm_ne]
    exact h2.symm
  rw [hlhs, hval]
  exact pow_le_pow_left₀ (by norm_num) hbern n

/-- **Sharpness of the Shrinking-Radius Exponent `2 * n`.** -/
theorem not_exists_subcritical_radius_exponent {n p : ℕ} (hp : p < 2 * n) :
    ¬ ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ f : (Fin n → ℂ) → ℂ, Differentiable ℂ f →
      ‖f 0‖ ^ 2 ≤ C * (r ^ p)⁻¹ * ∫ z in uniformPolydisc (0 : Fin n → ℂ) r, ‖f z‖ ^ 2 := by
  rintro ⟨C, hC⟩
  have h1 := hC 1 ⟨zero_lt_one, le_refl 1⟩ (fun _ ↦ 1) (differentiable_const 1)
  rw [uniformPolydisc_def, setIntegral_openPolydisc_const 0 (fun _ ↦ zero_le_one) 1] at h1
  simp only [norm_one, one_pow, mul_one, inv_one, Finset.prod_const_one] at h1
  have hpi_pos : 0 < Real.pi ^ n := pow_pos Real.pi_pos n
  have hC_pos : 0 < C := by
    by_contra hle
    have hnonpos : C * Real.pi ^ n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hle) hpi_pos.le
    linarith
  let r : ℝ := min 1 (2 * C * Real.pi ^ n + 1)⁻¹
  have hden_pos : 0 < 2 * C * Real.pi ^ n + 1 := by positivity
  have hr_pos : 0 < r := lt_min zero_lt_one (inv_pos.mpr hden_pos)
  have hr_le_one : r ≤ 1 := min_le_left _ _
  have hr_le_inv : r ≤ (2 * C * Real.pi ^ n + 1)⁻¹ := min_le_right _ _
  have hr_test := hC r ⟨hr_pos, hr_le_one⟩ (fun _ ↦ 1) (differentiable_const 1)
  rw [uniformPolydisc_def, setIntegral_openPolydisc_const 0 (fun _ ↦ hr_pos.le) 1] at hr_test
  simp only [norm_one, one_pow, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul] at hr_test
  have hsplit : r ^ (2 * n) = r ^ p * r ^ (2 * n - p) := by
    rw [← pow_add, Nat.add_sub_of_le hp.le]
  have hrp_ne : r ^ p ≠ 0 := (pow_pos hr_pos p).ne'
  have hsimp : C * (r ^ p)⁻¹ * (Real.pi ^ n * r ^ (2 * n)) =
      C * Real.pi ^ n * r ^ (2 * n - p) := by
    rw [hsplit]
    field_simp [hrp_ne]
  rw [hsimp] at hr_test
  have hsub_pos : 1 ≤ 2 * n - p := by omega
  have hpow_le_r : r ^ (2 * n - p) ≤ r := by
    simpa using pow_le_pow_of_le_one hr_pos.le hr_le_one hsub_pos
  have hub : C * Real.pi ^ n * r ^ (2 * n - p) < 1 / 2 := by
    calc
      C * Real.pi ^ n * r ^ (2 * n - p)
        ≤ C * Real.pi ^ n * r :=
          mul_le_mul_of_nonneg_left hpow_le_r (mul_nonneg hC_pos.le hpi_pos.le)
      _ ≤ C * Real.pi ^ n * (2 * C * Real.pi ^ n + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hr_le_inv (mul_nonneg hC_pos.le hpi_pos.le)
      _ < 1 / 2 := by
          rw [← div_eq_mul_inv, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [mul_pos hC_pos hpi_pos]
  linarith

end WitnessesAndSharpness

end AlgebraicGeometry.Arakelov.PolydiscCauchy
