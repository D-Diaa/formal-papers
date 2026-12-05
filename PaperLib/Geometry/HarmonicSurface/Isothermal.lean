module

public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Complex.Beltrami.Linear
public import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm

import PaperLib.Geometry.SymplecticFloer.IsothermalChart
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Isothermal Coordinates and the Harmonic–Minimal Equivalence for Immersed Surfaces

This module provides metric-based isothermal coordinate infrastructure on planar domains in `ℂ` and
its connection to conformal minimal immersions in `EuclideanSpace ℝ (Fin n)`, proved under standard
Lean axioms:

1. **Riemannian metric evaluation, conformality, induced metrics, and 2D mean-curvature trace**
   (`Complex.riemannianMetricEval`, `Complex.IsMetricConformalWithinAt`,
   `Complex.IsMetricConformalAt`, `Complex.IsOrientationPreservingWithinAt`,
   `Complex.IsOrientationPreservingAt`, `Complex.inducedMetricWithin`, `Complex.inducedMetric`,
   `Complex.meanCurvatureVector_eq_inducedMetric_trace`, `Complex.halfBall`,
   `Complex.openHalfBall`).
2. **Harmonicity–minimality equivalence under conformality**
   (`Complex.isHarmonicAtVec_iff_secondFundamentalForm_trace_eq_zero_of_isConformalImmersionAt`,
   `Complex.isHarmonicAtVec_comp_of_meanCurvatureVector_eq_zero`):
   for a `C²` immersion `u : ℂ → EuclideanSpace ℝ (Fin n)` with `TauCeti.meanCurvatureVector u = 0`
   on an open set, any `C²` `inducedMetric u`-conformal reparametrization `u ∘ φ` is harmonic.
3. **Metric rotation operator, Beltrami coefficient, and interior smooth isothermal coordinates**
   (`Complex.metricJCLM`, `Complex.metricBeltramiCoeff`, `Complex.exists_isothermalChart_ball`):
   algebraic properties of `J_M` and `μ_M`, including `‖metricBeltramiCoeff M‖ < 1` and Beltrami
   intertwining `Beltrami.linearMap (metricBeltramiCoeff M) (metricJCLM M v) = I * ...`, together
   with smooth interior isothermal coordinates proved from `TauCeti.exists_isothermalChart` and
   sharpness of positive definiteness (`Complex.not_exists_isMetricConformalAt_degenerate`).

Boundary isothermal coordinates on upper half-balls are established unconditionally in
`PaperLib.Geometry.HarmonicSurface.BoundaryIsothermal`.

## Main declarations

* `Complex.halfBall`, `Complex.openHalfBall`, `Complex.uniqueDiffOn_halfBall`
* `Complex.riemannianMetricEval`, `Complex.IsMetricConformalWithinAt`,
  `Complex.IsMetricConformalAt`, `Complex.IsOrientationPreservingWithinAt`,
  `Complex.IsOrientationPreservingAt`, `Complex.inducedMetricWithin`, `Complex.inducedMetric`,
  `Complex.meanCurvatureVector_eq_inducedMetric_trace`
* `Complex.isHarmonicAtVec_iff_secondFundamentalForm_trace_eq_zero_of_isConformalImmersionAt`,
  `Complex.isHarmonicAtVec_comp_of_meanCurvatureVector_eq_zero`
* `Complex.det_pos_of_posDef_two`, `Complex.metricJCLM`, `Complex.metricJCLM_sq_neg`,
  `Complex.metricJCLM_isometry`, `Complex.metricJCLM_orth`, `Complex.metricJCLM_det_pos`,
  `Complex.contDiffOn_metricJCLM`
* `Complex.metricBeltramiCoeff`, `Complex.norm_metricBeltramiCoeff_lt_one`,
  `Complex.beltrami_linearMap_metricJCLM`, `Complex.contDiffOn_metricBeltramiCoeff`
* `Complex.exists_isothermalChart_ball`, `Complex.not_exists_isMetricConformalAt_degenerate`
-/

public section

noncomputable section

namespace Complex

open Filter Matrix Metric RealInnerProductSpace InnerProductSpace Set Topology
open scoped ContDiff Manifold

/-! ### 1. Half-balls, metric conformality, and induced immersion metrics -/

/-- The upper half-ball `{z : ℂ | dist z c < r ∧ 0 ≤ z.im}`. -/
@[expose] def halfBall (c : ℂ) (r : ℝ) : Set ℂ :=
  Metric.ball c r ∩ {z : ℂ | 0 ≤ z.im}

/-- The open upper half-ball `{z : ℂ | dist z c < r ∧ 0 < z.im}`. -/
@[expose] def openHalfBall (c : ℂ) (r : ℝ) : Set ℂ :=
  Metric.ball c r ∩ {z : ℂ | 0 < z.im}

lemma halfBall_def (c : ℂ) (r : ℝ) :
    halfBall c r = Metric.ball c r ∩ {z : ℂ | 0 ≤ z.im} := rfl

lemma openHalfBall_def (c : ℂ) (r : ℝ) :
    openHalfBall c r = Metric.ball c r ∩ {z : ℂ | 0 < z.im} := rfl

@[simp, grind =]
lemma mem_halfBall {c z : ℂ} {r : ℝ} :
    z ∈ halfBall c r ↔ dist z c < r ∧ 0 ≤ z.im := Iff.rfl

@[simp, grind =]
lemma mem_openHalfBall {c z : ℂ} {r : ℝ} :
    z ∈ openHalfBall c r ↔ dist z c < r ∧ 0 < z.im := Iff.rfl

lemma openHalfBall_subset_halfBall (c : ℂ) (r : ℝ) :
    openHalfBall c r ⊆ halfBall c r := fun _ hz ↦ by
  rw [mem_openHalfBall] at hz
  rw [mem_halfBall]
  exact ⟨hz.1, hz.2.le⟩

lemma isOpen_openHalfBall (c : ℂ) (r : ℝ) : IsOpen (openHalfBall c r) :=
  Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)

lemma convex_halfBall (c : ℂ) (r : ℝ) : Convex ℝ (halfBall c r) :=
  (convex_ball c r).inter <| by
    intro x hx y hy a b ha hb _
    simp only [mem_ofPred_eq, add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- `halfBall c r` satisfies `UniqueDiffOn ℝ` whenever `c.im = 0` and `0 < r`. -/
theorem uniqueDiffOn_halfBall {c : ℂ} (hc : c.im = 0) {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (halfBall c r) := by
  refine uniqueDiffOn_convex (convex_halfBall c r) ?_
  refine ⟨c + ((r / 2 : ℝ) : ℂ) * Complex.I, interior_maximal (openHalfBall_subset_halfBall c r)
    (isOpen_openHalfBall c r) ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  · simp [hc, hr]

private def complexToVec2 (v : ℂ) : Fin 2 → ℝ
  | 0 => v.re
  | 1 => v.im

@[simp]
private lemma complexToVec2_zero (v : ℂ) : complexToVec2 v 0 = v.re := rfl

@[simp]
private lemma complexToVec2_one (v : ℂ) : complexToVec2 v 1 = v.im := rfl

private lemma complexToVec2_ne_zero {v : ℂ} (hv : v ≠ 0) : complexToVec2 v ≠ 0 := by
  intro h
  apply hv
  apply Complex.ext
  · simpa using congrFun h 0
  · simpa using congrFun h 1

/-- Evaluation of a `2 × 2` real matrix metric `g` on tangent vectors `v, w : ℂ`. -/
@[expose] def riemannianMetricEval (g : Matrix (Fin 2) (Fin 2) ℝ) (v w : ℂ) : ℝ :=
  v.re * (g 0 0 * w.re + g 0 1 * w.im) + v.im * (g 1 0 * w.re + g 1 1 * w.im)

lemma riemannianMetricEval_def (g : Matrix (Fin 2) (Fin 2) ℝ) (v w : ℂ) :
    riemannianMetricEval g v w =
      v.re * (g 0 0 * w.re + g 0 1 * w.im) + v.im * (g 1 0 * w.re + g 1 1 * w.im) :=
  rfl

private lemma riemannianMetricEval_eq_dotProduct (g : Matrix (Fin 2) (Fin 2) ℝ) (v w : ℂ) :
    riemannianMetricEval g v w = complexToVec2 v ⬝ᵥ g *ᵥ complexToVec2 w := by
  simp only [riemannianMetricEval_def, dotProduct, Fin.sum_univ_two, mulVec, complexToVec2_zero,
    complexToVec2_one]

lemma riemannianMetricEval_symm {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.IsHermitian) (v w : ℂ) :
    riemannianMetricEval g v w = riemannianMetricEval g w v := by
  have h01 : g 1 0 = g 0 1 := by simpa using congrArg (fun A : Matrix _ _ ℝ ↦ A 0 1) hg.eq
  simp only [riemannianMetricEval_def, h01]
  ring

lemma riemannianMetricEval_pos {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.PosDef) {v : ℂ}
    (hv : v ≠ 0) : 0 < riemannianMetricEval g v v := by
  rw [riemannianMetricEval_eq_dotProduct]
  simpa using hg.dotProduct_mulVec_pos (complexToVec2_ne_zero hv)

@[simp, grind =]
lemma riemannianMetricEval_one (v w : ℂ) :
    riemannianMetricEval (1 : Matrix (Fin 2) (Fin 2) ℝ) v w = v.re * w.re + v.im * w.im := by
  simp [riemannianMetricEval_def]

lemma riemannianMetricEval_one_self (v : ℂ) :
    riemannianMetricEval (1 : Matrix (Fin 2) (Fin 2) ℝ) v v = ‖v‖ ^ 2 := by
  rw [riemannianMetricEval_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- Standard basis vector `1` (`i = 0`) or `I` (`i = 1`) of `ℂ` over `ℝ`. -/
@[expose] def planeBasisVec (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

@[simp] lemma planeBasisVec_zero : planeBasisVec 0 = 1 := rfl

@[simp] lemma planeBasisVec_one : planeBasisVec 1 = Complex.I := rfl

/-- Pullback of a `2 × 2` real matrix metric `g` along a continuous ℝ-linear map `L : ℂ →L[ℝ] ℂ`. -/
@[expose] def pullbackMetric (g : Matrix (Fin 2) (Fin 2) ℝ) (L : ℂ →L[ℝ] ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ riemannianMetricEval g (L (planeBasisVec i)) (L (planeBasisVec j))

@[simp] lemma pullbackMetric_apply (g : Matrix (Fin 2) (Fin 2) ℝ) (L : ℂ →L[ℝ] ℂ) (i j : Fin 2) :
    pullbackMetric g L i j = riemannianMetricEval g (L (planeBasisVec i)) (L (planeBasisVec j)) :=
  rfl

lemma riemannianMetricEval_pullbackMetric {g : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : g.IsHermitian) (L : ℂ →L[ℝ] ℂ) (u v : ℂ) :
    riemannianMetricEval (pullbackMetric g L) u v = riemannianMetricEval g (L u) (L v) := by
  have h01 : g 1 0 = g 0 1 := by simpa using congrArg (fun A : Matrix _ _ ℝ ↦ A 0 1) hg.eq
  have hLu : L u = u.re • L 1 + u.im • L Complex.I := by
    conv_lhs => rw [show u = u.re • (1 : ℂ) + u.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have hLv : L v = v.re • L 1 + v.im • L Complex.I := by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  simp only [riemannianMetricEval_def, pullbackMetric, Matrix.of_apply, planeBasisVec_zero,
    planeBasisVec_one, h01, hLu, hLv, add_re, add_im, real_smul, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, add_zero]
  ring

lemma posDef_pullbackMetric {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.PosDef)
    {L : ℂ →L[ℝ] ℂ} (hLinj : Function.Injective L) :
    (pullbackMetric g L).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pullbackMetric, riemannianMetricEval_symm hg.isHermitian]
  · let v : ℂ := ⟨x 0, x 1⟩
    have hv : v ≠ 0 := by
      intro h0; apply hx; ext i; fin_cases i
      · simpa [v] using congrArg Complex.re h0
      · simpa [v] using congrArg Complex.im h0
    have hLv : L v ≠ 0 := fun h0 ↦ hv (hLinj (h0.trans (map_zero L).symm))
    have hdot : star x ⬝ᵥ pullbackMetric g L *ᵥ x =
        riemannianMetricEval (pullbackMetric g L) v v := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, riemannianMetricEval_def, v]
    rw [hdot, riemannianMetricEval_pullbackMetric hg.isHermitian L v v]
    exact riemannianMetricEval_pos hg hLv

/-- `φ : ℂ → ℂ` is `g`-conformal within `s` at `z`: the `fderivWithin` vectors `∂_x φ` and
`∂_y φ` have equal `g(φ z)`-norm, are `g(φ z)`-orthogonal, and `∂_x φ ≠ 0`. -/
@[expose] def IsMetricConformalWithinAt (g : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (φ : ℂ → ℂ)
    (s : Set ℂ) (z : ℂ) : Prop :=
  let φx := fderivWithin ℝ φ s z 1
  let φy := fderivWithin ℝ φ s z Complex.I
  riemannianMetricEval (g (φ z)) φx φx = riemannianMetricEval (g (φ z)) φy φy ∧
    riemannianMetricEval (g (φ z)) φx φy = 0 ∧ φx ≠ 0

lemma isMetricConformalWithinAt_iff (g : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (φ : ℂ → ℂ) (s : Set ℂ)
    (z : ℂ) :
    IsMetricConformalWithinAt g φ s z ↔
      riemannianMetricEval (g (φ z)) (fderivWithin ℝ φ s z 1) (fderivWithin ℝ φ s z 1) =
        riemannianMetricEval (g (φ z))
          (fderivWithin ℝ φ s z Complex.I) (fderivWithin ℝ φ s z Complex.I) ∧
      riemannianMetricEval (g (φ z))
          (fderivWithin ℝ φ s z 1) (fderivWithin ℝ φ s z Complex.I) = 0 ∧
      fderivWithin ℝ φ s z 1 ≠ 0 :=
  Iff.rfl

/-- `φ : ℂ → ℂ` is `g`-conformal at `z` (unrestricted derivative). -/
@[expose] def IsMetricConformalAt (g : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (φ : ℂ → ℂ) (z : ℂ) : Prop :=
  IsMetricConformalWithinAt g φ Set.univ z

lemma isMetricConformalAt_iff (g : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (φ : ℂ → ℂ) (z : ℂ) :
    IsMetricConformalAt g φ z ↔
      riemannianMetricEval (g (φ z)) (fderiv ℝ φ z 1) (fderiv ℝ φ z 1) =
        riemannianMetricEval (g (φ z)) (fderiv ℝ φ z Complex.I) (fderiv ℝ φ z Complex.I) ∧
      riemannianMetricEval (g (φ z)) (fderiv ℝ φ z 1) (fderiv ℝ φ z Complex.I) = 0 ∧
      fderiv ℝ φ z 1 ≠ 0 := by
  simp [IsMetricConformalAt, IsMetricConformalWithinAt]

/-- `φ : ℂ → ℂ` is orientation-preserving within `s` at `z`: `det(Dφ_s(z)) > 0`. -/
@[expose] def IsOrientationPreservingWithinAt (φ : ℂ → ℂ) (s : Set ℂ) (z : ℂ) : Prop :=
  let φx := fderivWithin ℝ φ s z 1
  let φy := fderivWithin ℝ φ s z Complex.I
  0 < φx.re * φy.im - φx.im * φy.re

lemma isOrientationPreservingWithinAt_iff (φ : ℂ → ℂ) (s : Set ℂ) (z : ℂ) :
    IsOrientationPreservingWithinAt φ s z ↔
      0 < (fderivWithin ℝ φ s z 1).re * (fderivWithin ℝ φ s z Complex.I).im -
        (fderivWithin ℝ φ s z 1).im * (fderivWithin ℝ φ s z Complex.I).re :=
  Iff.rfl

/-- `φ : ℂ → ℂ` is orientation-preserving at `z`. -/
@[expose] def IsOrientationPreservingAt (φ : ℂ → ℂ) (z : ℂ) : Prop :=
  IsOrientationPreservingWithinAt φ Set.univ z

lemma isOrientationPreservingAt_iff (φ : ℂ → ℂ) (z : ℂ) :
    IsOrientationPreservingAt φ z ↔
      0 < (fderiv ℝ φ z 1).re * (fderiv ℝ φ z Complex.I).im -
        (fderiv ℝ φ z 1).im * (fderiv ℝ φ z Complex.I).re := by
  simp [IsOrientationPreservingAt, IsOrientationPreservingWithinAt]

/-- Induced pullback metric matrix of `u : ℂ → EuclideanSpace ℝ (Fin n)` within `s` at `z`. -/
@[expose] def inducedMetricWithin {n : ℕ} (u : ℂ → EuclideanSpace ℝ (Fin n)) (s : Set ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    ⟪fderivWithin ℝ u s z (planeBasisVec i), fderivWithin ℝ u s z (planeBasisVec j)⟫_ℝ

/-- Induced pullback metric matrix of `u : ℂ → EuclideanSpace ℝ (Fin n)` at `z`. -/
@[expose] def inducedMetric {n : ℕ} (u : ℂ → EuclideanSpace ℝ (Fin n)) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  inducedMetricWithin u Set.univ z

lemma inducedMetricWithin_apply {n : ℕ} (u : ℂ → EuclideanSpace ℝ (Fin n)) (s : Set ℂ) (z : ℂ)
    (i j : Fin 2) :
    inducedMetricWithin u s z i j =
      ⟪fderivWithin ℝ u s z (planeBasisVec i), fderivWithin ℝ u s z (planeBasisVec j)⟫_ℝ :=
  rfl

lemma inducedMetric_apply {n : ℕ} (u : ℂ → EuclideanSpace ℝ (Fin n)) (z : ℂ) (i j : Fin 2) :
    inducedMetric u z i j =
      ⟪fderiv ℝ u z (planeBasisVec i), fderiv ℝ u z (planeBasisVec j)⟫_ℝ := by
  simp [inducedMetric, inducedMetricWithin_apply]

/-- Evaluating `inducedMetricWithin u s z` on `v, w : ℂ` equals `⟪Du_s(z)(v), Du_s(z)(w)⟫`. -/
theorem riemannianMetricEval_inducedMetricWithin {n : ℕ}
    (u : ℂ → EuclideanSpace ℝ (Fin n)) (s : Set ℂ) (z : ℂ) (v w : ℂ) :
    riemannianMetricEval (inducedMetricWithin u s z) v w =
      ⟪fderivWithin ℝ u s z v, fderivWithin ℝ u s z w⟫_ℝ := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  conv_rhs => rw [hv, hw]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, riemannianMetricEval_def, inducedMetricWithin_apply, planeBasisVec_zero,
    planeBasisVec_one]
  ring

/-- Evaluating `inducedMetric u z` on `v, w : ℂ` equals `⟪Du(z)(v), Du(z)(w)⟫`. -/
theorem riemannianMetricEval_inducedMetric {n : ℕ}
    (u : ℂ → EuclideanSpace ℝ (Fin n)) (z : ℂ) (v w : ℂ) :
    riemannianMetricEval (inducedMetric u z) v w = ⟪fderiv ℝ u z v, fderiv ℝ u z w⟫_ℝ := by
  simp [inducedMetric, riemannianMetricEval_inducedMetricWithin]

/-- The induced metric of an immersion (`Function.Injective (fderivWithin ℝ u s z)`) is positive
definite. -/
theorem posDef_inducedMetricWithin {n : ℕ} {u : ℂ → EuclideanSpace ℝ (Fin n)} {s : Set ℂ} {z : ℂ}
    (hinj : Function.Injective (fderivWithin ℝ u s z)) :
    (inducedMetricWithin u s z).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    change ⟪fderivWithin ℝ u s z (planeBasisVec j), fderivWithin ℝ u s z (planeBasisVec i)⟫_ℝ =
      ⟪fderivWithin ℝ u s z (planeBasisVec i), fderivWithin ℝ u s z (planeBasisVec j)⟫_ℝ
    exact real_inner_comm _ _
  · let v : ℂ := ⟨x 0, x 1⟩
    have hv : v ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      · simpa [v] using congrArg Complex.re h0
      · simpa [v] using congrArg Complex.im h0
    have hxv : complexToVec2 v = x := by
      ext i; fin_cases i <;> rfl
    have hdot : star x ⬝ᵥ inducedMetricWithin u s z *ᵥ x =
        riemannianMetricEval (inducedMetricWithin u s z) v v := by
      simp only [star_trivial]
      rw [riemannianMetricEval_eq_dotProduct, hxv]
    rw [hdot, riemannianMetricEval_inducedMetricWithin, real_inner_self_eq_norm_sq]
    have hdv : fderivWithin ℝ u s z v ≠ 0 := fun h0 ↦ hv (hinj (h0.trans (map_zero _).symm))
    exact pow_pos (norm_pos_iff.mpr hdv) 2

/-- Coordinate trace formula for the canonical `TauCeti.meanCurvatureVector` on planar maps
`u : ℂ → EuclideanSpace ℝ (Fin n)`: at every `z : ℂ`, `TauCeti.meanCurvatureVector u z` equals the
inverse-metric trace `∑ i j, (inducedMetric u z)⁻¹ i j • II_u(e_i, e_j)` (both sides vanish when
`Du(z)` is not injective). -/
theorem meanCurvatureVector_eq_inducedMetric_trace {n : ℕ}
    (u : ℂ → EuclideanSpace ℝ (Fin n)) (z : ℂ) :
    TauCeti.meanCurvatureVector u z =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (inducedMetric u z)⁻¹ i j •
          TauCeti.secondFundamentalForm ℝ u z (planeBasisVec i) (planeBasisVec j) := by
  set g := inducedMetric u z
  by_cases hinj : Function.Injective (fderiv ℝ u z)
  · refine (TauCeti.eq_meanCurvatureVector_iff.mpr fun ν ↦ ?_).symm
    set S := TauCeti.shapeOperator u z ν
    let M : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix Complex.basisOneI Complex.basisOneI S
    have hbasis : ∀ k : Fin 2, Complex.basisOneI k = planeBasisVec k := fun k ↦ by
      fin_cases k <;> simp [planeBasisVec]
    have hS_exp : ∀ k : Fin 2,
        S (planeBasisVec k) = M 0 k • planeBasisVec 0 + M 1 k • planeBasisVec 1 := by
      intro k
      have hrep := Complex.basisOneI.sum_repr (S (planeBasisVec k))
      rw [Fin.sum_univ_two, hbasis 0, hbasis 1] at hrep
      rw [← hrep]
      simp [M, LinearMap.toMatrix_apply, hbasis]
    have hmg : ∀ i k : Fin 2,
        ⟪ν, TauCeti.secondFundamentalForm ℝ u z (planeBasisVec i) (planeBasisVec k)⟫_ℝ =
          (Mᵀ * g) i k := by
      intro i k
      rw [← TauCeti.inner_fderiv_shapeOperator_apply hinj]
      change ⟪fderiv ℝ u z (S (planeBasisVec i)), fderiv ℝ u z (planeBasisVec k)⟫_ℝ = (Mᵀ * g) i k
      rw [hS_exp i, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, Matrix.mul_apply, Fin.sum_univ_two]
      simp [g, inducedMetric_apply]
    have hg_pos : g.PosDef := by
      have hinj' : Function.Injective (fderivWithin ℝ u Set.univ z) := by
        simpa [fderivWithin_univ] using hinj
      exact posDef_inducedMetricWithin hinj'
    have hg_det : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp (Matrix.PosDef.isUnit hg_pos)
    have hginv_symm : ∀ i j : Fin 2, g⁻¹ i j = g⁻¹ j i := by
      have hgT : gᵀ = g := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hg_pos.isHermitian.eq
      have htr : g⁻¹ᵀ = g⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hgT]
      intro i j
      simpa using congrArg (fun A : Matrix _ _ ℝ ↦ A j i) htr
    have htrace : LinearMap.trace ℝ ℂ S = ∑ i : Fin 2, M i i := by
      rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI S]
      rfl
    rw [htrace]
    simp only [inner_sum, real_inner_smul_right, hmg]
    calc ∑ i : Fin 2, ∑ j : Fin 2, g⁻¹ i j * (Mᵀ * g) i j
        = ∑ i : Fin 2, ∑ j : Fin 2, (Mᵀ * g) i j * g⁻¹ j i := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hginv_symm i j, mul_comm]
      _ = ∑ i : Fin 2, ((Mᵀ * g) * g⁻¹) i i := by
          refine Finset.sum_congr rfl fun i _ ↦ Matrix.mul_apply.symm
      _ = ∑ i : Fin 2, M i i := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv g hg_det, Matrix.mul_one]
          rfl
  · rw [TauCeti.meanCurvatureVector_of_not_injective hinj]
    have hdet : g.det = 0 := by
      by_contra hdet_ne
      apply hinj
      refine (LinearMap.ker_eq_bot (f := (fderiv ℝ u z : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))).mp ?_
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hdv : fderiv ℝ u z v = 0 := hv
      have hmul : g *ᵥ complexToVec2 v = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, complexToVec2_zero,
          complexToVec2_one, Pi.zero_apply]
        have hv_exp : v = v.re • planeBasisVec 0 + v.im • planeBasisVec 1 := by
          apply Complex.ext <;> simp
        have h0 : ⟪fderiv ℝ u z (planeBasisVec i), fderiv ℝ u z v⟫_ℝ = 0 := by
          rw [hdv, inner_zero_right]
        conv_lhs at h0 => rw [hv_exp]
        simp only [map_add, map_smul, inner_add_right, real_inner_smul_right,
          ← inducedMetric_apply] at h0
        simpa [g, mul_comm] using h0
      have hv0 : complexToVec2 v = 0 := by
        have hinv := congrArg (g⁻¹ *ᵥ ·) hmul
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g (Ne.isUnit hdet_ne), Matrix.one_mulVec,
          Matrix.mulVec_zero] at hinv
        exact hinv
      by_contra hv_ne
      exact complexToVec2_ne_zero hv_ne hv0
    have hginv0 : g⁻¹ = 0 := by
      rw [Matrix.nonsing_inv_apply_not_isUnit g]
      rw [hdet]
      exact not_isUnit_zero
    simp [hginv0]

/-- Entrywise smoothness of `inducedMetricWithin u s` on `s` when `u` is `C^∞` on `s` with
`UniqueDiffOn`. -/
theorem contDiffOn_inducedMetricWithin {n : ℕ} {u : ℂ → EuclideanSpace ℝ (Fin n)} {s : Set ℂ}
    (hs : UniqueDiffOn ℝ s) (hu : ContDiffOn ℝ ∞ u s) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z ↦ inducedMetricWithin u s z i j) s := by
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ u s) s := by
    simpa using hu.fderivWithin hs le_rfl
  have hi : ContDiffOn ℝ ∞ (fun z ↦ fderivWithin ℝ u s z (planeBasisVec i)) s :=
    hfd.clm_apply contDiffOn_const
  have hj : ContDiffOn ℝ ∞ (fun z ↦ fderivWithin ℝ u s z (planeBasisVec j)) s :=
    hfd.clm_apply contDiffOn_const
  exact hi.inner ℝ hj

/-- If `φ` is `inducedMetricWithin u s'`-conformal within `s` at `z`, `φ` maps `s` into `s'`,
`s` has unique differentials at `z`, `φ` is differentiable within `s` at `z`, and `u` is
differentiable within `s'` at `φ z`, then `u ∘ φ` is weakly conformal within `s` at `z`. -/
theorem conformal_comp_of_isMetricConformalWithinAt {n : ℕ}
    {u : ℂ → EuclideanSpace ℝ (Fin n)} {s s' : Set ℂ} {φ : ℂ → ℂ} {z : ℂ}
    (hmaps : MapsTo φ s s') (hs : UniqueDiffWithinAt ℝ s z)
    (hφ : DifferentiableWithinAt ℝ φ s z)
    (hu : DifferentiableWithinAt ℝ u s' (φ z))
    (hconf : IsMetricConformalWithinAt (inducedMetricWithin u s') φ s z) :
    ‖fderivWithin ℝ (u ∘ φ) s z 1‖ = ‖fderivWithin ℝ (u ∘ φ) s z Complex.I‖ ∧
      ⟪fderivWithin ℝ (u ∘ φ) s z 1, fderivWithin ℝ (u ∘ φ) s z Complex.I⟫_ℝ = 0 := by
  have hcomp : fderivWithin ℝ (u ∘ φ) s z =
      (fderivWithin ℝ u s' (φ z)).comp (fderivWithin ℝ φ s z) :=
    (hu.hasFDerivWithinAt.comp z hφ.hasFDerivWithinAt hmaps).fderivWithin hs
  rcases hconf with ⟨hnorm, hinner, _⟩
  rw [riemannianMetricEval_inducedMetricWithin, riemannianMetricEval_inducedMetricWithin] at hnorm
  rw [riemannianMetricEval_inducedMetricWithin] at hinner
  rw [hcomp]
  refine ⟨?_, hinner⟩
  have hsq : ‖(fderivWithin ℝ u s' (φ z) ∘SL fderivWithin ℝ φ s z) 1‖ ^ 2 =
      ‖(fderivWithin ℝ u s' (φ z) ∘SL fderivWithin ℝ φ s z) Complex.I‖ ^ 2 := by
    change ‖fderivWithin ℝ u s' (φ z) (fderivWithin ℝ φ s z 1)‖ ^ 2 =
        ‖fderivWithin ℝ u s' (φ z) (fderivWithin ℝ φ s z Complex.I)‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact hnorm
  nlinarith [norm_nonneg ((fderivWithin ℝ u s' (φ z) ∘SL fderivWithin ℝ φ s z) 1),
    norm_nonneg ((fderivWithin ℝ u s' (φ z) ∘SL fderivWithin ℝ φ s z) Complex.I)]

/-! ### 2. Harmonicity equals minimality under conformality -/

/-- A `C²` conformal immersion `u : ℂ → EuclideanSpace ℝ (Fin n)` on an open set `Ω` is harmonic at
`z ∈ Ω` (`u_{xx} + u_{yy} = 0`) if and only if the trace of its second fundamental form vanishes at
`z`: `TauCeti.secondFundamentalForm ℝ u z 1 1 + TauCeti.secondFundamentalForm ℝ u z I I = 0`. -/
theorem isHarmonicAtVec_iff_secondFundamentalForm_trace_eq_zero_of_isConformalImmersionAt
    {n : ℕ} {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffOn ℝ 2 u Ω)
    (hconf : ∀ w ∈ Ω, ‖fderiv ℝ u w 1‖ = ‖fderiv ℝ u w Complex.I‖ ∧
      ⟪fderiv ℝ u w 1, fderiv ℝ u w Complex.I⟫_ℝ = 0)
    {z : ℂ} (hz : z ∈ Ω) :
    fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I = 0 ↔
      TauCeti.secondFundamentalForm ℝ u z 1 1 +
        TauCeti.secondFundamentalForm ℝ u z Complex.I Complex.I = 0 := by
  have huz : ContDiffAt ℝ 2 u z := hu.contDiffAt (hΩ.mem_nhds hz)
  have hD : DifferentiableAt ℝ (fderiv ℝ u) z := (huz.hasFDerivAt_fderiv le_rfl).differentiableAt
  have hux : DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w 1) z :=
    hD.clm_apply (differentiableAt_const 1)
  have huy : DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w Complex.I) z :=
    hD.clm_apply (differentiableAt_const Complex.I)
  have hxx : fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 = fderiv ℝ (fderiv ℝ u) z 1 1 := by
    rw [fderiv_clm_apply hD (differentiableAt_const 1)]; simp
  have hxy : fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z Complex.I =
      fderiv ℝ (fderiv ℝ u) z Complex.I 1 := by
    rw [fderiv_clm_apply hD (differentiableAt_const 1)]; simp
  have hyx : fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z 1 =
      fderiv ℝ (fderiv ℝ u) z 1 Complex.I := by
    rw [fderiv_clm_apply hD (differentiableAt_const Complex.I)]; simp
  have hyy : fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I =
      fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I := by
    rw [fderiv_clm_apply hD (differentiableAt_const Complex.I)]; simp
  have hsymm : fderiv ℝ (fderiv ℝ u) z 1 Complex.I = fderiv ℝ (fderiv ℝ u) z Complex.I 1 :=
    (huz.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  set L := fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I
  have hL_eq : fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I = L := by rw [hxx, hyy]
  have hS_eq : TauCeti.secondFundamentalForm ℝ u z 1 1 +
      TauCeti.secondFundamentalForm ℝ u z Complex.I Complex.I =
      (fderiv ℝ u z).rangeᗮ.starProjection L := by
    rw [TauCeti.secondFundamentalForm_apply, TauCeti.secondFundamentalForm_apply, ← map_add]
  have hnorm_ev : (fun w ↦ ⟪fderiv ℝ u w 1, fderiv ℝ u w 1⟫_ℝ -
      ⟪fderiv ℝ u w Complex.I, fderiv ℝ u w Complex.I⟫_ℝ) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, (hconf w hw).1, sub_self]
  have hinner_ev : (fun w ↦ ⟪fderiv ℝ u w 1, fderiv ℝ u w Complex.I⟫_ℝ) =ᶠ[𝓝 z]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact (hconf w hw).2
  have hd_norm : HasFDerivAt (fun w ↦ ⟪fderiv ℝ u w 1, fderiv ℝ u w 1⟫_ℝ -
      ⟪fderiv ℝ u w Complex.I, fderiv ℝ u w Complex.I⟫_ℝ) (0 : ℂ →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (𝕜 := ℝ) (E := ℂ) (0 : ℝ) z).congr_of_eventuallyEq hnorm_ev
  have hd_inner : HasFDerivAt (fun w ↦ ⟪fderiv ℝ u w 1, fderiv ℝ u w Complex.I⟫_ℝ)
      (0 : ℂ →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (𝕜 := ℝ) (E := ℂ) (0 : ℝ) z).congr_of_eventuallyEq hinner_ev
  have hd_norm_eval := ((hux.hasFDerivAt.inner ℝ hux.hasFDerivAt).sub
    (huy.hasFDerivAt.inner ℝ huy.hasFDerivAt)).unique hd_norm
  have hd_inner_eval := (hux.hasFDerivAt.inner ℝ huy.hasFDerivAt).unique hd_inner
  have hnx : ⟪fderiv ℝ u z 1, L⟫_ℝ = 0 := by
    have h1 := congrArg (fun F : ℂ →L[ℝ] ℝ ↦ F 1) hd_norm_eval
    have hI := congrArg (fun F : ℂ →L[ℝ] ℝ ↦ F Complex.I) hd_inner_eval
    simp only [sub_apply, zero_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply] at h1 hI
    change ⟪fderiv ℝ u z 1, fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1⟫_ℝ +
        ⟪fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1, fderiv ℝ u z 1⟫_ℝ -
      (⟪fderiv ℝ u z Complex.I, fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z 1⟫_ℝ +
        ⟪fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z 1, fderiv ℝ u z Complex.I⟫_ℝ) = 0 at h1
    change ⟪fderiv ℝ u z 1, fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I⟫_ℝ +
      ⟪fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z Complex.I, fderiv ℝ u z Complex.I⟫_ℝ = 0 at hI
    simp only [hxx, hyx, hxy, hyy, hsymm] at h1 hI
    have hcomm1 : ⟪fderiv ℝ (fderiv ℝ u) z 1 1, fderiv ℝ u z 1⟫_ℝ =
        ⟪fderiv ℝ u z 1, fderiv ℝ (fderiv ℝ u) z 1 1⟫_ℝ := real_inner_comm _ _
    have hcomm2 : ⟪fderiv ℝ (fderiv ℝ u) z Complex.I 1, fderiv ℝ u z Complex.I⟫_ℝ =
        ⟪fderiv ℝ u z Complex.I, fderiv ℝ (fderiv ℝ u) z Complex.I 1⟫_ℝ := real_inner_comm _ _
    have hcomm3 : ⟪fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I, fderiv ℝ u z 1⟫_ℝ =
        ⟪fderiv ℝ u z 1, fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I⟫_ℝ := real_inner_comm _ _
    rw [real_inner_comm (fderiv ℝ (fderiv ℝ u) z Complex.I 1) (fderiv ℝ u z Complex.I)] at h1
    rw [inner_add_right]
    change ⟪fderiv ℝ u z 1, fderiv ℝ (fderiv ℝ u) z 1 1⟫_ℝ +
      ⟪fderiv ℝ u z 1, fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I⟫_ℝ = 0
    linarith
  have hny : ⟪fderiv ℝ u z Complex.I, L⟫_ℝ = 0 := by
    have hI := congrArg (fun F : ℂ →L[ℝ] ℝ ↦ F Complex.I) hd_norm_eval
    have h1 := congrArg (fun F : ℂ →L[ℝ] ℝ ↦ F 1) hd_inner_eval
    simp only [sub_apply, zero_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply] at hI h1
    change ⟪fderiv ℝ u z 1, fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z Complex.I⟫_ℝ +
        ⟪fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z Complex.I, fderiv ℝ u z 1⟫_ℝ -
      (⟪fderiv ℝ u z Complex.I, fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I⟫_ℝ +
        ⟪fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I, fderiv ℝ u z Complex.I⟫_ℝ) = 0
      at hI
    change ⟪fderiv ℝ u z 1, fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z 1⟫_ℝ +
      ⟪fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1, fderiv ℝ u z Complex.I⟫_ℝ = 0 at h1
    simp only [hxx, hyx, hxy, hyy, hsymm] at hI h1
    have hc0 : ⟪fderiv ℝ u z 1, fderiv ℝ (fderiv ℝ u) z Complex.I 1⟫_ℝ =
        ⟪fderiv ℝ (fderiv ℝ u) z Complex.I 1, fderiv ℝ u z 1⟫_ℝ := real_inner_comm _ _
    have hc1 : ⟪fderiv ℝ (fderiv ℝ u) z 1 1, fderiv ℝ u z Complex.I⟫_ℝ =
        ⟪fderiv ℝ u z Complex.I, fderiv ℝ (fderiv ℝ u) z 1 1⟫_ℝ := real_inner_comm _ _
    have hc2 : ⟪fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I, fderiv ℝ u z Complex.I⟫_ℝ =
        ⟪fderiv ℝ u z Complex.I, fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I⟫_ℝ :=
      real_inner_comm _ _
    rw [inner_add_right]
    change ⟪fderiv ℝ u z Complex.I, fderiv ℝ (fderiv ℝ u) z 1 1⟫_ℝ +
      ⟪fderiv ℝ u z Complex.I, fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I⟫_ℝ = 0
    linarith
  have hL_orth : L ∈ (fderiv ℝ u z).rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro w ⟨v, rfl⟩
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    change ⟪fderiv ℝ u z (v.re • (1 : ℂ) + v.im • Complex.I), L⟫_ℝ = 0
    rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hnx, hny, mul_zero, mul_zero, add_zero]
  rw [hL_eq, hS_eq, Submodule.starProjection_eq_self_iff.mpr hL_orth]

/-- **Minimality implies harmonicity in conformal coordinates.**
If `u` is a `C²` minimal immersion (`TauCeti.meanCurvatureVector u = 0`) on an open set `Ω'` and
`φ : Ω → Ω'` is a `C²` `inducedMetric u`-conformal map with invertible derivative on an open set
`Ω`, then `u ∘ φ` is harmonic on `Ω`. -/
theorem isHarmonicAtVec_comp_of_meanCurvatureVector_eq_zero
    {n : ℕ} {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    {u : ℂ → EuclideanSpace ℝ (Fin n)} {φ : ℂ → ℂ}
    (hu : ContDiffOn ℝ 2 u Ω') (hφ : ContDiffOn ℝ 2 φ Ω)
    (hmaps : MapsTo φ Ω Ω')
    (hu_imm : ∀ w ∈ Ω', Function.Injective (fderiv ℝ u w))
    (hu_min : ∀ w ∈ Ω', TauCeti.meanCurvatureVector u w = 0)
    (hφ_inv : ∀ z ∈ Ω, (fderiv ℝ φ z).IsInvertible)
    (hφ_conf : ∀ z ∈ Ω, IsMetricConformalAt (inducedMetric u) φ z)
    {z : ℂ} (hz : z ∈ Ω) :
    fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ φ) w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ φ) w Complex.I) z Complex.I = 0 := by
  have hcomp_cd : ContDiffOn ℝ 2 (u ∘ φ) Ω := hu.comp hφ hmaps
  have hcomp_conf : ∀ w ∈ Ω, ‖fderiv ℝ (u ∘ φ) w 1‖ = ‖fderiv ℝ (u ∘ φ) w Complex.I‖ ∧
      ⟪fderiv ℝ (u ∘ φ) w 1, fderiv ℝ (u ∘ φ) w Complex.I⟫_ℝ = 0 := by
    intro w hw
    have hφd : DifferentiableAt ℝ φ w := (hφ.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
    have hud : DifferentiableAt ℝ u (φ w) :=
      (hu.contDiffAt (hΩ'.mem_nhds (hmaps hw))).differentiableAt (by simp)
    have hcw : IsMetricConformalWithinAt (inducedMetricWithin u Set.univ) φ Set.univ w :=
      hφ_conf w hw
    simpa only [fderivWithin_univ] using
      conformal_comp_of_isMetricConformalWithinAt (mapsTo_univ φ Set.univ) uniqueDiffWithinAt_univ
        hφd.differentiableWithinAt hud.differentiableWithinAt hcw
  rw [isHarmonicAtVec_iff_secondFundamentalForm_trace_eq_zero_of_isConformalImmersionAt
    hΩ hcomp_cd hcomp_conf hz]
  have huz : ContDiffAt ℝ 2 u (φ z) := hu.contDiffAt (hΩ'.mem_nhds (hmaps hz))
  have hφz : ContDiffAt ℝ 2 φ z := hφ.contDiffAt (hΩ.mem_nhds hz)
  obtain ⟨e, he⟩ := hφ_inv z hz
  have hsurj : Function.Surjective (fderiv ℝ φ z) := by rw [← he]; exact e.surjective
  rw [huz.secondFundamentalForm_comp hφz hsurj 1 1,
    huz.secondFundamentalForm_comp hφz hsurj Complex.I Complex.I]
  -- Relate `inducedMetric u (φ z)` and `Jᵀ g J = λ I`, hence `g⁻¹ = λ⁻¹ J Jᵀ`.
  set g := inducedMetric u (φ z)
  have hg_pos : g.PosDef := by
    have hinj := hu_imm (φ z) (hmaps hz)
    rw [← fderivWithin_univ] at hinj
    exact posDef_inducedMetricWithin hinj
  set φx := fderiv ℝ φ z 1
  set φy := fderiv ℝ φ z Complex.I
  set lam : ℝ := riemannianMetricEval g φx φx
  have hconfz := (isMetricConformalAt_iff (inducedMetric u) φ z).mp (hφ_conf z hz)
  have hlam_pos : 0 < lam := riemannianMetricEval_pos hg_pos hconfz.2.2
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then φx.re else φy.re)
    else (if j = 0 then φx.im else φy.im)
  have hJ_mul : Jᵀ * g * J = lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h01 : g 1 0 = g 0 1 := by
      simpa using congrArg (fun A : Matrix _ _ ℝ ↦ A 0 1) hg_pos.isHermitian.eq
    have h1 : riemannianMetricEval g φx φx = lam := rfl
    have h2 : riemannianMetricEval g φy φy = lam := hconfz.1.symm
    have h3 : riemannianMetricEval g φx φy = 0 := hconfz.2.1
    have h4 : riemannianMetricEval g φy φx = 0 := by
      rw [riemannianMetricEval_symm hg_pos.isHermitian, h3]
    simp only [riemannianMetricEval_def, h01] at h1 h2 h3 h4
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_two, J, Matrix.of_apply, h01]
      norm_num
      linarith
  have hJ_det_ne : J.det ≠ 0 := by
    have hunit : IsUnit (Jᵀ * g * J).det := by
      rw [hJ_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      exact (pow_ne_zero 2 hlam_ne).isUnit
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hunit
    intro h0
    simp [h0] at hunit
  have hg_inv : g⁻¹ = lam⁻¹ • (J * Jᵀ) := by
    have hg_det : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp (Matrix.PosDef.isUnit hg_pos)
    have hJ : IsUnit J.det := hJ_det_ne.isUnit
    have hJt : IsUnit Jᵀ.det := by simpa using hJ
    have hJtgJ : IsUnit (Jᵀ * g * J).det := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact (hJt.mul hg_det).mul hJ
    have hinv1 : (Jᵀ * g * J)⁻¹ = lam⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_left_inv ?_
      rw [hJ_mul, smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hlam_ne, one_smul]
    have hmul_one : (J * (Jᵀ * g * J)⁻¹ * Jᵀ) * g = 1 := by
      have hJinv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ
      calc (J * (Jᵀ * g * J)⁻¹ * Jᵀ) * g
          = J * ((Jᵀ * g * J)⁻¹ * (Jᵀ * g)) := by simp only [Matrix.mul_assoc]
        _ = J * (((Jᵀ * g * J)⁻¹ * (Jᵀ * g)) * 1) := by rw [Matrix.mul_one]
        _ = J * (((Jᵀ * g * J)⁻¹ * (Jᵀ * g)) * (J * J⁻¹)) := by rw [hJinv]
        _ = J * (((Jᵀ * g * J)⁻¹ * (Jᵀ * g * J)) * J⁻¹) := by simp only [Matrix.mul_assoc]
        _ = J * (1 * J⁻¹) := by rw [Matrix.nonsing_inv_mul _ hJtgJ]
        _ = 1 := by rw [Matrix.one_mul, hJinv]
    have hinv2 : g⁻¹ = J * (Jᵀ * g * J)⁻¹ * Jᵀ := by
      calc g⁻¹ = 1 * g⁻¹ := (Matrix.one_mul _).symm
        _ = ((J * (Jᵀ * g * J)⁻¹ * Jᵀ) * g) * g⁻¹ := by rw [hmul_one]
        _ = (J * (Jᵀ * g * J)⁻¹ * Jᵀ) * (g * g⁻¹) := by simp only [Matrix.mul_assoc]
        _ = J * (Jᵀ * g * J)⁻¹ * Jᵀ := by rw [Matrix.mul_nonsing_inv g hg_det, Matrix.mul_one]
    rw [hinv2, hinv1]
    ext a b; simp
  have hmc := congrArg (lam • ·) (hu_min (φ z) (hmaps hz))
  rw [smul_zero, meanCurvatureVector_eq_inducedMetric_trace] at hmc
  have hφx_exp : φx = φx.re • planeBasisVec 0 + φx.im • planeBasisVec 1 := by
    apply Complex.ext <;> simp
  have hφy_exp : φy = φy.re • planeBasisVec 0 + φy.im • planeBasisVec 1 := by
    apply Complex.ext <;> simp
  let B : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin n) := fun i j ↦
    TauCeti.secondFundamentalForm ℝ u (φ z) (planeBasisVec i) (planeBasisVec j)
  have hB10 : B 1 0 = B 0 1 := huz.secondFundamentalForm_apply_comm _ _
  have hLHS : TauCeti.secondFundamentalForm ℝ u (φ z) φx φx +
      TauCeti.secondFundamentalForm ℝ u (φ z) φy φy =
      (φx.re ^ 2 + φy.re ^ 2) • B 0 0 +
      (2 * (φx.re * φx.im + φy.re * φy.im)) • B 0 1 +
      (φx.im ^ 2 + φy.im ^ 2) • B 1 1 := by
    conv_lhs => rw [hφx_exp, hφy_exp]
    simp only [map_add, map_smul, add_apply, smul_apply]
    have hcomm :
        TauCeti.secondFundamentalForm ℝ u (φ z) (planeBasisVec 1) (planeBasisVec 0) = B 0 1 :=
      hB10
    dsimp only [B] at hcomm ⊢
    rw [hcomm]
    module
  rw [hLHS, ← hmc]
  change _ = lam • ∑ i : Fin 2, ∑ j : Fin 2, g⁻¹ i j • B i j
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hginv01 : g⁻¹ 1 0 = g⁻¹ 0 1 := by
    have hsym : (g⁻¹)ᵀ = g⁻¹ := by
      have hgT : gᵀ = g := by simpa using hg_pos.isHermitian.eq
      rw [Matrix.transpose_nonsing_inv, hgT]
    exact congrArg (fun A : Matrix _ _ ℝ ↦ A 0 1) hsym
  have hg_inv_entries :
      lam * g⁻¹ 0 0 = φx.re ^ 2 + φy.re ^ 2 ∧
      lam * g⁻¹ 0 1 = φx.re * φx.im + φy.re * φy.im ∧
      lam * g⁻¹ 1 1 = φx.im ^ 2 + φy.im ^ 2 := by
    rw [hg_inv]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      smul_eq_mul, J, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]; ring
    · rw [← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]
    · rw [← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]; ring
  rw [hginv01, hB10]
  simp only [smul_add, smul_smul, hg_inv_entries.1, hg_inv_entries.2.1, hg_inv_entries.2.2]
  module

/-! ### 3. Metric rotation operator and interior smooth isothermal coordinates -/

/-- A positive-definite `2 × 2` real matrix `M` has strictly positive discriminant
`M 0 0 * M 1 1 - M 0 1 ^ 2 > 0`. -/
theorem det_pos_of_posDef_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    0 < M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  have h00 : 0 < M 0 0 := hM.diag_pos
  have h01 : M 1 0 = M 0 1 := by
    simpa using congrArg (fun A : Matrix _ _ ℝ ↦ A 0 1) hM.isHermitian.eq
  let x : Fin 2 → ℝ := ![-M 0 1, M 0 0]
  have hx : x ≠ 0 := fun h ↦ h00.ne' (by simpa [x] using congrFun h 1)
  have hpos := hM.dotProduct_mulVec_pos hx
  simp only [dotProduct, mulVec, Fin.sum_univ_two, x, Matrix.cons_val_zero,
    Matrix.cons_val_one, h01, star_trivial] at hpos
  have hmul : (-M 0 1 * (M 0 0 * -M 0 1 + M 0 1 * M 0 0) +
      M 0 0 * (M 0 1 * -M 0 1 + M 1 1 * M 0 0)) =
      M 0 0 * (M 0 0 * M 1 1 - M 0 1 ^ 2) := by ring
  rw [hmul] at hpos
  nlinarith

/-- The `M`-orthogonal `+90°` rotation operator `J_M : ℂ →L[ℝ] ℂ` associated with a `2 × 2` real
matrix `M`, defined by
`v ↦ Δ⁻¹ • ((-M 0 1 * v.re - M 1 1 * v.im) + I * (M 0 0 * v.re + M 0 1 * v.im))`
with `Δ = √(M 0 0 * M 1 1 - M 0 1 ^ 2)`. -/
def metricJCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ →L[ℝ] ℂ :=
  let Δ := Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2)
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        ⟨Δ⁻¹ * (-M 0 1 * v.re - M 1 1 * v.im), Δ⁻¹ * (M 0 0 * v.re + M 0 1 * v.im)⟩
      map_add' := fun u v ↦ by apply Complex.ext <;> simp <;> ring
      map_smul' := fun c v ↦ by apply Complex.ext <;> simp <;> ring }

@[simp]
lemma metricJCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℂ) :
    metricJCLM M v =
      let Δ := Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2)
      ⟨Δ⁻¹ * (-M 0 1 * v.re - M 1 1 * v.im), Δ⁻¹ * (M 0 0 * v.re + M 0 1 * v.im)⟩ := by
  rfl

/-- For positive-definite `M`, `metricJCLM M` is an almost complex structure (`J_M² = -I`). -/
theorem metricJCLM_sq_neg {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (v : ℂ) :
    metricJCLM M (metricJCLM M v) = -v := by
  have hdet := det_pos_of_posDef_two hM
  set Δ := Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2)
  have hΔ2 : Δ ^ 2 = M 0 0 * M 1 1 - M 0 1 ^ 2 := Real.sq_sqrt hdet.le
  have hΔ0 : Δ ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  apply Complex.ext <;> simp only [metricJCLM_apply, neg_re, neg_im]
  · change Δ⁻¹ * (-M 0 1 * (Δ⁻¹ * (-M 0 1 * v.re - M 1 1 * v.im)) -
        M 1 1 * (Δ⁻¹ * (M 0 0 * v.re + M 0 1 * v.im))) = -v.re
    field_simp [hΔ0]
    rw [show Δ ^ 2 = M 0 0 * M 1 1 - M 0 1 ^ 2 from hΔ2]
    ring
  · change Δ⁻¹ * (M 0 0 * (Δ⁻¹ * (-M 0 1 * v.re - M 1 1 * v.im)) +
        M 0 1 * (Δ⁻¹ * (M 0 0 * v.re + M 0 1 * v.im))) = -v.im
    field_simp [hΔ0]
    rw [show Δ ^ 2 = M 0 0 * M 1 1 - M 0 1 ^ 2 from hΔ2]
    ring

/-- For positive-definite `M`, `metricJCLM M` preserves `riemannianMetricEval M`. -/
theorem metricJCLM_isometry {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (v w : ℂ) :
    riemannianMetricEval M (metricJCLM M v) (metricJCLM M w) = riemannianMetricEval M v w := by
  have hdet := det_pos_of_posDef_two hM
  have h01 : M 1 0 = M 0 1 := by
    simpa using congrArg (fun A : Matrix _ _ ℝ ↦ A 0 1) hM.isHermitian.eq
  set Δ := Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2)
  have hΔ2 : Δ ^ 2 = M 0 0 * M 1 1 - M 0 1 ^ 2 := Real.sq_sqrt hdet.le
  have hΔ0 : Δ ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  simp only [riemannianMetricEval_def, metricJCLM_apply, h01]
  change Δ⁻¹ * (-M 0 1 * v.re - M 1 1 * v.im) *
      (M 0 0 * (Δ⁻¹ * (-M 0 1 * w.re - M 1 1 * w.im)) +
        M 0 1 * (Δ⁻¹ * (M 0 0 * w.re + M 0 1 * w.im))) +
    Δ⁻¹ * (M 0 0 * v.re + M 0 1 * v.im) *
      (M 0 1 * (Δ⁻¹ * (-M 0 1 * w.re - M 1 1 * w.im)) +
        M 1 1 * (Δ⁻¹ * (M 0 0 * w.re + M 0 1 * w.im))) =
    v.re * (M 0 0 * w.re + M 0 1 * w.im) + v.im * (M 0 1 * w.re + M 1 1 * w.im)
  field_simp [hΔ0]
  rw [show Δ ^ 2 = M 0 0 * M 1 1 - M 0 1 ^ 2 from hΔ2]
  ring

/-- For positive-definite `M`, every tangent vector `v` is `M`-orthogonal to `metricJCLM M v`. -/
theorem metricJCLM_orth {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (v : ℂ) :
    riemannianMetricEval M v (metricJCLM M v) = 0 := by
  have h01 : M 1 0 = M 0 1 := by
    simpa using congrArg (fun A : Matrix _ _ ℝ ↦ A 0 1) hM.isHermitian.eq
  simp only [riemannianMetricEval_def, metricJCLM_apply, h01]
  ring

/-- For positive-definite `M` and `v ≠ 0`, the pair `(v, metricJCLM M v)` is positively oriented. -/
theorem metricJCLM_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) {v : ℂ}
    (hv : v ≠ 0) :
    0 < v.re * (metricJCLM M v).im - v.im * (metricJCLM M v).re := by
  have hdet := det_pos_of_posDef_two hM
  have hΔpos : 0 < Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2) := Real.sqrt_pos.mpr hdet
  have hpos := riemannianMetricEval_pos hM hv
  have h01 : M 1 0 = M 0 1 := by
    simpa using congrArg (fun A : Matrix _ _ ℝ ↦ A 0 1) hM.isHermitian.eq
  have heq : v.re * (metricJCLM M v).im - v.im * (metricJCLM M v).re =
      (Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2))⁻¹ * riemannianMetricEval M v v := by
    simp only [metricJCLM_apply, riemannianMetricEval_def, h01]
    ring
  rw [heq]
  exact mul_pos (inv_pos.mpr hΔpos) hpos

/-- Smoothness of `z ↦ metricJCLM (g z)` on a set `s` where `g` is entrywise `C^∞` and positive
definite. -/
theorem contDiffOn_metricJCLM {g : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {s : Set ℂ}
    (hs : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun z ↦ g z i j) s)
    (hpos : ∀ z ∈ s, (g z).PosDef) :
    ContDiffOn ℝ ∞ (fun z ↦ metricJCLM (g z)) s := by
  let Lre : ℂ →L[ℝ] ℝ := Complex.reCLM
  let Lim : ℂ →L[ℝ] ℝ := Complex.imCLM
  have h00 : ContDiffOn ℝ ∞ (fun z ↦ g z 0 0) s := hs 0 0
  have h01 : ContDiffOn ℝ ∞ (fun z ↦ g z 0 1) s := hs 0 1
  have h11 : ContDiffOn ℝ ∞ (fun z ↦ g z 1 1) s := hs 1 1
  have hdet : ContDiffOn ℝ ∞ (fun z ↦ g z 0 0 * g z 1 1 - g z 0 1 ^ 2) s :=
    (h00.mul h11).sub (h01.pow 2)
  have hinvΔ : ContDiffOn ℝ ∞ (fun z ↦ (Real.sqrt (g z 0 0 * g z 1 1 - g z 0 1 ^ 2))⁻¹) s :=
    (hdet.sqrt fun z hz ↦ (det_pos_of_posDef_two (hpos z hz)).ne').inv
      fun z hz ↦ (Real.sqrt_pos.mpr (det_pos_of_posDef_two (hpos z hz))).ne'
  let a : ℂ → ℝ := fun z ↦
    (Real.sqrt (g z 0 0 * g z 1 1 - g z 0 1 ^ 2))⁻¹ * (-g z 0 1)
  let b : ℂ → ℝ := fun z ↦
    (Real.sqrt (g z 0 0 * g z 1 1 - g z 0 1 ^ 2))⁻¹ * (-g z 1 1)
  let c : ℂ → ℝ := fun z ↦
    (Real.sqrt (g z 0 0 * g z 1 1 - g z 0 1 ^ 2))⁻¹ * g z 0 0
  let d : ℂ → ℝ := fun z ↦
    (Real.sqrt (g z 0 0 * g z 1 1 - g z 0 1 ^ 2))⁻¹ * g z 0 1
  have ha : ContDiffOn ℝ ∞ a s := hinvΔ.mul h01.neg
  have hb : ContDiffOn ℝ ∞ b s := hinvΔ.mul h11.neg
  have hc : ContDiffOn ℝ ∞ c s := hinvΔ.mul h00
  have hd : ContDiffOn ℝ ∞ d s := hinvΔ.mul h01
  have heq : (fun z ↦ metricJCLM (g z)) = fun z ↦
      a z • Lre.smulRight (1 : ℂ) + b z • Lim.smulRight (1 : ℂ) +
      c z • Lre.smulRight Complex.I + d z • Lim.smulRight Complex.I := by
    ext z v
    · apply Complex.ext
      · simp [metricJCLM_apply, a, b, c, d, Lre, Lim]; ring
      · simp [metricJCLM_apply, a, b, c, d, Lre, Lim]; ring
  rw [heq]
  exact (((ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)).add
    (hc.smul contDiffOn_const)).add (hd.smul contDiffOn_const)

/-- The complex Beltrami coefficient
`μ_M = ((M 0 0 - M 1 1) + 2 i M 0 1) / (M 0 0 + M 1 1 + 2 √(M 0 0 * M 1 1 - M 0 1 ^ 2))`
associated with a `2 × 2` real matrix `M`. -/
@[expose] def metricBeltramiCoeff (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ((M 0 0 - M 1 1 : ℝ) + 2 * (M 0 1 : ℝ) * Complex.I) /
    ((M 0 0 + M 1 1 + 2 * Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2) : ℝ) : ℂ)

lemma pos_diag_of_posDef_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    0 < M 0 0 ∧ 0 < M 1 1 := by
  constructor
  · simpa [riemannianMetricEval_def] using riemannianMetricEval_pos hM (one_ne_zero : (1 : ℂ) ≠ 0)
  · simpa [riemannianMetricEval_def] using riemannianMetricEval_pos hM Complex.I_ne_zero

private lemma metricBeltramiCoeff_denom_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    0 < M 0 0 + M 1 1 + 2 * Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2) := by
  obtain ⟨h00, h11⟩ := pos_diag_of_posDef_two hM
  have hΔ : 0 < Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2) :=
    Real.sqrt_pos.mpr (det_pos_of_posDef_two hM)
  linarith

@[simp]
lemma metricBeltramiCoeff_one : metricBeltramiCoeff (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  simp [metricBeltramiCoeff]

lemma metricBeltramiCoeff_im_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (h01 : M 0 1 = 0) :
    (metricBeltramiCoeff M).im = 0 := by
  have heq : metricBeltramiCoeff M =
      (((M 0 0 - M 1 1) /
        (M 0 0 + M 1 1 + 2 * Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2)) : ℝ) : ℂ) := by
    simp [metricBeltramiCoeff, h01]
  rw [heq, ofReal_im]

/-- For positive-definite `M`, `‖metricBeltramiCoeff M‖ < 1`. -/
theorem norm_metricBeltramiCoeff_lt_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    ‖metricBeltramiCoeff M‖ < 1 := by
  have hdet := det_pos_of_posDef_two hM
  obtain ⟨h00, h11⟩ := pos_diag_of_posDef_two hM
  set Δ := Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2)
  have hΔpos : 0 < Δ := Real.sqrt_pos.mpr hdet
  have hΔ2 : Δ ^ 2 = M 0 0 * M 1 1 - M 0 1 ^ 2 := Real.sq_sqrt hdet.le
  set D : ℝ := M 0 0 + M 1 1 + 2 * Δ
  have hDpos : 0 < D := by linarith
  have hsq_lt : Complex.normSq ((M 0 0 - M 1 1 : ℝ) + 2 * (M 0 1 : ℝ) * Complex.I) < D ^ 2 := by
    have hns : Complex.normSq ((M 0 0 - M 1 1 : ℝ) + 2 * (M 0 1 : ℝ) * Complex.I) =
        (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2 := by
      have hre : ((M 0 0 - M 1 1 : ℝ) + 2 * (M 0 1 : ℝ) * Complex.I).re = M 0 0 - M 1 1 := by simp
      have him : ((M 0 0 - M 1 1 : ℝ) + 2 * (M 0 1 : ℝ) * Complex.I).im = 2 * M 0 1 := by simp
      rw [Complex.normSq_apply, hre, him]
      ring
    rw [hns]
    have hdiff : D ^ 2 - ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2) =
        4 * Δ * (M 0 0 + M 1 1) + 8 * Δ ^ 2 := by
      dsimp only [D]
      linear_combination -4 * hΔ2
    nlinarith
  rw [metricBeltramiCoeff, norm_div, Complex.norm_real, Real.norm_of_nonneg hDpos.le,
    div_lt_one hDpos]
  rw [← sq_lt_sq₀ (norm_nonneg _) hDpos.le, ← Complex.normSq_eq_norm_sq]
  exact hsq_lt

/-- `TauCeti.Beltrami.linearMap (metricBeltramiCoeff M)` intertwines `metricJCLM M` with
multiplication by `Complex.I`. -/
theorem beltrami_linearMap_metricJCLM {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (v : ℂ) :
    TauCeti.Beltrami.linearMap (metricBeltramiCoeff M) (metricJCLM M v) =
      Complex.I * TauCeti.Beltrami.linearMap (metricBeltramiCoeff M) v := by
  have hdet := det_pos_of_posDef_two hM
  set Δ := Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2)
  have hΔ0 : Δ ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  have hΔ2 : Δ ^ 2 = M 0 0 * M 1 1 - M 0 1 ^ 2 := Real.sq_sqrt hdet.le
  set D : ℝ := M 0 0 + M 1 1 + 2 * Δ
  have hD0 : D ≠ 0 := (metricBeltramiCoeff_denom_pos hM).ne'
  have hD_def : D = M 0 0 + M 1 1 + 2 * Δ := rfl
  have hμ_eq : metricBeltramiCoeff M =
      ((M 0 0 - M 1 1 : ℝ) + 2 * (M 0 1 : ℝ) * Complex.I) / (D : ℂ) := rfl
  have hμre : (metricBeltramiCoeff M).re = (M 0 0 - M 1 1) / D := by
    rw [hμ_eq, Complex.div_ofReal_re]; simp
  have hμim : (metricBeltramiCoeff M).im = 2 * M 0 1 / D := by
    rw [hμ_eq, Complex.div_ofReal_im]; simp
  apply Complex.ext
  · rw [TauCeti.Beltrami.linearMap_apply, TauCeti.Beltrami.linearMap_apply]
    simp only [add_re, mul_re, conj_re, conj_im, I_re, I_im, zero_mul, one_mul, zero_sub,
      add_im, mul_im, metricJCLM_apply, hμre, hμim]
    change Δ⁻¹ * (-M 0 1 * v.re - M 1 1 * v.im) +
        ((M 0 0 - M 1 1) / D * (Δ⁻¹ * (-M 0 1 * v.re - M 1 1 * v.im)) -
          2 * M 0 1 / D * -(Δ⁻¹ * (M 0 0 * v.re + M 0 1 * v.im))) =
      -(v.im + ((M 0 0 - M 1 1) / D * -v.im + 2 * M 0 1 / D * v.re))
    field_simp [hΔ0, hD0]; rw [hD_def]
    linear_combination 2 * v.im * hΔ2
  · rw [TauCeti.Beltrami.linearMap_apply, TauCeti.Beltrami.linearMap_apply]
    simp only [add_re, mul_re, conj_re, conj_im, I_re, I_im, zero_mul, one_mul, zero_add,
      add_im, mul_im, metricJCLM_apply, hμre, hμim]
    change Δ⁻¹ * (M 0 0 * v.re + M 0 1 * v.im) +
        ((M 0 0 - M 1 1) / D * -(Δ⁻¹ * (M 0 0 * v.re + M 0 1 * v.im)) +
          2 * M 0 1 / D * (Δ⁻¹ * (-M 0 1 * v.re - M 1 1 * v.im))) =
      v.re + ((M 0 0 - M 1 1) / D * v.re - 2 * M 0 1 / D * -v.im)
    field_simp [hΔ0, hD0]; rw [hD_def]
    linear_combination -2 * v.re * hΔ2

/-- Smoothness of `z ↦ metricBeltramiCoeff (g z)` on a set `s` where `g` is entrywise `C^∞` and
positive definite. -/
theorem contDiffOn_metricBeltramiCoeff {g : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {s : Set ℂ}
    (hs : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun z ↦ g z i j) s)
    (hpos : ∀ z ∈ s, (g z).PosDef) :
    ContDiffOn ℝ ∞ (fun z ↦ metricBeltramiCoeff (g z)) s := by
  have h00 : ContDiffOn ℝ ∞ (fun z ↦ g z 0 0) s := hs 0 0
  have h01 : ContDiffOn ℝ ∞ (fun z ↦ g z 0 1) s := hs 0 1
  have h11 : ContDiffOn ℝ ∞ (fun z ↦ g z 1 1) s := hs 1 1
  have hΔ : ContDiffOn ℝ ∞ (fun z ↦ Real.sqrt (g z 0 0 * g z 1 1 - g z 0 1 ^ 2)) s :=
    ((h00.mul h11).sub (h01.pow 2)).sqrt fun z hz ↦ (det_pos_of_posDef_two (hpos z hz)).ne'
  have hDinv : ContDiffOn ℝ ∞
      (fun z ↦ (g z 0 0 + g z 1 1 + 2 * Real.sqrt (g z 0 0 * g z 1 1 - g z 0 1 ^ 2))⁻¹) s :=
    ((h00.add h11).add (contDiffOn_const.mul hΔ)).inv
      fun z hz ↦ (metricBeltramiCoeff_denom_pos (hpos z hz)).ne'
  have hre : ContDiffOn ℝ ∞
      (fun z ↦ (g z 0 0 - g z 1 1) *
        (g z 0 0 + g z 1 1 + 2 * Real.sqrt (g z 0 0 * g z 1 1 - g z 0 1 ^ 2))⁻¹) s :=
    (h00.sub h11).mul hDinv
  have him : ContDiffOn ℝ ∞
      (fun z ↦ 2 * g z 0 1 *
        (g z 0 0 + g z 1 1 + 2 * Real.sqrt (g z 0 0 * g z 1 1 - g z 0 1 ^ 2))⁻¹) s :=
    (contDiffOn_const.mul h01).mul hDinv
  have heq : (fun z ↦ metricBeltramiCoeff (g z)) = fun z ↦
      Complex.ofRealCLM ((g z 0 0 - g z 1 1) *
        (g z 0 0 + g z 1 1 + 2 * Real.sqrt (g z 0 0 * g z 1 1 - g z 0 1 ^ 2))⁻¹) +
      Complex.ofRealCLM (2 * g z 0 1 *
        (g z 0 0 + g z 1 1 + 2 * Real.sqrt (g z 0 0 * g z 1 1 - g z 0 1 ^ 2))⁻¹) * Complex.I := by
    ext z
    set D : ℝ := g z 0 0 + g z 1 1 + 2 * Real.sqrt (g z 0 0 * g z 1 1 - g z 0 1 ^ 2)
    have hμ : metricBeltramiCoeff (g z) =
        ((g z 0 0 - g z 1 1 : ℝ) + 2 * (g z 0 1 : ℝ) * Complex.I) / (D : ℂ) := rfl
    apply Complex.ext
    · rw [hμ, Complex.div_ofReal_re, div_eq_mul_inv]; simp
    · rw [hμ, Complex.div_ofReal_im, div_eq_mul_inv]; simp
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hre).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn him).mul contDiffOn_const)

/-- **Interior smooth isothermal coordinates** (proved under standard Lean axioms from
`TauCeti.exists_isothermalChart`). Given a smooth (`C^∞`) positive-definite `2 × 2` metric `g`
on `ball z₀ δ` (`0 < δ`), there exist `r > 0` and a smooth orientation-preserving injective map
`φ : ℂ → ℂ` with `φ 0 = z₀`, `MapsTo φ (ball 0 r) (ball z₀ δ)`, `IsOpen (φ '' ball 0 r)`, and
invertible `g`-conformal derivative on `ball 0 r`. -/
theorem exists_isothermalChart_ball
    {g : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hg_smooth : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun z ↦ g z i j) (Metric.ball z₀ δ))
    (hg_pos : ∀ z ∈ Metric.ball z₀ δ, (g z).PosDef) :
    ∃ (r : ℝ) (φ : ℂ → ℂ), 0 < r ∧ φ 0 = z₀ ∧
      ContDiffOn ℝ ∞ φ (Metric.ball 0 r) ∧
      MapsTo φ (Metric.ball 0 r) (Metric.ball z₀ δ) ∧
      InjOn φ (Metric.ball 0 r) ∧
      IsOpen (φ '' Metric.ball 0 r) ∧
      ∀ z ∈ Metric.ball 0 r,
        (fderiv ℝ φ z).IsInvertible ∧
        IsOrientationPreservingAt φ z ∧
        IsMetricConformalAt g φ z := by
  classical
  let χ : ContDiffBump z₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let gExt : ℂ → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
    if z ∈ Metric.ball z₀ δ then (χ z) • g z + (1 - χ z) • (1 : Matrix (Fin 2) (Fin 2) ℝ) else 1
  have hone_pos : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
    let v : ℂ := ⟨x 0, x 1⟩
    have hv : v ≠ 0 := by
      intro h0; apply hx; ext i; fin_cases i
      · simpa [v] using congrArg Complex.re h0
      · simpa [v] using congrArg Complex.im h0
    have hxv : complexToVec2 v = x := by ext i; fin_cases i <;> rfl
    have hdot : star x ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x =
        riemannianMetricEval (1 : Matrix (Fin 2) (Fin 2) ℝ) v v := by
      simp only [star_trivial]
      rw [riemannianMetricEval_eq_dotProduct, hxv]
    rw [hdot, riemannianMetricEval_one_self]
    exact pow_pos (norm_pos_iff.mpr hv) 2
  have hgExt_pos : ∀ z : ℂ, (gExt z).PosDef := fun z ↦ by
    dsimp only [gExt]
    split_ifs with hz
    · have h01 : χ z ∈ Icc 0 1 := ⟨χ.nonneg, χ.le_one⟩
      rcases eq_or_lt_of_le h01.2 with h1 | hlt
      · simpa [h1] using hg_pos z hz
      · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
        · have h01g : g z 1 0 = g z 0 1 := by
            simpa using congrArg (fun A : Matrix _ _ ℝ ↦ A 0 1) (hg_pos z hz).isHermitian.eq
          ext i j
          fin_cases i <;> fin_cases j <;> simp [h01g]
        · let v : ℂ := ⟨x 0, x 1⟩
          have hv : v ≠ 0 := by
            intro h0; apply hx; ext i; fin_cases i
            · simpa [v] using congrArg Complex.re h0
            · simpa [v] using congrArg Complex.im h0
          have hxv : complexToVec2 v = x := by ext i; fin_cases i <;> rfl
          have hdot1 : star x ⬝ᵥ g z *ᵥ x = riemannianMetricEval (g z) v v := by
            simp only [star_trivial]; rw [riemannianMetricEval_eq_dotProduct, hxv]
          have hdot2 : star x ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x =
              riemannianMetricEval (1 : Matrix (Fin 2) (Fin 2) ℝ) v v := by
            simp only [star_trivial]; rw [riemannianMetricEval_eq_dotProduct, hxv]
          have hsm1 : 0 ≤ star x ⬝ᵥ ((χ z • g z) *ᵥ x) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hdot1]
            exact mul_nonneg h01.1 (riemannianMetricEval_pos (hg_pos z hz) hv).le
          have hsm2 : 0 < star x ⬝ᵥ (((1 - χ z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hdot2,
              riemannianMetricEval_one_self]
            exact mul_pos (sub_pos.mpr hlt) (pow_pos (norm_pos_iff.mpr hv) 2)
          simpa [Matrix.add_mulVec, dotProduct_add] using add_pos_of_nonneg_of_pos hsm1 hsm2
    · exact hone_pos
  have hgExt_smooth : ∀ i j : Fin 2, ContDiff ℝ ∞ (fun z ↦ gExt z i j) := by
    intro i j
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball z₀ δ
    · have hev : (fun w ↦ gExt w i j) =ᶠ[𝓝 z]
          fun w ↦ χ w * g w i j + (1 - χ w) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        dsimp only [gExt]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw h)]
        rfl
      have hcd : ContDiffOn ℝ ∞
          (fun w ↦ χ w * g w i j + (1 - χ w) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
          (Metric.ball z₀ δ) :=
        ((χ.contDiff.contDiffOn).mul (hg_smooth i j)).add
          ((contDiffOn_const.sub χ.contDiff.contDiffOn).mul contDiffOn_const)
      exact (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq hev
    · have hout : z ∈ (Metric.closedBall z₀ (δ / 2))ᶜ := by
        simp only [mem_compl_iff, Metric.mem_closedBall, Metric.mem_ball, not_le, not_lt] at hz ⊢
        linarith
      have hev : (fun w ↦ gExt w i j) =ᶠ[𝓝 z]
          fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hout] with w hw
        have hχ0 : χ w = 0 := χ.zero_of_le_dist (by
          simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hw
          exact hw.le)
        dsimp only [gExt]
        split_ifs <;> simp [hχ0]
      exact (contDiffAt_const (c := (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).congr_of_eventuallyEq hev
  let Jg : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) ℂ :=
    { toEndomorphism :=
        ⟨fun z ↦ metricJCLM (gExt z), fun z ↦ by
          rw [contMDiffAt_hom_bundle]
          refine ⟨contMDiffAt_id, ?_⟩
          have hJ_cd : ContDiff ℝ ∞ (fun w ↦ metricJCLM (gExt w)) :=
            contDiffOn_univ.mp
              (contDiffOn_metricJCLM (fun i j ↦ (hgExt_smooth i j).contDiffOn)
                fun w _ ↦ hgExt_pos w)
          simpa [inCoordinates_tangent_bundle_core_model_space] using
            (hJ_cd.contDiffAt (x := z)).contMDiffAt⟩
      square_neg := fun z ↦ ContinuousLinearMap.ext fun v ↦ metricJCLM_sq_neg (hgExt_pos z) v }
  have ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) c)),
      b 1 = Jg c (b 0) → b.orientation =
        TauCeti.complexManifoldOrientationIsothermalChart.orientationAt c := by
    intro c b hb1
    rw [TauCeti.orientationAt_complexManifoldOrientation_isothermal_chart]
    let eT : ℂ ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) c :=
      (NormedSpace.fromTangentSpace c).symm.toLinearEquiv
    let bc : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) c) := Complex.basisOneI.map eT
    have hbc : Complex.orientation = bc.orientation := by
      change Complex.basisOneI.orientation =
        Orientation.map (Fin 2) eT Complex.basisOneI.orientation
      have hmap : eT = LinearEquiv.refl ℝ ℂ := by
        ext v; exact NormedSpace.fromTangentSpace_symm_apply c v
      have hrefl : Orientation.map (Fin 2) (LinearEquiv.refl ℝ ℂ) Complex.basisOneI.orientation =
          Complex.basisOneI.orientation :=
        DFunLike.congr_fun (Orientation.map_refl (Fin 2)) Complex.basisOneI.orientation
      rw [← hrefl]
      exact congrArg (fun f : ℂ ≃ₗ[ℝ] ℂ ↦ Orientation.map (Fin 2) f Complex.basisOneI.orientation)
        hmap.symm
    rw [hbc, eq_comm, Module.Basis.orientation_eq_iff_det_pos]
    have hb0 : NormedSpace.fromTangentSpace c (b 0) ≠ 0 := by
      intro h0
      exact b.ne_zero 0 ((NormedSpace.fromTangentSpace c).injective (h0.trans (map_zero _).symm))
    have hdet : 0 < bc.det b := by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      have h0 : bc.toMatrix b 0 0 = (NormedSpace.fromTangentSpace c (b 0)).re := rfl
      have h1 : bc.toMatrix b 1 0 = (NormedSpace.fromTangentSpace c (b 0)).im := rfl
      have h2 : bc.toMatrix b 0 1 = (NormedSpace.fromTangentSpace c (b 1)).re := rfl
      have h3 : bc.toMatrix b 1 1 = (NormedSpace.fromTangentSpace c (b 1)).im := rfl
      rw [h0, h1, h2, h3]
      have hb1' : NormedSpace.fromTangentSpace c (b 1) =
          metricJCLM (gExt c) (NormedSpace.fromTangentSpace c (b 0)) := hb1
      rw [hb1', mul_comm ((metricJCLM (gExt c) (NormedSpace.fromTangentSpace c (b 0))).re)]
      exact metricJCLM_det_pos (hgExt_pos c) hb0
    exact hdet
  obtain ⟨r₀, φ, hr₀, hφ0, hφ_cd, hφ_emb, hφ_hol, hφ_or⟩ :=
    TauCeti.exists_isothermalChart Jg TauCeti.complexManifoldOrientationIsothermalChart ho z₀
  have hφ_cont0 : ContinuousAt φ 0 :=
    (hφ_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)))
  have h0_mem : φ 0 ∈ Metric.ball z₀ (δ / 4) := by
    rw [hφ0]
    exact Metric.mem_ball_self (by positivity : 0 < δ / 4)
  have hpre_nhds : φ ⁻¹' Metric.ball z₀ (δ / 4) ∈ 𝓝 (0 : ℂ) :=
    hφ_cont0.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h0_mem)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  set r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  refine ⟨r, φ, hr, hφ0, ?_, ?_, ?_, ?_, fun z hz ↦ ?_⟩
  · exact (contMDiffOn_iff_contDiffOn.mp hφ_cd).mono (Metric.ball_subset_ball (min_le_left _ _))
  · intro z hz
    have hz1 : z ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball (min_le_right _ _) hz
    exact Metric.ball_subset_ball (by linarith) (hr₁_sub hz1)
  · intro z₁ hz₁ z₂ hz₂ hEq
    exact congrArg Subtype.val
      (hφ_emb.injective (a₁ := ⟨z₁, Metric.ball_subset_ball (min_le_left _ _) hz₁⟩)
        (a₂ := ⟨z₂, Metric.ball_subset_ball (min_le_left _ _) hz₂⟩) hEq)
  · let U : Set (Metric.ball (0 : ℂ) r₀) := {w | w.1 ∈ Metric.ball (0 : ℂ) r}
    have hU_open : IsOpen U := isOpen_induced Metric.isOpen_ball
    have himg : φ '' Metric.ball 0 r = (fun w : Metric.ball 0 r₀ ↦ φ w.1) '' U := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, Metric.ball_subset_ball (min_le_left _ _) hw⟩, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.1, hw, rfl⟩
    rw [himg]
    exact hφ_emb.isOpenMap U hU_open
  · have hz₀ : z ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _) hz
    have hφz_small : φ z ∈ Metric.ball z₀ (δ / 4) :=
      hr₁_sub (Metric.ball_subset_ball (min_le_right _ _) hz)
    have hφz_big : φ z ∈ Metric.ball z₀ δ := Metric.ball_subset_ball (by linarith) hφz_small
    have hg_eq : gExt (φ z) = g (φ z) := by
      have hχ1 : χ (φ z) = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hφz_small)
      dsimp only [gExt]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hφz_big h), hχ1]
      ext a b; simp
    have hhol_z := hφ_hol z hz₀
    have hcomm : fderiv ℝ φ z Complex.I = metricJCLM (g (φ z)) (fderiv ℝ φ z 1) := by
      have h1 := hhol_z.mfderiv_apply_commute (1 : ℂ)
      rw [TauCeti.complexAlmostComplexStructure_apply, mul_one] at h1
      have h2 := congrArg (NormedSpace.fromTangentSpace (φ z)) h1
      rw [mfderiv_eq_fderiv] at h2
      change (fderiv ℝ φ z) Complex.I =
        NormedSpace.fromTangentSpace (φ z)
          (Jg.toEndomorphism (φ z) (fderiv ℝ φ z (1 : ℂ))) at h2
      have hJg : Jg.toEndomorphism (φ z) = metricJCLM (gExt (φ z)) := rfl
      rw [hJg, hg_eq] at h2
      exact h2
    let U : TopologicalSpace.Opens ℂ := ⟨Metric.ball (0 : ℂ) r₀, Metric.isOpen_ball⟩
    have hinv_sub := (hφ_or (⟨z, hz₀⟩ : U)).isInvertible_mfderiv
    have hmf_sub : ∀ v : TangentSpace 𝓘(ℝ, ℂ) (⟨z, hz₀⟩ : U),
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : U ↦ φ w.1) ⟨z, hz₀⟩ v =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z)).symm
            (fderiv ℝ φ z (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)) := fun v ↦ by
      have h1 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ))
        (U := U) (f := φ) (x := (⟨z, hz₀⟩ : U)) v
      rw [mfderiv_eq_fderiv] at h1
      exact h1
    have hinv : (fderiv ℝ φ z).IsInvertible := by
      obtain ⟨e, he⟩ := hinv_sub
      let e' : ℂ ≃L[ℝ] ℂ :=
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.trans e).trans
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z))
      have he' : (e' : ℂ →L[ℝ] ℂ) = fderiv ℝ φ z := by
        ext v
        have hv := (DFunLike.congr_fun he ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)).trans
          (hmf_sub _)
        exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z)) hv
      exact ⟨e', he'⟩
    have hφ1_ne : fderiv ℝ φ z 1 ≠ 0 := by
      obtain ⟨e, he⟩ := hinv
      intro h0
      have h10 : e 1 = 0 := by
        change (e : ℂ →L[ℝ] ℂ) 1 = 0
        rw [he]; exact h0
      exact one_ne_zero (e.injective (h10.trans (map_zero e).symm))
    refine ⟨hinv, ?_, ?_⟩
    · rw [isOrientationPreservingAt_iff, hcomm]
      exact metricJCLM_det_pos (hg_pos (φ z) hφz_big) hφ1_ne
    · rw [isMetricConformalAt_iff, hcomm]
      exact ⟨(metricJCLM_isometry (hg_pos (φ z) hφz_big) _ _).symm,
        metricJCLM_orth (hg_pos (φ z) hφz_big) _, hφ1_ne⟩

/-! ### 4. Sharpness of positive definiteness -/

/-- **Sharpness of positive definiteness.** For the degenerate positive-semidefinite metric
`g₀ = diag(1, 0)` on `ℂ`, no map `φ : ℂ → ℂ` with invertible derivative at `0` can be
`g₀`-conformal at `0`. -/
theorem not_exists_isMetricConformalAt_degenerate :
    let g₀ : ℂ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0
    ¬ ∃ φ : ℂ → ℂ, (fderiv ℝ φ 0).IsInvertible ∧ IsMetricConformalAt g₀ φ 0 := by
  intro g₀ ⟨φ, ⟨e, he⟩, hconf⟩
  rw [isMetricConformalAt_iff] at hconf
  rcases hconf with ⟨hnorm, horth, _⟩
  have heval : ∀ v w : ℂ, riemannianMetricEval (g₀ (φ 0)) v w = v.re * w.re := by
    intro v w
    simp [riemannianMetricEval_def, g₀]
  rw [heval, heval] at hnorm
  rw [heval] at horth
  have hx0 : (fderiv ℝ φ 0 1).re = 0 := by
    rcases mul_eq_zero.mp horth with hx | hy
    · exact hx
    · have hsq : (fderiv ℝ φ 0 1).re ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq
  have hy0 : (fderiv ℝ φ 0 Complex.I).re = 0 := by
    have hsq : (fderiv ℝ φ 0 Complex.I).re ^ 2 = 0 := by nlinarith [hx0]
    exact sq_eq_zero_iff.mp hsq
  let u : ℂ := ((fderiv ℝ φ 0 Complex.I).im : ℂ) • (1 : ℂ) -
    ((fderiv ℝ φ 0 1).im : ℂ) • Complex.I
  have hLu : fderiv ℝ φ 0 u = 0 := by
    have hu_eq :
        u = (fderiv ℝ φ 0 Complex.I).im • (1 : ℂ) - (fderiv ℝ φ 0 1).im • Complex.I := by
      simp [u, Complex.real_smul]
    rw [hu_eq, map_sub, map_smul, map_smul]
    apply Complex.ext
    · simp [hx0, hy0]
    · simp [hx0, hy0]; ring
  have hu0 : u = 0 := e.injective (by
    change (e : ℂ →L[ℝ] ℂ) u = (e : ℂ →L[ℝ] ℂ) 0
    rw [he, hLu, map_zero])
  have h1_im : (fderiv ℝ φ 0 1).im = 0 := by
    have := congrArg Complex.im hu0
    simpa [u] using this
  have h1_zero : fderiv ℝ φ 0 1 = 0 := Complex.ext hx0 h1_im
  have h1_e : e 1 = 0 := by
    change (e : ℂ →L[ℝ] ℂ) 1 = 0
    rw [he, h1_zero]
  exact one_ne_zero (e.injective (h1_e.trans (map_zero e).symm))

end Complex

end
