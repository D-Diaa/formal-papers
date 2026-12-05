module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.RandomMatrix.ComplexGaussianConcentration
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments

/-!
# Phase-Invariant Distance, Alternating Projections, and Wirtinger Landscape Geometry

Foundational deterministic geometry and Gaussian fourth-moment landscape identities for non-convex
phase retrieval on complex Euclidean spaces:

1. **Phase-invariant distance (`phaseDist`)**: closed-form radial-inner-product representation,
   attainment by optimal global phase alignment, symmetry, triangle inequality, and zero-locus
   characterization up to unit complex phase.
2. **Alternating projections / Gerchberg--Saxton**: linear sensing operator `phaseLinOp`, modulus
   torus `modulusTorus` with explicit metric projection `projModulusTorus`, alternating projection
   step and iterates, exact fixed-point characterizations, monotone residual decrease, and
   injective pullback iterates.
3. **Quartic phase retrieval objective & population landscape**: `phaseQuarticLoss`,
   Wirtinger gradient `phaseQuarticGrad`, real directional derivatives `secondDeriv`,
   real-analyticity in split Euclidean coordinates, zero locus, coercivity under spanning
   measurements, deterministic local contraction, exact Gaussian fourth-moment Wirtinger
   curvature identity and lower bound, and complete first- and second-order critical-point
   classification of the Gaussian population objective.

## Main declarations

* `Optimization.phaseDist`, `Optimization.phaseDist_eq_sqrt`, `Optimization.phaseDist_sq`,
  `Optimization.exists_phase_norm_sub_eq_phaseDist`, `Optimization.phaseDist_triangle`,
  `Optimization.phaseDist_eq_zero_iff`.
* `Optimization.phaseLinOp`, `Optimization.modulusTorus`, `Optimization.projModulusTorus`,
  `Optimization.alternatingProjStep`, `Optimization.alternatingProjIter`,
  `Optimization.alternatingProjPullback`.
* `Optimization.phaseQuarticLoss`, `Optimization.phaseQuarticGrad`, `Optimization.secondDeriv`,
  `Optimization.wirtingerQuadTerm`, `Optimization.populationPhaseLoss`,
  `Optimization.populationPhaseGrad`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

namespace Optimization

private lemma real_smul_euclidean {ι : Type*} (r : ℝ) (x : EuclideanSpace ℂ ι) :
    r • x = (r : ℂ) • x := by ext i; simp [Complex.real_smul]

private lemma single_inner_apply {n : ℕ} (i : Fin n) (y : EuclideanSpace ℂ (Fin n)) :
    ⟪EuclideanSpace.single i (1 : ℂ), y⟫_ℂ = y i := by simp [PiLp.inner_apply, PiLp.single_apply]

private lemma re_ofReal_mul_complex (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp

/-! ### 1. Phase-Invariant Distance -/

section PhaseDist

variable {ι : Type*} [Fintype ι]

/-- Phase-invariant Euclidean distance `inf_{φ ∈ ℝ} ‖x - exp(i φ) • y‖` on `EuclideanSpace ℂ ι`. -/
def phaseDist (x y : EuclideanSpace ℂ ι) : ℝ :=
  ⨅ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • y‖

/-- Definitional unfolding of `Optimization.phaseDist`. -/
theorem phaseDist_def (x y : EuclideanSpace ℂ ι) :
    phaseDist x y = ⨅ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • y‖ := by rfl

private lemma norm_sub_exp_mul_I_smul_sq (x y : EuclideanSpace ℂ ι) (φ : ℝ) :
    ‖x - Complex.exp ((φ : ℂ) * Complex.I) • y‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (Complex.exp ((φ : ℂ) * Complex.I) * ⟪x, y⟫_ℂ).re := by
  rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
    RCLike.re_to_complex]; ring

private lemma norm_sub_neg_arg_eq_sqrt (x y : EuclideanSpace ℂ ι) :
    ‖x - Complex.exp (((-(⟪x, y⟫_ℂ).arg : ℝ) : ℂ) * Complex.I) • y‖ =
      Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_ℂ‖) := by
  have hsq : ‖x - Complex.exp (((-(⟪x, y⟫_ℂ).arg : ℝ) : ℂ) * Complex.I) • y‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_ℂ‖ := by
    rw [norm_sub_exp_mul_I_smul_sq (x := x) (y := y) (φ := -(⟪x, y⟫_ℂ).arg)]; congr 2
    let θ : ℂ := ((⟪x, y⟫_ℂ).arg : ℂ) * Complex.I
    have hz : (‖⟪x, y⟫_ℂ‖ : ℂ) * Complex.exp θ = ⟪x, y⟫_ℂ :=
      Complex.norm_mul_exp_arg_mul_I (⟪x, y⟫_ℂ)
    have hexp : Complex.exp (((-(⟪x, y⟫_ℂ).arg : ℝ) : ℂ) * Complex.I) * ⟪x, y⟫_ℂ =
        (‖⟪x, y⟫_ℂ‖ : ℂ) := by
      conv_lhs => arg 2; rw [← hz]
      rw [Complex.ofReal_neg, neg_mul, show ((⟪x, y⟫_ℂ).arg : ℂ) * Complex.I = θ from rfl,
        Complex.exp_neg]
      calc (Complex.exp θ)⁻¹ * ((‖⟪x, y⟫_ℂ‖ : ℂ) * Complex.exp θ)
          = (‖⟪x, y⟫_ℂ‖ : ℂ) * ((Complex.exp θ)⁻¹ * Complex.exp θ) := by ring
        _ = (‖⟪x, y⟫_ℂ‖ : ℂ) := by rw [inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
    rw [hexp, Complex.ofReal_re]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma sqrt_le_norm_sub_exp_mul_I_smul (x y : EuclideanSpace ℂ ι) (φ : ℝ) :
    Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_ℂ‖) ≤
      ‖x - Complex.exp ((φ : ℂ) * Complex.I) • y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (x - _))]; refine Real.sqrt_le_sqrt ?_
  rw [norm_sub_exp_mul_I_smul_sq]
  linarith [(Complex.re_le_norm (Complex.exp ((φ : ℂ) * Complex.I) * ⟪x, y⟫_ℂ)).trans_eq
    (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])]

/-- Closed-form radial-inner-product formula for `phaseDist`. -/
theorem phaseDist_eq_sqrt (x y : EuclideanSpace ℂ ι) :
    phaseDist x y = Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_ℂ‖) := by
  rw [phaseDist_def]; refine le_antisymm ?_ (le_ciInf (sqrt_le_norm_sub_exp_mul_I_smul x y))
  exact (ciInf_le ⟨0, by rintro _ ⟨φ, rfl⟩; exact norm_nonneg _⟩
    (-(⟪x, y⟫_ℂ).arg)).trans_eq (norm_sub_neg_arg_eq_sqrt x y)

/-- Squared closed-form identity for `phaseDist`. -/
theorem phaseDist_sq (x y : EuclideanSpace ℂ ι) :
    phaseDist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_ℂ‖ := by
  rw [phaseDist_eq_sqrt, Real.sq_sqrt
    (by nlinarith [norm_inner_le_norm (𝕜 := ℂ) x y, sq_nonneg (‖x‖ - ‖y‖)])]

/-- Attainment of the infimum in `phaseDist` by an explicit phase angle `φ : ℝ`. -/
theorem exists_phase_norm_sub_eq_phaseDist (x y : EuclideanSpace ℂ ι) :
    ∃ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • y‖ = phaseDist x y :=
  ⟨-(⟪x, y⟫_ℂ).arg, (norm_sub_neg_arg_eq_sqrt x y).trans (phaseDist_eq_sqrt x y).symm⟩

/-- Nonnegativity of `phaseDist`. -/
theorem phaseDist_nonneg (x y : EuclideanSpace ℂ ι) : 0 ≤ phaseDist x y := by
  rw [phaseDist_eq_sqrt]; exact Real.sqrt_nonneg _

private lemma phaseDist_le_norm_sub_phase (x y : EuclideanSpace ℂ ι) (φ : ℝ) :
    phaseDist x y ≤ ‖x - Complex.exp ((φ : ℂ) * Complex.I) • y‖ := by
  rw [phaseDist_eq_sqrt]; exact sqrt_le_norm_sub_exp_mul_I_smul x y φ

/-- Upper bound `phaseDist x y ≤ ‖x - y‖` corresponding to `φ = 0`. -/
theorem phaseDist_le_norm_sub (x y : EuclideanSpace ℂ ι) : phaseDist x y ≤ ‖x - y‖ := by
  simpa using phaseDist_le_norm_sub_phase x y 0

/-- Symmetry of `phaseDist`. -/
theorem phaseDist_comm (x y : EuclideanSpace ℂ ι) : phaseDist x y = phaseDist y x := by
  rw [phaseDist_eq_sqrt, phaseDist_eq_sqrt, norm_inner_symm, add_comm (‖x‖ ^ 2)]

@[simp, grind =]
theorem phaseDist_self (x : EuclideanSpace ℂ ι) : phaseDist x x = 0 :=
  le_antisymm ((phaseDist_le_norm_sub x x).trans_eq (by simp)) (phaseDist_nonneg x x)

/-- Triangle inequality for `phaseDist`. -/
theorem phaseDist_triangle (x y z : EuclideanSpace ℂ ι) :
    phaseDist x z ≤ phaseDist x y + phaseDist y z := by
  obtain ⟨φ₁, hφ₁⟩ := exists_phase_norm_sub_eq_phaseDist x y
  obtain ⟨φ₂, hφ₂⟩ := exists_phase_norm_sub_eq_phaseDist y z
  have hrot : Complex.exp ((φ₁ : ℂ) * Complex.I) • y -
      Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I) • z =
      Complex.exp ((φ₁ : ℂ) * Complex.I) • (y - Complex.exp ((φ₂ : ℂ) * Complex.I) • z) := by
    rw [smul_sub, smul_smul, ← Complex.exp_add, Complex.ofReal_add, add_mul]
  calc phaseDist x z ≤ ‖x - Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I) • z‖ :=
        phaseDist_le_norm_sub_phase x z (φ₁ + φ₂)
    _ ≤ ‖x - Complex.exp ((φ₁ : ℂ) * Complex.I) • y‖ + ‖Complex.exp ((φ₁ : ℂ) * Complex.I) • y -
          Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I) • z‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le
          (x - Complex.exp ((φ₁ : ℂ) * Complex.I) • y)
          (Complex.exp ((φ₁ : ℂ) * Complex.I) • y -
            Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I) • z)
    _ = phaseDist x y + phaseDist y z := by
        rw [hφ₁, hrot, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, hφ₂]

/-- Zero-locus characterization: `phaseDist x y = 0` iff `x` and `y` agree up to a unit phase. -/
theorem phaseDist_eq_zero_iff (x y : EuclideanSpace ℂ ι) :
    phaseDist x y = 0 ↔ ∃ φ : ℝ, x = Complex.exp ((φ : ℂ) * Complex.I) • y := by
  refine ⟨fun h0 ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_phase_norm_sub_eq_phaseDist x y
    exact ⟨φ, sub_eq_zero.mp (norm_eq_zero.mp (hφ.trans h0))⟩
  · subst hφ; exact le_antisymm ((phaseDist_le_norm_sub_phase _ y φ).trans_eq (by simp))
      (phaseDist_nonneg _ _)

private lemma phaseDist_smul_real (r : ℝ) (x y : EuclideanSpace ℂ ι) :
    phaseDist (r • x) (r • y) = |r| * phaseDist x y := by
  rw [phaseDist_eq_sqrt, phaseDist_eq_sqrt]
  have hr : ‖(r • x : EuclideanSpace ℂ ι)‖ ^ 2 + ‖(r • y : EuclideanSpace ℂ ι)‖ ^ 2 -
      2 * ‖⟪r • x, r • y⟫_ℂ‖ = r ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_ℂ‖) := by
    rw [norm_smul, norm_smul, real_smul_euclidean, real_smul_euclidean, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    calc (|r| * ‖x‖) ^ 2 + (|r| * ‖y‖) ^ 2 - 2 * (|r| * (|r| * ‖⟪x, y⟫_ℂ‖))
        = (|r| ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_ℂ‖) := by ring
      _ = r ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_ℂ‖) := by rw [sq_abs]
  rw [hr, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

end PhaseDist

/-! ### 2. Alternating Projections / Gerchberg--Saxton -/

section AlternatingProjections

variable {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)

/-- Linear measurement operator `x ↦ (⟪v k, x⟫_ℂ)_{k : Fin m}` for phase retrieval. -/
def phaseLinOp : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) where
  toFun x := WithLp.toLp 2 fun k ↦ ⟪v k, x⟫_ℂ
  map_add' x y := by ext k; simp [inner_add_right]
  map_smul' c x := by ext k; simp [inner_smul_right]

/-- Definitional unfolding of `Optimization.phaseLinOp`. -/
theorem phaseLinOp_def (x : EuclideanSpace ℂ (Fin n)) :
    phaseLinOp v x = WithLp.toLp 2 (fun k ↦ ⟪v k, x⟫_ℂ) := by rfl

@[simp, grind =]
theorem phaseLinOp_apply (x : EuclideanSpace ℂ (Fin n)) (k : Fin m) :
    (phaseLinOp v x) k = ⟪v k, x⟫_ℂ := by rfl

/-- The modulus torus `{y ∈ ℂ^m | ∀ k, ‖y k‖ = b k}` encoding phaseless magnitude constraints. -/
def modulusTorus : Set (EuclideanSpace ℂ (Fin m)) := {y | ∀ k, ‖y k‖ = b k}

/-- Definitional unfolding of `Optimization.modulusTorus`. -/
theorem modulusTorus_def : modulusTorus b = {y : EuclideanSpace ℂ (Fin m) | ∀ k, ‖y k‖ = b k} := by
  rfl

@[simp, grind =]
theorem mem_modulusTorus_iff {b : Fin m → ℝ} {y : EuclideanSpace ℂ (Fin m)} :
    y ∈ modulusTorus b ↔ ∀ k, ‖y k‖ = b k := Iff.rfl

/-- Coordinatewise metric projection onto `modulusTorus b`, assigning phase `1` at zero entries. -/
def projModulusTorus (y : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun k ↦ if y k = 0 then (b k : ℂ) else ((b k / ‖y k‖ : ℝ) : ℂ) * y k

/-- Definitional unfolding of `Optimization.projModulusTorus`. -/
theorem projModulusTorus_def (y : EuclideanSpace ℂ (Fin m)) :
    projModulusTorus b y =
      WithLp.toLp 2 (fun k ↦ if y k = 0 then (b k : ℂ) else ((b k / ‖y k‖ : ℝ) : ℂ) * y k) := by
  rfl

@[simp, grind =]
theorem projModulusTorus_apply (y : EuclideanSpace ℂ (Fin m)) (k : Fin m) :
    (projModulusTorus b y) k =
      if y k = 0 then (b k : ℂ) else ((b k / ‖y k‖ : ℝ) : ℂ) * y k := by rfl

/-- When `∀ k, 0 ≤ b k`, `projModulusTorus b y` lies in `modulusTorus b`. -/
theorem projModulusTorus_mem_modulusTorus {b : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k)
    (y : EuclideanSpace ℂ (Fin m)) : projModulusTorus b y ∈ modulusTorus b := fun k ↦ by
  rw [projModulusTorus_apply]; split_ifs with hyk
  · rw [Complex.norm_real, Real.norm_of_nonneg (hb k)]
  · have hpos : 0 < ‖y k‖ := norm_pos_iff.mpr hyk
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hb k) hpos.le),
      div_mul_cancel₀ _ hpos.ne']

/-- Every point of `modulusTorus b` is fixed by `projModulusTorus b`. -/
theorem projModulusTorus_eq_self_of_mem_modulusTorus {b : Fin m → ℝ}
    {y : EuclideanSpace ℂ (Fin m)} (hy : y ∈ modulusTorus b) : projModulusTorus b y = y := by
  ext k; rw [projModulusTorus_apply]; split_ifs with hyk
  · rw [hyk, ← hy k, hyk, norm_zero, Complex.ofReal_zero]
  · rw [← hy k, div_self (norm_ne_zero_iff.mpr hyk), Complex.ofReal_one, one_mul]

/-- Metric optimality of `projModulusTorus` over `modulusTorus b`. -/
theorem norm_projModulusTorus_sub_le {b : Fin m → ℝ} (y : EuclideanSpace ℂ (Fin m))
    {z : EuclideanSpace ℂ (Fin m)} (hz : z ∈ modulusTorus b) :
    ‖projModulusTorus b y - y‖ ≤ ‖z - y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (projModulusTorus b y - y)),
    ← Real.sqrt_sq (norm_nonneg (z - y))]
  refine Real.sqrt_le_sqrt ?_; rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simp only [PiLp.sub_apply, projModulusTorus_apply]; split_ifs with hyk
  · rw [hyk, sub_zero, sub_zero, ← hz k, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg (z k))]
  · have hyn : ‖y k‖ ≠ 0 := norm_ne_zero_iff.mpr hyk
    rw [show ((b k / ‖y k‖ : ℝ) : ℂ) * y k - y k = ((b k / ‖y k‖ - 1 : ℝ) : ℂ) * y k by
      push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmul : (b k / ‖y k‖ - 1) * ‖y k‖ = b k - ‖y k‖ := by field_simp [hyn]
    rw [← abs_of_nonneg (norm_nonneg (y k)), ← abs_mul, abs_of_nonneg (norm_nonneg (y k)), hmul,
      ← hz k]
    exact abs_norm_sub_norm_le (z k) (y k)

/-- One step of Gerchberg--Saxton alternating projections `y ↦ P_{Range(A)}(P_E(y))`. -/
def alternatingProjStep (y : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℂ (Fin m) :=
  (LinearMap.range (phaseLinOp v)).starProjection (projModulusTorus b y)

/-- Definitional unfolding of `Optimization.alternatingProjStep`. -/
theorem alternatingProjStep_def (y : EuclideanSpace ℂ (Fin m)) :
    alternatingProjStep v b y =
      (LinearMap.range (phaseLinOp v)).starProjection (projModulusTorus b y) := by rfl

/-- Iterates `y_t` of alternating projections starting at `y₀`. -/
def alternatingProjIter (y₀ : EuclideanSpace ℂ (Fin m)) : ℕ → EuclideanSpace ℂ (Fin m)
  | 0 => y₀
  | t + 1 => alternatingProjStep v b (alternatingProjIter y₀ t)

/-- Definitional unfolding of `Optimization.alternatingProjIter` via `Nat.iterate`. -/
theorem alternatingProjIter_def (y₀ : EuclideanSpace ℂ (Fin m)) (t : ℕ) :
    alternatingProjIter v b y₀ t = (alternatingProjStep v b)^[t] y₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [alternatingProjIter, Function.iterate_succ_apply', ih]

@[simp, grind =]
theorem alternatingProjIter_zero (y₀ : EuclideanSpace ℂ (Fin m)) :
    alternatingProjIter v b y₀ 0 = y₀ := by rfl

@[simp, grind =]
theorem alternatingProjIter_succ (y₀ : EuclideanSpace ℂ (Fin m)) (t : ℕ) :
    alternatingProjIter v b y₀ (t + 1) =
      alternatingProjStep v b (alternatingProjIter v b y₀ t) := by rfl

private lemma alternatingProjIter_mem_range_of_one_le (y₀ : EuclideanSpace ℂ (Fin m)) {t : ℕ}
    (ht : 1 ≤ t) : alternatingProjIter v b y₀ t ∈ LinearMap.range (phaseLinOp v) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; exact Submodule.starProjection_apply_mem _ _

/-- Exact general fixed-point characterization of `alternatingProjStep`. -/
theorem alternatingProjStep_eq_self_iff (y : EuclideanSpace ℂ (Fin m)) :
    alternatingProjStep v b y = y ↔
      y ∈ LinearMap.range (phaseLinOp v) ∧
        projModulusTorus b y - y ∈ (LinearMap.range (phaseLinOp v))ᗮ := by
  rw [alternatingProjStep_def]
  refine ⟨fun h ↦ ⟨h ▸ (LinearMap.range (phaseLinOp v)).starProjection_apply_mem _,
    by simpa only [h] using
      (LinearMap.range (phaseLinOp v)).sub_starProjection_mem_orthogonal (projModulusTorus b y)⟩,
    fun ⟨hyK, horth⟩ ↦ (LinearMap.range (phaseLinOp v)).eq_starProjection_of_mem_orthogonal
      hyK horth⟩

/-- Exact solution fixed-point characterization on `Range(A) ∩ E` when `∀ k, 0 ≤ b k`. -/
theorem mem_range_inter_modulusTorus_iff {b : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k)
    (y : EuclideanSpace ℂ (Fin m)) :
    y ∈ (LinearMap.range (phaseLinOp v) : Set (EuclideanSpace ℂ (Fin m))) ∩ modulusTorus b ↔
      alternatingProjStep v b y = y ∧ projModulusTorus b y = y := by
  refine ⟨fun ⟨hyR, hyE⟩ ↦ ?_, fun ⟨hstep, hp⟩ ↦ ?_⟩
  · have hp := projModulusTorus_eq_self_of_mem_modulusTorus hyE
    exact ⟨by rw [alternatingProjStep_def, hp, Submodule.starProjection_eq_self_iff.mpr hyR], hp⟩
  · exact ⟨(alternatingProjStep_eq_self_iff v b y).mp hstep |>.1,
      hp ▸ projModulusTorus_mem_modulusTorus hb y⟩

/-- Single-step Pythagorean residual decrease for `y ∈ Range(A)` (`∀ k, 0 ≤ b k`). -/
theorem norm_projModulusTorus_sub_alternatingProjStep_le {b : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k)
    {y : EuclideanSpace ℂ (Fin m)} (hy : y ∈ LinearMap.range (phaseLinOp v)) :
    ‖projModulusTorus b (alternatingProjStep v b y) - alternatingProjStep v b y‖ ≤
      ‖projModulusTorus b y - y‖ := by
  let K := LinearMap.range (phaseLinOp v); let z := projModulusTorus b y
  refine (norm_projModulusTorus_sub_le _ (projModulusTorus_mem_modulusTorus hb y)).trans ?_
  change ‖z - K.starProjection z‖ ≤ ‖z - y‖
  have horth : ⟪z - K.starProjection z, K.starProjection z - y⟫_ℂ = 0 :=
    K.starProjection_inner_eq_zero z _ (K.sub_mem (K.starProjection_apply_mem z) hy)
  have hpyth : ‖z - y‖ ^ 2 = ‖z - K.starProjection z‖ ^ 2 + ‖K.starProjection z - y‖ ^ 2 := by
    rw [show z - y = (z - K.starProjection z) + (K.starProjection z - y) by abel,
      @norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]
  rw [← Real.sqrt_sq (norm_nonneg (z - K.starProjection z)), ← Real.sqrt_sq (norm_nonneg (z - y))]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖K.starProjection z - y‖])

/-- Monotone non-increasing modulus-torus residual along alternating projection iterates for
`1 ≤ t`. -/
theorem norm_projModulusTorus_sub_alternatingProjIter_succ_le {b : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k)
    (y₀ : EuclideanSpace ℂ (Fin m)) {t : ℕ} (ht : 1 ≤ t) :
    ‖projModulusTorus b (alternatingProjIter v b y₀ (t + 1)) -
        alternatingProjIter v b y₀ (t + 1)‖ ≤
      ‖projModulusTorus b (alternatingProjIter v b y₀ t) - alternatingProjIter v b y₀ t‖ :=
  norm_projModulusTorus_sub_alternatingProjStep_le v hb
    (alternatingProjIter_mem_range_of_one_le v b y₀ ht)

/-- Monotone non-increasing residual for all `t : ℕ` when `y₀ ∈ Range(A)`. -/
theorem norm_projModulusTorus_sub_alternatingProjIter_succ_le_of_mem_range {b : Fin m → ℝ}
    (hb : ∀ k, 0 ≤ b k) {y₀ : EuclideanSpace ℂ (Fin m)}
    (hy₀ : y₀ ∈ LinearMap.range (phaseLinOp v)) (t : ℕ) :
    ‖projModulusTorus b (alternatingProjIter v b y₀ (t + 1)) -
        alternatingProjIter v b y₀ (t + 1)‖ ≤
      ‖projModulusTorus b (alternatingProjIter v b y₀ t) - alternatingProjIter v b y₀ t‖ := by
  rcases t with _ | t
  · exact norm_projModulusTorus_sub_alternatingProjStep_le v hb hy₀
  · exact norm_projModulusTorus_sub_alternatingProjIter_succ_le v hb y₀ (Nat.succ_pos t)

/-- Pulled-back signal iterate `U_t = A⁻¹(P_{Range(A)}(y_t)) ∈ ℂ^n` when `phaseLinOp v` is
injective; for `t ≥ 1`, `y_t ∈ Range(A)` so `U_t = A⁻¹(y_t)` directly. -/
def alternatingProjPullback (hA : Function.Injective (phaseLinOp v))
    (y₀ : EuclideanSpace ℂ (Fin m)) (t : ℕ) : EuclideanSpace ℂ (Fin n) :=
  (LinearEquiv.ofInjective (phaseLinOp v) hA).symm
    ((LinearMap.range (phaseLinOp v)).orthogonalProjectionOnto (alternatingProjIter v b y₀ t))

/-- Definitional unfolding of `Optimization.alternatingProjPullback`. -/
theorem alternatingProjPullback_def (hA : Function.Injective (phaseLinOp v))
    (y₀ : EuclideanSpace ℂ (Fin m)) (t : ℕ) :
    alternatingProjPullback v b hA y₀ t =
      (LinearEquiv.ofInjective (phaseLinOp v) hA).symm
        ((LinearMap.range (phaseLinOp v)).orthogonalProjectionOnto
          (alternatingProjIter v b y₀ t)) := by rfl

/-- For `1 ≤ t`, `phaseLinOp v` maps the pulled-back iterate `U_t` back to `y_t`. -/
theorem phaseLinOp_alternatingProjPullback (hA : Function.Injective (phaseLinOp v))
    (y₀ : EuclideanSpace ℂ (Fin m)) {t : ℕ} (ht : 1 ≤ t) :
    phaseLinOp v (alternatingProjPullback v b hA y₀ t) = alternatingProjIter v b y₀ t := by
  have hmem := alternatingProjIter_mem_range_of_one_le v b y₀ ht
  change ((LinearEquiv.ofInjective (phaseLinOp v) hA)
    (alternatingProjPullback v b hA y₀ t) : EuclideanSpace ℂ (Fin m)) = _
  rw [alternatingProjPullback_def, LinearEquiv.apply_symm_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.mpr hmem]

/-- Unique preimage characterization `A(u) = y_t ↔ u = U_t` for `1 ≤ t` under injectivity. -/
theorem phaseLinOp_eq_alternatingProjIter_iff (hA : Function.Injective (phaseLinOp v))
    (y₀ : EuclideanSpace ℂ (Fin m)) {t : ℕ} (ht : 1 ≤ t) (u : EuclideanSpace ℂ (Fin n)) :
    phaseLinOp v u = alternatingProjIter v b y₀ t ↔ u = alternatingProjPullback v b hA y₀ t := by
  rw [← phaseLinOp_alternatingProjPullback v b hA y₀ ht]; exact hA.eq_iff

end AlternatingProjections

/-! ### 3. Quartic Phase Retrieval Objective, Contraction, and Population Landscape -/

section QuarticLandscape

/-- Second real directional derivative `(D²f(x))(h, h)` of `f : E → ℝ` at `x` along `h`. -/
def secondDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x h : E) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x h h

/-- Definitional unfolding of `Optimization.secondDeriv`. -/
theorem secondDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x h : E) : secondDeriv f x h = fderiv ℝ (fderiv ℝ f) x h h := by rfl

private lemma secondDeriv_eq_fderiv_directional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ∀ x : E, AnalyticAt ℝ f x) (x h : E) :
    secondDeriv f x h = fderiv ℝ (fun y ↦ fderiv ℝ f y h) x h := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_iff_contDiffAt.mpr fun y ↦ (hf y).contDiffAt
  have hdf := (hsmooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp x (hdf x).hasFDerivAt
  rw [secondDeriv_def, show fderiv ℝ (fun y ↦ fderiv ℝ f y h) x = _ from hcomp.fderiv]; rfl

variable {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (b : Fin m → ℝ)

/-- Empirical quartic phase retrieval objective
`f(x) = (1 / (2 m)) ∑ k, (‖⟪v k, x⟫_ℂ‖² - b_k²)²`. -/
def phaseQuarticLoss (x : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (1 / (2 * (m : ℝ))) * ∑ k : Fin m, (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2

/-- Definitional unfolding of `Optimization.phaseQuarticLoss`. -/
theorem phaseQuarticLoss_def (x : EuclideanSpace ℂ (Fin n)) :
    phaseQuarticLoss v b x =
      (1 / (2 * (m : ℝ))) * ∑ k : Fin m, (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2 := by rfl

/-- Wirtinger gradient `(1 / m) • ∑ k, (‖⟪v k, x⟫_ℂ‖² - b_k²) • (⟪v k, x⟫_ℂ • v k)`. -/
def phaseQuarticGrad (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  (1 / (m : ℝ)) • ∑ k : Fin m, (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) • (⟪v k, x⟫_ℂ • v k)

/-- Definitional unfolding of `Optimization.phaseQuarticGrad`. -/
theorem phaseQuarticGrad_def (x : EuclideanSpace ℂ (Fin n)) :
    phaseQuarticGrad v b x =
      (1 / (m : ℝ)) • ∑ k : Fin m, (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) • (⟪v k, x⟫_ℂ • v k) := by
  rfl

private def innerRealCLM (w : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ)

private def innerImagCLM (w : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
  Complex.imCLM.comp ((innerSL ℂ w).restrictScalars ℝ)

private lemma norm_inner_sq_eq_clm (w y : EuclideanSpace ℂ (Fin n)) :
    ‖⟪w, y⟫_ℂ‖ ^ 2 = (innerRealCLM w y) ^ 2 + (innerImagCLM w y) ^ 2 := by
  rw [Complex.sq_norm]
  simp only [innerRealCLM, innerImagCLM, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
    Complex.normSq_apply, sq]

private lemma analyticAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) : AnalyticAt ℝ (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a t ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a t, f i y) = fun y ↦ f a y + ∑ i ∈ t, f i y from
      funext fun y ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma analyticAt_norm_inner_sq (w x : EuclideanSpace ℂ (Fin n)) :
    AnalyticAt ℝ (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖⟪w, y⟫_ℂ‖ ^ 2) x := by
  simp_rw [norm_inner_sq_eq_clm w]
  exact (((innerRealCLM w).analyticAt x).pow 2).add (((innerImagCLM w).analyticAt x).pow 2)

/-- Real-analyticity of `phaseQuarticLoss v b` on `EuclideanSpace ℂ (Fin n)`. -/
theorem analyticAt_phaseQuarticLoss (x : EuclideanSpace ℂ (Fin n)) :
    AnalyticAt ℝ (phaseQuarticLoss v b) x := by
  rw [show phaseQuarticLoss v b = fun y ↦
      (1 / (2 * (m : ℝ))) * ∑ k : Fin m, (‖⟪v k, y⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2 by ext; rfl]
  exact analyticAt_const.mul (analyticAt_finset_sum Finset.univ fun k _ ↦
    ((analyticAt_norm_inner_sq (v k) x).sub analyticAt_const).pow 2)

/-- Real-analyticity of `phaseQuarticLoss v b` in split real Euclidean coordinates
`EuclideanSpace ℝ (Fin n ⊕ Fin n)` via `TauCeti.complexToRealEuclidean`. -/
theorem analyticOnNhd_phaseQuarticLoss_real :
    AnalyticOnNhd ℝ
      (fun y : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
        phaseQuarticLoss v b
          ((EuclideanSpace.equiv (Fin n) ℂ).symm ((complexToRealEuclidean (Fin n)).symm y)))
      Set.univ := by
  let e : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦
          (EuclideanSpace.equiv (Fin n) ℂ).symm ((complexToRealEuclidean (Fin n)).symm y)
        map_add' := fun a c ↦ by ext i; simp
        map_smul' := fun r a ↦ by ext i; simp [Complex.real_smul] }
  exact fun y _ ↦ (analyticAt_phaseQuarticLoss v b (e y)).comp (e.analyticAt y)

private def normInnerSqDeriv (w x : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
  (2 : ℝ) • ((innerRealCLM w x) • innerRealCLM w + (innerImagCLM w x) • innerImagCLM w)

private lemma hasFDerivAt_norm_inner_sq (w x : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖⟪w, y⟫_ℂ‖ ^ 2) (normInnerSqDeriv w x) x := by
  simp_rw [norm_inner_sq_eq_clm w]
  refine ((((innerRealCLM w).hasFDerivAt (x := x)).pow 2).add
    (((innerImagCLM w).hasFDerivAt (x := x)).pow 2)).congr_fderiv ?_
  ext h; simp only [normInnerSqDeriv, Nat.add_one_sub_one, pow_one, add_apply, smul_apply,
    smul_eq_mul]; ring

private lemma normInnerSqDeriv_apply (w x h : EuclideanSpace ℂ (Fin n)) :
    normInnerSqDeriv w x h = 2 * (star ⟪w, x⟫_ℂ * ⟪w, h⟫_ℂ).re := by
  simp only [normInnerSqDeriv, innerRealCLM, innerImagCLM, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, smul_eq_mul, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- Exact real directional derivative of `phaseQuarticLoss`:
`fderiv ℝ (phaseQuarticLoss v b) x h = 2 * (⟪phaseQuarticGrad v b x, h⟫_ℂ).re`. -/
theorem fderiv_phaseQuarticLoss_apply (x h : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (phaseQuarticLoss v b) x h = 2 * (⟪phaseQuarticGrad v b x, h⟫_ℂ).re := by
  have hterm (k : Fin m) :
      HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ (‖⟪v k, y⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2)
        (((2 : ℝ) * (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2)) • normInnerSqDeriv (v k) x) x := by
    simpa only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using
      ((hasFDerivAt_norm_inner_sq (v k) x).sub_const ((b k) ^ 2)).pow 2
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ hterm k)).const_mul
    (1 / (2 * (m : ℝ)))
  have hfeq : phaseQuarticLoss v b = fun y ↦
      1 / (2 * (m : ℝ)) * ∑ k : Fin m, (‖⟪v k, y⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2 := by ext y; rfl
  rw [hfeq, hsum.fderiv]
  simp only [smul_apply, sum_apply, normInnerSqDeriv_apply, smul_eq_mul, phaseQuarticGrad_def]
  rw [real_smul_euclidean, inner_smul_left, Complex.conj_ofReal, re_ofReal_mul_complex,
    sum_inner, Complex.re_sum]
  by_cases hm : m = 0
  · subst hm; simp
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hinner (k : Fin m) :
        (⟪(‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) • (⟪v k, x⟫_ℂ • v k), h⟫_ℂ).re =
          (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) * (star ⟪v k, x⟫_ℂ * ⟪v k, h⟫_ℂ).re := by
      rw [real_smul_euclidean, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
        re_ofReal_mul_complex, Complex.star_def]
    simp_rw [hinner, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hmR]

/-- Closed-form second real directional derivative of `phaseQuarticLoss`. -/
theorem secondDeriv_phaseQuarticLoss (x h : EuclideanSpace ℂ (Fin n)) :
    secondDeriv (phaseQuarticLoss v b) x h =
      (1 / (m : ℝ)) * ∑ k : Fin m,
        (4 * ((star ⟪v k, x⟫_ℂ * ⟪v k, h⟫_ℂ).re) ^ 2 +
          2 * (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) * ‖⟪v k, h⟫_ℂ‖ ^ 2) := by
  rw [secondDeriv_eq_fderiv_directional (analyticAt_phaseQuarticLoss v b)]
  let L_k (k : Fin m) : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
    (⟪v k, h⟫_ℂ).re • innerRealCLM (v k) + (⟪v k, h⟫_ℂ).im • innerImagCLM (v k)
  have hLk_eq (k : Fin m) (y : EuclideanSpace ℂ (Fin n)) :
      L_k k y = (star ⟪v k, y⟫_ℂ * ⟪v k, h⟫_ℂ).re := by
    simp only [L_k, innerRealCLM, innerImagCLM, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, smul_eq_mul,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have h2m (s : ℝ) : 2 * (1 / (m : ℝ) * s) = (2 / (m : ℝ)) * s := by ring
  have hdir_eq : (fun y ↦ fderiv ℝ (phaseQuarticLoss v b) y h) =
      fun y ↦ (2 / (m : ℝ)) * ∑ k : Fin m, (‖⟪v k, y⟫_ℂ‖ ^ 2 - (b k) ^ 2) * L_k k y := by
    funext y
    rw [fderiv_phaseQuarticLoss_apply, phaseQuarticGrad_def, real_smul_euclidean, inner_smul_left,
      Complex.conj_ofReal, re_ofReal_mul_complex, sum_inner, Complex.re_sum, h2m]
    refine congrArg ((2 / (m : ℝ)) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [real_smul_euclidean, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
      re_ofReal_mul_complex, hLk_eq, Complex.star_def]
  rw [hdir_eq]
  have hterm (k : Fin m) :=
    ((hasFDerivAt_norm_inner_sq (v k) x).sub_const ((b k) ^ 2)).fun_mul ((L_k k).hasFDerivAt)
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ hterm k)).const_mul (2 / (m : ℝ))
  rw [hsum.fderiv]
  simp only [smul_apply, sum_apply, add_apply, normInnerSqDeriv_apply, hLk_eq, smul_eq_mul]
  have hhh (k : Fin m) : (star ⟪v k, h⟫_ℂ * ⟪v k, h⟫_ℂ).re = ‖⟪v k, h⟫_ℂ‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']; simp [sq]
  simp_rw [hhh, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Global nonnegativity of `phaseQuarticLoss v b`. -/
theorem phaseQuarticLoss_nonneg (x : EuclideanSpace ℂ (Fin n)) : 0 ≤ phaseQuarticLoss v b x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-locus characterization of `phaseQuarticLoss` for `1 ≤ m`. -/
theorem phaseQuarticLoss_eq_zero_iff (hm : 1 ≤ m) (x : EuclideanSpace ℂ (Fin n)) :
    phaseQuarticLoss v b x = 0 ↔ ∀ k, ‖⟪v k, x⟫_ℂ‖ = |b k| := by
  have hm_pos : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity
  rw [phaseQuarticLoss_def, mul_eq_zero, or_iff_right hm_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h k ↦ (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_,
    fun h k _ ↦ by rw [h k, sq_abs, sub_self, zero_pow two_ne_zero]⟩
  rw [sq_abs]; linarith [sq_eq_zero_iff.mp (h k (Finset.mem_univ k))]

/-- Coercivity of `phaseQuarticLoss v b` when `1 ≤ m` and the measurement vectors span `ℂ^n`. -/
theorem tendsto_phaseQuarticLoss_cocompact_atTop (hm : 1 ≤ m)
    {v : Fin m → EuclideanSpace ℂ (Fin n)} (hspan : Submodule.span ℂ (Set.range v) = ⊤)
    (b : Fin m → ℝ) :
    Tendsto (phaseQuarticLoss v b) (cocompact (EuclideanSpace ℂ (Fin n))) atTop := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Filter.cocompact_eq_bot]; exact tendsto_bot
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let S : Set (EuclideanSpace ℂ (Fin n)) := Metric.sphere 0 1
    let N : EuclideanSpace ℂ (Fin n) → ℝ := fun x ↦ ∑ k : Fin m, ‖⟪v k, x⟫_ℂ‖ ^ 2
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).exists_isMinOn
      ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, by simp [PiLp.norm_single]⟩
      (by fun_prop : Continuous N).continuousOn
    have hc_pos : 0 < N u₀ := by
      by_contra hle; push Not at hle
      have h0 : N u₀ = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have horth : ∀ w ∈ Submodule.span ℂ (Set.range v), ⟪w, u₀⟫_ℂ = 0 := fun w hw ↦
        Submodule.span_induction
          (by rintro _ ⟨k, rfl⟩; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 k (Finset.mem_univ k))))
          (by simp) (fun a c _ _ ha hc ↦ by rw [inner_add_left, ha, hc, add_zero])
          (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
      have hu0_zero : u₀ = 0 := inner_self_eq_zero.mp (horth u₀ (hspan ▸ Submodule.mem_top))
      have hu0_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀S
      simp [hu0_zero] at hu0_norm
    have hN_lb (x : EuclideanSpace ℂ (Fin n)) : N u₀ * ‖x‖ ^ 2 ≤ N x := by
      by_cases hx : x = 0
      · simp [hx, N]
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hmin : N u₀ ≤ N ((‖x‖⁻¹ : ℝ) • x) := hu₀_min (Metric.mem_sphere.mpr (by
          simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']))
        have hscale : N ((‖x‖⁻¹ : ℝ) • x) = (‖x‖ ^ 2)⁻¹ * N x := by
          dsimp only [N]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [real_smul_euclidean, inner_smul_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), mul_pow, inv_pow]
        rw [hscale] at hmin
        exact (mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖x‖)).trans_eq (by field_simp [hxn.ne'])
    set B : ℝ := ∑ k : Fin m, (b k) ^ 2 + 1
    rw [Filter.tendsto_atTop]; intro M
    let R : ℝ := Real.sqrt (((m : ℝ) * (B + Real.sqrt (2 * (m : ℝ) * max M 0))) / N u₀)
    have hcomp : {x : EuclideanSpace ℂ (Fin n) | R < ‖x‖} ∈
        cocompact (EuclideanSpace ℂ (Fin n)) := by
      convert (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) R).compl_mem_cocompact using 1
      ext x; simp [Metric.closedBall]
    filter_upwards [hcomp] with x hx
    have hR_nn : 0 ≤ ((m : ℝ) * (B + Real.sqrt (2 * (m : ℝ) * max M 0))) / N u₀ := by
      have : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one; positivity
    have hsqR : R ^ 2 < ‖x‖ ^ 2 := by have : 0 ≤ R := Real.sqrt_nonneg _; nlinarith
    rw [Real.sq_sqrt hR_nn, div_lt_iff₀ hc_pos, mul_comm (‖x‖ ^ 2)] at hsqR
    have hsum_avg : ∑ _k : Fin m, (B + Real.sqrt (2 * (m : ℝ) * max M 0)) ≤
        ∑ k : Fin m, ‖⟪v k, x⟫_ℂ‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact hsqR.le.trans (hN_lb x)
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_le_of_sum_le
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) hsum_avg
    have hbk₀ : (b k₀) ^ 2 ≤ B :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ k₀)).trans (by linarith)
    have hsq_term : 2 * (m : ℝ) * max M 0 ≤ (‖⟪v k₀, x⟫_ℂ‖ ^ 2 - (b k₀) ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith :
        Real.sqrt (2 * (m : ℝ) * max M 0) ≤ ‖⟪v k₀, x⟫_ℂ‖ ^ 2 - (b k₀) ^ 2) 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hle_sum := Finset.single_le_sum (f := fun k ↦ (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀)
    refine (le_max_left M 0).trans ((by field_simp [hm_pos.ne'] :
      max M 0 = (1 / (2 * (m : ℝ))) * (2 * (m : ℝ) * max M 0)).trans_le ?_)
    rw [phaseQuarticLoss_def]
    exact mul_le_mul_of_nonneg_left (hsq_term.trans hle_sum) (by positivity)

/-- Deterministic single-step Wirtinger Flow contraction in Euclidean norm. -/
theorem norm_sub_wirtingerGrad_step_sq_le
    {x x_s : EuclideanSpace ℂ (Fin n)} {α β μ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ ≤ α / β ^ 2)
    (hcorr : α * ‖x - x_s‖ ^ 2 ≤ (⟪x - x_s, phaseQuarticGrad v b x⟫_ℂ).re)
    (hlip : ‖phaseQuarticGrad v b x‖ ≤ β * ‖x - x_s‖) :
    ‖x_s - (x - μ • phaseQuarticGrad v b x)‖ ^ 2 ≤ (1 - μ * α) * ‖x_s - x‖ ^ 2 := by
  set g := phaseQuarticGrad v b x
  rw [← norm_neg, show -(x_s - (x - μ • g)) = (x - x_s) - μ • g by abel,
    @norm_sub_sq ℂ, real_smul_euclidean, inner_smul_right, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hμ.le, RCLike.re_to_complex, Complex.re_ofReal_mul, mul_pow,
    norm_sub_rev x_s x]
  have hg_sq : ‖g‖ ^ 2 ≤ β ^ 2 * ‖x - x_s‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg g) hlip 2
  have hstep : μ * β ^ 2 ≤ α := (le_div_iff₀ (sq_pos_of_pos hβ)).mp hμβ
  have _ := hα
  linarith [mul_le_mul_of_nonneg_left hcorr hμ.le, mul_le_mul_of_nonneg_left hg_sq (sq_nonneg μ),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep hμ.le) (sq_nonneg ‖x - x_s‖)]

/-- Phase-aligned single-step Wirtinger Flow contraction in `phaseDist`. -/
theorem phaseDist_wirtingerGrad_step_le
    {x x_s : EuclideanSpace ℂ (Fin n)} {φ α β μ : ℝ}
    (hφ : ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s)
    (hα : 0 < α) (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ ≤ α / β ^ 2)
    (hcorr : α * phaseDist x x_s ^ 2 ≤
      (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • x_s, phaseQuarticGrad v b x⟫_ℂ).re)
    (hlip : ‖phaseQuarticGrad v b x‖ ≤ β * phaseDist x x_s) :
    phaseDist x_s (x - μ • phaseQuarticGrad v b x) ≤
      Real.sqrt (1 - μ * α) * phaseDist x_s x := by
  set z_s := Complex.exp ((φ : ℂ) * Complex.I) • x_s
  rw [← hφ] at hcorr hlip
  have hle : phaseDist x_s (x - μ • phaseQuarticGrad v b x) ≤
      ‖z_s - (x - μ • phaseQuarticGrad v b x)‖ := by
    rw [phaseDist_comm, norm_sub_rev]
    exact phaseDist_le_norm_sub_phase (x - μ • phaseQuarticGrad v b x) x_s φ
  have hsq : phaseDist x_s (x - μ • phaseQuarticGrad v b x) ^ 2 ≤
      (1 - μ * α) * phaseDist x_s x ^ 2 :=
    (pow_le_pow_left₀ (phaseDist_nonneg _ _) hle 2).trans
      ((norm_sub_wirtingerGrad_step_sq_le v b hα hβ hμ hμβ hcorr hlip).trans_eq
        (by rw [norm_sub_rev z_s x, hφ, phaseDist_comm x x_s]))
  by_cases hd : phaseDist x_s x = 0
  · rw [hd, zero_pow two_ne_zero, mul_zero] at hsq
    rw [le_antisymm (by nlinarith [phaseDist_nonneg x_s (x - μ • phaseQuarticGrad v b x)])
      (phaseDist_nonneg _ _), hd, mul_zero]
  · have hd_pos : 0 < phaseDist x_s x ^ 2 :=
      sq_pos_of_pos (lt_of_le_of_ne (phaseDist_nonneg x_s x) (Ne.symm hd))
    have h1_nn : 0 ≤ 1 - μ * α := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hsq) hd_pos
    rw [← Real.sqrt_sq (phaseDist_nonneg x_s (x - μ • phaseQuarticGrad v b x)),
      ← Real.sqrt_sq (phaseDist_nonneg x_s x), ← Real.sqrt_mul h1_nn]
    exact Real.sqrt_le_sqrt hsq

/-- Single-measurement Wirtinger fourth-degree term `Y(w, x_s, h)`. -/
def wirtingerQuadTerm (w x_s h : EuclideanSpace ℂ (Fin n)) : ℝ :=
  2 * ((⟪w, x_s⟫_ℂ * star ⟪w, h⟫_ℂ).re) ^ 2 +
    3 * (⟪w, x_s⟫_ℂ * star ⟪w, h⟫_ℂ).re * ‖⟪w, h⟫_ℂ‖ ^ 2 + ‖⟪w, h⟫_ℂ‖ ^ 4

/-- Definitional unfolding of `Optimization.wirtingerQuadTerm`. -/
theorem wirtingerQuadTerm_def (w x_s h : EuclideanSpace ℂ (Fin n)) :
    wirtingerQuadTerm w x_s h =
      2 * ((⟪w, x_s⟫_ℂ * star ⟪w, h⟫_ℂ).re) ^ 2 +
        3 * (⟪w, x_s⟫_ℂ * star ⟪w, h⟫_ℂ).re * ‖⟪w, h⟫_ℂ‖ ^ 2 + ‖⟪w, h⟫_ℂ‖ ^ 4 := by rfl

/-- Exact algebraic decomposition `(⟪h, phaseQuarticGrad v b (x_s + h)⟫_ℂ).re = (1/m) ∑ Y_k(h)` for
noiseless phaseless measurements `b k = ‖⟪v k, x_s⟫_ℂ‖`. -/
theorem re_inner_sub_wirtingerGrad_eq (x_s h : EuclideanSpace ℂ (Fin n)) :
    (⟪h, phaseQuarticGrad v (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖) (x_s + h)⟫_ℂ).re =
      (1 / (m : ℝ)) * ∑ k : Fin m, wirtingerQuadTerm (v k) x_s h := by
  rw [phaseQuarticGrad_def, real_smul_euclidean, inner_smul_right, re_ofReal_mul_complex,
    inner_sum, Complex.re_sum]
  refine congrArg ((1 / (m : ℝ)) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [real_smul_euclidean, inner_smul_right, inner_smul_right, re_ofReal_mul_complex,
    inner_add_right, wirtingerQuadTerm_def, show ⟪h, v k⟫_ℂ = star ⟪v k, h⟫_ℂ from
      (inner_conj_symm _ _).symm, show ‖⟪v k, h⟫_ℂ‖ ^ 4 = (‖⟪v k, h⟫_ℂ‖ ^ 2) ^ 2 by ring]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-! #### Proper Complex Gaussian Fourth-Moment Engine -/

private lemma four_inner_properComplexGaussianMeasure (u₀ u₁ u₂ u₃ : EuclideanSpace ℂ (Fin n)) :
    Integrable (fun z : Fin n → ℂ ↦
      ⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₁, WithLp.toLp 2 z⟫_ℂ *
        ⟪u₂, WithLp.toLp 2 z⟫_ℂ * star ⟪u₃, WithLp.toLp 2 z⟫_ℂ)
      (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) ∧
    ∫ z : Fin n → ℂ,
      ⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₁, WithLp.toLp 2 z⟫_ℂ *
        ⟪u₂, WithLp.toLp 2 z⟫_ℂ * star ⟪u₃, WithLp.toLp 2 z⟫_ℂ
      ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 =
      ⟪u₀, u₁⟫_ℂ * ⟪u₂, u₃⟫_ℂ + ⟪u₀, u₃⟫_ℂ * ⟪u₂, u₁⟫_ℂ := by
  let U : Fin 4 → EuclideanSpace ℂ (Fin n) := ![u₀, u₁, u₂, u₃]
  let L : Matrix (Fin 4) (Fin n) ℂ := Matrix.of fun a j ↦ star ((U a) j)
  have hL_apply (a : Fin 4) (z : Fin n → ℂ) : (L *ᵥ z) a = ⟪U a, WithLp.toLp 2 z⟫_ℂ := by
    simp [L, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have hG_psd : (L * Lᴴ).PosSemidef := by
    simpa only [Matrix.mul_one] using Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
  have hG_entry (a c : Fin 4) : (L * Lᴴ) a c = ⟪U a, U c⟫_ℂ := by
    simp [L, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  have hmap := map_affine_properComplexGaussianMeasure (0 : Fin n → ℂ) Matrix.PosSemidef.one L 0
  simp only [Matrix.mulVec_zero, add_zero, Matrix.mul_one] at hmap
  have hfun : (fun z : Fin 4 → ℂ ↦ z 0 * star (z 1) * z 2 * star (z 3)) =
      fun z ↦ (∏ i : Fin 2, (z (![0, 2] i) - 0)) * ∏ j : Fin 2, star (z (![1, 3] j) - 0) := by
    ext z; simp [Fin.prod_univ_two]; ring
  have hInt : Integrable (fun z : Fin 4 → ℂ ↦ z 0 * star (z 1) * z 2 * star (z 3))
      (properComplexGaussianMeasure (0 : Fin 4 → ℂ) (L * Lᴴ)) :=
    hfun ▸ integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
      (0 : Fin 4 → ℂ) (L * Lᴴ) Finset.univ Finset.univ (![0, 2] : Fin 2 → Fin 4)
      (![1, 3] : Fin 2 → Fin 4) 0 0
  have hVal : ∫ z : Fin 4 → ℂ, z 0 * star (z 1) * z 2 * star (z 3)
      ∂properComplexGaussianMeasure (0 : Fin 4 → ℂ) (L * Lᴴ) =
      (L * Lᴴ) 0 1 * (L * Lᴴ) 2 3 + (L * Lᴴ) 0 3 * (L * Lᴴ) 2 1 := by
    have hperm := integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure_eq_permanent
      (0 : Fin 4 → ℂ) hG_psd (![0, 2] : Fin 2 → Fin 4) (![1, 3] : Fin 2 → Fin 4)
    simp only [Pi.zero_apply] at hperm
    rw [hfun, hperm, Matrix.permanent_succ_column _ 0, Fin.sum_univ_two,
      Matrix.permanent_unique, Matrix.permanent_unique, Fin.default_eq_zero]
    simp_rw [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
      Fin.one_succAbove_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  rw [← hmap] at hInt
  refine ⟨?_, ?_⟩
  · have hint' := (integrable_map_measure hInt.aestronglyMeasurable (by fun_prop)).mp hInt
    simpa only [Function.comp_def, hL_apply, U,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hint'
  · have hmom := (integral_map (by fun_prop) hInt.aestronglyMeasurable).symm.trans
      (hmap.symm ▸ hVal)
    simpa only [hL_apply, hG_entry, U,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hmom

private lemma integrable_re_four_inner (u₀ u₁ u₂ u₃ : EuclideanSpace ℂ (Fin n)) :
    Integrable (fun z : Fin n → ℂ ↦
      (⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₁, WithLp.toLp 2 z⟫_ℂ *
        ⟪u₂, WithLp.toLp 2 z⟫_ℂ * star ⟪u₃, WithLp.toLp 2 z⟫_ℂ).re)
      (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) := by
  simpa only [RCLike.re_eq_complex_re] using
    (four_inner_properComplexGaussianMeasure u₀ u₁ u₂ u₃).1.re

private lemma integral_re_four_inner (u₀ u₁ u₂ u₃ : EuclideanSpace ℂ (Fin n)) :
    ∫ z : Fin n → ℂ,
      (⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₁, WithLp.toLp 2 z⟫_ℂ *
        ⟪u₂, WithLp.toLp 2 z⟫_ℂ * star ⟪u₃, WithLp.toLp 2 z⟫_ℂ).re
      ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 =
      (⟪u₀, u₁⟫_ℂ * ⟪u₂, u₃⟫_ℂ + ⟪u₀, u₃⟫_ℂ * ⟪u₂, u₁⟫_ℂ).re := by
  simpa only [RCLike.re_eq_complex_re,
    (four_inner_properComplexGaussianMeasure u₀ u₁ u₂ u₃).2] using
    integral_re (four_inner_properComplexGaussianMeasure u₀ u₁ u₂ u₃).1

/-- Exact Gaussian fourth-moment expectation of `wirtingerQuadTerm` when `‖x_s‖ = 1` and
`(⟪x_s, h⟫_ℂ).im = 0`. -/
theorem integral_wirtingerQuadTerm_properComplexGaussianMeasure
    {x_s h : EuclideanSpace ℂ (Fin n)} (hxs : ‖x_s‖ = 1) (him : (⟪x_s, h⟫_ℂ).im = 0) :
    ∫ z : Fin n → ℂ, wirtingerQuadTerm (WithLp.toLp 2 z) x_s h
      ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 =
      3 * ((⟪x_s, h⟫_ℂ).re) ^ 2 + ‖h‖ ^ 2 + 6 * (⟪x_s, h⟫_ℂ).re * ‖h‖ ^ 2 + 2 * ‖h‖ ^ 4 := by
  let f₁ := fun z : Fin n → ℂ ↦ (⟪h, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
    ⟪h, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ).re
  let f₂ := fun z : Fin n → ℂ ↦ (⟪h, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
    ⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪h, WithLp.toLp 2 z⟫_ℂ).re
  let f₃ := fun z : Fin n → ℂ ↦ (⟪h, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
    ⟪h, WithLp.toLp 2 z⟫_ℂ * star ⟪h, WithLp.toLp 2 z⟫_ℂ).re
  let f₄ := fun z : Fin n → ℂ ↦ (⟪h, WithLp.toLp 2 z⟫_ℂ * star ⟪h, WithLp.toLp 2 z⟫_ℂ *
    ⟪h, WithLp.toLp 2 z⟫_ℂ * star ⟪h, WithLp.toLp 2 z⟫_ℂ).re
  have hpt (z : Fin n → ℂ) : wirtingerQuadTerm (WithLp.toLp 2 z) x_s h =
      f₁ z + (f₂ z + (3 * f₃ z + f₄ z)) := by
    dsimp only [f₁, f₂, f₃, f₄]
    rw [wirtingerQuadTerm_def, show ⟪WithLp.toLp 2 z, x_s⟫_ℂ = star ⟪x_s, WithLp.toLp 2 z⟫_ℂ from
      (inner_conj_symm _ _).symm, show ⟪WithLp.toLp 2 z, h⟫_ℂ = star ⟪h, WithLp.toLp 2 z⟫_ℂ from
      (inner_conj_symm _ _).symm, star_star, norm_star,
      show ‖⟪h, WithLp.toLp 2 z⟫_ℂ‖ ^ 4 = (‖⟪h, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2 by ring]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hi₁ : Integrable f₁ _ := integrable_re_four_inner h x_s h x_s
  have hi₂ : Integrable f₂ _ := integrable_re_four_inner h x_s x_s h
  have hi₃ : Integrable f₃ _ := integrable_re_four_inner h x_s h h
  have hi₄ : Integrable f₄ _ := integrable_re_four_inner h h h h
  have hi₃₄ : Integrable (fun z ↦ 3 * f₃ z + f₄ z) _ := (hi₃.const_mul 3).add hi₄
  have hi₂₃₄ : Integrable (fun z ↦ f₂ z + (3 * f₃ z + f₄ z)) _ := hi₂.add hi₃₄
  simp_rw [hpt]
  rw [integral_add hi₁ hi₂₃₄, integral_add hi₂ hi₃₄, integral_add (hi₃.const_mul 3) hi₄,
    integral_const_mul]
  dsimp only [f₁, f₂, f₃, f₄]
  rw [integral_re_four_inner, integral_re_four_inner, integral_re_four_inner,
    integral_re_four_inner]
  have hxsh : ⟪x_s, h⟫_ℂ = ((⟪x_s, h⟫_ℂ).re : ℂ) := Complex.ext rfl (by simp [him])
  have hhxs : ⟪h, x_s⟫_ℂ = ((⟪x_s, h⟫_ℂ).re : ℂ) := by
    rw [← inner_conj_symm]; conv_lhs => arg 2; rw [hxsh]
    rw [Complex.conj_ofReal]
  have hxs_sq : ⟪x_s, x_s⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hxs]; simp
  have hh_sq : ⟪h, h⟫_ℂ = ((‖h‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hxsh, hhxs, hxs_sq, hh_sq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im]; ring

/-- Coercive lower bound `𝔼[Y(w, x_s, h)] ≥ ‖h‖² / 2` whenever `‖x_s‖ = 1`, `(⟪x_s, h⟫_ℂ).im = 0`,
and `‖h‖ ≤ 1 / 8`. -/
theorem half_norm_sq_le_integral_wirtingerQuadTerm
    {x_s h : EuclideanSpace ℂ (Fin n)} (hxs : ‖x_s‖ = 1) (him : (⟪x_s, h⟫_ℂ).im = 0)
    (hh : ‖h‖ ≤ 1 / 8) :
    ‖h‖ ^ 2 / 2 ≤
      ∫ z : Fin n → ℂ, wirtingerQuadTerm (WithLp.toLp 2 z) x_s h
        ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 := by
  rw [integral_wirtingerQuadTerm_properComplexGaussianMeasure hxs him]
  have hh_sq : ‖h‖ ^ 2 ≤ 1 / 64 := by
    have := pow_le_pow_left₀ (norm_nonneg h) hh 2; norm_num at this; exact this
  nlinarith [sq_nonneg ((⟪x_s, h⟫_ℂ).re + ‖h‖ ^ 2), sq_nonneg ‖h‖]

/-! #### Population Phase Retrieval Objective and Critical Points -/

private lemma integral_sum_pi_const {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ}
    {g : α → E} (hg : Integrable g μ) :
    ∫ v : Fin m → α, (∑ k : Fin m, g (v k)) ∂Measure.pi (fun _ : Fin m ↦ μ) =
      (m : ℝ) • ∫ z, g z ∂μ := by
  have hk (k : Fin m) : MeasurePreserving (fun v : Fin m → α ↦ v k)
      (Measure.pi fun _ : Fin m ↦ μ) μ := measurePreserving_eval _ k
  have hint (k : Fin m) : Integrable (fun v : Fin m → α ↦ g (v k))
      (Measure.pi fun _ : Fin m ↦ μ) := (hk k).integrable_comp_of_integrable hg
  have hcomp (k : Fin m) : ∫ v : Fin m → α, g (v k) ∂Measure.pi (fun _ : Fin m ↦ μ) =
      ∫ z, g z ∂μ := by
    have hmap := (hk k).map_eq
    have h1 := integral_map (hk k).measurable.aemeasurable (hmap ▸ hg.aestronglyMeasurable)
    rw [hmap] at h1; exact h1.symm
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  simp_rw [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]

/-- Closed-form Gaussian population objective
`F(x) = ‖x‖⁴ - ‖x‖² ‖x_s‖² - ‖⟪x_s, x⟫_ℂ‖² + ‖x_s‖⁴`. -/
def populationPhaseLoss (x_s x : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ‖x‖ ^ 4 - ‖x‖ ^ 2 * ‖x_s‖ ^ 2 - ‖⟪x_s, x⟫_ℂ‖ ^ 2 + ‖x_s‖ ^ 4

/-- Definitional unfolding of `Optimization.populationPhaseLoss`. -/
theorem populationPhaseLoss_def (x_s x : EuclideanSpace ℂ (Fin n)) :
    populationPhaseLoss x_s x =
      ‖x‖ ^ 4 - ‖x‖ ^ 2 * ‖x_s‖ ^ 2 - ‖⟪x_s, x⟫_ℂ‖ ^ 2 + ‖x_s‖ ^ 4 := by rfl

/-- Exact real Riesz gradient `2 • ((2 ‖x‖² - ‖x_s‖²) • x - ⟪x_s, x⟫_ℂ • x_s)` of
`populationPhaseLoss x_s`. -/
def populationPhaseGrad (x_s x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  (2 : ℝ) • ((2 * ‖x‖ ^ 2 - ‖x_s‖ ^ 2) • x - ⟪x_s, x⟫_ℂ • x_s)

/-- Definitional unfolding of `Optimization.populationPhaseGrad`. -/
theorem populationPhaseGrad_def (x_s x : EuclideanSpace ℂ (Fin n)) :
    populationPhaseGrad x_s x =
      (2 : ℝ) • ((2 * ‖x‖ ^ 2 - ‖x_s‖ ^ 2) • x - ⟪x_s, x⟫_ℂ • x_s) := by rfl

/-- Exact Gaussian expectation of `phaseQuarticLoss` for `1 ≤ m` under independent standard proper
complex Gaussian measurements. -/
theorem integral_phaseQuarticLoss_pi_properComplexGaussianMeasure (hm : 1 ≤ m)
    (x_s x : EuclideanSpace ℂ (Fin n)) :
    ∫ w : Fin m → Fin n → ℂ,
      phaseQuarticLoss (fun k ↦ WithLp.toLp 2 (w k))
        (fun k ↦ ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖) x
      ∂Measure.pi (fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1) =
      populationPhaseLoss x_s x := by
  let g : (Fin n → ℂ) → ℝ := fun z ↦
    (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2 - ‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ ^ 2) ^ 2
  let f₁ := fun z : Fin n → ℂ ↦ (⟪x, WithLp.toLp 2 z⟫_ℂ * star ⟪x, WithLp.toLp 2 z⟫_ℂ *
    ⟪x, WithLp.toLp 2 z⟫_ℂ * star ⟪x, WithLp.toLp 2 z⟫_ℂ).re
  let f₂ := fun z : Fin n → ℂ ↦ (⟪x, WithLp.toLp 2 z⟫_ℂ * star ⟪x, WithLp.toLp 2 z⟫_ℂ *
    ⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ).re
  let f₃ := fun z : Fin n → ℂ ↦ (⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
    ⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ).re
  have hg_eq (z : Fin n → ℂ) : g z = f₁ z + (f₃ z - 2 * f₂ z) := by
    dsimp only [g, f₁, f₂, f₃]
    rw [norm_inner_symm (WithLp.toLp 2 z) x, norm_inner_symm (WithLp.toLp 2 z) x_s]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hi₁ : Integrable f₁ _ := integrable_re_four_inner x x x x
  have hi₂ : Integrable f₂ _ := integrable_re_four_inner x x x_s x_s
  have hi₃ : Integrable f₃ _ := integrable_re_four_inner x_s x_s x_s x_s
  have hi₃₂ : Integrable (fun z ↦ f₃ z - 2 * f₂ z) _ := hi₃.sub (hi₂.const_mul 2)
  have hg_int : Integrable g (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) := by
    rw [funext hg_eq]; exact hi₁.add hi₃₂
  have hg_mean : ∫ z, g z ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 =
      2 * populationPhaseLoss x_s x := by
    simp_rw [hg_eq]
    rw [integral_add hi₁ hi₃₂, integral_sub hi₃ (hi₂.const_mul 2), integral_const_mul]
    dsimp only [f₁, f₂, f₃]
    rw [integral_re_four_inner, integral_re_four_inner, integral_re_four_inner]
    have hxx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
    have hss : ⟪x_s, x_s⟫_ℂ = ((‖x_s‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
    have hxsx : ⟪x, x_s⟫_ℂ * ⟪x_s, x⟫_ℂ = ((‖⟪x_s, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      have hsym : ⟪x, x_s⟫_ℂ = starRingEnd ℂ ⟪x_s, x⟫_ℂ := (inner_conj_symm x x_s).symm
      rw [hsym, Complex.conj_mul', Complex.ofReal_pow]
    rw [hxx, hss, hxsx, populationPhaseLoss_def]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  change ∫ w : Fin m → Fin n → ℂ, (1 / (2 * (m : ℝ))) * ∑ k : Fin m, g (w k) ∂_ = _
  rw [integral_const_mul,
    integral_sum_pi_const (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) hg_int,
    hg_mean, smul_eq_mul]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  field_simp [hmR]

private lemma norm_sq_eq_sum_single (y : EuclideanSpace ℂ (Fin n)) :
    ‖y‖ ^ 2 = ∑ i : Fin n, ‖⟪EuclideanSpace.single i 1, y⟫_ℂ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by rw [single_inner_apply]

private lemma analyticAt_populationPhaseLoss (x_s x : EuclideanSpace ℂ (Fin n)) :
    AnalyticAt ℝ (populationPhaseLoss x_s) x := by
  have hnorm : AnalyticAt ℝ (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y‖ ^ 2) x := by
    simp_rw [norm_sq_eq_sum_single]
    exact analyticAt_finset_sum Finset.univ fun i _ ↦ analyticAt_norm_inner_sq _ x
  rw [show populationPhaseLoss x_s = fun y ↦
      (‖y‖ ^ 2) ^ 2 - ‖y‖ ^ 2 * ‖x_s‖ ^ 2 - ‖⟪x_s, y⟫_ℂ‖ ^ 2 + ‖x_s‖ ^ 4 by
    funext y; rw [populationPhaseLoss_def]; ring]
  exact (((hnorm.pow 2).sub (hnorm.mul analyticAt_const)).sub
    (analyticAt_norm_inner_sq x_s x)).add analyticAt_const

private lemma hasFDerivAt_euclidean_norm_sq (x : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerRealCLM x) x := by
  simp_rw [norm_sq_eq_sum_single]
  refine (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ ↦ hasFDerivAt_norm_inner_sq (EuclideanSpace.single i 1) x)).congr_fderiv ?_
  ext h
  simp only [sum_apply, normInnerSqDeriv_apply, smul_apply, innerRealCLM,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, smul_eq_mul, ← Finset.mul_sum,
    single_inner_apply]
  congr 1
  simp only [PiLp.inner_apply, Complex.re_sum, RCLike.inner_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact real directional derivative of `populationPhaseLoss x_s` in terms of
`populationPhaseGrad x_s`. -/
theorem fderiv_populationPhaseLoss_apply (x_s x h : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (populationPhaseLoss x_s) x h = (⟪populationPhaseGrad x_s x, h⟫_ℂ).re := by
  have htot := ((((hasFDerivAt_euclidean_norm_sq x).pow 2).fun_sub
    ((hasFDerivAt_euclidean_norm_sq x).mul_const (‖x_s‖ ^ 2))).fun_sub
    (hasFDerivAt_norm_inner_sq x_s x)).add_const (‖x_s‖ ^ 4)
  have heq : populationPhaseLoss x_s = fun y ↦
      (‖y‖ ^ 2) ^ 2 - ‖y‖ ^ 2 * ‖x_s‖ ^ 2 - ‖⟪x_s, y⟫_ℂ‖ ^ 2 + ‖x_s‖ ^ 4 := by
    funext y; rw [populationPhaseLoss_def]; ring
  rw [heq, htot.fderiv]
  simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, sub_apply,
    smul_apply, normInnerSqDeriv_apply, innerRealCLM, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
    smul_eq_mul, populationPhaseGrad_def, real_smul_euclidean, inner_smul_left, inner_sub_left,
    Complex.conj_ofReal, re_ofReal_mul_complex, Complex.sub_re, Complex.star_def]
  ring

/-- Closed-form second directional derivative of `populationPhaseLoss x_s`. -/
theorem secondDeriv_populationPhaseLoss (x_s x h : EuclideanSpace ℂ (Fin n)) :
    secondDeriv (populationPhaseLoss x_s) x h =
      2 * ((2 * ‖x‖ ^ 2 - ‖x_s‖ ^ 2) * ‖h‖ ^ 2 + 4 * ((⟪x, h⟫_ℂ).re) ^ 2 - ‖⟪x_s, h⟫_ℂ‖ ^ 2) := by
  rw [secondDeriv_eq_fderiv_directional (analyticAt_populationPhaseLoss x_s)]
  let L₁ : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ := innerRealCLM h
  let L₂ : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
    (⟪x_s, h⟫_ℂ).re • innerRealCLM x_s + (⟪x_s, h⟫_ℂ).im • innerImagCLM x_s
  have hL₁_eq (y : EuclideanSpace ℂ (Fin n)) : L₁ y = (⟪y, h⟫_ℂ).re := by
    simp only [L₁, innerRealCLM, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]
    rw [← inner_conj_symm y h, Complex.conj_re]
  have hL₂_eq (y : EuclideanSpace ℂ (Fin n)) : L₂ y = (star ⟪x_s, y⟫_ℂ * ⟪x_s, h⟫_ℂ).re := by
    simp only [L₂, innerRealCLM, innerImagCLM, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, smul_eq_mul,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hdir_eq : (fun y ↦ fderiv ℝ (populationPhaseLoss x_s) y h) =
      fun y ↦ 2 * ((2 * ‖y‖ ^ 2 - ‖x_s‖ ^ 2) * L₁ y - L₂ y) := by
    funext y
    rw [fderiv_populationPhaseLoss_apply, populationPhaseGrad_def, real_smul_euclidean,
      inner_smul_left, inner_sub_left, real_smul_euclidean, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal, re_ofReal_mul_complex, Complex.sub_re,
      re_ofReal_mul_complex, hL₁_eq, hL₂_eq, ← Complex.star_def]
  rw [hdir_eq]
  have hd_all := (((((hasFDerivAt_euclidean_norm_sq x).const_mul 2).sub_const
    (‖x_s‖ ^ 2)).fun_mul L₁.hasFDerivAt).fun_sub L₂.hasFDerivAt).const_mul 2
  rw [hd_all.fderiv]
  simp only [smul_apply, sub_apply, add_apply, hL₁_eq, hL₂_eq, innerRealCLM,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, smul_eq_mul]
  have hhh : (⟪h, h⟫_ℂ).re = ‖h‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  have hxsh : (star ⟪x_s, h⟫_ℂ * ⟪x_s, h⟫_ℂ).re = ‖⟪x_s, h⟫_ℂ‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']; simp [sq]
  rw [hhh, hxsh]; ring

/-- Global-minimizer phase circle `E₁ = {exp(i θ) • x_s | θ ∈ ℝ}` of `populationPhaseLoss x_s`. -/
def populationCritE1 (x_s : EuclideanSpace ℂ (Fin n)) : Set (EuclideanSpace ℂ (Fin n)) :=
  {x | ∃ θ : ℝ, x = Complex.exp ((θ : ℂ) * Complex.I) • x_s}

/-- Definitional unfolding of `Optimization.populationCritE1`. -/
theorem populationCritE1_def (x_s : EuclideanSpace ℂ (Fin n)) :
    populationCritE1 x_s = {x | ∃ θ : ℝ, x = Complex.exp ((θ : ℂ) * Complex.I) • x_s} := by rfl

/-- Origin critical singleton `E₂ = {0}` of `populationPhaseLoss x_s`. -/
def populationCritE2 (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) := {(0 : EuclideanSpace ℂ (Fin n))}

/-- Definitional unfolding of `Optimization.populationCritE2`. -/
theorem populationCritE2_def (n : ℕ) :
    populationCritE2 n = {(0 : EuclideanSpace ℂ (Fin n))} := by rfl

/-- Orthogonal sphere of strict saddle points `E₃` of `populationPhaseLoss x_s`. -/
def populationCritE3 (x_s : EuclideanSpace ℂ (Fin n)) : Set (EuclideanSpace ℂ (Fin n)) :=
  {x | ⟪x_s, x⟫_ℂ = 0 ∧ ‖x‖ = ‖x_s‖ / Real.sqrt 2}

/-- Definitional unfolding of `Optimization.populationCritE3`. -/
theorem populationCritE3_def (x_s : EuclideanSpace ℂ (Fin n)) :
    populationCritE3 x_s = {x | ⟪x_s, x⟫_ℂ = 0 ∧ ‖x‖ = ‖x_s‖ / Real.sqrt 2} := by rfl

private lemma fderiv_populationPhaseLoss_eq_zero_iff_grad (x_s x : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (populationPhaseLoss x_s) x = 0 ↔ populationPhaseGrad x_s x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hg ↦ ?_⟩
  · have hself : fderiv ℝ (populationPhaseLoss x_s) x (populationPhaseGrad x_s x) = 0 := by
      rw [h0]; simp
    rw [fderiv_populationPhaseLoss_apply, inner_self_eq_norm_sq_to_K] at hself
    have hre : (((‖populationPhaseGrad x_s x‖ : ℂ) ^ 2)).re = ‖populationPhaseGrad x_s x‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [RCLike.ofReal_eq_complex_ofReal, hre] at hself
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (populationPhaseGrad x_s x)])
  · ext h; rw [fderiv_populationPhaseLoss_apply, hg, inner_zero_left, Complex.zero_re, zero_apply]

/-- Complete classification of first-order critical points of `populationPhaseLoss x_s` (`x_s ≠ 0`)
into `E₁ ∪ E₂ ∪ E₃`. -/
theorem fderiv_populationPhaseLoss_eq_zero_iff {x_s : EuclideanSpace ℂ (Fin n)}
    (hxs : x_s ≠ 0) (x : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (populationPhaseLoss x_s) x = 0 ↔
      x ∈ populationCritE1 x_s ∪ populationCritE2 n ∪ populationCritE3 x_s := by
  rw [fderiv_populationPhaseLoss_eq_zero_iff_grad, populationPhaseGrad_def]
  constructor
  · intro hgrad
    have hbal : (2 * ‖x‖ ^ 2 - ‖x_s‖ ^ 2) • x = ⟪x_s, x⟫_ℂ • x_s :=
      sub_eq_zero.mp ((smul_eq_zero.mp hgrad).resolve_left two_ne_zero)
    by_cases hc : ⟪x_s, x⟫_ℂ = 0
    · rw [hc, zero_smul, smul_eq_zero] at hbal
      rcases hbal with hr | hx0
      · right; refine ⟨hc, (sq_eq_sq₀ (norm_nonneg x)
          (div_nonneg (norm_nonneg x_s) (Real.sqrt_nonneg 2))).mp ?_⟩
        rw [div_pow, Real.sq_sqrt zero_le_two]; linarith
      · left; right; exact hx0
    · left; left
      set r : ℝ := 2 * ‖x‖ ^ 2 - ‖x_s‖ ^ 2; set c : ℂ := ⟪x_s, x⟫_ℂ
      have hxs_pos : 0 < ‖x_s‖ := norm_pos_iff.mpr hxs
      have hinner_eq := congrArg (fun u ↦ ⟪x_s, u⟫_ℂ) hbal
      rw [real_smul_euclidean, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
        at hinner_eq
      have hr_eq : (r : ℂ) = ((‖x_s‖ ^ 2 : ℝ) : ℂ) :=
        mul_right_cancel₀ hc (by simpa [c, mul_comm] using hinner_eq)
      have hr_real : r = ‖x_s‖ ^ 2 := Complex.ofReal_injective hr_eq
      have hx_norm : ‖x‖ = ‖x_s‖ :=
        (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg x_s)).mp (by dsimp [r] at hr_real; linarith)
      have hr_ne : (r : ℂ) ≠ 0 := by
        rw [hr_eq]; exact Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hxs_pos).ne'
      have hx_col : x = (c / (r : ℂ)) • x_s := by
        rw [real_smul_euclidean] at hbal
        calc x = (r : ℂ)⁻¹ • ((r : ℂ) • x) := by rw [smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
          _ = (c / (r : ℂ)) • x_s := by rw [hbal, smul_smul, div_eq_inv_mul]
      have hu_norm : ‖c / (r : ℂ)‖ = 1 := by
        have hn := congrArg norm hx_col; rw [hx_norm, norm_smul] at hn
        exact mul_right_cancel₀ hxs_pos.ne' (by linarith)
      have hu_exp := (Complex.norm_mul_exp_arg_mul_I (c / (r : ℂ))).symm
      rw [hu_norm, Complex.ofReal_one, one_mul] at hu_exp
      exact ⟨(c / (r : ℂ)).arg, hx_col.trans (congrArg (· • x_s) hu_exp)⟩
  · rintro ((⟨θ, rfl⟩ | rfl) | ⟨horth, hnorm⟩)
    · have hn : ‖Complex.exp ((θ : ℂ) * Complex.I) • x_s‖ = ‖x_s‖ := by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [hn, show 2 * ‖x_s‖ ^ 2 - ‖x_s‖ ^ 2 = ‖x_s‖ ^ 2 by ring,
        real_smul_euclidean (‖x_s‖ ^ 2), inner_smul_right, inner_self_eq_norm_sq_to_K, smul_smul]
      simp [Complex.ofReal_pow, mul_comm]
    · simp
    · rw [show 2 * ‖x‖ ^ 2 - ‖x_s‖ ^ 2 = 0 by rw [hnorm, div_pow, Real.sq_sqrt zero_le_two]; ring,
        zero_smul, horth, zero_smul, sub_zero, smul_zero]

/-- Strict negative definiteness of the Hessian of `populationPhaseLoss x_s` at `0 ∈ E₂`
when `x_s ≠ 0` (`h ≠ 0`). -/
theorem secondDeriv_populationPhaseLoss_zero_neg {x_s h : EuclideanSpace ℂ (Fin n)}
    (hxs : x_s ≠ 0) (hh : h ≠ 0) : secondDeriv (populationPhaseLoss x_s) 0 h < 0 := by
  rw [secondDeriv_populationPhaseLoss]
  simp only [norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub, inner_zero_left, Complex.zero_re]
  have hpos : 0 < ‖x_s‖ ^ 2 * ‖h‖ ^ 2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hxs)) (sq_pos_of_pos (norm_pos_iff.mpr hh))
  nlinarith [sq_nonneg ‖⟪x_s, h⟫_ℂ‖]

/-- Exact negative curvature `-2 ‖x_s‖⁴ < 0` along `h = x_s` on the saddle sphere `E₃`. -/
theorem secondDeriv_populationPhaseLoss_mem_E3_self {x_s x : EuclideanSpace ℂ (Fin n)}
    (hx : x ∈ populationCritE3 x_s) :
    secondDeriv (populationPhaseLoss x_s) x x_s = -2 * ‖x_s‖ ^ 4 := by
  obtain ⟨horth, hnorm⟩ := hx
  have hself : ‖⟪x_s, x_s⟫_ℂ‖ = ‖x_s‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [secondDeriv_populationPhaseLoss,
    show 2 * ‖x‖ ^ 2 - ‖x_s‖ ^ 2 = 0 by rw [hnorm, div_pow, Real.sq_sqrt zero_le_two]; ring,
    show (⟪x, x_s⟫_ℂ).re = 0 by rw [← inner_conj_symm, horth, map_zero, Complex.zero_re],
    hself]; ring

/-- Second-order critical points of `populationPhaseLoss x_s` are precisely the true phase-aligned
signals `populationCritE1 x_s = {exp(i θ) • x_s | θ ∈ ℝ}`. -/
theorem isSecondOrderCritical_populationPhaseLoss_iff (x_s x : EuclideanSpace ℂ (Fin n)) :
    (fderiv ℝ (populationPhaseLoss x_s) x = 0 ∧
      ∀ h : EuclideanSpace ℂ (Fin n), 0 ≤ secondDeriv (populationPhaseLoss x_s) x h) ↔
      x ∈ populationCritE1 x_s := by
  by_cases hxs : x_s = 0
  · subst hxs
    refine ⟨fun ⟨hgrad, _⟩ ↦ ?_, fun ⟨θ, hθ⟩ ↦ ?_⟩
    · rw [fderiv_populationPhaseLoss_eq_zero_iff_grad, populationPhaseGrad_def] at hgrad
      simp only [norm_zero, zero_pow two_ne_zero, sub_zero, inner_zero_left, zero_smul,
        smul_eq_zero] at hgrad
      have hx0 : x = 0 := by
        rcases hgrad with h2 | (hnorm | hx0)
        · norm_num at h2
        · exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
        · exact hx0
      exact ⟨0, by simp [hx0]⟩
    · subst hθ; simp [secondDeriv_populationPhaseLoss, fderiv_populationPhaseLoss_eq_zero_iff_grad,
        populationPhaseGrad_def]
  · refine ⟨fun ⟨hgrad, hcurv⟩ ↦ ?_, fun ⟨θ, hθ⟩ ↦ ?_⟩
    · rcases (fderiv_populationPhaseLoss_eq_zero_iff hxs x).mp hgrad with (hE1 | hE2) | hE3
      · exact hE1
      · rw [populationCritE2_def, Set.mem_singleton_iff] at hE2; subst hE2
        exact absurd (hcurv x_s) (not_le_of_gt (secondDeriv_populationPhaseLoss_zero_neg hxs hxs))
      · have hneg : secondDeriv (populationPhaseLoss x_s) x x_s < 0 := by
          rw [secondDeriv_populationPhaseLoss_mem_E3_self hE3]
          linarith [pow_pos (norm_pos_iff.mpr hxs) 4]
        exact absurd (hcurv x_s) (not_le_of_gt hneg)
    · subst hθ
      refine ⟨(fderiv_populationPhaseLoss_eq_zero_iff hxs _).mpr (Or.inl (Or.inl ⟨θ, rfl⟩)),
        fun h ↦ ?_⟩
      rw [secondDeriv_populationPhaseLoss, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
        show 2 * ‖x_s‖ ^ 2 - ‖x_s‖ ^ 2 = ‖x_s‖ ^ 2 by ring]
      have hcs : ‖⟪x_s, h⟫_ℂ‖ ^ 2 ≤ ‖x_s‖ ^ 2 * ‖h‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          (norm_inner_le_norm (𝕜 := ℂ) x_s h) 2
      nlinarith [sq_nonneg ((⟪Complex.exp ((θ : ℂ) * Complex.I) • x_s, h⟫_ℂ).re)]

/-- Unconditional zero-signal critical-point characterization: when `1 ≤ m` and the measurement
vectors span `ℂ^n`, `x = 0` is the unique first-order critical point of `phaseQuarticLoss v 0`. -/
theorem phaseQuarticLoss_critical_of_zero_signal {m n : ℕ} (hm : 1 ≤ m)
    {v : Fin m → EuclideanSpace ℂ (Fin n)} (hspan : Submodule.span ℂ (Set.range v) = ⊤)
    (x : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (phaseQuarticLoss v 0) x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ ?_⟩
  · have hx_dir : fderiv ℝ (phaseQuarticLoss v 0) x x = 0 := by rw [h0]; simp
    rw [fderiv_phaseQuarticLoss_apply, phaseQuarticGrad_def,
      show ((1 / (m : ℝ)) • ∑ k : Fin m,
        (‖⟪v k, x⟫_ℂ‖ ^ 2 - (0 : Fin m → ℝ) k ^ 2) • (⟪v k, x⟫_ℂ • v k)) =
        (((1 / (m : ℝ)) : ℂ) • ∑ k : Fin m,
        (‖⟪v k, x⟫_ℂ‖ ^ 2 - (0 : Fin m → ℝ) k ^ 2) • (⟪v k, x⟫_ℂ • v k)) by
          ext i; simp [Complex.real_smul],
      inner_smul_left, map_div₀, map_one, Complex.conj_ofReal,
      show (1 / ((m : ℝ) : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, sum_inner, Complex.re_sum]
      at hx_dir
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsum_zero : ∑ k : Fin m, ‖⟪v k, x⟫_ℂ‖ ^ 4 = 0 := by
      have hterm (k : Fin m) :
          (⟪(‖⟪v k, x⟫_ℂ‖ ^ 2 - (0 : Fin m → ℝ) k ^ 2) • (⟪v k, x⟫_ℂ • v k), x⟫_ℂ).re =
            ‖⟪v k, x⟫_ℂ‖ ^ 4 := by
        simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero, show ∀ (r : ℝ) (w : EuclideanSpace ℂ (Fin n)), r • w = (r : ℂ) • w from
            fun r w ↦ by ext i; simp [Complex.real_smul],
          inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
        rw [Complex.conj_mul']; simp [sq]; ring
      simp_rw [hterm] at hx_dir
      have h1 : 1 / (m : ℝ) * ∑ k : Fin m, ‖⟪v k, x⟫_ℂ‖ ^ 4 = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    have horth_vk (k : Fin m) : ⟪v k, x⟫_ℂ = 0 := by
      have h4 : ‖⟪v k, x⟫_ℂ‖ ^ 4 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4).mp
          hsum_zero k (Finset.mem_univ k)
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero h4)
    have horth_all : ∀ w ∈ Submodule.span ℂ (Set.range v), ⟪w, x⟫_ℂ = 0 := fun w hw ↦
      Submodule.span_induction
        (by rintro _ ⟨k, rfl⟩; exact horth_vk k)
        (by simp) (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
    exact inner_self_eq_zero.mp (horth_all x (hspan ▸ Submodule.mem_top))
  · subst hx; ext h
    rw [fderiv_phaseQuarticLoss_apply, phaseQuarticGrad_def]
    simp

end QuarticLandscape

end Optimization
