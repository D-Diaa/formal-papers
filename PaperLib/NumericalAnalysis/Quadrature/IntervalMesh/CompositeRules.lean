module

public import PaperLib.NumericalAnalysis.Quadrature.IntervalMesh.Partition
public import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.Quadrature.Simpson
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.Approximation.Hermite
public import PaperLib.Analysis.Convex.IntegralInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Composite Midpoint, Trapezoidal, Simpson, and Gauss–Legendre Quadrature on 1D Partitions

This module develops composite numerical quadrature rules on arbitrary (and uniform) 1D interval
partitions `Partition1D a b` from
`PaperLib.NumericalAnalysis.Quadrature.IntervalMesh.Partition`:

* **Composite rules** (`compositeMidpoint`, `compositeTrapezoid`, `compositeSimpson`,
  `compositeUnitRule`, and `compositeGaussLegendre`) for functions valued in an arbitrary real
  module `E`, with linearity, monotonicity, exactness on constants, and uniform-mesh bridges to
  `PaperLib.Quadrature.compositeMidpointSum` and `intervalIntegral.compositeTrapezoidal`.
* **Exact polynomial degree of precision**: degree `≤ 1` for `compositeMidpoint` and
  `compositeTrapezoid`, degree `≤ 3` for `compositeSimpson`, and degree `≤ 2 * M + 1` for
  `compositeGaussLegendre M`.
* **Composite Peano-kernel integral error identities** for midpoint
  (`PaperLib.Quadrature.midpointPeanoKernel`), trapezoid (`trapezoidPeanoKernel`), and Simpson
  (`simpsonPeanoKernel`, with `simpsonPeanoKernel ≤ 0` and total integral `-(v - u)^5 / 2880`).
* **Sharp composite error inequalities**:
  * `midpoint_error_le`: `|(∫ x in a..b, f x) - compositeMidpoint P f| ≤ ((b - a) / 24) * h² * M₂`
  * `trapezoid_error_le`: `|(∫ x in a..b, f x) - compositeTrapezoid P f| ≤ ((b - a) / 12) * h² * M₂`
  * `simpson_error_le`: `|(∫ x in a..b, f x) - compositeSimpson P f| ≤ ((b - a) / 2880) * h⁴ * M₄`
    and its half-step node-spacing form `simpson_error_le_halfStep` with constant `1 / 180`
  * `compositeMidpoint_le_integral_le_compositeTrapezoid_of_convexOn`: Hermite–Hadamard bracketing
    for convex integrands on arbitrary partitions
  * `gaussLegendre_error_le_sum_nodal` and `gaussLegendre_error_le`: `2(M + 1)`-th order composite
    Gauss–Legendre error bounds via Hermite interpolation
    (`Lagrange.exists_hermite_interp_error_eq_Icc`)
* **Sharpness witnesses** on `x^2`, `x^3`, and `x^4` demonstrating exact equality in the error
  constants and strictness of the polynomial degrees of precision.
-/

open MeasureTheory Set Polynomial
open scoped BigOperators Interval

namespace NumericalAnalysis.IntervalMesh

noncomputable section

public section

/-! ### Section 1: Composite Midpoint, Trapezoidal, and Simpson Rules -/

/-- The composite midpoint quadrature rule of `f : ℝ → E` on a 1D interval partition `P`. -/
def compositeMidpoint {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (f : ℝ → E) : E :=
  ∑ i : Fin P.n, P.stepLen i • f (P.midpoint i)

/-- The composite trapezoidal quadrature rule of `f : ℝ → E` on a 1D interval partition `P`. -/
def compositeTrapezoid {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (f : ℝ → E) : E :=
  ∑ i : Fin P.n, (P.stepLen i / 2) • (f (P.left i) + f (P.right i))

/-- The composite Simpson quadrature rule of `f : ℝ → E` on a 1D interval partition `P`. -/
def compositeSimpson {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (f : ℝ → E) : E :=
  ∑ i : Fin P.n,
    (P.stepLen i / 6) • (f (P.left i) + (4 : ℝ) • f (P.midpoint i) + f (P.right i))

theorem compositeMidpoint_def {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (f : ℝ → E) :
    compositeMidpoint P f = ∑ i : Fin P.n, P.stepLen i • f (P.midpoint i) := by rfl

theorem compositeTrapezoid_def {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (f : ℝ → E) :
    compositeTrapezoid P f =
      ∑ i : Fin P.n, (P.stepLen i / 2) • (f (P.left i) + f (P.right i)) := by rfl

theorem compositeSimpson_def {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (f : ℝ → E) :
    compositeSimpson P f =
      ∑ i : Fin P.n,
        (P.stepLen i / 6) • (f (P.left i) + (4 : ℝ) • f (P.midpoint i) + f (P.right i)) := by
  rfl

theorem compositeMidpoint_eq_riemannSum {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (f : ℝ → E) :
    compositeMidpoint P f = P.midpointTagged.riemannSum f := by
  rw [compositeMidpoint_def, TaggedPartition1D.riemannSum_def]
  rfl

theorem compositeMidpoint_real {a b : ℝ} (P : Partition1D a b) (f : ℝ → ℝ) :
    compositeMidpoint P f = ∑ i : Fin P.n, P.stepLen i * f (P.midpoint i) := by
  simp [compositeMidpoint_def]

theorem compositeTrapezoid_eq_sum_trapezoidalRule {a b : ℝ} (P : Partition1D a b) (f : ℝ → ℝ) :
    compositeTrapezoid P f =
      ∑ i : Fin P.n, intervalIntegral.trapezoidalRule f (P.left i) (P.right i) := by
  simp only [compositeTrapezoid_def, intervalIntegral.trapezoidalRule_def, Partition1D.stepLen_def,
    smul_eq_mul]

theorem compositeSimpson_eq_sum_simpsonAvg {a b : ℝ} (P : Partition1D a b) (f : ℝ → ℝ) :
    compositeSimpson P f =
      ∑ i : Fin P.n, P.stepLen i * Quadrature.simpsonAvg f (P.left i) (P.right i) := by
  simp only [compositeSimpson_def, Quadrature.simpsonAvg_def, Partition1D.midpoint_def,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Composite Simpson's rule is the `(2/3, 1/3)` convex combination of composite midpoint and
composite trapezoidal rules on any partition `P`. -/
theorem compositeSimpson_eq_weighted_midpoint_trapezoid {a b : ℝ} {E : Type*}
    [AddCommMonoid E] [Module ℝ E] (P : Partition1D a b) (f : ℝ → E) :
    compositeSimpson P f =
      (2 / 3 : ℝ) • compositeMidpoint P f + (1 / 3 : ℝ) • compositeTrapezoid P f := by
  simp only [compositeSimpson_def, compositeMidpoint_def, compositeTrapezoid_def,
    Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (P.stepLen i / 6) • (f (P.left i) + (4 : ℝ) • f (P.midpoint i) + f (P.right i)) =
      (P.stepLen i / 6) • (f (P.left i) + f (P.right i)) +
        (P.stepLen i / 6 * 4) • f (P.midpoint i) := by
    rw [smul_add, smul_add, smul_add, smul_smul]
    abel
  rw [h1]
  have hcoef1 : (2 / 3 : ℝ) * P.stepLen i = P.stepLen i / 6 * 4 := by ring
  have hcoef2 : (1 / 3 : ℝ) * (P.stepLen i / 2) = P.stepLen i / 6 := by ring
  rw [hcoef1, hcoef2, add_comm]

@[simp]
theorem compositeMidpoint_zero {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) : compositeMidpoint P (fun _ ↦ (0 : E)) = 0 := by
  simp [compositeMidpoint_def]

@[simp]
theorem compositeTrapezoid_zero {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) : compositeTrapezoid P (fun _ ↦ (0 : E)) = 0 := by
  simp [compositeTrapezoid_def]

@[simp]
theorem compositeSimpson_zero {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) : compositeSimpson P (fun _ ↦ (0 : E)) = 0 := by
  simp [compositeSimpson_def]

@[simp]
theorem compositeMidpoint_const {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (c : E) : compositeMidpoint P (fun _ ↦ c) = (b - a) • c := by
  rw [compositeMidpoint_def, ← Finset.sum_smul, P.sum_stepLen]

@[simp]
theorem compositeTrapezoid_const {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (c : E) : compositeTrapezoid P (fun _ ↦ c) = (b - a) • c := by
  rw [compositeTrapezoid_def]
  have h : ∀ i : Fin P.n, (P.stepLen i / 2) • (c + c) = P.stepLen i • c := fun i ↦ by
    rw [← two_smul ℝ c, smul_smul]
    congr 1; ring
  simp_rw [h]
  rw [← Finset.sum_smul, P.sum_stepLen]

@[simp]
theorem compositeSimpson_const {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (c : E) : compositeSimpson P (fun _ ↦ c) = (b - a) • c := by
  rw [compositeSimpson_eq_weighted_midpoint_trapezoid, compositeMidpoint_const,
    compositeTrapezoid_const, smul_smul, smul_smul, ← add_smul]
  congr 1; ring

theorem compositeMidpoint_add {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (f g : ℝ → E) :
    compositeMidpoint P (fun x ↦ f x + g x) = compositeMidpoint P f + compositeMidpoint P g := by
  simp [compositeMidpoint_def, smul_add, Finset.sum_add_distrib]

theorem compositeTrapezoid_add {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (f g : ℝ → E) :
    compositeTrapezoid P (fun x ↦ f x + g x) =
      compositeTrapezoid P f + compositeTrapezoid P g := by
  simp only [compositeTrapezoid_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_add]
  congr 1; abel

theorem compositeSimpson_add {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (f g : ℝ → E) :
    compositeSimpson P (fun x ↦ f x + g x) = compositeSimpson P f + compositeSimpson P g := by
  simp only [compositeSimpson_eq_weighted_midpoint_trapezoid, compositeMidpoint_add,
    compositeTrapezoid_add, smul_add]
  abel

theorem compositeMidpoint_smul {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (c : ℝ) (f : ℝ → E) :
    compositeMidpoint P (fun x ↦ c • f x) = c • compositeMidpoint P f := by
  simp only [compositeMidpoint_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm]

theorem compositeTrapezoid_smul {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (c : ℝ) (f : ℝ → E) :
    compositeTrapezoid P (fun x ↦ c • f x) = c • compositeTrapezoid P f := by
  simp only [compositeTrapezoid_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_add, smul_comm]

theorem compositeSimpson_smul {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) (c : ℝ) (f : ℝ → E) :
    compositeSimpson P (fun x ↦ c • f x) = c • compositeSimpson P f := by
  rw [compositeSimpson_eq_weighted_midpoint_trapezoid, compositeMidpoint_smul,
    compositeTrapezoid_smul, compositeSimpson_eq_weighted_midpoint_trapezoid, smul_add,
    smul_comm (2 / 3 : ℝ) c, smul_comm (1 / 3 : ℝ) c]

theorem compositeMidpoint_sub {a b : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Partition1D a b) (f g : ℝ → E) :
    compositeMidpoint P (fun x ↦ f x - g x) = compositeMidpoint P f - compositeMidpoint P g := by
  simp [compositeMidpoint_def, smul_sub, Finset.sum_sub_distrib]

theorem compositeTrapezoid_sub {a b : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Partition1D a b) (f g : ℝ → E) :
    compositeTrapezoid P (fun x ↦ f x - g x) =
      compositeTrapezoid P f - compositeTrapezoid P g := by
  simp only [compositeTrapezoid_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub]
  congr 1; abel

theorem compositeSimpson_sub {a b : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Partition1D a b) (f g : ℝ → E) :
    compositeSimpson P (fun x ↦ f x - g x) = compositeSimpson P f - compositeSimpson P g := by
  simp only [compositeSimpson_eq_weighted_midpoint_trapezoid, compositeMidpoint_sub,
    compositeTrapezoid_sub, smul_sub]
  abel

theorem compositeMidpoint_congr {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) {f g : ℝ → E} (hfg : ∀ x ∈ Icc a b, f x = g x) :
    compositeMidpoint P f = compositeMidpoint P g := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfg _ (P.midpoint_mem_Icc i)]

theorem compositeTrapezoid_congr {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) {f g : ℝ → E} (hfg : ∀ x ∈ Icc a b, f x = g x) :
    compositeTrapezoid P f = compositeTrapezoid P g := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfg _ (P.left_mem_Icc i), hfg _ (P.right_mem_Icc i)]

theorem compositeSimpson_congr {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (P : Partition1D a b) {f g : ℝ → E} (hfg : ∀ x ∈ Icc a b, f x = g x) :
    compositeSimpson P f = compositeSimpson P g := by
  rw [compositeSimpson_eq_weighted_midpoint_trapezoid,
    compositeSimpson_eq_weighted_midpoint_trapezoid,
    compositeMidpoint_congr P hfg, compositeTrapezoid_congr P hfg]

theorem compositeMidpoint_mono {a b : ℝ} (P : Partition1D a b) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) : compositeMidpoint P f ≤ compositeMidpoint P g := by
  simp only [compositeMidpoint_real]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hfg _ (P.midpoint_mem_Icc i)) (P.stepLen_nonneg i)

theorem compositeTrapezoid_mono {a b : ℝ} (P : Partition1D a b) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) : compositeTrapezoid P f ≤ compositeTrapezoid P g := by
  simp only [compositeTrapezoid_def, smul_eq_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (add_le_add (hfg _ (P.left_mem_Icc i)) (hfg _ (P.right_mem_Icc i)))
    (by linarith [P.stepLen_nonneg i])

theorem compositeSimpson_mono {a b : ℝ} (P : Partition1D a b) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) : compositeSimpson P f ≤ compositeSimpson P g := by
  rw [compositeSimpson_eq_weighted_midpoint_trapezoid,
    compositeSimpson_eq_weighted_midpoint_trapezoid]
  simp only [smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (compositeMidpoint_mono P hfg) (by norm_num))
    (mul_le_mul_of_nonneg_left (compositeTrapezoid_mono P hfg) (by norm_num))

@[simp]
theorem compositeMidpoint_single {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (hab : a < b) (f : ℝ → E) :
    compositeMidpoint (Partition1D.single hab) f = (b - a) • f ((a + b) / 2) := by
  rw [compositeMidpoint_def]
  have h : ∀ i : Fin (Partition1D.single hab).n,
      (Partition1D.single hab).stepLen i • f ((Partition1D.single hab).midpoint i) =
        (b - a) • f ((a + b) / 2) := fun i ↦ by
    rw [Partition1D.single_stepLen, Partition1D.midpoint_def, Partition1D.single_left,
      Partition1D.single_right]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Partition1D.single_n, one_smul]

@[simp]
theorem compositeTrapezoid_single {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (hab : a < b) (f : ℝ → E) :
    compositeTrapezoid (Partition1D.single hab) f = ((b - a) / 2) • (f a + f b) := by
  rw [compositeTrapezoid_def]
  have h : ∀ i : Fin (Partition1D.single hab).n,
      ((Partition1D.single hab).stepLen i / 2) •
        (f ((Partition1D.single hab).left i) + f ((Partition1D.single hab).right i)) =
        ((b - a) / 2) • (f a + f b) := fun i ↦ by
    rw [Partition1D.single_stepLen, Partition1D.single_left, Partition1D.single_right]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Partition1D.single_n, one_smul]

@[simp]
theorem compositeSimpson_single {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (hab : a < b) (f : ℝ → E) :
    compositeSimpson (Partition1D.single hab) f =
      ((b - a) / 6) • (f a + (4 : ℝ) • f ((a + b) / 2) + f b) := by
  rw [compositeSimpson_def]
  have h : ∀ i : Fin (Partition1D.single hab).n,
      ((Partition1D.single hab).stepLen i / 6) •
        (f ((Partition1D.single hab).left i) +
          (4 : ℝ) • f ((Partition1D.single hab).midpoint i) +
          f ((Partition1D.single hab).right i)) =
        ((b - a) / 6) • (f a + (4 : ℝ) • f ((a + b) / 2) + f b) := fun i ↦ by
    rw [Partition1D.single_stepLen, Partition1D.midpoint_def, Partition1D.single_left,
      Partition1D.single_right]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Partition1D.single_n, one_smul]

/-- On a uniform partition, `compositeMidpoint` coincides with
`PaperLib.Quadrature.compositeMidpointSum`. -/
theorem compositeMidpoint_uniform {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) (f : ℝ → ℝ) :
    compositeMidpoint (uniformPartition1D a b N hab hN) f =
      PaperLib.Quadrature.compositeMidpointSum f a b N := by
  rw [compositeMidpoint_real, PaperLib.Quadrature.compositeMidpointSum_def, Finset.mul_sum]
  have h1 : ∑ i : Fin (uniformPartition1D a b N hab hN).n,
      (uniformPartition1D a b N hab hN).stepLen i *
        f ((uniformPartition1D a b N hab hN).midpoint i) =
      ∑ i : Fin N, ((b - a) / N) * f (a + ((i : ℝ) + 1 / 2) * ((b - a) / N)) := by
    refine Finset.sum_equiv (finCongr (uniformPartition1D_n a b N hab hN))
      (fun _ ↦ iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) fun i _ ↦ ?_
    rw [uniformPartition1D_stepLen, Partition1D.midpoint_def, Partition1D.left_def,
      Partition1D.right_def]
    simp only [uniformPartition1D_node, Fin.val_castSucc, Fin.val_succ, finCongr_apply,
      Fin.val_cast, Nat.cast_add, Nat.cast_one]
    congr 2; ring
  rw [h1]
  exact Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ ((b - a) / N) * f (a + ((k : ℝ) + 1 / 2) * ((b - a) / N))) N

/-- On a uniform partition, `compositeTrapezoid` coincides with
`intervalIntegral.compositeTrapezoidal`. -/
theorem compositeTrapezoid_uniform {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) (f : ℝ → ℝ) :
    compositeTrapezoid (uniformPartition1D a b N hab hN) f =
      intervalIntegral.compositeTrapezoidal f a b N := by
  rw [compositeTrapezoid_eq_sum_trapezoidalRule, intervalIntegral.compositeTrapezoidal_def]
  have h1 : ∑ i : Fin (uniformPartition1D a b N hab hN).n,
      intervalIntegral.trapezoidalRule f ((uniformPartition1D a b N hab hN).left i)
        ((uniformPartition1D a b N hab hN).right i) =
      ∑ i : Fin N, intervalIntegral.trapezoidalRule f
        (intervalIntegral.trapezoidalNode a b N i)
        (intervalIntegral.trapezoidalNode a b N (i + 1)) := by
    refine Finset.sum_equiv (finCongr (uniformPartition1D_n a b N hab hN))
      (fun _ ↦ iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) fun i _ ↦ ?_
    simp only [Partition1D.left_def, Partition1D.right_def, uniformPartition1D_node,
      intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def,
      Fin.val_castSucc, Fin.val_succ, finCongr_apply, Fin.val_cast, Nat.cast_add, Nat.cast_one]
  rw [h1]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    intervalIntegral.trapezoidalRule f (intervalIntegral.trapezoidalNode a b N k)
      (intervalIntegral.trapezoidalNode a b N (k + 1))) N

/-! ### Section 2: Exact Polynomial Degree of Precision -/

private lemma integral_poly_deg_le_one (p : ℝ[X]) (hp : p.natDegree ≤ 1) (u v : ℝ) :
    ∫ x in u..v, p.eval x =
      p.coeff 0 * (v - u) + p.coeff 1 * ((v ^ 2 - u ^ 2) / 2) := by
  have heval : ∀ x : ℝ, p.eval x = p.coeff 0 + p.coeff 1 * x := fun x ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    simp [Finset.sum_range_succ]
  simp_rw [heval]
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ p.coeff 0) volume u v := intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ p.coeff 1 * x) volume u v :=
    (continuous_const.mul continuous_id).intervalIntegrable u v
  rw [intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp [smul_eq_mul]; ring

private lemma integral_poly_deg_le_three (p : ℝ[X]) (hp : p.natDegree ≤ 3) (u v : ℝ) :
    ∫ x in u..v, p.eval x =
      p.coeff 0 * (v - u) + p.coeff 1 * ((v ^ 2 - u ^ 2) / 2) +
        p.coeff 2 * ((v ^ 3 - u ^ 3) / 3) + p.coeff 3 * ((v ^ 4 - u ^ 4) / 4) := by
  have heval : ∀ x : ℝ, p.eval x =
      p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 + p.coeff 3 * x ^ 3 := fun x ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    simp [Finset.sum_range_succ]
  simp_rw [heval]
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ p.coeff 0) volume u v := intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ p.coeff 1 * x) volume u v :=
    (continuous_const.mul continuous_id).intervalIntegrable u v
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ p.coeff 2 * x ^ 2) volume u v :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable u v
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ p.coeff 3 * x ^ 3) volume u v :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable u v
  rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow]
  norm_num; ring

/-- The composite midpoint rule is exact on all polynomials of degree `≤ 1`. -/
theorem compositeMidpoint_poly_exact {a b : ℝ} (P : Partition1D a b) {p : ℝ[X]}
    (hp : p.natDegree ≤ 1) :
    compositeMidpoint P (fun x ↦ p.eval x) = ∫ x in a..b, p.eval x := by
  rw [P.integral_eq_sum (p.continuous.intervalIntegrable a b), compositeMidpoint_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_poly_deg_le_one p hp]
  simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    mul_one, pow_one, Partition1D.stepLen_def, Partition1D.midpoint_def]
  ring

/-- The composite trapezoidal rule is exact on all polynomials of degree `≤ 1`. -/
theorem compositeTrapezoid_poly_exact {a b : ℝ} (P : Partition1D a b) {p : ℝ[X]}
    (hp : p.natDegree ≤ 1) :
    compositeTrapezoid P (fun x ↦ p.eval x) = ∫ x in a..b, p.eval x := by
  rw [P.integral_eq_sum (p.continuous.intervalIntegrable a b),
    compositeTrapezoid_eq_sum_trapezoidalRule]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_poly_deg_le_one p hp, intervalIntegral.trapezoidalRule_def]
  simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    mul_one, pow_one]
  ring

/-- The composite Simpson rule is exact on all polynomials of degree `≤ 3`. -/
theorem compositeSimpson_poly_exact {a b : ℝ} (P : Partition1D a b) {p : ℝ[X]}
    (hp : p.natDegree ≤ 3) :
    compositeSimpson P (fun x ↦ p.eval x) = ∫ x in a..b, p.eval x := by
  rw [P.integral_eq_sum (p.continuous.intervalIntegrable a b), compositeSimpson_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_poly_deg_le_three p hp]
  simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    mul_one, pow_one, smul_eq_mul, Partition1D.stepLen_def, Partition1D.midpoint_def]
  ring

/-! ### Section 3: Composite Peano Kernel Integral Error Representations -/

/-- The second-order Peano kernel for the single-panel trapezoidal rule on `[u, v]`:
`K(u, v, t) = (t - u) * (t - v) / 2`. It is nonpositive on `[u, v]` with integral
`-(v - u)^3 / 12`. -/
def trapezoidPeanoKernel (u v t : ℝ) : ℝ :=
  (t - u) * (t - v) / 2

theorem trapezoidPeanoKernel_def (u v t : ℝ) :
    trapezoidPeanoKernel u v t = (t - u) * (t - v) / 2 := by rfl

theorem trapezoidPeanoKernel_nonpos {u v t : ℝ} (ht : t ∈ Icc u v) :
    trapezoidPeanoKernel u v t ≤ 0 := by
  rw [trapezoidPeanoKernel_def]
  have h1 : 0 ≤ t - u := sub_nonneg.mpr ht.1
  have h2 : t - v ≤ 0 := sub_nonpos.mpr ht.2
  nlinarith

theorem continuous_trapezoidPeanoKernel (u v : ℝ) : Continuous (trapezoidPeanoKernel u v) := by
  unfold trapezoidPeanoKernel; fun_prop

theorem integral_trapezoidPeanoKernel (u v : ℝ) :
    ∫ t in u..v, trapezoidPeanoKernel u v t = -((v - u) ^ 3 / 12) := by
  have hrep := intervalIntegral.integral_sub_trapezoidalRule_eq_peano
    (f := fun x ↦ x ^ 2 / 2) (f' := fun x ↦ x) (f'' := fun _ ↦ 1) (a := u) (b := v)
    (fun x _ ↦ by convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring)
    (fun x _ ↦ hasDerivAt_id' x) intervalIntegrable_const
  simp only [mul_one] at hrep
  have hlhs : ∫ t in u..v, trapezoidPeanoKernel u v t =
      (1 / 2) * ∫ t in u..v, (t - u) * (t - v) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [trapezoidPeanoKernel_def]; ring
  rw [hlhs, ← hrep, intervalIntegral.trapezoidalRule_def, intervalIntegral.integral_div,
    integral_pow]
  norm_num; ring

/-- **Composite midpoint Peano kernel representation**: for `f` twice differentiable on `[a, b]`
with integrable `f''`,
`(∫ x in a..b, f x) - compositeMidpoint P f = ∑ i, ∫ t in P.left i..P.right i, K_mid(t) f''(t)`. -/
theorem compositeMidpoint_peano {a b : ℝ} (P : Partition1D a b) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b) :
    (∫ x in a..b, f x) - compositeMidpoint P f =
      ∑ i : Fin P.n,
        ∫ t in P.left i..P.right i,
          PaperLib.Quadrature.midpointPeanoKernel (P.left i) (P.right i) t * f'' t := by
  have hcont : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le P.le_endpoints]; exact fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  rw [P.integral_eq_sum hcont.intervalIntegrable, compositeMidpoint_real,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have huv : P.left i ≤ P.right i := (P.left_lt_right i).le
  have hsub : Icc (P.left i) (P.right i) ⊆ Icc a b := P.Icc_cell_subset_Icc i
  rw [Partition1D.stepLen_def, Partition1D.midpoint_def]
  exact PaperLib.Quadrature.midpoint_peano_representation huv
    (fun x hx ↦ hf x (hsub hx)) (fun x hx ↦ hf' x (hsub hx))
    (hf''.mono_set (by rw [uIcc_of_le huv, uIcc_of_le P.le_endpoints]; exact hsub))

/-- **Composite trapezoidal Peano kernel representation**: for `f` twice differentiable on `[a, b]`
with integrable `f''`,
`(∫ x in a..b, f x) - compositeTrapezoid P f = ∑ i, ∫ t in P.left i..P.right i, K_trap(t) f''(t)`.
-/
theorem compositeTrapezoid_peano {a b : ℝ} (P : Partition1D a b) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b) :
    (∫ x in a..b, f x) - compositeTrapezoid P f =
      ∑ i : Fin P.n,
        ∫ t in P.left i..P.right i,
          trapezoidPeanoKernel (P.left i) (P.right i) t * f'' t := by
  have hcont : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le P.le_endpoints]; exact fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  rw [P.integral_eq_sum hcont.intervalIntegrable, compositeTrapezoid_eq_sum_trapezoidalRule,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have huv : P.left i ≤ P.right i := (P.left_lt_right i).le
  have hsub : Icc (P.left i) (P.right i) ⊆ Icc a b := P.Icc_cell_subset_Icc i
  have huIcc : uIcc (P.left i) (P.right i) = Icc (P.left i) (P.right i) := uIcc_of_le huv
  rw [intervalIntegral.integral_sub_trapezoidalRule_eq_peano
      (fun x hx ↦ hf x (hsub (huIcc ▸ hx))) (fun x hx ↦ hf' x (hsub (huIcc ▸ hx)))
      (hf''.mono_set (by rw [huIcc, uIcc_of_le P.le_endpoints]; exact hsub)),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [trapezoidPeanoKernel_def]; ring

/-- The fourth-order Peano kernel for the single-panel Simpson rule on `[u, v]`:
`K(u, v, t) = (t - u)^3 (3(t - u) - 2(v - u)) / 72` on `[u, (u + v)/2]` and
`(v - t)^3 (3(v - t) - 2(v - u)) / 72` on `[(u + v)/2, v]`. It is nonpositive on `[u, v]`
with total integral `-(v - u)^5 / 2880`. -/
def simpsonPeanoKernel (u v t : ℝ) : ℝ :=
  if t ≤ (u + v) / 2 then
    (t - u) ^ 3 * (3 * (t - u) - 2 * (v - u)) / 72
  else
    (v - t) ^ 3 * (3 * (v - t) - 2 * (v - u)) / 72

theorem simpsonPeanoKernel_def (u v t : ℝ) :
    simpsonPeanoKernel u v t =
      if t ≤ (u + v) / 2 then
        (t - u) ^ 3 * (3 * (t - u) - 2 * (v - u)) / 72
      else
        (v - t) ^ 3 * (3 * (v - t) - 2 * (v - u)) / 72 := by rfl

theorem simpsonPeanoKernel_nonpos {u v t : ℝ} (ht : t ∈ Icc u v) :
    simpsonPeanoKernel u v t ≤ 0 := by
  rw [simpsonPeanoKernel_def]
  split_ifs with h
  · have h1 : 0 ≤ (t - u) ^ 3 := pow_nonneg (sub_nonneg.mpr ht.1) 3
    have h2 : 3 * (t - u) - 2 * (v - u) ≤ 0 := by linarith [ht.1, ht.2]
    nlinarith
  · have h1 : 0 ≤ (v - t) ^ 3 := pow_nonneg (sub_nonneg.mpr ht.2) 3
    have h2 : 3 * (v - t) - 2 * (v - u) ≤ 0 := by linarith [ht.1, ht.2]
    nlinarith

theorem continuous_simpsonPeanoKernel (u v : ℝ) : Continuous (simpsonPeanoKernel u v) := by
  unfold simpsonPeanoKernel
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ ?_
  rw [ht]; ring

/-- **Fourth-order Peano kernel representation for the single-panel Simpson rule**:
for `u ≤ v` and `f` four times differentiable on `[u, v]` with integrable `f''''`,
`(∫ x in u..v, f x) - ((v - u) / 6) * (f u + 4 * f ((u + v) / 2) + f v)` equals
`∫ t in u..v, simpsonPeanoKernel u v t * f'''' t`. -/
theorem simpson_peano_representation {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf : ∀ x ∈ Icc u v, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc u v, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ∀ x ∈ Icc u v, HasDerivAt f₂ (f₃ x) x)
    (hf₃ : ∀ x ∈ Icc u v, HasDerivAt f₃ (f₄ x) x)
    (hint₄ : IntervalIntegrable f₄ volume u v) :
    (∫ x in u..v, f x) - ((v - u) / 6) * (f u + 4 * f ((u + v) / 2) + f v) =
      ∫ t in u..v, simpsonPeanoKernel u v t * f₄ t := by
  set m : ℝ := (u + v) / 2 with hm
  set h : ℝ := v - u with hh
  have hum : u ≤ m := by linarith
  have hmv : m ≤ v := by linarith
  have hint_f : IntervalIntegrable f volume u v := (show ContinuousOn f (uIcc u v) by
    rw [uIcc_of_le huv]; exact fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  ).intervalIntegrable
  have hsub_l : uIcc u m ⊆ uIcc u v := by
    rw [uIcc_of_le hum, uIcc_of_le huv]; exact Icc_subset_Icc_right hmv
  have hsub_r : uIcc m v ⊆ uIcc u v := by
    rw [uIcc_of_le hmv, uIcc_of_le huv]; exact Icc_subset_Icc_left hum
  have hKcont := continuous_simpsonPeanoKernel u v
  let K₁ : ℝ → ℝ := fun s ↦ (s - u) ^ 3 * (3 * (s - u) - 2 * h) / 72
  let K₁' : ℝ → ℝ := fun s ↦ (2 * (s - u) ^ 3 - h * (s - u) ^ 2) / 12
  let K₁'' : ℝ → ℝ := fun s ↦ (3 * (s - u) ^ 2 - h * (s - u)) / 6
  let K₁''' : ℝ → ℝ := fun s ↦ (s - u) - h / 6
  let G₁ : ℝ → ℝ := fun s ↦ K₁ s * f₃ s - K₁' s * f₂ s + K₁'' s * f₁ s - K₁''' s * f s
  have hleft : ∫ t in u..m, (simpsonPeanoKernel u v t * f₄ t - f t) = G₁ m - G₁ u := by
    have hc : ∫ t in u..m, (simpsonPeanoKernel u v t * f₄ t - f t) =
        ∫ t in u..m, (K₁ t * f₄ t - f t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hum] at ht
        rw [simpsonPeanoKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
    have hG₁ : ∀ t ∈ uIcc u m, HasDerivAt G₁ (K₁ t * f₄ t - f t) t := fun t ht ↦ by
      rw [uIcc_of_le hum] at ht
      have hmem : t ∈ Icc u v := ⟨ht.1, ht.2.trans hmv⟩
      have hd_sub : HasDerivAt (fun s ↦ s - u) 1 t := (hasDerivAt_id' t).sub_const u
      have hd_K₁ : HasDerivAt K₁ (K₁' t) t := by
        have h1 : HasDerivAt (fun s ↦ (s - u) ^ 3) (3 * (t - u) ^ 2 * 1) t := hd_sub.pow 3
        have h2 : HasDerivAt (fun s ↦ 3 * (s - u) - 2 * h) (3 * 1) t :=
          (hd_sub.const_mul 3).sub_const (2 * h)
        convert (h1.mul h2).div_const 72 using 1; simp only [K₁']; ring
      have hd_K₁' : HasDerivAt K₁' (K₁'' t) t := by
        have h1 : HasDerivAt (fun s ↦ 2 * (s - u) ^ 3) (2 * (3 * (t - u) ^ 2 * 1)) t :=
          (hd_sub.pow 3).const_mul 2
        have h2 : HasDerivAt (fun s ↦ h * (s - u) ^ 2) (h * (2 * (t - u) ^ 1 * 1)) t :=
          (hd_sub.pow 2).const_mul h
        convert (h1.sub h2).div_const 12 using 1; simp only [K₁'']; ring
      have hd_K₁'' : HasDerivAt K₁'' (K₁''' t) t := by
        have h1 : HasDerivAt (fun s ↦ 3 * (s - u) ^ 2) (3 * (2 * (t - u) ^ 1 * 1)) t :=
          (hd_sub.pow 2).const_mul 3
        have h2 : HasDerivAt (fun s ↦ h * (s - u)) (h * 1) t := hd_sub.const_mul h
        convert (h1.sub h2).div_const 6 using 1; simp only [K₁''']; ring
      have hd_K₁''' : HasDerivAt K₁''' 1 t := hd_sub.sub_const (h / 6)
      convert (((hd_K₁.mul (hf₃ t hmem)).sub (hd_K₁'.mul (hf₂ t hmem))).add
        (hd_K₁''.mul (hf₁ t hmem))).sub (hd_K₁'''.mul (hf t hmem)) using 1; ring
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hG₁
      (((hint₄.mono_set hsub_l).continuousOn_mul
        (by unfold K₁; fun_prop : Continuous K₁).continuousOn).sub (hint_f.mono_set hsub_l))]
  let K₂ : ℝ → ℝ := fun s ↦ (v - s) ^ 3 * (3 * (v - s) - 2 * h) / 72
  let K₂' : ℝ → ℝ := fun s ↦ -((2 * (v - s) ^ 3 - h * (v - s) ^ 2) / 12)
  let K₂'' : ℝ → ℝ := fun s ↦ (3 * (v - s) ^ 2 - h * (v - s)) / 6
  let K₂''' : ℝ → ℝ := fun s ↦ -((v - s) - h / 6)
  let G₂ : ℝ → ℝ := fun s ↦ K₂ s * f₃ s - K₂' s * f₂ s + K₂'' s * f₁ s - K₂''' s * f s
  have hright : ∫ t in m..v, (simpsonPeanoKernel u v t * f₄ t - f t) = G₂ v - G₂ m := by
    have hc : ∫ t in m..v, (simpsonPeanoKernel u v t * f₄ t - f t) =
        ∫ t in m..v, (K₂ t * f₄ t - f t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hmv] at ht; rw [simpsonPeanoKernel_def]
        split_ifs with hle
        · have htm : t = m := le_antisymm hle ht.1
          subst htm; dsimp only [K₂]; rw [show m - u = v - m by rw [hm]; ring]
        · rfl
    have hG₂ : ∀ t ∈ uIcc m v, HasDerivAt G₂ (K₂ t * f₄ t - f t) t := fun t ht ↦ by
      rw [uIcc_of_le hmv] at ht
      have hmem : t ∈ Icc u v := ⟨hum.trans ht.1, ht.2⟩
      have hd_sub : HasDerivAt (fun s ↦ v - s) (-1) t := (hasDerivAt_id' t).const_sub v
      have hd_K₂ : HasDerivAt K₂ (K₂' t) t := by
        have h1 : HasDerivAt (fun s ↦ (v - s) ^ 3) (3 * (v - t) ^ 2 * (-1)) t := hd_sub.pow 3
        have h2 : HasDerivAt (fun s ↦ 3 * (v - s) - 2 * h) (3 * (-1)) t :=
          (hd_sub.const_mul 3).sub_const (2 * h)
        convert (h1.mul h2).div_const 72 using 1; simp only [K₂']; ring
      have hd_K₂' : HasDerivAt K₂' (K₂'' t) t := by
        have h1 : HasDerivAt (fun s ↦ 2 * (v - s) ^ 3) (2 * (3 * (v - t) ^ 2 * (-1))) t :=
          (hd_sub.pow 3).const_mul 2
        have h2 : HasDerivAt (fun s ↦ h * (v - s) ^ 2) (h * (2 * (v - t) ^ 1 * (-1))) t :=
          (hd_sub.pow 2).const_mul h
        convert ((h1.sub h2).div_const 12).neg using 1; simp only [K₂'']; ring
      have hd_K₂'' : HasDerivAt K₂'' (K₂''' t) t := by
        have h1 : HasDerivAt (fun s ↦ 3 * (v - s) ^ 2) (3 * (2 * (v - t) ^ 1 * (-1))) t :=
          (hd_sub.pow 2).const_mul 3
        have h2 : HasDerivAt (fun s ↦ h * (v - s)) (h * (-1)) t := hd_sub.const_mul h
        convert (h1.sub h2).div_const 6 using 1; simp only [K₂''']; ring
      have hd_K₂''' : HasDerivAt K₂''' 1 t := by
        convert (hd_sub.sub_const (h / 6)).neg using 1; ring
      convert (((hd_K₂.mul (hf₃ t hmem)).sub (hd_K₂'.mul (hf₂ t hmem))).add
        (hd_K₂''.mul (hf₁ t hmem))).sub (hd_K₂'''.mul (hf t hmem)) using 1; ring
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hG₂
      (((hint₄.mono_set hsub_r).continuousOn_mul
        (by unfold K₂; fun_prop : Continuous K₂).continuousOn).sub (hint_f.mono_set hsub_r))]
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (((hint₄.mono_set hsub_l).continuousOn_mul hKcont.continuousOn).sub (hint_f.mono_set hsub_l))
    (((hint₄.mono_set hsub_r).continuousOn_mul hKcont.continuousOn).sub (hint_f.mono_set hsub_r))
  rw [intervalIntegral.integral_sub (hint₄.continuousOn_mul hKcont.continuousOn) hint_f] at hsum
  have hcomb : (∫ t in u..v, simpsonPeanoKernel u v t * f₄ t) - (∫ t in u..v, f t) =
      -((v - u) / 6) * (f u + 4 * f m + f v) := by
    rw [← hsum, hleft, hright]
    simp only [G₁, G₂, K₁, K₁', K₁'', K₁''', K₂, K₂', K₂'', K₂''', hm, hh]
    ring
  linarith

/-- The fourth-order Simpson Peano kernel on `[u, v]` (`u ≤ v`) has total integral
`-(v - u)^5 / 2880`. -/
theorem integral_simpsonPeanoKernel {u v : ℝ} (huv : u ≤ v) :
    ∫ t in u..v, simpsonPeanoKernel u v t = -((v - u) ^ 5 / 2880) := by
  have hrep := simpson_peano_representation (f := fun x ↦ x ^ 4 / 24)
    (f₁ := fun x ↦ x ^ 3 / 6) (f₂ := fun x ↦ x ^ 2 / 2) (f₃ := fun x ↦ x) (f₄ := fun _ ↦ 1) huv
    (fun x _ ↦ by convert (hasDerivAt_pow 4 x).div_const 24 using 1; ring)
    (fun x _ ↦ by convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring)
    (fun x _ ↦ by convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring)
    (fun x _ ↦ hasDerivAt_id' x) intervalIntegrable_const
  simp only [mul_one] at hrep
  rw [← hrep, intervalIntegral.integral_div, integral_pow]; norm_num; ring

/-- **Composite Simpson Peano kernel representation**: for `f` four times differentiable on
`[a, b]` with integrable `f''''`,
`(∫ x in a..b, f x) - compositeSimpson P f = ∑ i, ∫ t in P.left i..P.right i, K_simp(t) f''''(t)`.
-/
theorem compositeSimpson_peano {a b : ℝ} (P : Partition1D a b) {f f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ∀ x ∈ Icc a b, HasDerivAt f₂ (f₃ x) x)
    (hf₃ : ∀ x ∈ Icc a b, HasDerivAt f₃ (f₄ x) x)
    (hf₄ : IntervalIntegrable f₄ volume a b) :
    (∫ x in a..b, f x) - compositeSimpson P f =
      ∑ i : Fin P.n,
        ∫ t in P.left i..P.right i,
          simpsonPeanoKernel (P.left i) (P.right i) t * f₄ t := by
  have hcont : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le P.le_endpoints]; exact fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  rw [P.integral_eq_sum hcont.intervalIntegrable, compositeSimpson_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have huv : P.left i ≤ P.right i := (P.left_lt_right i).le
  have hsub : Icc (P.left i) (P.right i) ⊆ Icc a b := P.Icc_cell_subset_Icc i
  simp only [smul_eq_mul, Partition1D.stepLen_def, Partition1D.midpoint_def]
  exact simpson_peano_representation huv
    (fun x hx ↦ hf x (hsub hx)) (fun x hx ↦ hf₁ x (hsub hx))
    (fun x hx ↦ hf₂ x (hsub hx)) (fun x hx ↦ hf₃ x (hsub hx))
    (hf₄.mono_set (by rw [uIcc_of_le huv, uIcc_of_le P.le_endpoints]; exact hsub))

/-! ### Section 4: Sharp Composite Error Inequalities and Convexity Sign Theorem -/

private lemma sum_stepLen_pow_le {a b : ℝ} (P : Partition1D a b) (k : ℕ) :
    ∑ i : Fin P.n, P.stepLen i ^ (k + 1) ≤ (b - a) * P.meshSize ^ k := by
  calc ∑ i : Fin P.n, P.stepLen i ^ (k + 1)
      = ∑ i : Fin P.n, P.stepLen i * P.stepLen i ^ k := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ']
    _ ≤ ∑ i : Fin P.n, P.stepLen i * P.meshSize ^ k := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (P.stepLen_nonneg i)
        exact pow_le_pow_left₀ (P.stepLen_nonneg i) (P.stepLen_le_meshSize i) k
    _ = (∑ i : Fin P.n, P.stepLen i) * P.meshSize ^ k := by rw [← Finset.sum_mul]
    _ = (b - a) * P.meshSize ^ k := by rw [P.sum_stepLen]

/-- **Sharp composite midpoint error bound** on an arbitrary 1D partition `P`:
if `f` is continuous on `[a, b]` and twice differentiable on `(a, b)` with `|f''| ≤ M₂`, then
`|(∫ x in a..b, f x) - compositeMidpoint P f| ≤ ((b - a) / 24) * P.meshSize ^ 2 * M₂`. -/
theorem midpoint_error_le {a b M₂ : ℝ} (P : Partition1D a b) {f f' f'' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ Ioo a b, |f'' x| ≤ M₂) :
    |(∫ x in a..b, f x) - compositeMidpoint P f| ≤ ((b - a) / 24) * P.meshSize ^ 2 * M₂ := by
  by_cases hn : P.n = 0
  · have hab : a = b := P.eq_of_n_eq_zero hn
    subst hab
    simp [compositeMidpoint_def, hn]
  · have hpos : 0 < P.n := Nat.pos_of_ne_zero hn
    have hi0 : Fin P.n := ⟨0, hpos⟩
    have hM0 : 0 ≤ M₂ := le_trans (abs_nonneg _)
      (hM (P.midpoint hi0) ⟨(P.left_mem_Icc hi0).1.trans_lt (P.midpoint_mem_Ioo hi0).1,
        (P.midpoint_mem_Ioo hi0).2.trans_le (P.right_mem_Icc hi0).2⟩)
    have hfi : IntervalIntegrable f volume a b := by
      rw [← uIcc_of_le P.le_endpoints] at hcont; exact hcont.intervalIntegrable
    rw [P.integral_eq_sum hfi, compositeMidpoint_real, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin P.n, ((∫ x in P.left i..P.right i, f x) - P.stepLen i * f (P.midpoint i))|
        ≤ ∑ i : Fin P.n,
            |(∫ x in P.left i..P.right i, f x) - P.stepLen i * f (P.midpoint i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin P.n, M₂ * P.stepLen i ^ 3 / 24 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsub : Icc (P.left i) (P.right i) ⊆ Icc a b := P.Icc_cell_subset_Icc i
          have hsubo : Ioo (P.left i) (P.right i) ⊆ Ioo a b := fun x hx ↦
            ⟨(P.left_mem_Icc i).1.trans_lt hx.1, hx.2.trans_le (P.right_mem_Icc i).2⟩
          rw [Partition1D.stepLen_def, Partition1D.midpoint_def]
          exact PaperLib.Quadrature.abs_integral_sub_midpoint_le_of_hasDerivAt_second
            (P.left_lt_right i).le
            (hcont.mono hsub) (fun x hx ↦ hf x (hsubo hx)) (fun x hx ↦ hf' x (hsubo hx))
            (fun x hx ↦ hM x (hsubo hx))
      _ = (M₂ / 24) * ∑ i : Fin P.n, P.stepLen i ^ 3 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ ≤ (M₂ / 24) * ((b - a) * P.meshSize ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_stepLen_pow_le P 2) (by linarith)
      _ = ((b - a) / 24) * P.meshSize ^ 2 * M₂ := by ring

/-- Uniform-mesh specialization of `midpoint_error_le`:
`|(∫ x in a..b, f x) - compositeMidpoint (uniformPartition1D a b N hab hN) f|` is at most
`((b - a)^3 / (24 N^2)) * M₂`. -/
theorem midpoint_error_le_uniform {a b M₂ : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    {f f' f'' : ℝ → ℝ} (hcont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ Ioo a b, |f'' x| ≤ M₂) :
    |(∫ x in a..b, f x) - compositeMidpoint (uniformPartition1D a b N hab hN) f| ≤
      ((b - a) ^ 3 / (24 * (N : ℝ) ^ 2)) * M₂ := by
  have h := midpoint_error_le (uniformPartition1D a b N hab hN) hcont hf hf' hM
  rw [uniformPartition1D_meshSize] at h
  exact h.trans_eq (by ring)

/-- **Sharp composite trapezoidal error bound** on an arbitrary 1D partition `P`:
if `f` is twice differentiable on `[a, b]` with integrable `f''` and `|f''| ≤ M₂`, then
`|(∫ x in a..b, f x) - compositeTrapezoid P f| ≤ ((b - a) / 12) * P.meshSize ^ 2 * M₂`. -/
theorem trapezoid_error_le {a b M₂ : ℝ} (P : Partition1D a b) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b)
    (hM : ∀ x ∈ Icc a b, |f'' x| ≤ M₂) :
    |(∫ x in a..b, f x) - compositeTrapezoid P f| ≤ ((b - a) / 12) * P.meshSize ^ 2 * M₂ := by
  have hM0 : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM a ⟨le_rfl, P.le_endpoints⟩)
  have hcont : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le P.le_endpoints]; exact fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  rw [P.integral_eq_sum hcont.intervalIntegrable, compositeTrapezoid_eq_sum_trapezoidalRule,
    ← Finset.sum_sub_distrib]
  calc |∑ i : Fin P.n, ((∫ x in P.left i..P.right i, f x) -
          intervalIntegral.trapezoidalRule f (P.left i) (P.right i))|
      ≤ ∑ i : Fin P.n, |(∫ x in P.left i..P.right i, f x) -
          intervalIntegral.trapezoidalRule f (P.left i) (P.right i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin P.n, M₂ * P.stepLen i ^ 3 / 12 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have huv : P.left i ≤ P.right i := (P.left_lt_right i).le
        have hsub : Icc (P.left i) (P.right i) ⊆ Icc a b := P.Icc_cell_subset_Icc i
        rw [Partition1D.stepLen_def]
        exact intervalIntegral.abs_integral_sub_trapezoidalRule_le huv
          (fun x hx ↦ hf x (hsub hx)) (fun x hx ↦ hf' x (hsub hx))
          (hf''.mono_set (by rw [uIcc_of_le huv, uIcc_of_le P.le_endpoints]; exact hsub))
          (fun x hx ↦ hM x (hsub hx))
    _ = (M₂ / 12) * ∑ i : Fin P.n, P.stepLen i ^ 3 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    _ ≤ (M₂ / 12) * ((b - a) * P.meshSize ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_stepLen_pow_le P 2) (by linarith)
    _ = ((b - a) / 12) * P.meshSize ^ 2 * M₂ := by ring

/-- Uniform-mesh specialization of `trapezoid_error_le`:
`|(∫ x in a..b, f x) - compositeTrapezoid (uniformPartition1D a b N hab hN) f|` is at most
`((b - a)^3 / (12 N^2)) * M₂`. -/
theorem trapezoid_error_le_uniform {a b M₂ : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b)
    (hM : ∀ x ∈ Icc a b, |f'' x| ≤ M₂) :
    |(∫ x in a..b, f x) - compositeTrapezoid (uniformPartition1D a b N hab hN) f| ≤
      ((b - a) ^ 3 / (12 * (N : ℝ) ^ 2)) * M₂ := by
  have h := trapezoid_error_le (uniformPartition1D a b N hab hN) hf hf' hf'' hM
  rw [uniformPartition1D_meshSize] at h
  exact h.trans_eq (by ring)

/-- **Convexity sign theorem (composite Hermite–Hadamard bracketing)**: for any convex
interval-integrable function `f` on `[a, b]` and any partition `P`,
`compositeMidpoint P f ≤ ∫ x in a..b, f x ≤ compositeTrapezoid P f`. -/
theorem compositeMidpoint_le_integral_le_compositeTrapezoid_of_convexOn {a b : ℝ}
    (P : Partition1D a b) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc a b) f)
    (hfi : IntervalIntegrable f volume a b) :
    compositeMidpoint P f ≤ ∫ x in a..b, f x ∧
      ∫ x in a..b, f x ≤ compositeTrapezoid P f := by
  rw [P.integral_eq_sum hfi, compositeMidpoint_real, compositeTrapezoid_def]
  have hpanel : ∀ i : Fin P.n,
      P.stepLen i * f (P.midpoint i) ≤ ∫ x in P.left i..P.right i, f x ∧
      ∫ x in P.left i..P.right i, f x ≤
        (P.stepLen i / 2) • (f (P.left i) + f (P.right i)) := fun i ↦ by
    have huv : P.left i ≤ P.right i := (P.left_lt_right i).le
    have hsub : Icc (P.left i) (P.right i) ⊆ Icc a b := P.Icc_cell_subset_Icc i
    have hhh := TauCeti.hermiteHadamard_scaled_bounds_of_intervalIntegrable huv
      (hf.subset hsub (convex_Icc _ _))
      (hfi.mono_set (by rw [uIcc_of_le huv, uIcc_of_le P.le_endpoints]; exact hsub))
    refine ⟨?_, ?_⟩
    · simpa only [Partition1D.stepLen_def, Partition1D.midpoint_def] using hhh.1
    · convert hhh.2 using 1
      simp only [Partition1D.stepLen_def, smul_eq_mul]; ring
  exact ⟨Finset.sum_le_sum fun i _ ↦ (hpanel i).1, Finset.sum_le_sum fun i _ ↦ (hpanel i).2⟩

/-- Continuous-integrand version of the composite Hermite–Hadamard bracketing theorem. -/
theorem compositeMidpoint_le_integral_le_compositeTrapezoid_of_continuousOn {a b : ℝ}
    (P : Partition1D a b) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc a b) f)
    (hfc : ContinuousOn f (Icc a b)) :
    compositeMidpoint P f ≤ ∫ x in a..b, f x ∧
      ∫ x in a..b, f x ≤ compositeTrapezoid P f :=
  compositeMidpoint_le_integral_le_compositeTrapezoid_of_convexOn P hf
    (by rw [← uIcc_of_le P.le_endpoints] at hfc; exact hfc.intervalIntegrable)

/-- **Sharp composite Simpson error bound** on an arbitrary 1D partition `P` in terms of panel
width `P.meshSize`: if `f` is continuous on `[a, b]` and `C⁴` on `(a, b)` with `|f⁽⁴⁾| ≤ M₄`,
then `|(∫ x in a..b, f x) - compositeSimpson P f| ≤ ((b - a) / 2880) * P.meshSize ^ 4 * M₄`. -/
theorem simpson_error_le {a b M₄ : ℝ} (P : Partition1D a b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : ContDiffOn ℝ 4 f (Ioo a b))
    (hM : ∀ x ∈ Ioo a b, |iteratedDeriv 4 f x| ≤ M₄) :
    |(∫ x in a..b, f x) - compositeSimpson P f| ≤ ((b - a) / 2880) * P.meshSize ^ 4 * M₄ := by
  by_cases hn : P.n = 0
  · have hab : a = b := P.eq_of_n_eq_zero hn
    subst hab
    simp [compositeSimpson_def, hn]
  · have hpos : 0 < P.n := Nat.pos_of_ne_zero hn
    have hi0 : Fin P.n := ⟨0, hpos⟩
    have hM0 : 0 ≤ M₄ := le_trans (abs_nonneg _)
      (hM (P.midpoint hi0) ⟨(P.left_mem_Icc hi0).1.trans_lt (P.midpoint_mem_Ioo hi0).1,
        (P.midpoint_mem_Ioo hi0).2.trans_le (P.right_mem_Icc hi0).2⟩)
    have hfi : IntervalIntegrable f volume a b := by
      rw [← uIcc_of_le P.le_endpoints] at hcont; exact hcont.intervalIntegrable
    rw [P.integral_eq_sum hfi, compositeSimpson_eq_sum_simpsonAvg, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin P.n, ((∫ x in P.left i..P.right i, f x) -
            P.stepLen i * Quadrature.simpsonAvg f (P.left i) (P.right i))|
        ≤ ∑ i : Fin P.n, |(∫ x in P.left i..P.right i, f x) -
            P.stepLen i * Quadrature.simpsonAvg f (P.left i) (P.right i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin P.n, P.stepLen i ^ 5 / 2880 * M₄ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsub : Icc (P.left i) (P.right i) ⊆ Icc a b := P.Icc_cell_subset_Icc i
          have hsubo : Ioo (P.left i) (P.right i) ⊆ Ioo a b := fun x hx ↦
            ⟨(P.left_mem_Icc i).1.trans_lt hx.1, hx.2.trans_le (P.right_mem_Icc i).2⟩
          rw [abs_sub_comm, Partition1D.stepLen_def]
          exact Quadrature.abs_mul_simpsonAvg_sub_integral_le_of_iteratedDeriv_four
            (P.left_lt_right i) (hcont.mono hsub) (hdiff.mono hsubo)
            (fun x hx ↦ hM x (hsubo hx))
      _ = (M₄ / 2880) * ∑ i : Fin P.n, P.stepLen i ^ 5 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ ≤ (M₄ / 2880) * ((b - a) * P.meshSize ^ 4) :=
          mul_le_mul_of_nonneg_left (sum_stepLen_pow_le P 4) (by linarith)
      _ = ((b - a) / 2880) * P.meshSize ^ 4 * M₄ := by ring

/-- Half-step (node-spacing `h = P.meshSize / 2`) form of `simpson_error_le`:
`|(∫ x in a..b, f x) - compositeSimpson P f| ≤ ((b - a) / 180) * (P.meshSize / 2) ^ 4 * M₄`. -/
theorem simpson_error_le_halfStep {a b M₄ : ℝ} (P : Partition1D a b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : ContDiffOn ℝ 4 f (Ioo a b))
    (hM : ∀ x ∈ Ioo a b, |iteratedDeriv 4 f x| ≤ M₄) :
    |(∫ x in a..b, f x) - compositeSimpson P f| ≤
      ((b - a) / 180) * (P.meshSize / 2) ^ 4 * M₄ :=
  (simpson_error_le P hcont hdiff hM).trans_eq (by ring)

/-- Uniform-mesh specialization of `simpson_error_le`:
`|(∫ x in a..b, f x) - compositeSimpson (uniformPartition1D a b N hab hN) f|` is at most
`((b - a)^5 / (2880 N^4)) * M₄`. -/
theorem simpson_error_le_uniform {a b M₄ : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : ContDiffOn ℝ 4 f (Ioo a b))
    (hM : ∀ x ∈ Ioo a b, |iteratedDeriv 4 f x| ≤ M₄) :
    |(∫ x in a..b, f x) - compositeSimpson (uniformPartition1D a b N hab hN) f| ≤
      ((b - a) ^ 5 / (2880 * (N : ℝ) ^ 4)) * M₄ := by
  have h := simpson_error_le (uniformPartition1D a b N hab hN) hcont hdiff hM
  rw [uniformPartition1D_meshSize] at h
  exact h.trans_eq (by ring)

/-- Peano-kernel version of the composite Simpson error bound requiring only four `HasDerivAt`
steps and an integrable fourth derivative on `[a, b]`. -/
theorem simpson_error_le_of_hasDerivAt {a b M₄ : ℝ} (P : Partition1D a b)
    {f f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ∀ x ∈ Icc a b, HasDerivAt f₂ (f₃ x) x)
    (hf₃ : ∀ x ∈ Icc a b, HasDerivAt f₃ (f₄ x) x)
    (hf₄ : IntervalIntegrable f₄ volume a b)
    (hM : ∀ x ∈ Icc a b, |f₄ x| ≤ M₄) :
    |(∫ x in a..b, f x) - compositeSimpson P f| ≤ ((b - a) / 2880) * P.meshSize ^ 4 * M₄ := by
  have hM0 : 0 ≤ M₄ := le_trans (abs_nonneg _) (hM a ⟨le_rfl, P.le_endpoints⟩)
  rw [compositeSimpson_peano P hf hf₁ hf₂ hf₃ hf₄]
  calc |∑ i : Fin P.n, ∫ t in P.left i..P.right i,
          simpsonPeanoKernel (P.left i) (P.right i) t * f₄ t|
      ≤ ∑ i : Fin P.n, |∫ t in P.left i..P.right i,
          simpsonPeanoKernel (P.left i) (P.right i) t * f₄ t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin P.n, P.stepLen i ^ 5 / 2880 * M₄ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have huv : P.left i ≤ P.right i := (P.left_lt_right i).le
        have hsub : Icc (P.left i) (P.right i) ⊆ Icc a b := P.Icc_cell_subset_Icc i
        have hf₄_i : IntervalIntegrable f₄ volume (P.left i) (P.right i) :=
          hf₄.mono_set (by rw [uIcc_of_le huv, uIcc_of_le P.le_endpoints]; exact hsub)
        have hKint : IntervalIntegrable
            (fun t ↦ simpsonPeanoKernel (P.left i) (P.right i) t * f₄ t)
            volume (P.left i) (P.right i) :=
          hf₄_i.continuousOn_mul
            (continuous_simpsonPeanoKernel (P.left i) (P.right i)).continuousOn
        have h1 : |∫ t in P.left i..P.right i,
            simpsonPeanoKernel (P.left i) (P.right i) t * f₄ t| ≤
            ∫ t in P.left i..P.right i,
              |simpsonPeanoKernel (P.left i) (P.right i) t * f₄ t| :=
          intervalIntegral.abs_integral_le_integral_abs huv
        have h2 : ∫ t in P.left i..P.right i,
              |simpsonPeanoKernel (P.left i) (P.right i) t * f₄ t| ≤
            ∫ t in P.left i..P.right i,
              (-simpsonPeanoKernel (P.left i) (P.right i) t) * M₄ := by
          refine intervalIntegral.integral_mono_on huv hKint.abs
            (((continuous_simpsonPeanoKernel _ _).neg.mul continuous_const).intervalIntegrable _ _)
            fun t ht ↦ ?_
          rw [abs_mul, abs_of_nonpos (simpsonPeanoKernel_nonpos ht)]
          exact mul_le_mul_of_nonneg_left (hM t (hsub ht))
            (neg_nonneg.mpr (simpsonPeanoKernel_nonpos ht))
        refine (h1.trans h2).trans_eq ?_
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
          integral_simpsonPeanoKernel huv, Partition1D.stepLen_def]
        ring
    _ = (M₄ / 2880) * ∑ i : Fin P.n, P.stepLen i ^ 5 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    _ ≤ (M₄ / 2880) * ((b - a) * P.meshSize ^ 4) :=
        mul_le_mul_of_nonneg_left (sum_stepLen_pow_le P 4) (by linarith)
    _ = ((b - a) / 2880) * P.meshSize ^ 4 * M₄ := by ring

/-! ### Section 5: General Composite Unit Rules and Composite Gauss–Legendre Quadrature -/

/-- The composite quadrature rule obtained by applying a reference `Quadrature.UnitRule m` on
every subinterval `[P.left i, P.right i]` of a 1D partition `P`. -/
def compositeUnitRule {a b : ℝ} {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Quadrature.UnitRule m) (P : Partition1D a b) (f : ℝ → E) : E :=
  ∑ i : Fin P.n, Q.evalInterval (P.left i) (P.stepLen i) f

theorem compositeUnitRule_def {a b : ℝ} {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Quadrature.UnitRule m) (P : Partition1D a b) (f : ℝ → E) :
    compositeUnitRule Q P f = ∑ i : Fin P.n, Q.evalInterval (P.left i) (P.stepLen i) f := by rfl

@[simp]
theorem compositeUnitRule_zero {a b : ℝ} {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Quadrature.UnitRule m) (P : Partition1D a b) :
    compositeUnitRule Q P (fun _ ↦ (0 : E)) = 0 := by
  simp [compositeUnitRule_def]

theorem compositeUnitRule_add {a b : ℝ} {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Quadrature.UnitRule m) (P : Partition1D a b) (f g : ℝ → E) :
    compositeUnitRule Q P (fun x ↦ f x + g x) =
      compositeUnitRule Q P f + compositeUnitRule Q P g := by
  simp only [compositeUnitRule_def, Quadrature.UnitRule.evalInterval_add, Finset.sum_add_distrib]

theorem compositeUnitRule_smul {a b : ℝ} {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Quadrature.UnitRule m) (P : Partition1D a b) (c : ℝ) (f : ℝ → E) :
    compositeUnitRule Q P (fun x ↦ c • f x) = c • compositeUnitRule Q P f := by
  simp only [compositeUnitRule_def, Quadrature.UnitRule.evalInterval_smul, Finset.smul_sum]

theorem compositeUnitRule_const {a b : ℝ} {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Q : Quadrature.UnitRule m} (hsum : ∑ j : Fin m, Q.weights j = 1)
    (P : Partition1D a b) (c : E) :
    compositeUnitRule Q P (fun _ ↦ c) = (b - a) • c := by
  simp only [compositeUnitRule_def, Quadrature.UnitRule.evalInterval_eq_smul_eval,
    Quadrature.UnitRule.eval_const, hsum, one_smul]
  rw [← Finset.sum_smul, P.sum_stepLen]

/-- A composite rule built from a unit rule exact of degree `d` is exact on all polynomials of
degree `≤ d`. -/
theorem compositeUnitRule_poly_exact {a b : ℝ} {m d : ℕ} {Q : Quadrature.UnitRule m}
    (hQ : Q.IsExactOfDegree d) (P : Partition1D a b) {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    compositeUnitRule Q P (fun x ↦ p.eval x) = ∫ x in a..b, p.eval x := by
  rw [P.integral_eq_sum (p.continuous.intervalIntegrable a b), compositeUnitRule_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hQ.evalInterval_poly (P.left i) (P.stepLen i) hp, Partition1D.stepLen_def, add_sub_cancel]

/-- The composite `(M + 1)`-point Gauss–Legendre quadrature rule on a 1D interval partition `P`. -/
def compositeGaussLegendre {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (P : Partition1D a b) (f : ℝ → E) : E :=
  compositeUnitRule (Quadrature.gaussLegendreUnitRule M) P f

/-- The `j`-th Gauss–Legendre quadrature node on the `i`-th panel `[P.left i, P.right i]`. -/
def gaussLegendrePanelNode {a b : ℝ} (M : ℕ) (P : Partition1D a b)
    (i : Fin P.n) (j : Fin (M + 1)) : ℝ :=
  P.left i + P.stepLen i * Quadrature.gaussLegendreUnitNodes M j

theorem compositeGaussLegendre_def {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (P : Partition1D a b) (f : ℝ → E) :
    compositeGaussLegendre M P f =
      ∑ i : Fin P.n, (Quadrature.gaussLegendreUnitRule M).evalInterval (P.left i) (P.stepLen i) f :=
  by rfl

theorem gaussLegendrePanelNode_def {a b : ℝ} (M : ℕ) (P : Partition1D a b)
    (i : Fin P.n) (j : Fin (M + 1)) :
    gaussLegendrePanelNode M P i j =
      P.left i + P.stepLen i * Quadrature.gaussLegendreUnitNodes M j := by rfl

theorem gaussLegendrePanelNode_strictMono {a b : ℝ} (M : ℕ) (P : Partition1D a b)
    (i : Fin P.n) : StrictMono (gaussLegendrePanelNode M P i) := by
  intro j k hjk
  simp only [gaussLegendrePanelNode_def]
  exact add_lt_add_right
    (mul_lt_mul_of_pos_left (Quadrature.strictMono_gaussLegendreUnitNodes M hjk)
      (P.stepLen_pos i)) _

theorem gaussLegendrePanelNode_mem_Ioo {a b : ℝ} (M : ℕ) (P : Partition1D a b)
    (i : Fin P.n) (j : Fin (M + 1)) :
    gaussLegendrePanelNode M P i j ∈ Ioo (P.left i) (P.right i) := by
  have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo M j
  have hpos := P.stepLen_pos i
  rw [gaussLegendrePanelNode_def]
  refine ⟨by nlinarith [hmem.1], ?_⟩
  rw [Partition1D.stepLen_def]
  nlinarith [hmem.2, P.left_lt_right i]

theorem gaussLegendre_weights_pos (M : ℕ) (j : Fin (M + 1)) :
    0 < (Quadrature.gaussLegendreUnitRule M).weights j :=
  (Quadrature.isPositive_gaussLegendreUnitRule M) j

theorem gaussLegendre_sum_weights (M : ℕ) :
    ∑ j : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights j = 1 :=
  (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).sum_weights

@[simp]
theorem compositeGaussLegendre_const {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (P : Partition1D a b) (c : E) :
    compositeGaussLegendre M P (fun _ ↦ c) = (b - a) • c :=
  compositeUnitRule_const (gaussLegendre_sum_weights M) P c

/-- The 1-point (`M = 0`) composite Gauss–Legendre rule coincides with `compositeMidpoint`. -/
theorem compositeGaussLegendre_zero_eq_compositeMidpoint {a b : ℝ} {E : Type*}
    [AddCommMonoid E] [Module ℝ E] (P : Partition1D a b) (f : ℝ → E) :
    compositeGaussLegendre 0 P f = compositeMidpoint P f := by
  simp only [compositeGaussLegendre_def, compositeMidpoint_def,
    Quadrature.UnitRule.evalInterval_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_one, Quadrature.gaussLegendreUnitRule_zero_weights_zero, one_smul,
    Quadrature.gaussLegendreUnitRule_nodes, Quadrature.gaussLegendreUnitNodes_zero_zero,
    Partition1D.midpoint_def, Partition1D.stepLen_def]
  congr 2; ring

/-- The composite `(M + 1)`-point Gauss–Legendre rule is exact on all polynomials of degree
`≤ 2 * M + 1`. -/
theorem compositeGaussLegendre_poly_exact {a b : ℝ} (M : ℕ) (P : Partition1D a b) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * M + 1) :
    compositeGaussLegendre M P (fun x ↦ p.eval x) = ∫ x in a..b, p.eval x :=
  compositeUnitRule_poly_exact (Quadrature.isExactOfDegree_gaussLegendreUnitRule M) P hp

/-- Affine scaling of the squared nodal polynomial integral from `[0, 1]` to `[u, v]`:
`∫ t in u..v, (nodal (u + (v - u) ξ)).eval t ^ 2` equals
`(v - u)^(2M + 3) ∫ τ in 0..1, (nodal ξ).eval τ ^ 2`. -/
theorem integral_nodal_sq_affine {M : ℕ} (ξ : Fin (M + 1) → ℝ) {u v : ℝ} (huv : u < v) :
    ∫ t in u..v,
        (Lagrange.nodal Finset.univ (fun j ↦ u + (v - u) * ξ j)).eval t ^ 2 =
      (v - u) ^ (2 * M + 3) *
        ∫ τ in (0 : ℝ)..1, (Lagrange.nodal Finset.univ ξ).eval τ ^ 2 := by
  set h : ℝ := v - u with hh
  have hpos : 0 < h := sub_pos.mpr huv
  have heval : ∀ τ : ℝ,
      (Lagrange.nodal Finset.univ (fun j ↦ u + h * ξ j)).eval (u + h * τ) =
        h ^ (M + 1) * (Lagrange.nodal Finset.univ ξ).eval τ := fun τ ↦ by
    simp only [Lagrange.eval_nodal]
    calc ∏ j : Fin (M + 1), (u + h * τ - (u + h * ξ j))
        = ∏ j : Fin (M + 1), (h * (τ - ξ j)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_; ring
      _ = (∏ _ : Fin (M + 1), h) * ∏ j : Fin (M + 1), (τ - ξ j) := Finset.prod_mul_distrib
      _ = h ^ (M + 1) * ∏ j : Fin (M + 1), (τ - ξ j) := by simp
  have hchg : ∫ t in u..v,
      (Lagrange.nodal Finset.univ (fun j ↦ u + h * ξ j)).eval t ^ 2 =
      h * ∫ τ in (0 : ℝ)..1,
        (Lagrange.nodal Finset.univ (fun j ↦ u + h * ξ j)).eval (u + h * τ) ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun t ↦ (Lagrange.nodal Finset.univ (fun j ↦ u + h * ξ j)).eval t ^ 2)
      (a := (0 : ℝ)) (b := 1) (c := h) (d := u) hpos.ne'
    simp only [mul_zero, zero_add, mul_one, show h + u = v by rw [hh]; ring, smul_eq_mul] at hcomp
    have h1 : ∀ τ : ℝ, h * τ + u = u + h * τ := fun τ ↦ add_comm _ _
    simp_rw [h1] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [hchg]
  simp_rw [heval, mul_pow, ← pow_mul, intervalIntegral.integral_const_mul]
  rw [← mul_assoc]
  congr 1
  have hexp : 2 * M + 3 = 1 + (M + 1) * 2 := by omega
  rw [hexp, pow_add, pow_one]

/-- **Single-panel `(M + 1)`-point Gauss–Legendre error bound** via Hermite interpolation:
for `u < v` with `[u, v] ⊆ U` (open convex), `f ∈ C^{2M+2}(U)`, and `|f^{(2M+2)}| ≤ B` on `[u, v]`,
`|(∫ t in u..v, f t) - Q_GL(f)| ≤ (B / (2M + 2)!) * ∫ t in u..v, π_{M,u,v}(t)^2 dt`. -/
theorem gaussLegendre_panel_error_le {M : ℕ} {u v B : ℝ} (huv : u < v)
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hIcc : Icc u v ⊆ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * M + 2) f U)
    (hB : ∀ ξ ∈ Icc u v, |iteratedDeriv (2 * M + 2) f ξ| ≤ B) :
    |(∫ t in u..v, f t) -
        (Quadrature.gaussLegendreUnitRule M).evalInterval u (v - u) f| ≤
      (B / ((2 * M + 2).factorial : ℝ)) *
        ∫ t in u..v,
          (Lagrange.nodal Finset.univ
            (fun j ↦ u + (v - u) * Quadrature.gaussLegendreUnitNodes M j)).eval t ^ 2 := by
  set x : Fin (M + 1) → ℝ := fun j ↦ u + (v - u) * Quadrature.gaussLegendreUnitNodes M j
  have hx : StrictMono x := fun j k hjk ↦ add_lt_add_right
    (mul_lt_mul_of_pos_left (Quadrature.strictMono_gaussLegendreUnitNodes M hjk)
      (sub_pos.mpr huv)) _
  have hx_mem : ∀ j, x j ∈ Ioo u v := fun j ↦ by
    have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo M j
    refine ⟨by nlinarith [hmem.1, huv], by nlinarith [hmem.2, huv]⟩
  set H : ℝ[X] := Lagrange.hermiteInterpolant x (f ∘ x) (deriv f ∘ x)
  have hHdeg : H.natDegree ≤ 2 * M + 1 := Lagrange.natDegree_hermiteInterpolant_le x _ _
  have hHeval : ∀ j, H.eval (x j) = f (x j) := fun j ↦
    Lagrange.eval_hermiteInterpolant_at_node hx.injective (f ∘ x) (deriv f ∘ x) j
  have hQeq : (Quadrature.gaussLegendreUnitRule M).evalInterval u (v - u) f =
      ∫ t in u..v, H.eval t := by
    rw [Quadrature.UnitRule.evalInterval_congr (Quadrature.gaussLegendreUnitRule M) u (v - u)
      (g := fun t ↦ H.eval t) (fun j ↦ by
        rw [Quadrature.gaussLegendreUnitRule_nodes]; exact (hHeval j).symm)]
    have hex := (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).evalInterval_poly u (v - u)
      hHdeg
    rwa [add_sub_cancel] at hex
  have hf_int : IntervalIntegrable f volume u v :=
    ((hf.continuousOn.mono hIcc).mono (by rw [uIcc_of_le huv.le])).intervalIntegrable
  have hH_int : IntervalIntegrable (fun t ↦ H.eval t) volume u v :=
    H.continuous.intervalIntegrable u v
  rw [hQeq, ← intervalIntegral.integral_sub hf_int hH_int]
  refine (intervalIntegral.abs_integral_le_integral_abs huv.le).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on huv.le (hf_int.sub hH_int).abs
    ((continuous_const.mul ((Lagrange.nodal Finset.univ x).continuous.pow 2)).intervalIntegrable
      u v) fun t ht ↦ ?_
  obtain ⟨ξ, hξ, hrem⟩ := Lagrange.exists_hermite_interp_error_eq_Icc hx hU_open hU_conv
    (fun k ↦ hIcc (Ioo_subset_Icc_self (hx_mem k))) hf (hIcc ht)
  have hξ_Icc : ξ ∈ Icc u v :=
    ⟨le_trans (le_min (hx_mem 0).1.le ht.1) hξ.1,
      le_trans hξ.2 (max_le (hx_mem (Fin.last M)).2.le ht.2)⟩
  have hfac : |((2 * M + 2).factorial : ℝ)| = ((2 * M + 2).factorial : ℝ) :=
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hprod : ∏ k : Fin (M + 1), (t - x k) ^ 2 = (Lagrange.nodal Finset.univ x).eval t ^ 2 := by
    rw [Lagrange.eval_nodal, Finset.prod_pow]
  have hsq_abs : |(Lagrange.nodal Finset.univ x).eval t ^ 2| =
      (Lagrange.nodal Finset.univ x).eval t ^ 2 := abs_of_nonneg (sq_nonneg _)
  rw [hrem, hprod, abs_mul, abs_div, hfac, hsq_abs]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hB ξ hξ_Icc) (Nat.cast_nonneg _)) (sq_nonneg _)

/-- **Composite `(M + 1)`-point Gauss–Legendre error bound** as a sum of squared nodal integrals
`(B / (2M + 2)!) ∑ i, ∫_{u_i}^{v_i} π_{M, i}(t)^2 dt`. -/
theorem gaussLegendre_error_le_sum_nodal {a b B : ℝ} (M : ℕ) (P : Partition1D a b)
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hIcc : Icc a b ⊆ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * M + 2) f U)
    (hB : ∀ ξ ∈ Icc a b, |iteratedDeriv (2 * M + 2) f ξ| ≤ B) :
    |(∫ x in a..b, f x) - compositeGaussLegendre M P f| ≤
      (B / ((2 * M + 2).factorial : ℝ)) *
        ∑ i : Fin P.n,
          ∫ t in P.left i..P.right i,
            (Lagrange.nodal Finset.univ (gaussLegendrePanelNode M P i)).eval t ^ 2 := by
  have hf_int : IntervalIntegrable f volume a b :=
    ((hf.continuousOn.mono hIcc).mono (by rw [uIcc_of_le P.le_endpoints])).intervalIntegrable
  rw [P.integral_eq_sum hf_int, compositeGaussLegendre_def, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  calc |∑ i : Fin P.n, ((∫ t in P.left i..P.right i, f t) -
          (Quadrature.gaussLegendreUnitRule M).evalInterval (P.left i) (P.stepLen i) f)|
      ≤ ∑ i : Fin P.n, |(∫ t in P.left i..P.right i, f t) -
          (Quadrature.gaussLegendreUnitRule M).evalInterval (P.left i) (P.stepLen i) f| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin P.n, (B / ((2 * M + 2).factorial : ℝ)) *
          ∫ t in P.left i..P.right i,
            (Lagrange.nodal Finset.univ (gaussLegendrePanelNode M P i)).eval t ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsub : Icc (P.left i) (P.right i) ⊆ Icc a b := P.Icc_cell_subset_Icc i
        have hpanel := gaussLegendre_panel_error_le (M := M) (P.left_lt_right i) hU_open hU_conv
          (hsub.trans hIcc) hf (fun ξ hξ ↦ hB ξ (hsub hξ))
        have hnode : gaussLegendrePanelNode M P i =
            fun j ↦ P.left i + (P.right i - P.left i) * Quadrature.gaussLegendreUnitNodes M j :=
          funext fun j ↦ by rw [gaussLegendrePanelNode_def, Partition1D.stepLen_def]
        rw [Partition1D.stepLen_def, hnode]
        exact hpanel

/-- **Composite `2(M + 1)`-th order Gauss–Legendre error bound** in terms of `P.meshSize`:
`|(∫ x in a..b, f x) - compositeGaussLegendre M P f|` is bounded by
`((b - a) h^{2M+2} / (2M+2)!) * (∫_0^1 π_M(τ)^2 dτ) * B`. -/
theorem gaussLegendre_error_le {a b B : ℝ} (M : ℕ) (P : Partition1D a b)
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hIcc : Icc a b ⊆ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * M + 2) f U)
    (hB : ∀ ξ ∈ Icc a b, |iteratedDeriv (2 * M + 2) f ξ| ≤ B) :
    |(∫ x in a..b, f x) - compositeGaussLegendre M P f| ≤
      ((b - a) * P.meshSize ^ (2 * M + 2) / ((2 * M + 2).factorial : ℝ)) *
        (∫ τ in (0 : ℝ)..1,
          (Lagrange.nodal Finset.univ (Quadrature.gaussLegendreUnitNodes M)).eval τ ^ 2) * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB a ⟨le_rfl, P.le_endpoints⟩)
  have hI0 : 0 ≤ ∫ τ in (0 : ℝ)..1,
      (Lagrange.nodal Finset.univ (Quadrature.gaussLegendreUnitNodes M)).eval τ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  refine (gaussLegendre_error_le_sum_nodal M P hU_open hU_conv hIcc hf hB).trans ?_
  have hscale : ∑ i : Fin P.n,
      ∫ t in P.left i..P.right i,
        (Lagrange.nodal Finset.univ (gaussLegendrePanelNode M P i)).eval t ^ 2 =
      (∑ i : Fin P.n, P.stepLen i ^ (2 * M + 3)) *
        ∫ τ in (0 : ℝ)..1,
          (Lagrange.nodal Finset.univ (Quadrature.gaussLegendreUnitNodes M)).eval τ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := integral_nodal_sq_affine (Quadrature.gaussLegendreUnitNodes M) (P.left_lt_right i)
    have hnode : gaussLegendrePanelNode M P i =
        fun j ↦ P.left i + (P.right i - P.left i) * Quadrature.gaussLegendreUnitNodes M j :=
      funext fun j ↦ by rw [gaussLegendrePanelNode_def, Partition1D.stepLen_def]
    rw [Partition1D.stepLen_def, hnode]
    exact h
  rw [hscale]
  have hpow := sum_stepLen_pow_le P (2 * M + 2)
  have h1 : (B / ((2 * M + 2).factorial : ℝ)) *
      ((∑ i : Fin P.n, P.stepLen i ^ (2 * M + 3)) *
        ∫ τ in (0 : ℝ)..1,
          (Lagrange.nodal Finset.univ (Quadrature.gaussLegendreUnitNodes M)).eval τ ^ 2) ≤
      (B / ((2 * M + 2).factorial : ℝ)) *
      (((b - a) * P.meshSize ^ (2 * M + 2)) *
        ∫ τ in (0 : ℝ)..1,
          (Lagrange.nodal Finset.univ (Quadrature.gaussLegendreUnitNodes M)).eval τ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hI0)
      (div_nonneg hB0 (Nat.cast_nonneg _))
  exact h1.trans_eq (by ring)

/-- Global `ContDiff ℝ (2 * M + 2) f` version of `gaussLegendre_error_le`. -/
theorem gaussLegendre_error_le_of_contDiff {a b B : ℝ} (M : ℕ) (P : Partition1D a b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * M + 2) f)
    (hB : ∀ ξ ∈ Icc a b, |iteratedDeriv (2 * M + 2) f ξ| ≤ B) :
    |(∫ x in a..b, f x) - compositeGaussLegendre M P f| ≤
      ((b - a) * P.meshSize ^ (2 * M + 2) / ((2 * M + 2).factorial : ℝ)) *
        (∫ τ in (0 : ℝ)..1,
          (Lagrange.nodal Finset.univ (Quadrature.gaussLegendreUnitNodes M)).eval τ ^ 2) * B :=
  gaussLegendre_error_le M P isOpen_univ convex_univ (subset_univ _) hf.contDiffOn hB

@[simp]
theorem compositeGaussLegendre_single {a b : ℝ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (hab : a < b) (f : ℝ → E) :
    compositeGaussLegendre M (Partition1D.single hab) f =
      (Quadrature.gaussLegendreUnitRule M).evalInterval a (b - a) f := by
  rw [compositeGaussLegendre_def]
  have h : ∀ i : Fin (Partition1D.single hab).n,
      (Quadrature.gaussLegendreUnitRule M).evalInterval
        ((Partition1D.single hab).left i) ((Partition1D.single hab).stepLen i) f =
        (Quadrature.gaussLegendreUnitRule M).evalInterval a (b - a) f := fun i ↦ by
    rw [Partition1D.single_left, Partition1D.single_stepLen]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Partition1D.single_n, one_smul]

/-! ### Section 6: Concrete Non-Degenerate Witnesses and Sharpness Results -/

/-- Exactness of the error constant `1 / 24` in `midpoint_error_le` on `f(x) = x^2` over a uniform
`N`-panel partition of `[0, 1]` (`f'' = 2`, error `= 1 / (12 N^2)`). -/
theorem midpoint_error_sharp_sq {N : ℕ} (hN : 0 < N) :
    (∫ x in (0 : ℝ)..1, x ^ 2) -
      compositeMidpoint (uniformPartition1D 0 1 N (by norm_num : (0 : ℝ) < 1) hN)
        (fun x ↦ x ^ 2) =
      1 / (12 * (N : ℝ) ^ 2) := by
  have hpeano := compositeMidpoint_peano
    (uniformPartition1D 0 1 N (by norm_num : (0 : ℝ) < 1) hN)
    (f := fun x ↦ x ^ 2) (f' := fun x ↦ 2 * x) (f'' := fun _ ↦ 2)
    (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
    (fun x _ ↦ by simpa using (hasDerivAt_id' x).const_mul (2 : ℝ))
    intervalIntegrable_const
  rw [hpeano]
  have hterm : ∀ i : Fin (uniformPartition1D 0 1 N (by norm_num : (0 : ℝ) < 1) hN).n,
      ∫ t in (uniformPartition1D 0 1 N (by norm_num : (0 : ℝ) < 1) hN).left i..
          (uniformPartition1D 0 1 N (by norm_num : (0 : ℝ) < 1) hN).right i,
        PaperLib.Quadrature.midpointPeanoKernel
          ((uniformPartition1D 0 1 N (by norm_num : (0 : ℝ) < 1) hN).left i)
          ((uniformPartition1D 0 1 N (by norm_num : (0 : ℝ) < 1) hN).right i) t * 2 =
        1 / (12 * (N : ℝ) ^ 3) := fun i ↦ by
    rw [intervalIntegral.integral_mul_const,
      PaperLib.Quadrature.integral_midpointPeanoKernel
        ((uniformPartition1D 0 1 N (by norm_num : (0 : ℝ) < 1) hN).left_lt_right i).le]
    have hstep := uniformPartition1D_stepLen 0 1 N (by norm_num : (0 : ℝ) < 1) hN i
    rw [Partition1D.stepLen_def] at hstep
    rw [hstep]; ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    uniformPartition1D_n 0 1 N (by norm_num : (0 : ℝ) < 1) hN, nsmul_eq_mul]
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

/-- Exactness of the error constant `1 / 12` in `trapezoid_error_le` on `f(x) = x^2` over a uniform
`N`-panel partition of `[0, 1]` (`f'' = 2`, error `= -1 / (6 N^2)`). -/
theorem trapezoid_error_sharp_sq {N : ℕ} (hN : 0 < N) :
    (∫ x in (0 : ℝ)..1, x ^ 2) -
      compositeTrapezoid (uniformPartition1D 0 1 N (by norm_num : (0 : ℝ) < 1) hN)
        (fun x ↦ x ^ 2) =
      -(1 / (6 * (N : ℝ) ^ 2)) := by
  rw [compositeTrapezoid_uniform]
  exact intervalIntegral.integral_sub_compositeTrapezoidal_sq_unit hN.ne'

/-- Exactness of the error constant `1 / 2880` in `simpson_error_le` on `f(x) = x^4` over `[0, 1]`
(`f⁽⁴⁾ = 24`, error `= -1 / 120 = -(1 / 2880) * 24`). -/
theorem simpson_error_sharp_pow_four :
    (∫ x in (0 : ℝ)..1, x ^ 4) -
      compositeSimpson (Partition1D.single (by norm_num : (0 : ℝ) < 1)) (fun x ↦ x ^ 4) =
      -(1 / 120) := by
  rw [compositeSimpson_single, integral_pow]
  norm_num

/-- Non-degenerate 2-point Gauss–Legendre witness: exact on `x^3` over `nonUniformPartitionWitness`
(`∫_0^3 x^3 dx = 81 / 4`), while on `x^4` over `[0, 1]` the single-panel rule equals `7 / 36`
(error `1 / 180`), showing degree `2 * 1 + 1 = 3` is sharp. -/
theorem compositeGaussLegendre_one_witness :
    compositeGaussLegendre 1 nonUniformPartitionWitness (fun x ↦ x ^ 3) = 81 / 4 ∧
    compositeGaussLegendre 1 (Partition1D.single (by norm_num : (0 : ℝ) < 1)) (fun x ↦ x ^ 4) =
      7 / 36 := by
  constructor
  · have h := compositeGaussLegendre_poly_exact 1 nonUniformPartitionWitness
      (p := (Polynomial.X : ℝ[X]) ^ 3) (by simp)
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
    rw [h, integral_pow]
    norm_num
  · rw [compositeGaussLegendre_single, Quadrature.UnitRule.evalInterval_apply, Fin.sum_univ_two,
      Quadrature.gaussLegendreUnitRule_nodes,
      Quadrature.gaussLegendreUnitRule_one_weights_zero,
      Quadrature.gaussLegendreUnitRule_one_weights_one,
      Quadrature.gaussLegendreUnitNodes_one_zero, Quadrature.gaussLegendreUnitNodes_one_one]
    simp only [sub_zero, zero_add, one_mul, smul_eq_mul]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    nlinarith [sq_nonneg (Real.sqrt 3 ^ 2 - 3)]

end

end

end NumericalAnalysis.IntervalMesh
