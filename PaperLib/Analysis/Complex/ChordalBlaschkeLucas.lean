module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Riemann Sphere Chordal Metric, Finite Blaschke Products, and the Gauss–Lucas Theorem

This module develops three classical pillars of geometric complex analysis over `ℂ` and its
one-point compactification `OnePoint ℂ` under `PaperLib.Analysis.Complex.ChordalBlaschkeLucas`,
proved entirely from standard Lean axioms: the chordal metric and `PSU(2)` invariance on the
Riemann sphere, finite Blaschke products on the unit disk, and the Gauss–Lucas theorem on critical
points of complex polynomials.

## Main definitions

* `invStereographic`: inverse stereographic projection from `OnePoint ℂ` to `Fin 3 → ℝ`.
* `riemannSphereChordalDist`: closed-form chordal distance on `OnePoint ℂ`.
* `su2Mobius`: unitary Möbius transformation (`PSU(2)` action) on `OnePoint ℂ`.
* `blaschkeFactor`, `finiteBlaschkeProduct`, `blaschkeFiberPoly`: single Blaschke factors, finite
  Blaschke products of degree `d`, and the algebraic fiber polynomial `P_w`.

## Main results

* `invStereographic_bijective_unitSphere`, `riemannSphereChordalDist_ptolemy`,
  `chordalDist_isMetric_su2Invariant`: stereographic bijection onto `S²`, metric axioms, Ptolemy's
  inequality, and `PSU(2)` chordal isometry invariance.
* `finiteBlaschkeProduct_proper`, `finiteBlaschkeProduct_boundaryUnimodular_degree`: boundary
  unimodularity on `S¹`, quantitative properness, and exact multiplicity-counted degree-`d`
  covering of the open unit disk.
* `polynomial_derivative_div_eval_eq_sum_inv_sub_roots`,
  `gaussLucas_explicit_convexCombination`, `gaussLucas_criticalPoints_in_convexHullZeros`:
  logarithmic-derivative partial-fraction identity, explicit convex-combination weights, and the
  Gauss–Lucas theorem with closed-ball and half-plane corollaries.

## References

* M. S. Klamkin and A. Meir, *Ptolemy's inequality, chordal metric, multiplicative metric*,
  Pacific J. Math. 101 (1982), 389–392, DOI `10.2140/pjm.1982.101.389`.
* T. M. Apostol, *Ptolemy's Inequality and the Chordal Metric*, Math. Mag. 40 (1967), 233–235,
  DOI `10.1080/0025570x.1967.11975804`.
* A. F. Beardon, *The Geometry of Discrete Groups*, GTM 91, Springer-Verlag, 1983,
  DOI `10.1007/978-1-4612-1146-4`.
* S. R. Garcia, J. Mashreghi, and W. T. Ross, *Finite Blaschke Products and Their Connections*,
  Springer, 2018, DOI `10.1007/978-3-319-78247-8`.
* M. Marden, *Geometry of Polynomials*, Math. Surveys 3, AMS, 1949, DOI `10.1090/surv/003`.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, ISBN `0-07-100276-6`.
-/

public section

namespace PaperLib.Analysis.Complex.ChordalBlaschkeLucas

open scoped ComplexConjugate

/-! ### Part 1: Inverse Stereographic Projection, Chordal Metric, and `PSU(2)` Invariance -/

/-- Inverse stereographic projection from the Riemann sphere `OnePoint ℂ` to `ℝ³`, mapping
`z : ℂ` to `(1 + ‖z‖^2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖^2 - 1]` and `OnePoint.infty` to the north
pole `![0, 0, 1]`. -/
noncomputable def invStereographic : OnePoint ℂ → (Fin 3 → ℝ)
  | (z : ℂ) => (1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1]
  | OnePoint.infty => ![0, 0, 1]

/-- Evaluation of `invStereographic` on a finite complex number. -/
@[simp]
theorem invStereographic_coe (z : ℂ) :
    invStereographic (z : OnePoint ℂ) =
      (1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1] := by
  unfold invStereographic
  rfl

/-- Evaluation of `invStereographic` at infinity. -/
@[simp]
theorem invStereographic_infty :
    invStereographic (OnePoint.infty : OnePoint ℂ) = ![0, 0, 1] := by
  unfold invStereographic
  rfl

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma one_add_norm_sq_pos (z : ℂ) : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by
  positivity

/-- Every image point of `invStereographic` lies on the unit sphere `S² ⊂ ℝ³`. -/
theorem invStereographic_norm_sq (p : OnePoint ℂ) :
    (invStereographic p 0) ^ 2 + (invStereographic p 1) ^ 2 +
      (invStereographic p 2) ^ 2 = 1 := by
  cases p with
  | infty => simp
  | coe z =>
    have hpos : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := (one_add_norm_sq_pos z).ne'
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := complex_norm_sq_eq z
    simp only [invStereographic_coe, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hpos]
    rw [hnorm]
    ring

private lemma invStereographic_coe_two_lt_one (z : ℂ) :
    invStereographic (z : OnePoint ℂ) 2 < 1 := by
  have hz : (0 : ℝ) < 1 + ‖z‖ ^ 2 := one_add_norm_sq_pos z
  simp only [invStereographic_coe, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  rw [inv_mul_eq_div, div_lt_one hz]
  linarith

/-- `invStereographic` is a bijection from `OnePoint ℂ` onto the unit sphere `S² ⊂ ℝ³`. -/
theorem invStereographic_bijective_unitSphere :
    Set.BijOn invStereographic Set.univ
      {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1} := by
  refine ⟨fun p _ => invStereographic_norm_sq p, ?_, ?_⟩
  · intro p _ q _ hpq
    cases p with
    | infty =>
      cases q with
      | infty => rfl
      | coe w =>
        have h2 := congr_fun hpq 2
        have hlt := invStereographic_coe_two_lt_one w
        simp only [invStereographic_infty, Matrix.cons_val] at h2
        linarith
    | coe z =>
      cases q with
      | infty =>
        have h2 := congr_fun hpq 2
        have hlt := invStereographic_coe_two_lt_one z
        simp only [invStereographic_infty, Matrix.cons_val] at h2
        linarith
      | coe w =>
        have h0 := congr_fun hpq 0
        have h1 := congr_fun hpq 1
        have h2 := congr_fun hpq 2
        simp only [invStereographic_coe, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
        have hz : (0 : ℝ) < 1 + ‖z‖ ^ 2 := one_add_norm_sq_pos z
        have hw : (0 : ℝ) < 1 + ‖w‖ ^ 2 := one_add_norm_sq_pos w
        have hden : 1 + ‖z‖ ^ 2 = 1 + ‖w‖ ^ 2 := by
          field_simp [hz.ne', hw.ne'] at h2
          linarith
        rw [hden] at h0 h1
        have hinv : (1 + ‖w‖ ^ 2)⁻¹ ≠ 0 := inv_ne_zero hw.ne'
        have hre : z.re = w.re := by linarith [mul_left_cancel₀ hinv h0]
        have him : z.im = w.im := by linarith [mul_left_cancel₀ hinv h1]
        exact congr_arg OnePoint.some (Complex.ext hre him)
  · intro v hv
    change v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 at hv
    by_cases hv2 : v 2 = 1
    · refine ⟨OnePoint.infty, Set.mem_univ _, ?_⟩
      have hv0 : v 0 = 0 := by nlinarith
      have hv1 : v 1 = 0 := by nlinarith
      ext i
      fin_cases i <;> simp [hv0, hv1, hv2]
    · have h1sub : (0 : ℝ) < 1 - v 2 := sub_pos.mpr (lt_of_le_of_ne (by nlinarith) hv2)
      let z : ℂ := ⟨v 0 / (1 - v 2), -v 1 / (1 - v 2)⟩
      refine ⟨(z : OnePoint ℂ), Set.mem_univ _, ?_⟩
      have hznorm : ‖z‖ ^ 2 = (1 + v 2) / (1 - v 2) := by
        rw [complex_norm_sq_eq]; dsimp [z]; field_simp [h1sub.ne']; nlinarith
      have hden : 1 + ‖z‖ ^ 2 = 2 / (1 - v 2) := by
        rw [hznorm]; field_simp [h1sub.ne']; ring
      ext i
      fin_cases i
      · simp [invStereographic_coe, z, hden]
        field_simp [h1sub.ne']
      · simp [invStereographic_coe, z, hden]
        field_simp [h1sub.ne']
      · simp [invStereographic_coe, hznorm]
        field_simp [h1sub.ne']
        ring

/-- The Riemann-sphere chordal distance on `OnePoint ℂ`, given by the closed formula
`2 * ‖z - w‖ / √((1 + ‖z‖^2) * (1 + ‖w‖^2))` for finite points, `2 / √(1 + ‖z‖^2)` between `z`
and `OnePoint.infty`, and `0` between `OnePoint.infty` and `OnePoint.infty`. -/
noncomputable def riemannSphereChordalDist : OnePoint ℂ → OnePoint ℂ → ℝ
  | (z : ℂ), (w : ℂ) => 2 * ‖z - w‖ / Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2))
  | (z : ℂ), OnePoint.infty => 2 / Real.sqrt (1 + ‖z‖ ^ 2)
  | OnePoint.infty, (w : ℂ) => 2 / Real.sqrt (1 + ‖w‖ ^ 2)
  | OnePoint.infty, OnePoint.infty => 0

/-- Definitional characterization of `riemannSphereChordalDist`. -/
theorem riemannSphereChordalDist_def (p q : OnePoint ℂ) :
    riemannSphereChordalDist p q =
      match p, q with
      | (z : ℂ), (w : ℂ) => 2 * ‖z - w‖ / Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2))
      | (z : ℂ), OnePoint.infty => 2 / Real.sqrt (1 + ‖z‖ ^ 2)
      | OnePoint.infty, (w : ℂ) => 2 / Real.sqrt (1 + ‖w‖ ^ 2)
      | OnePoint.infty, OnePoint.infty => 0 := by
  unfold riemannSphereChordalDist
  rfl

/-- Chordal distance between two finite complex numbers. -/
@[simp]
theorem riemannSphereChordalDist_coe_coe (z w : ℂ) :
    riemannSphereChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) =
      2 * ‖z - w‖ / Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  unfold riemannSphereChordalDist
  rfl

/-- Chordal distance between a finite complex number and infinity. -/
@[simp]
theorem riemannSphereChordalDist_coe_infty (z : ℂ) :
    riemannSphereChordalDist (z : OnePoint ℂ) OnePoint.infty = 2 / Real.sqrt (1 + ‖z‖ ^ 2) := by
  unfold riemannSphereChordalDist
  rfl

/-- Chordal distance between infinity and a finite complex number. -/
@[simp]
theorem riemannSphereChordalDist_infty_coe (w : ℂ) :
    riemannSphereChordalDist OnePoint.infty (w : OnePoint ℂ) = 2 / Real.sqrt (1 + ‖w‖ ^ 2) := by
  unfold riemannSphereChordalDist
  rfl

/-- Chordal distance from infinity to itself is zero. -/
theorem riemannSphereChordalDist_infty_infty :
    riemannSphereChordalDist (OnePoint.infty : OnePoint ℂ) OnePoint.infty = 0 := by
  unfold riemannSphereChordalDist
  rfl

/-- The chordal distance is everywhere nonnegative. -/
theorem riemannSphereChordalDist_nonneg (p q : OnePoint ℂ) :
    0 ≤ riemannSphereChordalDist p q := by
  cases p with
  | infty =>
    cases q with
    | infty => simp [riemannSphereChordalDist_infty_infty]
    | coe w => rw [riemannSphereChordalDist_infty_coe]; positivity
  | coe z =>
    cases q with
    | infty => rw [riemannSphereChordalDist_coe_infty]; positivity
    | coe w => rw [riemannSphereChordalDist_coe_coe]; positivity

/-- The chordal distance from any point to itself is zero. -/
@[simp]
theorem riemannSphereChordalDist_self (p : OnePoint ℂ) :
    riemannSphereChordalDist p p = 0 := by
  cases p <;> simp [riemannSphereChordalDist_infty_infty]

/-- The chordal distance vanishes if and only if the two points coincide. -/
theorem riemannSphereChordalDist_eq_zero_iff (p q : OnePoint ℂ) :
    riemannSphereChordalDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    cases p with
    | infty =>
      cases q with
      | infty => rfl
      | coe w =>
        rw [riemannSphereChordalDist_infty_coe] at h
        have hpos : (0 : ℝ) < 2 / Real.sqrt (1 + ‖w‖ ^ 2) :=
          div_pos two_pos (Real.sqrt_pos.mpr (one_add_norm_sq_pos w))
        linarith
    | coe z =>
      cases q with
      | infty =>
        rw [riemannSphereChordalDist_coe_infty] at h
        have hpos : (0 : ℝ) < 2 / Real.sqrt (1 + ‖z‖ ^ 2) :=
          div_pos two_pos (Real.sqrt_pos.mpr (one_add_norm_sq_pos z))
        linarith
      | coe w =>
        rw [riemannSphereChordalDist_coe_coe] at h
        have hpos : (0 : ℝ) < Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) :=
          Real.sqrt_pos.mpr (mul_pos (one_add_norm_sq_pos z) (one_add_norm_sq_pos w))
        have hnum : 2 * ‖z - w‖ = 0 := (div_eq_zero_iff.mp h).resolve_right hpos.ne'
        exact congr_arg OnePoint.some (sub_eq_zero.mp (norm_eq_zero.mp (by linarith)))
  · rintro rfl
    exact riemannSphereChordalDist_self p

/-- The chordal distance is symmetric. -/
theorem riemannSphereChordalDist_comm (p q : OnePoint ℂ) :
    riemannSphereChordalDist p q = riemannSphereChordalDist q p := by
  cases p with
  | infty => cases q <;> rfl
  | coe z =>
    cases q with
    | infty => rfl
    | coe w =>
      simp only [riemannSphereChordalDist_coe_coe, norm_sub_rev, mul_comm (1 + ‖z‖ ^ 2)]

/-- The squared chordal distance equals the squared Euclidean distance in `ℝ³` between inverse
stereographic images. -/
theorem riemannSphereChordalDist_eq_euclidDist_invStereographic (p q : OnePoint ℂ) :
    (riemannSphereChordalDist p q) ^ 2 =
      (invStereographic p 0 - invStereographic q 0) ^ 2 +
      (invStereographic p 1 - invStereographic q 1) ^ 2 +
      (invStereographic p 2 - invStereographic q 2) ^ 2 := by
  cases p with
  | infty =>
    cases q with
    | infty => simp
    | coe w =>
      have hw : (0 : ℝ) < 1 + ‖w‖ ^ 2 := one_add_norm_sq_pos w
      have hwn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := complex_norm_sq_eq w
      rw [riemannSphereChordalDist_infty_coe, div_pow, Real.sq_sqrt hw.le]
      simp only [invStereographic_infty, invStereographic_coe, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hw.ne']
      rw [hwn]
      ring
  | coe z =>
    cases q with
    | infty =>
      have hz : (0 : ℝ) < 1 + ‖z‖ ^ 2 := one_add_norm_sq_pos z
      have hzn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := complex_norm_sq_eq z
      rw [riemannSphereChordalDist_coe_infty, div_pow, Real.sq_sqrt hz.le]
      simp only [invStereographic_infty, invStereographic_coe, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hz.ne']
      rw [hzn]
      ring
    | coe w =>
      have hz : (0 : ℝ) < 1 + ‖z‖ ^ 2 := one_add_norm_sq_pos z
      have hw : (0 : ℝ) < 1 + ‖w‖ ^ 2 := one_add_norm_sq_pos w
      have hzn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := complex_norm_sq_eq z
      have hwn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := complex_norm_sq_eq w
      have hzwn : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
        rw [complex_norm_sq_eq]; simp [Complex.sub_re, Complex.sub_im]
      rw [riemannSphereChordalDist_coe_coe, div_pow, mul_pow,
        Real.sq_sqrt (mul_pos hz hw).le]
      simp only [invStereographic_coe, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hz.ne', hw.ne']
      rw [hzwn, hzn, hwn]
      ring

/-- The chordal distance is bounded above by the sphere diameter `2`. -/
theorem riemannSphereChordalDist_le_two (p q : OnePoint ℂ) :
    riemannSphereChordalDist p q ≤ 2 := by
  have hnonneg := riemannSphereChordalDist_nonneg p q
  have hsq : (riemannSphereChordalDist p q) ^ 2 ≤ 2 ^ 2 := by
    rw [riemannSphereChordalDist_eq_euclidDist_invStereographic]
    have hp := invStereographic_norm_sq p
    have hq := invStereographic_norm_sq q
    have hsum :
        (invStereographic p 0 + invStereographic q 0) ^ 2 +
        (invStereographic p 1 + invStereographic q 1) ^ 2 +
        (invStereographic p 2 + invStereographic q 2) ^ 2 ≥ 0 := by positivity
    linarith
  nlinarith

/-- Homogeneous unit-norm lift of a point in `OnePoint ℂ` to `ℂ × ℂ`. -/
private noncomputable def chordalLift : OnePoint ℂ → ℂ × ℂ
  | (z : ℂ) =>
      (z / (Real.sqrt (1 + ‖z‖ ^ 2) : ℂ), (1 : ℂ) / (Real.sqrt (1 + ‖z‖ ^ 2) : ℂ))
  | OnePoint.infty => (1, 0)

private lemma chordalLift_norm_sq (p : OnePoint ℂ) :
    ‖(chordalLift p).1‖ ^ 2 + ‖(chordalLift p).2‖ ^ 2 = 1 := by
  cases p with
  | infty => simp [chordalLift]
  | coe z =>
    have hz : (0 : ℝ) < 1 + ‖z‖ ^ 2 := one_add_norm_sq_pos z
    simp only [chordalLift, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_one, div_pow, Real.sq_sqrt hz.le]
    field_simp [hz.ne']
    ring

private def det2 (u v : ℂ × ℂ) : ℂ := u.1 * v.2 - u.2 * v.1

private lemma riemannSphereChordalDist_eq_two_mul_norm_det2 (p q : OnePoint ℂ) :
    riemannSphereChordalDist p q = 2 * ‖det2 (chordalLift p) (chordalLift q)‖ := by
  cases p with
  | infty =>
    cases q with
    | infty => simp [det2, chordalLift]
    | coe w =>
      have hw : 0 ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_nonneg _
      simp only [riemannSphereChordalDist_infty_coe, det2, chordalLift, one_mul, zero_mul,
        sub_zero, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hw]
      ring
  | coe z =>
    cases q with
    | infty =>
      have hz : 0 ≤ Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_nonneg _
      simp only [riemannSphereChordalDist_coe_infty, det2, chordalLift, mul_zero, mul_one,
        zero_sub, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hz]
      ring
    | coe w =>
      have hz : (0 : ℝ) < 1 + ‖z‖ ^ 2 := one_add_norm_sq_pos z
      have hdet :
          det2 (chordalLift (z : OnePoint ℂ)) (chordalLift (w : OnePoint ℂ)) =
            (z - w) / ((Real.sqrt (1 + ‖z‖ ^ 2) : ℂ) * (Real.sqrt (1 + ‖w‖ ^ 2) : ℂ)) := by
        simp only [det2, chordalLift]
        ring
      rw [hdet, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ← Real.sqrt_mul hz.le, riemannSphereChordalDist_coe_coe]
      ring

/-- Ptolemy's inequality for the Riemann-sphere chordal metric. -/
theorem riemannSphereChordalDist_ptolemy (p q r s : OnePoint ℂ) :
    riemannSphereChordalDist p r * riemannSphereChordalDist q s ≤
      riemannSphereChordalDist p q * riemannSphereChordalDist r s +
      riemannSphereChordalDist p s * riemannSphereChordalDist q r := by
  simp only [riemannSphereChordalDist_eq_two_mul_norm_det2]
  have hplucker :
      det2 (chordalLift p) (chordalLift r) * det2 (chordalLift q) (chordalLift s) =
        det2 (chordalLift p) (chordalLift q) * det2 (chordalLift r) (chordalLift s) +
        det2 (chordalLift p) (chordalLift s) * det2 (chordalLift q) (chordalLift r) := by
    simp only [det2]; ring
  have hnorm :
      ‖det2 (chordalLift p) (chordalLift r)‖ * ‖det2 (chordalLift q) (chordalLift s)‖ ≤
        ‖det2 (chordalLift p) (chordalLift q)‖ * ‖det2 (chordalLift r) (chordalLift s)‖ +
        ‖det2 (chordalLift p) (chordalLift s)‖ * ‖det2 (chordalLift q) (chordalLift r)‖ := by
    rw [← norm_mul, hplucker]
    exact le_trans (norm_add_le _ _) (by rw [norm_mul, norm_mul])
  linarith

private lemma euclid3_triangle {a0 a1 a2 b0 b1 b2 dpq dqr dpr : ℝ}
    (hpq : 0 ≤ dpq) (hqr : 0 ≤ dqr)
    (h1 : dpq ^ 2 = a0 ^ 2 + a1 ^ 2 + a2 ^ 2)
    (h2 : dqr ^ 2 = b0 ^ 2 + b1 ^ 2 + b2 ^ 2)
    (h3 : dpr ^ 2 = (a0 + b0) ^ 2 + (a1 + b1) ^ 2 + (a2 + b2) ^ 2) :
    dpr ≤ dpq + dqr := by
  have hlag :
      (a0 * b1 - a1 * b0) ^ 2 + (a0 * b2 - a2 * b0) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 ≥ 0 := by
    positivity
  have hcs : (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 ≤ (dpq * dqr) ^ 2 := by
    have hmul : (dpq * dqr) ^ 2 = (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
      rw [mul_pow, h1, h2]
    nlinarith [hlag, hmul]
  have hdot : a0 * b0 + a1 * b1 + a2 * b2 ≤ dpq * dqr := by
    nlinarith [mul_nonneg hpq hqr, hcs]
  have hsq : dpr ^ 2 ≤ (dpq + dqr) ^ 2 := by nlinarith [hdot]
  nlinarith [hsq]

/-- Triangle inequality for the Riemann-sphere chordal metric. -/
theorem riemannSphereChordalDist_triangle (p q r : OnePoint ℂ) :
    riemannSphereChordalDist p r ≤
      riemannSphereChordalDist p q + riemannSphereChordalDist q r := by
  refine euclid3_triangle
    (riemannSphereChordalDist_nonneg p q)
    (riemannSphereChordalDist_nonneg q r)
    (riemannSphereChordalDist_eq_euclidDist_invStereographic p q)
    (riemannSphereChordalDist_eq_euclidDist_invStereographic q r) ?_
  rw [riemannSphereChordalDist_eq_euclidDist_invStereographic]
  ring

/-- Unitary Möbius transformation (`PSU(2)` action) on the Riemann sphere `OnePoint ℂ` associated
to parameters `(a, b) ∈ ℂ²` (representing `z ↦ (a z + b) / (-conj(b) z + conj(a))` when
`‖a‖^2 + ‖b‖^2 = 1`). -/
noncomputable def su2Mobius (a b : ℂ) : OnePoint ℂ → OnePoint ℂ
  | (z : ℂ) =>
      if -starRingEnd ℂ b * z + starRingEnd ℂ a = 0 then OnePoint.infty
      else (((a * z + b) / (-starRingEnd ℂ b * z + starRingEnd ℂ a) : ℂ) : OnePoint ℂ)
  | OnePoint.infty =>
      if b = 0 then OnePoint.infty
      else (((a / (-starRingEnd ℂ b) : ℂ) : OnePoint ℂ))

/-- Evaluation of `su2Mobius` on a finite point. -/
theorem su2Mobius_coe (a b z : ℂ) :
    su2Mobius a b (z : OnePoint ℂ) =
      if -starRingEnd ℂ b * z + starRingEnd ℂ a = 0 then OnePoint.infty
      else (((a * z + b) / (-starRingEnd ℂ b * z + starRingEnd ℂ a) : ℂ) : OnePoint ℂ) := by
  unfold su2Mobius
  rfl

/-- Evaluation of `su2Mobius` at infinity. -/
theorem su2Mobius_infty (a b : ℂ) :
    su2Mobius a b OnePoint.infty =
      if b = 0 then OnePoint.infty
      else (((a / (-starRingEnd ℂ b) : ℂ) : OnePoint ℂ)) := by
  unfold su2Mobius
  rfl

/-- Projective `PSU(2)` invariance: negating `(a, b)` yields the same Möbius map. -/
theorem su2Mobius_neg (a b : ℂ) (p : OnePoint ℂ) :
    su2Mobius (-a) (-b) p = su2Mobius a b p := by
  cases p with
  | infty =>
    simp only [su2Mobius_infty, neg_eq_zero, map_neg, neg_neg]
    split_ifs with hb
    · rfl
    · congr 1; ring
  | coe z =>
    simp only [su2Mobius_coe, map_neg, neg_neg]
    have hden : starRingEnd ℂ b * z + -starRingEnd ℂ a =
        -(-starRingEnd ℂ b * z + starRingEnd ℂ a) := by ring
    simp only [hden, neg_eq_zero]
    split_ifs with h0
    · rfl
    · congr 1
      have hnum : -a * z + -b = -(a * z + b) := by ring
      rw [hnum, neg_div_neg_eq]

private def su2Act (a b : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (a * v.1 + b * v.2, -starRingEnd ℂ b * v.1 + starRingEnd ℂ a * v.2)

private lemma su2Act_norm_sq {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (v : ℂ × ℂ) :
    ‖(su2Act a b v).1‖ ^ 2 + ‖(su2Act a b v).2‖ ^ 2 = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
  simp only [su2Act, complex_norm_sq_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  have hab' : a.re ^ 2 + a.im ^ 2 + (b.re ^ 2 + b.im ^ 2) = 1 := by
    rw [← complex_norm_sq_eq a, ← complex_norm_sq_eq b]; exact hab
  nlinarith

private lemma det2_su2Act {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (u v : ℂ × ℂ) :
    det2 (su2Act a b u) (su2Act a b v) = det2 u v := by
  have hdet : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact_mod_cast hab
  calc
    det2 (su2Act a b u) (su2Act a b v)
        = (a * starRingEnd ℂ a + b * starRingEnd ℂ b) * det2 u v := by
          simp only [det2, su2Act]; ring
    _ = det2 u v := by rw [hdet, one_mul]

private lemma su2Act_chordalLift_eq_smul {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (p : OnePoint ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      su2Act a b (chordalLift p) =
        (c * (chordalLift (su2Mobius a b p)).1, c * (chordalLift (su2Mobius a b p)).2) := by
  set u := (su2Act a b (chordalLift p)).1
  set v := (su2Act a b (chordalLift p)).2
  have huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by rw [su2Act_norm_sq hab, chordalLift_norm_sq]
  have hmap : su2Mobius a b p = if v = 0 then OnePoint.infty else (((u / v : ℂ) : OnePoint ℂ)) := by
    cases p with
    | infty =>
      simp only [su2Mobius_infty]
      have hu : u = a := by simp [u, su2Act, chordalLift]
      have hv : v = -starRingEnd ℂ b := by simp [v, su2Act, chordalLift]
      rw [hu, hv]
      by_cases hb : b = 0
      · simp [hb]
      · have hneg : -starRingEnd ℂ b ≠ 0 := by simp [hb]
        simp [hb, hneg]
    | coe z =>
      simp only [su2Mobius_coe]
      set s : ℂ := (Real.sqrt (1 + ‖z‖ ^ 2) : ℂ)
      have hs : s ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_add_norm_sq_pos z)).ne'
      have hu : u = (a * z + b) / s := by simp only [u, su2Act, chordalLift, s]; ring
      have hv : v = (-starRingEnd ℂ b * z + starRingEnd ℂ a) / s := by
        simp only [v, su2Act, chordalLift, s]; ring
      rw [hu, hv]
      have hdiv_iff : (-starRingEnd ℂ b * z + starRingEnd ℂ a) / s = 0 ↔
          -starRingEnd ℂ b * z + starRingEnd ℂ a = 0 := by
        rw [div_eq_zero_iff]; simp [hs]
      simp only [hdiv_iff]
      split_ifs with h0
      · rfl
      · congr 1
        exact (div_div_div_cancel_right₀ hs _ _).symm
  rw [hmap]
  by_cases hv : v = 0
  · simp only [hv, ↓reduceIte, chordalLift, mul_one, mul_zero]
    refine ⟨u, ?_, Prod.ext rfl hv⟩
    have : ‖u‖ ^ 2 = 1 := by simpa [hv] using huv
    nlinarith [norm_nonneg u]
  · simp only [hv, ↓reduceIte, chordalLift]
    have hvn : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv
    have hsqrt : Real.sqrt (1 + ‖u / v‖ ^ 2) = ‖v‖⁻¹ := by
      have hval : 1 + ‖u / v‖ ^ 2 = (‖v‖⁻¹) ^ 2 := by
        rw [norm_div, div_pow]; field_simp [hvn.ne']; linarith
      rw [hval, Real.sqrt_sq (inv_nonneg.mpr hvn.le)]
    refine ⟨v / (‖v‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hvn.le, div_self hvn.ne']
    · have hvnC : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hvn.ne'
      apply Prod.ext
      · change u = v / (‖v‖ : ℂ) * (u / v / (Real.sqrt (1 + ‖u / v‖ ^ 2) : ℂ))
        rw [hsqrt]; push_cast; field_simp [hv, hvnC]
      · change v = v / (‖v‖ : ℂ) * (1 / (Real.sqrt (1 + ‖u / v‖ ^ 2) : ℂ))
        rw [hsqrt]; push_cast; field_simp [hvnC]

/-- Every `SU(2)` unitary Möbius transformation is an exact isometry of the Riemann-sphere
chordal metric. -/
theorem riemannSphereChordalDist_su2Mobius {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (p q : OnePoint ℂ) :
    riemannSphereChordalDist (su2Mobius a b p) (su2Mobius a b q) =
      riemannSphereChordalDist p q := by
  rw [riemannSphereChordalDist_eq_two_mul_norm_det2, riemannSphereChordalDist_eq_two_mul_norm_det2]
  obtain ⟨cp, hcp, hliftp⟩ := su2Act_chordalLift_eq_smul hab p
  obtain ⟨cq, hcq, hliftq⟩ := su2Act_chordalLift_eq_smul hab q
  have hdet :
      det2 (su2Act a b (chordalLift p)) (su2Act a b (chordalLift q)) =
        cp * cq * det2 (chordalLift (su2Mobius a b p)) (chordalLift (su2Mobius a b q)) := by
    rw [hliftp, hliftq]; simp only [det2]; ring
  rw [← det2_su2Act hab (chordalLift p) (chordalLift q), hdet, norm_mul, norm_mul,
    hcp, hcq, one_mul, one_mul]

private lemma su2Mobius_left_inv {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (p : OnePoint ℂ) :
    su2Mobius (starRingEnd ℂ a) (-b) (su2Mobius a b p) = p := by
  have hab' : ‖starRingEnd ℂ a‖ ^ 2 + ‖-b‖ ^ 2 = 1 := by simpa [norm_neg] using hab
  obtain ⟨c1, _, h1⟩ := su2Act_chordalLift_eq_smul hab p
  obtain ⟨c2, _, h2⟩ := su2Act_chordalLift_eq_smul hab' (su2Mobius a b p)
  have hdet : starRingEnd ℂ a * a + b * starRingEnd ℂ b = 1 := by
    rw [mul_comm (starRingEnd ℂ a), Complex.mul_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact_mod_cast hab
  have hcomp : su2Act (starRingEnd ℂ a) (-b) (su2Act a b (chordalLift p)) = chordalLift p := by
    apply Prod.ext
    · simp only [su2Act, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
      calc
        starRingEnd ℂ a * (a * (chordalLift p).1 + b * (chordalLift p).2) +
            -b * (-starRingEnd ℂ b * (chordalLift p).1 + starRingEnd ℂ a * (chordalLift p).2)
            = (starRingEnd ℂ a * a + b * starRingEnd ℂ b) * (chordalLift p).1 := by ring
        _ = (chordalLift p).1 := by rw [hdet, one_mul]
    · simp only [su2Act, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
      calc
        -(-starRingEnd ℂ b) * (a * (chordalLift p).1 + b * (chordalLift p).2) +
            a * (-starRingEnd ℂ b * (chordalLift p).1 + starRingEnd ℂ a * (chordalLift p).2)
            = (starRingEnd ℂ a * a + b * starRingEnd ℂ b) * (chordalLift p).2 := by ring
        _ = (chordalLift p).2 := by rw [hdet, one_mul]
  have hlin :
      su2Act (starRingEnd ℂ a) (-b) (su2Act a b (chordalLift p)) =
        (c1 * c2 * (chordalLift (su2Mobius (starRingEnd ℂ a) (-b) (su2Mobius a b p))).1,
         c1 * c2 * (chordalLift (su2Mobius (starRingEnd ℂ a) (-b) (su2Mobius a b p))).2) := by
    rw [h1]
    have hact :
        su2Act (starRingEnd ℂ a) (-b)
          (c1 * (chordalLift (su2Mobius a b p)).1, c1 * (chordalLift (su2Mobius a b p)).2) =
        (c1 * (su2Act (starRingEnd ℂ a) (-b) (chordalLift (su2Mobius a b p))).1,
         c1 * (su2Act (starRingEnd ℂ a) (-b) (chordalLift (su2Mobius a b p))).2) := by
      simp only [su2Act]; apply Prod.ext <;> ring
    rw [hact, h2]; apply Prod.ext <;> ring
  have hdet0 :
      det2 (chordalLift (su2Mobius (starRingEnd ℂ a) (-b) (su2Mobius a b p)))
        (chordalLift p) = 0 := by
    rw [← hcomp, hlin]; simp only [det2]; ring
  apply (riemannSphereChordalDist_eq_zero_iff _ _).mp
  rw [riemannSphereChordalDist_eq_two_mul_norm_det2, hdet0, norm_zero, mul_zero]

/-- Every `SU(2)` unitary Möbius transformation is bijective on `OnePoint ℂ`. -/
theorem su2Mobius_bijective {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    Function.Bijective (su2Mobius a b) := by
  have hab' : ‖starRingEnd ℂ a‖ ^ 2 + ‖-b‖ ^ 2 = 1 := by simpa [norm_neg] using hab
  refine ⟨Function.LeftInverse.injective (su2Mobius_left_inv hab), fun q => ?_⟩
  exact ⟨su2Mobius (starRingEnd ℂ a) (-b) q, by simpa using su2Mobius_left_inv hab' q⟩

/-- Headline theorem for Part 1: `riemannSphereChordalDist` satisfies the metric axioms and
Ptolemy's inequality, and every `PSU(2)` unitary Möbius transformation `su2Mobius a b`
(`‖a‖^2 + ‖b‖^2 = 1`) is a projective chordal isometry bijection of `OnePoint ℂ`. -/
theorem chordalDist_isMetric_su2Invariant :
    (∀ p q : OnePoint ℂ, 0 ≤ riemannSphereChordalDist p q) ∧
    (∀ p q : OnePoint ℂ, riemannSphereChordalDist p q = 0 ↔ p = q) ∧
    (∀ p q : OnePoint ℂ, riemannSphereChordalDist p q = riemannSphereChordalDist q p) ∧
    (∀ p q r : OnePoint ℂ,
      riemannSphereChordalDist p r ≤
        riemannSphereChordalDist p q + riemannSphereChordalDist q r) ∧
    (∀ p q r s : OnePoint ℂ,
      riemannSphereChordalDist p r * riemannSphereChordalDist q s ≤
        riemannSphereChordalDist p q * riemannSphereChordalDist r s +
        riemannSphereChordalDist p s * riemannSphereChordalDist q r) ∧
    (∀ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 →
      Function.Bijective (su2Mobius a b) ∧
      (∀ p : OnePoint ℂ, su2Mobius (-a) (-b) p = su2Mobius a b p) ∧
      (∀ p q : OnePoint ℂ,
        riemannSphereChordalDist (su2Mobius a b p) (su2Mobius a b q) =
          riemannSphereChordalDist p q)) :=
  ⟨riemannSphereChordalDist_nonneg, riemannSphereChordalDist_eq_zero_iff,
   riemannSphereChordalDist_comm, riemannSphereChordalDist_triangle,
   riemannSphereChordalDist_ptolemy,
   fun a b hab =>
     ⟨su2Mobius_bijective hab, su2Mobius_neg a b, riemannSphereChordalDist_su2Mobius hab⟩⟩

/-! ### Part 2: Finite Blaschke Products -/

/-- A single Blaschke factor `B_a(z) = (z - a) / (1 - conj(a) * z)`. -/
noncomputable def blaschkeFactor (a z : ℂ) : ℂ :=
  (z - a) / (1 - starRingEnd ℂ a * z)

/-- Definitional expansion of `blaschkeFactor`. -/
@[simp]
theorem blaschkeFactor_apply (a z : ℂ) :
    blaschkeFactor a z = (z - a) / (1 - starRingEnd ℂ a * z) := by
  unfold blaschkeFactor
  rfl

/-- A finite Blaschke product of degree `d` with rotation phase `θ : ℝ` and zeros
`a : Fin d → ℂ`. -/
noncomputable def finiteBlaschkeProduct {d : ℕ} (θ : ℝ) (a : Fin d → ℂ) (z : ℂ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) * ∏ k : Fin d, blaschkeFactor (a k) z

/-- Definitional expansion of `finiteBlaschkeProduct`. -/
@[simp]
theorem finiteBlaschkeProduct_apply {d : ℕ} (θ : ℝ) (a : Fin d → ℂ) (z : ℂ) :
    finiteBlaschkeProduct θ a z =
      Complex.exp ((θ : ℂ) * Complex.I) * ∏ k : Fin d, blaschkeFactor (a k) z := by
  unfold finiteBlaschkeProduct
  rfl

/-- Polynomial denominator identity underlying Blaschke factor modulus bounds. -/
theorem norm_sq_one_sub_conj_mul_sub_norm_sq_sub (a z : ℂ) :
    ‖1 - starRingEnd ℂ a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The denominator `1 - conj(a) * z` does not vanish when `‖a‖ < 1` and `‖z‖ ≤ 1`. -/
theorem one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - starRingEnd ℂ a * z ≠ 0 := by
  intro h
  have hnorm : ‖starRingEnd ℂ a * z‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_mul, Complex.norm_conj] at hnorm
  nlinarith [norm_nonneg a, norm_nonneg z]

/-- Fundamental modulus identity for a single Blaschke factor. -/
theorem one_sub_norm_sq_blaschkeFactor {a z : ℂ} (h : 1 - starRingEnd ℂ a * z ≠ 0) :
    1 - ‖blaschkeFactor a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
  have hpos : ‖1 - starRingEnd ℂ a * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  rw [blaschkeFactor_apply, norm_div, div_pow, ← norm_sq_one_sub_conj_mul_sub_norm_sq_sub,
    sub_div, div_self hpos]

/-- A Blaschke factor with `‖a‖ < 1` maps the open unit disk into itself. -/
theorem norm_blaschkeFactor_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖blaschkeFactor a z‖ < 1 := by
  have hid := one_sub_norm_sq_blaschkeFactor (one_sub_conj_mul_ne_zero ha hz.le)
  have hpos : 0 < 1 - ‖blaschkeFactor a z‖ ^ 2 := by
    rw [hid]
    exact div_pos (mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z]))
      (sq_pos_of_pos (norm_pos_iff.mpr (one_sub_conj_mul_ne_zero ha hz.le)))
  nlinarith [norm_nonneg (blaschkeFactor a z)]

/-- A Blaschke factor with `‖a‖ < 1` is unimodular on the unit circle `S¹`. -/
theorem norm_blaschkeFactor_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖blaschkeFactor a z‖ = 1 := by
  have hid := one_sub_norm_sq_blaschkeFactor (one_sub_conj_mul_ne_zero ha hz.le)
  rw [hz, one_pow, sub_self, mul_zero, zero_div] at hid
  nlinarith [norm_nonneg (blaschkeFactor a z)]

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag ih' hs0 (le_trans ha0 hag)

private lemma real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using real_prod_le_prod s f (fun _ => 1) hf0 hf1

private lemma real_prod_lt_one {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i < 1) :
    ∏ i ∈ s, f i < 1 := by
  classical
  obtain ⟨a, ha⟩ := hs
  rw [← Finset.mul_prod_erase s f ha]
  have ha1 : f a < 1 := hf1 a ha
  have hp1 : ∏ i ∈ s.erase a, f i ≤ 1 :=
    real_prod_le_one (s.erase a) f (fun i hi => hf0 i (Finset.mem_of_mem_erase hi))
      (fun i hi => (hf1 i (Finset.mem_of_mem_erase hi)).le)
  nlinarith [hf0 a ha]

/-- A nonconstant finite Blaschke product (`d ≥ 1`) with zeros in the open unit disk maps the open
unit disk into itself. -/
theorem norm_finiteBlaschkeProduct_lt_one {d : ℕ} (θ : ℝ) (a : Fin d → ℂ)
    (ha : ∀ k, ‖a k‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) (hd : 1 ≤ d) :
    ‖finiteBlaschkeProduct θ a z‖ < 1 := by
  rw [finiteBlaschkeProduct_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
  exact real_prod_lt_one Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩ _
    (fun k _ => norm_nonneg _) (fun k _ => norm_blaschkeFactor_lt_one (ha k) hz)

/-- A finite Blaschke product with zeros in the open unit disk satisfies `‖B(z)‖ ≤ 1` for
`‖z‖ < 1`. -/
theorem norm_finiteBlaschkeProduct_le_one {d : ℕ} (θ : ℝ) (a : Fin d → ℂ)
    (ha : ∀ k, ‖a k‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖finiteBlaschkeProduct θ a z‖ ≤ 1 := by
  rw [finiteBlaschkeProduct_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
  exact real_prod_le_one Finset.univ _ (fun k _ => norm_nonneg _)
    (fun k _ => (norm_blaschkeFactor_lt_one (ha k) hz).le)

/-- A finite Blaschke product with zeros in the open unit disk is unimodular on the unit circle
`S¹`. -/
theorem norm_finiteBlaschkeProduct_eq_one {d : ℕ} (θ : ℝ) (a : Fin d → ℂ)
    (ha : ∀ k, ‖a k‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖finiteBlaschkeProduct θ a z‖ = 1 := by
  rw [finiteBlaschkeProduct_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
  exact Finset.prod_eq_one fun k _ => norm_blaschkeFactor_eq_one (ha k) hz

private lemma one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha1 := hf1 a (Finset.mem_insert_self a s)
    have hp1 : ∏ i ∈ s, f i ≤ 1 :=
      real_prod_le_one s f (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have ih' := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Quantitative properness of a finite Blaschke product on the open unit disk: for every `r < 1`,
there is `R < 1` such that `‖z‖ < 1` and `‖B(z)‖ ≤ r` imply `‖z‖ ≤ R`. -/
theorem finiteBlaschkeProduct_proper {d : ℕ} (θ : ℝ) (a : Fin d → ℂ)
    (ha : ∀ k, ‖a k‖ < 1) (r : ℝ) (hr : r < 1) :
    ∃ R : ℝ, R < 1 ∧
      ∀ z : ℂ, ‖z‖ < 1 → ‖finiteBlaschkeProduct θ a z‖ ≤ r → ‖z‖ ≤ R := by
  set M : ℝ := ∑ k : Fin d, (1 + ‖a k‖) / (1 - ‖a k‖)
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ =>
    div_nonneg (by linarith [norm_nonneg (a k)]) (by linarith [ha k])
  set r₀ : ℝ := max 0 r
  have hr₀_lt : r₀ < 1 := max_lt zero_lt_one hr
  have hgap : 0 < (1 - r₀ ^ 2) / (M + 1) :=
    div_pos (by nlinarith [le_max_left 0 r]) (by linarith)
  set R : ℝ := Real.sqrt (max 0 (1 - (1 - r₀ ^ 2) / (M + 1)))
  refine ⟨R, ?_, ?_⟩
  · calc
      R < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_max_left _ _) (max_lt zero_lt_one (by linarith))
      _ = 1 := Real.sqrt_one
  · intro z hz hBz
    have hr₀_eq : r₀ = r := max_eq_right (le_trans (norm_nonneg _) hBz)
    have hprod_eq :
        ‖finiteBlaschkeProduct θ a z‖ ^ 2 = ∏ k : Fin d, ‖blaschkeFactor (a k) z‖ ^ 2 := by
      rw [finiteBlaschkeProduct_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        norm_prod, Finset.prod_pow]
    have hterm :
        ∀ k : Fin d,
          1 - ‖blaschkeFactor (a k) z‖ ^ 2 ≤ (1 + ‖a k‖) / (1 - ‖a k‖) * (1 - ‖z‖ ^ 2) := by
      intro k
      have hden := one_sub_conj_mul_ne_zero (ha k) hz.le
      rw [one_sub_norm_sq_blaschkeFactor hden]
      have h1a : 0 < 1 - ‖a k‖ := sub_pos.mpr (ha k)
      have hden_ge : 1 - ‖a k‖ ≤ ‖1 - starRingEnd ℂ (a k) * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (a k) * z)
        rw [norm_one, norm_mul, Complex.norm_conj] at htri
        nlinarith [norm_nonneg (a k), norm_nonneg z]
      have hnum : 0 ≤ (1 - ‖a k‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
        mul_nonneg (by nlinarith [norm_nonneg (a k), ha k]) (by nlinarith [norm_nonneg z])
      calc
        (1 - ‖a k‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ (a k) * z‖ ^ 2
            ≤ (1 - ‖a k‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 - ‖a k‖) ^ 2 :=
              div_le_div_of_nonneg_left hnum (sq_pos_of_pos h1a) (by nlinarith)
        _ = (1 + ‖a k‖) / (1 - ‖a k‖) * (1 - ‖z‖ ^ 2) := by field_simp [h1a.ne']; ring
    have hsum_le : 1 - ‖finiteBlaschkeProduct θ a z‖ ^ 2 ≤ M * (1 - ‖z‖ ^ 2) := by
      rw [hprod_eq]
      calc
        1 - ∏ k : Fin d, ‖blaschkeFactor (a k) z‖ ^ 2
            ≤ ∑ k : Fin d, (1 - ‖blaschkeFactor (a k) z‖ ^ 2) :=
              one_sub_prod_le_sum_one_sub Finset.univ _ (fun _ _ => sq_nonneg _)
                (fun k _ => by
                  have hlt := norm_blaschkeFactor_lt_one (ha k) hz
                  nlinarith [norm_nonneg (blaschkeFactor (a k) z)])
        _ ≤ ∑ k : Fin d, (1 + ‖a k‖) / (1 - ‖a k‖) * (1 - ‖z‖ ^ 2) :=
              Finset.sum_le_sum fun k _ => hterm k
        _ = M * (1 - ‖z‖ ^ 2) := by rw [← Finset.sum_mul]
    have hbound : 1 - r₀ ^ 2 ≤ (M + 1) * (1 - ‖z‖ ^ 2) := by
      rw [hr₀_eq]
      nlinarith [norm_nonneg (finiteBlaschkeProduct θ a z), norm_nonneg z]
    have hdiv : (1 - r₀ ^ 2) / (M + 1) ≤ 1 - ‖z‖ ^ 2 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hz_sq : ‖z‖ ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (le_max_left _ _)]
      exact le_trans (by linarith) (le_max_right _ _)
    nlinarith [norm_nonneg z, Real.sqrt_nonneg (max 0 (1 - (1 - r₀ ^ 2) / (M + 1)))]

/-- The fiber polynomial `P_w(X) = e^{iθ} ∏ (X - a_k) - w ∏ (1 - conj(a_k) X)` whose roots in the
open unit disk are precisely the preimages of `w` under `finiteBlaschkeProduct θ a`. -/
noncomputable def blaschkeFiberPoly {d : ℕ} (θ : ℝ) (a : Fin d → ℂ) (w : ℂ) : Polynomial ℂ :=
  Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) *
      (∏ k : Fin d, (Polynomial.X - Polynomial.C (a k))) -
    Polynomial.C w * (∏ k : Fin d, (1 - Polynomial.C (starRingEnd ℂ (a k)) * Polynomial.X))

/-- Evaluation of `blaschkeFiberPoly` at any complex point `z`. -/
theorem blaschkeFiberPoly_eval {d : ℕ} (θ : ℝ) (a : Fin d → ℂ) (w z : ℂ) :
    (blaschkeFiberPoly θ a w).eval z =
      Complex.exp ((θ : ℂ) * Complex.I) * (∏ k : Fin d, (z - a k)) -
        w * (∏ k : Fin d, (1 - starRingEnd ℂ (a k) * z)) := by
  simp [blaschkeFiberPoly, Polynomial.eval_prod]

private lemma natDegree_prod_le_card_of_le_one {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℂ) (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).natDegree ≤ s.card ∧
      (∏ i ∈ s, f i).coeff s.card = ∏ i ∈ s, (f i).coeff 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Finset.prod_insert hi]
    obtain ⟨hdeg_s, hcoeff_s⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hdeg_i : (f i).natDegree ≤ 1 := hf i (Finset.mem_insert_self i s)
    refine ⟨le_trans Polynomial.natDegree_mul_le (by omega), ?_⟩
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (1, s.card)]
    · rw [hcoeff_s]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : 1 < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_i h1), zero_mul]
      · have h2 : s.card < x.2 := by
          rcases x with ⟨x1, x2⟩
          by_contra hle
          apply hne
          ext <;> omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_s h2), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem

private lemma blaschkeFiberPoly_coeff_top {d : ℕ} (θ : ℝ) (a : Fin d → ℂ) (w : ℂ) :
    (blaschkeFiberPoly θ a w).natDegree ≤ d ∧
    (blaschkeFiberPoly θ a w).coeff d =
      Complex.exp ((θ : ℂ) * Complex.I) - w * ∏ k : Fin d, (-starRingEnd ℂ (a k)) := by
  have hP := natDegree_prod_le_card_of_le_one (Finset.univ : Finset (Fin d))
    (fun k => Polynomial.X - Polynomial.C (a k)) (fun k _ => by simp)
  have hQ := natDegree_prod_le_card_of_le_one (Finset.univ : Finset (Fin d))
    (fun k => 1 - Polynomial.C (starRingEnd ℂ (a k)) * Polynomial.X) (fun k _ => by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
      exact le_trans Polynomial.natDegree_mul_le (by simp))
  simp only [Finset.card_univ, Fintype.card_fin] at hP hQ
  have hP_c : (∏ k : Fin d, (Polynomial.X - Polynomial.C (a k))).coeff d = 1 := by
    rw [hP.2]; exact Finset.prod_eq_one fun _ _ => by simp
  have hQ_c :
      (∏ k : Fin d, (1 - Polynomial.C (starRingEnd ℂ (a k)) * Polynomial.X)).coeff d =
        ∏ k : Fin d, (-starRingEnd ℂ (a k)) := by
    rw [hQ.2]; exact Finset.prod_congr rfl fun _ _ => by simp [Polynomial.coeff_one]
  refine ⟨?_, ?_⟩
  · unfold blaschkeFiberPoly
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le (by simp)
    · exact le_trans Polynomial.natDegree_mul_le (by simp [hQ.1])
  · unfold blaschkeFiberPoly
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hP_c, hQ_c, mul_one]

private lemma blaschkeFiberPoly_coeff_top_ne_zero {d : ℕ} (θ : ℝ) (a : Fin d → ℂ)
    (ha : ∀ k, ‖a k‖ < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    (blaschkeFiberPoly θ a w).coeff d ≠ 0 := by
  rw [(blaschkeFiberPoly_coeff_top θ a w).2]
  intro hzero
  have hnorm := congr_arg norm (sub_eq_zero.mp hzero)
  rw [Complex.norm_exp_ofReal_mul_I, norm_mul, norm_prod] at hnorm
  have hprod_le : ∏ k : Fin d, ‖-starRingEnd ℂ (a k)‖ ≤ 1 :=
    real_prod_le_one Finset.univ _ (fun _ _ => norm_nonneg _)
      (fun k _ => by rw [norm_neg, Complex.norm_conj]; exact (ha k).le)
  nlinarith [norm_nonneg w]

/-- For `∀ k, ‖a k‖ < 1` and `‖w‖ < 1`, `blaschkeFiberPoly θ a w` has exact degree `d`. -/
theorem blaschkeFiberPoly_natDegree {d : ℕ} (θ : ℝ) (a : Fin d → ℂ)
    (ha : ∀ k, ‖a k‖ < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    (blaschkeFiberPoly θ a w).natDegree = d :=
  le_antisymm (blaschkeFiberPoly_coeff_top θ a w).1
    (Polynomial.le_natDegree_of_ne_zero (blaschkeFiberPoly_coeff_top_ne_zero θ a ha hw))

/-- For `∀ k, ‖a k‖ < 1` and `‖w‖ < 1`, `blaschkeFiberPoly θ a w` has exact multiplicity-counted
root count `d`. -/
theorem blaschkeFiberPoly_roots_card {d : ℕ} (θ : ℝ) (a : Fin d → ℂ)
    (ha : ∀ k, ‖a k‖ < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    (blaschkeFiberPoly θ a w).roots.card = d := by
  rw [← (IsAlgClosed.splits (blaschkeFiberPoly θ a w)).natDegree_eq_card_roots]
  exact blaschkeFiberPoly_natDegree θ a ha hw

/-- Characterization of roots of `blaschkeFiberPoly θ a w`: when `∀ k, ‖a k‖ < 1` and `‖w‖ < 1`,
every root lies in the open unit disk and satisfies `finiteBlaschkeProduct θ a z = w`, and
conversely. -/
theorem mem_roots_blaschkeFiberPoly_iff {d : ℕ} (θ : ℝ) (a : Fin d → ℂ)
    (ha : ∀ k, ‖a k‖ < 1) {w : ℂ} (hw : ‖w‖ < 1) (z : ℂ) :
    z ∈ (blaschkeFiberPoly θ a w).roots ↔
      ‖z‖ < 1 ∧ finiteBlaschkeProduct θ a z = w := by
  have hne : blaschkeFiberPoly θ a w ≠ 0 := by
    intro h0
    exact blaschkeFiberPoly_coeff_top_ne_zero θ a ha hw (by rw [h0, Polynomial.coeff_zero])
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, blaschkeFiberPoly_eval, sub_eq_zero]
  constructor
  · intro heq
    have hz : ‖z‖ < 1 := by
      by_contra hge
      push Not at hge
      have hpos : ∀ k : Fin d, 0 < ‖z - a k‖ := fun k => by
        linarith [norm_sub_norm_le z (a k), ha k]
      have hle : ∀ k : Fin d, ‖1 - starRingEnd ℂ (a k) * z‖ ≤ ‖z - a k‖ := fun k => by
        have hid := norm_sq_one_sub_conj_mul_sub_norm_sq_sub (a k) z
        have h1a : 0 < 1 - ‖a k‖ ^ 2 := by nlinarith [norm_nonneg (a k), ha k]
        have h1z : 1 - ‖z‖ ^ 2 ≤ 0 := by nlinarith
        have hsq : ‖1 - starRingEnd ℂ (a k) * z‖ ^ 2 ≤ ‖z - a k‖ ^ 2 := by nlinarith
        nlinarith [norm_nonneg (1 - starRingEnd ℂ (a k) * z), norm_nonneg (z - a k)]
      have hprod_pos : 0 < ∏ k : Fin d, ‖z - a k‖ := Finset.prod_pos fun k _ => hpos k
      have hprod_le : ∏ k : Fin d, ‖1 - starRingEnd ℂ (a k) * z‖ ≤ ∏ k : Fin d, ‖z - a k‖ :=
        real_prod_le_prod Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun k _ => hle k)
      have hnorm := congr_arg norm heq
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_prod, norm_prod] at hnorm
      nlinarith [norm_nonneg w]
    refine ⟨hz, ?_⟩
    have hden : ∏ k : Fin d, (1 - starRingEnd ℂ (a k) * z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => one_sub_conj_mul_ne_zero (ha k) hz.le
    rw [finiteBlaschkeProduct_apply]
    simp only [blaschkeFactor_apply, Finset.prod_div_distrib]
    rw [mul_div_assoc', div_eq_iff hden, heq, mul_comm]
  · rintro ⟨hz, hBz⟩
    have hden : ∏ k : Fin d, (1 - starRingEnd ℂ (a k) * z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => one_sub_conj_mul_ne_zero (ha k) hz.le
    rw [finiteBlaschkeProduct_apply] at hBz
    simp only [blaschkeFactor_apply, Finset.prod_div_distrib] at hBz
    rw [mul_div_assoc', div_eq_iff hden] at hBz
    rw [hBz, mul_comm]

/-- A nonconstant finite Blaschke product (`d ≥ 1`) with zeros in the open unit disk maps the open
unit disk surjectively onto itself. -/
theorem finiteBlaschkeProduct_surjOn_unitDisk {d : ℕ} (hd : 1 ≤ d) (θ : ℝ)
    (a : Fin d → ℂ) (ha : ∀ k, ‖a k‖ < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ finiteBlaschkeProduct θ a z = w := by
  have hcard : 0 < (blaschkeFiberPoly θ a w).roots.card := by
    rw [blaschkeFiberPoly_roots_card θ a ha hw]; exact hd
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  exact ⟨z, (mem_roots_blaschkeFiberPoly_iff θ a ha hw z).mp hz⟩

/-- Headline theorem for Part 2: a finite Blaschke product with zeros in the open unit disk is
unimodular on `S¹`, properly maps the open unit disk into itself, and is an exact `d`-to-`1`
multiplicity-counted covering of the open unit disk (surjective when `d ≥ 1`). -/
theorem finiteBlaschkeProduct_boundaryUnimodular_degree {d : ℕ} (θ : ℝ)
    (a : Fin d → ℂ) (ha : ∀ k, ‖a k‖ < 1) :
    (∀ z : ℂ, ‖z‖ = 1 → ‖finiteBlaschkeProduct θ a z‖ = 1) ∧
    (1 ≤ d → ∀ z : ℂ, ‖z‖ < 1 → ‖finiteBlaschkeProduct θ a z‖ < 1) ∧
    (∀ r : ℝ, r < 1 → ∃ R : ℝ, R < 1 ∧
      ∀ z : ℂ, ‖z‖ < 1 → ‖finiteBlaschkeProduct θ a z‖ ≤ r → ‖z‖ ≤ R) ∧
    (∀ w : ℂ, ‖w‖ < 1 →
      (blaschkeFiberPoly θ a w).natDegree = d ∧
      (blaschkeFiberPoly θ a w).roots.card = d ∧
      (∀ z : ℂ, z ∈ (blaschkeFiberPoly θ a w).roots ↔
        ‖z‖ < 1 ∧ finiteBlaschkeProduct θ a z = w)) ∧
    (1 ≤ d → ∀ w : ℂ, ‖w‖ < 1 → ∃ z : ℂ, ‖z‖ < 1 ∧ finiteBlaschkeProduct θ a z = w) :=
  ⟨fun _ hz => norm_finiteBlaschkeProduct_eq_one θ a ha hz,
   fun hd _ hz => norm_finiteBlaschkeProduct_lt_one θ a ha hz hd,
   fun r hr => finiteBlaschkeProduct_proper θ a ha r hr,
   fun _ hw =>
     ⟨blaschkeFiberPoly_natDegree θ a ha hw,
      blaschkeFiberPoly_roots_card θ a ha hw,
      mem_roots_blaschkeFiberPoly_iff θ a ha hw⟩,
   fun hd _ hw => finiteBlaschkeProduct_surjOn_unitDisk hd θ a ha hw⟩

/-! ### Part 3: The Gauss-Lucas Theorem via Partial-Fraction Positivity of `p'/p` -/

private lemma multiset_prod_X_sub_C_eval_ne_zero (s : Multiset ℂ) {w : ℂ}
    (hw : ∀ r ∈ s, w ≠ r) :
    (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval w ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact mul_ne_zero (sub_ne_zero.mpr (hw r (Multiset.mem_cons_self r s)))
      (ih fun a ha => hw a (Multiset.mem_cons_of_mem ha))

private lemma multiset_prod_X_sub_C_derivative_div_eval (s : Multiset ℂ) {w : ℂ}
    (hw : ∀ r ∈ s, w ≠ r) :
    (s.map fun r => Polynomial.X - Polynomial.C r).prod.derivative.eval w /
        (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval w =
      (s.map fun r => (w - r)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hwr : w - r ≠ 0 := sub_ne_zero.mpr (hw r (Multiset.mem_cons_self r s))
    have hs : ∀ a ∈ s, w ≠ a := fun a ha => hw a (Multiset.mem_cons_of_mem ha)
    have hQ := multiset_prod_X_sub_C_eval_ne_zero s hs
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← ih hs]
    field_simp [hwr, hQ]

/-- Partial-fraction expansion of the logarithmic derivative `p'(w) / p(w)` for any nonconstant
complex polynomial `p` at a non-root `w`. -/
theorem polynomial_derivative_div_eval_eq_sum_inv_sub_roots (p : Polynomial ℂ)
    (hp : 0 < p.natDegree) {w : ℂ} (hw : p.eval w ≠ 0) :
    p.derivative.eval w / p.eval w = (p.roots.map fun r => (w - r)⁻¹).sum := by
  have hp0 : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hp; omega
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hcard : p.roots.card = p.natDegree := (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hwr : ∀ r ∈ p.roots, w ≠ r := fun r hr hEq => by
    rw [hEq] at hw; exact hw ((Polynomial.mem_roots hp0).mp hr)
  calc
    p.derivative.eval w / p.eval w
        = (Polynomial.C p.leadingCoeff *
              (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod).derivative.eval w /
            (Polynomial.C p.leadingCoeff *
              (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod).eval w := by
          rw [hfac]
    _ = (p.leadingCoeff *
              (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod.derivative.eval w) /
            (p.leadingCoeff *
              (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval w) := by
          simp
    _ = (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod.derivative.eval w /
            (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval w :=
          mul_div_mul_left _ _ hlc
    _ = (p.roots.map fun r => (w - r)⁻¹).sum :=
          multiset_prod_X_sub_C_derivative_div_eval p.roots hwr

/-- Explicit positive convex-combination weights at a non-root critical point of a nonconstant
complex polynomial. -/
theorem gaussLucas_explicit_convexCombination (p : Polynomial ℂ)
    (hp : 0 < p.natDegree) {w : ℂ} (hw_ne : p.eval w ≠ 0) (hw_crit : p.derivative.eval w = 0) :
    let wt : ℂ → ℝ := fun r => (p.roots.count r : ℝ) / ‖w - r‖ ^ 2
    (∀ r ∈ p.roots.toFinset, 0 < wt r) ∧
    0 < ∑ r ∈ p.roots.toFinset, wt r ∧
    p.roots.toFinset.centerMass wt id = w := by
  intro wt
  have hp0 : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hp; omega
  have hcard : 0 < p.roots.card := by
    rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]; exact hp
  have hwr : ∀ r ∈ p.roots, w ≠ r := fun r hr hEq => by
    rw [hEq] at hw_ne; exact hw_ne ((Polynomial.mem_roots hp0).mp hr)
  have hwt_pos : ∀ r ∈ p.roots.toFinset, 0 < wt r := fun r hr => by
    have hr' := Multiset.mem_toFinset.mp hr
    exact div_pos (by exact_mod_cast Multiset.count_pos.mpr hr')
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hwr r hr'))))
  have hne : p.roots.toFinset.Nonempty := by
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
    exact ⟨r, Multiset.mem_toFinset.mpr hr⟩
  have hsum_pos : 0 < ∑ r ∈ p.roots.toFinset, wt r := Finset.sum_pos hwt_pos hne
  have hpf : (p.roots.map fun r => (w - r)⁻¹).sum = 0 := by
    rw [← polynomial_derivative_div_eval_eq_sum_inv_sub_roots p hp hw_ne, hw_crit, zero_div]
  have hconj_zero :
      (p.roots.map fun r => ((‖w - r‖ ^ 2)⁻¹ : ℝ) • (w - r)).sum = 0 := by
    have hmap :
        (p.roots.map fun r => ((‖w - r‖ ^ 2)⁻¹ : ℝ) • (w - r)) =
          (p.roots.map fun r => (w - r)⁻¹).map (starRingEnd ℂ) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun r hr => ?_
      have hne_wr : w - r ≠ 0 := sub_ne_zero.mpr (hwr r hr)
      have hnsq : (w - r) * starRingEnd ℂ (w - r) = (‖w - r‖ ^ 2 : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
      have hnormC : (‖w - r‖ ^ 2 : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hne_wr)
      simp only [Function.comp_apply, Complex.real_smul, map_inv₀]
      have hinv : (starRingEnd ℂ (w - r))⁻¹ = (w - r) / (‖w - r‖ ^ 2 : ℂ) := by
        rw [eq_div_iff hnormC, ← hnsq, mul_comm (w - r), ← mul_assoc,
          inv_mul_cancel₀ ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hne_wr), one_mul]
      rw [hinv, div_eq_inv_mul]
      norm_cast
    rw [hmap, ← map_multiset_sum (starRingEnd ℂ), hpf, map_zero]
  have hfin_zero : ∑ r ∈ p.roots.toFinset, wt r • (w - r) = 0 := by
    rw [← hconj_zero, Finset.sum_multiset_map_count]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp only [wt, div_eq_mul_inv]
  have hcm : p.roots.toFinset.centerMass wt id = w := by
    rw [Finset.centerMass]
    have hsum_eq : ∑ r ∈ p.roots.toFinset, wt r • r = (∑ r ∈ p.roots.toFinset, wt r) • w := by
      have h1 : (∑ r ∈ p.roots.toFinset, wt r) • w - ∑ r ∈ p.roots.toFinset, wt r • r = 0 := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        simpa [smul_sub] using hfin_zero
      exact (sub_eq_zero.mp h1).symm
    simp only [id_eq, hsum_eq, smul_smul, inv_mul_cancel₀ hsum_pos.ne', one_smul]
  exact ⟨hwt_pos, hsum_pos, hcm⟩

/-- Headline theorem for Part 3 (Gauss-Lucas theorem): every critical point of a nonconstant
complex polynomial lies in the convex hull of its roots. -/
theorem gaussLucas_criticalPoints_in_convexHullZeros (p : Polynomial ℂ)
    (hp : 0 < p.natDegree) {w : ℂ} (hw : p.derivative.eval w = 0) :
    w ∈ convexHull ℝ {z : ℂ | p.eval z = 0} := by
  by_cases hw0 : p.eval w = 0
  · exact subset_convexHull ℝ {z : ℂ | p.eval z = 0} hw0
  · have hp0 : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hp; omega
    obtain ⟨hwt_pos, hsum_pos, hcm⟩ := gaussLucas_explicit_convexCombination p hp hw0 hw
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull _ (fun r hr => (hwt_pos r hr).le) hsum_pos
      fun r hr => (Polynomial.mem_roots hp0).mp (Multiset.mem_toFinset.mp hr)

/-- Closed-ball preservation corollary of Gauss-Lucas: if all roots of a nonconstant complex
polynomial lie in a closed disk, then so do all of its critical points. -/
theorem gaussLucas_roots_in_closedBall (p : Polynomial ℂ)
    (hp : 0 < p.natDegree) (c : ℂ) (r : ℝ)
    (hroots : ∀ z : ℂ, p.eval z = 0 → z ∈ Metric.closedBall c r)
    {w : ℂ} (hw : p.derivative.eval w = 0) :
    w ∈ Metric.closedBall c r :=
  convexHull_min (fun z hz => hroots z hz) (convex_closedBall c r)
    (gaussLucas_criticalPoints_in_convexHullZeros p hp hw)

/-- Half-plane preservation corollary of Gauss-Lucas: if all roots of a nonconstant complex
polynomial lie in a closed real half-plane `{z | f z ≤ c}`, then so do all of its critical
points. -/
theorem gaussLucas_roots_in_halfPlane (p : Polynomial ℂ)
    (hp : 0 < p.natDegree) {f : ℂ → ℝ} (hf : IsLinearMap ℝ f) (c : ℝ)
    (hroots : ∀ z : ℂ, p.eval z = 0 → f z ≤ c)
    {w : ℂ} (hw : p.derivative.eval w = 0) :
    f w ≤ c :=
  convexHull_min (fun z hz => hroots z hz) (convex_halfSpace_le hf c)
    (gaussLucas_criticalPoints_in_convexHullZeros p hp hw)

/-! ### Part 4: Concrete Non-Vacuity Witnesses -/

/-- Inverse stereographic projection maps `0` to the south pole `![0, 0, -1]`. -/
theorem invStereographic_zero :
    invStereographic ((0 : ℂ) : OnePoint ℂ) = ![0, 0, -1] := by
  ext i; fin_cases i <;> simp

/-- Inverse stereographic projection maps `1` to `![1, 0, 0]`. -/
theorem invStereographic_one :
    invStereographic ((1 : ℂ) : OnePoint ℂ) = ![1, 0, 0] := by
  ext i; fin_cases i <;> norm_num

/-- The chordal distance between `0` and `OnePoint.infty` is `2`. -/
theorem riemannSphereChordalDist_zero_infty :
    riemannSphereChordalDist ((0 : ℂ) : OnePoint ℂ) OnePoint.infty = 2 := by
  simp

/-- The chordal distance between `0` and `1` is `√2`. -/
theorem riemannSphereChordalDist_zero_one :
    riemannSphereChordalDist ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) = Real.sqrt 2 := by
  simp only [riemannSphereChordalDist_coe_coe, zero_sub, norm_neg, norm_one, norm_zero]
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  field_simp [h2.ne']
  norm_num

/-- Explicit nontrivial `SU(2)` chordal isometry witness: the unitary Möbius transformation with
`a = b = (√2)⁻¹` maps `0 ↦ 1`, `1 ↦ OnePoint.infty`, and preserves chordal distances. -/
private theorem su2Mobius_witness_cayley :
    let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    ‖c‖ ^ 2 + ‖c‖ ^ 2 = 1 ∧
    su2Mobius c c ((0 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∧
    su2Mobius c c ((1 : ℂ) : OnePoint ℂ) = OnePoint.infty ∧
    riemannSphereChordalDist (su2Mobius c c ((0 : ℂ) : OnePoint ℂ))
      (su2Mobius c c ((1 : ℂ) : OnePoint ℂ)) = Real.sqrt 2 := by
  intro c
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hc_norm : ‖c‖ ^ 2 = (2 : ℝ)⁻¹ := by
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt.le), inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hab : ‖c‖ ^ 2 + ‖c‖ ^ 2 = 1 := by rw [hc_norm]; norm_num
  have hc_ne : c ≠ 0 := by
    simp only [c, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]; exact hsqrt.ne'
  have hc_conj : starRingEnd ℂ c = c := by simp [c]
  refine ⟨hab, ?_, ?_, ?_⟩
  · simp only [su2Mobius_coe, hc_conj, mul_zero, zero_add, hc_ne, ↓reduceIte, div_self hc_ne]
  · simp [su2Mobius_coe, hc_conj]
  · rw [riemannSphereChordalDist_su2Mobius hab, riemannSphereChordalDist_zero_one]

/-- Explicit degree-2 finite Blaschke product witness with zeros `0` and `1 / 2`. -/
private theorem finiteBlaschkeProduct_witness_deg2 :
    let a : Fin 2 → ℂ := ![0, (1 / 2 : ℂ)]
    (∀ k, ‖a k‖ < 1) ∧
    ‖finiteBlaschkeProduct 0 a 1‖ = 1 ∧
    (blaschkeFiberPoly 0 a 0).natDegree = 2 ∧
    (blaschkeFiberPoly 0 a 0).roots.card = 2 ∧
    finiteBlaschkeProduct 0 a 0 = 0 ∧
    finiteBlaschkeProduct 0 a (1 / 2 : ℂ) = 0 := by
  intro a
  have ha : ∀ k : Fin 2, ‖a k‖ < 1 := fun k => by fin_cases k <;> norm_num [a]
  have hw : ‖(0 : ℂ)‖ < 1 := by norm_num
  refine ⟨ha, norm_finiteBlaschkeProduct_eq_one 0 a ha (by norm_num),
    blaschkeFiberPoly_natDegree 0 a ha hw, blaschkeFiberPoly_roots_card 0 a ha hw, ?_, ?_⟩
  · simp [finiteBlaschkeProduct_apply, Fin.prod_univ_two, a]
  · simp [finiteBlaschkeProduct_apply, Fin.prod_univ_two, a]

/-- Explicit Gauss-Lucas witness on `X ^ 3 - 1`: `0` is a critical point and therefore lies in the
convex hull of the cube roots of unity (and in the closed unit disk). -/
private theorem gaussLucas_witness_X_cube_sub_one :
    let p : Polynomial ℂ := Polynomial.X ^ 3 - 1
    0 < p.natDegree ∧
    p.derivative.eval 0 = 0 ∧
    (0 : ℂ) ∈ convexHull ℝ {z : ℂ | p.eval z = 0} ∧
    (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  intro p
  have hdeg : 0 < p.natDegree := by
    have : p.natDegree = 3 := by dsimp [p]; compute_degree!
    omega
  have hcrit : p.derivative.eval 0 = 0 := by
    simp [p, Polynomial.derivative_sub, Polynomial.derivative_pow]
  have hroots : ∀ z : ℂ, p.eval z = 0 → z ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      sub_eq_zero] at hz
    have hnorm := congr_arg norm hz
    rw [norm_pow, norm_one] at hnorm
    have hz1 : ‖z‖ = 1 :=
      (pow_left_inj₀ (norm_nonneg z) zero_le_one (by norm_num : 3 ≠ 0)).mp (by simpa using hnorm)
    simp [Metric.mem_closedBall, hz1]
  exact ⟨hdeg, hcrit, gaussLucas_criticalPoints_in_convexHullZeros p hdeg hcrit,
    gaussLucas_roots_in_closedBall p hdeg 0 1 hroots hcrit⟩

end PaperLib.Analysis.Complex.ChordalBlaschkeLucas

end
